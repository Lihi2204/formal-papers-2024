module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Distributed Tikhonov regularization for ill-posed inverse problems from a Bayesian
   perspective", arXiv:2404.05956, https://arxiv.org/abs/2404.05956v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05956.IASAlgorithm

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Global Uniqueness, Fixed-Point Equations, and Convergence of IAS (Theorem 4.1)

Formalization of Theorem 4.1 of D. Calvetti and E. Somersalo,
"Distributed Tikhonov regularization for ill-posed inverse problems from a Bayesian perspective"
(`arXiv:2404.05956`):

- For `M = 1`, singleton partition `p = id`, uniform shape `β_j = β` with `η = β - 3/2 > 0`,
  and `r = 1`, the joint MAP functional `reducedMapObjective A b 1 id 1 (fun _ ↦ β) ϑ` is
  jointly strictly convex and coercive on `ℝ^n × (0, ∞)^n`.
- Existence and uniqueness of the global minimizer `(ẑ, θ̂)`, fixed-point characterization
  `θ̂ = iasGammaFixedPointMap ϑ η ẑ` and `ẑ = phaseOneXUpdate A b 1 id θ̂`, and global
  convergence of the IAS iterates `(z^t, θ^t) → (ẑ, θ̂)` as `t → ∞`.

## Main declarations

- `iasGammaFixedPointMap`, `phaseTwoGammaUpdate_singleton_eq`, `gammaMarginalPenalty`,
  `gammaMarginalPenalty_le`, `gammaMarginalPenalty_ge_linear`, `gammaMarginalObj`,
  `continuous_gammaMarginalObj`, `gammaMarginalObj_le_reducedMapObjective`,
  `reducedMapObjective_singleton_strictConvex`, `abs_le_of_gammaMarginalObj`,
  `exists_isMinOn_gammaMarginalObj`, `existsUnique_globalMin_gammaSingleton`,
  `iasGammaSingleton_fixedPoint_characterization`, `tendsto_iasGammaSeq_singleton`.

## Source correspondence

- `Napoli_2024_Article_4.tex`, Section 4 (`Theorem 4.1`,
  lines 370–388).

## Formalization Notes

- In `Theorem 4.1` (line 380), the component update formula is printed with `2 z_j^2 / \vartheta_j`
  inside the square root rather than `z_j^2 / (2 \vartheta_j)` from Phase II (`line 357`,
  `t_j = |z_j| / \sqrt{\vartheta_j}`). Using `z_j^2 / (2 \vartheta_j)` matches Phase II and
  produces the exact `\sqrt{2}` factor in `Eq. (11)` (`line 393`).
-/

public section

open Filter MeasureTheory PaperLib Real Set Topology
open scoped Matrix

namespace Papers.arxiv_2404_05956

/-! ### Global Uniqueness, Fixed-Point Equations, and IAS Convergence (Theorem 4.1) -/

section TheoremFourOne

variable {m n : Type*}

/-- Phase II component-wise variance map `f_j(z_j) = ϑ_j (η/2 + √(η²/4 + z_j² / (2 ϑ_j)))`
for `M = 1`, singleton partition `p = id`, and `η = β - 3/2 > 0` (`Theorem 4.1`). -/
@[expose] noncomputable def iasGammaFixedPointMap (ϑ : n → ℝ) (η : ℝ) (z : n → ℝ) (j : n) : ℝ :=
  ϑ j * (η / 2 + Real.sqrt (η ^ 2 / 4 + (z j) ^ 2 / (2 * ϑ j)))

/-- Definitional expansion of `iasGammaFixedPointMap`. -/
theorem iasGammaFixedPointMap_def (ϑ : n → ℝ) (η : ℝ) (z : n → ℝ) (j : n) :
    iasGammaFixedPointMap ϑ η z j =
      ϑ j * (η / 2 + Real.sqrt (η ^ 2 / 4 + (z j) ^ 2 / (2 * ϑ j))) := rfl

/-- Positivity of `iasGammaFixedPointMap ϑ η z j` when `ϑ j > 0` and `η > 0`. -/
theorem iasGammaFixedPointMap_pos {ϑ : n → ℝ} (hϑ : ∀ j, 0 < ϑ j) {η : ℝ} (hη : 0 < η)
    (z : n → ℝ) (j : n) :
    0 < iasGammaFixedPointMap ϑ η z j := by
  rw [iasGammaFixedPointMap_def]
  have h1 : 0 ≤ Real.sqrt (η ^ 2 / 4 + (z j) ^ 2 / (2 * ϑ j)) := Real.sqrt_nonneg _
  exact mul_pos (hϑ j) (by linarith)

/-- Lower bound `ϑ j * η ≤ iasGammaFixedPointMap ϑ η z j` when `ϑ j > 0` and `η > 0`. -/
theorem mul_le_iasGammaFixedPointMap {ϑ : n → ℝ} (hϑ : ∀ j, 0 < ϑ j) {η : ℝ} (hη : 0 < η)
    (z : n → ℝ) (j : n) :
    ϑ j * η ≤ iasGammaFixedPointMap ϑ η z j := by
  rw [iasGammaFixedPointMap_def]
  have hrad : Real.sqrt (η ^ 2 / 4) ≤ Real.sqrt (η ^ 2 / 4 + (z j) ^ 2 / (2 * ϑ j)) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by linarith [hϑ j])))
  have hsq : Real.sqrt (η ^ 2 / 4) = η / 2 := by
    rw [show η ^ 2 / 4 = (η / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [hsq] at hrad
  nlinarith [hϑ j]

/-- Upper bound `iasGammaFixedPointMap ϑ η z j ≤ ϑ j * (η + |z j| / √(2 ϑ j))`. -/
theorem iasGammaFixedPointMap_le {ϑ : n → ℝ} (hϑ : ∀ j, 0 < ϑ j) {η : ℝ} (hη : 0 < η)
    (z : n → ℝ) (j : n) :
    iasGammaFixedPointMap ϑ η z j ≤ ϑ j * (η + |z j| / Real.sqrt (2 * ϑ j)) := by
  rw [iasGammaFixedPointMap_def]
  have h2ϑ : 0 < 2 * ϑ j := by linarith [hϑ j]
  have hsq_u : Real.sqrt ((z j) ^ 2 / (2 * ϑ j)) = |z j| / Real.sqrt (2 * ϑ j) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hsqrt_le : Real.sqrt (η ^ 2 / 4 + (z j) ^ 2 / (2 * ϑ j)) ≤
      η / 2 + |z j| / Real.sqrt (2 * ϑ j) := by
    rw [← hsq_u]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq1 : Real.sqrt ((z j) ^ 2 / (2 * ϑ j)) ^ 2 = (z j) ^ 2 / (2 * ϑ j) :=
      Real.sq_sqrt (by positivity)
    have hnn : 0 ≤ η * Real.sqrt ((z j) ^ 2 / (2 * ϑ j)) := by positivity
    nlinarith
  nlinarith [hϑ j]

/-- On a singleton partition `p = id`, `blockCard id j = 1`. -/
@[simp, grind =] theorem blockCard_id [Fintype n] [DecidableEq n] (j : n) :
    blockCard (id : n → n) j = 1 := by
  rw [blockCard_def, Fintype.card_eq_one_iff]
  exact ⟨⟨j, rfl⟩, fun ⟨i, hi⟩ ↦ Subtype.ext hi⟩

/-- Exact coincidence between `phaseTwoGammaUpdate` at `p = id`, `β_j = β` and
`iasGammaFixedPointMap ϑ (β - 3/2)`. -/
theorem phaseTwoGammaUpdate_singleton_eq [Fintype n] [DecidableEq n] (β : ℝ) {ϑ : n → ℝ}
    (hϑ : ∀ j, 0 < ϑ j) (z : n → ℝ) :
    phaseTwoGammaUpdate (id : n → n) (fun _ ↦ β) ϑ z =
      iasGammaFixedPointMap ϑ (β - 3 / 2) z := by
  ext j
  rw [phaseTwoGammaUpdate_def, iasGammaFixedPointMap_def, gammaPhaseTwoSol_def, blockCard_id]
  have hnorm : Matrix.vecL2NormSq (blockRestrict (id : n → n) j z) = (z j) ^ 2 := by
    rw [Matrix.vecL2NormSq_def]
    exact Finset.sum_eq_single (⟨j, rfl⟩ : {i : n // (id : n → n) i = j})
      (fun i _ hne ↦ absurd (Subtype.ext i.2) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hnorm]
  have hsq : Real.sqrt ((z j) ^ 2 / ϑ j) ^ 2 = (z j) ^ 2 / ϑ j :=
    Real.sq_sqrt (div_nonneg (sq_nonneg _) (hϑ j).le)
  have hrad : ((β - (↑(1 : ℕ) + 2) / 2) ^ 2 + 2 * Real.sqrt ((z j) ^ 2 / ϑ j) ^ 2) =
      4 * ((β - 3 / 2) ^ 2 / 4 + (z j) ^ 2 / (2 * ϑ j)) := by
    rw [hsq]
    push_cast
    field_simp [(hϑ j).ne']
    ring
  rw [hrad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  push_cast
  ring

/-- Marginalized scalar hyperprior penalty `ψ_j(u) = min_{θ > 0} {u² / (2θ) + θ / ϑ - η log(θ / ϑ)}`
obtained by substituting `θ = f_j(u)`. -/
@[expose]
noncomputable def gammaMarginalPenalty (ϑval η u : ℝ) : ℝ :=
  let lam := η / 2 + Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval))
  u ^ 2 / (2 * (ϑval * lam)) + lam - η * Real.log lam

/-- Definitional expansion of `gammaMarginalPenalty`. -/
theorem gammaMarginalPenalty_def (ϑval η u : ℝ) :
    gammaMarginalPenalty ϑval η u =
      let lam := η / 2 + Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval))
      u ^ 2 / (2 * (ϑval * lam)) + lam - η * Real.log lam := rfl

/-- Simplified expression `gammaMarginalPenalty ϑval η u = 2 λ(u) - η - η log λ(u)` using
`u² / (2 ϑ λ) = λ - η`. -/
theorem gammaMarginalPenalty_eq_two_mul_sub {ϑval η u : ℝ} (hϑ : 0 < ϑval) (hη : 0 < η) :
    let lam := η / 2 + Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval))
    gammaMarginalPenalty ϑval η u = 2 * lam - η - η * Real.log lam := by
  intro lam
  have hlam_pos : 0 < lam := by
    have : 0 ≤ Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval)) := Real.sqrt_nonneg _
    dsimp only [lam]
    linarith
  have hsq : Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval)) ^ 2 = η ^ 2 / 4 + u ^ 2 / (2 * ϑval) :=
    Real.sq_sqrt (by positivity)
  have hquad : lam ^ 2 - η * lam = u ^ 2 / (2 * ϑval) := by
    dsimp only [lam]
    linear_combination hsq
  have hdiv : u ^ 2 / (2 * (ϑval * lam)) = lam - η := by
    have h1 : u ^ 2 / (2 * (ϑval * lam)) = (u ^ 2 / (2 * ϑval)) / lam := by
      rw [div_div, mul_assoc]
    rw [h1, ← hquad]
    field_simp [hlam_pos.ne']
  rw [gammaMarginalPenalty_def]
  dsimp only [lam] at hdiv ⊢
  linarith

/-- Variational optimality of `gammaMarginalPenalty`: for every `θval > 0`,
`gammaMarginalPenalty ϑval η u ≤ u² / (2 θval) + θval / ϑval - η log(θval / ϑval)`, with
equality iff `θval = ϑval * (η / 2 + √(η² / 4 + u² / (2 ϑval)))`. -/
theorem gammaMarginalPenalty_le {ϑval η u θval : ℝ} (hϑ : 0 < ϑval) (hη : 0 < η)
    (hθ : 0 < θval) :
    gammaMarginalPenalty ϑval η u ≤
        u ^ 2 / (2 * θval) + θval / ϑval - η * Real.log (θval / ϑval) ∧
      (gammaMarginalPenalty ϑval η u =
          u ^ 2 / (2 * θval) + θval / ϑval - η * Real.log (θval / ϑval) →
        θval = ϑval * (η / 2 + Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval)))) := by
  set t := Real.sqrt (u ^ 2 / ϑval)
  have ht2 : t ^ 2 = u ^ 2 / ϑval := Real.sq_sqrt (div_nonneg (sq_nonneg u) hϑ.le)
  have hsol_eq : gammaPhaseTwoSol t η = η / 2 + Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval)) := by
    rw [gammaPhaseTwoSol_def, ht2]
    have hrad : η ^ 2 + 2 * (u ^ 2 / ϑval) = 4 * (η ^ 2 / 4 + u ^ 2 / (2 * ϑval)) := by
      field_simp [hϑ.ne']
      ring
    rw [hrad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hobj_lam : phaseTwoScalarObj t η 1 (gammaPhaseTwoSol t η) =
      gammaMarginalPenalty ϑval η u := by
    rw [phaseTwoScalarObj_def, rpow_one, ht2, hsol_eq, gammaMarginalPenalty_def]
    field_simp [hϑ.ne']
  have hobj_θ : phaseTwoScalarObj t η 1 (θval / ϑval) =
      u ^ 2 / (2 * θval) + θval / ϑval - η * Real.log (θval / ϑval) := by
    rw [phaseTwoScalarObj_def, rpow_one, ht2]
    field_simp [hϑ.ne', hθ.ne']
  obtain ⟨hle, heq⟩ := isMinOn_phaseTwoScalarObj_gamma t hη (div_pos hθ hϑ)
  rw [hobj_lam, hobj_θ] at hle heq
  refine ⟨hle, fun h ↦ ?_⟩
  have hdiv := heq h
  rw [hsol_eq] at hdiv
  linarith [(div_eq_iff hϑ.ne').mp hdiv]

/-- Linear growth and uniform lower bound for `gammaMarginalPenalty`:
`gammaMarginalPenalty ϑval η u ≥ |u| / √(2 ϑval) - η (log(2 η) - 1)` for `ϑval > 0`, `η > 0`. -/
theorem gammaMarginalPenalty_ge_linear {ϑval η u : ℝ} (hϑ : 0 < ϑval) (hη : 0 < η) :
    |u| / Real.sqrt (2 * ϑval) - η * (Real.log (2 * η) - 1) ≤ gammaMarginalPenalty ϑval η u := by
  set lam := η / 2 + Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval))
  have hlam_pos : 0 < lam := by
    have : 0 ≤ Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval)) := Real.sqrt_nonneg _
    dsimp only [lam]
    linarith
  have hlog : Real.log (lam / (2 * η)) ≤ lam / (2 * η) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hlam_pos (by positivity))
  rw [Real.log_div hlam_pos.ne' (by positivity)] at hlog
  have hηlog : η * Real.log lam ≤ lam / 2 + η * (Real.log (2 * η) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hlog hη.le
    have h1 : η * (lam / (2 * η) - 1) = lam / 2 - η := by
      field_simp [hη.ne']
    linarith
  have hlam_ge : |u| / Real.sqrt (2 * ϑval) ≤ lam := by
    have hrad : u ^ 2 / (2 * ϑval) ≤ η ^ 2 / 4 + u ^ 2 / (2 * ϑval) :=
      le_add_of_nonneg_left (by positivity)
    have hsq_u : Real.sqrt (u ^ 2 / (2 * ϑval)) = |u| / Real.sqrt (2 * ϑval) := by
      rw [Real.sqrt_div (sq_nonneg u), Real.sqrt_sq_eq_abs]
    have hle_sqrt := Real.sqrt_le_sqrt hrad
    rw [hsq_u] at hle_sqrt
    dsimp only [lam]
    linarith
  have hlam_three_halves : |u| / Real.sqrt (2 * ϑval) + η ≤ (3 / 2) * lam := by
    set a := |u| / Real.sqrt (2 * ϑval)
    have ha_nn : 0 ≤ a := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have ha_sq : a ^ 2 = u ^ 2 / (2 * ϑval) := by
      dsimp only [a]
      rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
    have hrad_nn : 0 ≤ η ^ 2 / 4 + u ^ 2 / (2 * ϑval) := by positivity
    have hsq_ineq : (2 * a + η / 2) ^ 2 ≤
        (3 * Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad_nn, ← ha_sq]
      nlinarith [sq_nonneg (a - η / 5)]
    have hroot : 2 * a + η / 2 ≤ 3 * Real.sqrt (η ^ 2 / 4 + u ^ 2 / (2 * ϑval)) := by
      have habs := sq_le_sq.mp hsq_ineq
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs
      exact habs
    dsimp only [lam]
    linarith
  have hmain : gammaMarginalPenalty ϑval η u = 2 * lam - η - η * Real.log lam :=
    gammaMarginalPenalty_eq_two_mul_sub hϑ hη
  dsimp only [lam] at hmain hηlog hlam_three_halves ⊢
  linarith

/-- Joint strict convexity of `(u, θ) ↦ u² / (2 θ) + θ / ϑ - η log(θ / ϑ)` on `ℝ × (0, ∞)`. -/
private lemma scalarJoint_strictConvex {ϑval η u₁ θ₁ u₂ θ₂ a b : ℝ}
    (hϑ : 0 < ϑval) (hη : 0 < η) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hne : (u₁, θ₁) ≠ (u₂, θ₂)) :
    let f : ℝ × ℝ → ℝ := fun p ↦
      p.1 ^ 2 / (2 * p.2) + p.2 / ϑval - η * Real.log (p.2 / ϑval)
    f (a * u₁ + b * u₂, a * θ₁ + b * θ₂) < a * f (u₁, θ₁) + b * f (u₂, θ₂) := by
  intro f
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hθc_pos : 0 < a * θ₁ + (1 - a) * θ₂ := by nlinarith
  have hquad_diff : a * (u₁ ^ 2 / (2 * θ₁)) + (1 - a) * (u₂ ^ 2 / (2 * θ₂)) -
      (a * u₁ + (1 - a) * u₂) ^ 2 / (2 * (a * θ₁ + (1 - a) * θ₂)) =
      (a * (1 - a) * (u₁ * θ₂ - u₂ * θ₁) ^ 2) /
        (2 * θ₁ * θ₂ * (a * θ₁ + (1 - a) * θ₂)) := by
    field_simp [hθ₁.ne', hθ₂.ne', hθc_pos.ne']
    ring
  have hquad_nn : 0 ≤ a * (u₁ ^ 2 / (2 * θ₁)) + (1 - a) * (u₂ ^ 2 / (2 * θ₂)) -
      (a * u₁ + (1 - a) * u₂) ^ 2 / (2 * (a * θ₁ + (1 - a) * θ₂)) := by
    rw [hquad_diff]
    positivity
  by_cases hθ_eq : θ₁ = θ₂
  · subst hθ_eq
    have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (Prod.ext h rfl)
    have hθc_eq : a * θ₁ + (1 - a) * θ₁ = θ₁ := by ring
    have hquad_pos : 0 < a * (u₁ ^ 2 / (2 * θ₁)) + (1 - a) * (u₂ ^ 2 / (2 * θ₁)) -
        (a * u₁ + (1 - a) * u₂) ^ 2 / (2 * (a * θ₁ + (1 - a) * θ₁)) := by
      rw [hquad_diff]
      have hsub : u₁ * θ₁ - u₂ * θ₁ = (u₁ - u₂) * θ₁ := by ring
      rw [hsub]
      have hne0 : (u₁ - u₂) * θ₁ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hu_ne) hθ₁.ne'
      have hsq_pos : 0 < ((u₁ - u₂) * θ₁) ^ 2 := sq_pos_of_ne_zero hne0
      positivity
    rw [hθc_eq] at hquad_pos
    dsimp only [f]
    rw [hθc_eq]
    have hlin1 : a * (θ₁ / ϑval) + (1 - a) * (θ₁ / ϑval) = θ₁ / ϑval := by ring
    have hlin2 : a * (η * Real.log (θ₁ / ϑval)) + (1 - a) * (η * Real.log (θ₁ / ϑval)) =
        η * Real.log (θ₁ / ϑval) := by ring
    linarith
  · set θc := a * θ₁ + (1 - a) * θ₂
    have hne1 : θ₁ / θc ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hθc_pos.ne']
      intro heq
      dsimp only [θc] at heq
      apply hθ_eq
      have : (1 - a) * (θ₁ - θ₂) = 0 := by
        have h1 : (1 - a) * (θ₁ - θ₂) = θ₁ - (a * θ₁ + (1 - a) * θ₂) := by ring
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb.ne')
    have hne2 : θ₂ / θc ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hθc_pos.ne']
      intro heq
      dsimp only [θc] at heq
      apply hθ_eq
      have : a * (θ₁ - θ₂) = 0 := by
        have h1 : a * (θ₁ - θ₂) = (a * θ₁ + (1 - a) * θ₂) - θ₂ := by ring
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha.ne')
    have hlt1 := Real.log_lt_sub_one_of_pos (div_pos hθ₁ hθc_pos) hne1
    have hlt2 := Real.log_lt_sub_one_of_pos (div_pos hθ₂ hθc_pos) hne2
    rw [Real.log_div hθ₁.ne' hθc_pos.ne'] at hlt1
    rw [Real.log_div hθ₂.ne' hθc_pos.ne'] at hlt2
    have hlog_c : a * Real.log θ₁ + (1 - a) * Real.log θ₂ < Real.log θc := by
      have hm1 := mul_lt_mul_of_pos_left hlt1 ha
      have hm2 := mul_lt_mul_of_pos_left hlt2 hb
      have hsum1 : a * (θ₁ / θc - 1) + (1 - a) * (θ₂ / θc - 1) = 0 := by
        dsimp only [θc]
        field_simp [hθc_pos.ne']
        ring
      have hsum2 : a * Real.log θc + (1 - a) * Real.log θc = Real.log θc := by ring
      linarith
    have hlog_strict : a * Real.log (θ₁ / ϑval) + (1 - a) * Real.log (θ₂ / ϑval) <
        Real.log (θc / ϑval) := by
      rw [Real.log_div hθ₁.ne' hϑ.ne', Real.log_div hθ₂.ne' hϑ.ne',
        Real.log_div hθc_pos.ne' hϑ.ne']
      have hsum3 : a * Real.log ϑval + (1 - a) * Real.log ϑval = Real.log ϑval := by ring
      linarith
    have hlog_mul := mul_lt_mul_of_pos_left hlog_strict hη
    dsimp only [f]
    have hlin_div : θc / ϑval = a * (θ₁ / ϑval) + (1 - a) * (θ₂ / ϑval) := by
      dsimp only [θc]
      ring
    linarith

/-- Reduced `z`-space objective `J̃(z) = (1/2) ‖b - A z‖₂² + ∑ j, gammaMarginalPenalty ϑ_j η z_j`
for `M = 1`, singleton partition `p = id`, `r = 1`, and `η = β - 3/2 > 0`. -/
@[expose]
noncomputable def gammaMarginalObj [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (ϑ : n → ℝ) (η : ℝ) (z : n → ℝ) : ℝ :=
  (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ z) + ∑ j : n, gammaMarginalPenalty (ϑ j) η (z j)

/-- Definitional expansion of `gammaMarginalObj`. -/
theorem gammaMarginalObj_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (ϑ : n → ℝ) (η : ℝ) (z : n → ℝ) :
    gammaMarginalObj A b ϑ η z =
      (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ z) +
        ∑ j : n, gammaMarginalPenalty (ϑ j) η (z j) := rfl

/-- Continuity of `gammaMarginalObj A b ϑ η` for `ϑ > 0` and `η > 0`. -/
theorem continuous_gammaMarginalObj [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    {ϑ : n → ℝ} (hϑ : ∀ j, 0 < ϑ j) {η : ℝ} (hη : 0 < η) :
    Continuous (gammaMarginalObj A b ϑ η) := by
  have hquad : Continuous (fun z : n → ℝ ↦ Matrix.vecL2NormSq (b - A *ᵥ z)) := by
    simp only [Matrix.vecL2NormSq_def, Pi.sub_apply, Matrix.mulVec, dotProduct]
    fun_prop
  have hterm : ∀ j : n, Continuous (fun z : n → ℝ ↦ gammaMarginalPenalty (ϑ j) η (z j)) := by
    intro j
    have hlam_pos : ∀ z : n → ℝ,
        0 < η / 2 + Real.sqrt (η ^ 2 / 4 + (z j) ^ 2 / (2 * ϑ j)) := fun z ↦ by
      have : 0 ≤ Real.sqrt (η ^ 2 / 4 + (z j) ^ 2 / (2 * ϑ j)) := Real.sqrt_nonneg _
      linarith
    have hlam_cont : Continuous (fun z : n → ℝ ↦
        η / 2 + Real.sqrt (η ^ 2 / 4 + (z j) ^ 2 / (2 * ϑ j))) := by
      fun_prop
    have hlog_cont : Continuous (fun z : n → ℝ ↦
        Real.log (η / 2 + Real.sqrt (η ^ 2 / 4 + (z j) ^ 2 / (2 * ϑ j)))) :=
      hlam_cont.log fun z ↦ (hlam_pos z).ne'
    have hdiv_cont : Continuous (fun z : n → ℝ ↦
        (z j) ^ 2 / (2 * (ϑ j * (η / 2 + Real.sqrt (η ^ 2 / 4 + (z j) ^ 2 / (2 * ϑ j)))))) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun z ↦ ?_
      have := hϑ j
      have := hlam_pos z
      positivity
    simp only [gammaMarginalPenalty_def]
    fun_prop
  unfold gammaMarginalObj
  fun_prop

private lemma reducedMapObjective_singleton_gamma_eq [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (β : ℝ) (ϑ z θ : n → ℝ) :
    reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ z θ =
      (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ z) +
        ∑ j : n, ((z j) ^ 2 / (2 * θ j) + θ j / ϑ j - (β - 3 / 2) * Real.log (θ j / ϑ j)) := by
  rw [reducedMapObjective_singleton, Matrix.one_mulVec, priorPenalty_def, add_assoc,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [blockCard_id]
  push_cast
  simp only [rpow_one]
  ring

/-- Variational lower bound
`gammaMarginalObj A b ϑ η z ≤ reducedMapObjective A b 1 id 1 (fun _ ↦ β) ϑ z θ`
for all `z : n → ℝ` and `θ > 0`, with equality iff `θ = iasGammaFixedPointMap ϑ (β - 3/2) z`. -/
theorem gammaMarginalObj_le_reducedMapObjective [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (β : ℝ) {ϑ : n → ℝ} (hϑ : ∀ j, 0 < ϑ j) (hη : 0 < β - 3 / 2)
    (z : n → ℝ) {θ : n → ℝ} (hθ : ∀ j, 0 < θ j) :
    gammaMarginalObj A b ϑ (β - 3 / 2) z ≤
        reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ z θ ∧
      (gammaMarginalObj A b ϑ (β - 3 / 2) z =
          reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ z θ →
        θ = iasGammaFixedPointMap ϑ (β - 3 / 2) z) := by
  rw [gammaMarginalObj_def, reducedMapObjective_singleton_gamma_eq]
  have hterm : ∀ j : n,
      gammaMarginalPenalty (ϑ j) (β - 3 / 2) (z j) ≤
          (z j) ^ 2 / (2 * θ j) + θ j / ϑ j - (β - 3 / 2) * Real.log (θ j / ϑ j) ∧
        (gammaMarginalPenalty (ϑ j) (β - 3 / 2) (z j) =
            (z j) ^ 2 / (2 * θ j) + θ j / ϑ j - (β - 3 / 2) * Real.log (θ j / ϑ j) →
          θ j = iasGammaFixedPointMap ϑ (β - 3 / 2) z j) :=
    fun j ↦ gammaMarginalPenalty_le (hϑ j) hη (hθ j)
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hterm j).1
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hsum_eq : ∑ j : n, gammaMarginalPenalty (ϑ j) (β - 3 / 2) (z j) =
      ∑ j : n, ((z j) ^ 2 / (2 * θ j) + θ j / ϑ j - (β - 3 / 2) * Real.log (θ j / ϑ j)) :=
    add_left_cancel heq
  rw [Finset.sum_eq_sum_iff_of_le (fun j _ ↦ (hterm j).1)] at hsum_eq
  ext j
  exact (hterm j).2 (hsum_eq j (Finset.mem_univ j))

/-- Joint strict convexity of `reducedMapObjective A b 1 id 1 (fun _ ↦ β) ϑ` on `ℝ^n × (0, ∞)^n`. -/
theorem reducedMapObjective_singleton_strictConvex [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (β : ℝ) {ϑ : n → ℝ} (hϑ : ∀ j, 0 < ϑ j) (hη : 0 < β - 3 / 2)
    {z₁ θ₁ z₂ θ₂ : n → ℝ} (hθ₁ : ∀ j, 0 < θ₁ j) (hθ₂ : ∀ j, 0 < θ₂ j)
    {a b' : ℝ} (ha : 0 < a) (hb' : 0 < b') (hab : a + b' = 1) (hne : (z₁, θ₁) ≠ (z₂, θ₂)) :
    reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ
        (a • z₁ + b' • z₂) (a • θ₁ + b' • θ₂) <
      a * reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ z₁ θ₁ +
        b' * reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ z₂ θ₂ := by
  have hb_eq : b' = 1 - a := by linarith
  subst hb_eq
  rw [reducedMapObjective_singleton_gamma_eq, reducedMapObjective_singleton_gamma_eq,
    reducedMapObjective_singleton_gamma_eq]
  have hquad_conv : Matrix.vecL2NormSq (b - A *ᵥ (a • z₁ + (1 - a) • z₂)) ≤
      a * Matrix.vecL2NormSq (b - A *ᵥ z₁) + (1 - a) * Matrix.vecL2NormSq (b - A *ᵥ z₂) := by
    have hsplit : b - A *ᵥ (a • z₁ + (1 - a) • z₂) =
        a • (b - A *ᵥ z₁) + (1 - a) • (b - A *ᵥ z₂) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add,
        Matrix.mulVec_smul]
      ring
    rw [hsplit]
    simp only [Matrix.vecL2NormSq_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : a * ((b - A *ᵥ z₁) i) ^ 2 + (1 - a) * ((b - A *ᵥ z₂) i) ^ 2 -
        (a * (b - A *ᵥ z₁) i + (1 - a) * (b - A *ᵥ z₂) i) ^ 2 =
        a * (1 - a) * ((b - A *ᵥ z₁) i - (b - A *ᵥ z₂) i) ^ 2 := by ring
    have hnn : 0 ≤ a * (1 - a) * ((b - A *ᵥ z₁) i - (b - A *ᵥ z₂) i) ^ 2 := by positivity
    linarith
  have hsum_strict : ∑ j : n,
      (((a • z₁ + (1 - a) • z₂) j) ^ 2 / (2 * (a • θ₁ + (1 - a) • θ₂) j) +
        (a • θ₁ + (1 - a) • θ₂) j / ϑ j -
        (β - 3 / 2) * Real.log ((a • θ₁ + (1 - a) • θ₂) j / ϑ j)) <
      a * ∑ j : n, ((z₁ j) ^ 2 / (2 * θ₁ j) + θ₁ j / ϑ j - (β - 3 / 2) * Real.log (θ₁ j / ϑ j)) +
      (1 - a) * ∑ j : n,
        ((z₂ j) ^ 2 / (2 * θ₂ j) + θ₂ j / ϑ j - (β - 3 / 2) * Real.log (θ₂ j / ϑ j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hle_j : ∀ j : n,
        ((a • z₁ + (1 - a) • z₂) j) ^ 2 / (2 * (a • θ₁ + (1 - a) • θ₂) j) +
          (a • θ₁ + (1 - a) • θ₂) j / ϑ j -
          (β - 3 / 2) * Real.log ((a • θ₁ + (1 - a) • θ₂) j / ϑ j) ≤
        a * ((z₁ j) ^ 2 / (2 * θ₁ j) + θ₁ j / ϑ j - (β - 3 / 2) * Real.log (θ₁ j / ϑ j)) +
          (1 - a) *
            ((z₂ j) ^ 2 / (2 * θ₂ j) + θ₂ j / ϑ j - (β - 3 / 2) * Real.log (θ₂ j / ϑ j)) := by
      intro j
      by_cases hj : (z₁ j, θ₁ j) = (z₂ j, θ₂ j)
      · obtain ⟨hzj, hθj⟩ := Prod.mk.inj hj
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzj, hθj]
        have h1 : a * z₂ j + (1 - a) * z₂ j = z₂ j := by ring
        have h2 : a * θ₂ j + (1 - a) * θ₂ j = θ₂ j := by ring
        rw [h1, h2]
        set v := (z₂ j) ^ 2 / (2 * θ₂ j) + θ₂ j / ϑ j - (β - 3 / 2) * Real.log (θ₂ j / ϑ j)
        linarith [show a * v + (1 - a) * v = v by ring]
      · exact (scalarJoint_strictConvex (hϑ j) hη (hθ₁ j) (hθ₂ j) ha hb' hab hj).le
    have hex_j : ∃ j₀ : n, (z₁ j₀, θ₁ j₀) ≠ (z₂ j₀, θ₂ j₀) := by
      by_contra hall
      push Not at hall
      apply hne
      ext j
      · exact (Prod.mk.inj (hall j)).1
      · exact (Prod.mk.inj (hall j)).2
    obtain ⟨j₀, hj₀⟩ := hex_j
    exact Finset.sum_lt_sum (fun j _ ↦ hle_j j)
      ⟨j₀, Finset.mem_univ j₀,
        scalarJoint_strictConvex (hϑ j₀) hη (hθ₁ j₀) (hθ₂ j₀) ha hb' hab hj₀⟩
  linarith

/-- Coordinate-wise coercivity bound for `gammaMarginalObj A b ϑ η`: any vector `z` satisfies
`|z j| ≤ (gammaMarginalObj A b ϑ η z + ∑ _, η * (Real.log (2 * η) - 1)) * Real.sqrt (2 * ϑ j)`. -/
theorem abs_le_of_gammaMarginalObj [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    {ϑ : n → ℝ} (hϑ : ∀ j, 0 < ϑ j) {η : ℝ} (hη : 0 < η) (z : n → ℝ) (j : n) :
    |z j| ≤ (gammaMarginalObj A b ϑ η z + ∑ _ : n, η * (Real.log (2 * η) - 1)) *
      Real.sqrt (2 * ϑ j) := by
  have hnn_quad : 0 ≤ (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ z) :=
    mul_nonneg (by norm_num) (Matrix.vecL2NormSq_nonneg _)
  have hsum : ∑ i : n, (|z i| / Real.sqrt (2 * ϑ i) - η * (Real.log (2 * η) - 1)) ≤
      ∑ i : n, gammaMarginalPenalty (ϑ i) η (z i) :=
    Finset.sum_le_sum fun i _ ↦ gammaMarginalPenalty_ge_linear (hϑ i) hη
  rw [Finset.sum_sub_distrib] at hsum
  have hnonneg : ∀ i : n, 0 ≤ |z i| / Real.sqrt (2 * ϑ i) :=
    fun _ ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hsingle : |z j| / Real.sqrt (2 * ϑ j) ≤ ∑ i : n, |z i| / Real.sqrt (2 * ϑ i) :=
    Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ j)
  have hdiv : |z j| / Real.sqrt (2 * ϑ j) ≤
      gammaMarginalObj A b ϑ η z + ∑ _ : n, η * (Real.log (2 * η) - 1) := by
    rw [gammaMarginalObj_def]
    linarith
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith [hϑ j]))).mp hdiv

/-- Existence of a global minimizer `ẑ` of `gammaMarginalObj A b ϑ η` for `ϑ > 0`, `η > 0`. -/
theorem exists_isMinOn_gammaMarginalObj [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    {ϑ : n → ℝ} (hϑ : ∀ j, 0 < ϑ j) {η : ℝ} (hη : 0 < η) :
    ∃ zHat : n → ℝ, IsMinOn (gammaMarginalObj A b ϑ η) Set.univ zHat := by
  by_cases hn : Nonempty n
  · obtain ⟨j₀⟩ := hn
    let c : ℝ := ∑ _ : n, η * (Real.log (2 * η) - 1)
    let R : ℝ := ∑ j : n, (gammaMarginalObj A b ϑ η 0 + c + 1) * Real.sqrt (2 * ϑ j)
    have h0_nn : 0 ≤ gammaMarginalObj A b ϑ η 0 + c := by
      have h0 := abs_le_of_gammaMarginalObj A b hϑ hη 0 j₀
      simp only [Pi.zero_apply, abs_zero] at h0
      exact nonneg_of_mul_nonneg_left h0 (Real.sqrt_pos.mpr (by linarith [hϑ j₀]))
    have hR_pos : 0 < R := by
      refine Finset.sum_pos (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀⟩
      have hsq : 0 < Real.sqrt (2 * ϑ j) := Real.sqrt_pos.mpr (by linarith [hϑ j])
      positivity
    let K : Set (n → ℝ) := {z : n → ℝ | ∀ j : n, |z j| ≤ R}
    have hK_compact : IsCompact K := by
      have hbox : K = Set.pi Set.univ (fun _ : n ↦ Set.Icc (-R) R) := by
        ext z
        simp [K, Set.pi, Set.Icc, abs_le]
      rw [hbox]
      exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    have h0_mem : (0 : n → ℝ) ∈ K := fun j ↦ by simp [hR_pos.le]
    obtain ⟨zHat, _, hzHat_min⟩ :=
      hK_compact.exists_isMinOn ⟨0, h0_mem⟩ (continuous_gammaMarginalObj A b hϑ hη).continuousOn
    refine ⟨zHat, isMinOn_univ_iff.mpr fun z ↦ ?_⟩
    by_cases hzK : z ∈ K
    · exact hzHat_min hzK
    · have hnot : ¬ ∀ j : n, |z j| ≤ R := hzK
      push Not at hnot
      obtain ⟨j₁, hj₁⟩ := hnot
      have hterm_le : (gammaMarginalObj A b ϑ η 0 + c + 1) * Real.sqrt (2 * ϑ j₁) ≤ R := by
        dsimp only [R]
        refine Finset.single_le_sum
          (f := fun j : n ↦ (gammaMarginalObj A b ϑ η 0 + c + 1) * Real.sqrt (2 * ϑ j))
          (fun j _ ↦ ?_) (Finset.mem_univ j₁)
        have hsq : 0 < Real.sqrt (2 * ϑ j) := Real.sqrt_pos.mpr (by linarith [hϑ j])
        positivity
      have hcoerc := abs_le_of_gammaMarginalObj A b hϑ hη z j₁
      have hJ0 : gammaMarginalObj A b ϑ η zHat ≤ gammaMarginalObj A b ϑ η 0 :=
        hzHat_min h0_mem
      have hsq_pos : 0 < Real.sqrt (2 * ϑ j₁) := Real.sqrt_pos.mpr (by linarith [hϑ j₁])
      have hlt_mul : (gammaMarginalObj A b ϑ η 0 + c + 1) * Real.sqrt (2 * ϑ j₁) <
          (gammaMarginalObj A b ϑ η z + c) * Real.sqrt (2 * ϑ j₁) := by
        dsimp only [c] at hterm_le hcoerc ⊢
        linarith
      have hlt_val := (mul_lt_mul_iff_of_pos_right hsq_pos).mp hlt_mul
      linarith
  · rw [not_nonempty_iff] at hn
    refine ⟨0, isMinOn_univ_iff.mpr fun z ↦ ?_⟩
    have : z = 0 := Subsingleton.elim z 0
    subst this
    exact le_rfl

private lemma gammaMarginalObj_eq_reducedMapObjective_fixedPoint [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (β : ℝ) {ϑ : n → ℝ} (hϑ : ∀ j, 0 < ϑ j)
    (hη : 0 < β - 3 / 2) (z : n → ℝ) :
    gammaMarginalObj A b ϑ (β - 3 / 2) z =
      reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ z
        (iasGammaFixedPointMap ϑ (β - 3 / 2) z) := by
  rw [gammaMarginalObj_def, reducedMapObjective_singleton, Matrix.one_mulVec, priorPenalty_def,
    add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [blockCard_id, gammaMarginalPenalty_def, iasGammaFixedPointMap_def]
  push_cast
  simp only [rpow_one]
  field_simp [(hϑ j).ne']
  have hd_pos :
      0 < 2 * β - 3 +
        2 ^ 2 * √((ϑ j * (2 * β - 3) ^ 2 + z j ^ 2 * 2 * 4) / (2 ^ 2 * ϑ j * 4)) := by
    have hsqrt : 0 ≤ √((ϑ j * (2 * β - 3) ^ 2 + z j ^ 2 * 2 * 4) / (2 ^ 2 * ϑ j * 4)) :=
      Real.sqrt_nonneg _
    linarith
  field_simp [hd_pos.ne']
  ring

/-- **Theorem 4.1 (Global Uniqueness and Fixed-Point Characterization)**:
For `M = 1`, singleton partition `p = id`, `r = 1`, `β_j = β` with `η = β - 3/2 > 0`, and `ϑ > 0`:
1. The joint Gibbs/MAP energy `reducedMapObjective A b 1 id 1 (fun _ ↦ β) ϑ` admits a unique
   global minimizer `(ẑ, θ̂)` on `ℝ^n × (0, ∞)^n`.
2. `(ẑ, θ̂)` satisfies the coupled fixed-point system `θ̂ = iasGammaFixedPointMap ϑ η ẑ` and
   `ẑ = phaseOneXUpdate A b 1 id θ̂`. -/
theorem existsUnique_globalMin_gammaSingleton [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (β : ℝ) {ϑ : n → ℝ} (hϑ : ∀ j, 0 < ϑ j)
    (hη : 0 < β - 3 / 2) :
    ∃! p : (n → ℝ) × (n → ℝ),
      (∀ j, 0 < p.2 j) ∧
      (∀ z θ : n → ℝ, (∀ j, 0 < θ j) →
        reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ p.1 p.2 ≤
          reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ z θ) := by
  obtain ⟨zHat, hzHat⟩ := exists_isMinOn_gammaMarginalObj A b hϑ hη
  let θHat := iasGammaFixedPointMap ϑ (β - 3 / 2) zHat
  have hθHat_pos : ∀ j, 0 < θHat j := iasGammaFixedPointMap_pos hϑ hη zHat
  have heq_hat : gammaMarginalObj A b ϑ (β - 3 / 2) zHat =
      reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ zHat θHat :=
    gammaMarginalObj_eq_reducedMapObjective_fixedPoint A b β hϑ hη zHat
  have hmin_hat : ∀ z θ : n → ℝ, (∀ j, 0 < θ j) →
      reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ zHat θHat ≤
        reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ z θ := by
    intro z θ hθ
    calc reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ zHat θHat
        = gammaMarginalObj A b ϑ (β - 3 / 2) zHat := heq_hat.symm
      _ ≤ gammaMarginalObj A b ϑ (β - 3 / 2) z := isMinOn_univ_iff.mp hzHat z
      _ ≤ reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ z θ :=
          (gammaMarginalObj_le_reducedMapObjective A b β hϑ hη z hθ).1
  refine ⟨(zHat, θHat), ⟨hθHat_pos, hmin_hat⟩, ?_⟩
  rintro ⟨z', θ'⟩ ⟨hθ'_pos, hmin'⟩
  by_contra hne_pair
  have hmid_θ : ∀ j, 0 <
      ((1 / 2 : ℝ) • z' + (1 / 2 : ℝ) • zHat, (1 / 2 : ℝ) • θ' + (1 / 2 : ℝ) • θHat).2 j := by
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hθ'_pos j
    have h2 := hθHat_pos j
    positivity
  have hstrict := reducedMapObjective_singleton_strictConvex A b β hϑ hη hθ'_pos hθHat_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hne_pair
  have hle_mid := hmin' ((1 / 2 : ℝ) • z' + (1 / 2 : ℝ) • zHat)
    ((1 / 2 : ℝ) • θ' + (1 / 2 : ℝ) • θHat) hmid_θ
  have hle_val := hmin_hat z' θ' hθ'_pos
  linarith

/-- Fixed-point equations (`Theorem 4.1`): the unique global minimizer `(ẑ, θ̂)` satisfies
`θ̂ = iasGammaFixedPointMap ϑ (β - 3/2) ẑ` and `ẑ = phaseOneXUpdate A b 1 id θ̂`. -/
theorem iasGammaSingleton_fixedPoint_characterization [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (β : ℝ) {ϑ : n → ℝ} (hϑ : ∀ j, 0 < ϑ j)
    (hη : 0 < β - 3 / 2) {zHat θHat : n → ℝ} (hθHat : ∀ j, 0 < θHat j)
    (hmin : ∀ z θ : n → ℝ, (∀ j, 0 < θ j) →
      reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ zHat θHat ≤
        reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ z θ) :
    θHat = iasGammaFixedPointMap ϑ (β - 3 / 2) zHat ∧
      zHat = phaseOneXUpdate A b (1 : Matrix n n ℝ) id θHat := by
  have hker : Matrix.HasJointTrivialKernel A (1 : Matrix n n ℝ) :=
    Matrix.HasJointTrivialKernel.of_right_injective A fun x y h ↦ by
      simpa [Matrix.one_mulVec] using h
  refine ⟨?_, ?_⟩
  · set θ' := iasGammaFixedPointMap ϑ (β - 3 / 2) zHat
    have hθ' : ∀ j, 0 < θ' j := iasGammaFixedPointMap_pos hϑ hη zHat
    obtain ⟨hle_hat, hiff_hat⟩ := gammaMarginalObj_le_reducedMapObjective A b β hϑ hη zHat hθHat
    have heq' : gammaMarginalObj A b ϑ (β - 3 / 2) zHat =
        reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ zHat θ' :=
      gammaMarginalObj_eq_reducedMapObjective_fixedPoint A b β hϑ hη zHat
    have hle_obj := hmin zHat θ' hθ'
    exact hiff_hat (le_antisymm hle_hat (by linarith))
  · refine (isMinOn_reducedMapObjective_left_iff_eq_phaseOneXUpdate A b hker id 1
      (fun _ ↦ β) ϑ hθHat zHat).mp ?_
    exact isMinOn_univ_iff.mpr fun z ↦ hmin z θHat hθHat

private lemma log_le_sub_one_sub_sq {x M : ℝ} (hx : 0 < x) (hxM : x ≤ M) (hM : 1 ≤ M) :
    Real.log x ≤ (x - 1) - (x - 1) ^ 2 / (2 * M ^ 2) := by
  have hM_pos : 0 < M := by linarith
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
  let f : ℝ → ℝ := fun u ↦ (u - 1) - (u - 1) ^ 2 / (2 * M ^ 2) - Real.log u
  have hf_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt f (1 - (u - 1) / M ^ 2 - u⁻¹) u := fun u hu ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 u := (hasDerivAt_id u).sub_const 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 / (2 * M ^ 2)) ((u - 1) / M ^ 2) u := by
      have hsq : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (u - 1)) u := by
        convert ((hasDerivAt_id u).sub_const 1).pow 2 using 1
        · ext s
          simp
        · simp
      convert hsq.div_const (2 * M ^ 2) using 1
      field_simp [hM_pos.ne']
    have hd3 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
    exact (hd1.sub hd2).sub hd3
  have hf_nonneg : 0 ≤ f x := by
    by_cases hx1 : x ≤ 1
    · have hanti : AntitoneOn f (Set.Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
        · intro u hu
          exact ((hf_deriv u hu.1).differentiableAt).continuousAt.continuousWithinAt
        · intro u hu
          rw [interior_Ioc] at hu
          exact (hf_deriv u hu.1).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Ioc] at hu
          rw [(hf_deriv u hu.1).deriv]
          have h1 : 1 - (u - 1) / M ^ 2 - u⁻¹ = (u - 1) * (M ^ 2 - u) / (u * M ^ 2) := by
            field_simp [hu.1.ne', hM_pos.ne']
            ring
          rw [h1]
          have hnum : (u - 1) * (M ^ 2 - u) ≤ 0 := by
            have : 1 ≤ M ^ 2 := one_le_pow₀ hM
            nlinarith [hu.1, hu.2]
          exact div_nonpos_of_nonpos_of_nonneg hnum (mul_pos hu.1 hM2_pos).le
      have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
      have hf1 : f 1 = 0 := by simp [f]
      rw [← hf1]
      exact hanti ⟨hx, hx1⟩ h1_mem hx1
    · push Not at hx1
      have hmono : MonotoneOn f (Set.Icc 1 M) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 1 M) ?_ ?_ ?_
        · intro u hu
          exact ((hf_deriv u (by linarith [hu.1])).differentiableAt).continuousAt.continuousWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          exact (hf_deriv u (by linarith [hu.1])).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          have hu_pos : 0 < u := by linarith [hu.1]
          rw [(hf_deriv u hu_pos).deriv]
          have h1 : 1 - (u - 1) / M ^ 2 - u⁻¹ = (u - 1) * (M ^ 2 - u) / (u * M ^ 2) := by
            field_simp [hu_pos.ne', hM_pos.ne']
            ring
          rw [h1]
          have hnum : 0 ≤ (u - 1) * (M ^ 2 - u) := by
            have : M ≤ M ^ 2 := le_self_pow₀ hM (by norm_num)
            nlinarith [hu.1, hu.2]
          exact div_nonneg hnum (mul_pos hu_pos hM2_pos).le
      have h1_mem : (1 : ℝ) ∈ Set.Icc 1 M := ⟨le_rfl, hM⟩
      have hf1 : f 1 = 0 := by simp [f]
      rw [← hf1]
      exact hmono h1_mem ⟨hx1.le, hxM⟩ hx1.le
  dsimp only [f] at hf_nonneg
  linarith

private lemma vecL2NormSq_sub_comm_conv {J : Type*} [Fintype J] (u v : J → ℝ) :
    Matrix.vecL2NormSq (u - v) = Matrix.vecL2NormSq (v - u) := by
  simp only [Matrix.vecL2NormSq_def, Pi.sub_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Theorem 4.1 (Global Convergence of the IAS Algorithm)**:
For `M = 1`, singleton partition `p = id`, `r = 1`, uniform shape `β_j = β` with
`η = β - 3/2 > 0`, and `ϑ > 0`, the IAS sequence `iasGammaSeq A b 1 id (fun _ ↦ β) ϑ t`
converges to the unique global minimizer `(ẑ, θ̂)` of the joint MAP functional as `t → ∞`. -/
theorem tendsto_iasGammaSeq_singleton [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (β : ℝ) {ϑ : n → ℝ} (hϑ : ∀ j, 0 < ϑ j)
    (hη : 0 < β - 3 / 2) :
    let seq := iasGammaSeq A b (1 : Matrix n n ℝ) id (fun _ ↦ β) ϑ
    ∃ p : (n → ℝ) × (n → ℝ),
      (∀ j, 0 < p.2 j) ∧
      (∀ z θ : n → ℝ, (∀ j, 0 < θ j) →
        reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ p.1 p.2 ≤
          reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ z θ) ∧
      Tendsto seq atTop (𝓝 p) := by
  intro seq
  obtain ⟨pHat, hpHat, huniq⟩ := existsUnique_globalMin_gammaSingleton A b β hϑ hη
  refine ⟨pHat, hpHat.1, hpHat.2, ?_⟩
  have hη_all : ∀ j : n, 0 < (fun _ : n ↦ β) j - ((blockCard (id : n → n) j : ℝ) + 2) / 2 := by
    intro j
    rw [blockCard_id]
    push_cast
    linarith
  have hker : Matrix.HasJointTrivialKernel A (1 : Matrix n n ℝ) :=
    Matrix.HasJointTrivialKernel.of_right_injective A fun x y h ↦ by
      simpa [Matrix.one_mulVec] using h
  let J : (n → ℝ) × (n → ℝ) → ℝ := fun q ↦
    reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ q.1 q.2
  have hdesc : ∀ t : ℕ, J (seq (t + 1)) ≤ J (seq t) := fun t ↦ by
    obtain ⟨h2, h1⟩ :=
      reducedMapObjective_iasGammaSeq_step_le A b hker id hϑ hη_all t
    exact h2.trans h1
  have hJ_le0 : ∀ t : ℕ, J (seq t) ≤ J (seq 0) := fun t ↦ by
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact (hdesc t).trans ih
  let c : ℝ := ∑ _ : n, (β - 3 / 2) * (Real.log (2 * (β - 3 / 2)) - 1)
  let Rz : ℝ := ∑ j : n, (J (seq 0) + c + 1) * Real.sqrt (2 * ϑ j)
  have hz_bound : ∀ t : ℕ, ∀ j : n, |(seq t).1 j| ≤ Rz := by
    intro t j
    have hθ_pos : ∀ i, 0 < (seq t).2 i := iasGammaSeq_theta_pos A b 1 id hϑ hη_all t
    have hmarg : gammaMarginalObj A b ϑ (β - 3 / 2) (seq t).1 ≤ J (seq t) :=
      (gammaMarginalObj_le_reducedMapObjective A b β hϑ hη (seq t).1 hθ_pos).1
    have habs := abs_le_of_gammaMarginalObj A b hϑ hη (seq t).1 j
    have h0_nn : 0 ≤ J (seq 0) + c := by
      have h0 := abs_le_of_gammaMarginalObj A b hϑ hη (seq 0).1 j
      have hm0 : gammaMarginalObj A b ϑ (β - 3 / 2) (seq 0).1 ≤ J (seq 0) :=
        (gammaMarginalObj_le_reducedMapObjective A b β hϑ hη (seq 0).1
          (iasGammaSeq_theta_pos A b 1 id hϑ hη_all 0)).1
      have hsq_pos : 0 < Real.sqrt (2 * ϑ j) := Real.sqrt_pos.mpr (by linarith [hϑ j])
      have hle1 : 0 ≤ (gammaMarginalObj A b ϑ (β - 3 / 2) (seq 0).1 + c) *
          Real.sqrt (2 * ϑ j) := (abs_nonneg _).trans h0
      have hle2 := nonneg_of_mul_nonneg_left hle1 hsq_pos
      linarith
    have hterm_le : (J (seq 0) + c + 1) * Real.sqrt (2 * ϑ j) ≤ Rz := by
      dsimp only [Rz]
      refine Finset.single_le_sum
        (f := fun i : n ↦ (J (seq 0) + c + 1) * Real.sqrt (2 * ϑ i))
        (fun i _ ↦ ?_) (Finset.mem_univ j)
      have hsq : 0 < Real.sqrt (2 * ϑ i) := Real.sqrt_pos.mpr (by linarith [hϑ i])
      positivity
    have hJ_t := hJ_le0 t
    have hsq_pos : 0 < Real.sqrt (2 * ϑ j) := Real.sqrt_pos.mpr (by linarith [hϑ j])
    have hmul_le : (gammaMarginalObj A b ϑ (β - 3 / 2) (seq t).1 + c) * Real.sqrt (2 * ϑ j) ≤
        (J (seq 0) + c + 1) * Real.sqrt (2 * ϑ j) := by
      dsimp only [c] at hterm_le ⊢
      nlinarith
    exact habs.trans (hmul_le.trans hterm_le)
  let θMin : ℝ := 1 / (1 + ∑ j : n, ((ϑ j)⁻¹ + (ϑ j * (β - 3 / 2))⁻¹))
  let θMax : ℝ := 1 + ∑ j : n, (ϑ j + ϑ j * ((β - 3 / 2) + Rz / Real.sqrt (2 * ϑ j)))
  have hθMin_pos : 0 < θMin := by
    dsimp only [θMin]
    have hsum_nn : 0 ≤ ∑ j : n, ((ϑ j)⁻¹ + (ϑ j * (β - 3 / 2))⁻¹) :=
      Finset.sum_nonneg fun j _ ↦ by have := hϑ j; positivity
    positivity
  have hθMax_ge1 : 1 ≤ θMax := by
    dsimp only [θMax]
    have hsum_nn : 0 ≤ ∑ j : n, (ϑ j + ϑ j * ((β - 3 / 2) + Rz / Real.sqrt (2 * ϑ j))) := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      have h1 := hϑ j
      have hRz : 0 ≤ Rz := by
        by_cases hn : Nonempty n
        · obtain ⟨j₀⟩ := hn
          exact le_trans (abs_nonneg _) (hz_bound 0 j₀)
        · rw [not_nonempty_iff] at hn
          simp [Rz]
      positivity
    linarith
  have hθ_bounds : ∀ t : ℕ, ∀ j : n, θMin ≤ (seq t).2 j ∧ (seq t).2 j ≤ θMax := by
    intro t j
    have hterm_nn : ∀ i : n, 0 ≤ (ϑ i)⁻¹ + (ϑ i * (β - 3 / 2))⁻¹ := fun i ↦ by
      have := hϑ i
      positivity
    have hsum_ge1 : (ϑ j)⁻¹ ≤ ∑ i : n, ((ϑ i)⁻¹ + (ϑ i * (β - 3 / 2))⁻¹) :=
      le_trans (le_add_of_nonneg_right (inv_nonneg.mpr (mul_pos (hϑ j) hη).le))
        (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ j))
    have hsum_ge2 : (ϑ j * (β - 3 / 2))⁻¹ ≤ ∑ i : n, ((ϑ i)⁻¹ + (ϑ i * (β - 3 / 2))⁻¹) :=
      le_trans (le_add_of_nonneg_left (inv_nonneg.mpr (hϑ j).le))
        (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ j))
    have hθMin_le1 : θMin ≤ ϑ j := by
      dsimp only [θMin]
      have hden_pos : 0 < 1 + ∑ j : n, ((ϑ j)⁻¹ + (ϑ j * (β - 3 / 2))⁻¹) := by
        have := inv_pos.mpr (hϑ j)
        linarith
      rw [one_div, inv_le_comm₀ hden_pos (hϑ j)]
      linarith
    have hθMin_le2 : θMin ≤ ϑ j * (β - 3 / 2) := by
      dsimp only [θMin]
      have hden_pos : 0 < 1 + ∑ j : n, ((ϑ j)⁻¹ + (ϑ j * (β - 3 / 2))⁻¹) := by
        have := inv_pos.mpr (mul_pos (hϑ j) hη)
        linarith
      rw [one_div, inv_le_comm₀ hden_pos (mul_pos (hϑ j) hη)]
      linarith
    have hRz : 0 ≤ Rz := le_trans (abs_nonneg _) (hz_bound 0 j)
    have hmax_nn : ∀ i : n, 0 ≤ ϑ i + ϑ i * ((β - 3 / 2) + Rz / Real.sqrt (2 * ϑ i)) :=
      fun i ↦ by have := hϑ i; positivity
    have hθMax_ge_1 : ϑ j ≤ θMax := by
      dsimp only [θMax]
      have hterm : ϑ j ≤ ϑ j + ϑ j * ((β - 3 / 2) + Rz / Real.sqrt (2 * ϑ j)) :=
        le_add_of_nonneg_right (by have := hϑ j; positivity)
      have hsum : ϑ j + ϑ j * ((β - 3 / 2) + Rz / Real.sqrt (2 * ϑ j)) ≤
          ∑ i : n, (ϑ i + ϑ i * ((β - 3 / 2) + Rz / Real.sqrt (2 * ϑ i))) :=
        Finset.single_le_sum (fun i _ ↦ hmax_nn i) (Finset.mem_univ j)
      linarith
    have hθMax_ge_2 : ϑ j * ((β - 3 / 2) + Rz / Real.sqrt (2 * ϑ j)) ≤ θMax := by
      dsimp only [θMax]
      have hterm : ϑ j * ((β - 3 / 2) + Rz / Real.sqrt (2 * ϑ j)) ≤
          ϑ j + ϑ j * ((β - 3 / 2) + Rz / Real.sqrt (2 * ϑ j)) :=
        le_add_of_nonneg_left (hϑ j).le
      have hsum : ϑ j + ϑ j * ((β - 3 / 2) + Rz / Real.sqrt (2 * ϑ j)) ≤
          ∑ i : n, (ϑ i + ϑ i * ((β - 3 / 2) + Rz / Real.sqrt (2 * ϑ i))) :=
        Finset.single_le_sum (fun i _ ↦ hmax_nn i) (Finset.mem_univ j)
      linarith
    cases t with
    | zero => exact ⟨hθMin_le1, hθMax_ge_1⟩
    | succ t =>
      have hseq_eq :
          (seq (t + 1)).2 j = iasGammaFixedPointMap ϑ (β - 3 / 2) (seq (t + 1)).1 j := by
        change phaseTwoGammaUpdate id (fun _ ↦ β) ϑ
          ((1 : Matrix n n ℝ) *ᵥ (seq (t + 1)).1) j = _
        rw [Matrix.one_mulVec, phaseTwoGammaUpdate_singleton_eq β hϑ]
      rw [hseq_eq]
      refine ⟨hθMin_le2.trans (mul_le_iasGammaFixedPointMap hϑ hη _ j), ?_⟩
      have hub := iasGammaFixedPointMap_le hϑ hη (seq (t + 1)).1 j
      have hsq_pos : 0 < Real.sqrt (2 * ϑ j) := Real.sqrt_pos.mpr (by linarith [hϑ j])
      have hdiv_le : |(seq (t + 1)).1 j| / Real.sqrt (2 * ϑ j) ≤ Rz / Real.sqrt (2 * ϑ j) :=
        div_le_div_of_nonneg_right (hz_bound (t + 1) j) hsq_pos.le
      have hadd_le : (β - 3 / 2) + |(seq (t + 1)).1 j| / Real.sqrt (2 * ϑ j) ≤
          (β - 3 / 2) + Rz / Real.sqrt (2 * ϑ j) := add_le_add_right hdiv_le (β - 3 / 2)
      exact hub.trans ((mul_le_mul_of_nonneg_left hadd_le (hϑ j).le).trans hθMax_ge_2)
  have hM_ge1 : 1 ≤ θMax / θMin := by
    have : θMin ≤ θMax := by
      by_cases hn : Nonempty n
      · obtain ⟨j₀⟩ := hn
        exact (hθ_bounds 0 j₀).1.trans (hθ_bounds 0 j₀).2
      · rw [not_nonempty_iff] at hn
        simp [θMin, θMax]
    exact (one_le_div hθMin_pos).mpr this
  let c1 : ℝ := 1 / (2 * θMax)
  let c2 : ℝ := (β - 3 / 2) / (2 * (θMax / θMin) ^ 2 * θMax ^ 2)
  have hc1_pos : 0 < c1 := by dsimp only [c1]; positivity
  have hc2_pos : 0 < c2 := by
    dsimp only [c2]
    have : 0 < θMax / θMin := by positivity
    positivity
  have hstep_drop : ∀ t : ℕ,
      c1 * Matrix.vecL2NormSq ((seq (t + 1)).1 - (seq t).1) +
        c2 * Matrix.vecL2NormSq ((seq (t + 1)).2 - (seq t).2) ≤
      J (seq t) - J (seq (t + 1)) := by
    intro t
    let x0 := (seq t).1
    let θ0 := (seq t).2
    let x1 := (seq (t + 1)).1
    let θ1 := (seq (t + 1)).2
    have hθ0_pos : ∀ j, 0 < θ0 j := fun j ↦ lt_of_lt_of_le hθMin_pos (hθ_bounds t j).1
    have hθ1_pos : ∀ j, 0 < θ1 j := fun j ↦ lt_of_lt_of_le hθMin_pos (hθ_bounds (t + 1) j).1
    have hker0 : Matrix.HasJointTrivialKernel A (scaledRegMatrix (1 : Matrix n n ℝ) id θ0) :=
      Matrix.HasJointTrivialKernel.of_right_injective A
        (injective_scaledRegMatrix_mulVec
          (fun x y h ↦ by simpa [Matrix.one_mulVec] using h) id hθ0_pos)
    have hmin1 : IsMinOn
        (Matrix.genTikhonovObj A (scaledRegMatrix (1 : Matrix n n ℝ) id θ0) b 0 1)
        Set.univ x1 :=
      (Matrix.isMinOn_genTikhonovObj_iff_eq_sol (A := A)
        (L := scaledRegMatrix (1 : Matrix n n ℝ) id θ0) (b := b) (v := 0)
        hker0 zero_lt_one x1).mpr rfl
    have hnorm1 : Matrix.genTikhonovNormal A (scaledRegMatrix (1 : Matrix n n ℝ) id θ0) 1 *ᵥ x1 =
        Matrix.genTikhonovRHS A (scaledRegMatrix (1 : Matrix n n ℝ) id θ0) b 0 1 :=
      (Matrix.isMinOn_genTikhonovObj_iff_normal_eq A (scaledRegMatrix 1 id θ0) b 0
        zero_le_one x1).mp hmin1
    have hdrop1 : c1 * Matrix.vecL2NormSq (x1 - x0) ≤ J (x0, θ0) - J (x1, θ0) := by
      have hdiff_obj := Matrix.genTikhonovObj_sub_of_normal_eq
        (A := A) (L := scaledRegMatrix (1 : Matrix n n ℝ) id θ0) (b := b) (v := 0)
        (μ := 1) hnorm1 x0
      have hJdiff : J (x0, θ0) - J (x1, θ0) =
          Matrix.genTikhonovObj A (scaledRegMatrix 1 id θ0) b 0 1 x0 -
            Matrix.genTikhonovObj A (scaledRegMatrix 1 id θ0) b 0 1 x1 := by
        dsimp only [J]
        rw [reducedMapObjective_eq_genTikhonovObj_add A b 1 id 1 (fun _ ↦ β) (ϑ := ϑ) hθ0_pos x0,
          reducedMapObjective_eq_genTikhonovObj_add A b 1 id 1 (fun _ ↦ β) (ϑ := ϑ) hθ0_pos x1]
        ring
      have hLnorm : Matrix.vecL2NormSq (scaledRegMatrix (1 : Matrix n n ℝ) id θ0 *ᵥ (x0 - x1)) =
          ∑ j : n, ((x1 - x0) j) ^ 2 / θ0 j := by
        rw [scaledRegMatrix_def, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, blockDiagInvSqrt_def,
          Matrix.vecL2NormSq_def]
        simp only [Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsq : Real.sqrt (θ0 j) ^ 2 = θ0 j := Real.sq_sqrt (hθ0_pos j).le
        simp only [id_eq, Pi.sub_apply, mul_pow, inv_pow, hsq, div_eq_mul_inv]
        ring
      have hLge : (1 / θMax) * Matrix.vecL2NormSq (x1 - x0) ≤
          ∑ j : n, ((x1 - x0) j) ^ 2 / θ0 j := by
        rw [Matrix.vecL2NormSq_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hleMax : θ0 j ≤ θMax := (hθ_bounds t j).2
        rw [div_eq_mul_inv ((x1 - x0) j ^ 2), one_div, mul_comm ((x1 - x0) j ^ 2)]
        exact mul_le_mul_of_nonneg_right
          ((inv_le_inv₀ (by positivity) (hθ0_pos j)).mpr hleMax) (sq_nonneg _)
      have hAnn : 0 ≤ Matrix.vecL2NormSq (A *ᵥ (x0 - x1)) := Matrix.vecL2NormSq_nonneg _
      have hhalf : 1 / (2 * θMax) * Matrix.vecL2NormSq (x1 - x0) =
          (1 / 2) * ((1 / θMax) * Matrix.vecL2NormSq (x1 - x0)) := by
        rw [← mul_assoc, one_div_mul_one_div]
      dsimp only [c1]
      linarith
    have hdrop2 : c2 * Matrix.vecL2NormSq (θ1 - θ0) ≤ J (x1, θ0) - J (x1, θ1) := by
      have hθ1_eq : θ1 = iasGammaFixedPointMap ϑ (β - 3 / 2) x1 := by
        change phaseTwoGammaUpdate id (fun _ ↦ β) ϑ ((1 : Matrix n n ℝ) *ᵥ x1) = _
        rw [Matrix.one_mulVec, phaseTwoGammaUpdate_singleton_eq β hϑ]
      have hJdiff : J (x1, θ0) - J (x1, θ1) =
          ∑ j : n, (((x1 j) ^ 2 / (2 * θ0 j) + θ0 j / ϑ j - (β - 3 / 2) * Real.log (θ0 j / ϑ j)) -
            ((x1 j) ^ 2 / (2 * θ1 j) + θ1 j / ϑ j - (β - 3 / 2) * Real.log (θ1 j / ϑ j))) := by
        dsimp only [J]
        rw [reducedMapObjective_singleton, reducedMapObjective_singleton, Matrix.one_mulVec,
          priorPenalty_def, priorPenalty_def]
        have hsub : (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ x1) +
            (1 / 2) * ∑ j : n, (x1 j) ^ 2 / θ0 j +
            ∑ j : n, ((θ0 j / ϑ j) ^ (1 : ℝ) -
              (1 * β - ((blockCard (id : n → n) j : ℝ) + 2) / 2) * Real.log (θ0 j / ϑ j)) -
            ((1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ x1) +
              (1 / 2) * ∑ j : n, (x1 j) ^ 2 / θ1 j +
              ∑ j : n, ((θ1 j / ϑ j) ^ (1 : ℝ) -
                (1 * β - ((blockCard (id : n → n) j : ℝ) + 2) / 2) * Real.log (θ1 j / ϑ j))) =
            ∑ j : n, (((1 / 2) * ((x1 j) ^ 2 / θ0 j) +
                ((θ0 j / ϑ j) ^ (1 : ℝ) -
                  (1 * β - ((blockCard (id : n → n) j : ℝ) + 2) / 2) * Real.log (θ0 j / ϑ j))) -
              ((1 / 2) * ((x1 j) ^ 2 / θ1 j) +
                ((θ1 j / ϑ j) ^ (1 : ℝ) -
                  (1 * β - ((blockCard (id : n → n) j : ℝ) + 2) / 2) *
                    Real.log (θ1 j / ϑ j)))) := by
          rw [Finset.mul_sum, Finset.mul_sum,
            add_assoc ((1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ x1)),
            add_assoc ((1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ x1)),
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        rw [hsub]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [blockCard_id]
        push_cast
        simp only [rpow_one]
        ring
      rw [hJdiff, Matrix.vecL2NormSq_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hlam1 :
          θ1 j = ϑ j * gammaPhaseTwoSol (Real.sqrt ((x1 j) ^ 2 / ϑ j)) (β - 3 / 2) := by
        rw [hθ1_eq, iasGammaFixedPointMap_def, gammaPhaseTwoSol_def]
        have hsq : Real.sqrt ((x1 j) ^ 2 / ϑ j) ^ 2 = (x1 j) ^ 2 / ϑ j :=
          Real.sq_sqrt (div_nonneg (sq_nonneg _) (hϑ j).le)
        have hrad : (β - 3 / 2) ^ 2 + 2 * Real.sqrt ((x1 j) ^ 2 / ϑ j) ^ 2 =
            4 * ((β - 3 / 2) ^ 2 / 4 + (x1 j) ^ 2 / (2 * ϑ j)) := by
          rw [hsq]
          field_simp [(hϑ j).ne']
          ring
        rw [hrad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
      have hquad_j : (x1 j) ^ 2 / 2 = (θ1 j) ^ 2 / ϑ j - (β - 3 / 2) * θ1 j := by
        have hq := gammaPhaseTwoSol_sq_sub (Real.sqrt ((x1 j) ^ 2 / ϑ j)) (β - 3 / 2)
        have hsq : Real.sqrt ((x1 j) ^ 2 / ϑ j) ^ 2 = (x1 j) ^ 2 / ϑ j :=
          Real.sq_sqrt (div_nonneg (sq_nonneg _) (hϑ j).le)
        rw [hsq] at hq
        have hdiv1 :
            gammaPhaseTwoSol (Real.sqrt ((x1 j) ^ 2 / ϑ j)) (β - 3 / 2) = θ1 j / ϑ j := by
          rw [hlam1]
          exact (mul_div_cancel_left₀ _ (hϑ j).ne').symm
        rw [hdiv1] at hq
        have hmul := congrArg (fun u ↦ ϑ j * u) hq
        field_simp [(hϑ j).ne'] at hmul ⊢
        linarith
      have hinv_ϑ : (ϑ j)⁻¹ = (x1 j) ^ 2 / (2 * (θ1 j) ^ 2) + (β - 3 / 2) / θ1 j := by
        have hmul := congrArg (fun u ↦ u / (θ1 j) ^ 2) hquad_j
        field_simp [(hϑ j).ne', (hθ1_pos j).ne'] at hmul ⊢
        linarith
      have hratio_pos : 0 < θ0 j / θ1 j := div_pos (hθ0_pos j) (hθ1_pos j)
      have hratio_le : θ0 j / θ1 j ≤ θMax / θMin :=
        div_le_div₀ (by positivity) (hθ_bounds t j).2 hθMin_pos (hθ_bounds (t + 1) j).1
      have hlog_bd := log_le_sub_one_sub_sq hratio_pos hratio_le hM_ge1
      have halg :
          ((x1 j) ^ 2 / (2 * θ0 j) + θ0 j / ϑ j - (β - 3 / 2) * Real.log (θ0 j / ϑ j)) -
          ((x1 j) ^ 2 / (2 * θ1 j) + θ1 j / ϑ j - (β - 3 / 2) * Real.log (θ1 j / ϑ j)) =
          (x1 j) ^ 2 * (θ0 j - θ1 j) ^ 2 / (2 * θ0 j * (θ1 j) ^ 2) +
            (β - 3 / 2) * (θ0 j / θ1 j - 1 - Real.log (θ0 j / θ1 j)) := by
        have hlog_div :
            Real.log (θ0 j / ϑ j) - Real.log (θ1 j / ϑ j) = Real.log (θ0 j / θ1 j) := by
          rw [← Real.log_div (div_ne_zero (hθ0_pos j).ne' (hϑ j).ne')
            (div_ne_zero (hθ1_pos j).ne' (hϑ j).ne')]
          congr 1
          field_simp [(hϑ j).ne']
        have hlin_log :
            (β - 3 / 2) * Real.log (θ0 j / ϑ j) - (β - 3 / 2) * Real.log (θ1 j / ϑ j) =
            (β - 3 / 2) * Real.log (θ0 j / θ1 j) := by
          linear_combination (β - 3 / 2) * hlog_div
        have hrat_part : ((x1 j) ^ 2 / (2 * θ0 j) + θ0 j / ϑ j) -
            ((x1 j) ^ 2 / (2 * θ1 j) + θ1 j / ϑ j) =
            (x1 j) ^ 2 * (θ0 j - θ1 j) ^ 2 / (2 * θ0 j * (θ1 j) ^ 2) +
              (β - 3 / 2) * (θ0 j / θ1 j - 1) := by
          rw [div_eq_mul_inv (θ0 j), div_eq_mul_inv (θ1 j), hinv_ϑ]
          field_simp [(hθ0_pos j).ne', (hθ1_pos j).ne']
          ring
        linarith
      have hsq_term_nn : 0 ≤ (x1 j) ^ 2 * (θ0 j - θ1 j) ^ 2 / (2 * θ0 j * (θ1 j) ^ 2) := by
        have := hθ0_pos j; have := hθ1_pos j; positivity
      have hlog_term_ge : c2 * ((θ1 - θ0) j) ^ 2 ≤
          (β - 3 / 2) * (θ0 j / θ1 j - 1 - Real.log (θ0 j / θ1 j)) := by
        have hdiff_sq : (θ0 j / θ1 j - 1) ^ 2 / (2 * (θMax / θMin) ^ 2) =
            ((θ1 - θ0) j) ^ 2 / (2 * (θMax / θMin) ^ 2 * (θ1 j) ^ 2) := by
          simp only [Pi.sub_apply]
          field_simp [(hθ1_pos j).ne']
          ring
        have hθ1_le : (θ1 j) ^ 2 ≤ θMax ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_pos (hθ1_pos j), abs_of_pos (by positivity)]
            exact (hθ_bounds (t + 1) j).2)
        have hden_le : 2 * (θMax / θMin) ^ 2 * (θ1 j) ^ 2 ≤ 2 * (θMax / θMin) ^ 2 * θMax ^ 2 :=
          mul_le_mul_of_nonneg_left hθ1_le (by positivity)
        have hdiv_ge : ((θ1 - θ0) j) ^ 2 / (2 * (θMax / θMin) ^ 2 * θMax ^ 2) ≤
            ((θ1 - θ0) j) ^ 2 / (2 * (θMax / θMin) ^ 2 * (θ1 j) ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by have := hθ1_pos j; positivity) hden_le
        have hbd2 : ((θ1 - θ0) j) ^ 2 / (2 * (θMax / θMin) ^ 2 * (θ1 j) ^ 2) ≤
            θ0 j / θ1 j - 1 - Real.log (θ0 j / θ1 j) := by
          linarith
        dsimp only [c2]
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hdiv_ge.trans hbd2) hη.le
      rw [halg]
      linarith
    have hcomb := add_le_add hdrop1 hdrop2
    have heq_t : J (x0, θ0) = J (seq t) := rfl
    have heq_next : J (x1, θ1) = J (seq (t + 1)) := rfl
    linarith
  have hsum_bd : ∀ T : ℕ,
      ∑ t ∈ Finset.range T,
        (c1 * Matrix.vecL2NormSq ((seq (t + 1)).1 - (seq t).1) +
          c2 * Matrix.vecL2NormSq ((seq (t + 1)).2 - (seq t).2)) ≤
      J (seq 0) - J pHat := by
    intro T
    have htele : ∑ t ∈ Finset.range T, (J (seq t) - J (seq (t + 1))) = J (seq 0) - J (seq T) :=
      Finset.sum_range_sub' (fun t ↦ J (seq t)) T
    have hmin_T : J pHat ≤ J (seq T) :=
      hpHat.2 _ _ (iasGammaSeq_theta_pos A b 1 id hϑ hη_all T)
    exact (Finset.sum_le_sum fun t _ ↦ hstep_drop t).trans (by linarith)
  have hsummable : Summable fun t : ℕ ↦
      c1 * Matrix.vecL2NormSq ((seq (t + 1)).1 - (seq t).1) +
        c2 * Matrix.vecL2NormSq ((seq (t + 1)).2 - (seq t).2) :=
    summable_of_sum_range_le
      (fun t ↦ add_nonneg (mul_nonneg hc1_pos.le (Matrix.vecL2NormSq_nonneg _))
        (mul_nonneg hc2_pos.le (Matrix.vecL2NormSq_nonneg _))) hsum_bd
  have hdiff_zero := hsummable.tendsto_atTop_zero
  have hz_step_zero : Tendsto (fun t : ℕ ↦ (seq (t + 1)).1 - (seq t).1) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro j
    rw [Metric.tendsto_atTop] at hdiff_zero ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hdiff_zero (c1 * ε ^ 2) (by positivity)
    refine ⟨N, fun t ht ↦ ?_⟩
    have hlt := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
      (mul_nonneg hc1_pos.le (Matrix.vecL2NormSq_nonneg _))
      (mul_nonneg hc2_pos.le (Matrix.vecL2NormSq_nonneg _)))] at hlt
    have hsq_j : (((seq (t + 1)).1 - (seq t).1) j) ^ 2 ≤
        Matrix.vecL2NormSq ((seq (t + 1)).1 - (seq t).1) :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hnn2 : 0 ≤ c2 * Matrix.vecL2NormSq ((seq (t + 1)).2 - (seq t).2) :=
      mul_nonneg hc2_pos.le (Matrix.vecL2NormSq_nonneg _)
    have hsq_lt : (((seq (t + 1)).1 - (seq t).1) j) ^ 2 < ε ^ 2 := by
      have : c1 * (((seq (t + 1)).1 - (seq t).1) j) ^ 2 < c1 * ε ^ 2 := by nlinarith
      exact (mul_lt_mul_iff_of_pos_left hc1_pos).mp this
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    simp only [Pi.sub_apply] at hsq_lt ⊢
    have habs_lt : |((seq (t + 1)).1 - (seq t).1) j| < |ε| := sq_lt_sq.mp hsq_lt
    rwa [abs_of_pos hε] at habs_lt
  have hθ_step_zero : Tendsto (fun t : ℕ ↦ (seq (t + 1)).2 - (seq t).2) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro j
    rw [Metric.tendsto_atTop] at hdiff_zero ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hdiff_zero (c2 * ε ^ 2) (by positivity)
    refine ⟨N, fun t ht ↦ ?_⟩
    have hlt := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
      (mul_nonneg hc1_pos.le (Matrix.vecL2NormSq_nonneg _))
      (mul_nonneg hc2_pos.le (Matrix.vecL2NormSq_nonneg _)))] at hlt
    have hsq_j : (((seq (t + 1)).2 - (seq t).2) j) ^ 2 ≤
        Matrix.vecL2NormSq ((seq (t + 1)).2 - (seq t).2) :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hnn1 : 0 ≤ c1 * Matrix.vecL2NormSq ((seq (t + 1)).1 - (seq t).1) :=
      mul_nonneg hc1_pos.le (Matrix.vecL2NormSq_nonneg _)
    have hsq_lt : (((seq (t + 1)).2 - (seq t).2) j) ^ 2 < ε ^ 2 := by
      have : c2 * (((seq (t + 1)).2 - (seq t).2) j) ^ 2 < c2 * ε ^ 2 := by nlinarith
      exact (mul_lt_mul_iff_of_pos_left hc2_pos).mp this
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    simp only [Pi.sub_apply] at hsq_lt ⊢
    have habs_lt : |((seq (t + 1)).2 - (seq t).2) j| < |ε| := sq_lt_sq.mp hsq_lt
    rwa [abs_of_pos hε] at habs_lt
  let K : Set ((n → ℝ) × (n → ℝ)) :=
    (Set.pi Set.univ fun _ : n ↦ Set.Icc (-Rz) Rz) ×ˢ
      (Set.pi Set.univ fun _ : n ↦ Set.Icc θMin θMax)
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hseq_mem : ∀ t : ℕ, seq t ∈ K := fun t ↦
    ⟨fun j _ ↦ abs_le.mp (hz_bound t j), fun j _ ↦ hθ_bounds t j⟩
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨pStar, hpStar_K, φ, hφ_mono, hφ_tendsto⟩ :=
    hK_compact.tendsto_subseq fun k ↦ hseq_mem (ns k)
  have hpStar_θ_pos : ∀ j, 0 < pStar.2 j := fun j ↦
    lt_of_lt_of_le hθMin_pos (hpStar_K.2 j (Set.mem_univ j)).1
  have hsub_tendsto : Tendsto (fun k ↦ seq (ns (φ k))) atTop (𝓝 pStar) := hφ_tendsto
  have hcomp_tendsto : Tendsto (ns ∘ φ) atTop atTop := hns.comp hφ_mono.tendsto_atTop
  have hsucc_z : Tendsto (fun k ↦ (seq (ns (φ k) + 1)).1) atTop (𝓝 pStar.1) := by
    have h1 := (hz_step_zero.comp hcomp_tendsto).add
      (continuous_fst.continuousAt.tendsto.comp hsub_tendsto)
    simpa [sub_add_cancel] using h1
  have hsucc_θ : Tendsto (fun k ↦ (seq (ns (φ k) + 1)).2) atTop (𝓝 pStar.2) := by
    have h1 := (hθ_step_zero.comp hcomp_tendsto).add
      (continuous_snd.continuousAt.tendsto.comp hsub_tendsto)
    simpa [sub_add_cancel] using h1
  have hfp_θ : pStar.2 = iasGammaFixedPointMap ϑ (β - 3 / 2) pStar.1 := by
    have hcont_f : Continuous (iasGammaFixedPointMap ϑ (β - 3 / 2)) := by
      refine continuous_pi fun j ↦ continuous_const.mul (continuous_const.add ?_)
      fun_prop
    have heq_seq : (fun k ↦ (seq (ns (φ k) + 1)).2) =
        fun k ↦ iasGammaFixedPointMap ϑ (β - 3 / 2) (seq (ns (φ k) + 1)).1 := by
      ext k j
      change phaseTwoGammaUpdate id (fun _ ↦ β) ϑ
        ((1 : Matrix n n ℝ) *ᵥ (seq (ns (φ k) + 1)).1) j = _
      rw [Matrix.one_mulVec, phaseTwoGammaUpdate_singleton_eq β hϑ]
    have hlim2 :
        Tendsto (fun k ↦ iasGammaFixedPointMap ϑ (β - 3 / 2) (seq (ns (φ k) + 1)).1) atTop
          (𝓝 (iasGammaFixedPointMap ϑ (β - 3 / 2) pStar.1)) :=
      hcont_f.continuousAt.tendsto.comp hsucc_z
    rw [← heq_seq] at hlim2
    exact tendsto_nhds_unique hsucc_θ hlim2
  have hfp_z : pStar.1 = phaseOneXUpdate A b (1 : Matrix n n ℝ) id pStar.2 := by
    have hnorm_eq : ∀ k : ℕ,
        (Aᵀ * A) *ᵥ (seq (ns (φ k) + 1)).1 +
          (fun j ↦ ((seq (ns (φ k))).2 j)⁻¹ * (seq (ns (φ k) + 1)).1 j) = Aᵀ *ᵥ b := by
      intro k
      let θk := (seq (ns (φ k))).2
      let xk := (seq (ns (φ k) + 1)).1
      have hθk_pos : ∀ j, 0 < θk j := fun j ↦ lt_of_lt_of_le hθMin_pos (hθ_bounds (ns (φ k)) j).1
      have hker_k : Matrix.HasJointTrivialKernel A (scaledRegMatrix (1 : Matrix n n ℝ) id θk) :=
        Matrix.HasJointTrivialKernel.of_right_injective A
          (injective_scaledRegMatrix_mulVec
            (fun x y h ↦ by simpa [Matrix.one_mulVec] using h) id hθk_pos)
      have hmin_k : IsMinOn
          (Matrix.genTikhonovObj A (scaledRegMatrix (1 : Matrix n n ℝ) id θk) b 0 1)
          Set.univ xk :=
        (Matrix.isMinOn_genTikhonovObj_iff_eq_sol (A := A)
          (L := scaledRegMatrix (1 : Matrix n n ℝ) id θk) (b := b) (v := 0)
          hker_k zero_lt_one xk).mpr rfl
      have hnk := (Matrix.isMinOn_genTikhonovObj_iff_normal_eq A
        (scaledRegMatrix 1 id θk) b 0 zero_le_one xk).mp hmin_k
      rw [Matrix.genTikhonovNormal_def, Matrix.genTikhonovRHS_def, one_smul, one_smul,
        Matrix.mulVec_zero, add_zero, Matrix.add_mulVec] at hnk
      have hL_mul : ((scaledRegMatrix (1 : Matrix n n ℝ) id θk)ᵀ *
          scaledRegMatrix (1 : Matrix n n ℝ) id θk) *ᵥ xk =
          fun j ↦ (θk j)⁻¹ * xk j := by
        ext j
        rw [scaledRegMatrix_def, Matrix.transpose_mul, Matrix.transpose_one, Matrix.one_mul,
          Matrix.mul_one, blockDiagInvSqrt_def, Matrix.diagonal_transpose,
          Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
        have hsq : Real.sqrt (θk j) ^ 2 = θk j := Real.sq_sqrt (hθk_pos j).le
        simp only [id_eq, ← sq, inv_pow, hsq]
      rwa [hL_mul] at hnk
    have hcont_at : ContinuousAt (fun q : (n → ℝ) × (n → ℝ) ↦
        (Aᵀ * A) *ᵥ q.1 + fun j ↦ (q.2 j)⁻¹ * q.1 j) pStar := by
      refine ContinuousAt.add ?_ (continuousAt_pi.mpr fun j ↦ ?_)
      · refine continuousAt_pi.mpr fun i ↦ ?_
        simp only [Matrix.mulVec, dotProduct]
        fun_prop
      · exact ((continuous_apply j).continuousAt.comp continuous_snd.continuousAt).inv₀
          (hpStar_θ_pos j).ne' |>.mul
          ((continuous_apply j).continuousAt.comp continuous_fst.continuousAt)
    have hlim_lhs : Tendsto (fun k ↦
        (Aᵀ * A) *ᵥ (seq (ns (φ k) + 1)).1 +
          (fun j ↦ ((seq (ns (φ k))).2 j)⁻¹ * (seq (ns (φ k) + 1)).1 j)) atTop
        (𝓝 ((Aᵀ * A) *ᵥ pStar.1 + fun j ↦ (pStar.2 j)⁻¹ * pStar.1 j)) :=
      hcont_at.tendsto.comp
        (hsucc_z.prodMk_nhds (continuous_snd.continuousAt.tendsto.comp hsub_tendsto))
    simp_rw [hnorm_eq] at hlim_lhs
    have hnorm_star :
        Matrix.genTikhonovNormal A (scaledRegMatrix (1 : Matrix n n ℝ) id pStar.2) 1 *ᵥ pStar.1 =
        Matrix.genTikhonovRHS A (scaledRegMatrix (1 : Matrix n n ℝ) id pStar.2) b 0 1 := by
      rw [Matrix.genTikhonovNormal_def, Matrix.genTikhonovRHS_def, one_smul, Matrix.mulVec_zero,
        add_zero, Matrix.add_mulVec]
      have hL_star : ((scaledRegMatrix (1 : Matrix n n ℝ) id pStar.2)ᵀ *
          scaledRegMatrix (1 : Matrix n n ℝ) id pStar.2) *ᵥ pStar.1 =
          fun j ↦ (pStar.2 j)⁻¹ * pStar.1 j := by
        ext j
        rw [scaledRegMatrix_def, Matrix.transpose_mul, Matrix.transpose_one, Matrix.one_mul,
          Matrix.mul_one, blockDiagInvSqrt_def, Matrix.diagonal_transpose,
          Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
        have hsq : Real.sqrt (pStar.2 j) ^ 2 = pStar.2 j := Real.sq_sqrt (hpStar_θ_pos j).le
        simp only [id_eq, ← sq, inv_pow, hsq]
      rw [hL_star, one_smul]
      exact tendsto_nhds_unique hlim_lhs tendsto_const_nhds
    have hker_star :
        Matrix.HasJointTrivialKernel A (scaledRegMatrix (1 : Matrix n n ℝ) id pStar.2) :=
      Matrix.HasJointTrivialKernel.of_right_injective A
        (injective_scaledRegMatrix_mulVec
          (fun x y h ↦ by simpa [Matrix.one_mulVec] using h) id hpStar_θ_pos)
    have hmin_star := (Matrix.isMinOn_genTikhonovObj_iff_normal_eq A
      (scaledRegMatrix 1 id pStar.2) b 0 zero_le_one pStar.1).mpr hnorm_star
    exact (Matrix.isMinOn_genTikhonovObj_iff_eq_sol (A := A)
      (L := scaledRegMatrix (1 : Matrix n n ℝ) id pStar.2) (b := b) (v := 0)
      hker_star zero_lt_one pStar.1).mp hmin_star
  have hpStar_min : ∀ z θ : n → ℝ, (∀ j, 0 < θ j) →
      reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ pStar.1 pStar.2 ≤
        reducedMapObjective A b (1 : Matrix n n ℝ) id 1 (fun _ ↦ β) ϑ z θ := by
    intro z θ hθ
    have hker_star :
        Matrix.HasJointTrivialKernel A (scaledRegMatrix (1 : Matrix n n ℝ) id pStar.2) :=
      Matrix.HasJointTrivialKernel.of_right_injective A
        (injective_scaledRegMatrix_mulVec
          (fun x y h ↦ by simpa [Matrix.one_mulVec] using h) id hpStar_θ_pos)
    have hnorm_z :
        Matrix.genTikhonovNormal A (scaledRegMatrix (1 : Matrix n n ℝ) id pStar.2) 1 *ᵥ pStar.1 =
        Matrix.genTikhonovRHS A (scaledRegMatrix (1 : Matrix n n ℝ) id pStar.2) b 0 1 :=
      (Matrix.isMinOn_genTikhonovObj_iff_normal_eq A (scaledRegMatrix 1 id pStar.2) b 0
        zero_le_one pStar.1).mp
        ((Matrix.isMinOn_genTikhonovObj_iff_eq_sol (A := A)
          (L := scaledRegMatrix (1 : Matrix n n ℝ) id pStar.2) (b := b) (v := 0)
          hker_star zero_lt_one pStar.1).mpr hfp_z)
    have hquad_diff : (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ z) -
        (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ pStar.1) =
        dotProduct (Aᵀ *ᵥ (A *ᵥ pStar.1 - b)) (z - pStar.1) +
          (1 / 2) * Matrix.vecL2NormSq (A *ᵥ (z - pStar.1)) := by
      have hsub : b - A *ᵥ z = (b - A *ᵥ pStar.1) - A *ᵥ (z - pStar.1) := by
        rw [Matrix.mulVec_sub]
        abel
      have hcomm : Matrix.vecL2NormSq ((b - A *ᵥ pStar.1) - A *ᵥ (z - pStar.1)) =
          Matrix.vecL2NormSq (A *ᵥ (z - pStar.1) + (A *ᵥ pStar.1 - b)) := by
        rw [vecL2NormSq_sub_comm_conv]
        congr 1
        abel
      rw [hsub, hcomm, Matrix.vecL2NormSq_add, vecL2NormSq_sub_comm_conv]
      have hdot : dotProduct (A *ᵥ (z - pStar.1)) (A *ᵥ pStar.1 - b) =
          dotProduct (Aᵀ *ᵥ (A *ᵥ pStar.1 - b)) (z - pStar.1) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [hdot]
      ring
    have hgrad_z : Aᵀ *ᵥ (A *ᵥ pStar.1 - b) = fun j ↦ -(pStar.2 j)⁻¹ * pStar.1 j := by
      simp only [Matrix.genTikhonovNormal_def, Matrix.genTikhonovRHS_def, one_smul,
        Matrix.mulVec_zero, add_zero, Matrix.add_mulVec] at hnorm_z
      have hL_star : ((scaledRegMatrix (1 : Matrix n n ℝ) id pStar.2)ᵀ *
          scaledRegMatrix (1 : Matrix n n ℝ) id pStar.2) *ᵥ pStar.1 =
          fun j ↦ (pStar.2 j)⁻¹ * pStar.1 j := by
        ext j
        rw [scaledRegMatrix_def, Matrix.transpose_mul, Matrix.transpose_one, Matrix.one_mul,
          Matrix.mul_one, blockDiagInvSqrt_def, Matrix.diagonal_transpose,
          Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
        have hsq : Real.sqrt (pStar.2 j) ^ 2 = pStar.2 j := Real.sq_sqrt (hpStar_θ_pos j).le
        simp only [id_eq, ← sq, inv_pow, hsq]
      rw [hL_star] at hnorm_z
      ext j
      have hj := congr_fun hnorm_z j
      simp only [Pi.add_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.sub_apply] at hj ⊢
      linarith
    have hterm_j : ∀ j : n,
        ((pStar.1 j) ^ 2 / (2 * pStar.2 j) + pStar.2 j / ϑ j -
            (β - 3 / 2) * Real.log (pStar.2 j / ϑ j)) +
          ((pStar.2 j)⁻¹ * pStar.1 j) * (z j - pStar.1 j) ≤
        (z j) ^ 2 / (2 * θ j) + θ j / ϑ j - (β - 3 / 2) * Real.log (θ j / ϑ j) := by
      intro j
      have hquad_j : (pStar.1 j) ^ 2 / 2 = (pStar.2 j) ^ 2 / ϑ j - (β - 3 / 2) * pStar.2 j := by
        have hfpj := congr_fun hfp_θ j
        have hq := gammaPhaseTwoSol_sq_sub (Real.sqrt ((pStar.1 j) ^ 2 / ϑ j)) (β - 3 / 2)
        have hsq : Real.sqrt ((pStar.1 j) ^ 2 / ϑ j) ^ 2 = (pStar.1 j) ^ 2 / ϑ j :=
          Real.sq_sqrt (div_nonneg (sq_nonneg _) (hϑ j).le)
        rw [hsq] at hq
        have hlamj :
            gammaPhaseTwoSol (Real.sqrt ((pStar.1 j) ^ 2 / ϑ j)) (β - 3 / 2) = pStar.2 j / ϑ j := by
          rw [hfpj, iasGammaFixedPointMap_def, gammaPhaseTwoSol_def]
          have hrad : (β - 3 / 2) ^ 2 + 2 * ((pStar.1 j) ^ 2 / ϑ j) =
              4 * ((β - 3 / 2) ^ 2 / 4 + (pStar.1 j) ^ 2 / (2 * ϑ j)) := by
            field_simp [(hϑ j).ne']
            ring
          rw [hsq, hrad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          field_simp [(hϑ j).ne']
        rw [hlamj] at hq
        have hmul := congrArg (fun u ↦ ϑ j * u) hq
        field_simp [(hϑ j).ne'] at hmul ⊢
        linarith
      have hinv_ϑ :
          (ϑ j)⁻¹ = (pStar.1 j) ^ 2 / (2 * (pStar.2 j) ^ 2) + (β - 3 / 2) / pStar.2 j := by
        have hmul := congrArg (fun u ↦ u / (pStar.2 j) ^ 2) hquad_j
        field_simp [(hϑ j).ne', (hpStar_θ_pos j).ne'] at hmul ⊢
        linarith
      have hlog : Real.log (θ j / pStar.2 j) ≤ θ j / pStar.2 j - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hθ j) (hpStar_θ_pos j))
      have hlog_div :
          Real.log (θ j / ϑ j) - Real.log (pStar.2 j / ϑ j) = Real.log (θ j / pStar.2 j) := by
        rw [← Real.log_div (div_ne_zero (hθ j).ne' (hϑ j).ne')
          (div_ne_zero (hpStar_θ_pos j).ne' (hϑ j).ne')]
        congr 1
        field_simp [(hϑ j).ne']
      have hdiff_j : ((z j) ^ 2 / (2 * θ j) + θ j / ϑ j - (β - 3 / 2) * Real.log (θ j / ϑ j)) -
          (((pStar.1 j) ^ 2 / (2 * pStar.2 j) + pStar.2 j / ϑ j -
              (β - 3 / 2) * Real.log (pStar.2 j / ϑ j)) +
            ((pStar.2 j)⁻¹ * pStar.1 j) * (z j - pStar.1 j)) =
          (pStar.2 j * (z j - pStar.1 j) - pStar.1 j * (θ j - pStar.2 j)) ^ 2 /
            (2 * θ j * (pStar.2 j) ^ 2) +
          (β - 3 / 2) * (θ j / pStar.2 j - 1 - Real.log (θ j / pStar.2 j)) := by
        have hlin_log :
            (β - 3 / 2) * Real.log (θ j / ϑ j) - (β - 3 / 2) * Real.log (pStar.2 j / ϑ j) =
            (β - 3 / 2) * Real.log (θ j / pStar.2 j) := by
          linear_combination (β - 3 / 2) * hlog_div
        have hp2 : pStar.2 j / ϑ j = (pStar.1 j) ^ 2 / (2 * pStar.2 j) + (β - 3 / 2) := by
          rw [div_eq_mul_inv, hinv_ϑ]
          field_simp [(hpStar_θ_pos j).ne']
        have h2 : (z j) ^ 2 / (2 * θ j) + θ j / ϑ j -
            ((pStar.1 j) ^ 2 / (2 * pStar.2 j) + pStar.2 j / ϑ j +
              ((pStar.2 j)⁻¹ * pStar.1 j) * (z j - pStar.1 j)) =
            (pStar.2 j * (z j - pStar.1 j) - pStar.1 j * (θ j - pStar.2 j)) ^ 2 /
              (2 * θ j * (pStar.2 j) ^ 2) +
            (β - 3 / 2) * (θ j / pStar.2 j - 1) := by
          rw [div_eq_mul_inv (θ j), hinv_ϑ, hp2]
          simp only [inv_eq_one_div]
          field_simp [(hθ j).ne', (hpStar_θ_pos j).ne']
          ring
        linarith
      have hnn1 : 0 ≤ (pStar.2 j * (z j - pStar.1 j) - pStar.1 j * (θ j - pStar.2 j)) ^ 2 /
          (2 * θ j * (pStar.2 j) ^ 2) := by
        have := hθ j; have := hpStar_θ_pos j; positivity
      have hnn2 : 0 ≤ (β - 3 / 2) * (θ j / pStar.2 j - 1 - Real.log (θ j / pStar.2 j)) :=
        mul_nonneg hη.le (sub_nonneg.mpr hlog)
      linarith
    rw [reducedMapObjective_singleton_gamma_eq, reducedMapObjective_singleton_gamma_eq]
    have hsum_ge := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm_j j
    rw [Finset.sum_add_distrib, ← dotProduct] at hsum_ge
    have hAnn : 0 ≤ (1 / 2) * Matrix.vecL2NormSq (A *ᵥ (z - pStar.1)) :=
      mul_nonneg (by norm_num) (Matrix.vecL2NormSq_nonneg _)
    rw [hgrad_z] at hquad_diff
    have hdot_neg : (fun j ↦ -(pStar.2 j)⁻¹ * pStar.1 j) ⬝ᵥ (z - pStar.1) =
        -((fun x ↦ (pStar.2 x)⁻¹ * pStar.1 x) ⬝ᵥ fun x ↦ z x - pStar.1 x) := by
      simp [dotProduct, Finset.sum_neg_distrib]
    rw [hdot_neg] at hquad_diff
    linarith
  have heq_p : pStar = pHat := huniq pStar ⟨hpStar_θ_pos, hpStar_min⟩
  refine ⟨φ, ?_⟩
  rw [← heq_p]
  exact hφ_tendsto

end TheoremFourOne

end Papers.arxiv_2404_05956
