module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "A class of exactly solvable
   Convection-Diffusion-Reaction equations in similarity form with intrinsic supersymmetry",
   arXiv:2409.09503 (v1), https://arxiv.org/abs/2409.09503v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Similarity Reduction of 1D Convection--Diffusion--Reaction Equations

This module formalizes the similarity reduction of the one-dimensional
convection--diffusion--reaction (CDR) equation and its recasting into coupled Schroedinger
equations.

## Main declarations

* `Papers.arxiv_2409_09503.SatisfiesCDROn`: classical solution predicate for the 1D CDR PDE.
* `Papers.arxiv_2409_09503.simVar`, `Papers.arxiv_2409_09503.simField`,
  `Papers.arxiv_2409_09503.similarityVar_scale`,
  `Papers.arxiv_2409_09503.scalingSymmetry_exponents_iff`: similarity variable, scaling field
  ansatz, scale invariance of `z = x / t^α`, and scaling-exponent relations.
* `Papers.arxiv_2409_09503.SatisfiesSimilarityODEOn`,
  `Papers.arxiv_2409_09503.satisfiesCDROn_similarity`,
  `Papers.arxiv_2409_09503.satisfiesSimilarityODEOn_of_cdr`: equivalence between the CDR PDE
  and the similarity ODE.
* `Papers.arxiv_2409_09503.tauSpecial`, `Papers.arxiv_2409_09503.similarityODE_special_iff`,
  `Papers.arxiv_2409_09503.similarityODE_special_div_iff`,
  `Papers.arxiv_2409_09503.fokkerPlanck_self_satisfiesCDROn`: specialization `μ = -α` and
  `τ = 2σ' + α z`, plus the Fokker--Planck case `ρ = 0`.
* `Papers.arxiv_2409_09503.IsSchrodingerSolOn`,
  `Papers.arxiv_2409_09503.IsForcedSchrodingerSolOn`,
  `Papers.arxiv_2409_09503.satisfiesCDROn_of_schrodingerPair`: recasting via coupled
  Schroedinger equations.
* `Papers.arxiv_2409_09503.cdrEigenpair_satisfiesCDROn`,
  `Papers.arxiv_2409_09503.cdrEigenpair_swap_satisfiesCDROn`,
  `Papers.arxiv_2409_09503.cdrEigenpair_reaction_eq_zero`: exact CDR solutions from two
  eigenpairs of the same potential (`Φ = σ ΔE`) and the interchange / zero-reaction properties.

## Source correspondence

* `SUSY_similarCDR_arX.tex` (`arXiv:2409.09503v1`):
  - Section 2, Eq.,,:
    `SatisfiesCDROn`, `simVar`, `simField`, `similarityVar_scale`,
    `scalingSymmetry_exponents_iff`, `SatisfiesSimilarityODEOn`, `satisfiesCDROn_similarity`,
    `satisfiesSimilarityODEOn_of_cdr`.
  - Section 3, Eq.,,: `tauSpecial`,
    `similarityODE_special_iff`, `similarityODE_special_div_iff`,
    `fokkerPlanck_self_satisfiesCDROn`, `IsSchrodingerSolOn`, `IsForcedSchrodingerSolOn`,
    `satisfiesCDROn_of_schrodingerPair`.
  - Section 4, Eq.: `cdrEigenpair_satisfiesCDROn`,
    `cdrEigenpair_swap_satisfiesCDROn`, `cdrEigenpair_reaction_eq_zero`.

## Formalization Notes

* In Section 4 (`SUSY_similarCDR_arX.tex`, lines 183--184), `C(x,t)` omits the derivative on
  `u_m(z)` (writing `2 u_m(z) + α z` instead of `2 u_m'(z) + α z`) and `R(x,t)` writes the
  time exponent `-(\alpha - 1)` instead of `-(\alpha + 1)`. The theorems here formalize the
  repaired formulas; concrete disproofs of the literal expressions appear in `Errata`.
-/

public section

namespace Papers.arxiv_2409_09503

open Set

/-! ### Section 1: 1D Convection--Diffusion--Reaction PDE and Scaling Symmetry -/

/-- A tuple `(P, C, D, R)` of density, convection, diffusion, and reaction fields satisfies the
1D convection--diffusion--reaction PDE on spatial domain `U ⊆ ℝ` and positive times `t > 0`,
with all classical partial derivatives appearing in the equation existing on `U × (0, ∞)`. -/
@[expose] def SatisfiesCDROn (U : Set ℝ) (P C D R : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ),
    DifferentiableAt ℝ (fun s ↦ P x s) t ∧
    DifferentiableAt ℝ (fun w ↦ C w t * P w t) x ∧
    DifferentiableAt ℝ (fun w ↦ D w t * P w t) x ∧
    DifferentiableAt ℝ (deriv (fun w ↦ D w t * P w t)) x ∧
    deriv (fun s ↦ P x s) t =
      -deriv (fun w ↦ C w t * P w t) x +
        deriv (deriv (fun w ↦ D w t * P w t)) x + R x t

/-- Unfolding lemma for `SatisfiesCDROn`. -/
lemma satisfiesCDROn_iff (U : Set ℝ) (P C D R : ℝ → ℝ → ℝ) :
    SatisfiesCDROn U P C D R ↔
      ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ),
        DifferentiableAt ℝ (fun s ↦ P x s) t ∧
        DifferentiableAt ℝ (fun w ↦ C w t * P w t) x ∧
        DifferentiableAt ℝ (fun w ↦ D w t * P w t) x ∧
        DifferentiableAt ℝ (deriv (fun w ↦ D w t * P w t)) x ∧
        deriv (fun s ↦ P x s) t =
          -deriv (fun w ↦ C w t * P w t) x +
            deriv (deriv (fun w ↦ D w t * P w t)) x + R x t :=
  Iff.rfl

/-- The similarity variable `z = x / t^α` written with `Real.rpow` as `x * t ^ (-α)`. -/
@[expose] noncomputable def simVar (α x t : ℝ) : ℝ := x * t ^ (-α)

/-- Definition lemma for `simVar`. -/
@[simp]
lemma simVar_apply (α x t : ℝ) : simVar α x t = x * t ^ (-α) := rfl

/-- Similarity scaling ansatz `(x, t) ↦ t^μ * f(x * t^(-α))`. -/
@[expose] noncomputable def simField (α μ : ℝ) (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  t ^ μ * f (simVar α x t)

/-- Definition lemma for `simField`. -/
@[simp]
lemma simField_apply (α μ : ℝ) (f : ℝ → ℝ) (x t : ℝ) :
    simField α μ f x t = t ^ μ * f (simVar α x t) := rfl

/-- Invariance of the similarity variable `z = x / t^α` under the scale transformation
`x = ε^a * xbar`, `t = ε^b * tbar` with `ε > 0`, `tbar > 0`, `b ≠ 0`, and `α = a / b`. -/
theorem similarityVar_scale {ε a b xbar tbar : ℝ} (hε : 0 < ε) (ht : 0 < tbar) (hb : b ≠ 0) :
    simVar (a / b) (ε ^ a * xbar) (ε ^ b * tbar) = simVar (a / b) xbar tbar := by
  simp only [simVar_apply]
  have hεb : 0 < ε ^ b := Real.rpow_pos_of_pos hε b
  rw [Real.mul_rpow hεb.le ht.le, ← Real.rpow_mul hε.le]
  have hmul : b * -(a / b) = -a := by field_simp [hb]
  rw [hmul, mul_assoc, mul_left_comm xbar (ε ^ (-a)), ← mul_assoc, ← Real.rpow_add hε]
  simp

private lemma differentiableAt_of_contDiffOn {I : Set ℝ} (hI : IsOpen I) {n : WithTop ℕ∞}
    (hn : n ≠ 0) {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f I) {z : ℝ} (hz : z ∈ I) :
    DifferentiableAt ℝ f z :=
  (hf.differentiableOn hn z hz).differentiableAt (hI.mem_nhds hz)

private lemma differentiableAt_deriv_of_contDiffOn {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) {z : ℝ} (hz : z ∈ I) :
    DifferentiableAt ℝ (deriv f) z := by
  have hd : ContDiffOn ℝ 1 (deriv f) I := hf.deriv_of_isOpen hI (by norm_num)
  exact differentiableAt_of_contDiffOn hI one_ne_zero hd hz

private lemma hasDerivAt_simField_time {α μ : ℝ} {f : ℝ → ℝ} {x t : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f (simVar α x t)) :
    HasDerivAt (fun s ↦ simField α μ f x s)
      (t ^ (μ - 1) * (μ * f (simVar α x t) - α * simVar α x t * deriv f (simVar α x t))) t := by
  have htpow : HasDerivAt (fun s : ℝ ↦ s ^ μ) (μ * t ^ (μ - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have htz : HasDerivAt (fun s : ℝ ↦ simVar α x s) (x * (-α * t ^ (-α - 1))) t := by
    have hr := Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht.ne')
    simpa [simVar_apply] using hr.const_mul x
  have hfc : HasDerivAt (fun s ↦ f (simVar α x s))
      (deriv f (simVar α x t) * (x * (-α * t ^ (-α - 1)))) t :=
    (hf.hasDerivAt.comp t htz)
  have hprod := htpow.mul hfc
  refine hprod.congr_deriv ?_
  have hpow1 : t ^ μ * t ^ (-α - 1) = t ^ (μ - 1) * t ^ (-α) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  calc μ * t ^ (μ - 1) * f (simVar α x t) +
        t ^ μ * (deriv f (simVar α x t) * (x * (-α * t ^ (-α - 1))))
      = t ^ (μ - 1) * (μ * f (simVar α x t)) -
          α * deriv f (simVar α x t) * x * (t ^ μ * t ^ (-α - 1)) := by ring
    _ = t ^ (μ - 1) * (μ * f (simVar α x t)) -
          α * deriv f (simVar α x t) * x * (t ^ (μ - 1) * t ^ (-α)) := by rw [hpow1]
    _ = t ^ (μ - 1) * (μ * f (simVar α x t) - α * simVar α x t * deriv f (simVar α x t)) := by
          simp only [simVar_apply]; ring

private lemma hasDerivAt_simField_mul_space {α μ₁ μ₂ : ℝ} {f₁ f₂ : ℝ → ℝ} {x t : ℝ}
    (ht : 0 < t)
    (hf₁ : DifferentiableAt ℝ f₁ (simVar α x t))
    (hf₂ : DifferentiableAt ℝ f₂ (simVar α x t)) :
    HasDerivAt (fun w ↦ simField α μ₁ f₁ w t * simField α μ₂ f₂ w t)
      (t ^ (μ₁ + μ₂ - α) *
        (deriv f₁ (simVar α x t) * f₂ (simVar α x t) +
          f₁ (simVar α x t) * deriv f₂ (simVar α x t))) x := by
  have hz : HasDerivAt (fun w ↦ simVar α w t) (t ^ (-α)) x := by
    simpa [simVar_apply] using (hasDerivAt_id x).mul_const (t ^ (-α))
  have h1 : HasDerivAt (fun w ↦ f₁ (simVar α w t)) (deriv f₁ (simVar α x t) * t ^ (-α)) x :=
    hf₁.hasDerivAt.comp x hz
  have h2 : HasDerivAt (fun w ↦ f₂ (simVar α w t)) (deriv f₂ (simVar α x t) * t ^ (-α)) x :=
    hf₂.hasDerivAt.comp x hz
  have hmul : HasDerivAt (fun w ↦ f₁ (simVar α w t) * f₂ (simVar α w t))
      (deriv f₁ (simVar α x t) * t ^ (-α) * f₂ (simVar α x t) +
        f₁ (simVar α x t) * (deriv f₂ (simVar α x t) * t ^ (-α))) x := h1.mul h2
  have hfull : HasDerivAt (fun w ↦ simField α μ₁ f₁ w t * simField α μ₂ f₂ w t)
      ((t ^ μ₁ * t ^ μ₂) *
        (deriv f₁ (simVar α x t) * t ^ (-α) * f₂ (simVar α x t) +
          f₁ (simVar α x t) * (deriv f₂ (simVar α x t) * t ^ (-α)))) x :=
    (hmul.const_mul (t ^ μ₁ * t ^ μ₂)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by
        simp only [simField_apply]
        ring)
  refine hfull.congr_deriv ?_
  have hpow : t ^ μ₁ * t ^ μ₂ * t ^ (-α) = t ^ (μ₁ + μ₂ - α) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
  calc t ^ μ₁ * t ^ μ₂ *
        (deriv f₁ (simVar α x t) * t ^ (-α) * f₂ (simVar α x t) +
          f₁ (simVar α x t) * (deriv f₂ (simVar α x t) * t ^ (-α)))
      = (t ^ μ₁ * t ^ μ₂ * t ^ (-α)) *
          (deriv f₁ (simVar α x t) * f₂ (simVar α x t) +
            f₁ (simVar α x t) * deriv f₂ (simVar α x t)) := by ring
    _ = _ := by rw [hpow]

private lemma hasDerivAt_second_simField_mul_space {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    {α δ μ : ℝ} {σ y : ℝ → ℝ} (hmap : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar α x t ∈ I)
    (hσ : ContDiffOn ℝ 2 σ I) (hy : ContDiffOn ℝ 2 y I)
    {x t : ℝ} (hx : x ∈ U) (ht : 0 < t) :
    HasDerivAt (deriv (fun w ↦ simField α δ σ w t * simField α μ y w t))
      (t ^ (δ + μ - 2 * α) *
        (deriv (deriv σ) (simVar α x t) * y (simVar α x t) +
          2 * deriv σ (simVar α x t) * deriv y (simVar α x t) +
          σ (simVar α x t) * deriv (deriv y) (simVar α x t))) x := by
  have hev : ∀ᶠ w in nhds x,
      deriv (fun w' ↦ simField α δ σ w' t * simField α μ y w' t) w =
        t ^ (δ + μ - α) *
          (deriv σ (simVar α w t) * y (simVar α w t) +
            σ (simVar α w t) * deriv y (simVar α w t)) := by
    filter_upwards [hU.mem_nhds hx] with w hw
    have hwz : simVar α w t ∈ I := hmap w hw t ht
    have hdσ : DifferentiableAt ℝ σ (simVar α w t) :=
      differentiableAt_of_contDiffOn hI (by norm_num) hσ hwz
    have hdy : DifferentiableAt ℝ y (simVar α w t) :=
      differentiableAt_of_contDiffOn hI (by norm_num) hy hwz
    exact (hasDerivAt_simField_mul_space ht hdσ hdy).deriv
  have hxz : simVar α x t ∈ I := hmap x hx t ht
  have hdσ : DifferentiableAt ℝ σ (simVar α x t) :=
    differentiableAt_of_contDiffOn hI (by norm_num) hσ hxz
  have hdσ' : DifferentiableAt ℝ (deriv σ) (simVar α x t) :=
    differentiableAt_deriv_of_contDiffOn hI hσ hxz
  have hdy : DifferentiableAt ℝ y (simVar α x t) :=
    differentiableAt_of_contDiffOn hI (by norm_num) hy hxz
  have hdy' : DifferentiableAt ℝ (deriv y) (simVar α x t) :=
    differentiableAt_deriv_of_contDiffOn hI hy hxz
  have hz : HasDerivAt (fun w ↦ simVar α w t) (t ^ (-α)) x := by
    simpa [simVar_apply] using (hasDerivAt_id x).mul_const (t ^ (-α))
  have h1 := ((hdσ'.hasDerivAt.comp x hz).mul (hdy.hasDerivAt.comp x hz)).add
    ((hdσ.hasDerivAt.comp x hz).mul (hdy'.hasDerivAt.comp x hz))
  have hfull := (h1.const_mul (t ^ (δ + μ - α))).congr_of_eventuallyEq hev
  refine hfull.congr_deriv ?_
  have hpow : t ^ (δ + μ - α) * t ^ (-α) = t ^ (δ + μ - 2 * α) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  calc t ^ (δ + μ - α) *
        (deriv (deriv σ) (simVar α x t) * t ^ (-α) * y (simVar α x t) +
          deriv σ (simVar α x t) * (deriv y (simVar α x t) * t ^ (-α)) +
          (deriv σ (simVar α x t) * t ^ (-α) * deriv y (simVar α x t) +
            σ (simVar α x t) * (deriv (deriv y) (simVar α x t) * t ^ (-α))))
      = (t ^ (δ + μ - α) * t ^ (-α)) *
          (deriv (deriv σ) (simVar α x t) * y (simVar α x t) +
            2 * deriv σ (simVar α x t) * deriv y (simVar α x t) +
            σ (simVar α x t) * deriv (deriv y) (simVar α x t)) := by ring
    _ = _ := by rw [hpow]

/-- Scaling-exponent matching for the similarity CDR ansatz: under `x = ε^a * xbar`,
`t = ε^b * tbar` (`ε > 0, b ≠ 0, α = a / b`), the four terms of the CDR PDE scale by the common
power `ε^(b * (μ - 1))` for all `ε > 0` (at fixed `a, b, μ, γ, δ, ν`) iff
`γ = α - 1`, `δ = 2 * α - 1`, and `ν = μ - 1`. -/
theorem scalingSymmetry_exponents_iff {a b μ γ δ ν : ℝ} (hb : b ≠ 0) :
    (∀ ε : ℝ, 0 < ε →
      ε ^ (b * (μ - 1)) = ε ^ (b * (γ + μ) - a) ∧
      ε ^ (b * (μ - 1)) = ε ^ (b * (δ + μ) - 2 * a) ∧
      ε ^ (b * (μ - 1)) = ε ^ (b * ν)) ↔
    (γ = a / b - 1 ∧ δ = 2 * (a / b) - 1 ∧ ν = μ - 1) := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h 2 (by norm_num)
    have hpos2 : (0 : ℝ) < 2 := by norm_num
    have hne2 : (2 : ℝ) ≠ 1 := by norm_num
    rw [Real.rpow_right_inj hpos2 hne2] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hb]; linarith
    · field_simp [hb]; linarith
    · exact (mul_left_cancel₀ hb h3).symm
  · rintro ⟨rfl, rfl, rfl⟩ ε _
    refine ⟨?_, ?_, ?_⟩
    · congr 1; field_simp [hb]; ring
    · congr 1; field_simp [hb]; ring
    · rfl

/-- Exact scaling identity for the four terms of the CDR PDE under `(x, t) ↦ (ε^a xbar, ε^b tbar)`
when `γ = α - 1`, `δ = 2α - 1`, and `ν = μ - 1` (`α = a / b`). -/
theorem similarity_cdr_rescaled {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    {a b μ : ℝ} (hb : b ≠ 0)
    {y τ σ ρ : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hτ : ContDiffOn ℝ 1 τ I) (hσ : ContDiffOn ℝ 2 σ I)
    (hmap : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar (a / b) x t ∈ I)
    {ε xbar tbar : ℝ} (hε : 0 < ε) (ht : 0 < tbar) (hx : ε ^ a * xbar ∈ U) :
    let α := a / b
    let P := simField α μ y
    let C := simField α (α - 1) τ
    let D := simField α (2 * α - 1) σ
    let R := simField α (μ - 1) ρ
    let x := ε ^ a * xbar
    let t := ε ^ b * tbar
    deriv (fun s ↦ P x s) t -
        (-deriv (fun w ↦ C w t * P w t) x +
          deriv (deriv (fun w ↦ D w t * P w t)) x + R x t) =
      ε ^ (b * (μ - 1)) *
        (deriv (fun s ↦ P xbar s) tbar -
          (-deriv (fun w ↦ C w tbar * P w tbar) xbar +
            deriv (deriv (fun w ↦ D w tbar * P w tbar)) xbar + R xbar tbar)) := by
  intro α P C D R x t
  have hεb : 0 < ε ^ b := Real.rpow_pos_of_pos hε b
  have ht_pos : 0 < t := mul_pos hεb ht
  have hxbar_z : simVar α xbar tbar ∈ I := by
    rw [← similarityVar_scale hε ht hb]
    exact hmap x hx t ht_pos
  have hxz : simVar α x t ∈ I := hmap x hx t ht_pos
  have hdt := (hasDerivAt_simField_time (α := α) (μ := μ) ht_pos
    (differentiableAt_of_contDiffOn hI (by norm_num) hy hxz)).deriv
  have hdc := (hasDerivAt_simField_mul_space (α := α) (μ₁ := α - 1) (μ₂ := μ) ht_pos
    (differentiableAt_of_contDiffOn hI one_ne_zero hτ hxz)
    (differentiableAt_of_contDiffOn hI (by norm_num) hy hxz)).deriv
  have hdd := (hasDerivAt_second_simField_mul_space hU hI (α := α) (δ := 2 * α - 1) (μ := μ)
    hmap hσ hy hx ht_pos).deriv
  have hdt0 := (hasDerivAt_simField_time (α := α) (μ := μ) ht
    (differentiableAt_of_contDiffOn hI (by norm_num) hy hxbar_z)).deriv
  have hdc0 := (hasDerivAt_simField_mul_space (α := α) (μ₁ := α - 1) (μ₂ := μ) ht
    (differentiableAt_of_contDiffOn hI one_ne_zero hτ hxbar_z)
    (differentiableAt_of_contDiffOn hI (by norm_num) hy hxbar_z)).deriv
  have hdd0 := (hasDerivAt_second_simField_mul_space
    ((continuous_const.mul continuous_id').isOpen_preimage U hU) hI
    (α := α) (δ := 2 * α - 1) (μ := μ)
    (fun w hw s hs ↦ by
      rw [← similarityVar_scale hε hs hb]
      exact hmap (ε ^ a * w) hw (ε ^ b * s) (mul_pos hεb hs))
    hσ hy hx ht).deriv
  change deriv (fun s ↦ P x s) t -
      (-deriv (fun w ↦ C w t * P w t) x +
        deriv (deriv (fun w ↦ D w t * P w t)) x + R x t) = _
  rw [hdt, hdc, hdd, hdt0, hdc0, hdd0]
  simp only [R, simField_apply]
  have hscale : simVar α x t = simVar α xbar tbar := similarityVar_scale hε ht hb
  rw [hscale]
  have hp1 : α - 1 + μ - α = μ - 1 := by ring
  have hp2 : 2 * α - 1 + μ - 2 * α = μ - 1 := by ring
  rw [hp1, hp2]
  have hpow : t ^ (μ - 1) = ε ^ (b * (μ - 1)) * tbar ^ (μ - 1) := by
    dsimp only [t]
    rw [Real.mul_rpow hεb.le ht.le, ← Real.rpow_mul hε.le]
  rw [hpow]
  ring

/-! ### Section 2: Similarity ODE Reduction -/

/-- The similarity ordinary differential equation for `(y, τ, σ, ρ)` on domain `I ⊆ ℝ` with
exponents `α` and `μ`:
`σ y'' + (2 σ' + α z - τ) y' - (τ' + μ - σ'') y + ρ = 0`. -/
@[expose] def SatisfiesSimilarityODEOn (I : Set ℝ) (α μ : ℝ) (y τ σ ρ : ℝ → ℝ) : Prop :=
  ∀ z ∈ I,
    σ z * deriv (deriv y) z +
      (2 * deriv σ z + α * z - τ z) * deriv y z -
      (deriv τ z + μ - deriv (deriv σ) z) * y z + ρ z = 0

/-- Unfolding lemma for `SatisfiesSimilarityODEOn`. -/
lemma satisfiesSimilarityODEOn_iff (I : Set ℝ) (α μ : ℝ) (y τ σ ρ : ℝ → ℝ) :
    SatisfiesSimilarityODEOn I α μ y τ σ ρ ↔
      ∀ z ∈ I,
        σ z * deriv (deriv y) z +
          (2 * deriv σ z + α * z - τ z) * deriv y z -
          (deriv τ z + μ - deriv (deriv σ) z) * y z + ρ z = 0 :=
  Iff.rfl

private lemma cdr_residual_eq_similarityODE {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    {α μ : ℝ} {y τ σ ρ : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hτ : ContDiffOn ℝ 1 τ I) (hσ : ContDiffOn ℝ 2 σ I)
    (hmap : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar α x t ∈ I)
    {x t : ℝ} (hx : x ∈ U) (ht : 0 < t) :
    let P := simField α μ y
    let C := simField α (α - 1) τ
    let D := simField α (2 * α - 1) σ
    let R := simField α (μ - 1) ρ
    let z := simVar α x t
    deriv (fun s ↦ P x s) t -
        (-deriv (fun w ↦ C w t * P w t) x +
          deriv (deriv (fun w ↦ D w t * P w t)) x + R x t) =
      -t ^ (μ - 1) *
        (σ z * deriv (deriv y) z +
          (2 * deriv σ z + α * z - τ z) * deriv y z -
          (deriv τ z + μ - deriv (deriv σ) z) * y z + ρ z) := by
  intro P C D R z
  have hzI : z ∈ I := hmap x hx t ht
  have hdt := (hasDerivAt_simField_time (α := α) (μ := μ) ht
    (differentiableAt_of_contDiffOn hI (by norm_num) hy hzI)).deriv
  have hdc := (hasDerivAt_simField_mul_space (α := α) (μ₁ := α - 1) (μ₂ := μ) ht
    (differentiableAt_of_contDiffOn hI one_ne_zero hτ hzI)
    (differentiableAt_of_contDiffOn hI (by norm_num) hy hzI)).deriv
  have hdd := (hasDerivAt_second_simField_mul_space hU hI (α := α) (δ := 2 * α - 1) (μ := μ)
    hmap hσ hy hx ht).deriv
  change deriv (fun s ↦ P x s) t -
      (-deriv (fun w ↦ C w t * P w t) x +
        deriv (deriv (fun w ↦ D w t * P w t)) x + R x t) = _
  rw [hdt, hdc, hdd]
  simp only [R, simField_apply]
  have hp1 : α - 1 + μ - α = μ - 1 := by ring
  have hp2 : 2 * α - 1 + μ - 2 * α = μ - 1 := by ring
  rw [hp1, hp2]
  change _ = -t ^ (μ - 1) *
      (σ z * deriv (deriv y) z +
        (2 * deriv σ z + α * z - τ z) * deriv y z -
        (deriv τ z + μ - deriv (deriv σ) z) * y z + ρ z)
  ring

/-- **Similarity reduction theorem (ODE to PDE)**: if `(y, τ, σ, ρ)` satisfies the similarity
ODE on `I` and `(x, t) ↦ x * t^(-α)` maps `U × (0, ∞)` into `I`, then the similarity fields
`(P, C, D, R)` satisfy the 1D CDR PDE on `U × (0, ∞)`. -/
theorem satisfiesCDROn_similarity {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    {α μ : ℝ} {y τ σ ρ : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hτ : ContDiffOn ℝ 1 τ I) (hσ : ContDiffOn ℝ 2 σ I)
    (hmap : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar α x t ∈ I)
    (hODE : SatisfiesSimilarityODEOn I α μ y τ σ ρ) :
    SatisfiesCDROn U (simField α μ y) (simField α (α - 1) τ)
      (simField α (2 * α - 1) σ) (simField α (μ - 1) ρ) := by
  intro x hx t ht
  have hzI : simVar α x t ∈ I := hmap x hx t ht
  have ht_pos : 0 < t := ht
  have hdt := hasDerivAt_simField_time (α := α) (μ := μ) ht_pos
    (differentiableAt_of_contDiffOn hI (by norm_num) hy hzI)
  have hdc := hasDerivAt_simField_mul_space (α := α) (μ₁ := α - 1) (μ₂ := μ) ht_pos
    (differentiableAt_of_contDiffOn hI one_ne_zero hτ hzI)
    (differentiableAt_of_contDiffOn hI (by norm_num) hy hzI)
  have hdd1 := hasDerivAt_simField_mul_space (α := α) (μ₁ := 2 * α - 1) (μ₂ := μ) ht_pos
    (differentiableAt_of_contDiffOn hI (by norm_num) hσ hzI)
    (differentiableAt_of_contDiffOn hI (by norm_num) hy hzI)
  have hdd2 := hasDerivAt_second_simField_mul_space hU hI (α := α) (δ := 2 * α - 1) (μ := μ)
    hmap hσ hy hx ht_pos
  have hres := cdr_residual_eq_similarityODE hU hI (α := α) (μ := μ) (ρ := ρ)
    hy hτ hσ hmap hx ht_pos
  have hzero : σ (simVar α x t) * deriv (deriv y) (simVar α x t) +
      (2 * deriv σ (simVar α x t) + α * simVar α x t - τ (simVar α x t)) *
        deriv y (simVar α x t) -
      (deriv τ (simVar α x t) + μ - deriv (deriv σ) (simVar α x t)) * y (simVar α x t) +
      ρ (simVar α x t) = 0 := hODE _ hzI
  dsimp only at hres
  rw [hzero, mul_zero] at hres
  refine ⟨hdt.differentiableAt, hdc.differentiableAt, hdd1.differentiableAt,
    hdd2.differentiableAt, sub_eq_zero.mp hres⟩

/-- **Converse similarity reduction (PDE to ODE)**: if the similarity fields `(P, C, D, R)`
satisfy the 1D CDR PDE on `U × (0, ∞)` and `(x, t) ↦ x * t^(-α)` surjects `U × (0, ∞)` onto `I`,
then `(y, τ, σ, ρ)` satisfies the similarity ODE on `I`. -/
theorem satisfiesSimilarityODEOn_of_cdr {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    {α μ : ℝ} {y τ σ ρ : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hτ : ContDiffOn ℝ 1 τ I) (hσ : ContDiffOn ℝ 2 σ I)
    (hmap : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar α x t ∈ I)
    (hsurj : ∀ z ∈ I, ∃ x ∈ U, ∃ t ∈ Ioi (0 : ℝ), simVar α x t = z)
    (hCDR : SatisfiesCDROn U (simField α μ y) (simField α (α - 1) τ)
      (simField α (2 * α - 1) σ) (simField α (μ - 1) ρ)) :
    SatisfiesSimilarityODEOn I α μ y τ σ ρ := by
  intro z hz
  obtain ⟨x, hx, t, ht, rfl⟩ := hsurj z hz
  have hres := cdr_residual_eq_similarityODE hU hI (α := α) (μ := μ) (ρ := ρ)
    hy hτ hσ hmap hx ht
  obtain ⟨_, _, _, _, hpde⟩ := hCDR x hx t ht
  have hzero : deriv (fun s ↦ simField α μ y x s) t -
      (-deriv (fun w ↦ simField α (α - 1) τ w t * simField α μ y w t) x +
        deriv (deriv (fun w ↦ simField α (2 * α - 1) σ w t *
          simField α μ y w t)) x + simField α (μ - 1) ρ x t) = 0 :=
    sub_eq_zero.mpr hpde
  dsimp only at hres
  rw [hzero] at hres
  have htp : -t ^ (μ - 1) ≠ 0 := neg_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne'
  exact (mul_eq_zero.mp hres.symm).resolve_left htp

/-! ### Section 3: Specialization `μ = -α` and `τ = 2σ' + α z` -/

/-- The specialized similarity convection profile `τ(z) = 2 σ'(z) + α z`. -/
@[expose] noncomputable def tauSpecial (α : ℝ) (σ : ℝ → ℝ) (z : ℝ) : ℝ :=
  2 * deriv σ z + α * z

/-- Definition lemma for `tauSpecial`. -/
@[simp]
lemma tauSpecial_apply (α : ℝ) (σ : ℝ → ℝ) (z : ℝ) :
    tauSpecial α σ z = 2 * deriv σ z + α * z := rfl

/-- Regularity of `tauSpecial α σ` on an open set where `σ` is `C²`. -/
lemma tauSpecial_contDiffOn {I : Set ℝ} (hI : IsOpen I) (α : ℝ) {σ : ℝ → ℝ}
    (hσ : ContDiffOn ℝ 2 σ I) : ContDiffOn ℝ 1 (tauSpecial α σ) I := by
  have hd : ContDiffOn ℝ 1 (deriv σ) I := hσ.deriv_of_isOpen hI (by norm_num)
  exact (contDiffOn_const.mul hd).add (contDiffOn_const.mul contDiffOn_id)

/-- First derivative of `tauSpecial α σ` at a point `z ∈ I` where `σ` is `C²`. -/
lemma deriv_tauSpecial {I : Set ℝ} (hI : IsOpen I) (α : ℝ) {σ : ℝ → ℝ}
    (hσ : ContDiffOn ℝ 2 σ I) {z : ℝ} (hz : z ∈ I) :
    deriv (tauSpecial α σ) z = 2 * deriv (deriv σ) z + α := by
  have hd : DifferentiableAt ℝ (deriv σ) z := differentiableAt_deriv_of_contDiffOn hI hσ hz
  have hder : HasDerivAt (tauSpecial α σ) (2 * deriv (deriv σ) z + α) z := by
    have h1 := hd.hasDerivAt.const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun w : ℝ ↦ α * w) α z := by
      simpa using (hasDerivAt_id z).const_mul α
    exact h1.fun_add h2
  exact hder.deriv

/-- Under `μ = -α` and `τ = 2 σ' + α z`, the similarity ODE simplifies to
`σ y'' - σ'' y + ρ = 0`. -/
theorem similarityODE_special_iff {I : Set ℝ} (hI : IsOpen I) (α : ℝ) {y σ ρ : ℝ → ℝ}
    (hσ : ContDiffOn ℝ 2 σ I) :
    SatisfiesSimilarityODEOn I α (-α) y (tauSpecial α σ) σ ρ ↔
      ∀ z ∈ I, σ z * deriv (deriv y) z - deriv (deriv σ) z * y z + ρ z = 0 := by
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hz' := h z hz
    rw [tauSpecial_apply, deriv_tauSpecial hI α hσ hz] at hz'
    linear_combination hz'
  · have hz' := h z hz
    rw [tauSpecial_apply, deriv_tauSpecial hI α hσ hz]
    linear_combination hz'

/-- Where `σ(z) ≠ 0`, `σ y'' - σ'' y + ρ = 0` is equivalent to `-y'' + (σ'' / σ) y - ρ / σ = 0`. -/
theorem similarityODE_special_div_iff {I : Set ℝ} (hI : IsOpen I) (α : ℝ) {y σ ρ : ℝ → ℝ}
    (hσ : ContDiffOn ℝ 2 σ I) (hσ_ne : ∀ z ∈ I, σ z ≠ 0) :
    SatisfiesSimilarityODEOn I α (-α) y (tauSpecial α σ) σ ρ ↔
      ∀ z ∈ I, -deriv (deriv y) z + (deriv (deriv σ) z / σ z) * y z - ρ z / σ z = 0 := by
  rw [similarityODE_special_iff hI α hσ]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hs : σ z ≠ 0 := hσ_ne z hz
    have h0 := h z hz
    field_simp [hs]
    linarith
  · have hs : σ z ≠ 0 := hσ_ne z hz
    have h0 := h z hz
    have h1 := congrArg (· * σ z) h0
    field_simp [hs] at h1
    linarith

/-- For `ρ = 0` (the Fokker--Planck case), choosing `y = σ` solves the specialized similarity ODE
and yields an exact Fokker--Planck CDR solution with zero reaction term `R = 0`. -/
theorem fokkerPlanck_self_satisfiesCDROn {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    (α : ℝ) {σ : ℝ → ℝ} (hσ : ContDiffOn ℝ 2 σ I)
    (hmap : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar α x t ∈ I) :
    SatisfiesCDROn U (simField α (-α) σ) (simField α (α - 1) (tauSpecial α σ))
      (simField α (2 * α - 1) σ) (fun _ _ ↦ 0) := by
  have hODE : SatisfiesSimilarityODEOn I α (-α) σ (tauSpecial α σ) σ 0 := by
    rw [similarityODE_special_iff hI α hσ]
    intro z _; simp only [Pi.zero_apply]; ring
  have hCDR := satisfiesCDROn_similarity hU hI hσ (tauSpecial_contDiffOn hI α hσ) hσ hmap hODE
  have hR : simField α (-α - 1) (0 : ℝ → ℝ) = fun _ _ ↦ 0 := by
    ext x t
    simp [simField_apply]
  rw [← hR]
  exact hCDR

/-- For `ρ = -Φ * y`, the divided similarity ODE takes the form
`-y'' + ((σ'' + Φ) / σ) y = 0`. -/
theorem similarityODE_phi_iff {I : Set ℝ} (hI : IsOpen I) (α : ℝ) {y σ Φ : ℝ → ℝ}
    (hσ : ContDiffOn ℝ 2 σ I) (hσ_ne : ∀ z ∈ I, σ z ≠ 0) :
    SatisfiesSimilarityODEOn I α (-α) y (tauSpecial α σ) σ (fun z ↦ -Φ z * y z) ↔
      ∀ z ∈ I, -deriv (deriv y) z + ((deriv (deriv σ) z + Φ z) / σ z) * y z = 0 := by
  rw [similarityODE_special_div_iff hI α hσ hσ_ne]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have h0 := h z hz
    have hs := hσ_ne z hz
    field_simp [hs] at h0 ⊢
    linarith
  · have h0 := h z hz
    have hs := hσ_ne z hz
    field_simp [hs] at h0 ⊢
    linarith

/-- A `C²` function `y` solves the 1D stationary Schroedinger equation `-y'' + (V - E) y = 0` on
`I ⊆ ℝ`. -/
@[expose] def IsSchrodingerSolOn (I : Set ℝ) (V : ℝ → ℝ) (E : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 y I ∧ ∀ z ∈ I, -deriv (deriv y) z + (V z - E) * y z = 0

/-- Unfolding lemma for `IsSchrodingerSolOn`. -/
lemma isSchrodingerSolOn_iff (I : Set ℝ) (V : ℝ → ℝ) (E : ℝ) (y : ℝ → ℝ) :
    IsSchrodingerSolOn I V E y ↔
      ContDiffOn ℝ 2 y I ∧ ∀ z ∈ I, -deriv (deriv y) z + (V z - E) * y z = 0 :=
  Iff.rfl

/-- A `C²` function `σ` solves the inhomogeneous Schroedinger equation
`-σ'' + (V - E) σ - Φ = 0` on `I ⊆ ℝ`. -/
@[expose] def IsForcedSchrodingerSolOn (I : Set ℝ) (V : ℝ → ℝ) (E : ℝ) (Φ σ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 σ I ∧ ∀ z ∈ I, -deriv (deriv σ) z + (V z - E) * σ z - Φ z = 0

/-- Unfolding lemma for `IsForcedSchrodingerSolOn`. -/
lemma isForcedSchrodingerSolOn_iff (I : Set ℝ) (V : ℝ → ℝ) (E : ℝ) (Φ σ : ℝ → ℝ) :
    IsForcedSchrodingerSolOn I V E Φ σ ↔
      ContDiffOn ℝ 2 σ I ∧ ∀ z ∈ I, -deriv (deriv σ) z + (V z - E) * σ z - Φ z = 0 :=
  Iff.rfl

/-- Adding a constant `c` to the potential shifts the Schroedinger eigenvalue by `c`. -/
lemma isSchrodingerSolOn_add_const_iff (I : Set ℝ) (V : ℝ → ℝ) (E c : ℝ) (y : ℝ → ℝ) :
    IsSchrodingerSolOn I (fun z ↦ V z + c) (E + c) y ↔ IsSchrodingerSolOn I V E y := by
  simp [IsSchrodingerSolOn, add_sub_add_right_eq_sub]

/-- Any `C²` solution pair `(y, σ)` to `-y'' + (V - E) y = 0` and `-σ'' + (V - E) σ - Φ = 0`
yields an exact solution to the similarity CDR PDE with `μ = -α`, `τ = 2σ' + α z`, and
`ρ = -Φ y` (without requiring `σ ≠ 0`). -/
theorem satisfiesCDROn_of_schrodingerPair {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    (α : ℝ) {V Φ y σ : ℝ → ℝ} {E : ℝ}
    (hy : IsSchrodingerSolOn I V E y) (hσ : IsForcedSchrodingerSolOn I V E Φ σ)
    (hmap : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar α x t ∈ I) :
    SatisfiesCDROn U (simField α (-α) y) (simField α (α - 1) (tauSpecial α σ))
      (simField α (2 * α - 1) σ) (simField α (-(α + 1)) (fun z ↦ -Φ z * y z)) := by
  have hODE : SatisfiesSimilarityODEOn I α (-α) y (tauSpecial α σ) σ (fun z ↦ -Φ z * y z) := by
    rw [similarityODE_special_iff hI α hσ.1]
    intro z hz
    have h1 := hy.2 z hz
    have h2 := hσ.2 z hz
    linear_combination -σ z * h1 + y z * h2
  have hCDR := satisfiesCDROn_similarity hU hI hy.1 (tauSpecial_contDiffOn hI α hσ.1) hσ.1
    hmap hODE
  have hexp : -α - 1 = -(α + 1) := by ring
  rw [← hexp]
  exact hCDR

/-! ### Section 4: Constant Source Proportionality `Φ(z) = σ(z) ΔE` -/

/-- When `Φ(z) = σ(z) * ΔE`, the forced Schroedinger equation for `σ` is the eigenvalue equation
`-σ'' + (V - (E + ΔE)) σ = 0`. -/
lemma isForcedSchrodingerSolOn_constShift_iff (I : Set ℝ) (V : ℝ → ℝ) (E ΔE : ℝ)
    (σ : ℝ → ℝ) :
    IsForcedSchrodingerSolOn I V E (fun z ↦ σ z * ΔE) σ ↔
      IsSchrodingerSolOn I V (E + ΔE) σ := by
  simp only [IsForcedSchrodingerSolOn, IsSchrodingerSolOn]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  constructor <;> intro h <;> linear_combination h

/-- **Section 4 exact CDR solution**: given two eigenpairs `(uₙ, Eₙ)` and `(uₘ, Eₘ)` of the same
Schroedinger potential `V` on `I`, setting
* `D(x, t) = t^(2α - 1) uₘ(z)`,
* `C(x, t) = t^(α - 1) (2 uₘ'(z) + α z)`,
* `R(x, t) = -t^(-(α + 1)) (Eₘ - Eₙ) uₘ(z) uₙ(z)`,
* `P(x, t) = t^(-α) uₙ(z)`,
yields an exact solution of the 1D CDR PDE on `U × (0, ∞)`. -/
theorem cdrEigenpair_satisfiesCDROn {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    (α : ℝ) {V u_n u_m : ℝ → ℝ} {E_n E_m : ℝ}
    (hn : IsSchrodingerSolOn I V E_n u_n) (hm : IsSchrodingerSolOn I V E_m u_m)
    (hmap : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar α x t ∈ I) :
    SatisfiesCDROn U
      (fun x t ↦ t ^ (-α) * u_n (simVar α x t))
      (fun x t ↦ t ^ (α - 1) * (2 * deriv u_m (simVar α x t) + α * simVar α x t))
      (fun x t ↦ t ^ (2 * α - 1) * u_m (simVar α x t))
      (fun x t ↦ -t ^ (-(α + 1)) * (E_m - E_n) * u_m (simVar α x t) * u_n (simVar α x t)) := by
  have hm' : IsForcedSchrodingerSolOn I V E_n (fun z ↦ u_m z * (E_m - E_n)) u_m := by
    rw [isForcedSchrodingerSolOn_constShift_iff, add_sub_cancel]
    exact hm
  have hCDR := satisfiesCDROn_of_schrodingerPair hU hI α hn hm' hmap
  have hP : simField α (-α) u_n = fun x t ↦ t ^ (-α) * u_n (simVar α x t) := rfl
  have hC : simField α (α - 1) (tauSpecial α u_m) =
      fun x t ↦ t ^ (α - 1) * (2 * deriv u_m (simVar α x t) + α * simVar α x t) := rfl
  have hD : simField α (2 * α - 1) u_m = fun x t ↦ t ^ (2 * α - 1) * u_m (simVar α x t) := rfl
  have hR : simField α (-(α + 1)) (fun z ↦ -(u_m z * (E_m - E_n)) * u_n z) =
      fun x t ↦ -t ^ (-(α + 1)) * (E_m - E_n) * u_m (simVar α x t) * u_n (simVar α x t) := by
    ext x t
    simp only [simField_apply]
    ring
  rw [hP, hC, hD, hR] at hCDR
  exact hCDR

/-- Interchange symmetry `(m, n) ↦ (n, m)` of the Section 4 exact CDR construction. -/
theorem cdrEigenpair_swap_satisfiesCDROn {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    (α : ℝ) {V u_n u_m : ℝ → ℝ} {E_n E_m : ℝ}
    (hn : IsSchrodingerSolOn I V E_n u_n) (hm : IsSchrodingerSolOn I V E_m u_m)
    (hmap : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar α x t ∈ I) :
    SatisfiesCDROn U
      (fun x t ↦ t ^ (-α) * u_m (simVar α x t))
      (fun x t ↦ t ^ (α - 1) * (2 * deriv u_n (simVar α x t) + α * simVar α x t))
      (fun x t ↦ t ^ (2 * α - 1) * u_n (simVar α x t))
      (fun x t ↦ -t ^ (-(α + 1)) * (E_n - E_m) * u_n (simVar α x t) * u_m (simVar α x t)) :=
  cdrEigenpair_satisfiesCDROn hU hI α hm hn hmap

/-- When `Eₘ = Eₙ` (`ΔE = 0`), the Section 4 reaction term vanishes identically and taking
`y = σ = uₙ` recovers the Fokker--Planck case. -/
theorem cdrEigenpair_reaction_eq_zero {α : ℝ} {u_n u_m : ℝ → ℝ} {E_n E_m : ℝ}
    (hE : E_m = E_n) (x t : ℝ) :
    -t ^ (-(α + 1)) * (E_m - E_n) * u_m (simVar α x t) * u_n (simVar α x t) = 0 := by
  subst hE
  simp

end Papers.arxiv_2409_09503

end
