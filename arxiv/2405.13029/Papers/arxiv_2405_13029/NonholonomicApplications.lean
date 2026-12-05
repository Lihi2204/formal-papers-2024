module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "Equations of motion
   for general nonholonomic systems from the d'Alembert principle via an algebraic method",
   arXiv:2405.13029 (v1), https://arxiv.org/abs/2405.13029. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13029.LagrangianCoordinates
public import Papers.arxiv_2405_13029.LinearAlgebra
public import Papers.arxiv_2405_13029.TranspositionalCalculus

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Nonlinear Nonholonomic Constraints, Proposition 3, Proposition 4, and Vakonomic Comparison

This module formalizes Sections 3 and 4 (`main.tex:643–1011`) of Federico Talamucci's paper
*Equations of motion for general nonholonomic systems from the d'Alembert principle via an
algebraic method* (`arXiv:2405.13029v1`), specializing the algebraic framework to nonlinear
nonholonomic constraints `Ψ_ν(r, ṙ, t) = 0` and their generalized-coordinate pullbacks
`g_ν(q, q̇, t) = 0`, and comparing Četaev and vakonomic equations of motion.

## Main declarations

- `Papers.arxiv_2405_13029.cetaevVariationCartesian`,
  `Papers.arxiv_2405_13029.vakonomicVariationCartesian`,
  `Papers.arxiv_2405_13029.cetaevVariationCoord`, and
  `Papers.arxiv_2405_13029.vakonomicVariationCoord`: Četaev variations `δ^{(c)}` and vakonomic
  variations `δ^{(v)}` in physical and generalized coordinates (`(deltavc)`, `(deltavclagr)`).
- `Papers.arxiv_2405_13029.pullbackConstraint`,
  `Papers.arxiv_2405_13029.pullback_partial_q`,
  `Papers.arxiv_2405_13029.pullback_partial_qdot`, and
  `Papers.arxiv_2405_13029.variation_coordinate_invariance`: Chain-rule identities `(relgrad)`
  and coordinate invariance `δ^{(c)} Ψ_ν = δ^{(c)} g_ν`, `δ^{(v)} Ψ_ν = δ^{(v)} g_ν`.
- `Papers.arxiv_2405_13029.prop3_cetaev_equations`,
  `Papers.arxiv_2405_13029.prop3_vakonomic_equations`, and
  `Papers.arxiv_2405_13029.prop3_equivalence_when_both_hold`: Proposition 3 (`main.tex:802–807`),
  deriving `(eqs)` and proving equivalence of Četaev and generalized vakonomic equations when
  both `δ^{(c)} g_ν = 0` and `δ^{(v)} g_ν = 0` hold.
- `Papers.arxiv_2405_13029.prop4_zero1lagr_iff_zero2lagr`: Proposition 4
  (`\label{zero1lagr,zero2lagr}`, `main.tex:830–842`).
- `Papers.arxiv_2405_13029.linear_kinematic_cetaev_iff`,
  `Papers.arxiv_2405_13029.caseB1_classical_vakonomic_eq`,
  `Papers.arxiv_2405_13029.modifiedLagrangianDerivCoord`,
  `Papers.arxiv_2405_13029.eqsb2_iff_eqsb2d1`,
  `Papers.arxiv_2405_13029.caseB2_reconciliation_with_cetaev`,
  `Papers.arxiv_2405_13029.d10_does_not_imply_componentwise_zero`, and
  `Papers.arxiv_2405_13029.ignorable_coord_caseB2_consistency`: Section 4 comparisons
  (`(eqsb1)`, `(eqsb2)`, `(eqsb2d1)`, `(dj1)`, `(dj)`, `(wp)`, `(d10)`, `(eqsb2ridotte)`).

## Source correspondence

- `main.tex:648–753`: `cetaevVariationCartesian`,
  `vakonomicVariationCartesian`, `pullbackConstraint`, `pullback_partial_q`,
  `pullback_partial_qdot`, `variation_coordinate_invariance`, `pullback_vel_jacobian_full_rank`.
- `main.tex:777–807` (Proposition 3): `prop3_cetaev_equations`,
  `prop3_vakonomic_equations`, `prop3_equivalence_when_both_hold`.
- `main.tex:830–842` (Proposition 4):
  `prop4_zero1lagr_iff_zero2lagr`.
- `main.tex:861–1010`:
  `linear_kinematic_cetaev_iff`, `caseB1_classical_vakonomic_eq`, `modifiedLagrangianDerivCoord`,
  `eqsb2_iff_eqsb2d1`, `eqs_right_iff_dj`, `caseB2_reconciliation_with_cetaev`,
  `d10_does_not_imply_componentwise_zero`, `ignorable_coord_cetaev_momentum`,
  `ignorable_coord_caseB2_consistency`.

## Formalization Notes

- `main.tex:677` omits `+ y₁` on the first line of `(eq2expl)` (present on the second line
  `main.tex:682`); formalized with `+ y₁` in both forms.
- `main.tex:1007–1008` misprints the ignorable-coordinate consistency relation as
  `p̄_j = ∑_{h=1}^n (g_ν - ∑_{h=1}^κ (∂g_ν / ∂q̇_h) ω_{h,j})`; formalized via the repaired identity
  `0 = -∑_{ν=1}^κ μ_ν * 𝒟_1^{(q_j)} g_ν` (`ignorable_coord_caseB2_consistency`).
-/

public section

namespace Papers.arxiv_2405_13029

open Matrix

section PullbackAndVariations

variable {κ m n : ℕ}

/-- Četaev variation `δ^{(c)} Ψ = ∇_{ṙ} Ψ · δr` in physical coordinates (`(deltavc)`,
`main.tex:659`). -/
def cetaevVariationCartesian (gradRdot δr : Fin m → ℝ) : ℝ :=
  dotProduct gradRdot δr

@[simp]
theorem cetaevVariationCartesian_def (gradRdot δr : Fin m → ℝ) :
    cetaevVariationCartesian gradRdot δr = dotProduct gradRdot δr := by
  unfold cetaevVariationCartesian
  rfl

/-- Vakonomic variation `δ^{(v)} Ψ = ∇_r Ψ · δr + ∇_{ṙ} Ψ · δṙ` in physical coordinates
(`(deltavc)`, `main.tex:660–662`). -/
def vakonomicVariationCartesian (gradR gradRdot δr δrdot : Fin m → ℝ) : ℝ :=
  dotProduct gradR δr + dotProduct gradRdot δrdot

@[simp]
theorem vakonomicVariationCartesian_def (gradR gradRdot δr δrdot : Fin m → ℝ) :
    vakonomicVariationCartesian gradR gradRdot δr δrdot =
      dotProduct gradR δr + dotProduct gradRdot δrdot := by
  unfold vakonomicVariationCartesian
  rfl

/-- Četaev variation `δ^{(c)} g = ∑ j, (∂g / ∂q̇_j) * δq_j` in generalized coordinates
(`(deltavclagr)`, `main.tex:726`). -/
def cetaevVariationCoord (dgDqdot δq : Fin n → ℝ) : ℝ :=
  dotProduct dgDqdot δq

@[simp]
theorem cetaevVariationCoord_def (dgDqdot δq : Fin n → ℝ) :
    cetaevVariationCoord dgDqdot δq = dotProduct dgDqdot δq := by
  unfold cetaevVariationCoord
  rfl

/-- Vakonomic variation `δ^{(v)} g = ∑ j, (∂g / ∂q_j) * δq_j + ∑ j, (∂g / ∂q̇_j) * δq̇_j`
in generalized coordinates (`(deltavclagr)`, `main.tex:727–728`). -/
def vakonomicVariationCoord (dgDq dgDqdot δq δqdot : Fin n → ℝ) : ℝ :=
  dotProduct dgDq δq + dotProduct dgDqdot δqdot

@[simp]
theorem vakonomicVariationCoord_def (dgDq dgDqdot δq δqdot : Fin n → ℝ) :
    vakonomicVariationCoord dgDq dgDqdot δq δqdot =
      dotProduct dgDq δq + dotProduct dgDqdot δqdot := by
  unfold vakonomicVariationCoord
  rfl

/-- Pullback constraint `g(q, q̇, t) = Ψ(r(q, t), ṙ(q, q̇, t), t)` (`(gvinc)`,
`main.tex:708–709`). -/
noncomputable def pullbackConstraint (Ψ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (r : (Fin n → ℝ) → ℝ → Fin m → ℝ) (q qdot : Fin n → ℝ) (t : ℝ) : ℝ :=
  Ψ (r q t) (inducedVel r q qdot t) t

@[simp]
theorem pullbackConstraint_apply (Ψ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (r : (Fin n → ℝ) → ℝ → Fin m → ℝ) (q qdot : Fin n → ℝ) (t : ℝ) :
    pullbackConstraint Ψ r q qdot t = Ψ (r q t) (inducedVel r q qdot t) t := by
  unfold pullbackConstraint
  rfl

private lemma prod_cartesian_decomp (dx dv : Fin m → ℝ) :
    (dx, dv) =
      (∑ i : Fin m,
        dx i • ContinuousLinearMap.inl ℝ (Fin m → ℝ) (Fin m → ℝ) (Pi.single i 1)) +
      (∑ i : Fin m,
        dv i • ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin m → ℝ) (Pi.single i 1)) := by
  have hdx : dx = ∑ i : Fin m, dx i • Pi.single i 1 := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hdv : dv = ∑ i : Fin m, dv i • Pi.single i 1 := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    (dx, dv) = ContinuousLinearMap.inl ℝ (Fin m → ℝ) (Fin m → ℝ) dx +
        ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin m → ℝ) dv := by
      ext <;> simp
    _ = (∑ i : Fin m,
          dx i • ContinuousLinearMap.inl ℝ (Fin m → ℝ) (Fin m → ℝ) (Pi.single i 1)) +
        (∑ i : Fin m,
          dv i • ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin m → ℝ) (Pi.single i 1)) := by
      conv_lhs => rw [hdx, hdv]
      rw [map_sum, map_sum]
      simp only [map_smul]

/-- **Chain rule for `∂g / ∂q_j` (`(relgrad)`, `main.tex:736–742`)**:
`∂g / ∂q_j = ∇_r Ψ · (∂r / ∂q_j) + ∇_{ṙ} Ψ · (∂ṙ / ∂q_j)`. -/
theorem pullback_partial_q (Ψ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (r : (Fin n → ℝ) → ℝ → Fin m → ℝ) (q qdot : Fin n → ℝ) (t : ℝ)
    (hΨ : DifferentiableAt ℝ (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ Ψ p.1 p.2 t)
      (r q t, inducedVel r q qdot t))
    (hr : DifferentiableAt ℝ (fun q' : Fin n → ℝ ↦ r q' t) q)
    (hrdot : DifferentiableAt ℝ (fun q' : Fin n → ℝ ↦ inducedVel r q' qdot t) q)
    (j : Fin n) :
    fderiv ℝ (fun q' ↦ pullbackConstraint Ψ r q' qdot t) q (Pi.single j 1) =
      dotProduct (fun i ↦ fderiv ℝ (fun x ↦ Ψ x (inducedVel r q qdot t) t) (r q t)
        (Pi.single i 1)) ((coordJac r q t)ᵀ j) +
      dotProduct (fun i ↦ fderiv ℝ (fun v ↦ Ψ (r q t) v t) (inducedVel r q qdot t)
        (Pi.single i 1)) (fun i ↦ fderiv ℝ (fun q' ↦ inducedVel r q' qdot t i) q
        (Pi.single j 1)) := by
  let f : (Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦ Ψ p.1 p.2 t
  let x₀ : Fin m → ℝ := r q t
  let v₀ : Fin m → ℝ := inducedVel r q qdot t
  have hcomp : HasFDerivAt (f ∘ fun q' ↦ (r q' t, inducedVel r q' qdot t))
      ((fderiv ℝ f (x₀, v₀)).comp ((fderiv ℝ (fun q' ↦ r q' t) q).prod
        (fderiv ℝ (fun q' ↦ inducedVel r q' qdot t) q))) q :=
    HasFDerivAt.comp q hΨ.hasFDerivAt (hr.hasFDerivAt.prodMk hrdot.hasFDerivAt)
  change fderiv ℝ (f ∘ fun q' ↦ (r q' t, inducedVel r q' qdot t)) q (Pi.single j 1) = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  let dx : Fin m → ℝ := fderiv ℝ (fun q' ↦ r q' t) q (Pi.single j 1)
  let dv : Fin m → ℝ := fderiv ℝ (fun q' ↦ inducedVel r q' qdot t) q (Pi.single j 1)
  change fderiv ℝ f (x₀, v₀) (dx, dv) = _
  rw [prod_cartesian_decomp dx dv, map_add, map_sum, map_sum]
  simp only [dotProduct, Matrix.transpose_apply, coordJac_apply, map_smul, smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hx_comp : HasFDerivAt (fun x : Fin m → ℝ ↦ f (x, v₀))
        ((fderiv ℝ f (x₀, v₀)).comp
          ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod 0)) x₀ :=
      HasFDerivAt.comp (g := f) (f := fun x : Fin m → ℝ ↦ (x, v₀)) x₀
        hΨ.hasFDerivAt ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const v₀ x₀))
    have hdxi : dx i = fderiv ℝ (fun q' ↦ r q' t i) q (Pi.single j 1) := by
      have hi : HasFDerivAt (fun q' ↦ r q' t i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
            (fderiv ℝ (fun q' ↦ r q' t) q)) q :=
        HasFDerivAt.comp q
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt
          hr.hasFDerivAt
      rw [hi.fderiv]
      rfl
    change dx i * fderiv ℝ f (x₀, v₀)
        (ContinuousLinearMap.inl ℝ (Fin m → ℝ) (Fin m → ℝ) (Pi.single i 1)) =
      fderiv ℝ (fun x ↦ f (x, v₀)) x₀ (Pi.single i 1) *
        fderiv ℝ (fun q' ↦ r q' t i) q (Pi.single j 1)
    rw [hx_comp.fderiv, hdxi, mul_comm]
    rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv_comp : HasFDerivAt (fun v : Fin m → ℝ ↦ f (x₀, v))
        ((fderiv ℝ f (x₀, v₀)).comp
          ((0 : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)).prod
            (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) v₀ :=
      HasFDerivAt.comp (g := f) (f := fun v : Fin m → ℝ ↦ (x₀, v)) v₀
        hΨ.hasFDerivAt ((hasFDerivAt_const x₀ v₀).prodMk (hasFDerivAt_id v₀))
    have hdvi : dv i = fderiv ℝ (fun q' ↦ inducedVel r q' qdot t i) q (Pi.single j 1) := by
      have hi : HasFDerivAt (fun q' ↦ inducedVel r q' qdot t i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
            (fderiv ℝ (fun q' ↦ inducedVel r q' qdot t) q)) q :=
        HasFDerivAt.comp q
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt
          hrdot.hasFDerivAt
      rw [hi.fderiv]
      rfl
    change dv i * fderiv ℝ f (x₀, v₀)
        (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin m → ℝ) (Pi.single i 1)) =
      fderiv ℝ (fun v ↦ f (x₀, v)) v₀ (Pi.single i 1) *
        fderiv ℝ (fun q' ↦ inducedVel r q' qdot t i) q (Pi.single j 1)
    rw [hv_comp.fderiv, hdvi, mul_comm]
    rfl

/-- **Chain rule for `∂g / ∂q̇_j` (`(relgrad)`, `main.tex:745–751`)**:
`∂g / ∂q̇_j = ∇_{ṙ} Ψ · (∂r / ∂q_j)`. -/
theorem pullback_partial_qdot (Ψ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (r : (Fin n → ℝ) → ℝ → Fin m → ℝ) (q qdot : Fin n → ℝ) (t : ℝ)
    (hΨ : DifferentiableAt ℝ (fun v : Fin m → ℝ ↦ Ψ (r q t) v t) (inducedVel r q qdot t))
    (hrdot : DifferentiableAt ℝ (fun v : Fin n → ℝ ↦ inducedVel r q v t) qdot)
    (j : Fin n) :
    fderiv ℝ (fun v ↦ pullbackConstraint Ψ r q v t) qdot (Pi.single j 1) =
      dotProduct (fun i ↦ fderiv ℝ (fun v ↦ Ψ (r q t) v t) (inducedVel r q qdot t)
        (Pi.single i 1)) ((coordJac r q t)ᵀ j) := by
  let x₀ : Fin m → ℝ := r q t
  let v₀ : Fin m → ℝ := inducedVel r q qdot t
  have hcomp : HasFDerivAt ((fun w ↦ Ψ x₀ w t) ∘ (fun v ↦ inducedVel r q v t))
      ((fderiv ℝ (fun w ↦ Ψ x₀ w t) v₀).comp
        (fderiv ℝ (fun v ↦ inducedVel r q v t) qdot)) qdot :=
    HasFDerivAt.comp qdot hΨ.hasFDerivAt hrdot.hasFDerivAt
  change fderiv ℝ ((fun w ↦ Ψ x₀ w t) ∘ (fun v ↦ inducedVel r q v t)) qdot (Pi.single j 1) = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  let dv : Fin m → ℝ := fderiv ℝ (fun v ↦ inducedVel r q v t) qdot (Pi.single j 1)
  have hvec : dv = ∑ i : Fin m, dv i • Pi.single i 1 := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℝ (fun w ↦ Ψ x₀ w t) v₀ dv = _
  rw [hvec, map_sum]
  simp only [dotProduct, Matrix.transpose_apply, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdvi : dv i = coordJac r q t i j := by
    have hi : HasFDerivAt (fun v ↦ inducedVel r q v t i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
          (fderiv ℝ (fun v ↦ inducedVel r q v t) qdot)) qdot :=
      HasFDerivAt.comp qdot
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt
        hrdot.hasFDerivAt
    rw [← partial_inducedVel_qdot_eq_coordJac r q qdot t i j, hi.fderiv]
    rfl
  rw [hdvi, mul_comm]

/-- **Coordinate invariance of virtual variations (`(deltavclagr)`, `main.tex:725–728`)**:
Under `α_{ν,j} = γ_{ν,j} = ∂g_ν / ∂q̇_j` and `β_{ν,j} = ∂g_ν / ∂q_j`, we have
`δ^{(c)} Ψ_ν = δ^{(c)} g_ν` and `δ^{(v)} Ψ_ν = δ^{(v)} g_ν`. -/
theorem variation_coordinate_invariance
    (gradR gradRdot : Fin m → ℝ) (jacR dVelDq : Matrix (Fin m) (Fin n) ℝ)
    (dgDq dgDqdot δq δqdot : Fin n → ℝ)
    (hdgDq : ∀ j : Fin n, dgDq j = dotProduct gradR (jacRᵀ j) + dotProduct gradRdot (dVelDqᵀ j))
    (hdgDqdot : ∀ j : Fin n, dgDqdot j = dotProduct gradRdot (jacRᵀ j)) :
    cetaevVariationCartesian gradRdot (virtualDispCartesian jacR δq) =
      cetaevVariationCoord dgDqdot δq ∧
    vakonomicVariationCartesian gradR gradRdot (virtualDispCartesian jacR δq)
      (virtualVelVarCartesian dVelDq jacR δq δqdot) =
      vakonomicVariationCoord dgDq dgDqdot δq δqdot := by
  have hc : cetaevVariationCartesian gradRdot (virtualDispCartesian jacR δq) =
      cetaevVariationCoord dgDqdot δq := by
    simp only [cetaevVariationCartesian_def, virtualDispCartesian_apply,
      cetaevVariationCoord_def, hdgDqdot, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨hc, ?_⟩
  simp only [vakonomicVariationCartesian_def, virtualVelVarCartesian_apply,
    vakonomicVariationCoord_def, dotProduct_add]
  have h1 : dotProduct gradR (virtualDispCartesian jacR δq) =
      ∑ j : Fin n, dotProduct gradR (jacRᵀ j) * δq j := by
    simp only [virtualDispCartesian_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : dotProduct gradRdot (dVelDq *ᵥ δq) =
      ∑ j : Fin n, dotProduct gradRdot (dVelDqᵀ j) * δq j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 : dotProduct gradRdot (jacR *ᵥ δqdot) = dotProduct dgDqdot δqdot := by
    simp only [Matrix.mulVec, dotProduct, hdgDqdot, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, h3]
  simp only [dotProduct, hdgDq, add_mul, Finset.sum_add_distrib]
  ring

/-- **Full row rank of `∂g / ∂q̇ = (∂Ψ / ∂ṙ) * (∂r / ∂q)` (`main.tex:712–714`)**:
When `n = m`, `∂r / ∂q` is invertible (`IsUnit (Matrix.det jacR)`), and `∂Ψ / ∂ṙ` has linearly
independent rows, the pullback velocity Jacobian `(∂Ψ / ∂ṙ) * (∂r / ∂q)` has linearly
independent rows. -/
theorem pullback_vel_jacobian_full_rank
    (dPsiDrdot : Matrix (Fin κ) (Fin m) ℝ) (jacR : Matrix (Fin m) (Fin m) ℝ)
    (hjac : IsUnit (Matrix.det jacR))
    (hPsi : LinearIndependent ℝ (fun ν : Fin κ ↦ dPsiDrdot ν)) :
    LinearIndependent ℝ (fun ν : Fin κ ↦ (dPsiDrdot * jacR) ν) := by
  simpa using alpha_full_rank_of_invertible_jac dPsiDrdot jacR hjac hPsi

end PullbackAndVariations

section Proposition3And4

variable {κ n : ℕ}

/-- **Proposition 3, Part 1: Četaev equations in generalized coordinates (`main.tex:802–805`,
`(eqs)` left)**:
Under the d'Alembert–Lagrange principle `∑ j, (𝒟^{(q_j)} ℒ - F^{(j)}_{NP}) * δq_j = 0` (`(dalp)`)
for all variations `δq` satisfying the Četaev condition `∑ j, (∂g_ν / ∂q̇_j) * δq_j = 0`
(`(dcdv)` left), there exist multipliers `λ : Fin κ → ℝ` such that
`𝒟^{(q_j)} ℒ - F^{(j)}_{NP} = ∑ ν, λ_ν * (∂g_ν / ∂q̇_j)` for all `j`. -/
theorem prop3_cetaev_equations
    (dgDqdot : Matrix (Fin κ) (Fin n) ℝ) (dL_j Fnp_j : Fin n → ℝ)
    (hdalp : ∀ δq : Fin n → ℝ,
      (∀ ν : Fin κ, cetaevVariationCoord (dgDqdot ν) δq = 0) →
      dotProduct (dL_j - Fnp_j) δq = 0) :
    ∃ l : Fin κ → ℝ, ∀ j : Fin n,
      dL_j j - Fnp_j j = ∑ ν : Fin κ, l ν * dgDqdot ν j := by
  have hA : ∀ δq : Fin n → ℝ, dgDqdot *ᵥ δq = 0 → dotProduct (dL_j - Fnp_j) δq = 0 := by
    intro δq hδq
    apply hdalp δq
    intro ν
    have hν := congr_fun hδq ν
    simpa [cetaevVariationCoord, Matrix.mulVec] using hν
  rcases (dAlembert_caseA_iff dgDqdot dL_j Fnp_j).1 hA with ⟨l, hl⟩
  refine ⟨l, fun j ↦ ?_⟩
  have hj := congr_fun hl j
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
  exact sub_eq_iff_eq_add'.mpr hj

/-- **Proposition 3, Part 2: Generalized vakonomic equations (`main.tex:802–805`, `(eqs)` right)**:
With `α_{ν,j} = γ_{ν,j} = ∂g_ν / ∂q̇_j` and `β_{ν,j} = ∂g_ν / ∂q_j`, substituting `(rclagr)` into
`(eq2lagr)` yields the generalized vakonomic equations
`𝒟^{(q_j)} ℒ - F^{(j)}_{NP} = -∑ ν, μ_ν * 𝒟^{(q_j)} g_ν - ∑ ν, μdot_ν * (∂g_ν / ∂q̇_j)`
`+ ∑ ν, μ_ν * ∑ h, (∂g_ν / ∂q̇_h) * ω_{h,j} + y_j`. -/
theorem prop3_vakonomic_equations
    (dgDq dDgDqdot : Matrix (Fin κ) (Fin n) ℝ)
    (dgDqdot : ℝ → Matrix (Fin κ) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ)
    (dL_j Fnp_j y_j : Fin n → ℝ) (μ μdot : Fin κ → ℝ) (t : ℝ)
    (hdg : ∀ (ν : Fin κ) (j : Fin n),
      HasDerivAt (fun s ↦ dgDqdot s ν j) (dDgDqdot ν j) t)
    (heq2lagr : ∀ j : Fin n,
      dL_j j - Fnp_j j =
        (∑ ν : Fin κ,
          μ ν * (dgDq ν j - deriv (fun s ↦ dgDqdot s ν j) t +
            ∑ h : Fin n, dgDqdot t ν h * Ω h j)) -
        (∑ ν : Fin κ, μdot ν * dgDqdot t ν j) + y_j j)
    (j : Fin n) :
    dL_j j - Fnp_j j =
      -(∑ ν : Fin κ,
        μ ν * lagrangianDerivCoord (dgDq ν j) (dDgDqdot ν j)) -
      (∑ ν : Fin κ, μdot ν * dgDqdot t ν j) +
      (∑ ν : Fin κ, μ ν * ∑ h : Fin n, dgDqdot t ν h * Ω h j) + y_j j := by
  rw [heq2lagr j]
  have hderiv : ∀ ν : Fin κ, deriv (fun s ↦ dgDqdot s ν j) t = dDgDqdot ν j :=
    fun ν ↦ (hdg ν j).deriv
  simp only [hderiv, lagrangianDerivCoord_def, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- **Proposition 3, Part 3: Equivalence of Četaev and generalized vakonomic equations
(`main.tex:806–807`)**:
Assume the variations satisfy both Četaev's condition `δ^{(c)} g_ν = 0` and the vakonomic
condition `δ^{(v)} g_ν = 0` along `t`. Then `y_j = 0` satisfies `(yj)` and the two groups of
equations in `(eqs)` are equivalent. -/
theorem prop3_equivalence_when_both_hold
    (dgDq dDgDqdot : Matrix (Fin κ) (Fin n) ℝ)
    (dgDqdot : ℝ → Matrix (Fin κ) (Fin n) ℝ)
    (δq : ℝ → Fin n → ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ)
    (dL_j Fnp_j : Fin n → ℝ) (μ_curve : ℝ → Fin κ → ℝ) (t : ℝ)
    (hdg : ∀ (ν : Fin κ) (j : Fin n),
      HasDerivAt (fun s ↦ dgDqdot s ν j) (dDgDqdot ν j) t)
    (hδq_cetaev : ∀ s (ν : Fin κ), cetaevVariationCoord (dgDqdot s ν) (δq s) = 0)
    (hboth : ∀ (δq₀ : Fin n → ℝ),
      (∀ ν : Fin κ, cetaevVariationCoord (dgDqdot t ν) δq₀ = 0) →
      ∃ (δq' : ℝ → Fin n → ℝ) (dδq' δqdot' : Fin n → ℝ),
        δq' t = δq₀ ∧
        (∀ j : Fin n, HasDerivAt (fun s ↦ δq' s j) (dδq' j) t) ∧
        (∀ j : Fin n, δqdot' j - dδq' j = ∑ h : Fin n, Ω j h * δq₀ h) ∧
        (∀ s (ν : Fin κ), cetaevVariationCoord (dgDqdot s ν) (δq' s) = 0) ∧
        (∀ ν : Fin κ, vakonomicVariationCoord (dgDq ν) (dgDqdot t ν) δq₀ δqdot' = 0)) :
    ((∑ j : Fin n, (0 : ℝ) * δq t j) =
      deriv (fun s ↦ ∑ σ : Fin κ, ∑ j : Fin n,
        μ_curve s σ * dgDqdot s σ j * δq s j) t) ∧
    ∃ ρ : Matrix (Fin κ) (Fin κ) ℝ,
      (∀ μ μdot : Fin κ → ℝ,
        (∀ j : Fin n,
          dL_j j - Fnp_j j =
            -(∑ ν : Fin κ,
              μ ν * lagrangianDerivCoord (dgDq ν j) (dDgDqdot ν j)) -
            (∑ ν : Fin κ, μdot ν * dgDqdot t ν j) +
            (∑ ν : Fin κ, μ ν * ∑ h : Fin n, dgDqdot t ν h * Ω h j) + 0) →
        ∀ j : Fin n,
          dL_j j - Fnp_j j =
            ∑ σ : Fin κ, ((∑ ν : Fin κ, μ ν * ρ ν σ) - μdot σ) * dgDqdot t σ j) ∧
      (∀ l : Fin κ → ℝ,
        (∀ j : Fin n, dL_j j - Fnp_j j = ∑ σ : Fin κ, l σ * dgDqdot t σ j) →
        ∃ μ μdot : Fin κ → ℝ, ∀ j : Fin n,
          dL_j j - Fnp_j j =
            -(∑ ν : Fin κ,
              μ ν * lagrangianDerivCoord (dgDq ν j) (dDgDqdot ν j)) -
            (∑ ν : Fin κ, μdot ν * dgDqdot t ν j) +
            (∑ ν : Fin κ, μ ν * ∑ h : Fin n, dgDqdot t ν h * Ω h j) + 0) := by
  have hy0 : (∑ j : Fin n, (0 : ℝ) * δq t j) =
      deriv (fun s ↦ ∑ σ : Fin κ, ∑ j : Fin n,
        μ_curve s σ * dgDqdot s σ j * δq s j) t :=
    caseB_lagrangian_y_zero_of_alpha_eq_gamma dgDqdot dgDqdot μ_curve δq
      (fun _ ↦ rfl) (fun s ν ↦ hδq_cetaev s ν) t
  have hrow : ∀ ν : Fin κ, ∃ r : Fin κ → ℝ,
      ∑ σ : Fin κ, r σ • dgDqdot t σ =
        fun j : Fin n ↦ -(lagrangianDerivCoord (dgDq ν j) (dDgDqdot ν j)) +
          ∑ h : Fin n, dgDqdot t ν h * Ω h j := by
    intro ν
    rw [← dotProduct_eq_zero_of_mulVec_eq_zero_iff (dgDqdot t)]
    intro δq₀ hδq₀
    have hc₀ : ∀ μ : Fin κ, cetaevVariationCoord (dgDqdot t μ) δq₀ = 0 := by
      intro μ
      have hμ := congr_fun hδq₀ μ
      simpa [cetaevVariationCoord_def, Matrix.mulVec] using hμ
    rcases hboth δq₀ hc₀ with ⟨δq', dδq', δqdot', hq_eq, hdq, homega, hced', hvak'⟩
    have htr := transpositional_relation_constraint_lagrangian_omega
      (fun s j ↦ dgDqdot s ν j) (dgDq ν) (dDgDqdot ν) δq' dδq' δqdot' Ω t
      (hdg ν) hdq (fun j ↦ by simpa [hq_eq] using homega j)
    have hzero : (fun s ↦ ∑ j : Fin n, dgDqdot s ν j * δq' s j) = fun _ ↦ 0 := by
      ext s
      exact hced' s ν
    have hv₀ := hvak' ν
    simp only [vakonomicVariationCoord_def, dotProduct] at hv₀
    rw [hq_eq, hv₀, hzero, deriv_const, sub_self] at htr
    simp only [dotProduct, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hswap : (∑ h : Fin n, ∑ j : Fin n, dgDqdot t ν j * Ω j h * δq₀ h) =
        ∑ x : Fin n, (∑ h : Fin n, dgDqdot t ν h * Ω h x) * δq₀ x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hswap] at htr
    linarith
  choose ρ hρ using hrow
  refine ⟨hy0, Matrix.of ρ, ?_, ?_⟩
  · intro μ μdot heq2 j
    rw [heq2 j]
    have hρ' : ∀ ν : Fin κ,
        -(lagrangianDerivCoord (dgDq ν j) (dDgDqdot ν j)) +
          ∑ h : Fin n, dgDqdot t ν h * Ω h j =
        ∑ σ : Fin κ, ρ ν σ * dgDqdot t σ j := by
      intro ν
      have hj := congr_fun (hρ ν) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      exact hj.symm
    have hterm : -(∑ ν : Fin κ, μ ν * lagrangianDerivCoord (dgDq ν j) (dDgDqdot ν j)) -
        (∑ ν : Fin κ, μdot ν * dgDqdot t ν j) +
        (∑ ν : Fin κ, μ ν * ∑ h : Fin n, dgDqdot t ν h * Ω h j) + 0 =
        (∑ ν : Fin κ, μ ν * (-(lagrangianDerivCoord (dgDq ν j) (dDgDqdot ν j)) +
          ∑ h : Fin n, dgDqdot t ν h * Ω h j)) -
        (∑ ν : Fin κ, μdot ν * dgDqdot t ν j) := by
      simp only [add_zero, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
    rw [hterm]
    simp only [Matrix.of_apply, hρ', Finset.mul_sum, Finset.sum_sub_distrib, sub_mul]
    rw [Finset.sum_comm]
    refine congrArg (· - ∑ σ : Fin κ, μdot σ * dgDqdot t σ j) ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    ring
  · intro l heq1
    refine ⟨0, -l, fun j ↦ ?_⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, zero_sub,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg, add_zero]
    exact heq1 j

/-- **Proposition 4 (`main.tex:830–842`)**:
Assume that both Četaev's condition `δ^{(c)} g_ν = 0` and the vakonomic condition `δ^{(v)} g_ν = 0`
hold simultaneously. Then for each `ν : Fin κ`,
`∑ j, (∂g_ν / ∂q̇_j) * (δqdot_j - dδq_j) = 0` for all admissible variations if and only if
there exist real coefficients `ϱ_{ν,1}, …, ϱ_{ν,κ}` such that
`𝒟^{(q_j)} g_ν = ∑ σ, ϱ_{ν,σ} * (∂g_σ / ∂q̇_j)` for all `j = 1, …, n`. -/
theorem prop4_zero1lagr_iff_zero2lagr
    (dgDq dDgDqdot : Matrix (Fin κ) (Fin n) ℝ)
    (dgDqdot : ℝ → Matrix (Fin κ) (Fin n) ℝ) (t : ℝ)
    (hdg : ∀ (ν : Fin κ) (j : Fin n),
      HasDerivAt (fun s ↦ dgDqdot s ν j) (dDgDqdot ν j) t)
    (hboth : ∀ (δq₀ : Fin n → ℝ),
      (∀ μ : Fin κ, cetaevVariationCoord (dgDqdot t μ) δq₀ = 0) →
      ∃ (δq' : ℝ → Fin n → ℝ) (dδq' δqdot' : Fin n → ℝ),
        δq' t = δq₀ ∧
        (∀ j : Fin n, HasDerivAt (fun s ↦ δq' s j) (dδq' j) t) ∧
        (∀ s (μ : Fin κ), cetaevVariationCoord (dgDqdot s μ) (δq' s) = 0) ∧
        (∀ μ : Fin κ, vakonomicVariationCoord (dgDq μ) (dgDqdot t μ) δq₀ δqdot' = 0))
    (ν : Fin κ) :
    (∀ (δq' : ℝ → Fin n → ℝ) (dδq' δqdot' : Fin n → ℝ),
      (∀ j : Fin n, HasDerivAt (fun s ↦ δq' s j) (dδq' j) t) →
      (∀ s (μ : Fin κ), cetaevVariationCoord (dgDqdot s μ) (δq' s) = 0) →
      (∀ μ : Fin κ, vakonomicVariationCoord (dgDq μ) (dgDqdot t μ) (δq' t) δqdot' = 0) →
      ∑ j : Fin n, dgDqdot t ν j * (δqdot' j - dδq' j) = 0) ↔
    ∃ ϱ : Fin κ → ℝ, ∀ j : Fin n,
      lagrangianDerivCoord (dgDq ν j) (dDgDqdot ν j) =
        ∑ σ : Fin κ, ϱ σ * dgDqdot t σ j := by
  constructor
  · intro hzero1
    have horth : ∀ δq₀ : Fin n → ℝ, dgDqdot t *ᵥ δq₀ = 0 →
        dotProduct (fun j ↦ lagrangianDerivCoord (dgDq ν j) (dDgDqdot ν j)) δq₀ = 0 := by
      intro δq₀ hδq₀
      have hc₀ : ∀ μ : Fin κ, cetaevVariationCoord (dgDqdot t μ) δq₀ = 0 := by
        intro μ
        have hμ := congr_fun hδq₀ μ
        simpa [cetaevVariationCoord_def, Matrix.mulVec] using hμ
      rcases hboth δq₀ hc₀ with ⟨δq', dδq', δqdot', hq_eq, hdq, hced', hvak'⟩
      have h1 := hzero1 δq' dδq' δqdot' hdq hced' (by simpa [hq_eq] using hvak')
      have htr := transpositional_relation_constraint_lagrangian
        (fun s j ↦ dgDqdot s ν j) (dgDq ν) (dDgDqdot ν) δq' dδq' δqdot' t (hdg ν) hdq
      have hzero : (fun s ↦ ∑ j : Fin n, dgDqdot s ν j * δq' s j) = fun _ ↦ 0 := by
        ext s
        exact hced' s ν
      have hv₀ := hvak' ν
      simp only [vakonomicVariationCoord_def, dotProduct] at hv₀
      rw [hq_eq, hv₀, hzero, deriv_const, sub_self, h1, zero_sub] at htr
      simp only [dotProduct] at htr ⊢
      linarith
    rcases (dotProduct_eq_zero_of_mulVec_eq_zero_iff (dgDqdot t)
      (fun j ↦ lagrangianDerivCoord (dgDq ν j) (dDgDqdot ν j))).1 horth with ⟨ϱ, hϱ⟩
    refine ⟨ϱ, fun j ↦ ?_⟩
    have hj := congr_fun hϱ j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    exact hj.symm
  · rintro ⟨ϱ, hϱ⟩ δq' dδq' δqdot' hdq hced' hvak'
    have htr := transpositional_relation_constraint_lagrangian
      (fun s j ↦ dgDqdot s ν j) (dgDq ν) (dDgDqdot ν) δq' dδq' δqdot' t (hdg ν) hdq
    have hzero : (fun s ↦ ∑ j : Fin n, dgDqdot s ν j * δq' s j) = fun _ ↦ 0 := by
      ext s
      exact hced' s ν
    have hv₀ := hvak' ν
    simp only [vakonomicVariationCoord_def, dotProduct] at hv₀
    rw [hv₀, hzero, deriv_const, sub_self] at htr
    have hsum_zero : ∑ j : Fin n, lagrangianDerivCoord (dgDq ν j) (dDgDqdot ν j) * δq' t j = 0 := by
      simp only [hϱ, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hσ := hced' t σ
      simp only [cetaevVariationCoord_def, dotProduct] at hσ
      calc
        ∑ j : Fin n, ϱ σ * dgDqdot t σ j * δq' t j =
            ϱ σ * ∑ j : Fin n, dgDqdot t σ j * δq' t j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [hσ, mul_zero]
    linarith

end Proposition3And4

section Section4Comparisons

variable {κ n : ℕ}

/-- **Linear kinematic constraints (`main.tex:861–862`)**:
For a constraint `g(q, q̇, t) = ∑ j, ℓ_j(q, t) * q̇_j + p(q, t)` affine in the velocities,
`∂g / ∂q̇_j = ℓ_j`, so Četaev's condition `δ^{(c)} g = 0` coincides with `∑ j, ℓ_j * δq_j = 0`. -/
theorem linear_kinematic_cetaev_iff (ℓ : Fin n → ℝ) (p : ℝ) (qdot δq : Fin n → ℝ) :
    cetaevVariationCoord
      (fun j : Fin n ↦ fderiv ℝ (fun v : Fin n → ℝ ↦ (∑ k : Fin n, ℓ k * v k) + p) qdot
        (Pi.single j 1)) δq = 0 ↔
      ∑ j : Fin n, ℓ j * δq j = 0 := by
  have hpart : ∀ j : Fin n,
      fderiv ℝ (fun v : Fin n → ℝ ↦ (∑ k : Fin n, ℓ k * v k) + p) qdot (Pi.single j 1) = ℓ j := by
    intro j
    let projK : Fin n → (Fin n → ℝ) →L[ℝ] ℝ :=
      fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
    have hfun : (fun v : Fin n → ℝ ↦ (∑ k : Fin n, ℓ k * v k) + p) =
        fun v ↦ (∑ k : Fin n, ℓ k • projK k) v + p := by
      ext v
      simp [projK]
    rw [hfun, ((∑ k : Fin n, ℓ k • projK k).hasFDerivAt.add_const p).fderiv]
    simp [projK, Pi.single_apply]
  simp only [cetaevVariationCoord_def, dotProduct, hpart]

/-- **Case `(B1)`: Classical vakonomic equations under commutation (`main.tex:880–885`)**:
When the commutation rule `δq̇_j = d/dt (δq_j)` holds (`Ω = 0`) and `y_j = 0`, the generalized
vakonomic equations `(eqs)` (right) reduce to
`𝒟^{(q_j)} ℒ - F^{(j)}_{NP} = -∑ ν, μ_ν * 𝒟^{(q_j)} g_ν - ∑ ν, μdot_ν * (∂g_ν / ∂q̇_j)`. -/
theorem caseB1_classical_vakonomic_eq
    (dgDqdot Dg : Matrix (Fin κ) (Fin n) ℝ) (dL_j Fnp_j : Fin n → ℝ) (μ μdot : Fin κ → ℝ)
    (j : Fin n) :
    (-(∑ ν : Fin κ, μ ν * Dg ν j) - (∑ ν : Fin κ, μdot ν * dgDqdot ν j) +
        (∑ ν : Fin κ, μ ν * ∑ h : Fin n, dgDqdot ν h * (0 : Matrix (Fin n) (Fin n) ℝ) h j) + 0 =
      dL_j j - Fnp_j j) ↔
      dL_j j - Fnp_j j =
        -(∑ ν : Fin κ, μ ν * Dg ν j) - (∑ ν : Fin κ, μdot ν * dgDqdot ν j) := by
  simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  exact eq_comm

/-- **Modified Lagrangian derivative operator `𝒟_1^{(q_j)}` (`main.tex:941–942`)**:
`𝒟_1^{(q_j)} f = 𝒟^{(q_j)} f - ∑ h, ω_{h,j} * (∂f / ∂q̇_h)`. -/
def modifiedLagrangianDerivCoord (Df : ℝ) (dfDqdot : Fin n → ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  Df - ∑ h : Fin n, Ω h j * dfDqdot h

@[simp]
theorem modifiedLagrangianDerivCoord_def (Df : ℝ) (dfDqdot : Fin n → ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    modifiedLagrangianDerivCoord Df dfDqdot Ω j = Df - ∑ h : Fin n, Ω h j * dfDqdot h := by
  unfold modifiedLagrangianDerivCoord
  rfl

/-- **Remark 4: Equivalence of `(eqsb2)` and `(eqsb2d1)` (`main.tex:920–944`)**:
The Llibre–Ramírez–Sadovskaia / Pastore–Giammarini–Grillo equation `(eqsb2)` is algebraically
equivalent to `(eqsb2d1)` written in terms of the modified operator `𝒟_1^{(q_j)}`. -/
theorem eqsb2_iff_eqsb2d1
    (DL : Fin n → ℝ) (dLDqdot : Fin n → ℝ)
    (dgDqdot Dg : Matrix (Fin κ) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) (Fnp_j : Fin n → ℝ) (μ μdot : Fin κ → ℝ) (j : Fin n) :
    (DL j - Fnp_j j =
      -(∑ ν : Fin κ, μ ν * Dg ν j) - (∑ ν : Fin κ, μdot ν * dgDqdot ν j) +
      (∑ ν : Fin κ, μ ν * ∑ h : Fin n, dgDqdot ν h * Ω h j) +
      (∑ h : Fin n, dLDqdot h * Ω h j)) ↔
      (modifiedLagrangianDerivCoord (DL j) dLDqdot Ω j - Fnp_j j =
        -(∑ ν : Fin κ, μ ν * modifiedLagrangianDerivCoord (Dg ν j) (dgDqdot ν) Ω j) -
        (∑ ν : Fin κ, μdot ν * dgDqdot ν j)) := by
  simp only [modifiedLagrangianDerivCoord_def, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ ν : Fin κ, μ ν * ∑ h : Fin n, dgDqdot ν h * Ω h j) =
      ∑ ν : Fin κ, μ ν * ∑ h : Fin n, Ω h j * dgDqdot ν h := by
    refine Finset.sum_congr rfl fun ν _ ↦ congrArg (μ ν * ·) ?_
    exact Finset.sum_congr rfl fun h _ ↦ mul_comm _ _
  have h2 : (∑ h : Fin n, dLDqdot h * Ω h j) = ∑ h : Fin n, Ω h j * dLDqdot h :=
    Finset.sum_congr rfl fun h _ ↦ mul_comm _ _
  rw [h1, h2]
  constructor <;> intro h <;> linarith

/-- **Rewriting `(eqs)` (right, with `y_j = 0`) as `(dj)` (`main.tex:948–953`)**:
`𝒟^{(q_j)} ℒ - F^{(j)}_{NP} = -∑ ν, μ_ν * 𝒟_1^{(q_j)} g_ν - ∑ ν, μdot_ν * (∂g_ν / ∂q̇_j)`. -/
theorem eqs_right_iff_dj
    (DL Fnp_j : Fin n → ℝ) (dgDqdot Dg : Matrix (Fin κ) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) (μ μdot : Fin κ → ℝ) (j : Fin n) :
    (DL j - Fnp_j j =
      -(∑ ν : Fin κ, μ ν * Dg ν j) - (∑ ν : Fin κ, μdot ν * dgDqdot ν j) +
      (∑ ν : Fin κ, μ ν * ∑ h : Fin n, dgDqdot ν h * Ω h j) + 0) ↔
      (DL j - Fnp_j j =
        -(∑ ν : Fin κ, μ ν * modifiedLagrangianDerivCoord (Dg ν j) (dgDqdot ν) Ω j) -
        (∑ ν : Fin κ, μdot ν * dgDqdot ν j)) := by
  simp only [modifiedLagrangianDerivCoord_def, mul_sub, Finset.sum_sub_distrib, add_zero]
  have h1 : (∑ ν : Fin κ, μ ν * ∑ h : Fin n, dgDqdot ν h * Ω h j) =
      ∑ ν : Fin κ, μ ν * ∑ h : Fin n, Ω h j * dgDqdot ν h := by
    refine Finset.sum_congr rfl fun ν _ ↦ congrArg (μ ν * ·) ?_
    exact Finset.sum_congr rfl fun h _ ↦ mul_comm _ _
  rw [h1]
  constructor <;> intro h <;> linarith

/-- **Case `(B2)` reconciliation with Četaev equations (`main.tex:956–975`)**:
1. Under hypothesis `(wp)` (`∑ h, (∂ℒ / ∂q̇_h) * ω_{h,j} = 0`), `𝒟_1^{(q_j)} ℒ = 𝒟^{(q_j)} ℒ`, so
   `(eqsb2d1)` coincides with `(dj)`.
2. If additionally `𝒟_1^{(q_j)} g_ν = 0` (`(eqsb2ridotte)`), the equations coincide with Četaev's
   equations `(eqs)` (left) via `λ_ν = -μdot_ν`. -/
theorem caseB2_reconciliation_with_cetaev
    (DL dLDqdot Fnp_j : Fin n → ℝ) (dgDqdot Dg : Matrix (Fin κ) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) (μ μdot : Fin κ → ℝ) (j : Fin n)
    (hwp : ∑ h : Fin n, dLDqdot h * Ω h j = 0)
    (hd1g : ∀ ν : Fin κ, modifiedLagrangianDerivCoord (Dg ν j) (dgDqdot ν) Ω j = 0) :
    modifiedLagrangianDerivCoord (DL j) dLDqdot Ω j = DL j ∧
    ((modifiedLagrangianDerivCoord (DL j) dLDqdot Ω j - Fnp_j j =
        -(∑ ν : Fin κ, μ ν * modifiedLagrangianDerivCoord (Dg ν j) (dgDqdot ν) Ω j) -
        (∑ ν : Fin κ, μdot ν * dgDqdot ν j)) ↔
      DL j - Fnp_j j = ∑ ν : Fin κ, (-μdot ν) * dgDqdot ν j) := by
  have hDL : modifiedLagrangianDerivCoord (DL j) dLDqdot Ω j = DL j := by
    simp only [modifiedLagrangianDerivCoord_def]
    have hwp' : ∑ h : Fin n, Ω h j * dLDqdot h = 0 := by
      simpa [mul_comm] using hwp
    rw [hwp', sub_zero]
  refine ⟨hDL, ?_⟩
  simp only [hDL, hd1g, mul_zero, Finset.sum_const_zero, neg_zero, zero_sub, neg_mul,
    Finset.sum_neg_distrib]

/-- **Non-implication remark (`main.tex:978`)**:
The projected condition `∑ j, 𝒟_1^{(q_j)} g_ν * δq_j = 0` (`(d10)`) for all Četaev-admissible
displacements `δq` does not logically imply `𝒟_1^{(q_j)} g_ν = 0` individually for each `j`. -/
theorem d10_does_not_imply_componentwise_zero :
    ∃ (dgDqdot Dg : Matrix (Fin 1) (Fin 2) ℝ) (Ω : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ δq : Fin 2 → ℝ, cetaevVariationCoord (dgDqdot 0) δq = 0 →
        ∑ j : Fin 2, modifiedLagrangianDerivCoord (Dg 0 j) (dgDqdot 0) Ω j * δq j = 0) ∧
      ∃ j : Fin 2, modifiedLagrangianDerivCoord (Dg 0 j) (dgDqdot 0) Ω j ≠ 0 := by
  let dgDqdot : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let Dg : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  refine ⟨dgDqdot, Dg, 0, ?_, 0, ?_⟩
  · intro δq hδq
    simp only [cetaevVariationCoord_def, dotProduct, Fin.sum_univ_two, dgDqdot, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero] at hδq
    simp [modifiedLagrangianDerivCoord_def, Fin.sum_univ_two, Dg, hδq]
  · simp [modifiedLagrangianDerivCoord_def, Dg]

/-- **Ignorable coordinate momentum conservation (`main.tex:1000–1004`)**:
If `q_j` is ignorable in `ℒ` (`∂ℒ / ∂q_j = 0`), `F^{(j)}_{NP} = 0`, and `∂g_ν / ∂q̇_j = 0` for
all `ν`, then Četaev's equation `(eqs)` (left) implies `d/dt (∂ℒ / ∂q̇_j) = 0`. -/
theorem ignorable_coord_cetaev_momentum
    (dDLdqdot dLdq Fnp_j : ℝ) (dgDqdot_col l : Fin κ → ℝ)
    (hign : dLdq = 0) (hFnp : Fnp_j = 0) (hg_col : ∀ ν : Fin κ, dgDqdot_col ν = 0)
    (hcetaev : lagrangianDerivCoord dLdq dDLdqdot - Fnp_j =
      ∑ ν : Fin κ, l ν * dgDqdot_col ν) :
    dDLdqdot = 0 := by
  simp only [lagrangianDerivCoord_def, hign, hFnp, hg_col, sub_zero, mul_zero,
    Finset.sum_const_zero] at hcetaev
  exact hcetaev

/-- **Ignorable coordinate consistency in Case `(B2)` (`main.tex:1005–1010`, repaired)**:
When `d/dt (∂ℒ / ∂q̇_j) = 0`, `∂ℒ / ∂q_j = 0`, `F^{(j)}_{NP} = 0`, and `∂g_ν / ∂q̇_j = 0` for all
`ν`, equation `(dj)` yields `0 = -∑ ν, μ_ν * 𝒟_1^{(q_j)} g_ν`, whereas the reduced equation
`(eqsb2ridotte)` confirms `(wp)` (`∑ h, (∂ℒ / ∂q̇_h) * ω_{h,j} = 0`) at index `j`. -/
theorem ignorable_coord_caseB2_consistency
    (DL dLDqdot Fnp_j : Fin n → ℝ) (dgDqdot Dg : Matrix (Fin κ) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) (μ μdot : Fin κ → ℝ) (j : Fin n)
    (hDLj : DL j = 0) (hFnpj : Fnp_j j = 0) (hg_col : ∀ ν : Fin κ, dgDqdot ν j = 0) :
    ((DL j - Fnp_j j =
        -(∑ ν : Fin κ, μ ν * modifiedLagrangianDerivCoord (Dg ν j) (dgDqdot ν) Ω j) -
        (∑ ν : Fin κ, μdot ν * dgDqdot ν j)) →
      (0 : ℝ) = -(∑ ν : Fin κ, μ ν * modifiedLagrangianDerivCoord (Dg ν j) (dgDqdot ν) Ω j)) ∧
    ((modifiedLagrangianDerivCoord (DL j) dLDqdot Ω j - Fnp_j j =
        -(∑ ν : Fin κ, μdot ν * dgDqdot ν j)) →
      ∑ h : Fin n, dLDqdot h * Ω h j = 0) := by
  constructor
  · intro hdj
    simp only [hDLj, hFnpj, hg_col, sub_zero, mul_zero, Finset.sum_const_zero] at hdj
    exact hdj
  · intro hrid
    simp only [modifiedLagrangianDerivCoord, hDLj, hFnpj, hg_col, zero_sub, sub_zero, mul_zero,
      Finset.sum_const_zero, neg_zero, neg_eq_zero] at hrid
    simpa [mul_comm] using hrid

end Section4Comparisons

end Papers.arxiv_2405_13029
