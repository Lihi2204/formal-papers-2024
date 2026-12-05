module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghafouri, George Biros, "Inverse
   Problem Regularization for 3D Multi-Species Tumor Growth Models", arXiv:2408.13903 (v1),
   https://arxiv.org/abs/2408.13903v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13903.Errata
public import Papers.arxiv_2408_13903.ForwardPDE
public import Papers.arxiv_2408_13903.LagrangianAdjointCore
public import Papers.arxiv_2408_13903.Model
public import Papers.arxiv_2408_13903.PeriodicCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Parameter Gradients (`eq:gradeq`) and Adjoint Non-Vacuity Witness

Formalizes exact first-order partial derivatives of `lagrangian1D` with respect to all ten
scalar parameters (`κ`, `ρ`, `β₀`, `α₀`, `γ₀`, `δ_c`, `δ_s`, `o_i`, `o_h`, `i_e`) and constructs
a non-vacuous classical solution witness on `ModelParams.midpoint`.

## Main declarations

* `hasDerivAt_lagrangian1D_{kappa,rho,beta0,alpha0,gamma0,dc,ds,oinv,ohyp,ie}`.
* `midpoint_oxygen_derivs_ne_zero`, `exists_nonzero_adjointSolution1D_witness`.

## Source correspondence

* `methods.tex` (Eq. (22) `eq:gradeq`).

## Formalization notes

See `Papers/arxiv-2408.13903/Errata.lean` for formal counterexamples to the printed `\rho`, `o_i`,
and `o_h` gradients; the theorems here formalize the exact repaired parameter derivatives.
-/

@[expose] public section

namespace Papers.arxiv_2408_13903

open Filter InnerProductSpace MeasureTheory Set PaperLib.Analysis.PDE
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

/-! ### Parameter Gradients (`eq:gradeq`) -/

private lemma reacOxygenFactor_congr_fields (q₁ q₂ : ModelParams)
    (h1 : q₁.ohyp = q₂.ohyp) (h2 : q₁.oinv = q₂.oinv) (o : ℝ) :
    reacOxygenFactor q₁ o = reacOxygenFactor q₂ o := by
  simp only [reacOxygenFactor_def, ModelParams.om_def, h1, h2]; rfl

private lemma reacOp_congr_fields (q₁ q₂ : ModelParams)
    (hρ : q₁.ρ = q₂.ρ) (h1 : q₁.ohyp = q₂.ohyp) (h2 : q₁.oinv = q₂.oinv) (w c o u : ℝ) :
    reacOp q₁ w 0 c o u = reacOp q₂ w 0 c o u := by
  rw [reacOp_def, reacOp_def, reacOxygenFactor_congr_fields q₁ q₂ h1 h2, reacRate_zero_gray,
    reacRate_zero_gray, hρ]

private lemma hasDerivAt_lagrangian1D_bulk_linear {q : ModelParams} (hq : q.ohyp < q.oinv)
    (p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ)
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    (upd : ℝ → ModelParams) (c₀ : ℝ) {G : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (h_ie : ∀ θ, (upd θ).iₑ = q.iₑ)
    (h_bulk : ∀ θ t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ x ∈ omegaBox 1,
      lagrangian1DBulkIntegrand (upd θ) s pt it nt ot wt a t x =
        (lagrangian1DBulkIntegrand q s pt it nt ot wt a t x - c₀ * G t x) + θ * G t x) :
    HasDerivAt (fun θ ↦ lagrangian1D (upd θ) p₀ p_d n_d l_d s pt it nt ot wt a)
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, G t x) c₀ := by
  refine hasDerivAt_const_add_spacetime_linear
    (K := objective1D q s p_d n_d l_d + ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x)
    (c₀ := c₀) (θ₀ := c₀) (continuousOn_bulkIntegrand hq hs ha) hG fun θ ↦ ?_
  rw [lagrangian1D_def, objective1D_congr_ie (h_ie θ)]
  have hbi : ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        lagrangian1DBulkIntegrand (upd θ) s pt it nt ot wt a t x =
      ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        (lagrangian1DBulkIntegrand q s pt it nt ot wt a t x - c₀ * G t x) + θ * G t x :=
    intervalIntegral.integral_congr fun t ht ↦ setIntegral_congr_fun (measurableSet_omegaBox 1)
      fun x hx ↦ h_bulk θ t (by rwa [← Set.uIcc_of_le zero_le_one]) x hx
  rw [hbi]; ring

/-- Exact partial derivative of `lagrangian1D` with respect to diffusivity `κ`. -/
theorem hasDerivAt_lagrangian1D_kappa {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt) :
    HasDerivAt (fun κ' ↦ lagrangian1D { q with κ := κ' } p₀ p_d n_d l_d s pt it nt ot wt a)
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        (a.aw t x - a.ai t x) * diffOp (s.w t) (s.i t) x) q.κ := by
  let G := fun t x ↦ (a.aw t x - a.ai t x) * diffOp (s.w t) (s.i t) x
  have hG : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) :=
    (ha.cont_aw.sub ha.cont_ai).mul hs.cont_diff
  refine hasDerivAt_lagrangian1D_bulk_linear hq p₀ p_d n_d l_d hs ha
    (fun κ' ↦ { q with κ := κ' }) q.κ hG (fun _ ↦ rfl) fun κ' t ht x _ ↦ ?_
  simp only [lagrangian1DBulkIntegrand_def, alphaFn_def, betaFn_def, gammaFn_def]
  simp_rw [reacOp_congr_fields { q with κ := κ' } q rfl rfl rfl]
  rw [diffOp_const_mul_left κ' (hs.contDiff_w t ht) (hs.contDiff_i t ht) x,
    diffOp_const_mul_left q.κ (hs.contDiff_w t ht) (hs.contDiff_i t ht) x]
  ring

/-- Exact partial derivative of `lagrangian1D` with respect to proliferation rate `ρ`, containing
both the `(a_p - a_w)` proliferative term and the `(a_i - a_w)` infiltrative term. -/
theorem hasDerivAt_lagrangian1D_rho {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt) :
    HasDerivAt (fun ρ' ↦ lagrangian1D { q with ρ := ρ' } p₀ p_d n_d l_d s pt it nt ot wt a)
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        (-reacOpDerivRho1D q (s.w t x) (s.c t x) (s.o t x) (s.p t x) * (a.ap t x - a.aw t x) -
         reacOpDerivRho1D q (s.w t x) (s.c t x) (s.o t x) (s.i t x) * (a.ai t x - a.aw t x)))
      q.ρ := by
  obtain ⟨hc, ho, _, _, _, _⟩ := continuousOn_state1D_ops hq hs
  let G := fun t x ↦
    -(reacOxygenFactor q (s.o t x) * s.w t x * s.p t x * (1 - s.c t x)) * (a.ap t x - a.aw t x) -
      reacOxygenFactor q (s.o t x) * s.w t x * s.i t x * (1 - s.c t x) * (a.ai t x - a.aw t x)
  have hG : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) :=
    ((((ho.mul hs.cont_w).mul hs.cont_p).mul (continuousOn_const.sub hc)).neg.mul
      (ha.cont_ap.sub ha.cont_aw)).sub
      ((((ho.mul hs.cont_w).mul hs.cont_i).mul (continuousOn_const.sub hc)).mul
        (ha.cont_ai.sub ha.cont_aw))
  have hd := hasDerivAt_lagrangian1D_bulk_linear hq p₀ p_d n_d l_d hs ha
    (fun ρ' ↦ { q with ρ := ρ' }) q.ρ (G := G) hG (fun _ ↦ rfl) fun ρ' t _ x _ ↦ by
      simp only [lagrangian1DBulkIntegrand_def, alphaFn_def, betaFn_def, gammaFn_def, reacOp_def,
        reacRate_zero_gray]
      rw [reacOxygenFactor_congr_fields { q with ρ := ρ' } q rfl rfl]
      dsimp only [G]; ring
  refine hd.congr_deriv (intervalIntegral.integral_congr fun t _ ↦ setIntegral_congr_fun
    (measurableSet_omegaBox 1) fun x _ ↦ ?_)
  simp only [reacOpDerivRho1D_eq, G]

/-- Exact partial derivative of `lagrangian1D` with respect to `β₀`. -/
theorem hasDerivAt_lagrangian1D_beta0 {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt) :
    HasDerivAt (fun β' ↦ lagrangian1D { q with β₀ := β' } p₀ p_d n_d l_d s pt it nt ot wt a)
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        smoothHeaviside omegaStandard (s.o t x - q.oinv) * s.i t x * (1 - s.p t x) *
          (a.ai t x - a.ap t x)) q.β₀ := by
  let G := fun t x ↦
    smoothHeaviside omegaStandard (s.o t x - q.oinv) * s.i t x * (1 - s.p t x) *
      (a.ai t x - a.ap t x)
  have hG : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) :=
    ((((continuous_smoothHeaviside omegaStandard).comp_continuousOn
      (hs.cont_o.sub continuousOn_const)).mul hs.cont_i).mul
      (continuousOn_const.sub hs.cont_p)).mul (ha.cont_ai.sub ha.cont_ap)
  refine hasDerivAt_lagrangian1D_bulk_linear hq p₀ p_d n_d l_d hs ha
    (fun β' ↦ { q with β₀ := β' }) q.β₀ hG (fun _ ↦ rfl) fun β' t _ x _ ↦ ?_
  simp only [lagrangian1DBulkIntegrand_def, alphaFn_def, betaFn_def, gammaFn_def]
  simp_rw [reacOp_congr_fields { q with β₀ := β' } q rfl rfl rfl]
  ring

/-- Exact partial derivative of `lagrangian1D` with respect to `α₀`. -/
theorem hasDerivAt_lagrangian1D_alpha0 {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt) :
    HasDerivAt (fun α' ↦ lagrangian1D { q with α₀ := α' } p₀ p_d n_d l_d s pt it nt ot wt a)
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        smoothHeaviside omegaStandard (q.oinv - s.o t x) * s.p t x * (1 - s.i t x) *
          (a.ap t x - a.ai t x)) q.α₀ := by
  let G := fun t x ↦
    smoothHeaviside omegaStandard (q.oinv - s.o t x) * s.p t x * (1 - s.i t x) *
      (a.ap t x - a.ai t x)
  have hG : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) :=
    ((((continuous_smoothHeaviside omegaStandard).comp_continuousOn
      (continuousOn_const.sub hs.cont_o)).mul hs.cont_p).mul
      (continuousOn_const.sub hs.cont_i)).mul (ha.cont_ap.sub ha.cont_ai)
  refine hasDerivAt_lagrangian1D_bulk_linear hq p₀ p_d n_d l_d hs ha
    (fun α' ↦ { q with α₀ := α' }) q.α₀ hG (fun _ ↦ rfl) fun α' t _ x _ ↦ ?_
  simp only [lagrangian1DBulkIntegrand_def, alphaFn_def, betaFn_def, gammaFn_def]
  simp_rw [reacOp_congr_fields { q with α₀ := α' } q rfl rfl rfl]
  ring

/-- Exact partial derivative of `lagrangian1D` with respect to `γ₀`. -/
theorem hasDerivAt_lagrangian1D_gamma0 {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt) :
    HasDerivAt (fun γ' ↦ lagrangian1D { q with γ₀ := γ' } p₀ p_d n_d l_d s pt it nt ot wt a)
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        smoothHeaviside omegaStandard (q.ohyp - s.o t x) * (1 - s.n t x) *
          (s.p t x * a.ap t x + s.i t x * a.ai t x - (s.i t x + s.p t x) * a.an t x)) q.γ₀ := by
  let G := fun t x ↦
    smoothHeaviside omegaStandard (q.ohyp - s.o t x) * (1 - s.n t x) *
      (s.p t x * a.ap t x + s.i t x * a.ai t x - (s.i t x + s.p t x) * a.an t x)
  have hG : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) :=
    (((continuous_smoothHeaviside omegaStandard).comp_continuousOn
      (continuousOn_const.sub hs.cont_o)).mul (continuousOn_const.sub hs.cont_n)).mul
      (((hs.cont_p.mul ha.cont_ap).add (hs.cont_i.mul ha.cont_ai)).sub
        ((hs.cont_i.add hs.cont_p).mul ha.cont_an))
  refine hasDerivAt_lagrangian1D_bulk_linear hq p₀ p_d n_d l_d hs ha
    (fun γ' ↦ { q with γ₀ := γ' }) q.γ₀ hG (fun _ ↦ rfl) fun γ' t _ x _ ↦ ?_
  simp only [lagrangian1DBulkIntegrand_def, alphaFn_def, betaFn_def, gammaFn_def]
  simp_rw [reacOp_congr_fields { q with γ₀ := γ' } q rfl rfl rfl]
  ring

/-- Exact partial derivative of `lagrangian1D` with respect to oxygen consumption `δ_c`. -/
theorem hasDerivAt_lagrangian1D_dc {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt) :
    HasDerivAt (fun dc' ↦ lagrangian1D { q with δc := dc' } p₀ p_d n_d l_d s pt it nt ot wt a)
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, s.o t x * s.p t x * a.ao t x) q.δc := by
  let G := fun t x ↦ s.o t x * s.p t x * a.ao t x
  have hG : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) :=
    (hs.cont_o.mul hs.cont_p).mul ha.cont_ao
  refine hasDerivAt_lagrangian1D_bulk_linear hq p₀ p_d n_d l_d hs ha
    (fun dc' ↦ { q with δc := dc' }) q.δc hG (fun _ ↦ rfl) fun dc' t _ x _ ↦ ?_
  simp only [lagrangian1DBulkIntegrand_def, alphaFn_def, betaFn_def, gammaFn_def]
  simp_rw [reacOp_congr_fields { q with δc := dc' } q rfl rfl rfl]
  ring

/-- Exact partial derivative of `lagrangian1D` with respect to oxygen supply `δ_s`. -/
theorem hasDerivAt_lagrangian1D_ds {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt) :
    HasDerivAt (fun ds' ↦ lagrangian1D { q with δs := ds' } p₀ p_d n_d l_d s pt it nt ot wt a)
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, -(1 - s.o t x) * s.w t x * a.ao t x) q.δs := by
  let G := fun t x ↦ -(1 - s.o t x) * s.w t x * a.ao t x
  have hG : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) :=
    ((continuousOn_const.sub hs.cont_o).neg.mul hs.cont_w).mul ha.cont_ao
  refine hasDerivAt_lagrangian1D_bulk_linear hq p₀ p_d n_d l_d hs ha
    (fun ds' ↦ { q with δs := ds' }) q.δs hG (fun _ ↦ rfl) fun ds' t _ x _ ↦ ?_
  simp only [lagrangian1DBulkIntegrand_def, alphaFn_def, betaFn_def, gammaFn_def]
  simp_rw [reacOp_congr_fields { q with δs := ds' } q rfl rfl rfl]
  ring

/-- Exact partial derivative of `lagrangian1D` with respect to invasive oxygen threshold `o_i`,
away from `o_m, o_i`. -/
theorem hasDerivAt_lagrangian1D_oinv {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    (ho_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1, s.o t x ≠ q.om ∧ s.o t x ≠ q.oinv) :
    HasDerivAt (fun oi' ↦ lagrangian1D { q with oinv := oi' } p₀ p_d n_d l_d s pt it nt ot wt a)
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        alphaDerivOinv q (s.o t x) * s.p t x * (1 - s.i t x) * (a.ap t x - a.ai t x) +
        q.β₀ * smoothHeavisideDeriv omegaStandard (s.o t x - q.oinv) * s.i t x * (1 - s.p t x) *
          (a.ap t x - a.ai t x) -
        reacOpDerivOinv1D q (s.w t x) (s.c t x) (s.o t x) (s.p t x) * (a.ap t x - a.aw t x) -
        reacOpDerivOinv1D q (s.w t x) (s.c t x) (s.o t x) (s.i t x) * (a.ai t x - a.aw t x))
      q.oinv := by
  obtain ⟨δm, hδm, ho_marg⟩ := exists_uniform_margin_avoid_thresholds hs.cont_o ho_ne
  let δr := min (δm / 2) ((q.oinv - q.ohyp) / 4)
  have hδr : 0 < δr := lt_min (half_pos hδm) (div_pos (sub_pos.mpr hq) (by norm_num))
  let T := Metric.closedBall q.oinv δr ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  have h_inv_ok : ∀ z ∈ T, q.ohyp < z.1 ∧
      s.o z.2.1 z.2.2 ≠ ({ q with oinv := z.1 } : ModelParams).om ∧ s.o z.2.1 z.2.2 ≠ z.1 :=
    fun z hz ↦ by
      have hd : |z.1 - q.oinv| ≤ δr := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hz.1
      have hd1 : δr ≤ δm / 2 := min_le_left _ _
      have hd2 : δr ≤ (q.oinv - q.ohyp) / 4 := min_le_right _ _
      obtain ⟨hm, hi⟩ := ho_marg z.2.1 hz.2.1 z.2.2 hz.2.2
      have hqm : ({ q with oinv := z.1 } : ModelParams).om - q.om = (z.1 - q.oinv) / 2 := by
        rw [ModelParams.om_def, ModelParams.om_def]; ring
      have h_om : |({ q with oinv := z.1 } : ModelParams).om - q.om| ≤ δr / 2 := by
        rw [hqm, abs_div, abs_of_pos (two_pos (α := ℝ))]; linarith
      exact ⟨by linarith [abs_le.mp hd],
        fun h ↦ by
          have h0 : |s.o z.2.1 z.2.2 - q.om| =
              |({ q with oinv := z.1 } : ModelParams).om - q.om| := by rw [h]
          linarith,
        fun h ↦ by
          have h02 : |s.o z.2.1 z.2.2 - q.oinv| = |z.1 - q.oinv| := by rw [h]
          linarith [abs_le.mp hd]⟩
  have mkST : ∀ {g : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ},
      ContinuousOn (Function.uncurry g) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) →
      ContinuousOn (fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ g z.2.1 z.2.2) T := fun hg ↦
    hg.comp continuousOn_snd fun _ hz ↦ hz.2
  have hc := mkST (continuousOn_state1D_ops hq hs).1
  have c1 : ContinuousOn (fun _ : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) T :=
    continuousOn_const
  have hclamp : ∀ q' : ModelParams, q'.ohyp < q'.oinv → ∀ o : ℝ,
      reacOxygenFactor q' o = max 0 (min 1 ((o - q'.om) / (q'.oinv - q'.om))) := fun q' hq' o ↦ by
    have hden := q'.oinv_sub_om_pos hq'
    rw [reacOxygenFactor_def]
    split_ifs with h1 h2
    · rw [min_eq_left ((one_le_div hden).mpr (by linarith)), max_eq_right zero_le_one]
    · rw [min_eq_right ((div_le_one hden).mpr (by linarith)),
        max_eq_right (div_nonneg (sub_nonneg.mpr h2) hden.le)]
    · have h0 : (o - q'.om) / (q'.oinv - q'.om) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]
  have hof_c : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      reacOxygenFactor { q with oinv := p.1 } (s.o p.2.1 p.2.2)) T := by
    have hrat : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        (s.o p.2.1 p.2.2 - (p.1 + q.ohyp) / 2) / (p.1 - (p.1 + q.ohyp) / 2)) T :=
      ((mkST hs.cont_o).sub ((continuousOn_fst.add continuousOn_const).div_const 2)).div
        (continuousOn_fst.sub ((continuousOn_fst.add continuousOn_const).div_const 2))
        fun p hp ↦ by linarith [(h_inv_ok p hp).1]
    have hcont : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        max (0 : ℝ) (min 1 ((s.o p.2.1 p.2.2 - (p.1 + q.ohyp) / 2) /
          (p.1 - (p.1 + q.ohyp) / 2)))) T :=
      (continuous_max.comp ((continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).prodMk
        (continuous_min.comp ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).prodMk
          continuous_id)))).comp_continuousOn hrat
    refine hcont.congr fun p hp ↦ ?_
    rw [hclamp { q with oinv := p.1 } (h_inv_ok p hp).1 (s.o p.2.1 p.2.2), ModelParams.om_def]
  have hr_c : ∀ f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ, ContinuousOn (Function.uncurry f)
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) →
      ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        reacOp { q with oinv := p.1 } (s.w p.2.1 p.2.2) 0 (s.c p.2.1 p.2.2)
          (s.o p.2.1 p.2.2) (f p.2.1 p.2.2)) T := fun f hf ↦ by
    have heq : (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        reacOp { q with oinv := p.1 } (s.w p.2.1 p.2.2) 0 (s.c p.2.1 p.2.2)
          (s.o p.2.1 p.2.2) (f p.2.1 p.2.2)) = fun p ↦
        reacOxygenFactor { q with oinv := p.1 } (s.o p.2.1 p.2.2) *
          (q.ρ * s.w p.2.1 p.2.2) * f p.2.1 p.2.2 * (1 - s.c p.2.1 p.2.2) := by
      ext p; rw [reacOp_def, reacRate_zero_gray]
    rw [heq]; exact ((hof_c.mul (continuousOn_const.mul (mkST hs.cont_w))).mul (mkST hf)).mul
      (c1.sub hc)
  have hG_c : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      lagrangian1DBulkIntegrand { q with oinv := p.1 } s pt it nt ot wt a p.2.1 p.2.2) T := by
    have hαp := ((continuousOn_const (c := q.α₀)).mul
      ((continuous_smoothHeaviside omegaStandard).comp_continuousOn
        (continuousOn_fst.sub (mkST hs.cont_o))))
    have hβp := ((continuousOn_const (c := q.β₀)).mul
      ((continuous_smoothHeaviside omegaStandard).comp_continuousOn
        ((mkST hs.cont_o).sub continuousOn_fst)))
    have hγp := mkST (continuousOn_state1D_ops hq hs).2.2.2.2.1
    have hD := mkST (continuousOn_state1D_ops hq hs).2.2.2.2.2
    have h1 := (mkST ha.cont_ap).mul (((((mkST hs.cont_pt).sub (hr_c s.p hs.cont_p)).add
      ((hαp.mul (mkST hs.cont_p)).mul (c1.sub (mkST hs.cont_i)))).sub
      ((hβp.mul (mkST hs.cont_i)).mul (c1.sub (mkST hs.cont_p)))).add
      ((hγp.mul (mkST hs.cont_p)).mul (c1.sub (mkST hs.cont_n))))
    have h2 := (mkST ha.cont_ai).mul ((((((mkST hs.cont_it).sub hD).sub
      (hr_c s.i hs.cont_i)).sub ((hαp.mul (mkST hs.cont_p)).mul (c1.sub (mkST hs.cont_i)))).add
      ((hβp.mul (mkST hs.cont_i)).mul (c1.sub (mkST hs.cont_p)))).add
      ((hγp.mul (mkST hs.cont_i)).mul (c1.sub (mkST hs.cont_n))))
    have h3 := (mkST ha.cont_an).mul ((mkST hs.cont_nt).sub
      ((hγp.mul ((mkST hs.cont_i).add (mkST hs.cont_p))).mul (c1.sub (mkST hs.cont_n))))
    have h4 := (mkST ha.cont_ao).mul ((((mkST hs.cont_ot).add
      (((continuousOn_const (c := q.δc)).mul (mkST hs.cont_o)).mul (mkST hs.cont_p)))).sub
      (((continuousOn_const (c := q.δs)).mul (c1.sub (mkST hs.cont_o))).mul (mkST hs.cont_w)))
    have h5 := (mkST ha.cont_aw).mul
      ((((mkST hs.cont_wt).add hD).add (hr_c s.p hs.cont_p)).add (hr_c s.i hs.cont_i))
    exact (((h1.add h2).add h3).add h4).add h5
  let G' : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun oi' t x ↦
    let q' := { q with oinv := oi' }
    alphaDerivOinv q' (s.o t x) * s.p t x * (1 - s.i t x) * (a.ap t x - a.ai t x) +
      q.β₀ * smoothHeavisideDeriv omegaStandard (s.o t x - oi') * s.i t x * (1 - s.p t x) *
        (a.ap t x - a.ai t x) -
      reacOpDerivOinv1D q' (s.w t x) (s.c t x) (s.o t x) (s.p t x) * (a.ap t x - a.aw t x) -
      reacOpDerivOinv1D q' (s.w t x) (s.c t x) (s.o t x) (s.i t x) * (a.ai t x - a.aw t x)
  have hG'_c : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ G' p.1 p.2.1 p.2.2) T := by
    have hof_d : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        reacOxygenFactorDerivOinv { q with oinv := p.1 } (s.o p.2.1 p.2.2)) T := by
      rw [show (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
          reacOxygenFactorDerivOinv { q with oinv := p.1 } (s.o p.2.1 p.2.2)) =
          fun p ↦ (if (p.1 + q.ohyp) / 2 < s.o p.2.1 p.2.2 ∧ s.o p.2.1 p.2.2 < p.1
            then (1 : ℝ) else 0) *
            (-(2 * (s.o p.2.1 p.2.2 - q.ohyp)) / (p.1 - q.ohyp) ^ 2) by
        ext p; rw [reacOxygenFactorDerivOinv_def, ModelParams.om_def]; dsimp only
        split_ifs <;> ring]
      refine (continuousOn_if_lt_between (mkST hs.cont_o)
        ((continuousOn_fst.add continuousOn_const).div_const 2) continuousOn_fst
        (fun z hz ↦ (h_inv_ok z hz).2.1) (fun z hz ↦ (h_inv_ok z hz).2.2)).mul ?_
      exact ((continuousOn_const.mul ((mkST hs.cont_o).sub continuousOn_const)).neg).div
        ((continuousOn_fst.sub continuousOn_const).pow 2)
        fun z hz ↦ pow_ne_zero 2 (sub_ne_zero.mpr (h_inv_ok z hz).1.ne')
    have hαd := (continuousOn_const (c := q.α₀)).mul
      ((continuous_smoothHeavisideDeriv omegaStandard).comp_continuousOn
        (continuousOn_fst.sub (mkST hs.cont_o)))
    have hβd := (continuousOn_const (c := q.β₀)).mul
      ((continuous_smoothHeavisideDeriv omegaStandard).comp_continuousOn
        ((mkST hs.cont_o).sub continuousOn_fst))
    have hrd : ∀ f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ, ContinuousOn (Function.uncurry f)
        (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) →
        ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
          reacOpDerivOinv1D { q with oinv := p.1 } (s.w p.2.1 p.2.2) (s.c p.2.1 p.2.2)
            (s.o p.2.1 p.2.2) (f p.2.1 p.2.2)) T := fun f hf ↦ by
      simp_rw [reacOpDerivOinv1D_def]
      exact ((hof_d.mul (continuousOn_const.mul (mkST hs.cont_w))).mul (mkST hf)).mul (c1.sub hc)
    exact ((((hαd.mul (mkST hs.cont_p)).mul (c1.sub (mkST hs.cont_i))).mul
      ((mkST ha.cont_ap).sub (mkST ha.cont_ai))).add
      ((((hβd.mul (mkST hs.cont_i)).mul (c1.sub (mkST hs.cont_p))).mul
        ((mkST ha.cont_ap).sub (mkST ha.cont_ai))))).sub
      ((hrd s.p hs.cont_p).mul ((mkST ha.cont_ap).sub (mkST ha.cont_aw))) |>.sub
      ((hrd s.i hs.cont_i).mul ((mkST ha.cont_ai).sub (mkST ha.cont_aw)))
  have h_blk := hasDerivAt_spacetimeIntegral_of_continuousOn
    (G := fun oi' t x ↦ lagrangian1DBulkIntegrand { q with oinv := oi' } s pt it nt ot wt a t x)
    hδr hG_c hG'_c
    fun oi' hoi' t ht x hx ↦ by
      have hz := h_inv_ok (oi', t, x) ⟨Metric.ball_subset_closedBall hoi', ht, hx⟩
      have hαd := hasDerivAt_alphaFn_oinv { q with oinv := oi' } (s.o t x)
      have hβd := hasDerivAt_betaFn_oinv { q with oinv := oi' } (s.o t x)
      have hofd := hasDerivAt_reacOxygenFactor_oinv (q := { q with oinv := oi' }) hz.1 hz.2.1 hz.2.2
      have hr : ∀ u : ℝ, HasDerivAt
          (fun oi'' ↦ reacOp { q with oinv := oi'' } (s.w t x) 0 (s.c t x) (s.o t x) u)
          (reacOpDerivOinv1D { q with oinv := oi' } (s.w t x) (s.c t x) (s.o t x) u) oi' :=
        fun u ↦ by
          rw [reacOpDerivOinv1D_def]
          simpa [reacOp_def, reacRate_zero_gray] using
            (((hofd.mul_const (q.ρ * s.w t x)).mul_const u).mul_const (1 - s.c t x))
      have hd1 := ((((hasDerivAt_const oi' (pt t x)).sub (hr (s.p t x))).add
        ((hαd.mul_const (s.p t x)).mul_const (1 - s.i t x)) |>.sub
        ((hβd.mul_const (s.i t x)).mul_const (1 - s.p t x))).add
        (hasDerivAt_const oi' (gammaFn q (s.o t x) * s.p t x * (1 - s.n t x)))).const_mul (a.ap t x)
      have hd2 := (((((hasDerivAt_const oi' (it t x -
          diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x)).sub (hr (s.i t x))).sub
        ((hαd.mul_const (s.p t x)).mul_const (1 - s.i t x))).add
        ((hβd.mul_const (s.i t x)).mul_const (1 - s.p t x))).add
        (hasDerivAt_const oi' (gammaFn q (s.o t x) * s.i t x * (1 - s.n t x)))).const_mul (a.ai t x)
      have hd5 := (((hasDerivAt_const oi' (wt t x +
          diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x)).add (hr (s.p t x))).add
        (hr (s.i t x))).const_mul (a.aw t x)
      have hc3 := hasDerivAt_const oi' (a.an t x * (nt t x -
        gammaFn q (s.o t x) * (s.i t x + s.p t x) * (1 - s.n t x)))
      have hc4 := hasDerivAt_const oi' (a.ao t x *
        (ot t x + q.δc * s.o t x * s.p t x - q.δs * (1 - s.o t x) * s.w t x))
      have htot := (((hd1.add hd2).add hc3).add hc4).add hd5
      refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_)).congr_deriv ?_
      · simp only [Pi.add_apply, Pi.sub_apply, lagrangian1DBulkIntegrand_def, alphaFn_def,
          betaFn_def, gammaFn_def, reacOp_def, reacRate_zero_gray]
      · dsimp only [G']; ring
  refine ((hasDerivAt_const q.oinv
    (objective1D q s p_d n_d l_d + ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x)).add
    h_blk).congr_of_eventuallyEq (Eventually.of_forall fun oi' ↦ ?_)
    |>.congr_deriv (by rw [zero_add])
  dsimp only [Pi.add_apply]
  rw [lagrangian1D_def,
    show objective1D { q with oinv := oi' } s p_d n_d l_d = objective1D q s p_d n_d l_d from
      objective1D_congr_ie rfl]
  ring

/-- Exact partial derivative of `lagrangian1D` with respect to hypoxic oxygen threshold `o_h`,
away from `o_m, o_i`. -/
theorem hasDerivAt_lagrangian1D_ohyp {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    (ho_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1, s.o t x ≠ q.om ∧ s.o t x ≠ q.oinv) :
    HasDerivAt (fun oh' ↦ lagrangian1D { q with ohyp := oh' } p₀ p_d n_d l_d s pt it nt ot wt a)
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        gammaDerivOhyp q (s.o t x) * (1 - s.n t x) *
          (s.p t x * a.ap t x + s.i t x * a.ai t x - (s.i t x + s.p t x) * a.an t x) -
        reacOpDerivOhyp1D q (s.w t x) (s.c t x) (s.o t x) (s.p t x) * (a.ap t x - a.aw t x) -
        reacOpDerivOhyp1D q (s.w t x) (s.c t x) (s.o t x) (s.i t x) * (a.ai t x - a.aw t x))
      q.ohyp := by
  obtain ⟨δm, hδm, ho_marg⟩ := exists_uniform_margin_avoid_thresholds hs.cont_o ho_ne
  let δr := min (δm / 2) ((q.oinv - q.ohyp) / 4)
  have hδr : 0 < δr := lt_min (half_pos hδm) (div_pos (sub_pos.mpr hq) (by norm_num))
  let T := Metric.closedBall q.ohyp δr ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  have h_hyp_ok : ∀ z ∈ T, z.1 < q.oinv ∧
      s.o z.2.1 z.2.2 ≠ ({ q with ohyp := z.1 } : ModelParams).om ∧ s.o z.2.1 z.2.2 ≠ q.oinv :=
    fun z hz ↦ by
      have hd : |z.1 - q.ohyp| ≤ δr := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hz.1
      have hd1 : δr ≤ δm / 2 := min_le_left _ _
      have hd2 : δr ≤ (q.oinv - q.ohyp) / 4 := min_le_right _ _
      obtain ⟨hm, hi⟩ := ho_marg z.2.1 hz.2.1 z.2.2 hz.2.2
      have hqm : ({ q with ohyp := z.1 } : ModelParams).om - q.om = (z.1 - q.ohyp) / 2 := by
        rw [ModelParams.om_def, ModelParams.om_def]; ring
      have h_om : |({ q with ohyp := z.1 } : ModelParams).om - q.om| ≤ δr / 2 := by
        rw [hqm, abs_div, abs_of_pos (two_pos (α := ℝ))]; linarith
      exact ⟨by linarith [abs_le.mp hd],
        fun h ↦ by
          have h0 : |s.o z.2.1 z.2.2 - q.om| =
              |({ q with ohyp := z.1 } : ModelParams).om - q.om| := by rw [h]
          linarith,
        fun h ↦ by rw [h, sub_self, abs_zero] at hi; linarith⟩
  have mkST : ∀ {g : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ},
      ContinuousOn (Function.uncurry g) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) →
      ContinuousOn (fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ g z.2.1 z.2.2) T := fun hg ↦
    hg.comp continuousOn_snd fun _ hz ↦ hz.2
  have hc := mkST (continuousOn_state1D_ops hq hs).1
  have c1 : ContinuousOn (fun _ : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) T :=
    continuousOn_const
  have hclamp : ∀ q' : ModelParams, q'.ohyp < q'.oinv → ∀ o : ℝ,
      reacOxygenFactor q' o = max 0 (min 1 ((o - q'.om) / (q'.oinv - q'.om))) := fun q' hq' o ↦ by
    have hden := q'.oinv_sub_om_pos hq'
    rw [reacOxygenFactor_def]
    split_ifs with h1 h2
    · rw [min_eq_left ((one_le_div hden).mpr (by linarith)), max_eq_right zero_le_one]
    · rw [min_eq_right ((div_le_one hden).mpr (by linarith)),
        max_eq_right (div_nonneg (sub_nonneg.mpr h2) hden.le)]
    · have h0 : (o - q'.om) / (q'.oinv - q'.om) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]
  have hof_c : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      reacOxygenFactor { q with ohyp := p.1 } (s.o p.2.1 p.2.2)) T := by
    have hrat : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        (s.o p.2.1 p.2.2 - (q.oinv + p.1) / 2) / (q.oinv - (q.oinv + p.1) / 2)) T :=
      ((mkST hs.cont_o).sub ((continuousOn_const.add continuousOn_fst).div_const 2)).div
        (continuousOn_const.sub ((continuousOn_const.add continuousOn_fst).div_const 2))
        fun p hp ↦ by linarith [(h_hyp_ok p hp).1]
    have hcont : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        max (0 : ℝ) (min 1 ((s.o p.2.1 p.2.2 - (q.oinv + p.1) / 2) /
          (q.oinv - (q.oinv + p.1) / 2)))) T :=
      (continuous_max.comp ((continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).prodMk
        (continuous_min.comp ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).prodMk
          continuous_id)))).comp_continuousOn hrat
    refine hcont.congr fun p hp ↦ ?_
    rw [hclamp { q with ohyp := p.1 } (h_hyp_ok p hp).1 (s.o p.2.1 p.2.2), ModelParams.om_def]
  have hr_c : ∀ f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ, ContinuousOn (Function.uncurry f)
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) →
      ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        reacOp { q with ohyp := p.1 } (s.w p.2.1 p.2.2) 0 (s.c p.2.1 p.2.2)
          (s.o p.2.1 p.2.2) (f p.2.1 p.2.2)) T := fun f hf ↦ by
    have heq : (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        reacOp { q with ohyp := p.1 } (s.w p.2.1 p.2.2) 0 (s.c p.2.1 p.2.2)
          (s.o p.2.1 p.2.2) (f p.2.1 p.2.2)) = fun p ↦
        reacOxygenFactor { q with ohyp := p.1 } (s.o p.2.1 p.2.2) *
          (q.ρ * s.w p.2.1 p.2.2) * f p.2.1 p.2.2 * (1 - s.c p.2.1 p.2.2) := by
      ext p; rw [reacOp_def, reacRate_zero_gray]
    rw [heq]; exact ((hof_c.mul (continuousOn_const.mul (mkST hs.cont_w))).mul (mkST hf)).mul
      (c1.sub hc)
  have hG_c : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      lagrangian1DBulkIntegrand { q with ohyp := p.1 } s pt it nt ot wt a p.2.1 p.2.2) T := by
    have hαp := mkST (continuousOn_state1D_ops hq hs).2.2.1
    have hβp := mkST (continuousOn_state1D_ops hq hs).2.2.2.1
    have hγp := ((continuousOn_const (c := q.γ₀)).mul
      ((continuous_smoothHeaviside omegaStandard).comp_continuousOn
        (continuousOn_fst.sub (mkST hs.cont_o))))
    have hD := mkST (continuousOn_state1D_ops hq hs).2.2.2.2.2
    have h1 := (mkST ha.cont_ap).mul (((((mkST hs.cont_pt).sub (hr_c s.p hs.cont_p)).add
      ((hαp.mul (mkST hs.cont_p)).mul (c1.sub (mkST hs.cont_i)))).sub
      ((hβp.mul (mkST hs.cont_i)).mul (c1.sub (mkST hs.cont_p)))).add
      ((hγp.mul (mkST hs.cont_p)).mul (c1.sub (mkST hs.cont_n))))
    have h2 := (mkST ha.cont_ai).mul ((((((mkST hs.cont_it).sub hD).sub
      (hr_c s.i hs.cont_i)).sub ((hαp.mul (mkST hs.cont_p)).mul (c1.sub (mkST hs.cont_i)))).add
      ((hβp.mul (mkST hs.cont_i)).mul (c1.sub (mkST hs.cont_p)))).add
      ((hγp.mul (mkST hs.cont_i)).mul (c1.sub (mkST hs.cont_n))))
    have h3 := (mkST ha.cont_an).mul ((mkST hs.cont_nt).sub
      ((hγp.mul ((mkST hs.cont_i).add (mkST hs.cont_p))).mul (c1.sub (mkST hs.cont_n))))
    have h4 := (mkST ha.cont_ao).mul ((((mkST hs.cont_ot).add
      (((continuousOn_const (c := q.δc)).mul (mkST hs.cont_o)).mul (mkST hs.cont_p)))).sub
      (((continuousOn_const (c := q.δs)).mul (c1.sub (mkST hs.cont_o))).mul (mkST hs.cont_w)))
    have h5 := (mkST ha.cont_aw).mul
      ((((mkST hs.cont_wt).add hD).add (hr_c s.p hs.cont_p)).add (hr_c s.i hs.cont_i))
    exact (((h1.add h2).add h3).add h4).add h5
  let G' : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun oh' t x ↦
    let q' := { q with ohyp := oh' }
    gammaDerivOhyp q' (s.o t x) * (1 - s.n t x) *
        (s.p t x * a.ap t x + s.i t x * a.ai t x - (s.i t x + s.p t x) * a.an t x) -
      reacOpDerivOhyp1D q' (s.w t x) (s.c t x) (s.o t x) (s.p t x) * (a.ap t x - a.aw t x) -
      reacOpDerivOhyp1D q' (s.w t x) (s.c t x) (s.o t x) (s.i t x) * (a.ai t x - a.aw t x)
  have hG'_c : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ G' p.1 p.2.1 p.2.2) T := by
    have hof_d : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        reacOxygenFactorDerivOhyp { q with ohyp := p.1 } (s.o p.2.1 p.2.2)) T := by
      rw [show (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
          reacOxygenFactorDerivOhyp { q with ohyp := p.1 } (s.o p.2.1 p.2.2)) =
          fun p ↦ (if (q.oinv + p.1) / 2 < s.o p.2.1 p.2.2 ∧ s.o p.2.1 p.2.2 < q.oinv
            then (1 : ℝ) else 0) *
            (-(2 * (q.oinv - s.o p.2.1 p.2.2)) / (q.oinv - p.1) ^ 2) by
        ext p; rw [reacOxygenFactorDerivOhyp_def, ModelParams.om_def]; dsimp only
        split_ifs <;> ring]
      refine (continuousOn_if_lt_between (mkST hs.cont_o)
        ((continuousOn_const.add continuousOn_fst).div_const 2) continuousOn_const
        (fun z hz ↦ (h_hyp_ok z hz).2.1) (fun z hz ↦ (h_hyp_ok z hz).2.2)).mul ?_
      exact ((continuousOn_const.mul (continuousOn_const.sub (mkST hs.cont_o))).neg).div
        ((continuousOn_const.sub continuousOn_fst).pow 2)
        fun z hz ↦ pow_ne_zero 2 (sub_ne_zero.mpr (h_hyp_ok z hz).1.ne')
    have hγd := (continuousOn_const (c := q.γ₀)).mul
      ((continuous_smoothHeavisideDeriv omegaStandard).comp_continuousOn
        (continuousOn_fst.sub (mkST hs.cont_o)))
    have hrd : ∀ f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ, ContinuousOn (Function.uncurry f)
        (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) →
        ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
          reacOpDerivOhyp1D { q with ohyp := p.1 } (s.w p.2.1 p.2.2) (s.c p.2.1 p.2.2)
            (s.o p.2.1 p.2.2) (f p.2.1 p.2.2)) T := fun f hf ↦ by
      simp_rw [reacOpDerivOhyp1D_def]
      exact ((hof_d.mul (continuousOn_const.mul (mkST hs.cont_w))).mul (mkST hf)).mul (c1.sub hc)
    exact ((hγd.mul (c1.sub (mkST hs.cont_n))).mul
      (((mkST hs.cont_p).mul (mkST ha.cont_ap)).add ((mkST hs.cont_i).mul (mkST ha.cont_ai))
        |>.sub (((mkST hs.cont_i).add (mkST hs.cont_p)).mul (mkST ha.cont_an)))).sub
      ((hrd s.p hs.cont_p).mul ((mkST ha.cont_ap).sub (mkST ha.cont_aw))) |>.sub
      ((hrd s.i hs.cont_i).mul ((mkST ha.cont_ai).sub (mkST ha.cont_aw)))
  have h_blk := hasDerivAt_spacetimeIntegral_of_continuousOn
    (G := fun oh' t x ↦ lagrangian1DBulkIntegrand { q with ohyp := oh' } s pt it nt ot wt a t x)
    hδr hG_c hG'_c
    fun oh' hoh' t ht x hx ↦ by
      have hz := h_hyp_ok (oh', t, x) ⟨Metric.ball_subset_closedBall hoh', ht, hx⟩
      have hγd := hasDerivAt_gammaFn_ohyp { q with ohyp := oh' } (s.o t x)
      have hofd := hasDerivAt_reacOxygenFactor_ohyp (q := { q with ohyp := oh' }) hz.1 hz.2.1 hz.2.2
      have hr : ∀ u : ℝ, HasDerivAt
          (fun oh'' ↦ reacOp { q with ohyp := oh'' } (s.w t x) 0 (s.c t x) (s.o t x) u)
          (reacOpDerivOhyp1D { q with ohyp := oh' } (s.w t x) (s.c t x) (s.o t x) u) oh' :=
        fun u ↦ by
          rw [reacOpDerivOhyp1D_def]
          simpa [reacOp_def, reacRate_zero_gray] using
            (((hofd.mul_const (q.ρ * s.w t x)).mul_const u).mul_const (1 - s.c t x))
      have hd1 := (((hasDerivAt_const oh' (pt t x +
          alphaFn q (s.o t x) * s.p t x * (1 - s.i t x) -
          betaFn q (s.o t x) * s.i t x * (1 - s.p t x))).sub (hr (s.p t x))).add
        ((hγd.mul_const (s.p t x)).mul_const (1 - s.n t x))).const_mul (a.ap t x)
      have hd2 := (((hasDerivAt_const oh' (it t x -
          diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x -
          alphaFn q (s.o t x) * s.p t x * (1 - s.i t x) +
          betaFn q (s.o t x) * s.i t x * (1 - s.p t x))).sub (hr (s.i t x))).add
        ((hγd.mul_const (s.i t x)).mul_const (1 - s.n t x))).const_mul (a.ai t x)
      have hd3 := ((hasDerivAt_const oh' (nt t x)).sub
        ((hγd.mul_const (s.i t x + s.p t x)).mul_const (1 - s.n t x))).const_mul (a.an t x)
      have hc4 := hasDerivAt_const oh' (a.ao t x *
        (ot t x + q.δc * s.o t x * s.p t x - q.δs * (1 - s.o t x) * s.w t x))
      have hd5 := (((hasDerivAt_const oh' (wt t x +
          diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x)).add (hr (s.p t x))).add
        (hr (s.i t x))).const_mul (a.aw t x)
      have htot := (((hd1.add hd2).add hd3).add hc4).add hd5
      refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_)).congr_deriv ?_
      · simp only [Pi.add_apply, Pi.sub_apply, lagrangian1DBulkIntegrand_def, alphaFn_def,
          betaFn_def]; ring
      · dsimp only [G']; rw [gammaDerivOhyp_def]; ring
  refine ((hasDerivAt_const q.ohyp
    (objective1D q s p_d n_d l_d + ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x)).add
    h_blk).congr_of_eventuallyEq (Eventually.of_forall fun oh' ↦ ?_)
    |>.congr_deriv (by rw [zero_add])
  dsimp only [Pi.add_apply]
  rw [lagrangian1D_def,
    show objective1D { q with ohyp := oh' } s p_d n_d l_d = objective1D q s p_d n_d l_d from
      objective1D_congr_ie rfl]
  ring

/-- Exact partial derivative of `lagrangian1D` with respect to the edema visibility threshold
`i_e`. -/
theorem hasDerivAt_lagrangian1D_ie {q : ModelParams}
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (hp_d : ContinuousOn p_d (omegaBox 1))
    (hn_d : ContinuousOn n_d (omegaBox 1)) (hl_d : ContinuousOn l_d (omegaBox 1)) :
    HasDerivAt (fun ie' ↦ lagrangian1D { q with iₑ := ie' } p₀ p_d n_d l_d s pt it nt ot wt a)
      (∫ x in omegaBox 1,
        (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ - l_d x) *
          obsLDerivIe (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ) q.iₑ := by
  have h1 := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  let S := Metric.closedBall q.iₑ 1 ×ˢ omegaBox 1
  have mk1 : ∀ {g : EuclideanSpace ℝ (Fin 1) → ℝ}, ContinuousOn g (omegaBox 1) →
      ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦ g z.2) S := fun hg ↦
    hg.comp continuousOn_snd fun _ hz ↦ hz.2
  have hp1 := mk1 (continuousOn_at h1 hs.cont_p)
  have hi1 := mk1 (continuousOn_at h1 hs.cont_i)
  have hn1 := mk1 (continuousOn_at h1 hs.cont_n)
  have hw1 := mk1 (continuousOn_at h1 hs.cont_w)
  obtain ⟨hcP, hcN, _⟩ := continuousOn_obs_comp hp1 hi1 hn1 hw1 q.iₑ
  have hHe := (continuous_smoothHeaviside omegaEdema).comp_continuousOn
    (hi1.sub continuousOn_fst)
  have hDe := (continuous_smoothHeavisideDeriv omegaEdema).comp_continuousOn
    (hi1.sub continuousOn_fst)
  have hL_c : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      obsL (s.p 1 z.2) (s.i 1 z.2) (s.n 1 z.2) (s.w 1 z.2) 0 0 z.1) S := by
    simp_rw [obsL_def]; exact ((continuousOn_const.sub hcP).sub hcN).mul hHe
  have hDe_c : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      obsLDerivIe (s.p 1 z.2) (s.i 1 z.2) (s.n 1 z.2) (s.w 1 z.2) 0 0 z.1) S := by
    simp_rw [obsLDerivIe_def]; exact (((continuousOn_const.sub hcP).sub hcN).mul hDe).neg
  have hF := hasDerivAt_spatialIntegral_of_continuousOn (ε₀ := q.iₑ) zero_lt_one
    (F := fun ie' x ↦ (1 / 2 : ℝ) *
      (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 ie' - l_d x) ^ 2)
    (F' := fun ie' x ↦ (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 ie' - l_d x) *
      obsLDerivIe (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 ie')
    (show ContinuousOn (Function.uncurry fun ie' x ↦ (1 / 2 : ℝ) *
        (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 ie' - l_d x) ^ 2) S from
      continuousOn_const.mul ((hL_c.sub (mk1 hl_d)).pow 2))
    (show ContinuousOn (Function.uncurry fun ie' x ↦
        (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 ie' - l_d x) *
          obsLDerivIe (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 ie') S from
      (hL_c.sub (mk1 hl_d)).mul hDe_c)
    fun ie' _ x _ ↦ by
      have hd := (((hasDerivAt_obsL_ie (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 ie').sub_const
        (l_d x)).pow 2).const_mul (1 / 2 : ℝ)
      exact hd.congr_deriv (by ring)
  let Crest : ℝ := ((1 / 2 : ℝ) * (∫ x in omegaBox 1,
      ((obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - p_d x) ^ 2 +
        (obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - n_d x) ^ 2))) +
    (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, lagrangian1DBulkIntegrand q s pt it nt ot wt a t x) +
    ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x
  refine ((hasDerivAt_const q.iₑ Crest).add hF).congr_of_eventuallyEq (Eventually.of_forall
    fun ie' ↦ ?_) |>.congr_deriv (by simp)
  dsimp only [Pi.add_apply]; rw [lagrangian1D_def, objective1D_def]
  rw [show ({ q with iₑ := ie' } : ModelParams).iₑ = ie' from rfl]
  obtain ⟨hP0, hN0, hL0⟩ := continuousOn_obs_comp (continuousOn_at h1 hs.cont_p)
    (continuousOn_at h1 hs.cont_i) (continuousOn_at h1 hs.cont_n)
    (continuousOn_at h1 hs.cont_w) ie'
  have heq : ∫ x in omegaBox 1,
        ((obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - p_d x) ^ 2 +
          (obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - n_d x) ^ 2 +
          (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 ie' - l_d x) ^ 2) =
      (∫ x in omegaBox 1,
        ((obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - p_d x) ^ 2 +
          (obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - n_d x) ^ 2)) +
      ∫ x in omegaBox 1,
        (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 ie' - l_d x) ^ 2 :=
    (spatialIntegral_add (((hP0.sub hp_d).pow 2).add ((hN0.sub hn_d).pow 2))
      ((hL0.sub hl_d).pow 2)).symm
  have hb_eq : ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        lagrangian1DBulkIntegrand { q with iₑ := ie' } s pt it nt ot wt a t x =
      ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        lagrangian1DBulkIntegrand q s pt it nt ot wt a t x := by
    refine intervalIntegral.integral_congr fun t _ ↦ setIntegral_congr_fun
      (measurableSet_omegaBox 1) fun x _ ↦ by
        simp only [lagrangian1DBulkIntegrand_def, alphaFn_def, betaFn_def, gammaFn_def]
        simp_rw [reacOp_congr_fields { q with iₑ := ie' } q rfl rfl rfl]
  rw [hb_eq, MeasureTheory.integral_const_mul]
  dsimp only [Crest]; rw [heq, mul_add]; ring

/-! ### Non-Vacuity Witnesses -/

/-- At `q = ModelParams.midpoint` and oxygen level `o = 0.55 ∈ (o_m, o_i)`, the three piecewise
oxygen derivatives `reacOxygenFactorDeriv`, `reacOxygenFactorDerivOinv`, and
`reacOxygenFactorDerivOhyp` are all strictly nonzero. -/
theorem midpoint_oxygen_derivs_ne_zero :
    (0.55 : ℝ) ≠ ModelParams.midpoint.om ∧ (0.55 : ℝ) ≠ ModelParams.midpoint.oinv ∧
      reacOxygenFactorDeriv ModelParams.midpoint 0.55 ≠ 0 ∧
      reacOxygenFactorDerivOinv ModelParams.midpoint 0.55 ≠ 0 ∧
      reacOxygenFactorDerivOhyp ModelParams.midpoint 0.55 ≠ 0 := by
  have hoi : ModelParams.midpoint.oinv = 0.6 := ModelParams.midpoint_oinv
  have hoh : ModelParams.midpoint.ohyp = 0.4005 := ModelParams.midpoint_ohyp
  have hom : ModelParams.midpoint.om = 0.50025 := ModelParams.midpoint_om
  refine ⟨by rw [hom]; norm_num, by rw [hoi]; norm_num, ?_, ?_, ?_⟩
  · rw [reacOxygenFactorDeriv_def, hom, hoi]; norm_num
  · rw [reacOxygenFactorDerivOinv_def, hom, hoi, hoh]; norm_num
  · rw [reacOxygenFactorDerivOhyp_def, hom, hoi, hoh]; norm_num

/-- Non-vacuous classical witness showing `ForwardAdmissible1D`, `AdjointAdmissible1D`,
`IsAdjointSolution1D`, and the away-from-breakpoints condition `o ≠ o_m, o_i` are jointly
inhabited on `ModelParams.midpoint` with a genuinely nonzero, time-varying adjoint field
(`a.ap 1 0 ≠ 0`). -/
theorem exists_nonzero_adjointSolution1D_witness :
    ∃ (p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ)
      (s : ForwardState1D) (pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (a : AdjointState1D) (apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      ForwardAdmissible1D s pt it nt ot wt ∧
      AdjointAdmissible1D a apt ait ant aot awt ∧
      IsAdjointSolution1D ModelParams.midpoint p_d n_d l_d s a apt ait ant aot awt ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1,
        s.o t x ≠ ModelParams.midpoint.om ∧ s.o t x ≠ ModelParams.midpoint.oinv) ∧
      a.ap 1 0 ≠ 0 := by
  let q := ModelParams.midpoint
  let cp := -obsPDerivP 0 0 0 0 0 0
  let ci := -obsPDerivI 0 0 0 0 0 0
  let cn := -obsPDerivN 0 0 0 0 0 0
  let cw := -obsPDerivW 0 0 0 0 0 0
  let α := alphaFn q 0.55
  let β := betaFn q 0.55
  let γ := gammaFn q 0.55
  have hα_pos : 0 < α :=
    mul_pos ModelParams.isPhysical_midpoint.pos_all.2.2.1 (smoothHeaviside_pos omegaStandard _)
  have hβ_pos : 0 < β :=
    mul_pos ModelParams.isPhysical_midpoint.pos_all.2.2.2.1 (smoothHeaviside_pos omegaStandard _)
  have hαβ_ne : α + β ≠ 0 := (add_pos hα_pos hβ_pos).ne'
  let M : ℝ → ℝ := fun t ↦ (β * (cp - cn) + α * (ci - cn)) * Real.exp (γ * (t - 1))
  let D : ℝ → ℝ := fun t ↦ (cp - ci) * Real.exp ((α + β + γ) * (t - 1))
  let fp : ℝ → ℝ := fun t ↦ cn + (M t + α * D t) / (α + β)
  let fi : ℝ → ℝ := fun t ↦ cn + (M t - β * D t) / (α + β)
  let fpt : ℝ → ℝ := fun t ↦ (γ * M t + α * (α + β + γ) * D t) / (α + β)
  let fit : ℝ → ℝ := fun t ↦ (γ * M t - β * (α + β + γ) * D t) / (α + β)
  have hM_d : ∀ t : ℝ, HasDerivAt M (γ * M t) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul γ
    have h2 := ((Real.hasDerivAt_exp (γ * (t - 1))).comp t h1).const_mul
      (β * (cp - cn) + α * (ci - cn))
    exact h2.congr_deriv (by dsimp only [M]; ring)
  have hD_d : ∀ t : ℝ, HasDerivAt D ((α + β + γ) * D t) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul (α + β + γ)
    have h2 := ((Real.hasDerivAt_exp ((α + β + γ) * (t - 1))).comp t h1).const_mul (cp - ci)
    exact h2.congr_deriv (by dsimp only [D]; ring)
  have hfp_d : ∀ t : ℝ, HasDerivAt fp (fpt t) t := fun t ↦ by
    have h1 := (((hM_d t).add ((hD_d t).const_mul α)).div_const (α + β)).const_add cn
    exact h1.congr_deriv (by dsimp only [fpt]; ring)
  have hfi_d : ∀ t : ℝ, HasDerivAt fi (fit t) t := fun t ↦ by
    have h1 := (((hM_d t).sub ((hD_d t).const_mul β)).div_const (α + β)).const_add cn
    exact h1.congr_deriv (by dsimp only [fit]; ring)
  have hfp_c : Continuous fp :=
    continuous_const.add (((((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).add
      (continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))))))).div_const (α + β)))
  have hfi_c : Continuous fi :=
    continuous_const.add (((((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).sub
      (continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))))))).div_const (α + β)))
  have hfpt_c : Continuous fpt :=
    ((continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))))).add
      (continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))))).div_const (α + β)
  have hfit_c : Continuous fit :=
    ((continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))))).sub
      (continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))))).div_const (α + β)
  let s : ForwardState1D :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0.55, fun _ _ ↦ 0⟩
  let z0 : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let a : AdjointState1D :=
    ⟨fun t _ ↦ fp t, fun t _ ↦ fi t, fun _ _ ↦ cn, fun _ _ ↦ 0, fun _ _ ↦ cw⟩
  let apt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ fpt t
  let ait : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ fit t
  let p_d : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ obsP 0 0 0 0 0 0 - 1
  let n_d : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ obsN 0 0 0 0 0 0
  let l_d : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ obsL 0 0 0 0 0 0 q.iₑ
  have hdiff0 : ∀ x : EuclideanSpace ℝ (Fin 1), diffOp (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) x = 0 :=
    fun x ↦ by simp [diffOp_def, spatialDiv_apply]
  have hs_adm : ForwardAdmissible1D s z0 z0 z0 z0 z0 :=
    { hasDeriv_p := fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _
      hasDeriv_i := fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _
      hasDeriv_n := fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _
      hasDeriv_o := fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _
      hasDeriv_w := fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _
      contDiff_i := fun _ _ ↦ contDiff_const
      contDiff_w := fun _ _ ↦ contDiff_const
      periodic_i := fun _ _ ↦ IsPeriodicBox.const 0
      periodic_w := fun _ _ ↦ IsPeriodicBox.const 0
      cont_p := continuousOn_const, cont_i := continuousOn_const, cont_n := continuousOn_const
      cont_o := continuousOn_const, cont_w := continuousOn_const
      cont_pt := continuousOn_const, cont_it := continuousOn_const, cont_nt := continuousOn_const
      cont_ot := continuousOn_const, cont_wt := continuousOn_const
      cont_diff := (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ by
        dsimp only [Function.uncurry]; simp [s, diffOp_def, spatialDiv_apply] }
  have ha_adm : AdjointAdmissible1D a apt ait z0 z0 z0 :=
    { hasDeriv_ap := fun _ _ t _ ↦ hfp_d t, hasDeriv_ai := fun _ _ t _ ↦ hfi_d t
      hasDeriv_an := fun _ _ _ _ ↦ hasDerivAt_const _ _
      hasDeriv_ao := fun _ _ _ _ ↦ hasDerivAt_const _ _
      hasDeriv_aw := fun _ _ _ _ ↦ hasDerivAt_const _ _
      contDiff_ai := fun _ _ ↦ contDiff_const, contDiff_aw := fun _ _ ↦ contDiff_const
      periodic_ai := fun t _ ↦ IsPeriodicBox.const (fi t)
      periodic_aw := fun _ _ ↦ IsPeriodicBox.const cw
      cont_ap := (hfp_c.comp continuous_fst).continuousOn
      cont_ai := (hfi_c.comp continuous_fst).continuousOn
      cont_an := continuousOn_const, cont_ao := continuousOn_const, cont_aw := continuousOn_const
      cont_apt := (hfpt_c.comp continuous_fst).continuousOn
      cont_ait := (hfit_c.comp continuous_fst).continuousOn
      cont_ant := continuousOn_const, cont_aot := continuousOn_const
      cont_awt := continuousOn_const }
  have hfp1 : fp 1 = cp := by dsimp only [fp, M, D]; simp; field_simp [hαβ_ne]; ring
  have hfi1 : fi 1 = ci := by dsimp only [fi, M, D]; simp; field_simp [hαβ_ne]; ring
  have hcp_ne : cp ≠ 0 := by
    dsimp only [cp]
    simp_rw [obsPDerivP_def, obsCDerivC_def, obsC_def, smoothHeavisideDeriv_def,
      smoothHeaviside_def, omegaStandard_def]
    simp; norm_num
  have hc0 : ∀ t x, s.c t x = 0 := fun t x ↦ by simp [ForwardState1D.c_apply, s]
  have hadj : IsAdjointSolution1D q p_d n_d l_d s a apt ait z0 z0 z0 :=
    { hasDeriv_ap := fun _ _ t _ ↦ hfp_d t, hasDeriv_ai := fun _ _ t _ ↦ hfi_d t
      hasDeriv_an := fun _ _ _ _ ↦ hasDerivAt_const _ _
      hasDeriv_ao := fun _ _ _ _ ↦ hasDerivAt_const _ _
      hasDeriv_aw := fun _ _ _ _ ↦ hasDerivAt_const _ _
      contDiff_ai := fun _ _ ↦ contDiff_const, contDiff_aw := fun _ _ ↦ contDiff_const
      periodic_ai := fun t _ ↦ IsPeriodicBox.const (fi t)
      periodic_aw := fun _ _ ↦ IsPeriodicBox.const cw
      pde_ap := fun t _ x _ ↦ by
        rw [hc0, reacOpDerivSelf_eq, reacOpDerivOther_eq]
        dsimp only [a, s, apt, fpt, fp, fi, M, D, α, β, γ]
        field_simp [hαβ_ne]; ring
      pde_ai := fun t _ x _ ↦ by
        rw [hc0, reacOpDerivSelf_eq, reacOpDerivOther_eq,
          show diffOp (fun _ ↦ q.κ * 0) (fun _ ↦ fi t) x = 0 by simp [diffOp_def, spatialDiv_apply],
          show diffOp (fun _ ↦ q.κ * 0) (fun _ ↦ cw) x = 0 by simp [diffOp_def, spatialDiv_apply]]
        dsimp only [a, s, ait, fit, fp, fi, M, D, α, β, γ]
        field_simp [hαβ_ne]; ring
      pde_an := fun t _ x _ ↦ by
        simp [reacOpDerivOther_eq, a, s, z0]
      pde_ao := fun t _ x _ ↦ by
        have hne1 := midpoint_oxygen_derivs_ne_zero.1
        have hne2 := midpoint_oxygen_derivs_ne_zero.2.1
        rw [hc0]; dsimp only [s]
        simp [reacOpDerivO_eq (q := q) ModelParams.isPhysical_midpoint.2 _ _ hne1 hne2, a, z0]
      pde_aw := fun t _ x _ ↦ by
        have hg0 : spatialGrad (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) x = 0 := by
          ext i; simp [spatialGrad_apply]
        simp [reacOpDerivW_eq, hg0, a, s, z0]
      term_ap := fun x _ ↦ by dsimp only [a, s, p_d, n_d, l_d]; rw [hfp1]; dsimp only [cp]; ring
      term_ai := fun x _ ↦ by dsimp only [a, s, p_d, n_d, l_d]; rw [hfi1]; dsimp only [ci]; ring
      term_an := fun x _ ↦ by dsimp only [a, s, p_d, n_d, l_d, cn]; ring
      term_ao := fun x _ ↦ rfl
      term_aw := fun x _ ↦ by dsimp only [a, s, p_d, n_d, l_d, cw]; ring }
  exact ⟨p_d, n_d, l_d, s, z0, z0, z0, z0, z0, a, apt, ait, z0, z0, z0,
    hs_adm, ha_adm, hadj,
    fun _ _ _ _ ↦ ⟨midpoint_oxygen_derivs_ne_zero.1, midpoint_oxygen_derivs_ne_zero.2.1⟩,
    by dsimp only [a]; rw [hfp1]; exact hcp_ne⟩

end

end Papers.arxiv_2408_13903
