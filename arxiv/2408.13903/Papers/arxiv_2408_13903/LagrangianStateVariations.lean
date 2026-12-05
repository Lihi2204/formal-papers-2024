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
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# State Gateaux Derivatives and Stationarity of the 1D Lagrangian

Formalizes exact Gateaux derivatives (`hasDerivAt_lagrangian1D_{p,n,i,w,o}`) and adjoint-solution
stationarity (`hasDerivAt_lagrangian1D_{p,n,i,w,o}_eq_zero`) of `lagrangian1D` along smooth
periodic perturbations of the five 1D state fields `(p, i, n, o, w)`.

## Main declarations

* `hasDerivAt_lagrangian1D_p`, `hasDerivAt_lagrangian1D_p_eq_zero`.
* `hasDerivAt_lagrangian1D_n`, `hasDerivAt_lagrangian1D_n_eq_zero`.
* `hasDerivAt_lagrangian1D_i`, `hasDerivAt_lagrangian1D_i_eq_zero`.
* `hasDerivAt_lagrangian1D_w`, `hasDerivAt_lagrangian1D_w_eq_zero`.
* `hasDerivAt_lagrangian1D_o`, `hasDerivAt_lagrangian1D_o_eq_zero`.

## Source correspondence

* `methods.tex` (Eq. (21) `eq:adjoint_equations_1D`).

## Formalization notes

See `Papers/arxiv-2408.13903/Errata.lean` for formal counterexamples to the printed `a_w` PDE;
`hasDerivAt_lagrangian1D_w` and `hasDerivAt_lagrangian1D_w_eq_zero` use the exact variational
`a_w` equation.
-/

@[expose] public section

namespace Papers.arxiv_2408_13903

open Filter InnerProductSpace MeasureTheory Set PaperLib.Analysis.PDE
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

/-! ### State Gateaux Derivatives and Stationarity (`eq:adjoint_equations_1D`) -/

/-- Exact Gateaux derivative at `ε = 0` of `lagrangian1D` along a perturbation `(δp, δpt)` of
the proliferative state component `(p, pt)`. -/
theorem hasDerivAt_lagrangian1D_p {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    (hp₀ : ContinuousOn p₀ (omegaBox 1)) (hp_d : ContinuousOn p_d (omegaBox 1))
    (hn_d : ContinuousOn n_d (omegaBox 1)) (hl_d : ContinuousOn l_d (omegaBox 1))
    {δp δpt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδp_d : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ δp τ x) (δpt t x) (Set.Icc (0 : ℝ) 1) t)
    (hδp_c : ContinuousOn (Function.uncurry δp) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδpt_c : ContinuousOn (Function.uncurry δpt) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    HasDerivAt
      (fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
        { s with p := fun t x ↦ s.p t x + ε * δp t x }
        (fun t x ↦ pt t x + ε * δpt t x) it nt ot wt a)
      ((∫ x in omegaBox 1, δp 1 x *
        (a.ap 1 x +
         (obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - p_d x) *
          obsPDerivP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
         (obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - n_d x) *
          obsNDerivP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
         (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ - l_d x) *
          obsLDerivP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ)) +
       ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, δp t x *
         (-apt t x -
          reacOpDerivSelf q (s.w t x) 0 (s.c t x) (s.o t x) (s.p t x) * (a.ap t x - a.aw t x) +
          alphaFn q (s.o t x) * (1 - s.i t x) * (a.ap t x - a.ai t x) +
          betaFn q (s.o t x) * s.i t x * (a.ap t x - a.ai t x) +
          gammaFn q (s.o t x) * (1 - s.n t x) * (a.ap t x - a.an t x) -
          reacOpDerivOther q (s.w t x) 0 (s.o t x) (s.i t x) * (a.ai t x - a.aw t x) +
          q.δc * s.o t x * a.ao t x)) 0 := by
  have h1 := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  obtain ⟨hc, ho, hα, hβ, hγ, _⟩ := continuousOn_state1D_ops hq hs
  let R := fun t x ↦
    -(reacOxygenFactor q (s.o t x) * (q.ρ * s.w t x) * (1 - s.c t x - s.p t x)) *
        (a.ap t x - a.aw t x) +
      alphaFn q (s.o t x) * (1 - s.i t x) * (a.ap t x - a.ai t x) +
      betaFn q (s.o t x) * s.i t x * (a.ap t x - a.ai t x) +
      gammaFn q (s.o t x) * (1 - s.n t x) * (a.ap t x - a.an t x) -
      (-(reacOxygenFactor q (s.o t x) * (q.ρ * s.w t x) * s.i t x)) * (a.ai t x - a.aw t x) +
      q.δc * s.o t x * a.ao t x
  let sST := Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1
  have c1 : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) sST := continuousOn_const
  have cρ : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.ρ) sST := continuousOn_const
  have cδc : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.δc) sST := continuousOn_const
  have hR_c : ContinuousOn (Function.uncurry R) sST :=
    (((((ho.mul (cρ.mul hs.cont_w)).mul ((c1.sub hc).sub hs.cont_p)).neg.mul
      (ha.cont_ap.sub ha.cont_aw)).add
      ((hα.mul (c1.sub hs.cont_i)).mul (ha.cont_ap.sub ha.cont_ai))).add
      ((hβ.mul hs.cont_i).mul (ha.cont_ap.sub ha.cont_ai))).add
      ((hγ.mul (c1.sub hs.cont_n)).mul (ha.cont_ap.sub ha.cont_an)) |>.sub
      ((ho.mul (cρ.mul hs.cont_w)).mul hs.cont_i |>.neg.mul (ha.cont_ai.sub ha.cont_aw)) |>.add
      ((cδc.mul hs.cont_o).mul ha.cont_ao)
  let C₂ := fun t x ↦
    (a.ap t x - a.aw t x) * (reacOxygenFactor q (s.o t x) * (q.ρ * s.w t x) * δp t x ^ 2)
  have hC₂ : ContinuousOn (Function.uncurry C₂) sST :=
    (ha.cont_ap.sub ha.cont_aw).mul ((ho.mul (cρ.mul hs.cont_w)).mul (hδp_c.pow 2))
  have hd := hasDerivAt_lagrangian1D_quad_slot (iₑ := q.iₑ)
    (L := fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
      { s with p := fun t x ↦ s.p t x + ε * δp t x }
      (fun t x ↦ pt t x + ε * δpt t x) it nt ot wt a)
    (continuousOn_at h1 hs.cont_p) (continuousOn_at h1 hs.cont_i)
    (continuousOn_at h1 hs.cont_n) (continuousOn_at h1 hs.cont_w) hp_d hn_d hl_d 0
    ha.hasDeriv_ap hδp_d ha.cont_ap ha.cont_apt hδp_c hδpt_c
    (continuousOn_bulkIntegrand hq hs ha)
    (C_lin := fun t x ↦ δp t x * R t x)
    (show ContinuousOn (Function.uncurry fun t x ↦ δp t x * R t x) sST from hδp_c.mul hR_c)
    hC₂
    (I₀ := ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x) (fun ε ↦ by
      rw [lagrangian1D_def, objective1D_def, dataMisfitObj_def]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
      have hi := initIntegrand_add_slot hp₀ hs ha ha.cont_ap hδp_c (s := s) (a := a)
        (f := lagrangian1DInitIntegrand p₀ { s with p := fun τ y ↦ s.p τ y + ε * δp τ y } a) ε
        fun x _ ↦ by simp only [lagrangian1DInitIntegrand_def]; ring
      have hb : ∀ t x, lagrangian1DBulkIntegrand q { s with p := fun τ y ↦ s.p τ y + ε * δp τ y }
          (fun τ y ↦ pt τ y + ε * δpt τ y) it nt ot wt a t x =
          lagrangian1DBulkIntegrand q s pt it nt ot wt a t x +
            ε * (a.ap t x * δpt t x + δp t x * R t x) + ε ^ 2 * C₂ t x := fun t x ↦ by
        simp only [lagrangian1DBulkIntegrand_def, ForwardState1D.c_apply]
        simp only [reacOp_def, reacRate_zero_gray, R, C₂, ForwardState1D.c_apply]; ring
      have hbi : ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
            lagrangian1DBulkIntegrand q { s with p := fun τ y ↦ s.p τ y + ε * δp τ y }
              (fun τ y ↦ pt τ y + ε * δpt τ y) it nt ot wt a t x =
          ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
            lagrangian1DBulkIntegrand q s pt it nt ot wt a t x +
              ε * (a.ap t x * δpt t x + δp t x * R t x) + ε ^ 2 * C₂ t x :=
        intervalIntegral.integral_congr fun t _ ↦ setIntegral_congr_fun (measurableSet_omegaBox 1)
          fun x _ ↦ hb t x
      rw [hbi, hi]; ring)
  refine hd.congr_deriv ?_
  simp only [obsAxisDeriv_zero]
  rw [spacetimeIntegral_add (f₁ := fun t x ↦ -apt t x * δp t x) (f₂ := fun t x ↦ δp t x * R t x)
    (ha.cont_apt.neg.mul hδp_c) (hδp_c.mul hR_c)]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ setIntegral_congr_fun (measurableSet_omegaBox 1)
    fun x _ ↦ ?_
  rw [reacOpDerivSelf_eq, reacOpDerivOther_eq]; dsimp only [R]; ring

/-- Stationarity of `lagrangian1D` under `(p, pt)` variations when `(s, a)` satisfies
`IsAdjointSolution1D`. -/
theorem hasDerivAt_lagrangian1D_p_eq_zero {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    (hadj : IsAdjointSolution1D q p_d n_d l_d s a apt ait ant aot awt)
    (hp₀ : ContinuousOn p₀ (omegaBox 1)) (hp_d : ContinuousOn p_d (omegaBox 1))
    (hn_d : ContinuousOn n_d (omegaBox 1)) (hl_d : ContinuousOn l_d (omegaBox 1))
    {δp δpt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδp_d : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ δp τ x) (δpt t x) (Set.Icc (0 : ℝ) 1) t)
    (hδp_c : ContinuousOn (Function.uncurry δp) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδpt_c : ContinuousOn (Function.uncurry δpt) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    HasDerivAt
      (fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
        { s with p := fun t x ↦ s.p t x + ε * δp t x }
        (fun t x ↦ pt t x + ε * δpt t x) it nt ot wt a) 0 0 := by
  have hd := hasDerivAt_lagrangian1D_p hq hs ha hp₀ hp_d hn_d hl_d hδp_d hδp_c hδpt_c
  rwa [lagrangian1D_stationarity_vanish hadj.term_ap hadj.pde_ap] at hd

/-- Exact Gateaux derivative at `ε = 0` of `lagrangian1D` along a perturbation `(δn, δnt)` of
the necrotic state component `(n, nt)`. -/
theorem hasDerivAt_lagrangian1D_n {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    (hp₀ : ContinuousOn p₀ (omegaBox 1)) (hp_d : ContinuousOn p_d (omegaBox 1))
    (hn_d : ContinuousOn n_d (omegaBox 1)) (hl_d : ContinuousOn l_d (omegaBox 1))
    {δn δnt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδn_d : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ δn τ x) (δnt t x) (Set.Icc (0 : ℝ) 1) t)
    (hδn_c : ContinuousOn (Function.uncurry δn) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδnt_c : ContinuousOn (Function.uncurry δnt) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    HasDerivAt
      (fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
        { s with n := fun t x ↦ s.n t x + ε * δn t x }
        pt it (fun t x ↦ nt t x + ε * δnt t x) ot wt a)
      ((∫ x in omegaBox 1, δn 1 x *
        (a.an 1 x +
         (obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - p_d x) *
          obsPDerivN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
         (obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - n_d x) *
          obsNDerivN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
         (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ - l_d x) *
          obsLDerivN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ)) +
       ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, δn t x *
         (-ant t x +
          gammaFn q (s.o t x) *
            ((s.i t x + s.p t x) * a.an t x - s.i t x * a.ai t x - s.p t x * a.ap t x) -
          reacOpDerivOther q (s.w t x) 0 (s.o t x) (s.p t x) * (a.ap t x - a.aw t x) -
          reacOpDerivOther q (s.w t x) 0 (s.o t x) (s.i t x) * (a.ai t x - a.aw t x))) 0 := by
  have h1 := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  obtain ⟨_, ho, _, _, hγ, _⟩ := continuousOn_state1D_ops hq hs
  let R := fun t x ↦
    gammaFn q (s.o t x) *
      ((s.i t x + s.p t x) * a.an t x - s.i t x * a.ai t x - s.p t x * a.ap t x) -
      (-(reacOxygenFactor q (s.o t x) * (q.ρ * s.w t x) * s.p t x)) * (a.ap t x - a.aw t x) -
      (-(reacOxygenFactor q (s.o t x) * (q.ρ * s.w t x) * s.i t x)) * (a.ai t x - a.aw t x)
  let sST := Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1
  have cρ : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.ρ) sST := continuousOn_const
  have hR_c : ContinuousOn (Function.uncurry R) sST :=
    ((hγ.mul ((((hs.cont_i.add hs.cont_p).mul ha.cont_an).sub
      (hs.cont_i.mul ha.cont_ai)).sub (hs.cont_p.mul ha.cont_ap))).sub
      ((ho.mul (cρ.mul hs.cont_w)).mul hs.cont_p |>.neg.mul (ha.cont_ap.sub ha.cont_aw))).sub
      ((ho.mul (cρ.mul hs.cont_w)).mul hs.cont_i |>.neg.mul (ha.cont_ai.sub ha.cont_aw))
  have hd := hasDerivAt_lagrangian1D_quad_slot (iₑ := q.iₑ)
    (L := fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
      { s with n := fun t x ↦ s.n t x + ε * δn t x }
      pt it (fun t x ↦ nt t x + ε * δnt t x) ot wt a)
    (continuousOn_at h1 hs.cont_p) (continuousOn_at h1 hs.cont_i)
    (continuousOn_at h1 hs.cont_n) (continuousOn_at h1 hs.cont_w) hp_d hn_d hl_d 2
    ha.hasDeriv_an hδn_d ha.cont_an ha.cont_ant hδn_c hδnt_c
    (continuousOn_bulkIntegrand hq hs ha)
    (C_lin := fun t x ↦ δn t x * R t x)
    (show ContinuousOn (Function.uncurry fun t x ↦ δn t x * R t x) sST from hδn_c.mul hR_c)
    (C₂ := fun _ _ ↦ (0 : ℝ))
    (show ContinuousOn (Function.uncurry fun _ _ ↦ (0 : ℝ)) sST from continuousOn_const)
    (I₀ := ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x) (fun ε ↦ by
      rw [lagrangian1D_def, objective1D_def, dataMisfitObj_def]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
      have hi := initIntegrand_add_slot hp₀ hs ha ha.cont_an hδn_c (s := s) (a := a)
        (f := lagrangian1DInitIntegrand p₀ { s with n := fun τ y ↦ s.n τ y + ε * δn τ y } a) ε
        fun x _ ↦ by simp only [lagrangian1DInitIntegrand_def]; ring
      have hb : ∀ t x, lagrangian1DBulkIntegrand q { s with n := fun τ y ↦ s.n τ y + ε * δn τ y }
          pt it (fun τ y ↦ nt τ y + ε * δnt τ y) ot wt a t x =
          lagrangian1DBulkIntegrand q s pt it nt ot wt a t x +
            ε * (a.an t x * δnt t x + δn t x * R t x) + ε ^ 2 * 0 := fun t x ↦ by
        simp only [lagrangian1DBulkIntegrand_def, ForwardState1D.c_apply]
        simp only [reacOp_def, reacRate_zero_gray, R]; ring
      have hbi : ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
            lagrangian1DBulkIntegrand q { s with n := fun τ y ↦ s.n τ y + ε * δn τ y }
              pt it (fun τ y ↦ nt τ y + ε * δnt τ y) ot wt a t x =
          ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
            lagrangian1DBulkIntegrand q s pt it nt ot wt a t x +
              ε * (a.an t x * δnt t x + δn t x * R t x) + ε ^ 2 * 0 :=
        intervalIntegral.integral_congr fun t _ ↦ setIntegral_congr_fun (measurableSet_omegaBox 1)
          fun x _ ↦ hb t x
      rw [hbi, hi]; ring)
  refine hd.congr_deriv ?_
  simp only [obsAxisDeriv_two]
  rw [spacetimeIntegral_add (f₁ := fun t x ↦ -ant t x * δn t x) (f₂ := fun t x ↦ δn t x * R t x)
    (ha.cont_ant.neg.mul hδn_c) (hδn_c.mul hR_c)]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ setIntegral_congr_fun (measurableSet_omegaBox 1)
    fun x _ ↦ ?_
  rw [reacOpDerivOther_eq, reacOpDerivOther_eq]; dsimp only [R]; ring

/-- Stationarity of `lagrangian1D` under `(n, nt)` variations when `(s, a)` satisfies
`IsAdjointSolution1D`. -/
theorem hasDerivAt_lagrangian1D_n_eq_zero {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    (hadj : IsAdjointSolution1D q p_d n_d l_d s a apt ait ant aot awt)
    (hp₀ : ContinuousOn p₀ (omegaBox 1)) (hp_d : ContinuousOn p_d (omegaBox 1))
    (hn_d : ContinuousOn n_d (omegaBox 1)) (hl_d : ContinuousOn l_d (omegaBox 1))
    {δn δnt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδn_d : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ δn τ x) (δnt t x) (Set.Icc (0 : ℝ) 1) t)
    (hδn_c : ContinuousOn (Function.uncurry δn) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδnt_c : ContinuousOn (Function.uncurry δnt) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    HasDerivAt
      (fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
        { s with n := fun t x ↦ s.n t x + ε * δn t x }
        pt it (fun t x ↦ nt t x + ε * δnt t x) ot wt a) 0 0 := by
  have hd := hasDerivAt_lagrangian1D_n hq hs ha hp₀ hp_d hn_d hl_d hδn_d hδn_c hδnt_c
  rwa [lagrangian1D_stationarity_vanish hadj.term_an hadj.pde_an] at hd

/-- Exact Gateaux derivative at `ε = 0` of `lagrangian1D` along a smooth periodic perturbation
`(δi, δit)` of the infiltrative state component `(i, it)`. -/
theorem hasDerivAt_lagrangian1D_i {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    (hp₀ : ContinuousOn p₀ (omegaBox 1)) (hp_d : ContinuousOn p_d (omegaBox 1))
    (hn_d : ContinuousOn n_d (omegaBox 1)) (hl_d : ContinuousOn l_d (omegaBox 1))
    {δi δit : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδi_d : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ δi τ x) (δit t x) (Set.Icc (0 : ℝ) 1) t)
    (hδi_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (δi t))
    (hδi_per : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (δi t))
    (hδi_c : ContinuousOn (Function.uncurry δi) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδit_c : ContinuousOn (Function.uncurry δit) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδi_diff : ContinuousOn (Function.uncurry fun t x ↦ diffOp (s.w t) (δi t) x)
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    HasDerivAt
      (fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
        { s with i := fun t x ↦ s.i t x + ε * δi t x }
        pt (fun t x ↦ it t x + ε * δit t x) nt ot wt a)
      ((∫ x in omegaBox 1, δi 1 x *
        (a.ai 1 x +
         (obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - p_d x) *
          obsPDerivI (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
         (obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - n_d x) *
          obsNDerivI (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
         (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ - l_d x) *
          obsLDerivI (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ)) +
       ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, δi t x *
         (-ait t x -
          diffOp (fun y ↦ q.κ * s.w t y) (a.ai t) x +
          diffOp (fun y ↦ q.κ * s.w t y) (a.aw t) x +
          alphaFn q (s.o t x) * s.p t x * (a.ai t x - a.ap t x) +
          betaFn q (s.o t x) * (1 - s.p t x) * (a.ai t x - a.ap t x) +
          gammaFn q (s.o t x) * (1 - s.n t x) * (a.ai t x - a.an t x) -
          reacOpDerivSelf q (s.w t x) 0 (s.c t x) (s.o t x) (s.i t x) * (a.ai t x - a.aw t x) -
          reacOpDerivOther q (s.w t x) 0 (s.o t x) (s.p t x) * (a.ap t x - a.aw t x))) 0 := by
  have h1 := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  obtain ⟨hc, ho, hα, hβ, hγ, _⟩ := continuousOn_state1D_ops hq hs
  let R := fun t x ↦
    alphaFn q (s.o t x) * s.p t x * (a.ai t x - a.ap t x) +
      betaFn q (s.o t x) * (1 - s.p t x) * (a.ai t x - a.ap t x) +
      gammaFn q (s.o t x) * (1 - s.n t x) * (a.ai t x - a.an t x) -
      reacOxygenFactor q (s.o t x) * (q.ρ * s.w t x) * (1 - s.c t x - s.i t x) *
        (a.ai t x - a.aw t x) -
      (-(reacOxygenFactor q (s.o t x) * (q.ρ * s.w t x) * s.p t x)) * (a.ap t x - a.aw t x)
  let sST := Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1
  have c1 : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) sST := continuousOn_const
  have cρ : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.ρ) sST := continuousOn_const
  have hR_c : ContinuousOn (Function.uncurry R) sST :=
    ((((hα.mul hs.cont_p).mul (ha.cont_ai.sub ha.cont_ap)).add
      ((hβ.mul (c1.sub hs.cont_p)).mul (ha.cont_ai.sub ha.cont_ap))).add
      ((hγ.mul (c1.sub hs.cont_n)).mul (ha.cont_ai.sub ha.cont_an))).sub
      (((ho.mul (cρ.mul hs.cont_w)).mul ((c1.sub hc).sub hs.cont_i)).mul
        (ha.cont_ai.sub ha.cont_aw)) |>.sub
      ((ho.mul (cρ.mul hs.cont_w)).mul hs.cont_p |>.neg.mul (ha.cont_ap.sub ha.cont_aw))
  let C_lin := fun t x ↦ (a.aw t x - a.ai t x) * (q.κ * diffOp (s.w t) (δi t) x) + δi t x * R t x
  have hClin : ContinuousOn (Function.uncurry C_lin) sST :=
    ((ha.cont_aw.sub ha.cont_ai).mul (continuousOn_const.mul hδi_diff)).add (hδi_c.mul hR_c)
  let C₂ := fun t x ↦
    (a.ai t x - a.aw t x) * (reacOxygenFactor q (s.o t x) * (q.ρ * s.w t x) * δi t x ^ 2)
  have hC₂ : ContinuousOn (Function.uncurry C₂) sST :=
    (ha.cont_ai.sub ha.cont_aw).mul ((ho.mul (cρ.mul hs.cont_w)).mul (hδi_c.pow 2))
  have hd := hasDerivAt_lagrangian1D_quad_slot (iₑ := q.iₑ)
    (L := fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
      { s with i := fun t x ↦ s.i t x + ε * δi t x }
      pt (fun t x ↦ it t x + ε * δit t x) nt ot wt a)
    (continuousOn_at h1 hs.cont_p) (continuousOn_at h1 hs.cont_i)
    (continuousOn_at h1 hs.cont_n) (continuousOn_at h1 hs.cont_w) hp_d hn_d hl_d 1
    ha.hasDeriv_ai hδi_d ha.cont_ai ha.cont_ait hδi_c hδit_c
    (continuousOn_bulkIntegrand hq hs ha) hClin hC₂
    (I₀ := ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x) (fun ε ↦ by
      rw [lagrangian1D_def, objective1D_def, dataMisfitObj_def]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
      have hi := initIntegrand_add_slot hp₀ hs ha ha.cont_ai hδi_c (s := s) (a := a)
        (f := lagrangian1DInitIntegrand p₀ { s with i := fun τ y ↦ s.i τ y + ε * δi τ y } a) ε
        fun x _ ↦ by simp only [lagrangian1DInitIntegrand_def]; ring
      have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
          lagrangian1DBulkIntegrand q { s with i := fun τ y ↦ s.i τ y + ε * δi τ y }
            pt (fun τ y ↦ it τ y + ε * δit τ y) nt ot wt a t x =
          lagrangian1DBulkIntegrand q s pt it nt ot wt a t x +
            ε * (a.ai t x * δit t x + C_lin t x) + ε ^ 2 * C₂ t x := fun t ht x ↦ by
        simp only [lagrangian1DBulkIntegrand_def, ForwardState1D.c_apply]
        have hdw : diffOp (fun y ↦ q.κ * s.w t y) (fun y ↦ s.i t y + ε * δi t y) x =
            diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x + ε * (q.κ * diffOp (s.w t) (δi t) x) := by
          rw [diffOp_linear_right ε (contDiff_const.mul (hs.contDiff_w t ht)) (hs.contDiff_i t ht)
            (hδi_cd t ht) x, diffOp_const_mul_left q.κ (hs.contDiff_w t ht) (hδi_cd t ht) x]
        rw [hdw]
        simp only [reacOp_def, reacRate_zero_gray, C_lin, R, C₂, ForwardState1D.c_apply]; ring
      have hbi : ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
            lagrangian1DBulkIntegrand q { s with i := fun τ y ↦ s.i τ y + ε * δi τ y }
              pt (fun τ y ↦ it τ y + ε * δit τ y) nt ot wt a t x =
          ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
            lagrangian1DBulkIntegrand q s pt it nt ot wt a t x +
              ε * (a.ai t x * δit t x + C_lin t x) + ε ^ 2 * C₂ t x :=
        intervalIntegral.integral_congr fun t ht ↦ setIntegral_congr_fun (measurableSet_omegaBox 1)
          fun x _ ↦ hb t (by rwa [Set.uIcc_of_le zero_le_one] at ht) x
      rw [hbi, hi]; ring)
  refine hd.congr_deriv ?_
  simp only [obsAxisDeriv_one]
  rw [← intervalIntegral.integral_add
    ((continuousOn_spatialIntegral_of_continuousOn
      (G := fun t x ↦ -ait t x * δi t x) (ha.cont_ait.neg.mul hδi_c)).intervalIntegrable_of_Icc
      zero_le_one)
    ((continuousOn_spatialIntegral_of_continuousOn hClin).intervalIntegrable_of_Icc zero_le_one)]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hκw : ContDiff ℝ 1 (fun y ↦ q.κ * s.w t y) := contDiff_const.mul (hs.contDiff_w t ht)
  have hκp : IsPeriodicBox 1 (fun y ↦ q.κ * s.w t y) := (hs.periodic_w t ht).comp (q.κ * ·)
  have hφ_cd : ContDiff ℝ 2 (fun y ↦ a.aw t y - a.ai t y) :=
    (ha.contDiff_aw t ht).sub (ha.contDiff_ai t ht)
  have hφ_per : IsPeriodicBox 1 (fun y ↦ a.aw t y - a.ai t y) :=
    (ha.periodic_aw t ht).sub (ha.periodic_ai t ht)
  have hdiff_c : ContinuousOn (fun x ↦ (a.aw t x - a.ai t x) * (q.κ * diffOp (s.w t) (δi t) x))
      (omegaBox 1) :=
    ((continuousOn_at ht ha.cont_aw).sub (continuousOn_at ht ha.cont_ai)).mul
      (continuousOn_const.mul (continuousOn_at ht hδi_diff))
  have hR_t := (continuousOn_at ht hδi_c).mul (continuousOn_at ht hR_c)
  have h_ibp : ∫ x in omegaBox 1, (a.aw t x - a.ai t x) * (q.κ * diffOp (s.w t) (δi t) x) =
      ∫ x in omegaBox 1, δi t x * (diffOp (fun y ↦ q.κ * s.w t y) (a.aw t) x -
        diffOp (fun y ↦ q.κ * s.w t y) (a.ai t) x) := by
    rw [show (fun x ↦ (a.aw t x - a.ai t x) * (q.κ * diffOp (s.w t) (δi t) x)) =
        fun x ↦ (a.aw t x - a.ai t x) * diffOp (fun y ↦ q.κ * s.w t y) (δi t) x from
      funext fun x ↦ by rw [diffOp_const_mul_left q.κ (hs.contDiff_w t ht) (hδi_cd t ht) x],
      integral_mul_diffOp_symm hφ_cd hκw (hδi_cd t ht) hφ_per hκp (hδi_per t ht)]
    exact setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ by
      rw [show (fun y ↦ a.aw t y - a.ai t y) = fun y ↦ a.aw t y + (-1) * a.ai t y by ext y; ring,
        diffOp_linear_right (-1) hκw (ha.contDiff_aw t ht) (ha.contDiff_ai t ht) x]; ring
  have hD_c : ContinuousOn (fun x ↦ δi t x * (diffOp (fun y ↦ q.κ * s.w t y) (a.aw t) x -
      diffOp (fun y ↦ q.κ * s.w t y) (a.ai t) x)) (omegaBox 1) :=
    (continuousOn_at ht hδi_c).mul (((continuous_diffOp hκw (ha.contDiff_aw t ht)).sub
      (continuous_diffOp hκw (ha.contDiff_ai t ht))).continuousOn)
  rw [← spatialIntegral_add (f₁ := fun x ↦ (a.aw t x - a.ai t x) * (q.κ * diffOp (s.w t) (δi t) x))
    (f₂ := fun x ↦ δi t x * R t x) hdiff_c hR_t, h_ibp, ← add_assoc,
    spatialIntegral_add (f₁ := fun x ↦ -ait t x * δi t x)
      (f₂ := fun x ↦ δi t x * (diffOp (fun y ↦ q.κ * s.w t y) (a.aw t) x -
        diffOp (fun y ↦ q.κ * s.w t y) (a.ai t) x))
      ((continuousOn_at ht ha.cont_ait).neg.mul (continuousOn_at ht hδi_c)) hD_c,
    spatialIntegral_add (f₁ := fun x ↦ -ait t x * δi t x +
        δi t x * (diffOp (fun y ↦ q.κ * s.w t y) (a.aw t) x -
          diffOp (fun y ↦ q.κ * s.w t y) (a.ai t) x))
      (f₂ := fun x ↦ δi t x * R t x)
      (((continuousOn_at ht ha.cont_ait).neg.mul (continuousOn_at ht hδi_c)).add hD_c) hR_t]
  refine setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ ?_
  rw [reacOpDerivSelf_eq, reacOpDerivOther_eq]; dsimp only [R]; ring

/-- Stationarity of `lagrangian1D` under smooth periodic `(i, it)` variations when `(s, a)`
satisfies `IsAdjointSolution1D`. -/
theorem hasDerivAt_lagrangian1D_i_eq_zero {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    (hadj : IsAdjointSolution1D q p_d n_d l_d s a apt ait ant aot awt)
    (hp₀ : ContinuousOn p₀ (omegaBox 1)) (hp_d : ContinuousOn p_d (omegaBox 1))
    (hn_d : ContinuousOn n_d (omegaBox 1)) (hl_d : ContinuousOn l_d (omegaBox 1))
    {δi δit : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδi_d : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ δi τ x) (δit t x) (Set.Icc (0 : ℝ) 1) t)
    (hδi_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (δi t))
    (hδi_per : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (δi t))
    (hδi_c : ContinuousOn (Function.uncurry δi) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδit_c : ContinuousOn (Function.uncurry δit) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδi_diff : ContinuousOn (Function.uncurry fun t x ↦ diffOp (s.w t) (δi t) x)
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    HasDerivAt
      (fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
        { s with i := fun t x ↦ s.i t x + ε * δi t x }
        pt (fun t x ↦ it t x + ε * δit t x) nt ot wt a) 0 0 := by
  have hd := hasDerivAt_lagrangian1D_i hq hs ha hp₀ hp_d hn_d hl_d hδi_d hδi_cd hδi_per hδi_c
    hδit_c hδi_diff
  rwa [lagrangian1D_stationarity_vanish hadj.term_ai hadj.pde_ai] at hd

/-- Exact Gateaux derivative at `ε = 0` of `lagrangian1D` along a periodic perturbation `(δw, δwt)`
of the white-matter state component `(w, wt)`, matching the true `a_w` variational adjoint. -/
theorem hasDerivAt_lagrangian1D_w {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    (hp₀ : ContinuousOn p₀ (omegaBox 1)) (hp_d : ContinuousOn p_d (omegaBox 1))
    (hn_d : ContinuousOn n_d (omegaBox 1)) (hl_d : ContinuousOn l_d (omegaBox 1))
    {δw δwt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδw_d : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ δw τ x) (δwt t x) (Set.Icc (0 : ℝ) 1) t)
    (hδw_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 1 (δw t))
    (hδw_per : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (δw t))
    (hδw_c : ContinuousOn (Function.uncurry δw) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδwt_c : ContinuousOn (Function.uncurry δwt) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδw_diff : ContinuousOn (Function.uncurry fun t x ↦ diffOp (δw t) (s.i t) x)
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    HasDerivAt
      (fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
        { s with w := fun t x ↦ s.w t x + ε * δw t x }
        pt it nt ot (fun t x ↦ wt t x + ε * δwt t x) a)
      ((∫ x in omegaBox 1, δw 1 x *
        (a.aw 1 x +
         (obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - p_d x) *
          obsPDerivW (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
         (obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - n_d x) *
          obsNDerivW (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
         (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ - l_d x) *
          obsLDerivW (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ)) +
       ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, δw t x *
         (-awt t x -
          q.κ * ⟪spatialGrad (a.aw t) x - spatialGrad (a.ai t) x, spatialGrad (s.i t) x⟫_ℝ -
          q.δs * (1 - s.o t x) * a.ao t x +
          reacOpDerivW q (s.c t x) (s.o t x) (s.p t x) * (a.aw t x - a.ap t x) +
          reacOpDerivW q (s.c t x) (s.o t x) (s.i t x) * (a.aw t x - a.ai t x))) 0 := by
  have h1 := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  obtain ⟨hc, ho, _, _, _, _⟩ := continuousOn_state1D_ops hq hs
  let R := fun t x ↦
    -(q.δs * (1 - s.o t x) * a.ao t x) +
      reacOxygenFactor q (s.o t x) * q.ρ * s.p t x * (1 - s.c t x) * (a.aw t x - a.ap t x) +
      reacOxygenFactor q (s.o t x) * q.ρ * s.i t x * (1 - s.c t x) * (a.aw t x - a.ai t x)
  let sST := Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1
  have c1 : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) sST := continuousOn_const
  have cρ : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.ρ) sST := continuousOn_const
  have cδs : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.δs) sST := continuousOn_const
  have hR_c : ContinuousOn (Function.uncurry R) sST :=
    (((cδs.mul (c1.sub hs.cont_o)).mul ha.cont_ao).neg.add
      ((((ho.mul cρ).mul hs.cont_p).mul (c1.sub hc)).mul (ha.cont_aw.sub ha.cont_ap))).add
      ((((ho.mul cρ).mul hs.cont_i).mul (c1.sub hc)).mul (ha.cont_aw.sub ha.cont_ai))
  let C_lin := fun t x ↦
    (a.aw t x - a.ai t x) * (q.κ * diffOp (δw t) (s.i t) x) + δw t x * R t x
  have hClin : ContinuousOn (Function.uncurry C_lin) sST :=
    ((ha.cont_aw.sub ha.cont_ai).mul (continuousOn_const.mul hδw_diff)).add (hδw_c.mul hR_c)
  have hd := hasDerivAt_lagrangian1D_quad_slot (iₑ := q.iₑ)
    (L := fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
      { s with w := fun t x ↦ s.w t x + ε * δw t x }
      pt it nt ot (fun t x ↦ wt t x + ε * δwt t x) a)
    (continuousOn_at h1 hs.cont_p) (continuousOn_at h1 hs.cont_i)
    (continuousOn_at h1 hs.cont_n) (continuousOn_at h1 hs.cont_w) hp_d hn_d hl_d 3
    ha.hasDeriv_aw hδw_d ha.cont_aw ha.cont_awt hδw_c hδwt_c
    (continuousOn_bulkIntegrand hq hs ha) hClin
    (C₂ := fun _ _ ↦ (0 : ℝ))
    (show ContinuousOn (Function.uncurry fun _ _ ↦ (0 : ℝ)) sST from continuousOn_const)
    (I₀ := ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x) (fun ε ↦ by
      rw [lagrangian1D_def, objective1D_def, dataMisfitObj_def]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
      have hi := initIntegrand_add_slot hp₀ hs ha ha.cont_aw hδw_c (s := s) (a := a)
        (f := lagrangian1DInitIntegrand p₀ { s with w := fun τ y ↦ s.w τ y + ε * δw τ y } a) ε
        fun x _ ↦ by simp only [lagrangian1DInitIntegrand_def]; ring
      have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
          lagrangian1DBulkIntegrand q { s with w := fun τ y ↦ s.w τ y + ε * δw τ y }
            pt it nt ot (fun τ y ↦ wt τ y + ε * δwt τ y) a t x =
          lagrangian1DBulkIntegrand q s pt it nt ot wt a t x +
            ε * (a.aw t x * δwt t x + C_lin t x) + ε ^ 2 * 0 := fun t ht x ↦ by
        simp only [lagrangian1DBulkIntegrand_def, ForwardState1D.c_apply]
        have hdw : diffOp (fun y ↦ q.κ * (s.w t y + ε * δw t y)) (s.i t) x =
            diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x + ε * (q.κ * diffOp (δw t) (s.i t) x) := by
          rw [show (fun y ↦ q.κ * (s.w t y + ε * δw t y)) =
              fun y ↦ (q.κ * s.w t y) + ε * (q.κ * δw t y) by ext y; ring,
            diffOp_linear_left ε (contDiff_const.mul (hs.contDiff_w t ht))
              (contDiff_const.mul (hδw_cd t ht)) (hs.contDiff_i t ht) x,
            diffOp_const_mul_left q.κ (hδw_cd t ht) (hs.contDiff_i t ht) x]
        rw [hdw]
        simp only [reacOp_def, reacRate_zero_gray, C_lin, R, ForwardState1D.c_apply]; ring
      have hbi : ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
            lagrangian1DBulkIntegrand q { s with w := fun τ y ↦ s.w τ y + ε * δw τ y }
              pt it nt ot (fun τ y ↦ wt τ y + ε * δwt τ y) a t x =
          ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
            lagrangian1DBulkIntegrand q s pt it nt ot wt a t x +
              ε * (a.aw t x * δwt t x + C_lin t x) + ε ^ 2 * 0 :=
        intervalIntegral.integral_congr fun t ht ↦ setIntegral_congr_fun (measurableSet_omegaBox 1)
          fun x _ ↦ hb t (by rwa [Set.uIcc_of_le zero_le_one] at ht) x
      rw [hbi, hi]; ring)
  refine hd.congr_deriv ?_
  simp only [obsAxisDeriv_three]
  rw [← intervalIntegral.integral_add
    ((continuousOn_spatialIntegral_of_continuousOn
      (G := fun t x ↦ -awt t x * δw t x) (ha.cont_awt.neg.mul hδw_c)).intervalIntegrable_of_Icc
      zero_le_one)
    ((continuousOn_spatialIntegral_of_continuousOn hClin).intervalIntegrable_of_Icc zero_le_one)]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hφ_cd : ContDiff ℝ 1 (fun y ↦ a.aw t y - a.ai t y) :=
    ((ha.contDiff_aw t ht).of_le (by norm_num)).sub ((ha.contDiff_ai t ht).of_le (by norm_num))
  have hφ_per : IsPeriodicBox 1 (fun y ↦ a.aw t y - a.ai t y) :=
    (ha.periodic_aw t ht).sub (ha.periodic_ai t ht)
  have hdiff_c : ContinuousOn (fun x ↦ (a.aw t x - a.ai t x) * (q.κ * diffOp (δw t) (s.i t) x))
      (omegaBox 1) :=
    ((continuousOn_at ht ha.cont_aw).sub (continuousOn_at ht ha.cont_ai)).mul
      (continuousOn_const.mul (continuousOn_at ht hδw_diff))
  have hR_t := (continuousOn_at ht hδw_c).mul (continuousOn_at ht hR_c)
  have h_ibp : ∫ x in omegaBox 1, (a.aw t x - a.ai t x) * (q.κ * diffOp (δw t) (s.i t) x) =
      ∫ x in omegaBox 1, δw t x *
        (-(q.κ * ⟪spatialGrad (a.aw t) x - spatialGrad (a.ai t) x, spatialGrad (s.i t) x⟫_ℝ)) := by
    rw [show (fun x ↦ (a.aw t x - a.ai t x) * (q.κ * diffOp (δw t) (s.i t) x)) =
        fun x ↦ (a.aw t x - a.ai t x) * diffOp (fun y ↦ q.κ * δw t y) (s.i t) x from
      funext fun x ↦ by rw [diffOp_const_mul_left q.κ (hδw_cd t ht) (hs.contDiff_i t ht) x],
      integral_mul_diffOp_variation q.κ hφ_cd (hδw_cd t ht) (hs.contDiff_i t ht) hφ_per
        (hδw_per t ht) (hs.periodic_i t ht), ← MeasureTheory.integral_neg]
    refine setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ ?_
    rw [spatialGrad_sub ((ha.contDiff_aw t ht).differentiable (by norm_num) x)
      ((ha.contDiff_ai t ht).differentiable (by norm_num) x)]; ring
  have hD_c : ContinuousOn (fun x ↦ δw t x *
      (-(q.κ * ⟪spatialGrad (a.aw t) x - spatialGrad (a.ai t) x, spatialGrad (s.i t) x⟫_ℝ)))
      (omegaBox 1) :=
    (continuousOn_at ht hδw_c).mul (((continuousOn_const (c := q.κ)).mul
      (((continuous_inner (𝕜 := ℝ)).comp
        (((contDiff_spatialGrad (ha.contDiff_aw t ht) (m := 1) (by norm_num)).continuous.sub
          (contDiff_spatialGrad (ha.contDiff_ai t ht) (m := 1) (by norm_num)).continuous).prodMk
          (contDiff_spatialGrad (hs.contDiff_i t ht) (m := 1)
            (by norm_num)).continuous)).continuousOn)).neg)
  rw [← spatialIntegral_add (f₁ := fun x ↦ (a.aw t x - a.ai t x) * (q.κ * diffOp (δw t) (s.i t) x))
    (f₂ := fun x ↦ δw t x * R t x) hdiff_c hR_t, h_ibp, ← add_assoc,
    spatialIntegral_add (f₁ := fun x ↦ -awt t x * δw t x)
      (f₂ := fun x ↦ δw t x *
        (-(q.κ * ⟪spatialGrad (a.aw t) x - spatialGrad (a.ai t) x, spatialGrad (s.i t) x⟫_ℝ)))
      ((continuousOn_at ht ha.cont_awt).neg.mul (continuousOn_at ht hδw_c)) hD_c,
    spatialIntegral_add (f₁ := fun x ↦ -awt t x * δw t x + δw t x *
        (-(q.κ * ⟪spatialGrad (a.aw t) x - spatialGrad (a.ai t) x, spatialGrad (s.i t) x⟫_ℝ)))
      (f₂ := fun x ↦ δw t x * R t x)
      (((continuousOn_at ht ha.cont_awt).neg.mul (continuousOn_at ht hδw_c)).add hD_c) hR_t]
  refine setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ ?_
  simp only [reacOpDerivW_eq, R]; ring

/-- Stationarity of `lagrangian1D` under periodic `(w, wt)` variations when `(s, a)` satisfies
`IsAdjointSolution1D`. -/
theorem hasDerivAt_lagrangian1D_w_eq_zero {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    (hadj : IsAdjointSolution1D q p_d n_d l_d s a apt ait ant aot awt)
    (hp₀ : ContinuousOn p₀ (omegaBox 1)) (hp_d : ContinuousOn p_d (omegaBox 1))
    (hn_d : ContinuousOn n_d (omegaBox 1)) (hl_d : ContinuousOn l_d (omegaBox 1))
    {δw δwt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδw_d : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ δw τ x) (δwt t x) (Set.Icc (0 : ℝ) 1) t)
    (hδw_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 1 (δw t))
    (hδw_per : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (δw t))
    (hδw_c : ContinuousOn (Function.uncurry δw) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδwt_c : ContinuousOn (Function.uncurry δwt) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδw_diff : ContinuousOn (Function.uncurry fun t x ↦ diffOp (δw t) (s.i t) x)
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    HasDerivAt
      (fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
        { s with w := fun t x ↦ s.w t x + ε * δw t x }
        pt it nt ot (fun t x ↦ wt t x + ε * δwt t x) a) 0 0 := by
  have hd := hasDerivAt_lagrangian1D_w hq hs ha hp₀ hp_d hn_d hl_d hδw_d hδw_cd hδw_per hδw_c
    hδwt_c hδw_diff
  rwa [lagrangian1D_stationarity_vanish hadj.term_aw hadj.pde_aw] at hd

private lemma continuousOn_snd_closedBall (δr : ℝ) {g : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    ContinuousOn (fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ g z.2.1 z.2.2)
      (Metric.closedBall (0 : ℝ) δr ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :=
  hg.comp continuousOn_snd fun _ hz ↦ hz.2

private def lagrangian1DOxygenG (q : ModelParams) (s : ForwardState1D)
    (pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (a : AdjointState1D)
    (δo δot : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  lagrangian1DBulkIntegrand q { s with o := fun τ y ↦ s.o τ y + ε * δo τ y } pt it nt
    (fun τ y ↦ ot τ y + ε * δot τ y) wt a t x

private def lagrangian1DOxygenRo (q : ModelParams) (s : ForwardState1D) (a : AdjointState1D)
    (δo : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  let o' := s.o t x + ε * δo t x
  (-q.γ₀ * smoothHeavisideDeriv omegaStandard (q.ohyp - o')) * (1 - s.n t x) *
      (s.i t x * a.ai t x + s.p t x * a.ap t x - (s.i t x + s.p t x) * a.an t x) +
    (-q.α₀ * smoothHeavisideDeriv omegaStandard (q.oinv - o')) * s.p t x *
      (1 - s.i t x) * (a.ap t x - a.ai t x) -
    (q.β₀ * smoothHeavisideDeriv omegaStandard (o' - q.oinv)) * s.i t x *
      (1 - s.p t x) * (a.ap t x - a.ai t x) +
    q.δc * s.p t x * a.ao t x + q.δs * s.w t x * a.ao t x -
    reacOxygenFactorDeriv q o' * (q.ρ * s.w t x) * s.p t x * (1 - s.c t x) *
      (a.ap t x - a.aw t x) -
    reacOxygenFactorDeriv q o' * (q.ρ * s.w t x) * s.i t x * (1 - s.c t x) *
      (a.ai t x - a.aw t x)

private def lagrangian1DOxygenG' (q : ModelParams) (s : ForwardState1D) (a : AdjointState1D)
    (δo δot : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  a.ao t x * δot t x + δo t x * lagrangian1DOxygenRo q s a δo ε t x

private lemma hasDerivAt_lagrangian1DBulkIntegrand_o {q : ModelParams} (hq : q.ohyp < q.oinv)
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {δo δot : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {ε t : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hne1 : s.o t x + ε * δo t x ≠ q.om) (hne2 : s.o t x + ε * δo t x ≠ q.oinv) :
    HasDerivAt (fun θ ↦ lagrangian1DOxygenG q s pt it nt ot wt a δo δot θ t x)
      (lagrangian1DOxygenG' q s a δo δot ε t x) ε := by
  have ho_lin : HasDerivAt (fun θ ↦ s.o t x + θ * δo t x) (δo t x) ε :=
    ((hasDerivAt_const ε (s.o t x)).add ((hasDerivAt_id ε).mul_const (δo t x))).congr_deriv
      (by simp)
  have hαd := (hasDerivAt_alphaFn q (s.o t x + ε * δo t x)).comp ε ho_lin
  have hβd := (hasDerivAt_betaFn q (s.o t x + ε * δo t x)).comp ε ho_lin
  have hγd := (hasDerivAt_gammaFn q (s.o t x + ε * δo t x)).comp ε ho_lin
  have hrp := (hasDerivAt_reacOp_o hq (s.w t x) 0 (s.c t x) hne1 hne2 (s.p t x)).comp ε ho_lin
  have hri := (hasDerivAt_reacOp_o hq (s.w t x) 0 (s.c t x) hne1 hne2 (s.i t x)).comp ε ho_lin
  have hd_ot : HasDerivAt (fun θ ↦ ot t x + θ * δot t x) (δot t x) ε :=
    ((hasDerivAt_const ε (ot t x)).add ((hasDerivAt_id ε).mul_const (δot t x))).congr_deriv
      (by simp)
  have hd1 := ((hasDerivAt_const ε (pt t x)).sub hrp |>.add
    ((hαd.mul_const (s.p t x)).mul_const (1 - s.i t x)) |>.sub
    ((hβd.mul_const (s.i t x)).mul_const (1 - s.p t x)) |>.add
    ((hγd.mul_const (s.p t x)).mul_const (1 - s.n t x))).const_mul (a.ap t x)
  have hd2 := (((hasDerivAt_const ε (it t x -
      diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x)).sub hri).sub
    ((hαd.mul_const (s.p t x)).mul_const (1 - s.i t x)) |>.add
    ((hβd.mul_const (s.i t x)).mul_const (1 - s.p t x)) |>.add
    ((hγd.mul_const (s.i t x)).mul_const (1 - s.n t x))).const_mul (a.ai t x)
  have hd3 := ((hasDerivAt_const ε (nt t x)).sub
    ((hγd.mul_const (s.i t x + s.p t x)).mul_const (1 - s.n t x))).const_mul (a.an t x)
  have hd4 := (hd_ot.add ((ho_lin.const_mul q.δc).mul_const (s.p t x)) |>.sub
    (((hasDerivAt_const ε (1 : ℝ)).sub ho_lin).const_mul q.δs |>.mul_const
      (s.w t x))).const_mul (a.ao t x)
  have hd5 := (((hasDerivAt_const ε (wt t x +
      diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x)).add hrp).add hri).const_mul (a.aw t x)
  have htot := (((hd1.add hd2).add hd3).add hd4).add hd5
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply,
      lagrangian1DOxygenG, lagrangian1DBulkIntegrand_def, ForwardState1D.c_apply]
  · simp only [reacOpDerivO_eq hq _ _ hne1 hne2, lagrangian1DOxygenG', lagrangian1DOxygenRo]; ring

private lemma continuousOn_bulkIntegrand_o_param {q : ModelParams} (hq : q.ohyp < q.oinv)
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    {δo δot : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδo_c : ContinuousOn (Function.uncurry δo) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδot_c : ContinuousOn (Function.uncurry δot) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    {δr : ℝ} :
    ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      lagrangian1DOxygenG q s pt it nt ot wt a δo δot p.1 p.2.1 p.2.2)
      (Metric.closedBall (0 : ℝ) δr ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) := by
  let T := Metric.closedBall (0 : ℝ) δr ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  have hc := continuousOn_snd_closedBall δr (continuousOn_state1D_ops hq hs).1
  have ho_p : ContinuousOn (fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      s.o z.2.1 z.2.2 + z.1 * δo z.2.1 z.2.2) T :=
    (continuousOn_snd_closedBall δr hs.cont_o).add
      (continuousOn_fst.mul (continuousOn_snd_closedBall δr hδo_c))
  have c1 : ContinuousOn (fun _ : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) T :=
    continuousOn_const
  have hαp := (continuousOn_const (c := q.α₀)).mul
    ((continuous_smoothHeaviside omegaStandard).comp_continuousOn
      ((continuousOn_const (c := q.oinv)).sub ho_p))
  have hβp := (continuousOn_const (c := q.β₀)).mul
    ((continuous_smoothHeaviside omegaStandard).comp_continuousOn
      (ho_p.sub (continuousOn_const (c := q.oinv))))
  have hγp := (continuousOn_const (c := q.γ₀)).mul
    ((continuous_smoothHeaviside omegaStandard).comp_continuousOn
      ((continuousOn_const (c := q.ohyp)).sub ho_p))
  have hrp := continuousOn_reacOp_comp hq (continuousOn_snd_closedBall δr hs.cont_w) hc ho_p
    (continuousOn_snd_closedBall δr hs.cont_p)
  have hri := continuousOn_reacOp_comp hq (continuousOn_snd_closedBall δr hs.cont_w) hc ho_p
    (continuousOn_snd_closedBall δr hs.cont_i)
  have hD := continuousOn_snd_closedBall δr (continuousOn_state1D_ops hq hs).2.2.2.2.2
  have h1 := (continuousOn_snd_closedBall δr ha.cont_ap).mul
    (((((continuousOn_snd_closedBall δr hs.cont_pt).sub hrp).add
      ((hαp.mul (continuousOn_snd_closedBall δr hs.cont_p)).mul
        (c1.sub (continuousOn_snd_closedBall δr hs.cont_i)))).sub
      ((hβp.mul (continuousOn_snd_closedBall δr hs.cont_i)).mul
        (c1.sub (continuousOn_snd_closedBall δr hs.cont_p)))).add
      ((hγp.mul (continuousOn_snd_closedBall δr hs.cont_p)).mul
        (c1.sub (continuousOn_snd_closedBall δr hs.cont_n))))
  have h2 := (continuousOn_snd_closedBall δr ha.cont_ai).mul
    ((((((continuousOn_snd_closedBall δr hs.cont_it).sub hD).sub hri).sub
      ((hαp.mul (continuousOn_snd_closedBall δr hs.cont_p)).mul
        (c1.sub (continuousOn_snd_closedBall δr hs.cont_i)))).add
      ((hβp.mul (continuousOn_snd_closedBall δr hs.cont_i)).mul
        (c1.sub (continuousOn_snd_closedBall δr hs.cont_p)))).add
      ((hγp.mul (continuousOn_snd_closedBall δr hs.cont_i)).mul
        (c1.sub (continuousOn_snd_closedBall δr hs.cont_n))))
  have h3 := (continuousOn_snd_closedBall δr ha.cont_an).mul
    ((continuousOn_snd_closedBall δr hs.cont_nt).sub
      ((hγp.mul ((continuousOn_snd_closedBall δr hs.cont_i).add
        (continuousOn_snd_closedBall δr hs.cont_p))).mul
        (c1.sub (continuousOn_snd_closedBall δr hs.cont_n))))
  have h4 := (continuousOn_snd_closedBall δr ha.cont_ao).mul
    ((((continuousOn_snd_closedBall δr hs.cont_ot).add (continuousOn_fst.mul
      (continuousOn_snd_closedBall δr hδot_c))).add (((continuousOn_const (c := q.δc)).mul ho_p).mul
      (continuousOn_snd_closedBall δr hs.cont_p))).sub
      (((continuousOn_const (c := q.δs)).mul (c1.sub ho_p)).mul
        (continuousOn_snd_closedBall δr hs.cont_w)))
  have h5 := (continuousOn_snd_closedBall δr ha.cont_aw).mul
    ((((continuousOn_snd_closedBall δr hs.cont_wt).add hD).add hrp).add hri)
  exact (((h1.add h2).add h3).add h4).add h5

private lemma continuousOn_lagrangian1DOxygenRo {q : ModelParams}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    {δo : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδo_c : ContinuousOn (Function.uncurry δo) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    {δr : ℝ}
    (h_ne_ball : ∀ z ∈ Metric.closedBall (0 : ℝ) δr ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1),
      s.o z.2.1 z.2.2 + z.1 * δo z.2.1 z.2.2 ≠ q.om ∧
        s.o z.2.1 z.2.2 + z.1 * δo z.2.1 z.2.2 ≠ q.oinv) :
    ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      lagrangian1DOxygenRo q s a δo p.1 p.2.1 p.2.2)
      (Metric.closedBall (0 : ℝ) δr ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) := by
  let T := Metric.closedBall (0 : ℝ) δr ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  have hc : ContinuousOn (fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ s.c z.2.1 z.2.2) T :=
    continuousOn_snd_closedBall δr ((hs.cont_p.add hs.cont_i).add hs.cont_n)
  have ho_p : ContinuousOn (fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      s.o z.2.1 z.2.2 + z.1 * δo z.2.1 z.2.2) T :=
    (continuousOn_snd_closedBall δr hs.cont_o).add
      (continuousOn_fst.mul (continuousOn_snd_closedBall δr hδo_c))
  have c1 : ContinuousOn (fun _ : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) T :=
    continuousOn_const
  have hof_d : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      reacOxygenFactorDeriv q (s.o p.2.1 p.2.2 + p.1 * δo p.2.1 p.2.2)) T := by
    rw [show (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        reacOxygenFactorDeriv q (s.o p.2.1 p.2.2 + p.1 * δo p.2.1 p.2.2)) =
        fun p ↦ (if q.om < s.o p.2.1 p.2.2 + p.1 * δo p.2.1 p.2.2 ∧
          s.o p.2.1 p.2.2 + p.1 * δo p.2.1 p.2.2 < q.oinv then (1 : ℝ) else 0) *
          (1 / (q.oinv - q.om)) by
      ext p; rw [reacOxygenFactorDeriv_def]; split_ifs <;> ring]
    exact (continuousOn_if_lt_between ho_p continuousOn_const continuousOn_const
      (fun z hz ↦ (h_ne_ball z hz).1) (fun z hz ↦ (h_ne_ball z hz).2)).mul continuousOn_const
  have hHD : ∀ c₁ c₂ : ℝ, ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      smoothHeavisideDeriv omegaStandard
        (c₁ * (s.o p.2.1 p.2.2 + p.1 * δo p.2.1 p.2.2) + c₂)) T := fun c₁ c₂ ↦
    (continuous_smoothHeavisideDeriv omegaStandard).comp_continuousOn
      ((continuousOn_const.mul ho_p).add continuousOn_const)
  have hγd := hHD (-1) q.ohyp
  have hαd := hHD (-1) q.oinv
  have hβd := hHD 1 (-q.oinv)
  have hr1 : ∀ f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ, ContinuousOn (Function.uncurry f)
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) →
      ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        reacOxygenFactorDeriv q (s.o p.2.1 p.2.2 + p.1 * δo p.2.1 p.2.2) *
        (q.ρ * s.w p.2.1 p.2.2) * f p.2.1 p.2.2 * (1 - s.c p.2.1 p.2.2)) T := fun f hf ↦
    ((hof_d.mul (continuousOn_const.mul (continuousOn_snd_closedBall δr hs.cont_w))).mul
      (continuousOn_snd_closedBall δr hf)).mul (c1.sub hc)
  simp only [lagrangian1DOxygenRo,
    show ∀ x : ℝ, q.ohyp - x = (-1) * x + q.ohyp from fun _ ↦ by ring,
    show ∀ x : ℝ, q.oinv - x = (-1) * x + q.oinv from fun _ ↦ by ring,
    show ∀ x : ℝ, x - q.oinv = 1 * x + (-q.oinv) from fun _ ↦ by ring]
  exact ((((((continuousOn_const.mul hγd).mul
    (c1.sub (continuousOn_snd_closedBall δr hs.cont_n))).mul
    (((continuousOn_snd_closedBall δr hs.cont_i).mul
        (continuousOn_snd_closedBall δr ha.cont_ai)).add
      ((continuousOn_snd_closedBall δr hs.cont_p).mul
        (continuousOn_snd_closedBall δr ha.cont_ap))
      |>.sub (((continuousOn_snd_closedBall δr hs.cont_i).add
        (continuousOn_snd_closedBall δr hs.cont_p)).mul
        (continuousOn_snd_closedBall δr ha.cont_an)))).add
    ((((continuousOn_const.mul hαd).mul (continuousOn_snd_closedBall δr hs.cont_p)).mul
      (c1.sub (continuousOn_snd_closedBall δr hs.cont_i))).mul
      ((continuousOn_snd_closedBall δr ha.cont_ap).sub
        (continuousOn_snd_closedBall δr ha.cont_ai)))).sub
    ((((continuousOn_const.mul hβd).mul (continuousOn_snd_closedBall δr hs.cont_i)).mul
      (c1.sub (continuousOn_snd_closedBall δr hs.cont_p))).mul
      ((continuousOn_snd_closedBall δr ha.cont_ap).sub
        (continuousOn_snd_closedBall δr ha.cont_ai)))).add
    ((continuousOn_const.mul (continuousOn_snd_closedBall δr hs.cont_p)).mul
      (continuousOn_snd_closedBall δr ha.cont_ao))).add
    ((continuousOn_const.mul (continuousOn_snd_closedBall δr hs.cont_w)).mul
      (continuousOn_snd_closedBall δr ha.cont_ao)) |>.sub
    ((hr1 s.p hs.cont_p).mul ((continuousOn_snd_closedBall δr ha.cont_ap).sub
      (continuousOn_snd_closedBall δr ha.cont_aw))) |>.sub
    ((hr1 s.i hs.cont_i).mul ((continuousOn_snd_closedBall δr ha.cont_ai).sub
      (continuousOn_snd_closedBall δr ha.cont_aw)))

private lemma continuousOn_lagrangian1DOxygenG' {q : ModelParams}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    {δo δot : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδo_c : ContinuousOn (Function.uncurry δo) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδot_c : ContinuousOn (Function.uncurry δot) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    {δr : ℝ}
    (h_ne_ball : ∀ z ∈ Metric.closedBall (0 : ℝ) δr ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1),
      s.o z.2.1 z.2.2 + z.1 * δo z.2.1 z.2.2 ≠ q.om ∧
        s.o z.2.1 z.2.2 + z.1 * δo z.2.1 z.2.2 ≠ q.oinv) :
    ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      lagrangian1DOxygenG' q s a δo δot p.1 p.2.1 p.2.2)
      (Metric.closedBall (0 : ℝ) δr ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) := by
  have hRo_c := continuousOn_lagrangian1DOxygenRo hs ha hδo_c h_ne_ball
  exact ((continuousOn_snd_closedBall δr ha.cont_ao).mul
    (continuousOn_snd_closedBall δr hδot_c)).add
    ((continuousOn_snd_closedBall δr hδo_c).mul hRo_c)

private lemma hasDerivAt_lagrangian1D_o_bulk_aux {q : ModelParams} (hq : q.ohyp < q.oinv)
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    {δo δot : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδo_c : ContinuousOn (Function.uncurry δo) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδot_c : ContinuousOn (Function.uncurry δot) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    {δr : ℝ} (hδr : 0 < δr)
    (h_ne_ball : ∀ z ∈ Metric.closedBall (0 : ℝ) δr ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1),
      s.o z.2.1 z.2.2 + z.1 * δo z.2.1 z.2.2 ≠ q.om ∧
        s.o z.2.1 z.2.2 + z.1 * δo z.2.1 z.2.2 ≠ q.oinv) :
    HasDerivAt
      (fun ε ↦ ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        lagrangian1DOxygenG q s pt it nt ot wt a δo δot ε t x)
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        lagrangian1DOxygenG' q s a δo δot 0 t x) 0 ∧
      ContinuousOn (Function.uncurry (lagrangian1DOxygenRo q s a δo 0))
        (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) := by
  have hG_c := continuousOn_bulkIntegrand_o_param hq hs ha hδo_c hδot_c (δr := δr)
  have hRo_c := continuousOn_lagrangian1DOxygenRo hs ha hδo_c h_ne_ball
  have hG'_c := continuousOn_lagrangian1DOxygenG' hs ha hδo_c hδot_c h_ne_ball
  have hRo0 : ContinuousOn (Function.uncurry (lagrangian1DOxygenRo q s a δo 0))
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) := by
    have hcomp := hRo_c.comp (continuous_const.prodMk continuous_id).continuousOn
      fun p hp ↦ ⟨Metric.mem_closedBall_self hδr.le, hp⟩
    simpa only [Function.comp_def, Function.uncurry_def, id_eq] using hcomp
  refine ⟨hasDerivAt_spacetimeIntegral_of_continuousOn
    (G := lagrangian1DOxygenG q s pt it nt ot wt a δo δot)
    (G' := lagrangian1DOxygenG' q s a δo δot)
    hδr hG_c hG'_c (fun ε hε t ht x hx ↦ ?_), hRo0⟩
  have hne := h_ne_ball (ε, t, x) ⟨Metric.ball_subset_closedBall hε, ht, hx⟩
  exact hasDerivAt_lagrangian1DBulkIntegrand_o hq hne.1 hne.2

private lemma hasDerivAt_lagrangian1D_o_bulk {q : ModelParams} (hq : q.ohyp < q.oinv)
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    (ho_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1, s.o t x ≠ q.om ∧ s.o t x ≠ q.oinv)
    {δo δot : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδo_c : ContinuousOn (Function.uncurry δo) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδot_c : ContinuousOn (Function.uncurry δot) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    HasDerivAt
      (fun ε ↦ ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, lagrangian1DBulkIntegrand q
        { s with o := fun τ y ↦ s.o τ y + ε * δo τ y } pt it nt
        (fun τ y ↦ ot τ y + ε * δot τ y) wt a t x)
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        a.ao t x * δot t x + δo t x * lagrangian1DOxygenRo q s a δo 0 t x) 0 ∧
      ContinuousOn (Function.uncurry (lagrangian1DOxygenRo q s a δo 0))
        (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) := by
  obtain ⟨δm, hδm, ho_marg⟩ := exists_uniform_margin_avoid_thresholds hs.cont_o ho_ne
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_omegaBox 1)).bddAbove_image hδo_c.norm
  let δr := δm / (2 * (B + 1))
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _)
    (hB ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one, fun _ ↦ ⟨le_rfl, mul_nonneg two_pos.le
      Real.pi_pos.le⟩⟩, rfl⟩)
  have hδr : 0 < δr := div_pos hδm (by positivity)
  let T := Metric.closedBall (0 : ℝ) δr ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  have h_ne_ball : ∀ z ∈ T, s.o z.2.1 z.2.2 + z.1 * δo z.2.1 z.2.2 ≠ q.om ∧
      s.o z.2.1 z.2.2 + z.1 * δo z.2.1 z.2.2 ≠ q.oinv := fun z hz ↦ by
    have hε : |z.1| ≤ δr := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hz.1
    have hδb : |δo z.2.1 z.2.2| ≤ B := hB ⟨z.2, hz.2, rfl⟩
    have hprod : |z.1 * δo z.2.1 z.2.2| < δm := by
      rw [abs_mul]; refine (mul_le_mul hε hδb (abs_nonneg _) hδr.le).trans_lt ?_
      dsimp only [δr]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨hm, hi⟩ := ho_marg z.2.1 hz.2.1 z.2.2 hz.2.2
    exact ⟨fun h ↦ by
      have h0 : s.o z.2.1 z.2.2 - q.om = -(z.1 * δo z.2.1 z.2.2) := by linarith
      rw [h0, abs_neg] at hm; linarith [abs_lt.mp hprod],
      fun h ↦ by
      have h0 : s.o z.2.1 z.2.2 - q.oinv = -(z.1 * δo z.2.1 z.2.2) := by linarith
      rw [h0, abs_neg] at hi; linarith [abs_lt.mp hprod]⟩
  have h := hasDerivAt_lagrangian1D_o_bulk_aux hq hs ha hδo_c hδot_c hδr h_ne_ball
  exact ⟨by simpa only [lagrangian1DOxygenG, lagrangian1DOxygenG'] using h.1, h.2⟩

/-- Exact Gateaux derivative at `ε = 0` of `lagrangian1D` along a perturbation `(δo, δot)` of
oxygen concentration `(o, ot)`, assuming `s.o` stays away from the breakpoints `o_m, o_i`. -/
theorem hasDerivAt_lagrangian1D_o {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    (ho_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1, s.o t x ≠ q.om ∧ s.o t x ≠ q.oinv)
    (hp₀ : ContinuousOn p₀ (omegaBox 1))
    {δo δot : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδo_d : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ δo τ x) (δot t x) (Set.Icc (0 : ℝ) 1) t)
    (hδo_c : ContinuousOn (Function.uncurry δo) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδot_c : ContinuousOn (Function.uncurry δot) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    HasDerivAt
      (fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
        { s with o := fun t x ↦ s.o t x + ε * δo t x }
        pt it nt (fun t x ↦ ot t x + ε * δot t x) wt a)
      ((∫ x in omegaBox 1, δo 1 x * a.ao 1 x) +
       ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, δo t x *
         (-aot t x +
          (-q.γ₀ * smoothHeavisideDeriv omegaStandard (q.ohyp - s.o t x)) * (1 - s.n t x) *
            (s.i t x * a.ai t x + s.p t x * a.ap t x - (s.i t x + s.p t x) * a.an t x) +
          (-q.α₀ * smoothHeavisideDeriv omegaStandard (q.oinv - s.o t x)) * s.p t x *
            (1 - s.i t x) * (a.ap t x - a.ai t x) -
          (q.β₀ * smoothHeavisideDeriv omegaStandard (s.o t x - q.oinv)) * s.i t x *
            (1 - s.p t x) * (a.ap t x - a.ai t x) +
          q.δc * s.p t x * a.ao t x + q.δs * s.w t x * a.ao t x -
          reacOpDerivO q (s.w t x) 0 (s.c t x) (s.o t x) (s.p t x) * (a.ap t x - a.aw t x) -
          reacOpDerivO q (s.w t x) 0 (s.c t x) (s.o t x) (s.i t x) * (a.ai t x - a.aw t x))) 0 := by
  obtain ⟨h_blk, hRo0⟩ := hasDerivAt_lagrangian1D_o_bulk hq hs ha ho_ne hδo_c hδot_c
  have hic := hasDerivAt_const_add_mul (θ₀ := (0 : ℝ))
    (f := fun ε ↦ objective1D q { s with o := fun τ y ↦ s.o τ y + ε * δo τ y } p_d n_d l_d +
      ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀
        { s with o := fun τ y ↦ s.o τ y + ε * δo τ y } a x)
    (C := objective1D q s p_d n_d l_d + ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x)
    (D := ∫ x in omegaBox 1, a.ao 0 x * δo 0 x) fun ε ↦ by
      have ho_eq : objective1D q { s with o := fun τ y ↦ s.o τ y + ε * δo τ y } p_d n_d l_d =
          objective1D q s p_d n_d l_d := objective1D_congr_ie rfl
      have hi := initIntegrand_add_slot hp₀ hs ha ha.cont_ao hδo_c (s := s) (a := a)
        (f := lagrangian1DInitIntegrand p₀ { s with o := fun τ y ↦ s.o τ y + ε * δo τ y } a) ε
        fun x _ ↦ by simp only [lagrangian1DInitIntegrand_def]; ring
      rw [ho_eq, hi]; ring
  have htot : HasDerivAt (fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
      { s with o := fun t x ↦ s.o t x + ε * δo t x } pt it nt
      (fun t x ↦ ot t x + ε * δot t x) wt a)
      ((∫ x in omegaBox 1, a.ao 0 x * δo 0 x) +
        ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
          a.ao t x * δot t x + δo t x * lagrangian1DOxygenRo q s a δo 0 t x) 0 := by
    refine (hic.add h_blk).congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)
    dsimp only [Pi.add_apply]; rw [lagrangian1D_def]
    have ho_eq : objective1D q { s with o := fun τ y ↦ s.o τ y + ε * δo τ y } p_d n_d l_d =
        objective1D q s p_d n_d l_d := objective1D_congr_ie rfl
    have hi := initIntegrand_add_slot hp₀ hs ha ha.cont_ao hδo_c (s := s) (a := a)
      (f := lagrangian1DInitIntegrand p₀ { s with o := fun τ y ↦ s.o τ y + ε * δo τ y } a) ε
      fun x _ ↦ by simp only [lagrangian1DInitIntegrand_def]; ring
    rw [ho_eq, hi]; ring
  refine htot.congr_deriv ?_
  have hibp := spacetime_timeDeriv_ibp ha.hasDeriv_ao hδo_d ha.cont_ao ha.cont_aot hδo_c hδot_c
  have hst : ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        a.ao t x * δot t x + δo t x * lagrangian1DOxygenRo q s a δo 0 t x =
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, a.ao t x * δot t x) +
        ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, δo t x * lagrangian1DOxygenRo q s a δo 0 t x :=
    (spacetimeIntegral_add (f₁ := fun t x ↦ a.ao t x * δot t x)
      (f₂ := fun t x ↦ δo t x * lagrangian1DOxygenRo q s a δo 0 t x)
      (ha.cont_ao.mul hδot_c) (hδo_c.mul hRo0)).symm
  rw [hst, show (∫ x in omegaBox 1, a.ao 0 x * δo 0 x) +
      ((∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, a.ao t x * δot t x) +
        ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, δo t x * lagrangian1DOxygenRo q s a δo 0 t x) =
      (∫ x in omegaBox 1, a.ao 1 x * δo 1 x) +
      ((∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, (-aot t x) * δo t x) +
        ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, δo t x * lagrangian1DOxygenRo q s a δo 0 t x) by
      linarith [hibp],
    spacetimeIntegral_add (f₁ := fun t x ↦ (-aot t x) * δo t x)
      (f₂ := fun t x ↦ δo t x * lagrangian1DOxygenRo q s a δo 0 t x)
      (ha.cont_aot.neg.mul hδo_c) (hδo_c.mul hRo0)]
  congr 1; · refine setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ by ring
  refine intervalIntegral.integral_congr fun t ht ↦ setIntegral_congr_fun (measurableSet_omegaBox 1)
    fun x hx ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  obtain ⟨hm, hi⟩ := ho_ne t ht x hx
  simp only [reacOpDerivO_eq hq _ _ hm hi, lagrangian1DOxygenRo, zero_mul, add_zero]; ring

/-- Stationarity of `lagrangian1D` under `(o, ot)` variations when `(s, a)` satisfies
`IsAdjointSolution1D` away from oxygen breakpoints `o_m, o_i`. -/
theorem hasDerivAt_lagrangian1D_o_eq_zero {q : ModelParams} (hq : q.ohyp < q.oinv)
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) (ha : AdjointAdmissible1D a apt ait ant aot awt)
    (hadj : IsAdjointSolution1D q p_d n_d l_d s a apt ait ant aot awt)
    (ho_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1, s.o t x ≠ q.om ∧ s.o t x ≠ q.oinv)
    (hp₀ : ContinuousOn p₀ (omegaBox 1))
    {δo δot : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hδo_d : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ δo τ x) (δot t x) (Set.Icc (0 : ℝ) 1) t)
    (hδo_c : ContinuousOn (Function.uncurry δo) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδot_c : ContinuousOn (Function.uncurry δot) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    HasDerivAt
      (fun ε ↦ lagrangian1D q p₀ p_d n_d l_d
        { s with o := fun t x ↦ s.o t x + ε * δo t x }
        pt it nt (fun t x ↦ ot t x + ε * δot t x) wt a) 0 0 := by
  have hd := hasDerivAt_lagrangian1D_o hq hs ha ho_ne hp₀ hδo_d hδo_c hδot_c (p_d := p_d)
    (n_d := n_d) (l_d := l_d)
  rwa [lagrangian1D_stationarity_vanish hadj.term_ao hadj.pde_ao] at hd


end

end Papers.arxiv_2408_13903
