module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Jha, "Residual-Based a Posteriori
   Error Estimators for Algebraic Stabilizations", arXiv:2404.02804,
   https://arxiv.org/abs/2404.02804. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02804.AlgebraicStab

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Error Representation Identities and Elementwise Residual Decomposition

This module proves the four variational and algebraic identities in Section 3 (`sec:apost`) of
`arXiv:2404.02804`:

1. **Galerkin-orthogonality error expansion (`asBilinearForm_error_self_eq`, `eq:as_norm_calc1`)**:
   expanding `a_{AS}(u_h; u - u_h, u - u_h)` via the weak formulation and the algebraic
   stabilization scheme (3) with quasi-interpolant `I_h` satisfying `I_h u_h = u_h`.
2. **Elementwise Gauss–Green residual decomposition (`residual_representation_eq`,
   `eq:as_norm_calc_2`)**: integrating `a(u_h, w)` by parts over all mesh simplices `T ∈ mesh`
   and pairing opposite-normal interior facets via `IsConformingMesh.interiorPartner` to obtain
   cell residuals `R_K(u_h)` and interior/Neumann facet residuals `R_F(u_h)`.
3. **Stabilization term cancellation (`stab_error_cancellation_eq`, `eq:d_h_est`)**:
   `b_h(u_h; u - u_h, u - u_h - I_h(u - u_h)) + b_h(u_h; u, I_h(u - u_h)) =
    b_h(u_h; u - u_h, u - u_h) + b_h(u_h; u_h, I_h(u - u_h))`.
4. **Edge-tangential representation (`stab_interp_node_diff_eq`,
   `stab_interp_edge_tangential_eq`, `eq:b_h_est`)**: rewriting `b_h(u_h; u_h, I_h u - u_h)` in
   nodal difference and edge-tangential integral form.

## Main declarations

* `Papers.«arxiv-2404.02804».asBilinearForm_error_self_eq`: Eq. (5) (`\label{eq:as_norm_calc1}`).
* `Papers.«arxiv-2404.02804».energyNormSq_add_stab_le_asBilinearForm_error`: lower bound of
  `a_{AS}(u_h; u - u_h, u - u_h)` by `‖u - u_h‖_a^2 + b_h(u_h; u - u_h, u - u_h)`.
* `Papers.«arxiv-2404.02804».residual_representation_piecewise_c1_eq`,
  `Papers.«arxiv-2404.02804».residual_representation_error_eq`:
  Eq. (6) (`\label{eq:as_norm_calc_2}`).
* `Papers.«arxiv-2404.02804».stab_error_cancellation_eq`: Eq. (8) (`\label{eq:d_h_est}`).
* `Papers.«arxiv-2404.02804».stab_interp_node_diff_eq`,
  `Papers.«arxiv-2404.02804».stab_interp_edge_tangential_eq`: Eq. (9) (`\label{eq:b_h_est}`).

## Source correspondence

* `afc_apost.tex`
  (`\label{eq:as_norm_calc1}`, `\label{eq:as_norm_calc_2}`, `\label{eq:d_h_est}`,
   `\label{eq:b_h_est}`): all declarations in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_02804

open Bornology FiniteElement MeasureTheory Metric Set
open scoped ContDiff Gradient RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Bilinearity Helpers and Galerkin Error Expansion (Eq. 5) -/

section GalerkinExpansion

variable {d N : ℕ}

private lemma integrableOn_cdr_grad {Ω : Set Euc[d]} {hΩ : IsOpen Ω}
    (u v : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) :
    IntegrableOn (fun x ↦ ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫) Ω volume :=
  ((Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_mul
    (Lp.memLp (TauCeti.W1p.gradient v)).norm).mono'
    ((Lp.memLp (TauCeti.W1p.gradient u)).aestronglyMeasurable.inner
      (Lp.memLp (TauCeti.W1p.gradient v)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ norm_inner_le_norm _ _)

private lemma integrableOn_cdr_conv {Ω : Set Euc[d]} {hΩ : IsOpen Ω}
    (hΩ_bdd : IsBounded Ω) {b : Euc[d] → Euc[d]} (hb : ContinuousOn b (closure Ω))
    (u v : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) :
    IntegrableOn (fun x ↦ ⟪b x, TauCeti.W1p.gradient u x⟫ * TauCeti.W1p.value v x) Ω volume := by
  have hb_top := TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hΩ⟩) volume hΩ_bdd hb
  have hgu := Lp.memLp (TauCeti.W1p.gradient u)
  have hvv := Lp.memLp (TauCeti.W1p.value v)
  have hbg : MemLp (fun x ↦ ⟪b x, TauCeti.W1p.gradient u x⟫) 2 (volume.restrict Ω) :=
    (hb_top.norm.mul hgu.norm).mono'
      (hb_top.aestronglyMeasurable.inner hgu.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        have hle : ‖⟪b x, TauCeti.W1p.gradient u x⟫‖ ≤
            ‖b x‖ * ‖TauCeti.W1p.gradient u x‖ := norm_inner_le_norm _ _
        simpa [Real.norm_eq_abs] using hle)
  exact (hbg.norm.integrable_mul hvv.norm).mono'
    (hbg.aestronglyMeasurable.mul hvv.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])

private lemma integrableOn_cdr_reac {Ω : Set Euc[d]} {hΩ : IsOpen Ω}
    (hΩ_bdd : IsBounded Ω) {c : Euc[d] → ℝ} (hc : ContinuousOn c (closure Ω))
    (u v : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) :
    IntegrableOn (fun x ↦ c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x) Ω volume := by
  have hc_top := TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hΩ⟩) volume hΩ_bdd hc
  have hvu := Lp.memLp (TauCeti.W1p.value u)
  have hvv := Lp.memLp (TauCeti.W1p.value v)
  have hcu : MemLp (fun x ↦ c x * TauCeti.W1p.value u x) 2 (volume.restrict Ω) :=
    (hc_top.norm.mul hvu.norm).mono'
      (hc_top.aestronglyMeasurable.mul hvu.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  exact (hcu.norm.integrable_mul hvv.norm).mono'
    (hcu.aestronglyMeasurable.mul hvv.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])

/-- Left additivity of `cdrBilinearForm` under addition. -/
theorem cdrBilinearForm_add_left (ε : ℝ) {b : Euc[d] → Euc[d]} {c : Euc[d] → ℝ}
    {Ω : Set Euc[d]} {hΩ : IsOpen Ω} (hΩ_bdd : IsBounded Ω)
    (hb : ContinuousOn b (closure Ω)) (hc : ContinuousOn c (closure Ω))
    (u₁ u₂ v : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) :
    cdrBilinearForm ε b c (u₁ + u₂) v =
      cdrBilinearForm ε b c u₁ v + cdrBilinearForm ε b c u₂ v := by
  have hg_ae : (fun x ↦ ⟪TauCeti.W1p.gradient (u₁ + u₂) x, TauCeti.W1p.gradient v x⟫)
      =ᵐ[volume.restrict Ω] fun x ↦
        ⟪TauCeti.W1p.gradient u₁ x, TauCeti.W1p.gradient v x⟫ +
        ⟪TauCeti.W1p.gradient u₂ x, TauCeti.W1p.gradient v x⟫ := by
    have hcoe : (TauCeti.W1p.gradient (u₁ + u₂) : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω]
        fun x ↦ TauCeti.W1p.gradient u₁ x + TauCeti.W1p.gradient u₂ x := by
      rw [TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _
    filter_upwards [hcoe] with x hx; rw [hx, inner_add_left]
  have hc_ae : (fun x ↦ ⟪b x, TauCeti.W1p.gradient (u₁ + u₂) x⟫ * TauCeti.W1p.value v x)
      =ᵐ[volume.restrict Ω] fun x ↦
        ⟪b x, TauCeti.W1p.gradient u₁ x⟫ * TauCeti.W1p.value v x +
        ⟪b x, TauCeti.W1p.gradient u₂ x⟫ * TauCeti.W1p.value v x := by
    have hcoe : (TauCeti.W1p.gradient (u₁ + u₂) : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω]
        fun x ↦ TauCeti.W1p.gradient u₁ x + TauCeti.W1p.gradient u₂ x := by
      rw [TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _
    filter_upwards [hcoe] with x hx; rw [hx, inner_add_right]; ring
  have hr_ae : (fun x ↦ c x * TauCeti.W1p.value (u₁ + u₂) x * TauCeti.W1p.value v x)
      =ᵐ[volume.restrict Ω] fun x ↦
        c x * TauCeti.W1p.value u₁ x * TauCeti.W1p.value v x +
        c x * TauCeti.W1p.value u₂ x * TauCeti.W1p.value v x := by
    filter_upwards [TauCeti.W1p.value_add_ae u₁ u₂] with x hx; rw [hx, Pi.add_apply]; ring
  rw [cdrBilinearForm_def, cdrBilinearForm_def, cdrBilinearForm_def,
    integral_congr_ae hg_ae, integral_congr_ae hc_ae, integral_congr_ae hr_ae,
    integral_add (integrableOn_cdr_grad u₁ v) (integrableOn_cdr_grad u₂ v),
    integral_add (integrableOn_cdr_conv hΩ_bdd hb u₁ v) (integrableOn_cdr_conv hΩ_bdd hb u₂ v),
    integral_add (integrableOn_cdr_reac hΩ_bdd hc u₁ v) (integrableOn_cdr_reac hΩ_bdd hc u₂ v)]
  ring

/-- Left additivity of `cdrBilinearForm` under subtraction. -/
theorem cdrBilinearForm_sub_left (ε : ℝ) {b : Euc[d] → Euc[d]} {c : Euc[d] → ℝ}
    {Ω : Set Euc[d]} {hΩ : IsOpen Ω} (hΩ_bdd : IsBounded Ω)
    (hb : ContinuousOn b (closure Ω)) (hc : ContinuousOn c (closure Ω))
    (u₁ u₂ v : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) :
    cdrBilinearForm ε b c (u₁ - u₂) v =
      cdrBilinearForm ε b c u₁ v - cdrBilinearForm ε b c u₂ v := by
  have hg_ae : (fun x ↦ ⟪TauCeti.W1p.gradient (u₁ - u₂) x, TauCeti.W1p.gradient v x⟫)
      =ᵐ[volume.restrict Ω] fun x ↦
        ⟪TauCeti.W1p.gradient u₁ x, TauCeti.W1p.gradient v x⟫ -
        ⟪TauCeti.W1p.gradient u₂ x, TauCeti.W1p.gradient v x⟫ := by
    have hcoe : (TauCeti.W1p.gradient (u₁ - u₂) : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω]
        fun x ↦ TauCeti.W1p.gradient u₁ x - TauCeti.W1p.gradient u₂ x := by
      rw [TauCeti.W1p.gradient_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [hcoe] with x hx; rw [hx, inner_sub_left]
  have hc_ae : (fun x ↦ ⟪b x, TauCeti.W1p.gradient (u₁ - u₂) x⟫ * TauCeti.W1p.value v x)
      =ᵐ[volume.restrict Ω] fun x ↦
        ⟪b x, TauCeti.W1p.gradient u₁ x⟫ * TauCeti.W1p.value v x -
        ⟪b x, TauCeti.W1p.gradient u₂ x⟫ * TauCeti.W1p.value v x := by
    have hcoe : (TauCeti.W1p.gradient (u₁ - u₂) : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω]
        fun x ↦ TauCeti.W1p.gradient u₁ x - TauCeti.W1p.gradient u₂ x := by
      rw [TauCeti.W1p.gradient_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [hcoe] with x hx; rw [hx, inner_sub_right]; ring
  have hr_ae : (fun x ↦ c x * TauCeti.W1p.value (u₁ - u₂) x * TauCeti.W1p.value v x)
      =ᵐ[volume.restrict Ω] fun x ↦
        c x * TauCeti.W1p.value u₁ x * TauCeti.W1p.value v x -
        c x * TauCeti.W1p.value u₂ x * TauCeti.W1p.value v x := by
    filter_upwards [TauCeti.W1p.value_sub_ae u₁ u₂] with x hx; rw [hx, Pi.sub_apply]; ring
  rw [cdrBilinearForm_def, cdrBilinearForm_def, cdrBilinearForm_def,
    integral_congr_ae hg_ae, integral_congr_ae hc_ae, integral_congr_ae hr_ae,
    integral_sub (integrableOn_cdr_grad u₁ v) (integrableOn_cdr_grad u₂ v),
    integral_sub (integrableOn_cdr_conv hΩ_bdd hb u₁ v) (integrableOn_cdr_conv hΩ_bdd hb u₂ v),
    integral_sub (integrableOn_cdr_reac hΩ_bdd hc u₁ v) (integrableOn_cdr_reac hΩ_bdd hc u₂ v)]
  ring

/-- Right additivity of `cdrBilinearForm` under addition. -/
theorem cdrBilinearForm_add_right (ε : ℝ) {b : Euc[d] → Euc[d]} {c : Euc[d] → ℝ}
    {Ω : Set Euc[d]} {hΩ : IsOpen Ω} (hΩ_bdd : IsBounded Ω)
    (hb : ContinuousOn b (closure Ω)) (hc : ContinuousOn c (closure Ω))
    (u v₁ v₂ : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) :
    cdrBilinearForm ε b c u (v₁ + v₂) =
      cdrBilinearForm ε b c u v₁ + cdrBilinearForm ε b c u v₂ := by
  have hg_ae : (fun x ↦ ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (v₁ + v₂) x⟫)
      =ᵐ[volume.restrict Ω] fun x ↦
        ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v₁ x⟫ +
        ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v₂ x⟫ := by
    have hcoe : (TauCeti.W1p.gradient (v₁ + v₂) : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω]
        fun x ↦ TauCeti.W1p.gradient v₁ x + TauCeti.W1p.gradient v₂ x := by
      rw [TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _
    filter_upwards [hcoe] with x hx; rw [hx, inner_add_right]
  have hc_ae : (fun x ↦ ⟪b x, TauCeti.W1p.gradient u x⟫ * TauCeti.W1p.value (v₁ + v₂) x)
      =ᵐ[volume.restrict Ω] fun x ↦
        ⟪b x, TauCeti.W1p.gradient u x⟫ * TauCeti.W1p.value v₁ x +
        ⟪b x, TauCeti.W1p.gradient u x⟫ * TauCeti.W1p.value v₂ x := by
    filter_upwards [TauCeti.W1p.value_add_ae v₁ v₂] with x hx; rw [hx, Pi.add_apply]; ring
  have hr_ae : (fun x ↦ c x * TauCeti.W1p.value u x * TauCeti.W1p.value (v₁ + v₂) x)
      =ᵐ[volume.restrict Ω] fun x ↦
        c x * TauCeti.W1p.value u x * TauCeti.W1p.value v₁ x +
        c x * TauCeti.W1p.value u x * TauCeti.W1p.value v₂ x := by
    filter_upwards [TauCeti.W1p.value_add_ae v₁ v₂] with x hx; rw [hx, Pi.add_apply]; ring
  rw [cdrBilinearForm_def, cdrBilinearForm_def, cdrBilinearForm_def,
    integral_congr_ae hg_ae, integral_congr_ae hc_ae, integral_congr_ae hr_ae,
    integral_add (integrableOn_cdr_grad u v₁) (integrableOn_cdr_grad u v₂),
    integral_add (integrableOn_cdr_conv hΩ_bdd hb u v₁) (integrableOn_cdr_conv hΩ_bdd hb u v₂),
    integral_add (integrableOn_cdr_reac hΩ_bdd hc u v₁) (integrableOn_cdr_reac hΩ_bdd hc u v₂)]
  ring

variable [NeZero d]

/-- **Galerkin-orthogonality error expansion** (`eq:as_norm_calc1`, `afc_apost.tex:8-12`):
expanding `a_{AS}(u_h; u - u_h, u - u_h)` via the weak solution identity and the algebraic
stabilization scheme (3) with quasi-interpolant `I_h` satisfying `I_h u_h = u_h`. -/
theorem asBilinearForm_error_self_eq {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    {ε : ℝ} {b : Euc[d] → Euc[d]} {c f g : Euc[d] → ℝ}
    (hb : ContinuousOn b (closure Ω)) (hc : ContinuousOn c (closure Ω))
    (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d])
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (uCont : Euc[d] → ℝ)
    (u_h : ConformingScalarFE hmesh 1)
    (I_h : (Euc[d] → ℝ) →ₗ[ℝ] ConformingScalarFE hmesh 1)
    (hIh_proj : I_h (u_h : Euc[d] → ℝ) = u_h)
    (hIh_dir : I_h (uCont - (u_h : Euc[d] → ℝ)) ∈ zeroOnFacetsScalarSubmodule hmesh 1 Γ_D)
    (hweak_interp :
      cdrBilinearForm ε b c u (u - scalarFEToW1p hmesh (I_h uCont)) =
        domainPairing f Ω (uCont - (I_h uCont : Euc[d] → ℝ)) +
          neumannBoundaryPairing g Γ_N (uCont - (I_h uCont : Euc[d] → ℝ)))
    (hweak_disc : ∀ v_h ∈ zeroOnFacetsScalarSubmodule hmesh 1 Γ_D,
      cdrBilinearForm ε b c u (scalarFEToW1p hmesh v_h) =
        domainPairing f Ω v_h + neumannBoundaryPairing g Γ_N v_h)
    (hdisc : ∀ v_h ∈ zeroOnFacetsScalarSubmodule hmesh 1 Γ_D,
      asStabilizedForm ε b c A limiter x (u_h : Euc[d] → ℝ)
        (scalarFEToW1p hmesh u_h) (scalarFEToW1p hmesh v_h)
        (u_h : Euc[d] → ℝ) (v_h : Euc[d] → ℝ) =
        domainPairing f Ω v_h + neumannBoundaryPairing g Γ_N v_h) :
    asStabilizedForm ε b c A limiter x (u_h : Euc[d] → ℝ)
        (u - scalarFEToW1p hmesh u_h) (u - scalarFEToW1p hmesh u_h)
        (uCont - (u_h : Euc[d] → ℝ)) (uCont - (u_h : Euc[d] → ℝ)) =
      domainPairing f Ω (uCont - (I_h uCont : Euc[d] → ℝ)) +
        neumannBoundaryPairing g Γ_N (uCont - (I_h uCont : Euc[d] → ℝ)) -
        cdrBilinearForm ε b c (scalarFEToW1p hmesh u_h)
          (u - scalarFEToW1p hmesh (I_h uCont)) +
        asStabForm A limiter x (u_h : Euc[d] → ℝ)
          (uCont - (u_h : Euc[d] → ℝ))
          (uCont - (u_h : Euc[d] → ℝ) - (I_h (uCont - (u_h : Euc[d] → ℝ)) : Euc[d] → ℝ)) +
        asStabForm A limiter x (u_h : Euc[d] → ℝ)
          uCont ((I_h uCont : Euc[d] → ℝ) - (I_h (u_h : Euc[d] → ℝ) : Euc[d] → ℝ)) := by
  let uhW := scalarFEToW1p hmesh u_h
  let Ih_u := I_h uCont
  let vh := I_h (uCont - (u_h : Euc[d] → ℝ))
  have hvh_eq : vh = Ih_u - u_h := by
    dsimp only [vh, Ih_u]
    rw [map_sub, hIh_proj]
  have hsplit_W : u - uhW = (u - scalarFEToW1p hmesh Ih_u) + scalarFEToW1p hmesh vh := by
    rw [hvh_eq, map_sub]
    abel
  have hgal : cdrBilinearForm ε b c (u - uhW) (scalarFEToW1p hmesh vh) =
      asStabForm A limiter x (u_h : Euc[d] → ℝ) (u_h : Euc[d] → ℝ) (vh : Euc[d] → ℝ) := by
    rw [cdrBilinearForm_sub_left ε hmesh.isBounded hb hc, hweak_disc vh hIh_dir]
    have hd := hdisc vh hIh_dir
    rw [asStabilizedForm_def] at hd
    change domainPairing f Ω vh + neumannBoundaryPairing g Γ_N vh -
      cdrBilinearForm ε b c uhW (scalarFEToW1p hmesh vh) = _
    linarith
  have ha_exp : cdrBilinearForm ε b c (u - uhW) (u - uhW) =
      domainPairing f Ω (uCont - (Ih_u : Euc[d] → ℝ)) +
        neumannBoundaryPairing g Γ_N (uCont - (Ih_u : Euc[d] → ℝ)) -
        cdrBilinearForm ε b c uhW (u - scalarFEToW1p hmesh Ih_u) +
        asStabForm A limiter x (u_h : Euc[d] → ℝ) (u_h : Euc[d] → ℝ) (vh : Euc[d] → ℝ) := by
    conv_lhs => rw [hsplit_W, cdrBilinearForm_add_right ε hmesh.isBounded hb hc, ← hsplit_W]
    rw [cdrBilinearForm_sub_left ε hmesh.isBounded hb hc, hgal, hweak_interp]
  have hstab_split :
      asStabForm A limiter x (u_h : Euc[d] → ℝ) (u_h : Euc[d] → ℝ) (vh : Euc[d] → ℝ) +
        asStabForm A limiter x (u_h : Euc[d] → ℝ)
          (uCont - (u_h : Euc[d] → ℝ)) (uCont - (u_h : Euc[d] → ℝ)) =
      asStabForm A limiter x (u_h : Euc[d] → ℝ)
        (uCont - (u_h : Euc[d] → ℝ))
        (uCont - (u_h : Euc[d] → ℝ) - (vh : Euc[d] → ℝ)) +
      asStabForm A limiter x (u_h : Euc[d] → ℝ)
        uCont ((Ih_u : Euc[d] → ℝ) - (I_h (u_h : Euc[d] → ℝ) : Euc[d] → ℝ)) := by
    have hvh_coe : (Ih_u : Euc[d] → ℝ) - (I_h (u_h : Euc[d] → ℝ) : Euc[d] → ℝ) =
        (vh : Euc[d] → ℝ) := by
      rw [hIh_proj, ← ConformingFE.coe_sub, ← hvh_eq]
    rw [hvh_coe, asStabForm_def, asStabForm_def, asStabForm_def, asStabForm_def,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.sub_apply]
    ring
  rw [asStabilizedForm_def]
  change cdrBilinearForm ε b c (u - uhW) (u - uhW) +
    asStabForm A limiter x (u_h : Euc[d] → ℝ)
      (uCont - (u_h : Euc[d] → ℝ)) (uCont - (u_h : Euc[d] → ℝ)) = _
  rw [ha_exp]
  dsimp only [Ih_u, vh] at hstab_split ⊢
  linarith

/-- Coercivity lower bound on `a_{AS}(u_h; u - u_h, u - u_h)`:
`‖u - u_h‖_a^2 + b_h(u_h; u - u_h, u - u_h) ≤ a_{AS}(u_h; u - u_h, u - u_h)`, valid for any
`uCont ∈ C^1(\overline{Ω})` and piecewise-affine `u_h ∈ V_{h,1}` with `(uCont - u_h)|_{Γ_D} = 0`. -/
theorem energyNormSq_add_stab_le_asBilinearForm_error
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {ε σ : ℝ} {b : Euc[d] → Euc[d]} {c : Euc[d] → ℝ}
    (hb : ContDiff ℝ 1 b) (hc : Continuous c)
    (hcond : ∀ x ∈ Ω, σ ≤ c x - (1 / 2 : ℝ) * vecDiv b x)
    (houtflow : ∀ p ∈ Γ_N, ∀ x ∈ simplexFace p.1 p.2,
      0 ≤ ⟪b x, simplexOutwardNormal p.1 p.2⟫)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d])
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (uCont : Euc[d] → ℝ)
    (u_h : ConformingScalarFE hmesh 1)
    (hu_c1 : ContDiff ℝ 1 uCont)
    (hu_val : (TauCeti.W1p.value u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] uCont)
    (hu_grad : (TauCeti.W1p.gradient u : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω] gradient uCont)
    (herr_dir : ∀ p ∈ Γ_D, ∀ y ∈ simplexFace p.1 p.2,
      (uCont - (u_h : Euc[d] → ℝ)) y = 0) :
    energyNormSq ε σ (u - scalarFEToW1p hmesh u_h) +
        asStabForm A limiter x (u_h : Euc[d] → ℝ)
          (uCont - (u_h : Euc[d] → ℝ)) (uCont - (u_h : Euc[d] → ℝ)) ≤
      asStabilizedForm ε b c A limiter x (u_h : Euc[d] → ℝ)
        (u - scalarFEToW1p hmesh u_h) (u - scalarFEToW1p hmesh u_h)
        (uCont - (u_h : Euc[d] → ℝ)) (uCont - (u_h : Euc[d] → ℝ)) := by
  rw [asStabilizedForm_def]
  let eW := u - scalarFEToW1p hmesh u_h
  let eCont : Euc[d] → ℝ := uCont - (u_h : Euc[d] → ℝ)
  let eCell : ∀ {T : MeshSimplex[d]}, T ∈ mesh → Euc[d] → ℝ := fun hT y ↦
    uCont y - ((localPolyRep hT (ConformingFE.toSubmoduleLM u_h) :
      Module.polyFunSubmodule Euc[d] 1) : Euc[d] → ℝ) y
  have he_cont : ContinuousOn eCont (closure Ω) :=
    hu_c1.continuous.continuousOn.sub u_h.continuousOn_closure
  have he_val : (TauCeti.W1p.value eW : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] eCont := by
    filter_upwards [TauCeti.W1p.value_sub_ae u (scalarFEToW1p hmesh u_h),
      hu_val, value_scalarFEToW1p_ae hmesh u_h] with y h1 h2 h3
    simp only [eW, eCont, Pi.sub_apply, h1, h2, h3]
  have heCell_c1 : ∀ {T} (hT : T ∈ mesh), ContDiff ℝ 1 (eCell hT) := fun hT ↦
    hu_c1.sub ((analyticOnNhd_of_mem_polyFunSubmodule
      (localPolyRep hT (ConformingFE.toSubmoduleLM u_h)).2).contDiff.of_le (m := 1) le_top)
  have heCell_eq : ∀ {T} (hT : T ∈ mesh), EqOn eCont (eCell hT) T.closedInterior :=
    fun hT y hy ↦ by
      simp only [eCont, eCell, Pi.sub_apply]
      exact congrArg (uCont y - ·) (eqOn_localPolyRep hT (ConformingFE.toSubmoduleLM u_h) hy)
  have heCell_grad : ∀ {T} (hT : T ∈ mesh),
      (TauCeti.W1p.gradient eW : Euc[d] → Euc[d]) =ᵐ[volume.restrict T.closedInterior]
        gradient (eCell hT) := by
    intro T hT
    rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T)]
    have hsub := Measure.restrict_mono_set (μ := volume) (hmesh.interior_subset hT)
    have h1 := ae_mono hsub
      (TauCeti.W1p.gradient_sub u (scalarFEToW1p hmesh u_h) ▸
        Lp.coeFn_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h)))
    have h2 := ae_mono hsub hu_grad
    have h3 := ae_mono hsub (gradient_scalarFEToW1p_ae hmesh u_h)
    have h4 : ConformingFE.grad u_h
        =ᵐ[volume.restrict (interior T.closedInterior)]
        gradient (localPolyRep hT (ConformingFE.toSubmoduleLM u_h) : Euc[d] → ℝ) :=
      (ae_restrict_iff' isOpen_interior.measurableSet).mpr
        (.of_forall fun _ hx ↦ hmesh.piecewiseGrad_eq_of_mem_interior hT _ hx)
    filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
    rw [hy1, Pi.sub_apply, hy2, hy3, hy4]
    let pPoly : Euc[d] → ℝ :=
      (localPolyRep hT (ConformingFE.toSubmoduleLM u_h) : Module.polyFunSubmodule Euc[d] 1)
    have hu_diff : DifferentiableAt ℝ uCont y := (hu_c1.differentiable one_ne_zero) y
    have hp_diff : DifferentiableAt ℝ pPoly y :=
      ((analyticOnNhd_of_mem_polyFunSubmodule
        (localPolyRep hT (ConformingFE.toSubmoduleLM u_h)).2).contDiff.of_le
        (m := 1) le_top |>.differentiable one_ne_zero) y
    apply ext_inner_right ℝ; intro v
    rw [inner_sub_left, inner_gradient_left, inner_gradient_left, inner_gradient_left]
    change fderiv ℝ uCont y v - fderiv ℝ pPoly y v = fderiv ℝ (uCont - pPoly) y v
    rw [(hu_diff.hasFDerivAt.sub hp_diff.hasFDerivAt).fderiv, sub_apply]
  have hcoerc := energyNormSq_le_cdrBilinearForm_piecewise_c1 (ε := ε) hmesh hpart hb hc
    hcond houtflow he_cont he_val herr_dir eCell heCell_c1 heCell_eq heCell_grad
  linarith

end GalerkinExpansion

/-! ### 2. Elementwise Gauss–Green Residual Decomposition (Eq. 6) -/

section ResidualDecomposition

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private lemma fderiv_single_mvPolynomial (r : MvPolynomial (Fin d) ℝ)
    (l : Fin d) (z : Euc[d]) :
    fderiv ℝ (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp r) z (EuclideanSpace.single l 1) =
      MvPolynomial.eval z.ofLp (MvPolynomial.pderiv l r) := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [fderiv_const_apply]
  | add p q hp hq =>
    have hd1 : DifferentiableAt ℝ (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp p) z :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (Module.mem_polyFunSubmodule_euclidean_iff.mpr
          ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin d) p.totalDegree p).mpr le_rfl,
            fun _ ↦ rfl⟩)).1 z
    have hd2 : DifferentiableAt ℝ (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp q) z :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (Module.mem_polyFunSubmodule_euclidean_iff.mpr
          ⟨q, (MvPolynomial.mem_restrictTotalDegree (Fin d) q.totalDegree q).mpr le_rfl,
            fun _ ↦ rfl⟩)).1 z
    have hsum : (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp (p + q)) =
        (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp p) +
          fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp q := by ext w; simp
    rw [hsum, (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv, add_apply,
      hp, hq, map_add, map_add]
  | mul_X p i hp =>
    let coordCLM : Euc[d] →L[ℝ] ℝ := EuclideanSpace.proj i
    have hd1 : DifferentiableAt ℝ (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp p) z :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (Module.mem_polyFunSubmodule_euclidean_iff.mpr
          ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin d) p.totalDegree p).mpr le_rfl,
            fun _ ↦ rfl⟩)).1 z
    have hmul : (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp (p * MvPolynomial.X i)) =
        fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp p * coordCLM y := by ext w; simp [coordCLM]
    rw [hmul, (hd1.hasFDerivAt.fun_mul coordCLM.differentiableAt.hasFDerivAt).fderiv,
      add_apply, smul_apply, smul_apply, coordCLM.fderiv,
      smul_eq_mul, smul_eq_mul, hp, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul]
    have hsingle : coordCLM (EuclideanSpace.single l (1 : ℝ)) =
        if i = l then (1 : ℝ) else 0 := by
      simp [coordCLM, PiLp.single_apply, eq_comm]
    have hz_eval : coordCLM z = MvPolynomial.eval z.ofLp (MvPolynomial.X i) := by
      simp [coordCLM]
    rw [hsingle, hz_eval]
    by_cases hil : i = l
    · subst hil; simp [Pi.single_eq_same]
    · simp [hil, Pi.single_eq_of_ne]

omit [NeZero d] in
private lemma gradient_poly1_eq_const (p : Module.polyFunSubmodule Euc[d] 1) (x y : Euc[d]) :
    gradient (p : Euc[d] → ℝ) x = gradient (p : Euc[d] → ℝ) y := by
  apply ext_inner_right ℝ
  intro v
  have hv_sum : ∑ c : Fin d, v.ofLp c • EuclideanSpace.single c (1 : ℝ) = v := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  rw [← hv_sum, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_right]
  congr 1
  simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  obtain ⟨r, hr, hpr⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp p.2
  rw [MvPolynomial.mem_restrictTotalDegree] at hr
  have hdeg0 : (MvPolynomial.pderiv c r).totalDegree = 0 :=
    Nat.eq_zero_of_le_zero ((MvPolynomial.totalDegree_pderiv_le c r).trans (by omega))
  have ha := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
  have hderiv_eval : ∀ z : Euc[d],
      (gradient (p : Euc[d] → ℝ) z).ofLp c =
        MvPolynomial.eval z.ofLp (MvPolynomial.pderiv c r) := by
    intro z
    have hfun : (p : Euc[d] → ℝ) = fun w : Euc[d] ↦ MvPolynomial.eval w.ofLp r := funext hpr
    have hfd := fderiv_single_mvPolynomial r c z
    rw [← hfun] at hfd
    rw [← hfd, ← inner_gradient_left, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rw [hderiv_eval x, hderiv_eval y, ha, MvPolynomial.eval_C, MvPolynomial.eval_C]

omit [NeZero d] in
private lemma trace_fderiv_smul_const {wFun : Euc[d] → ℝ} (hw : ContDiff ℝ 1 wFun)
    (g : Euc[d]) (x : Euc[d]) :
    LinearMap.trace ℝ Euc[d] (fderiv ℝ (fun y ↦ wFun y • g) x : Euc[d] →ₗ[ℝ] Euc[d]) =
      ⟪g, gradient wFun x⟫ := by
  have hw_diff : DifferentiableAt ℝ wFun x := (hw.differentiable one_ne_zero) x
  have hfd : HasFDerivAt (fun y ↦ wFun y • g) ((fderiv ℝ wFun x).smulRight g) x :=
    hw_diff.hasFDerivAt.smul_const g
  rw [hfd.fderiv, LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
    Matrix.trace]
  have hsum_g : ∑ c : Fin d, g.ofLp c • EuclideanSpace.single c (1 : ℝ) = g := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr g
  calc ∑ c : Fin d,
        (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
          (((fderiv ℝ wFun x).smulRight g : Euc[d] →ₗ[ℝ] Euc[d]))) c c
      = ∑ c : Fin d, ⟪gradient wFun x, g.ofLp c • EuclideanSpace.single c 1⟫ := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.smulRight_apply, OrthonormalBasis.coe_toBasis,
          EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          EuclideanSpace.basisFun_repr, map_smul, Finsupp.smul_apply, smul_eq_mul,
          ← inner_gradient_left, real_inner_smul_right]
        ring
    _ = ⟪gradient wFun x, ∑ c : Fin d, g.ofLp c • EuclideanSpace.single c 1⟫ :=
        (inner_sum _ _ _).symm
    _ = ⟪g, gradient wFun x⟫ := by rw [hsum_g, real_inner_comm]

/-- **Elementwise Gauss–Green residual decomposition** (`eq:as_norm_calc_2`, `afc_apost.tex:14-27`):
for any `u_h ∈ V_{h,1}` and any `w ∈ W^{1,2}(Ω)` represented by `wFun ∈ C^1(\overline{Ω})`
vanishing on `Γ_D`,
`⟨f, w⟩ + ⟨g, w⟩_{Γ_N} - a(u_h, w) = ∑_K (R_K(u_h), w)_K + ∑_F ⟨R_F(u_h), w⟩_F`. -/
theorem residual_representation_eq {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {ε : ℝ} {b : Euc[d] → Euc[d]} {c f g : Euc[d] → ℝ}
    (hb : Continuous b) (hc : Continuous c) (hf : Continuous f) (hg : Continuous g)
    (u_h : ConformingScalarFE hmesh 1)
    {w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} {wFun : Euc[d] → ℝ}
    (hw_c1 : ContDiff ℝ 1 wFun)
    (hw_val : (TauCeti.W1p.value w : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] wFun)
    (hw_grad : (TauCeti.W1p.gradient w : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω] gradient wFun)
    (hw_dir : ∀ p ∈ Γ_D, ∀ x ∈ simplexFace p.1 p.2, wFun x = 0) :
    domainPairing f Ω wFun + neumannBoundaryPairing g Γ_N wFun -
        cdrBilinearForm ε b c (scalarFEToW1p hmesh u_h) w =
      (∑ T ∈ mesh.attach,
          ∫ x in T.1.closedInterior, cellResidual ε b c f u_h T.2 x * wFun x) +
        (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
          ∫ x in simplexFace p.1 p.2,
            facetResidual ε g hmesh Γ_D Γ_N u_h p x * wFun x ∂μHE[d - 1]) +
        (∑ p ∈ Γ_N,
          ∫ x in simplexFace p.1 p.2,
            facetResidual ε g hmesh Γ_D Γ_N u_h p x * wFun x ∂μHE[d - 1]) := by
  have hu_grad_ae := gradient_scalarFEToW1p_ae hmesh u_h
  have hu_val_ae := value_scalarFEToW1p_ae hmesh u_h
  have ha_ae1 : (fun x ↦ ⟪TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h) x,
      TauCeti.W1p.gradient w x⟫) =ᵐ[volume.restrict Ω] fun x ↦ ⟪u_h.grad x, gradient wFun x⟫ := by
    filter_upwards [hu_grad_ae, hw_grad] with x h1 h2; rw [h1, h2]
  have ha_ae2 : (fun x ↦ ⟪b x, TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h) x⟫ *
      TauCeti.W1p.value w x) =ᵐ[volume.restrict Ω] fun x ↦ ⟪b x, u_h.grad x⟫ * wFun x := by
    filter_upwards [hu_grad_ae, hw_val] with x h1 h2; rw [h1, h2]
  have ha_ae3 : (fun x ↦ c x * TauCeti.W1p.value (scalarFEToW1p hmesh u_h) x *
      TauCeti.W1p.value w x) =ᵐ[volume.restrict Ω] fun x ↦ c x * u_h x * wFun x := by
    filter_upwards [hu_val_ae, hw_val] with x h1 h2; rw [h1, h2]
  have hint_f : IntegrableOn (fun x ↦ f x * wFun x) Ω volume :=
    ((hf.mul hw_c1.continuous).continuousOn.integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hint_conv : IntegrableOn (fun x ↦ ⟪b x, u_h.grad x⟫ * wFun x) Ω volume := by
    have h1 : IntegrableOn (fun x ↦ ⟪b x, TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h) x⟫ *
        TauCeti.W1p.value w x) Ω volume :=
      integrableOn_cdr_conv hmesh.isBounded hb.continuousOn _ _
    exact h1.congr_fun_ae ha_ae2
  have hint_reac : IntegrableOn (fun x ↦ c x * u_h x * wFun x) Ω volume :=
    (((hc.continuousOn.mul u_h.continuousOn_closure).mul
      hw_c1.continuous.continuousOn).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hint_diff : IntegrableOn (fun x ↦ ⟪u_h.grad x, gradient wFun x⟫) Ω volume :=
    (integrableOn_cdr_grad (scalarFEToW1p hmesh u_h) w).congr_fun_ae ha_ae1
  have hcell_grad_ae : ∀ {T : MeshSimplex[d]} (hT : T ∈ mesh),
      u_h.grad =ᵐ[volume.restrict T.closedInterior] fun _ ↦ cellP1Grad u_h hT := by
    intro T hT
    have h1 := hmesh.piecewiseGrad_ae_eq_on_closedInterior hT (ConformingFE.toSubmoduleLM u_h)
    filter_upwards [h1] with x hx
    change piecewiseGrad (ConformingFE.toSubmoduleLM u_h) x = cellP1Grad u_h hT
    rw [hx, cellP1Grad_def]
    exact gradient_poly1_eq_const _ x (T.points 0)
  have hcell_res :
      (∫ x in Ω, f x * wFun x) - (∫ x in Ω, ⟪b x, u_h.grad x⟫ * wFun x) -
        (∫ x in Ω, c x * u_h x * wFun x) =
      ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, cellResidual ε b c f u_h T.2 x * wFun x := by
    have hs1 : (∑ T ∈ mesh, ∫ x in T.closedInterior, f x * wFun x) =
        ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, f x * wFun x :=
      (Finset.sum_attach _ _).symm
    have hs2 : (∑ T ∈ mesh, ∫ x in T.closedInterior, ⟪b x, u_h.grad x⟫ * wFun x) =
        ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ⟪b x, u_h.grad x⟫ * wFun x :=
      (Finset.sum_attach _ _).symm
    have hs3 : (∑ T ∈ mesh, ∫ x in T.closedInterior, c x * u_h x * wFun x) =
        ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, c x * u_h x * wFun x :=
      (Finset.sum_attach _ _).symm
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_f,
      hmesh.setIntegral_eq_sum_closedInterior hint_conv,
      hmesh.setIntegral_eq_sum_closedInterior hint_reac,
      hs1, hs2, hs3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hc_ae : (fun x ↦ ⟪b x, u_h.grad x⟫ * wFun x) =ᵐ[volume.restrict T.1.closedInterior]
        fun x ↦ ⟪b x, cellP1Grad u_h T.2⟫ * wFun x := by
      filter_upwards [hcell_grad_ae T.2] with x hx; rw [hx]
    have hif : IntegrableOn (fun x ↦ f x * wFun x) T.1.closedInterior volume :=
      ((hf.mul hw_c1.continuous).continuousOn.integrableOn_compact
        (isCompact_closedInterior T.1))
    have hic :
        IntegrableOn (fun x ↦ ⟪b x, cellP1Grad u_h T.2⟫ * wFun x) T.1.closedInterior volume :=
      (((hb.inner continuous_const).mul hw_c1.continuous).continuousOn.integrableOn_compact
        (isCompact_closedInterior T.1))
    have hir : IntegrableOn (fun x ↦ c x * u_h x * wFun x) T.1.closedInterior volume :=
      ((((hc.continuousOn.mul u_h.continuousOn_closure).mono
        (hmesh.closedInterior_subset_closure T.2)).mul
        hw_c1.continuous.continuousOn).integrableOn_compact (isCompact_closedInterior T.1))
    have hif_sub : IntegrableOn (fun x ↦ f x * wFun x - ⟪b x, cellP1Grad u_h T.2⟫ * wFun x)
        T.1.closedInterior volume := hif.sub hic
    rw [integral_congr_ae hc_ae, ← integral_sub hif hic, ← integral_sub hif_sub hir]
    refine setIntegral_congr_fun (isClosed_closedInterior T.1).measurableSet fun x _ ↦ ?_
    rw [cellResidual_def]; ring
  have hdiff_facets :
      ε * (∫ x in Ω, ⟪u_h.grad x, gradient wFun x⟫) =
        (1 / 2 : ℝ) * (∑ p ∈ (interiorMeshFacets Ω mesh).attach,
          ∫ x in simplexFace p.1.1 p.1.2,
            ε * (⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp p.2).1,
                simplexOutwardNormal p.1.1 p.1.2⟫ -
              ⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec p.2).1).1,
                simplexOutwardNormal p.1.1 p.1.2⟫) * wFun x ∂μHE[d - 1]) +
        ∑ p ∈ Γ_N.attach,
          ∫ x in simplexFace p.1.1 p.1.2,
            ε * ⟪cellP1Grad u_h (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann p.2)).1,
              simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x ∂μHE[d - 1] := by
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_diff, ← Finset.sum_attach, Finset.mul_sum]
    have hcell_ibp : ∀ T : {S // S ∈ mesh},
        ε * ∫ x in T.1.closedInterior, ⟪u_h.grad x, gradient wFun x⟫ =
          ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
            ε * ⟪cellP1Grad u_h T.2, simplexOutwardNormal T.1 i⟫ * wFun x ∂μHE[d - 1] := by
      intro T
      have hae : (fun x ↦ ⟪u_h.grad x, gradient wFun x⟫) =ᵐ[volume.restrict T.1.closedInterior]
          fun x ↦ LinearMap.trace ℝ Euc[d]
            (fderiv ℝ (fun y ↦ wFun y • cellP1Grad u_h T.2) x : Euc[d] →ₗ[ℝ] Euc[d]) := by
        filter_upwards [hcell_grad_ae T.2] with x hx
        rw [hx, trace_fderiv_smul_const hw_c1]
      have hΨ_c1 : ContDiff ℝ 1 (fun y ↦ wFun y • cellP1Grad u_h T.2) :=
        hw_c1.smul contDiff_const
      rw [integral_congr_ae hae, setIntegral_simplex_closedInterior_trace_fderiv T.1 hΨ_c1,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_simplexFace T.1 i) fun x _ ↦ ?_
      rw [real_inner_smul_left]; ring
    simp_rw [hcell_ibp]
    let φ : MeshSimplex[d] × Fin (d + 1) → ℝ := fun p ↦
      @dite ℝ (p.1 ∈ mesh) (Classical.dec _)
        (fun hT ↦ ∫ x in simplexFace p.1 p.2,
          ε * ⟪cellP1Grad u_h hT, simplexOutwardNormal p.1 p.2⟫ * wFun x ∂μHE[d - 1])
        (fun _ ↦ 0)
    have hattach_eq :
        (∑ T ∈ mesh.attach, ∑ i : Fin (d + 1),
          ∫ x in simplexFace T.1 i,
            ε * ⟪cellP1Grad u_h T.2, simplexOutwardNormal T.1 i⟫ * wFun x ∂μHE[d - 1]) =
        ∑ T ∈ mesh, ∑ i : Fin (d + 1), φ (T, i) := by
      rw [← Finset.sum_attach mesh]
      refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp [φ, dite_eq_left T.2]
    rw [hattach_eq, sum_mesh_facets_eq_boundary_add_interior Ω mesh φ,
      hpart.sum_boundary_eq_dirichlet_add_neumann]
    have hD0 : ∑ p ∈ Γ_D, φ p = 0 := Finset.sum_eq_zero fun p hp ↦ by
      have hT : p.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hp)).1
      simp only [φ, dite_eq_left hT]
      rw [setIntegral_congr_fun (measurableSet_simplexFace p.1 p.2) (g := 0) fun x hx ↦ by
        simp [hw_dir p hp x hx]]
      simp
    have hN_eq : ∑ p ∈ Γ_N, φ p =
        ∑ p ∈ Γ_N.attach, ∫ x in simplexFace p.1.1 p.1.2,
          ε * ⟪cellP1Grad u_h (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann p.2)).1,
            simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x ∂μHE[d - 1] := by
      rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hT : p.1.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann p.2)).1
      simp only [φ, dite_eq_left hT]
    have hint_pair : ∑ p ∈ interiorMeshFacets Ω mesh, φ p =
        (1 / 2 : ℝ) * ∑ p ∈ (interiorMeshFacets Ω mesh).attach,
          ∫ x in simplexFace p.1.1 p.1.2,
            ε * (⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp p.2).1,
                simplexOutwardNormal p.1.1 p.1.2⟫ -
              ⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec p.2).1).1,
                simplexOutwardNormal p.1.1 p.1.2⟫) * wFun x ∂μHE[d - 1] := by
      have hbij : ∑ p ∈ interiorMeshFacets Ω mesh, φ (hmesh.interiorPartner p) =
          ∑ p ∈ interiorMeshFacets Ω mesh, φ p :=
        Finset.sum_nbij hmesh.interiorPartner (fun _ hp ↦ (hmesh.interiorPartner_spec hp).1)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have := congrArg hmesh.interiorPartner heq
            rwa [hmesh.interiorPartner_interiorPartner hp₁,
              hmesh.interiorPartner_interiorPartner hp₂] at this)
          (fun q hq ↦ ⟨hmesh.interiorPartner q, (hmesh.interiorPartner_spec hq).1,
            hmesh.interiorPartner_interiorPartner hq⟩) fun _ _ ↦ rfl
      have h2 : 2 * ∑ p ∈ interiorMeshFacets Ω mesh, φ p =
          ∑ p ∈ interiorMeshFacets Ω mesh, (φ p + φ (hmesh.interiorPartner p)) := by
        rw [Finset.sum_add_distrib, hbij]; ring
      have hterm : ∑ p ∈ interiorMeshFacets Ω mesh, (φ p + φ (hmesh.interiorPartner p)) =
          ∑ p ∈ (interiorMeshFacets Ω mesh).attach,
            ∫ x in simplexFace p.1.1 p.1.2,
              ε * (⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp p.2).1,
                  simplexOutwardNormal p.1.1 p.1.2⟫ -
                ⟪cellP1Grad u_h
                    (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec p.2).1).1,
                  simplexOutwardNormal p.1.1 p.1.2⟫) * wFun x ∂μHE[d - 1] := by
        rw [← Finset.sum_attach]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        obtain ⟨hq, hface, hnorm⟩ := hmesh.interiorPartner_spec p.2
        have hTp : p.1.1 ∈ mesh := (mem_interiorMeshFacets_iff.mp p.2).1
        have hTq : (hmesh.interiorPartner p.1).1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hq).1
        simp only [φ, dite_eq_left hTp, dite_eq_left hTq]
        have hdom_eq :
            (∫ x in simplexFace (hmesh.interiorPartner p.1).1 (hmesh.interiorPartner p.1).2,
              ε * ⟪cellP1Grad u_h hTq,
                simplexOutwardNormal (hmesh.interiorPartner p.1).1
                  (hmesh.interiorPartner p.1).2⟫ * wFun x ∂μHE[d - 1]) =
            ∫ x in simplexFace p.1.1 p.1.2,
              ε * ⟪cellP1Grad u_h hTq, -simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x ∂μHE[d - 1] := by
          rw [hnorm, ← hface]
        rw [hdom_eq]
        have : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace p.1.1 p.1.2)) :=
          ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top p.1.1 p.1.2]⟩
        obtain ⟨M₁, hM₁⟩ := (isCompact_simplexFace p.1.1 p.1.2).exists_bound_of_continuousOn
          (continuous_const.mul hw_c1.continuous).continuousOn
        have hint1 : IntegrableOn (fun x ↦
            ε * ⟪cellP1Grad u_h hTp, simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x)
            (simplexFace p.1.1 p.1.2) μHE[d - 1] :=
          (memLp_top_of_bound ((continuous_const.mul hw_c1.continuous).aestronglyMeasurable) M₁
            ((ae_restrict_iff' (measurableSet_simplexFace p.1.1 p.1.2)).mpr
              (Filter.Eventually.of_forall hM₁))).integrable le_top
        obtain ⟨M₂, hM₂⟩ := (isCompact_simplexFace p.1.1 p.1.2).exists_bound_of_continuousOn
          (continuous_const.mul hw_c1.continuous).continuousOn
        have hint2 : IntegrableOn (fun x ↦
            ε * ⟪cellP1Grad u_h hTq, -simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x)
            (simplexFace p.1.1 p.1.2) μHE[d - 1] :=
          (memLp_top_of_bound ((continuous_const.mul hw_c1.continuous).aestronglyMeasurable) M₂
            ((ae_restrict_iff' (measurableSet_simplexFace p.1.1 p.1.2)).mpr
              (Filter.Eventually.of_forall hM₂))).integrable le_top
        rw [← integral_add hint1 hint2]
        refine setIntegral_congr_fun (measurableSet_simplexFace p.1.1 p.1.2) fun x _ ↦ ?_
        rw [inner_neg_right]; ring
      linarith
    rw [hD0, zero_add, hN_eq, hint_pair]; ring
  have hfacet_int_eq :
      (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
        ∫ x in simplexFace p.1 p.2, facetResidual ε g hmesh Γ_D Γ_N u_h p x * wFun x ∂μHE[d - 1]) =
      -((1 / 2 : ℝ) * (∑ p ∈ (interiorMeshFacets Ω mesh).attach,
        ∫ x in simplexFace p.1.1 p.1.2,
          ε * (⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp p.2).1,
              simplexOutwardNormal p.1.1 p.1.2⟫ -
            ⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec p.2).1).1,
              simplexOutwardNormal p.1.1 p.1.2⟫) * wFun x ∂μHE[d - 1])) := by
    rw [← Finset.sum_attach (interiorMeshFacets Ω mesh), ← mul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← integral_neg]
    refine setIntegral_congr_fun (measurableSet_simplexFace p.1.1 p.1.2) fun x _ ↦ ?_
    rw [facetResidual_of_mem_interior ε g hmesh Γ_D Γ_N u_h p.2 x]; ring
  have hfacet_neu_eq :
      neumannBoundaryPairing g Γ_N wFun -
        (∑ p ∈ Γ_N.attach, ∫ x in simplexFace p.1.1 p.1.2,
          ε * ⟪cellP1Grad u_h
              (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann p.2)).1,
            simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x ∂μHE[d - 1]) =
      ∑ p ∈ Γ_N,
        ∫ x in simplexFace p.1 p.2,
          facetResidual ε g hmesh Γ_D Γ_N u_h p x * wFun x ∂μHE[d - 1] := by
    rw [neumannBoundaryPairing_def, ← Finset.sum_attach Γ_N, ← Finset.sum_attach Γ_N,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace p.1.1 p.1.2)) :=
      ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top p.1.1 p.1.2]⟩
    obtain ⟨M₁, hM₁⟩ := (isCompact_simplexFace p.1.1 p.1.2).exists_bound_of_continuousOn
      (hg.mul hw_c1.continuous).continuousOn
    have hi1 : IntegrableOn (fun x ↦ g x * wFun x) (simplexFace p.1.1 p.1.2) μHE[d - 1] :=
      (memLp_top_of_bound ((hg.mul hw_c1.continuous).aestronglyMeasurable) M₁
        ((ae_restrict_iff' (measurableSet_simplexFace p.1.1 p.1.2)).mpr
          (Filter.Eventually.of_forall hM₁))).integrable le_top
    obtain ⟨M₂, hM₂⟩ := (isCompact_simplexFace p.1.1 p.1.2).exists_bound_of_continuousOn
      (continuous_const.mul hw_c1.continuous).continuousOn
    have hi2 : IntegrableOn (fun x ↦
        ε * ⟪cellP1Grad u_h (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann p.2)).1,
          simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x) (simplexFace p.1.1 p.1.2) μHE[d - 1] :=
      (memLp_top_of_bound ((continuous_const.mul hw_c1.continuous).aestronglyMeasurable) M₂
        ((ae_restrict_iff' (measurableSet_simplexFace p.1.1 p.1.2)).mpr
          (Filter.Eventually.of_forall hM₂))).integrable le_top
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun (measurableSet_simplexFace p.1.1 p.1.2) fun x _ ↦ ?_
    rw [facetResidual_of_mem_neumann ε g hmesh hpart u_h p.2 x]; ring
  rw [domainPairing_def, cdrBilinearForm_def]
  change (∫ x in Ω, f x * wFun x) + neumannBoundaryPairing g Γ_N wFun -
    (ε * (∫ x in Ω, ⟪TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h) x,
        TauCeti.W1p.gradient w x⟫) +
      (∫ x in Ω, ⟪b x, TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h) x⟫ *
        TauCeti.W1p.value w x) +
      ∫ x in Ω, c x * TauCeti.W1p.value (scalarFEToW1p hmesh u_h) x *
        TauCeti.W1p.value w x) = _
  rw [integral_congr_ae ha_ae1, integral_congr_ae ha_ae2, integral_congr_ae ha_ae3]
  linarith

/-- **Piecewise-`C^1` elementwise Gauss–Green residual decomposition** (`eq:as_norm_calc_2`,
`afc_apost.tex:14-27`): for any `u_h ∈ V_{h,1}` and any `w ∈ W^{1,2}(Ω)` represented by a continuous
function `wFun ∈ C^0(\overline{Ω})` vanishing on `Γ_D` that agrees on each simplex `T ∈ mesh` with
a `C^1` function `wCell hT`,
`⟨f, w⟩ + ⟨g, w⟩_{Γ_N} - a(u_h, w) = ∑_K (R_K(u_h), w)_K + ∑_F ⟨R_F(u_h), w⟩_F`. -/
theorem residual_representation_piecewise_c1_eq
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {ε : ℝ} {b : Euc[d] → Euc[d]} {c f g : Euc[d] → ℝ}
    (hb : Continuous b) (hc : Continuous c) (hf : Continuous f) (hg : Continuous g)
    (u_h : ConformingScalarFE hmesh 1)
    {w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} {wFun : Euc[d] → ℝ}
    (hw_cont : ContinuousOn wFun (closure Ω))
    (hw_val : (TauCeti.W1p.value w : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] wFun)
    (hw_dir : ∀ p ∈ Γ_D, ∀ x ∈ simplexFace p.1 p.2, wFun x = 0)
    (wCell : ∀ {T : MeshSimplex[d]}, T ∈ mesh → Euc[d] → ℝ)
    (hwCell_c1 : ∀ {T} (hT : T ∈ mesh), ContDiff ℝ 1 (wCell hT))
    (hwCell_eq : ∀ {T} (hT : T ∈ mesh), EqOn wFun (wCell hT) T.closedInterior)
    (hwCell_grad : ∀ {T} (hT : T ∈ mesh),
      (TauCeti.W1p.gradient w : Euc[d] → Euc[d]) =ᵐ[volume.restrict T.closedInterior]
        gradient (wCell hT)) :
    domainPairing f Ω wFun + neumannBoundaryPairing g Γ_N wFun -
        cdrBilinearForm ε b c (scalarFEToW1p hmesh u_h) w =
      (∑ T ∈ mesh.attach,
        ∫ x in T.1.closedInterior, cellResidual ε b c f u_h T.2 x * wFun x) +
        (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
          ∫ x in simplexFace p.1 p.2,
            facetResidual ε g hmesh Γ_D Γ_N u_h p x * wFun x ∂μHE[d - 1]) +
        (∑ p ∈ Γ_N,
          ∫ x in simplexFace p.1 p.2,
            facetResidual ε g hmesh Γ_D Γ_N u_h p x * wFun x ∂μHE[d - 1]) := by
  have hu_grad_ae := gradient_scalarFEToW1p_ae hmesh u_h
  have hu_val_ae := value_scalarFEToW1p_ae hmesh u_h
  have ha_ae2 : (fun x ↦ ⟪b x, TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h) x⟫ *
      TauCeti.W1p.value w x) =ᵐ[volume.restrict Ω]
      fun x ↦ ⟪b x, u_h.grad x⟫ * wFun x := by
    filter_upwards [hu_grad_ae, hw_val] with x h1 h2; rw [h1, h2]
  have ha_ae3 : (fun x ↦ c x * TauCeti.W1p.value (scalarFEToW1p hmesh u_h) x *
      TauCeti.W1p.value w x) =ᵐ[volume.restrict Ω]
      fun x ↦ c x * u_h x * wFun x := by
    filter_upwards [hu_val_ae, hw_val] with x h1 h2; rw [h1, h2]
  have hint_f : IntegrableOn (fun x ↦ f x * wFun x) Ω volume :=
    ((hf.continuousOn.mul hw_cont).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hint_conv : IntegrableOn (fun x ↦ ⟪b x, u_h.grad x⟫ * wFun x) Ω volume :=
    (integrableOn_cdr_conv hmesh.isBounded hb.continuousOn
      (scalarFEToW1p hmesh u_h) w).congr_fun_ae ha_ae2
  have hint_reac : IntegrableOn (fun x ↦ c x * u_h x * wFun x) Ω volume :=
    (((hc.continuousOn.mul u_h.continuousOn_closure).mul hw_cont).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hint_diff : IntegrableOn
      (fun x ↦ ⟪TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h) x,
        TauCeti.W1p.gradient w x⟫) Ω volume :=
    integrableOn_cdr_grad (scalarFEToW1p hmesh u_h) w
  have hcell_grad_ae : ∀ {T : MeshSimplex[d]} (hT : T ∈ mesh),
      u_h.grad =ᵐ[volume.restrict T.closedInterior] fun _ ↦ cellP1Grad u_h hT := by
    intro T hT
    have h1 := hmesh.piecewiseGrad_ae_eq_on_closedInterior hT (ConformingFE.toSubmoduleLM u_h)
    filter_upwards [h1] with x hx
    change piecewiseGrad (ConformingFE.toSubmoduleLM u_h) x = cellP1Grad u_h hT
    rw [hx, cellP1Grad_def]
    exact gradient_poly1_eq_const _ x (T.points 0)
  have hcell_res :
      (∫ x in Ω, f x * wFun x) - (∫ x in Ω, ⟪b x, u_h.grad x⟫ * wFun x) -
        (∫ x in Ω, c x * u_h x * wFun x) =
      ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, cellResidual ε b c f u_h T.2 x * wFun x := by
    have hs1 : (∑ T ∈ mesh, ∫ x in T.closedInterior, f x * wFun x) =
        ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, f x * wFun x :=
      (Finset.sum_attach _ _).symm
    have hs2 : (∑ T ∈ mesh, ∫ x in T.closedInterior, ⟪b x, u_h.grad x⟫ * wFun x) =
        ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ⟪b x, u_h.grad x⟫ * wFun x :=
      (Finset.sum_attach _ _).symm
    have hs3 : (∑ T ∈ mesh, ∫ x in T.closedInterior, c x * u_h x * wFun x) =
        ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, c x * u_h x * wFun x :=
      (Finset.sum_attach _ _).symm
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_f,
      hmesh.setIntegral_eq_sum_closedInterior hint_conv,
      hmesh.setIntegral_eq_sum_closedInterior hint_reac,
      hs1, hs2, hs3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hc_ae : (fun x ↦ ⟪b x, u_h.grad x⟫ * wFun x) =ᵐ[volume.restrict T.1.closedInterior]
        fun x ↦ ⟪b x, cellP1Grad u_h T.2⟫ * wFun x := by
      filter_upwards [hcell_grad_ae T.2] with x hx; rw [hx]
    have hif : IntegrableOn (fun x ↦ f x * wFun x) T.1.closedInterior volume :=
      ((hf.continuousOn.mul hw_cont).mono
        (hmesh.closedInterior_subset_closure T.2)).integrableOn_compact
        (isCompact_closedInterior T.1)
    have hic : IntegrableOn (fun x ↦ ⟪b x, cellP1Grad u_h T.2⟫ * wFun x)
        T.1.closedInterior volume :=
      (((hb.inner continuous_const).continuousOn.mul hw_cont).mono
        (hmesh.closedInterior_subset_closure T.2)).integrableOn_compact
        (isCompact_closedInterior T.1)
    have hir : IntegrableOn (fun x ↦ c x * u_h x * wFun x) T.1.closedInterior volume :=
      ((((hc.continuousOn.mul u_h.continuousOn_closure).mul hw_cont).mono
        (hmesh.closedInterior_subset_closure T.2))).integrableOn_compact
        (isCompact_closedInterior T.1)
    have hif_sub : IntegrableOn (fun x ↦ f x * wFun x - ⟪b x, cellP1Grad u_h T.2⟫ * wFun x)
        T.1.closedInterior volume := hif.sub hic
    rw [integral_congr_ae hc_ae, ← integral_sub hif hic, ← integral_sub hif_sub hir]
    refine setIntegral_congr_fun (isClosed_closedInterior T.1).measurableSet fun x _ ↦ ?_
    rw [cellResidual_def]; ring
  have hdiff_facets :
      ε * (∫ x in Ω, ⟪TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h) x,
        TauCeti.W1p.gradient w x⟫) =
        (1 / 2 : ℝ) * (∑ p ∈ (interiorMeshFacets Ω mesh).attach,
          ∫ x in simplexFace p.1.1 p.1.2,
            ε * (⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp p.2).1,
                simplexOutwardNormal p.1.1 p.1.2⟫ -
              ⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec p.2).1).1,
                simplexOutwardNormal p.1.1 p.1.2⟫) * wFun x ∂μHE[d - 1]) +
        ∑ p ∈ Γ_N.attach,
          ∫ x in simplexFace p.1.1 p.1.2,
            ε * ⟪cellP1Grad u_h (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann p.2)).1,
              simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x ∂μHE[d - 1] := by
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_diff, ← Finset.sum_attach, Finset.mul_sum]
    have hcell_ibp : ∀ T : {S // S ∈ mesh},
        ε * ∫ x in T.1.closedInterior,
          ⟪TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h) x,
            TauCeti.W1p.gradient w x⟫ =
          ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
            ε * ⟪cellP1Grad u_h T.2, simplexOutwardNormal T.1 i⟫ * wFun x ∂μHE[d - 1] := by
      intro T
      have hu_cell : (TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h) : Euc[d] → Euc[d])
          =ᵐ[volume.restrict T.1.closedInterior] fun _ ↦ cellP1Grad u_h T.2 := by
        rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1)]
        have hsub := Measure.restrict_mono_set (μ := volume) (hmesh.interior_subset T.2)
        have h1 := ae_mono hsub hu_grad_ae
        have h2 := ae_mono (Measure.restrict_mono_set (μ := volume) interior_subset)
          (hcell_grad_ae T.2)
        filter_upwards [h1, h2] with x hx1 hx2
        rw [hx1, hx2]
      have hae : (fun x ↦ ⟪TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h) x,
          TauCeti.W1p.gradient w x⟫) =ᵐ[volume.restrict T.1.closedInterior]
          fun x ↦ LinearMap.trace ℝ Euc[d]
            (fderiv ℝ (fun y ↦ wCell T.2 y • cellP1Grad u_h T.2) x : Euc[d] →ₗ[ℝ] Euc[d]) := by
        filter_upwards [hu_cell, hwCell_grad T.2] with x hxu hxv
        rw [hxu, hxv, trace_fderiv_smul_const (hwCell_c1 T.2)]
      have hΨ_c1 : ContDiff ℝ 1 (fun y ↦ wCell T.2 y • cellP1Grad u_h T.2) :=
        (hwCell_c1 T.2).smul contDiff_const
      rw [integral_congr_ae hae, setIntegral_simplex_closedInterior_trace_fderiv T.1 hΨ_c1,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_simplexFace T.1 i) fun x hx ↦ ?_
      rw [real_inner_smul_left, hwCell_eq T.2 hx.1]; ring
    simp_rw [hcell_ibp]
    let φ : MeshSimplex[d] × Fin (d + 1) → ℝ := fun p ↦
      @dite ℝ (p.1 ∈ mesh) (Classical.dec _)
        (fun hT ↦ ∫ x in simplexFace p.1 p.2,
          ε * ⟪cellP1Grad u_h hT, simplexOutwardNormal p.1 p.2⟫ * wFun x ∂μHE[d - 1])
        (fun _ ↦ 0)
    have hattach_eq :
        (∑ T ∈ mesh.attach, ∑ i : Fin (d + 1),
          ∫ x in simplexFace T.1 i,
            ε * ⟪cellP1Grad u_h T.2, simplexOutwardNormal T.1 i⟫ * wFun x ∂μHE[d - 1]) =
        ∑ T ∈ mesh, ∑ i : Fin (d + 1), φ (T, i) := by
      rw [← Finset.sum_attach mesh]
      refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp [φ, dite_eq_left T.2]
    rw [hattach_eq, sum_mesh_facets_eq_boundary_add_interior Ω mesh φ,
      hpart.sum_boundary_eq_dirichlet_add_neumann]
    have hD0 : ∑ p ∈ Γ_D, φ p = 0 := Finset.sum_eq_zero fun p hp ↦ by
      have hT : p.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hp)).1
      simp only [φ, dite_eq_left hT]
      rw [setIntegral_congr_fun (measurableSet_simplexFace p.1 p.2) (g := 0) fun x hx ↦ by
        simp [hw_dir p hp x hx]]
      simp
    have hN_eq : ∑ p ∈ Γ_N, φ p =
        ∑ p ∈ Γ_N.attach, ∫ x in simplexFace p.1.1 p.1.2,
          ε * ⟪cellP1Grad u_h (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann p.2)).1,
            simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x ∂μHE[d - 1] := by
      rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hT : p.1.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann p.2)).1
      simp only [φ, dite_eq_left hT]
    have hint_pair : ∑ p ∈ interiorMeshFacets Ω mesh, φ p =
        (1 / 2 : ℝ) * ∑ p ∈ (interiorMeshFacets Ω mesh).attach,
          ∫ x in simplexFace p.1.1 p.1.2,
            ε * (⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp p.2).1,
                simplexOutwardNormal p.1.1 p.1.2⟫ -
              ⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec p.2).1).1,
                simplexOutwardNormal p.1.1 p.1.2⟫) * wFun x ∂μHE[d - 1] := by
      have hbij : ∑ p ∈ interiorMeshFacets Ω mesh, φ (hmesh.interiorPartner p) =
          ∑ p ∈ interiorMeshFacets Ω mesh, φ p :=
        Finset.sum_nbij hmesh.interiorPartner (fun _ hp ↦ (hmesh.interiorPartner_spec hp).1)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have := congrArg hmesh.interiorPartner heq
            rwa [hmesh.interiorPartner_interiorPartner hp₁,
              hmesh.interiorPartner_interiorPartner hp₂] at this)
          (fun q hq ↦ ⟨hmesh.interiorPartner q, (hmesh.interiorPartner_spec hq).1,
            hmesh.interiorPartner_interiorPartner hq⟩) fun _ _ ↦ rfl
      have h2 : 2 * ∑ p ∈ interiorMeshFacets Ω mesh, φ p =
          ∑ p ∈ interiorMeshFacets Ω mesh, (φ p + φ (hmesh.interiorPartner p)) := by
        rw [Finset.sum_add_distrib, hbij]; ring
      have hterm : ∑ p ∈ interiorMeshFacets Ω mesh, (φ p + φ (hmesh.interiorPartner p)) =
          ∑ p ∈ (interiorMeshFacets Ω mesh).attach,
            ∫ x in simplexFace p.1.1 p.1.2,
              ε * (⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp p.2).1,
                  simplexOutwardNormal p.1.1 p.1.2⟫ -
                ⟪cellP1Grad u_h
                    (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec p.2).1).1,
                  simplexOutwardNormal p.1.1 p.1.2⟫) * wFun x ∂μHE[d - 1] := by
        rw [← Finset.sum_attach]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        obtain ⟨hq, hface, hnorm⟩ := hmesh.interiorPartner_spec p.2
        have hTp : p.1.1 ∈ mesh := (mem_interiorMeshFacets_iff.mp p.2).1
        have hTq : (hmesh.interiorPartner p.1).1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hq).1
        simp only [φ, dite_eq_left hTp, dite_eq_left hTq]
        have hdom_eq :
            (∫ x in simplexFace (hmesh.interiorPartner p.1).1 (hmesh.interiorPartner p.1).2,
              ε * ⟪cellP1Grad u_h hTq,
                simplexOutwardNormal (hmesh.interiorPartner p.1).1
                  (hmesh.interiorPartner p.1).2⟫ * wFun x ∂μHE[d - 1]) =
            ∫ x in simplexFace p.1.1 p.1.2,
              ε * ⟪cellP1Grad u_h hTq, -simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x ∂μHE[d - 1] := by
          rw [hnorm, ← hface]
        rw [hdom_eq]
        have : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace p.1.1 p.1.2)) :=
          ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top p.1.1 p.1.2]⟩
        have hsub_cl : simplexFace p.1.1 p.1.2 ⊆ closure Ω :=
          inter_subset_left.trans (hmesh.closedInterior_subset_closure hTp)
        have hc1 : ContinuousOn (fun x ↦
            ε * ⟪cellP1Grad u_h hTp, simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x)
            (simplexFace p.1.1 p.1.2) :=
          continuousOn_const.mul (hw_cont.mono hsub_cl)
        obtain ⟨M₁, hM₁⟩ := (isCompact_simplexFace p.1.1 p.1.2).exists_bound_of_continuousOn hc1
        have hint1 : IntegrableOn (fun x ↦
            ε * ⟪cellP1Grad u_h hTp, simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x)
            (simplexFace p.1.1 p.1.2) μHE[d - 1] :=
          (memLp_top_of_bound (hc1.aestronglyMeasurable_of_subset_isCompact
              (isCompact_simplexFace p.1.1 p.1.2)
              (measurableSet_simplexFace p.1.1 p.1.2) Subset.rfl) M₁
            ((ae_restrict_iff' (measurableSet_simplexFace p.1.1 p.1.2)).mpr
              (Filter.Eventually.of_forall hM₁))).integrable le_top
        have hc2 : ContinuousOn (fun x ↦
            ε * ⟪cellP1Grad u_h hTq, -simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x)
            (simplexFace p.1.1 p.1.2) :=
          continuousOn_const.mul (hw_cont.mono hsub_cl)
        obtain ⟨M₂, hM₂⟩ := (isCompact_simplexFace p.1.1 p.1.2).exists_bound_of_continuousOn hc2
        have hint2 : IntegrableOn (fun x ↦
            ε * ⟪cellP1Grad u_h hTq, -simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x)
            (simplexFace p.1.1 p.1.2) μHE[d - 1] :=
          (memLp_top_of_bound (hc2.aestronglyMeasurable_of_subset_isCompact
              (isCompact_simplexFace p.1.1 p.1.2)
              (measurableSet_simplexFace p.1.1 p.1.2) Subset.rfl) M₂
            ((ae_restrict_iff' (measurableSet_simplexFace p.1.1 p.1.2)).mpr
              (Filter.Eventually.of_forall hM₂))).integrable le_top
        rw [← integral_add hint1 hint2]
        refine setIntegral_congr_fun (measurableSet_simplexFace p.1.1 p.1.2) fun x _ ↦ ?_
        rw [inner_neg_right]; ring
      linarith
    rw [hD0, zero_add, hN_eq, hint_pair]; ring
  have hfacet_int_eq :
      (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
        ∫ x in simplexFace p.1 p.2, facetResidual ε g hmesh Γ_D Γ_N u_h p x * wFun x ∂μHE[d - 1]) =
      -((1 / 2 : ℝ) * (∑ p ∈ (interiorMeshFacets Ω mesh).attach,
        ∫ x in simplexFace p.1.1 p.1.2,
          ε * (⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp p.2).1,
              simplexOutwardNormal p.1.1 p.1.2⟫ -
            ⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec p.2).1).1,
              simplexOutwardNormal p.1.1 p.1.2⟫) * wFun x ∂μHE[d - 1])) := by
    rw [← Finset.sum_attach (interiorMeshFacets Ω mesh), ← mul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← integral_neg]
    refine setIntegral_congr_fun (measurableSet_simplexFace p.1.1 p.1.2) fun x _ ↦ ?_
    rw [facetResidual_of_mem_interior ε g hmesh Γ_D Γ_N u_h p.2 x]; ring
  have hfacet_neu_eq :
      neumannBoundaryPairing g Γ_N wFun -
        (∑ p ∈ Γ_N.attach, ∫ x in simplexFace p.1.1 p.1.2,
          ε * ⟪cellP1Grad u_h
              (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann p.2)).1,
            simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x ∂μHE[d - 1]) =
      ∑ p ∈ Γ_N,
        ∫ x in simplexFace p.1 p.2,
          facetResidual ε g hmesh Γ_D Γ_N u_h p x * wFun x ∂μHE[d - 1] := by
    rw [neumannBoundaryPairing_def, ← Finset.sum_attach Γ_N, ← Finset.sum_attach Γ_N,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace p.1.1 p.1.2)) :=
      ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top p.1.1 p.1.2]⟩
    have hTp := (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann p.2)).1
    have hsub_cl : simplexFace p.1.1 p.1.2 ⊆ closure Ω :=
      inter_subset_left.trans (hmesh.closedInterior_subset_closure hTp)
    have hc1 : ContinuousOn (fun x ↦ g x * wFun x) (simplexFace p.1.1 p.1.2) :=
      (hg.continuousOn.mono hsub_cl).mul (hw_cont.mono hsub_cl)
    obtain ⟨M₁, hM₁⟩ := (isCompact_simplexFace p.1.1 p.1.2).exists_bound_of_continuousOn hc1
    have hi1 : IntegrableOn (fun x ↦ g x * wFun x) (simplexFace p.1.1 p.1.2) μHE[d - 1] :=
      (memLp_top_of_bound (hc1.aestronglyMeasurable_of_subset_isCompact
          (isCompact_simplexFace p.1.1 p.1.2)
          (measurableSet_simplexFace p.1.1 p.1.2) Subset.rfl) M₁
        ((ae_restrict_iff' (measurableSet_simplexFace p.1.1 p.1.2)).mpr
          (Filter.Eventually.of_forall hM₁))).integrable le_top
    have hc2 : ContinuousOn (fun x ↦
        ε * ⟪cellP1Grad u_h hTp, simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x)
        (simplexFace p.1.1 p.1.2) :=
      continuousOn_const.mul (hw_cont.mono hsub_cl)
    obtain ⟨M₂, hM₂⟩ := (isCompact_simplexFace p.1.1 p.1.2).exists_bound_of_continuousOn hc2
    have hi2 : IntegrableOn (fun x ↦
        ε * ⟪cellP1Grad u_h hTp, simplexOutwardNormal p.1.1 p.1.2⟫ * wFun x)
        (simplexFace p.1.1 p.1.2) μHE[d - 1] :=
      (memLp_top_of_bound (hc2.aestronglyMeasurable_of_subset_isCompact
          (isCompact_simplexFace p.1.1 p.1.2)
          (measurableSet_simplexFace p.1.1 p.1.2) Subset.rfl) M₂
        ((ae_restrict_iff' (measurableSet_simplexFace p.1.1 p.1.2)).mpr
          (Filter.Eventually.of_forall hM₂))).integrable le_top
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun (measurableSet_simplexFace p.1.1 p.1.2) fun x _ ↦ ?_
    rw [facetResidual_of_mem_neumann ε g hmesh hpart u_h p.2 x]; ring
  rw [domainPairing_def, cdrBilinearForm_def]
  change (∫ x in Ω, f x * wFun x) + neumannBoundaryPairing g Γ_N wFun -
    (ε * (∫ x in Ω, ⟪TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h) x,
        TauCeti.W1p.gradient w x⟫) +
      (∫ x in Ω, ⟪b x, TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h) x⟫ *
        TauCeti.W1p.value w x) +
      ∫ x in Ω, c x * TauCeti.W1p.value (scalarFEToW1p hmesh u_h) x *
        TauCeti.W1p.value w x) = _
  rw [integral_congr_ae ha_ae2, integral_congr_ae ha_ae3]
  linarith

/-- **Elementwise Gauss–Green residual decomposition for conforming `P_1` test functions**
(`eq:as_norm_calc_2`, `afc_apost.tex:14-27`): specialization of the residual representation to
`v_h ∈ V_{h,1}` vanishing on `Γ_D`. -/
theorem residual_representation_eq_fe {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {ε : ℝ} {b : Euc[d] → Euc[d]} {c f g : Euc[d] → ℝ}
    (hb : Continuous b) (hc : Continuous c) (hf : Continuous f) (hg : Continuous g)
    (u_h : ConformingScalarFE hmesh 1)
    {v_h : ConformingScalarFE hmesh 1}
    (hv_dir : v_h ∈ zeroOnFacetsScalarSubmodule hmesh 1 Γ_D) :
    domainPairing f Ω (v_h : Euc[d] → ℝ) + neumannBoundaryPairing g Γ_N (v_h : Euc[d] → ℝ) -
        cdrBilinearForm ε b c (scalarFEToW1p hmesh u_h) (scalarFEToW1p hmesh v_h) =
      (∑ T ∈ mesh.attach,
        ∫ x in T.1.closedInterior, cellResidual ε b c f u_h T.2 x * (v_h : Euc[d] → ℝ) x) +
        (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
          ∫ x in simplexFace p.1 p.2,
            facetResidual ε g hmesh Γ_D Γ_N u_h p x * (v_h : Euc[d] → ℝ) x ∂μHE[d - 1]) +
        (∑ p ∈ Γ_N,
          ∫ x in simplexFace p.1 p.2,
            facetResidual ε g hmesh Γ_D Γ_N u_h p x * (v_h : Euc[d] → ℝ) x ∂μHE[d - 1]) :=
  residual_representation_piecewise_c1_eq hmesh hpart hb hc hf hg u_h
    v_h.continuousOn_closure
    (value_scalarFEToW1p_ae hmesh v_h)
    (fun p hp x hx ↦ mem_zeroOnFacetsScalarSubmodule_iff.mp hv_dir p hp x hx)
    (fun hT ↦ (localPolyRep hT (ConformingFE.toSubmoduleLM v_h) : Module.polyFunSubmodule Euc[d] 1))
    (fun hT ↦ (analyticOnNhd_of_mem_polyFunSubmodule
      (localPolyRep hT (ConformingFE.toSubmoduleLM v_h)).2).contDiff.of_le (m := 1) le_top)
    (fun hT ↦ eqOn_localPolyRep hT (ConformingFE.toSubmoduleLM v_h))
    (fun hT ↦ by
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior _)]
      have h1 := ae_mono (Measure.restrict_mono_set (μ := volume) (hmesh.interior_subset hT))
        (gradient_scalarFEToW1p_ae hmesh v_h)
      have h2 : ConformingFE.grad v_h
          =ᵐ[volume.restrict (interior _)]
          gradient (localPolyRep hT (ConformingFE.toSubmoduleLM v_h) : Euc[d] → ℝ) :=
        (ae_restrict_iff' isOpen_interior.measurableSet).mpr
          (.of_forall fun _ hx ↦ hmesh.piecewiseGrad_eq_of_mem_interior hT _ hx)
      exact Filter.EventuallyEq.trans h1 h2)

/-- **Elementwise Gauss–Green residual decomposition for discretization errors `u - u_h`**
(`eq:as_norm_calc_2`, `afc_apost.tex:14-27`), valid for any `uCont ∈ C^1(\overline{Ω})` and
piecewise-affine `u_h ∈ V_{h,1}` with `(uCont - u_h)|_{Γ_D} = 0`. -/
theorem residual_representation_error_eq
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {ε : ℝ} {b : Euc[d] → Euc[d]} {c f g : Euc[d] → ℝ}
    (hb : Continuous b) (hc : Continuous c) (hf : Continuous f) (hg : Continuous g)
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (uCont : Euc[d] → ℝ)
    (u_h : ConformingScalarFE hmesh 1)
    (hu_c1 : ContDiff ℝ 1 uCont)
    (hu_val : (TauCeti.W1p.value u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] uCont)
    (hu_grad : (TauCeti.W1p.gradient u : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω] gradient uCont)
    (herr_dir : ∀ p ∈ Γ_D, ∀ y ∈ simplexFace p.1 p.2,
      (uCont - (u_h : Euc[d] → ℝ)) y = 0) :
    domainPairing f Ω (uCont - (u_h : Euc[d] → ℝ)) +
        neumannBoundaryPairing g Γ_N (uCont - (u_h : Euc[d] → ℝ)) -
        cdrBilinearForm ε b c (scalarFEToW1p hmesh u_h) (u - scalarFEToW1p hmesh u_h) =
      (∑ T ∈ mesh.attach,
        ∫ x in T.1.closedInterior,
          cellResidual ε b c f u_h T.2 x * (uCont - (u_h : Euc[d] → ℝ)) x) +
        (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
          ∫ x in simplexFace p.1 p.2,
            facetResidual ε g hmesh Γ_D Γ_N u_h p x * (uCont - (u_h : Euc[d] → ℝ)) x ∂μHE[d - 1]) +
        (∑ p ∈ Γ_N,
          ∫ x in simplexFace p.1 p.2,
            facetResidual ε g hmesh Γ_D Γ_N u_h p x *
              (uCont - (u_h : Euc[d] → ℝ)) x ∂μHE[d - 1]) := by
  refine residual_representation_piecewise_c1_eq hmesh hpart hb hc hf hg u_h
    (hu_c1.continuous.continuousOn.sub u_h.continuousOn_closure) ?_ herr_dir
    (fun hT y ↦ uCont y - ((localPolyRep hT (ConformingFE.toSubmoduleLM u_h) :
      Module.polyFunSubmodule Euc[d] 1) : Euc[d] → ℝ) y)
    (fun hT ↦ hu_c1.sub ((analyticOnNhd_of_mem_polyFunSubmodule
      (localPolyRep hT (ConformingFE.toSubmoduleLM u_h)).2).contDiff.of_le (m := 1) le_top))
    (fun hT y hy ↦ by
      simp only [Pi.sub_apply]
      exact congrArg (uCont y - ·) (eqOn_localPolyRep hT (ConformingFE.toSubmoduleLM u_h) hy))
    (fun hT ↦ ?_)
  · filter_upwards [TauCeti.W1p.value_sub_ae u (scalarFEToW1p hmesh u_h),
      hu_val, value_scalarFEToW1p_ae hmesh u_h] with y h1 h2 h3
    simp only [Pi.sub_apply, h1, h2, h3]
  · rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior _)]
    have hsub := Measure.restrict_mono_set (μ := volume) (hmesh.interior_subset hT)
    have h1 := ae_mono hsub
      (TauCeti.W1p.gradient_sub u (scalarFEToW1p hmesh u_h) ▸
        Lp.coeFn_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient (scalarFEToW1p hmesh u_h)))
    have h2 := ae_mono hsub hu_grad
    have h3 := ae_mono hsub (gradient_scalarFEToW1p_ae hmesh u_h)
    have h4 : ConformingFE.grad u_h
        =ᵐ[volume.restrict (interior _)]
        gradient (localPolyRep hT (ConformingFE.toSubmoduleLM u_h) : Euc[d] → ℝ) :=
      (ae_restrict_iff' isOpen_interior.measurableSet).mpr
        (.of_forall fun _ hx ↦ hmesh.piecewiseGrad_eq_of_mem_interior hT _ hx)
    filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
    rw [hy1, Pi.sub_apply, hy2, hy3, hy4]
    let pPoly : Euc[d] → ℝ :=
      (localPolyRep hT (ConformingFE.toSubmoduleLM u_h) : Module.polyFunSubmodule Euc[d] 1)
    have hu_diff : DifferentiableAt ℝ uCont y := (hu_c1.differentiable one_ne_zero) y
    have hp_diff : DifferentiableAt ℝ pPoly y :=
      ((analyticOnNhd_of_mem_polyFunSubmodule
        (localPolyRep hT (ConformingFE.toSubmoduleLM u_h)).2).contDiff.of_le
        (m := 1) le_top |>.differentiable one_ne_zero) y
    apply ext_inner_right ℝ; intro v
    rw [inner_sub_left, inner_gradient_left, inner_gradient_left, inner_gradient_left]
    change fderiv ℝ uCont y v - fderiv ℝ pPoly y v = fderiv ℝ (uCont - pPoly) y v
    rw [(hu_diff.hasFDerivAt.sub hp_diff.hasFDerivAt).fderiv, sub_apply]

end ResidualDecomposition

/-! ### 3. Stabilization Cancellation (Eq. 8) and Edge-Tangential Identity (Eq. 9) -/

section StabilizationIdentities

variable {d N : ℕ}

/-- **Stabilization term cancellation** (`eq:d_h_est`, `afc_apost.tex:39-42`):
`b_h(u_h; u - u_h, u - u_h - I_h(u - u_h)) + b_h(u_h; u, I_h(u - u_h)) =
 b_h(u_h; u - u_h, u - u_h) + b_h(u_h; u_h, I_h(u - u_h))`. -/
theorem stab_error_cancellation_eq (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d]) (uCont uhCont IhErrCont : Euc[d] → ℝ) :
    asStabForm A limiter x uhCont (uCont - uhCont) (uCont - uhCont - IhErrCont) +
        asStabForm A limiter x uhCont uCont IhErrCont =
      asStabForm A limiter x uhCont (uCont - uhCont) (uCont - uhCont) +
        asStabForm A limiter x uhCont uhCont IhErrCont := by
  simp only [asStabForm_def, Pi.sub_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Nodal-difference representation of `b_h(u_h; u_h, I_h u - u_h)`** (`eq:b_h_est`, line 48):
`b_h(u_h; u_h, I_h u - u_h) = ∑_{i ≠ j} b_{ij}(u_h) (u_{h,j} - u_{h,i}) (I_h u_i - u_{h,i})`. -/
theorem stab_interp_node_diff_eq (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d]) (uhCont IhuCont : Euc[d] → ℝ) :
    asStabForm A limiter x uhCont uhCont (IhuCont - uhCont) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        asStabCoeff A limiter uhCont i j *
          (uhCont (x j) - uhCont (x i)) * (IhuCont (x i) - uhCont (x i)) := by
  simpa only [Pi.sub_apply] using
    asStabForm_eq_sum_diff A limiter x uhCont uhCont (IhuCont - uhCont)

/-- **Edge-tangential inner product identity** (`eq:b_h_est`, line 49):
when undirected edges `e ∈ edges` with endpoints `(nodeI e, nodeJ e)`, lengths `hE e > 0`,
edge weights `bE e = -b_{nodeI e, nodeJ e}(u_h)`, and edge-tangential inner products
`edgeTangInner e = hE e * (((u_h(x_j) - u_h(x_i)) / hE e) *
  (((I_h u - u_h)(x_j) - (I_h u - u_h)(x_i)) / hE e))`
partition the active off-diagonal node pairs `{i, j}` (`i ≠ j`), we have
`b_h(u_h; u_h, I_h u - u_h) = ∑_{E ∈ E_h} |b_E(u_h)| h_E (∇u_h · t_E, ∇(I_h u - u_h) · t_E)_E`. -/
theorem stab_interp_edge_tangential_eq {E_idx : Type*} (edges : Finset E_idx)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d]) (uhCont IhuCont : Euc[d] → ℝ)
    (nodeI nodeJ : E_idx → Fin N)
    (hE bE edgeTangInner : E_idx → ℝ)
    (hhE_pos : ∀ e ∈ edges, 0 < hE e)
    (hbE_eq : ∀ e ∈ edges, bE e = -asStabCoeff A limiter uhCont (nodeI e) (nodeJ e))
    (htang_eq : ∀ e ∈ edges,
      edgeTangInner e = hE e *
        (((uhCont (x (nodeJ e)) - uhCont (x (nodeI e))) / hE e) *
          (((IhuCont - uhCont) (x (nodeJ e)) - (IhuCont - uhCont) (x (nodeI e))) / hE e)))
    (hpart_edges :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        (-asStabCoeff A limiter uhCont i j) *
          (uhCont (x j) - uhCont (x i)) * ((IhuCont - uhCont) (x j) - (IhuCont - uhCont) (x i))) =
      2 * ∑ e ∈ edges,
        (-asStabCoeff A limiter uhCont (nodeI e) (nodeJ e)) *
          (uhCont (x (nodeJ e)) - uhCont (x (nodeI e))) *
          ((IhuCont - uhCont) (x (nodeJ e)) - (IhuCont - uhCont) (x (nodeI e)))) :
    asStabForm A limiter x uhCont uhCont (IhuCont - uhCont) =
      ∑ e ∈ edges, bE e * hE e * edgeTangInner e := by
  rw [asStabForm_eq_half_sum_diff, hpart_edges]
  have hhalf : (1 / 2 : ℝ) * (2 * ∑ e ∈ edges,
      (-asStabCoeff A limiter uhCont (nodeI e) (nodeJ e)) *
        (uhCont (x (nodeJ e)) - uhCont (x (nodeI e))) *
        ((IhuCont - uhCont) (x (nodeJ e)) - (IhuCont - uhCont) (x (nodeI e)))) =
      ∑ e ∈ edges,
        (-asStabCoeff A limiter uhCont (nodeI e) (nodeJ e)) *
          (uhCont (x (nodeJ e)) - uhCont (x (nodeI e))) *
          ((IhuCont - uhCont) (x (nodeJ e)) - (IhuCont - uhCont) (x (nodeI e))) := by ring
  rw [hhalf]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hne : hE e ≠ 0 := (hhE_pos e he).ne'
  rw [hbE_eq e he, htang_eq e he]
  field_simp [hne]

end StabilizationIdentities

end Papers.arxiv_2404_02804

end
