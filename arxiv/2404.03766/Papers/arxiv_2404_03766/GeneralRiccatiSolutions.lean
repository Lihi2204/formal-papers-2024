module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ala' Alalabi and Kirsten Morris, "Finite-time Linear-Quadratic optimal control of partial
differential-algebraic equations", arXiv:2404.03766 (v1), https://arxiv.org/abs/2404.03766.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2404_03766.NoProjectionRiccati
public import Papers.arxiv_2404_03766.RiccatiUniqueness

/-!
# General Solutions and Range-of-`E` Uniqueness for the Coupled Differential Riccati Equation

This module formalizes Theorem 4.7 (`\label{differential-equation}`, equations (4.32)–(4.36)) of
Ala' Alalabi and Kirsten Morris,
*Finite-time Linear-Quadratic optimal control of partial differential-algebraic equations*
(`arXiv:2404.03766v1`).

## Main declarations

* `RadialPDAE.QuadraticWeights.IsFullWeakDRE` (equations (4.32a)–(4.32b)): solution predicate for
  the projection-free coupled weak differential Riccati equation on `Z` over `[t₀, t_f]`.
* `RadialPDAE.QuadraticWeights.IsZ2Coupling` (equation (4.33)): algebraic
  coupling condition `Z₂(t) (A₀ - B₀ R⁻¹ B₀† Π̃₀) = Z₁(t) B₁ R⁻¹ B₀† Π̃₀` for the off-diagonal
  block `Z₂(t) : Z₀ →L[ℝ] Z`.
* `RadialPDAE.QuadraticWeights.assembleGeneralSolution` (equation (4.34)): general solution family
  `Z(t) = Π̃₁(t) + Z₂(t) P^{Z₀} + Z₄(t) P^{Z₀}` with `Z₂(t)` taking values in `range P^{Z₁}†` and
  `Z₄(t)` taking values in `range P^{Z₀}†`.
* `RadialPDAE.QuadraticWeights.isFullWeakDRE_iff_decomposition` (Theorem 4.7(1)): full
  characterization of solutions to `IsFullWeakDRE`.
* `RadialPDAE.QuadraticWeights.fullWeakDRE_comp_E_eq` (Theorem 4.7(2)): uniqueness of `Z(t) E`
  (`Z(t) ∘ E = Π̃₁(t) ∘ E` for every `IsFullWeakDRE` solution `Z`).
* `RadialPDAE.QuadraticWeights.optControl_eq_fullWeakDRE_feedback` (Theorem 4.7(2),
  equation (4.35)): feedback optimal control `u^{opt}(t) = -R⁻¹ B† (Π̃₀ + Z(t) E) x^{opt}(t)`.
* `RadialPDAE.QuadraticWeights.cost_optControl_eq_fullWeakDRE` (Theorem 4.7(2), equation (4.36)):
  minimum cost `J(x_i, u^{opt}; t₀, t_f) = ⟨E x_i, Z(t₀) E x_i⟩_Z`.

## Source correspondence

Corresponds to `ex_article.tex` (`arXiv:2404.03766v1`):
* `\label{differential-equation}` (Theorem 4.7, equations (4.32)–(4.36)): `IsFullWeakDRE`,
  `IsZ2Coupling`, `assembleGeneralSolution`, `isFullWeakDRE_iff_decomposition`,
  `fullWeakDRE_comp_E_eq`, `optControl_eq_fullWeakDRE_feedback`,
  `cost_optControl_eq_fullWeakDRE`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2404_03766

namespace RadialPDAE

namespace QuadraticWeights

variable {X Z U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {sys : RadialPDAE X Z U}

/-! ### 1. Coupled Weak DRE Predicate and Off-Diagonal Coupling Equation (4.32)–(4.33) -/

/-- Solution predicate for the **coupled projection-free weak differential Riccati equation**
on `[t₀, t_f]` (Theorem 4.7, equations (4.32a)–(4.32b)). -/
def IsFullWeakDRE (w : QuadraticWeights sys) (Zop : ℝ → Z →L[ℝ] Z) (t0 tf : ℝ) : Prop :=
  t0 < tf ∧
  (∀ z : Z, ContinuousOn (fun t ↦ Zop t z) (Icc t0 tf)) ∧
  (∀ t ∈ Icc t0 tf, IsSelfAdjoint (sys.E.adjoint.comp ((Zop t).comp sys.E))) ∧
  sys.E.adjoint.comp ((Zop tf).comp sys.E) = w.G ∧
  (∀ (xa xb : sys.A.domain) {r : ℝ}, r ∈ Icc t0 tf →
    HasDerivWithinAt (fun t ↦ ⟪sys.E xa, Zop t (sys.E xb)⟫)
      (-⟪sys.E xa, Zop r (sys.A xb)⟫
       - ⟪sys.A xa, Zop r (sys.E xb)⟫
       + ⟪sys.E xa, Zop r (sys.B (w.RInv (sys.B.adjoint (Zop r (sys.E xb)))))⟫
       + ⟪sys.E xa, Zop r (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde xb))))⟫
       - ⟪(xa : X), w.Q (sys.PX1 xb)⟫)
      (Icc t0 tf) r)

theorem isFullWeakDRE_iff (w : QuadraticWeights sys) (Zop : ℝ → Z →L[ℝ] Z) (t0 tf : ℝ) :
    w.IsFullWeakDRE Zop t0 tf ↔
      t0 < tf ∧
      (∀ z : Z, ContinuousOn (fun t ↦ Zop t z) (Icc t0 tf)) ∧
      (∀ t ∈ Icc t0 tf, IsSelfAdjoint (sys.E.adjoint.comp ((Zop t).comp sys.E))) ∧
      sys.E.adjoint.comp ((Zop tf).comp sys.E) = w.G ∧
      (∀ (xa xb : sys.A.domain) {r : ℝ}, r ∈ Icc t0 tf →
        HasDerivWithinAt (fun t ↦ ⟪sys.E xa, Zop t (sys.E xb)⟫)
          (-⟪sys.E xa, Zop r (sys.A xb)⟫
           - ⟪sys.A xa, Zop r (sys.E xb)⟫
           + ⟪sys.E xa, Zop r (sys.B (w.RInv (sys.B.adjoint (Zop r (sys.E xb)))))⟫
           + ⟪sys.E xa, Zop r (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde xb))))⟫
           - ⟪(xa : X), w.Q (sys.PX1 xb)⟫)
          (Icc t0 tf) r) := Iff.rfl

/-- Algebraic coupling condition (equation (4.33)) on `[t₀, t_f]` for an
off-diagonal operator family `Z₂ : ℝ → Z₀ →L[ℝ] Z` taking values in `range P^{Z₁}†`:
for every `t ∈ [t₀, t_f]` and `z₀ ∈ Z₀`,
$$Z_2(t) \bigl(z_0 - P^{Z_0} B R^{-1} B^\dagger \tilde{\Pi}_0 A_0^{-1} z_0\bigr)
  = \tilde{\Pi}_1(t) B R^{-1} B^\dagger \tilde{\Pi}_0 A_0^{-1} z_0.$$ -/
def IsZ2Coupling (w : QuadraticWeights sys) (tf : ℝ)
    (Z2 : ℝ → sys.Z0 →L[ℝ] Z) (t0 : ℝ) : Prop :=
  (∀ t ∈ Icc t0 tf, sys.PZ1.adjoint.comp (Z2 t) = Z2 t) ∧
  ∀ t ∈ Icc t0 tf, ∀ z0 : sys.Z0,
    Z2 t (z0 - sys.projZ0 (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde (sys.A0Inv (z0 : Z))))))) =
      w.Pi1Tilde t tf (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde (sys.A0Inv (z0 : Z))))))

/-- Assembled general solution family `Z(t) = Π̃₁(t) + Z₂(t) P^{Z₀} + Z₄(t) P^{Z₀}`
(Theorem 4.7(1), equation (4.34)). -/
def assembleGeneralSolution (w : QuadraticWeights sys) (tf : ℝ)
    (Z2 Z4 : ℝ → sys.Z0 →L[ℝ] Z) (t : ℝ) : Z →L[ℝ] Z :=
  w.Pi1Tilde t tf + (Z2 t).comp sys.projZ0 + (Z4 t).comp sys.projZ0

theorem assembleGeneralSolution_apply (w : QuadraticWeights sys) (tf : ℝ)
    (Z2 Z4 : ℝ → sys.Z0 →L[ℝ] Z) (t : ℝ) (z : Z) :
    w.assembleGeneralSolution tf Z2 Z4 t z =
      w.Pi1Tilde t tf z + Z2 t (sys.projZ0 z) + Z4 t (sys.projZ0 z) := by rfl

/-- On `range E`, any assembled solution `Z(t)` agrees identically with `Π̃₁(t)`. -/
theorem assembleGeneralSolution_comp_E (w : QuadraticWeights sys) (tf : ℝ)
    (Z2 Z4 : ℝ → sys.Z0 →L[ℝ] Z) (t : ℝ) :
    (w.assembleGeneralSolution tf Z2 Z4 t).comp sys.E = (w.Pi1Tilde t tf).comp sys.E := by
  ext x
  have h0 : sys.projZ0 (sys.E x) = 0 := Subtype.ext (sys.PZ0_E_apply x)
  simp [assembleGeneralSolution_apply, h0]

/-- On `Z₁`, any assembled solution `Z(t)` agrees identically with `Π̃₁(t)`. -/
theorem assembleGeneralSolution_comp_PZ1 (w : QuadraticWeights sys) (tf : ℝ)
    (Z2 Z4 : ℝ → sys.Z0 →L[ℝ] Z) (t : ℝ) :
    (w.assembleGeneralSolution tf Z2 Z4 t).comp sys.PZ1 = w.Pi1Tilde t tf := by
  ext z
  have h0 : sys.projZ0 (sys.PZ1 z) = 0 :=
    Subtype.ext (by simp [PZ0_apply, sys.PZ1_apply_PZ1])
  have h1 := DFunLike.congr_fun (w.Pi1Tilde_comp_PZ1 t tf) z
  simp only [ContinuousLinearMap.comp_apply] at h1
  simp [assembleGeneralSolution_apply, h0, h1]

/-- Key algebraic identity: if `Z₂(t)` satisfies `IsZ2Coupling`, then
`Z(t) B R⁻¹ = Π̃₁(t) B R̃⁻¹` on `range P^{Z₁}†` (i.e., `P^{Z₁}† Z(t) B R⁻¹ = Π̃₁(t) B R̃⁻¹`). -/
private theorem PZ1Adj_assemble_B_RInv_eq (w : QuadraticWeights sys) {t0 tf : ℝ}
    {Z2 Z4 : ℝ → sys.Z0 →L[ℝ] Z}
    (hZ2 : w.IsZ2Coupling tf Z2 t0)
    (hZ4 : ∀ t ∈ Icc t0 tf, sys.PZ0.adjoint.comp (Z4 t) = Z4 t)
    {t : ℝ} (ht : t ∈ Icc t0 tf) (v : U) :
    sys.PZ1.adjoint (w.assembleGeneralSolution tf Z2 Z4 t (sys.B (w.RInv v))) =
      w.Pi1Tilde t tf (sys.B (w.RTildeInv v)) := by
  let u : U := w.RTildeInv v
  have hu : w.RTilde u = v := w.RTilde_RTildeInv_apply v
  let z0 : sys.Z0 := sys.projZ0 (sys.B u)
  have hA0 : sys.A0Inv (z0 : Z) = (sys.B0Tilde u : X) := by
    change sys.A0Inv (sys.PZ0 (sys.B u)) = sys.A0Inv (sys.B u)
    exact sys.A0Inv_PZ0_apply (sys.B u)
  have hPi0_u : sys.B.adjoint (w.Pi0Tilde (sys.A0Inv (z0 : Z))) = w.R u - v := by
    rw [hA0, w.B_adjoint_Pi0Tilde_apply]
    have hproj : sys.projX0 (sys.B0Tilde u : X) = sys.B0Tilde u := sys.projX0_coe _
    rw [hproj, ← hu, RTilde_apply]
    abel
  have hRInv_u : w.RInv (sys.B.adjoint (w.Pi0Tilde (sys.A0Inv (z0 : Z)))) = u - w.RInv v := by
    rw [hPi0_u, map_sub, w.RInv_R_apply]
  have harg :
      z0 - sys.projZ0 (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde (sys.A0Inv (z0 : Z)))))) =
      sys.projZ0 (sys.B (w.RInv v)) := by
    rw [hRInv_u, map_sub, map_sub]
    dsimp only [z0]
    abel
  have hc := hZ2.2 t ht z0
  rw [harg, hRInv_u, map_sub, map_sub] at hc
  have hZ1_Z2 : sys.PZ1.adjoint (Z2 t (sys.projZ0 (sys.B (w.RInv v)))) =
      Z2 t (sys.projZ0 (sys.B (w.RInv v))) :=
    DFunLike.congr_fun (hZ2.1 t ht) _
  have hZ1_Z4 : sys.PZ1.adjoint (Z4 t (sys.projZ0 (sys.B (w.RInv v)))) = 0 := by
    have h4 := DFunLike.congr_fun (hZ4 t ht) (sys.projZ0 (sys.B (w.RInv v)))
    rw [← h4]
    have hcomp : sys.PZ1.adjoint.comp sys.PZ0.adjoint = 0 := by
      ext z
      refine ext_inner_left ℝ fun y ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        zero_apply, inner_zero_right]
      have h0 := DFunLike.congr_fun sys.PZ0_comp_PZ1 y
      simp only [ContinuousLinearMap.comp_apply, zero_apply] at h0
      rw [h0, inner_zero_left]
    exact DFunLike.congr_fun hcomp _
  have hZ1_Pi1 : sys.PZ1.adjoint (w.Pi1Tilde t tf (sys.B (w.RInv v))) =
      w.Pi1Tilde t tf (sys.B (w.RInv v)) :=
    DFunLike.congr_fun (w.PZ1Adj_comp_Pi1Tilde t tf) _
  rw [assembleGeneralSolution_apply, map_add, map_add, hZ1_Pi1, hZ1_Z2, hZ1_Z4, add_zero, hc]
  dsimp only [u]
  abel

/-! ### 2. Forward and Converse Directions of Theorem 4.7 -/

/-- **Theorem 4.7(1) (Sufficiency)**: any strongly continuous pair `(Z₂, Z₄)` with `Z₂` solving
equation (4.33) (`IsZ2Coupling`) and `Z₄` arbitrary in `range P^{Z₀}†` defines a solution
`Z(t) = Π̃₁(t) + Z₂(t) P^{Z₀} + Z₄(t) P^{Z₀}` to the coupled weak DRE (`IsFullWeakDRE`). -/
theorem assembleGeneralSolution_isFullWeakDRE (w : QuadraticWeights sys) {t0 tf : ℝ}
    (ht0 : t0 < tf) {Z2 Z4 : ℝ → sys.Z0 →L[ℝ] Z}
    (hZ2_cont : ∀ z0 : sys.Z0, ContinuousOn (fun t ↦ Z2 t z0) (Icc t0 tf))
    (hZ4_cont : ∀ z0 : sys.Z0, ContinuousOn (fun t ↦ Z4 t z0) (Icc t0 tf))
    (hZ2 : w.IsZ2Coupling tf Z2 t0)
    (hZ4 : ∀ t ∈ Icc t0 tf, sys.PZ0.adjoint.comp (Z4 t) = Z4 t) :
    w.IsFullWeakDRE (w.assembleGeneralSolution tf Z2 Z4) t0 tf := by
  refine ⟨ht0, ?_, ?_, ?_, ?_⟩
  · intro z
    exact ((w.continuousOn_Pi1Tilde_apply ht0.le z).add
      (hZ2_cont (sys.projZ0 z))).add (hZ4_cont (sys.projZ0 z))
  · intro t ht
    have hE : sys.E.adjoint.comp ((w.assembleGeneralSolution tf Z2 Z4 t).comp sys.E) =
        sys.E.adjoint.comp ((w.Pi1Tilde t tf).comp sys.E) := by
      rw [w.assembleGeneralSolution_comp_E]
    rw [hE]
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪sys.E.adjoint (w.Pi1Tilde t tf (sys.E x)), y⟫ =
      ⟪x, sys.E.adjoint (w.Pi1Tilde t tf (sys.E y))⟫
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (w.isSelfAdjoint_Pi1Tilde ht.2) (sys.E x) (sys.E y)
  · rw [w.assembleGeneralSolution_comp_E]
    exact w.Pi1Tilde_final tf
  · intro xa xb r hr
    let xb1 : sys.A.domain := ⟨sys.PX1 (xb : X), sys.PX1_mem_domain xb⟩
    let xb0 : sys.A.domain := ⟨sys.PX0 (xb : X), sys.PX0_mem_domain xb⟩
    have hxb_split : xb = xb1 + xb0 := Subtype.ext (sys.PX1_add_PX0_apply (xb : X)).symm
    have hfn_eq : (fun t ↦ ⟪sys.E xa, w.assembleGeneralSolution tf Z2 Z4 t (sys.E xb)⟫) =
        fun t ↦ ⟪sys.E xa, w.Pi1Tilde t tf (sys.E xb1)⟫ := by
      ext t
      have h1 := DFunLike.congr_fun (w.assembleGeneralSolution_comp_E tf Z2 Z4 t) (xb : X)
      simp only [ContinuousLinearMap.comp_apply] at h1
      rw [h1]
      have h0 : sys.E (xb : X) = sys.E (xb1 : X) :=
        (DFunLike.congr_fun sys.E_comp_PX1 (xb : X)).symm
      rw [h0]
    rw [hfn_eq]
    have hd := w.Pi1Tilde_hasDerivWithinAt_dre_reduced ht0 xa xb1 hr
    have hExa_Z1 : sys.PZ1 (sys.E xa) = sys.E xa := by
      rw [sys.PZ1_E_apply (xa : X)]
      exact DFunLike.congr_fun sys.E_comp_PX1 (xa : X)
    have hExa_Z0 : sys.PZ0 (sys.E xa) = 0 := sys.PZ0_E_apply (xa : X)
    have hZ_Exb : w.assembleGeneralSolution tf Z2 Z4 r (sys.E xb) =
        w.Pi1Tilde r tf (sys.E xb1) := by
      have h1 := DFunLike.congr_fun (w.assembleGeneralSolution_comp_E tf Z2 Z4 r) (xb : X)
      simp only [ContinuousLinearMap.comp_apply] at h1
      have h0 : sys.E (xb : X) = sys.E (xb1 : X) :=
        (DFunLike.congr_fun sys.E_comp_PX1 (xb : X)).symm
      rw [h1, h0]
    have hZ_Axb :
        ⟪sys.E xa, w.assembleGeneralSolution tf Z2 Z4 r (sys.A xb)⟫ =
        ⟪sys.E xa, w.Pi1Tilde r tf (sys.A xb1)⟫ +
          ⟪sys.E xa, w.assembleGeneralSolution tf Z2 Z4 r (sys.A xb0)⟫ := by
      rw [hxb_split, sys.A.map_add, map_add, inner_add_right]
      congr 1
      have hAxb1 : sys.PZ1 (sys.A xb1) = sys.A xb1 := by
        rw [sys.intertwine_A xb1]
        congr 1
        exact Subtype.ext (sys.PX1_apply_PX1 (xb : X))
      have h1 := DFunLike.congr_fun (w.assembleGeneralSolution_comp_PZ1 tf Z2 Z4 r) (sys.A xb1)
      simp only [ContinuousLinearMap.comp_apply, hAxb1] at h1
      rw [h1]
    have hZ_B1 :
        ⟪sys.E xa, w.assembleGeneralSolution tf Z2 Z4 r
          (sys.B (w.RInv (sys.B.adjoint (w.assembleGeneralSolution tf Z2 Z4 r (sys.E xb)))))⟫ =
        ⟪sys.E xa, w.Pi1Tilde r tf
          (sys.B (w.RTildeInv (sys.B.adjoint (w.Pi1Tilde r tf (sys.E xb1)))))⟫ := by
      rw [hZ_Exb]
      conv_lhs =>
        rw [← hExa_Z1, ← ContinuousLinearMap.adjoint_inner_right,
          w.PZ1Adj_assemble_B_RInv_eq hZ2 hZ4 hr]
    have hZ_B0 :
        ⟪sys.E xa, w.assembleGeneralSolution tf Z2 Z4 r (sys.A xb0)⟫ =
        ⟪sys.E xa, w.assembleGeneralSolution tf Z2 Z4 r
          (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde xb))))⟫ := by
      let z0 : sys.Z0 := sys.projZ0 (sys.A xb0)
      have hA0 : sys.A0Inv (z0 : Z) = (xb0 : X) := by
        change sys.A0Inv (sys.PZ0 (sys.A xb0)) = sys.PX0 (xb : X)
        rw [sys.A0Inv_PZ0_apply, sys.A0Inv_A xb0]
        exact sys.PX0_apply_PX0 (xb : X)
      have hPi0_xb : w.Pi0Tilde (xb : X) = w.Pi0Tilde (sys.A0Inv (z0 : Z)) := by
        rw [hA0]
        have hpi := DFunLike.congr_fun w.Pi0Tilde_comp_PX0 (xb : X)
        simp only [ContinuousLinearMap.comp_apply] at hpi
        exact hpi.symm
      have hAxb0_Z1 : sys.PZ1 (sys.A xb0) = 0 := by
        have h1 : sys.PZ0 (sys.A xb0) = sys.A xb0 := by
          rw [sys.intertwine_A_PX0 xb0]
          congr 1
          exact Subtype.ext (sys.PX0_apply_PX0 (xb : X))
        rw [← h1]
        exact DFunLike.congr_fun sys.PZ1_comp_PZ0 (sys.A xb0)
      have hAxb0_proj : sys.projZ0 (sys.A xb0) = z0 := rfl
      have hPi1_Axb0 : w.Pi1Tilde r tf (sys.A xb0) = 0 := by
        have hpi := DFunLike.congr_fun (w.Pi1Tilde_comp_PZ1 r tf) (sys.A xb0)
        simp only [ContinuousLinearMap.comp_apply] at hpi
        rw [← hpi, hAxb0_Z1, map_zero]
      have hc := hZ2.2 r hr z0
      rw [← hPi0_xb] at hc
      have hZ1_Z4 : ∀ w0 : sys.Z0, ⟪sys.E xa, Z4 r w0⟫ = 0 := fun w0 ↦ by
        have h4 := DFunLike.congr_fun (hZ4 r hr) w0
        simp only [ContinuousLinearMap.comp_apply] at h4
        rw [← h4, ContinuousLinearMap.adjoint_inner_right, hExa_Z0, inner_zero_left]
      rw [assembleGeneralSolution_apply, hPi1_Axb0, zero_add, inner_add_right,
        hAxb0_proj, hZ1_Z4, add_zero]
      rw [assembleGeneralSolution_apply, inner_add_right, inner_add_right, hZ1_Z4, add_zero]
      have hsub := congrArg (fun v : Z ↦ ⟪sys.E xa, v⟫) hc
      simp only [map_sub, inner_sub_right] at hsub
      linarith
    have hQ_xb1 : sys.PX1 (xb1 : X) = sys.PX1 (xb : X) := sys.PX1_apply_PX1 (xb : X)
    convert hd using 1
    rw [hZ_B1, hZ_Exb, hZ_Axb, hZ_B0, hQ_xb1]
    ring

/-- **Theorem 4.7(2) (Uniqueness on `range E`)**:
for any solution `Z` of the coupled weak DRE (`IsFullWeakDRE`), `Z(t) ∘ E = Π̃₁(t) ∘ E` for every
`t ∈ [t₀, t_f]`. -/
theorem fullWeakDRE_comp_E_eq (w : QuadraticWeights sys)
    {Zop : ℝ → Z →L[ℝ] Z} {t0 tf : ℝ}
    (hZ : w.IsFullWeakDRE Zop t0 tf) {t : ℝ} (ht : t ∈ Icc t0 tf) :
    (Zop t).comp sys.E = (w.Pi1Tilde t tf).comp sys.E := by
  obtain ⟨ht0, hZ_cont, hZ_sa, hZ_tf, hZ_dre⟩ := hZ
  have hZ3_dom : ∀ r ∈ Icc t0 tf, ∀ xb : sys.A.domain,
      sys.PZ0.adjoint (Zop r (sys.E xb)) = 0 := by
    intro r hr xb
    refine ext_inner_left ℝ fun z0 ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    let xa0 : sys.A.domain := ⟨sys.A0Inv (sys.PZ0 z0), sys.A0Inv_mem_domain _⟩
    have hd0 := hZ_dre xa0 xb hr
    have hExa0 : sys.E xa0 = 0 := by
      change sys.E (sys.A0Inv (sys.PZ0 z0)) = 0
      rw [← sys.PX0_A0Inv_apply]
      exact sys.E_PX0_apply _
    have hAxa0 : sys.A xa0 = sys.PZ0 z0 := by
      have hpz : sys.PZ0 (sys.PZ0 z0) = sys.PZ0 z0 := sys.PZ0_apply_PZ0 z0
      change sys.A ⟨sys.A0Inv (sys.PZ0 z0), _⟩ = sys.PZ0 z0
      rw [sys.A_A0Inv]
      exact hpz
    have hQ0 : ⟪(xa0 : X), w.Q (sys.PX1 (xb : X))⟫ = 0 := by
      have hxa0_px0 : (xa0 : X) = sys.PX0 (xa0 : X) := (sys.PX0_A0Inv_apply (sys.PZ0 z0)).symm
      rw [hxa0_px0, ← ContinuousLinearMap.adjoint_inner_right]
      have hq := DFunLike.congr_fun w.PX0Adj_Q_PX1 (xb : X)
      simp only [ContinuousLinearMap.comp_apply, zero_apply] at hq
      rw [hq, inner_zero_right]
    have hconst : (fun s : ℝ ↦ ⟪sys.E xa0, Zop s (sys.E xb)⟫) = fun _ ↦ 0 := by
      ext s
      rw [hExa0, inner_zero_left]
    have hzero_deriv : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc t0 tf) r :=
      hasDerivWithinAt_const r (Icc t0 tf) 0
    rw [hconst] at hd0
    have huniq := congrFun (DFunLike.ext'_iff.mp <| (uniqueDiffOn_Icc ht0 r hr).eq
      (hasDerivWithinAt_iff_hasFDerivWithinAt.mp hd0)
      (hasDerivWithinAt_iff_hasFDerivWithinAt.mp hzero_deriv)) 1
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      hExa0, hAxa0, inner_zero_left, hQ0] at huniq
    linarith
  have hZ3_all : ∀ r ∈ Icc t0 tf, ∀ x : X,
      sys.PZ0.adjoint (Zop r (sys.E x)) = 0 := by
    intro r hr x
    have hdense_T : Dense (sys.T.domain : Set sys.X1) := sys.T.dense_domain
    have hcont : Continuous (fun y1 : sys.X1 ↦ sys.PZ0.adjoint (Zop r (sys.E (y1 : X)))) := by
      fun_prop
    have heq_sub : ∀ y1 : sys.X1, sys.PZ0.adjoint (Zop r (sys.E (y1 : X))) = 0 := by
      have hsub : closure (sys.T.domain : Set sys.X1) ⊆
          {y1 : sys.X1 | sys.PZ0.adjoint (Zop r (sys.E (y1 : X))) = 0} := by
        refine closure_minimal (fun z1 hz1 ↦ ?_) (isClosed_eq hcont continuous_const)
        have hz1_A : (z1 : X) ∈ sys.A.domain := (sys.mem_T_domain_iff z1).mp hz1
        exact hZ3_dom r hr ⟨(z1 : X), hz1_A⟩
      rw [hdense_T.closure_eq] at hsub
      exact fun y1 ↦ hsub (Set.mem_univ y1)
    have hEx : sys.E x = sys.E ((sys.projX1 x : sys.X1) : X) :=
      (DFunLike.congr_fun sys.E_comp_PX1 x).symm
    rw [hEx]
    exact heq_sub (sys.projX1 x)
  have hZ1_E : ∀ r ∈ Icc t0 tf, ∀ x : X,
      sys.PZ1.adjoint (Zop r (sys.E x)) = Zop r (sys.E x) := by
    intro r hr x
    have hid : sys.PZ1.adjoint + sys.PZ0.adjoint = ContinuousLinearMap.id ℝ Z := by
      rw [← map_add, sys.PZ1_add_PZ0, ContinuousLinearMap.adjoint_id]
    have hsum := DFunLike.congr_fun hid (Zop r (sys.E x))
    simp only [add_apply, ContinuousLinearMap.id_apply, hZ3_all r hr x,
      add_zero] at hsum
    exact hsum
  have hZ2_coup : ∀ r ∈ Icc t0 tf, ∀ xa : sys.A.domain, ∀ xb0 : sys.A.domain,
      (xb0 : X) ∈ sys.X0 →
      ⟪sys.E xa, Zop r (sys.A xb0)⟫ =
        ⟪sys.E xa, Zop r (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde xb0))))⟫ := by
    intro r hr xa xb0 hxb0
    have hd0 := hZ_dre xa xb0 hr
    have hExb0 : sys.E xb0 = 0 := by
      rw [← sys.mem_X0_iff.mp hxb0]
      exact sys.E_PX0_apply (xb0 : X)
    have hPX1_xb0 : sys.PX1 (xb0 : X) = 0 := by
      rw [← sys.mem_X0_iff.mp hxb0]
      exact DFunLike.congr_fun sys.PX1_comp_PX0 (xb0 : X)
    have hconst : (fun s : ℝ ↦ ⟪sys.E xa, Zop s (sys.E xb0)⟫) = fun _ ↦ 0 := by
      ext s
      rw [hExb0, map_zero, inner_zero_right]
    have hzero_deriv : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc t0 tf) r :=
      hasDerivWithinAt_const r (Icc t0 tf) 0
    rw [hconst] at hd0
    have huniq := congrFun (DFunLike.ext'_iff.mp <| (uniqueDiffOn_Icc ht0 r hr).eq
      (hasDerivWithinAt_iff_hasFDerivWithinAt.mp hd0)
      (hasDerivWithinAt_iff_hasFDerivWithinAt.mp hzero_deriv)) 1
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      hExb0, hPX1_xb0, map_zero, inner_zero_right, sub_zero, add_zero] at huniq
    linarith
  let P1 : ℝ → sys.X1 →L[ℝ] sys.X1 := fun s ↦
    sys.inclX1.adjoint.comp ((sys.E.adjoint.comp ((Zop s).comp sys.E)).comp sys.inclX1)
  have hP1_inner : ∀ s : ℝ, ∀ y1 z1 : sys.X1,
      ⟪y1, P1 s z1⟫ = ⟪sys.E (y1 : X), Zop s (sys.E (z1 : X))⟫ := fun s y1 z1 ↦ by
    simp [P1, ContinuousLinearMap.adjoint_inner_right]
  have hP1_sa : ∀ r ∈ Icc t0 tf, IsSelfAdjoint (P1 r) := by
    intro r hr
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro y1 z1
    change ⟪P1 r y1, z1⟫ = ⟪y1, P1 r z1⟫
    rw [real_inner_comm, hP1_inner, hP1_inner]
    have hsa_adj : (sys.E.adjoint.comp ((Zop r).comp sys.E)).adjoint =
        sys.E.adjoint.comp ((Zop r).comp sys.E) := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact (hZ_sa r hr).star_eq
    calc ⟪sys.E (z1 : X), Zop r (sys.E (y1 : X))⟫
        = ⟪(z1 : X), sys.E.adjoint (Zop r (sys.E (y1 : X)))⟫ :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪(z1 : X), (sys.E.adjoint.comp ((Zop r).comp sys.E)).adjoint (y1 : X)⟫ := by
            rw [hsa_adj]; rfl
      _ = ⟪(sys.E.adjoint.comp ((Zop r).comp sys.E)) (z1 : X), (y1 : X)⟫ :=
            ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = ⟪(y1 : X), (sys.E.adjoint.comp ((Zop r).comp sys.E)) (z1 : X)⟫ :=
            real_inner_comm _ _
      _ = ⟪sys.E (y1 : X), Zop r (sys.E (z1 : X))⟫ :=
            ContinuousLinearMap.adjoint_inner_right _ _ _
  have hP1_B : ∀ r ∈ Icc t0 tf, ∀ x : X,
      sys.B1Tilde.adjoint (P1 r (sys.projX1 x)) = sys.B.adjoint (Zop r (sys.E x)) := by
    intro r hr x
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      hP1_inner]
    have hEB1 : sys.E (sys.B1Tilde v : X) = sys.PZ1 (sys.B v) := sys.E_E1Inv_apply (sys.B v)
    have hEx : sys.E ((sys.projX1 x : sys.X1) : X) = sys.E x :=
      DFunLike.congr_fun sys.E_comp_PX1 x
    rw [hEB1, hEx, ← ContinuousLinearMap.adjoint_inner_right, hZ1_E r hr x]
  have hP1_dre : w.IsWeakDRE P1 t0 tf := by
    refine ⟨ht0, ?_, hP1_sa, ?_, ?_⟩
    · intro x1
      exact sys.inclX1.adjoint.continuous.comp_continuousOn
        (sys.E.adjoint.continuous.comp_continuousOn (hZ_cont (sys.E (x1 : X))))
    · dsimp only [P1]
      rw [hZ_tf]
      rfl
    · intro y1 z1 hy1 hz1 r hr
      let xa : sys.A.domain := ⟨(y1 : X), (sys.mem_T_domain_iff y1).mp hy1⟩
      let xb : sys.A.domain := ⟨(z1 : X), (sys.mem_T_domain_iff z1).mp hz1⟩
      have hd := hZ_dre xa xb hr
      have hfn : (fun s ↦ ⟪y1, P1 s z1⟫) = fun s ↦ ⟪sys.E xa, Zop s (sys.E xb)⟫ := by
        ext s
        exact hP1_inner s y1 z1
      rw [hfn]
      have hgen_z1 :
          sys.E ((sys.T.generator ⟨z1, sys.T.generator_domain.symm ▸ hz1⟩ : sys.X1) : X) =
          sys.A xb := by
        rw [sys.T_generator_apply z1 hz1, sys.E_E1Inv_apply]
        have h1 : sys.PZ1 (sys.A xb) = sys.A xb := by
          rw [sys.intertwine_A xb]
          congr 1
          exact Subtype.ext (sys.mem_X1_iff.mp z1.2)
        exact h1
      have hgen_y1 :
          sys.E ((sys.T.generator ⟨y1, sys.T.generator_domain.symm ▸ hy1⟩ : sys.X1) : X) =
          sys.A xa := by
        rw [sys.T_generator_apply y1 hy1, sys.E_E1Inv_apply]
        have h1 : sys.PZ1 (sys.A xa) = sys.A xa := by
          rw [sys.intertwine_A xa]
          congr 1
          exact Subtype.ext (sys.mem_X1_iff.mp y1.2)
        exact h1
      have ht1 : ⟪y1, P1 r (sys.T.generator ⟨z1, sys.T.generator_domain.symm ▸ hz1⟩)⟫ =
          ⟪sys.E xa, Zop r (sys.A xb)⟫ := by
        rw [hP1_inner, hgen_z1]
      have ht2 : ⟪sys.T.generator ⟨y1, sys.T.generator_domain.symm ▸ hy1⟩, P1 r z1⟫ =
          ⟪sys.A xa, Zop r (sys.E xb)⟫ := by
        rw [hP1_inner, hgen_y1]
      have htQ : ⟪y1, w.Q1 z1⟫ = ⟪(xa : X), w.Q (sys.PX1 xb)⟫ := by
        rw [w.inner_Q1]
        have hpx1 : sys.PX1 (xb : X) = (z1 : X) := sys.mem_X1_iff.mp z1.2
        rw [hpx1]
      have hPi0_xb : w.Pi0Tilde (xb : X) = 0 := by
        have hpx1 : (xb : X) = sys.PX1 (z1 : X) := (sys.mem_X1_iff.mp z1.2).symm
        change w.Pi0Tilde (z1 : X) = 0
        rw [hpx1]
        exact DFunLike.congr_fun w.Pi0Tilde_comp_PX1 (z1 : X)
      have htB :
          ⟪P1 r y1, sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P1 r z1)))⟫ =
          ⟪sys.E xa, Zop r (sys.B (w.RInv (sys.B.adjoint (Zop r (sys.E xb)))))⟫ := by
        have hpy1 : sys.projX1 (xa : X) = y1 := sys.projX1_coe y1
        have hpz1 : sys.projX1 (xb : X) = z1 := sys.projX1_coe z1
        have hBz := hP1_B r hr (xb : X)
        rw [hpz1] at hBz
        let u : U := w.RTildeInv (sys.B.adjoint (Zop r (sys.E xb)))
        have hu : w.RTilde u = sys.B.adjoint (Zop r (sys.E xb)) := w.RTilde_RTildeInv_apply _
        let xb0 : sys.A.domain := ⟨(sys.B0Tilde u : X), sys.A0Inv_mem_domain _⟩
        have hc := hZ2_coup r hr xa xb0 (sys.B0Tilde u).2
        have hAxb0 : sys.A xb0 = sys.B0 u := by
          change sys.A ⟨sys.A0Inv (sys.B u), _⟩ = sys.PZ0 (sys.B u)
          rw [sys.A_A0Inv, PZ0_apply]
        have hPi0_xb0 : sys.B.adjoint (w.Pi0Tilde xb0) =
            w.R u - sys.B.adjoint (Zop r (sys.E xb)) := by
          change sys.B.adjoint (w.Pi0Tilde (sys.B0Tilde u : X)) = _
          rw [w.B_adjoint_Pi0Tilde_apply, sys.projX0_coe, ← hu, RTilde_apply]
          abel
        have hRInv_xb0 : w.RInv (sys.B.adjoint (w.Pi0Tilde xb0)) =
            u - w.RInv (sys.B.adjoint (Zop r (sys.E xb))) := by
          rw [hPi0_xb0, map_sub, w.RInv_R_apply]
        rw [hAxb0, hRInv_xb0, map_sub, map_sub, inner_sub_right] at hc
        have hPZ1_Bu : sys.PZ1 (sys.B u) = sys.E (sys.B1Tilde u : X) :=
          (sys.E_E1Inv_apply (sys.B u)).symm
        have hB_split : sys.PZ1 (sys.B u) = sys.B u - sys.B0 u := by
          rw [B0_apply, PZ0_apply]
          abel
        have hEB1 : ⟪sys.E xa, Zop r (sys.E (sys.B1Tilde u : X))⟫ =
            ⟪P1 r y1, sys.B1Tilde u⟫ := by
          rw [← hP1_inner r y1 (sys.B1Tilde u)]
          exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
            (hP1_sa r hr) y1 (sys.B1Tilde u)).symm
        have h1 : ⟪sys.E xa, Zop r (sys.B (w.RInv (sys.B.adjoint (Zop r (sys.E xb)))))⟫ =
            ⟪sys.E xa, Zop r (sys.B u - sys.B0 u)⟫ := by
          rw [map_sub, inner_sub_right]
          linarith
        rw [hBz, h1, ← hB_split, hPZ1_Bu, hEB1]
      convert hd using 1
      rw [ht1, ht2, htQ, htB, hPi0_xb]
      simp
  have hP1_eq : P1 t = w.Pi1 t tf := w.Pi1_eq_of_isWeakDRE hP1_dre ht
  ext x
  refine ext_inner_left ℝ fun z ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  have hz_split : z = sys.PZ1 z + sys.PZ0 z := (sys.PZ1_add_PZ0_apply z).symm
  have hZ_z0 : ⟪sys.PZ0 z, Zop t (sys.E x)⟫ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hZ3_all t ht x, inner_zero_right]
  have hPi_z0 : ⟪sys.PZ0 z, w.Pi1Tilde t tf (sys.E x)⟫ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    have h0 := DFunLike.congr_fun (w.PZ0Adj_comp_Pi1Tilde t tf) (sys.E x)
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at h0
    rw [h0, inner_zero_right]
  have hPZ1_z : sys.PZ1 z = sys.E (sys.E1InvToX1 z : X) := (sys.E_E1Inv_apply z).symm
  have hEx : sys.E x = sys.E ((sys.projX1 x : sys.X1) : X) :=
    (DFunLike.congr_fun sys.E_comp_PX1 x).symm
  have hZ_z1 : ⟪sys.PZ1 z, Zop t (sys.E x)⟫ =
      ⟪sys.PZ1 z, w.Pi1Tilde t tf (sys.E x)⟫ := by
    rw [hPZ1_z, hEx, ← hP1_inner t (sys.E1InvToX1 z) (sys.projX1 x), hP1_eq]
    simp only [Pi1Tilde_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    have hx1 : sys.E1InvToX1 (sys.E ((sys.projX1 x : sys.X1) : X)) = sys.projX1 x := by
      have h1 := DFunLike.congr_fun sys.E1InvToX1_comp_E ((sys.projX1 x : sys.X1) : X)
      simp only [ContinuousLinearMap.comp_apply, projX1_coe] at h1
      exact h1
    have hz1 : sys.E1InvToX1 (sys.E ((sys.E1InvToX1 z : sys.X1) : X)) = sys.E1InvToX1 z := by
      have h1 := DFunLike.congr_fun sys.E1InvToX1_comp_E ((sys.E1InvToX1 z : sys.X1) : X)
      simp only [ContinuousLinearMap.comp_apply, projX1_coe] at h1
      exact h1
    rw [hx1, hz1]
  conv_lhs => rw [hz_split]
  conv_rhs => rw [hz_split]
  rw [inner_add_left, inner_add_left, hZ_z1, hZ_z0, hPi_z0]

/-- **Theorem 4.7(1) (Full Characterization of Coupled Weak DRE Solutions)**:
a strongly continuous operator family `Z : ℝ → Z →L[ℝ] Z` on `[t₀, t_f]` (with `t₀ < t_f` and
`E† Z(t) E` self-adjoint) solves `IsFullWeakDRE` if and only if
$$Z(t) = \tilde{\Pi}_1(t) + Z_2(t) P^{Z_0} + Z_4(t) P^{Z_0}$$
where `Z₂(t)` takes values in `range P^{Z₁}†` and solves equation (4.33) (`IsZ2Coupling`) and
`Z₄(t)` takes values in `range P^{Z₀}†`. -/
theorem isFullWeakDRE_iff_decomposition (w : QuadraticWeights sys)
    (Zop : ℝ → Z →L[ℝ] Z) {t0 tf : ℝ} (ht0 : t0 < tf)
    (hZ_cont : ∀ z : Z, ContinuousOn (fun t ↦ Zop t z) (Icc t0 tf))
    (hZ_sa : ∀ t ∈ Icc t0 tf, IsSelfAdjoint (sys.E.adjoint.comp ((Zop t).comp sys.E))) :
    w.IsFullWeakDRE Zop t0 tf ↔
      ∃ Z2 Z4 : ℝ → sys.Z0 →L[ℝ] Z,
        (∀ z0 : sys.Z0, ContinuousOn (fun t ↦ Z2 t z0) (Icc t0 tf)) ∧
        (∀ z0 : sys.Z0, ContinuousOn (fun t ↦ Z4 t z0) (Icc t0 tf)) ∧
        w.IsZ2Coupling tf Z2 t0 ∧
        (∀ t ∈ Icc t0 tf, sys.PZ0.adjoint.comp (Z4 t) = Z4 t) ∧
        ∀ t ∈ Icc t0 tf, Zop t = w.assembleGeneralSolution tf Z2 Z4 t := by
  refine ⟨fun hZ ↦ ?_, fun ⟨Z2, Z4, hZ2c, hZ4c, hZ2, hZ4, heq⟩ ↦ ?_⟩
  · let Z2 : ℝ → sys.Z0 →L[ℝ] Z := fun t ↦ sys.PZ1.adjoint.comp ((Zop t).comp sys.inclZ0)
    let Z4 : ℝ → sys.Z0 →L[ℝ] Z := fun t ↦ sys.PZ0.adjoint.comp ((Zop t).comp sys.inclZ0)
    have hZ2_cont : ∀ z0 : sys.Z0, ContinuousOn (fun t ↦ Z2 t z0) (Icc t0 tf) := fun z0 ↦
      sys.PZ1.adjoint.continuous.comp_continuousOn (hZ_cont (z0 : Z))
    have hZ4_cont : ∀ z0 : sys.Z0, ContinuousOn (fun t ↦ Z4 t z0) (Icc t0 tf) := fun z0 ↦
      sys.PZ0.adjoint.continuous.comp_continuousOn (hZ_cont (z0 : Z))
    have hZ2_ran : ∀ t ∈ Icc t0 tf, sys.PZ1.adjoint.comp (Z2 t) = Z2 t := by
      intro t _
      ext z0
      refine ext_inner_left ℝ fun z ↦ ?_
      simp only [Z2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        sys.PZ1_apply_PZ1]
    have hZ4_ran : ∀ t ∈ Icc t0 tf, sys.PZ0.adjoint.comp (Z4 t) = Z4 t := by
      intro t _
      ext z0
      refine ext_inner_left ℝ fun z ↦ ?_
      simp only [Z4, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        sys.PZ0_apply_PZ0]
    have hZ_PZ1 : ∀ t ∈ Icc t0 tf, (Zop t).comp sys.PZ1 = w.Pi1Tilde t tf := by
      intro t ht
      ext z
      have h1 : sys.PZ1 z = sys.E (sys.E1InvToX1 z : X) := (sys.E_E1Inv_apply z).symm
      have h2 := DFunLike.congr_fun (w.fullWeakDRE_comp_E_eq hZ ht) (sys.E1InvToX1 z : X)
      have hpi := DFunLike.congr_fun (w.Pi1Tilde_comp_PZ1 t tf) z
      simp only [ContinuousLinearMap.comp_apply] at h2 hpi
      simp only [ContinuousLinearMap.comp_apply, h1, h2]
      rw [← h1]
      exact hpi
    have hZ2_coup : w.IsZ2Coupling tf Z2 t0 := by
      refine ⟨hZ2_ran, fun t ht z0 ↦ ?_⟩
      let xb0 : sys.A.domain := ⟨sys.A0Inv (z0 : Z), sys.A0Inv_mem_domain _⟩
      have hxb0_mem : (xb0 : X) ∈ sys.X0 := by
        rw [sys.mem_X0_iff]
        exact sys.PX0_A0Inv_apply (z0 : Z)
      have hAxb0 : sys.A xb0 = (z0 : Z) := by
        have hz0 : sys.PZ0 (z0 : Z) = (z0 : Z) := sys.mem_Z0_iff.mp z0.2
        change sys.A ⟨sys.A0Inv (z0 : Z), _⟩ = (z0 : Z)
        rw [sys.A_A0Inv]
        exact hz0
      have hd0 : ∀ xa : sys.A.domain,
          ⟪sys.E xa, Zop t (sys.A xb0)⟫ =
            ⟪sys.E xa, Zop t (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde xb0))))⟫ := by
        intro xa
        have hder := hZ.2.2.2.2 xa xb0 ht
        have hExb0 : sys.E xb0 = 0 := by
          rw [← sys.mem_X0_iff.mp hxb0_mem]
          exact sys.E_PX0_apply _
        have hPX1_xb0 : sys.PX1 (xb0 : X) = 0 := by
          rw [← sys.mem_X0_iff.mp hxb0_mem]
          exact DFunLike.congr_fun sys.PX1_comp_PX0 _
        have hconst : (fun s : ℝ ↦ ⟪sys.E xa, Zop s (sys.E xb0)⟫) = fun _ ↦ 0 := by
          ext s
          rw [hExb0, map_zero, inner_zero_right]
        rw [hconst] at hder
        have huniq := congrFun (DFunLike.ext'_iff.mp <| (uniqueDiffOn_Icc ht0 t ht).eq
          (hasDerivWithinAt_iff_hasFDerivWithinAt.mp hder)
          (hasDerivWithinAt_iff_hasFDerivWithinAt.mp (hasDerivWithinAt_const t (Icc t0 tf) 0))) 1
        simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, hExb0, hPX1_xb0,
          map_zero, inner_zero_right, sub_zero, add_zero] at huniq
        linarith
      have hZ1_eq : ∀ z : Z,
          sys.PZ1.adjoint (Zop t z) =
            w.Pi1Tilde t tf z + Z2 t (sys.projZ0 z) := by
        intro z
        have hz_sp : z = sys.PZ1 z + (sys.projZ0 z : Z) := (sys.PZ1_add_PZ0_apply z).symm
        conv_lhs => rw [hz_sp, map_add, map_add]
        have h1 := DFunLike.congr_fun (hZ_PZ1 t ht) z
        have h2 := DFunLike.congr_fun (w.PZ1Adj_comp_Pi1Tilde t tf) z
        simp only [ContinuousLinearMap.comp_apply] at h1 h2
        rw [h1, h2]
        rfl
      refine ext_inner_left ℝ fun z ↦ ?_
      have hdense_T : Dense (sys.T.domain : Set sys.X1) := sys.T.dense_domain
      have hcont : Continuous (fun y1 : sys.X1 ↦
          ⟪sys.E (y1 : X), Z2 t (z0 - sys.projZ0 (sys.B (w.RInv (sys.B.adjoint
              (w.Pi0Tilde (sys.A0Inv (z0 : Z)))))))⟫ -
            ⟪sys.E (y1 : X), w.Pi1Tilde t tf (sys.B (w.RInv (sys.B.adjoint
              (w.Pi0Tilde (sys.A0Inv (z0 : Z))))))⟫) := by
        fun_prop
      have heq_sub : ∀ y1 : sys.X1,
          ⟪sys.E (y1 : X), Z2 t (z0 - sys.projZ0 (sys.B (w.RInv (sys.B.adjoint
              (w.Pi0Tilde (sys.A0Inv (z0 : Z)))))))⟫ -
            ⟪sys.E (y1 : X), w.Pi1Tilde t tf (sys.B (w.RInv (sys.B.adjoint
              (w.Pi0Tilde (sys.A0Inv (z0 : Z))))))⟫ = 0 := by
        have hsub : closure (sys.T.domain : Set sys.X1) ⊆
            {y1 : sys.X1 | ⟪sys.E (y1 : X), Z2 t (z0 - sys.projZ0 (sys.B (w.RInv (sys.B.adjoint
              (w.Pi0Tilde (sys.A0Inv (z0 : Z)))))))⟫ -
              ⟪sys.E (y1 : X), w.Pi1Tilde t tf (sys.B (w.RInv (sys.B.adjoint
                (w.Pi0Tilde (sys.A0Inv (z0 : Z))))))⟫ = 0} := by
          refine closure_minimal (fun w1 hw1 ↦ ?_) (isClosed_eq hcont continuous_const)
          let xa : sys.A.domain := ⟨(w1 : X), (sys.mem_T_domain_iff w1).mp hw1⟩
          have hExa : sys.PZ1 (sys.E xa) = sys.E xa := by
            change sys.PZ1 (sys.E (w1 : X)) = sys.E (w1 : X)
            rw [sys.PZ1_E_apply (w1 : X), sys.mem_X1_iff.mp w1.2]
          have hZ2_z0 : ⟪sys.E xa, Z2 t z0⟫ = ⟪sys.E xa, Zop t (sys.A xb0)⟫ := by
            rw [hAxb0]
            simp only [Z2, ContinuousLinearMap.comp_apply, inclZ0_apply,
              ContinuousLinearMap.adjoint_inner_right, hExa]
          let b : Z := sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde (sys.A0Inv (z0 : Z)))))
          have hZ2_b : ⟪sys.E xa, Z2 t (sys.projZ0 b)⟫ =
              ⟪sys.E xa, Zop t b⟫ - ⟪sys.E xa, w.Pi1Tilde t tf b⟫ := by
            have hb1 := congrArg (fun v : Z ↦ ⟪sys.E xa, v⟫) (hZ1_eq b)
            simp only [ContinuousLinearMap.adjoint_inner_right, hExa, inner_add_right] at hb1
            linarith
          have hcoup := hd0 xa
          change ⟪sys.E xa, Zop t (sys.A xb0)⟫ = ⟪sys.E xa, Zop t b⟫ at hcoup
          change _ - _ = 0
          rw [map_sub, inner_sub_right, hZ2_z0, hZ2_b, hcoup]
          ring
        rw [hdense_T.closure_eq] at hsub
        exact fun y1 ↦ hsub (Set.mem_univ y1)
      have hE_z : sys.PZ1 z = sys.E ((sys.E1InvToX1 z : sys.X1) : X) :=
        (sys.E_E1Inv_apply z).symm
      have hz_sp : z = sys.PZ1 z + sys.PZ0 z := (sys.PZ1_add_PZ0_apply z).symm
      have h0_l : ⟪sys.PZ0 z, Z2 t (z0 - sys.projZ0 (sys.B (w.RInv (sys.B.adjoint
          (w.Pi0Tilde (sys.A0Inv (z0 : Z)))))))⟫ = 0 := by
        have h2 := DFunLike.congr_fun (hZ2_ran t ht)
          (z0 - sys.projZ0 (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde (sys.A0Inv (z0 : Z)))))))
        have hpz := DFunLike.congr_fun sys.PZ1_comp_PZ0 z
        simp only [ContinuousLinearMap.comp_apply, zero_apply] at h2 hpz
        rw [← h2, ContinuousLinearMap.adjoint_inner_right, hpz, inner_zero_left]
      have h0_r : ⟪sys.PZ0 z, w.Pi1Tilde t tf (sys.B (w.RInv (sys.B.adjoint
          (w.Pi0Tilde (sys.A0Inv (z0 : Z))))))⟫ = 0 := by
        have h2 := DFunLike.congr_fun (w.PZ0Adj_comp_Pi1Tilde t tf)
          (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde (sys.A0Inv (z0 : Z))))))
        simp only [ContinuousLinearMap.comp_apply, zero_apply] at h2
        rw [← ContinuousLinearMap.adjoint_inner_right, h2, inner_zero_right]
      have heval := heq_sub (sys.E1InvToX1 z)
      rw [← hE_z] at heval
      conv_lhs => rw [hz_sp]
      conv_rhs => rw [hz_sp]
      rw [inner_add_left, inner_add_left, h0_l, h0_r, add_zero, add_zero]
      linarith
    refine ⟨Z2, Z4, hZ2_cont, hZ4_cont, hZ2_coup, hZ4_ran, fun t ht ↦ ?_⟩
    ext z
    have hz_sp : z = sys.PZ1 z + (sys.projZ0 z : Z) := (sys.PZ1_add_PZ0_apply z).symm
    have hZ_pz1 := DFunLike.congr_fun (hZ_PZ1 t ht) z
    simp only [ContinuousLinearMap.comp_apply] at hZ_pz1
    have hid : sys.PZ1.adjoint + sys.PZ0.adjoint = ContinuousLinearMap.id ℝ Z := by
      rw [← map_add, sys.PZ1_add_PZ0, ContinuousLinearMap.adjoint_id]
    have hZ_pz0 : Zop t (sys.projZ0 z : Z) = Z2 t (sys.projZ0 z) + Z4 t (sys.projZ0 z) := by
      have hsum := DFunLike.congr_fun hid (Zop t (sys.projZ0 z : Z))
      exact hsum.symm
    have hPi_pz0 : w.Pi1Tilde t tf (sys.projZ0 z : Z) = 0 :=
      DFunLike.congr_fun (w.Pi1Tilde_comp_PZ0 t tf) z
    have hPi_pz1 := DFunLike.congr_fun (w.Pi1Tilde_comp_PZ1 t tf) z
    simp only [ContinuousLinearMap.comp_apply] at hPi_pz1
    conv_lhs => rw [hz_sp, map_add, hZ_pz1, hZ_pz0]
    rw [assembleGeneralSolution_apply]
    conv_rhs => rw [hz_sp, map_add, hPi_pz0, add_zero, hPi_pz1, ← hz_sp]
    abel
  · refine ⟨ht0, hZ_cont, hZ_sa, ?_, ?_⟩
    · have h1 := heq tf ⟨ht0.le, le_rfl⟩
      rw [h1, w.assembleGeneralSolution_comp_E]
      exact w.Pi1Tilde_final tf
    · intro xa xb r hr
      have hfull := w.assembleGeneralSolution_isFullWeakDRE ht0 hZ2c hZ4c hZ2 hZ4
      have hd := hfull.2.2.2.2 xa xb hr
      have hr_eq : Zop r = w.assembleGeneralSolution tf Z2 Z4 r := heq r hr
      have hd_congr : HasDerivWithinAt (fun t ↦ ⟪sys.E xa, Zop t (sys.E xb)⟫)
          (-⟪sys.E xa, w.assembleGeneralSolution tf Z2 Z4 r (sys.A xb)⟫
           - ⟪sys.A xa, w.assembleGeneralSolution tf Z2 Z4 r (sys.E xb)⟫
           + ⟪sys.E xa, w.assembleGeneralSolution tf Z2 Z4 r
               (sys.B (w.RInv (sys.B.adjoint
                 (w.assembleGeneralSolution tf Z2 Z4 r (sys.E xb)))))⟫
           + ⟪sys.E xa, w.assembleGeneralSolution tf Z2 Z4 r
               (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde xb))))⟫
           - ⟪(xa : X), w.Q (sys.PX1 xb)⟫)
          (Icc t0 tf) r := by
        refine hd.congr (fun t ht ↦ ?_) ?_
        · rw [heq t ht]
        · rw [hr_eq]
      rw [hr_eq]
      exact hd_congr

/-- **Theorem 4.7(2) (Feedback optimal control via any coupled DRE solution, equation (4.35))**:
for any solution `Z` of `IsFullWeakDRE` and any `t ∈ [t₀, t_f]`,
$$u^{opt}(t) = -R^{-1} B^\dagger \bigl(\tilde{\Pi}_0 + Z(t) E\bigr) x^{opt}(t).$$ -/
theorem optControl_eq_fullWeakDRE_feedback (w : QuadraticWeights sys) (xi : X)
    {Zop : ℝ → Z →L[ℝ] Z} {t0 t tf : ℝ}
    (hZ : w.IsFullWeakDRE Zop t0 tf) (h0 : t0 ≤ t) (hf : t ≤ tf) :
    w.optControl xi t0 tf t =
      -(w.RInv (sys.B.adjoint
        (w.Pi0Tilde (w.optState xi t0 tf t) + Zop t (sys.E (w.optState xi t0 tf t))))) := by
  have hZE := DFunLike.congr_fun (w.fullWeakDRE_comp_E_eq hZ ⟨h0, hf⟩) (w.optState xi t0 tf t)
  simp only [ContinuousLinearMap.comp_apply] at hZE
  rw [hZE]
  exact w.optControl_eq_noProjection_feedback xi h0 hf

/-- **Theorem 4.7(2) (Minimum cost via any coupled DRE solution, equation (4.36))**:
for any solution `Z` of `IsFullWeakDRE`,
$$J(x_i, u^{opt}(\cdot; x_i, t_0, t_f); t_0, t_f)
  = \langle E x_i, Z(t_0) E x_i \rangle_Z.$$ -/
theorem cost_optControl_eq_fullWeakDRE (w : QuadraticWeights sys) (xi : X)
    {Zop : ℝ → Z →L[ℝ] Z} {t0 tf : ℝ}
    (hZ : w.IsFullWeakDRE Zop t0 tf) :
    w.cost xi (w.optControl xi t0 tf) t0 tf =
      ⟪sys.E xi, Zop t0 (sys.E xi)⟫ := by
  have hZE := DFunLike.congr_fun (w.fullWeakDRE_comp_E_eq hZ ⟨le_rfl, hZ.1.le⟩) xi
  simp only [ContinuousLinearMap.comp_apply] at hZE
  rw [hZE]
  exact w.cost_optControl_eq_Pi1Tilde xi hZ.1.le

end QuadraticWeights

end RadialPDAE

end Papers.arxiv_2404_03766
