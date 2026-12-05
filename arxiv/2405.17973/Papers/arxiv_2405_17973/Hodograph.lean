module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Kaptsov, "Symmetries of linear and
   nonlinear partial differential equations", arXiv:2405.17973 (v1),
   https://arxiv.org/abs/2405.17973v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_17973/README.md.
-/

public import TauCeti.Analysis.Calculus.InverseFunctionTheorem
public import Papers.arxiv_2405_17973.GasDynamics

/-!
# Hodograph Inversion and Equivalence of Systems (8) and (9)

This module formalizes the hodograph coordinate inversion and the PDE equivalence between the
nonlinear stationary gas dynamics system (8) and the linear hodograph system (9) in Section 3 of
Oleg Kaptsov, *Symmetries of linear and nonlinear partial
differential equations* (`arXiv:2405.17973v1`):

* Smooth local hodograph charts `HodographPair Ω_xy Ω_uv` pairing velocity fields
  `(u(x, y), v(x, y))` on `Ω_xy` with inverse position maps `(x(u, v), y(u, v))` on `Ω_uv`,
  together with local Inverse Function Theorem existence via
  `TauCeti.ContDiffOn.exists_openPartialHomeomorph` whenever the Jacobian is nonzero
  (`exists_local_hodographPair_of_hodographJacobian_ne_zero`,
  `exists_local_hodographPair_of_velocityJacobian_ne_zero`).
* Chain rule and exact hodograph derivative formulas `x_u = v_y / J`, `x_v = -u_y / J`,
  `y_u = -v_x / J`, `y_v = u_x / J` (`HodographPair.hodograph_deriv_formulas`), where
  `J = u_x v_y - u_y v_x` (`velocityJacobian`).
* Equivalence of the nonlinear stationary gas dynamics system (8) and the linear
  hodograph system (9) under a `HodographPair`
  (`HodographPair.gasDynamics_iff_hodograph`).

Physical-space symmetry formulas (Equations (12)–(13)), solution
generation for (8), direct nonlinear symmetries of (8), and non-vacuity witnesses live in
`Papers.arxiv_2405_17973.PhysicalSymmetries`.

## Main declarations

* `Papers.arxiv_2405_17973.pairToAmbient`,
  `Papers.arxiv_2405_17973.velocityJacobian`,
  `Papers.arxiv_2405_17973.hodographJacobian`: planar assembly and Jacobians.
* `Papers.arxiv_2405_17973.HodographPair`,
  `Papers.arxiv_2405_17973.HodographPair.chainRule_entries`,
  `Papers.arxiv_2405_17973.HodographPair.hodograph_deriv_formulas`,
  `Papers.arxiv_2405_17973.HodographPair.gasDynamics_iff_hodograph`: hodograph inversion and PDE
  equivalence.
* `Papers.arxiv_2405_17973.exists_local_hodographPair_of_hodographJacobian_ne_zero`,
  `Papers.arxiv_2405_17973.exists_local_hodographPair_of_velocityJacobian_ne_zero`: local IFT
  existence of `HodographPair`.

## Source correspondence

* `main.tex` (`arXiv:2405.17973v1`), Section 3, lines 183–187 and
  206–210: hodograph linear system (9) and hodograph derivative formulas
  `x_u = v_y / J`, `x_v = -u_y / J`, `y_u = -v_x / J`, `y_v = u_x / J`.

## Formalization Notes

* None.
-/

public noncomputable section

open Finset TopologicalSpace
open scoped ContDiff

namespace Papers.arxiv_2405_17973

section HodographInversion

/-- Assemble a pair of smooth scalar maps `f : Fin 2 → SmoothMap Ω ℝ` into an ambient map
`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` on `Ω`. -/
def pairToAmbient {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (f : Fin 2 → SmoothMap Ω ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 ((f idx0).extend p) ((f idx1).extend p)

@[simp]
theorem pairToAmbient_mem {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (f : Fin 2 → SmoothMap Ω ℝ) (p : Ω) :
    pairToAmbient f p.1 = vec2 (f idx0 p) (f idx1 p) := by
  simp [pairToAmbient]

theorem contDiffOn_pairToAmbient {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (f : Fin 2 → SmoothMap Ω ℝ) :
    ContDiffOn ℝ ∞ (pairToAmbient f) Ω := by
  let e0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single idx0 1)
  let e1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single idx1 1)
  have hsum : pairToAmbient f = fun z ↦ e0 ((f idx0).extend z) + e1 ((f idx1).extend z) := by
    ext z i
    fin_cases i <;>
      simp [pairToAmbient, vec2_ofLp_zero, vec2_ofLp_one, e0, e1, idx0_def, idx1_def]
  rw [hsum]
  exact (e0.contDiff.comp_contDiffOn (f idx0).contDiffOn_extend).add
    (e1.contDiff.comp_contDiffOn (f idx1).contDiffOn_extend)

/-- Velocity Jacobian `J = ∂(u, v)/∂(x, y) = u_x v_y - u_y v_x` (line 209). -/
def velocityJacobian {Ω_xy : Opens (EuclideanSpace ℝ (Fin 2))}
    (uv : Fin 2 → SmoothMap Ω_xy ℝ) : SmoothMap Ω_xy ℝ :=
  partialDeriv Ω_xy idx0 (uv idx0) * partialDeriv Ω_xy idx1 (uv idx1) -
    partialDeriv Ω_xy idx1 (uv idx0) * partialDeriv Ω_xy idx0 (uv idx1)

@[simp]
theorem velocityJacobian_apply {Ω_xy : Opens (EuclideanSpace ℝ (Fin 2))}
    (uv : Fin 2 → SmoothMap Ω_xy ℝ) (p : Ω_xy) :
    velocityJacobian uv p =
      partialDeriv Ω_xy idx0 (uv idx0) p * partialDeriv Ω_xy idx1 (uv idx1) p -
        partialDeriv Ω_xy idx1 (uv idx0) p * partialDeriv Ω_xy idx0 (uv idx1) p := by
  rfl

/-- Hodograph Jacobian `∂(x, y)/∂(u, v) = x_u y_v - x_v y_u`. -/
def hodographJacobian {Ω_uv : Opens (EuclideanSpace ℝ (Fin 2))}
    (xy : Fin 2 → SmoothMap Ω_uv ℝ) : SmoothMap Ω_uv ℝ :=
  partialDeriv Ω_uv idx0 (xy idx0) * partialDeriv Ω_uv idx1 (xy idx1) -
    partialDeriv Ω_uv idx1 (xy idx0) * partialDeriv Ω_uv idx0 (xy idx1)

@[simp]
theorem hodographJacobian_apply {Ω_uv : Opens (EuclideanSpace ℝ (Fin 2))}
    (xy : Fin 2 → SmoothMap Ω_uv ℝ) (q : Ω_uv) :
    hodographJacobian xy q =
      partialDeriv Ω_uv idx0 (xy idx0) q * partialDeriv Ω_uv idx1 (xy idx1) q -
        partialDeriv Ω_uv idx1 (xy idx0) q * partialDeriv Ω_uv idx0 (xy idx1) q := by
  rfl

/-- Two-sided smooth hodograph chart pairing a velocity field `uv : Fin 2 → SmoothMap Ω_xy ℝ` on
an open physical domain `Ω_xy` with its inverse hodograph map `xy : Fin 2 → SmoothMap Ω_uv ℝ` on
an open hodograph domain `Ω_uv`. -/
structure HodographPair (Ω_xy Ω_uv : Opens (EuclideanSpace ℝ (Fin 2))) where
  /-- Velocity components `(u(x, y), v(x, y))` on `Ω_xy`. -/
  uv : Fin 2 → SmoothMap Ω_xy ℝ
  /-- Inverse position components `(x(u, v), y(u, v))` on `Ω_uv`. -/
  xy : Fin 2 → SmoothMap Ω_uv ℝ
  /-- `uv` maps `Ω_xy` into `Ω_uv`. -/
  mapsTo_uv : Set.MapsTo (pairToAmbient uv) Ω_xy Ω_uv
  /-- `xy` maps `Ω_uv` into `Ω_xy`. -/
  mapsTo_xy : Set.MapsTo (pairToAmbient xy) Ω_uv Ω_xy
  /-- Left inverse identity `xy(uv(p)) = p` on `Ω_xy`. -/
  left_inv : ∀ p : Ω_xy, pairToAmbient xy (pairToAmbient uv p.1) = p.1
  /-- Right inverse identity `uv(xy(q)) = q` on `Ω_uv`. -/
  right_inv : ∀ q : Ω_uv, pairToAmbient uv (pairToAmbient xy q.1) = q.1

namespace HodographPair

variable {Ω_xy Ω_uv : Opens (EuclideanSpace ℝ (Fin 2))}

/-- Point in `Ω_uv` corresponding to `p : Ω_xy` under `hp : HodographPair Ω_xy Ω_uv`. -/
def toUV (hp : HodographPair Ω_xy Ω_uv) (p : Ω_xy) : Ω_uv :=
  ⟨pairToAmbient hp.uv p.1, hp.mapsTo_uv p.2⟩

/-- Point in `Ω_xy` corresponding to `q : Ω_uv` under `hp : HodographPair Ω_xy Ω_uv`. -/
def toXY (hp : HodographPair Ω_xy Ω_uv) (q : Ω_uv) : Ω_xy :=
  ⟨pairToAmbient hp.xy q.1, hp.mapsTo_xy q.2⟩

@[simp]
theorem coe_toUV (hp : HodographPair Ω_xy Ω_uv) (p : Ω_xy) :
    (hp.toUV p).1 = pairToAmbient hp.uv p.1 := by
  rfl

@[simp]
theorem coe_toXY (hp : HodographPair Ω_xy Ω_uv) (q : Ω_uv) :
    (hp.toXY q).1 = pairToAmbient hp.xy q.1 := by
  rfl

/-- Symmetry of `HodographPair` swapping physical and hodograph coordinates. -/
def symm (hp : HodographPair Ω_xy Ω_uv) : HodographPair Ω_uv Ω_xy where
  uv := hp.xy
  xy := hp.uv
  mapsTo_uv := hp.mapsTo_xy
  mapsTo_xy := hp.mapsTo_uv
  left_inv := hp.right_inv
  right_inv := hp.left_inv

@[simp]
theorem toXY_toUV (hp : HodographPair Ω_xy Ω_uv) (p : Ω_xy) :
    hp.toXY (hp.toUV p) = p := by
  ext1
  exact hp.left_inv p

@[simp]
theorem toUV_toXY (hp : HodographPair Ω_xy Ω_uv) (q : Ω_uv) :
    hp.toUV (hp.toXY q) = q := by
  ext1
  exact hp.right_inv q

@[simp]
theorem xy_toUV_zero (hp : HodographPair Ω_xy Ω_uv) (p : Ω_xy) :
    hp.xy idx0 (hp.toUV p) = p.1.ofLp idx0 := by
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp idx0) (hp.left_inv p)
  have hmem : pairToAmbient hp.uv p.1 ∈ Ω_uv := hp.mapsTo_uv p.2
  have heq : (hp.xy idx0).extend (pairToAmbient hp.uv p.1) = hp.xy idx0 (hp.toUV p) :=
    (hp.xy idx0).extend_apply_of_mem hmem
  change (vec2 ((hp.xy idx0).extend (pairToAmbient hp.uv p.1))
    ((hp.xy idx1).extend (pairToAmbient hp.uv p.1))).ofLp idx0 = p.1.ofLp idx0 at h
  rw [vec2_ofLp_zero, heq] at h
  exact h

@[simp]
theorem xy_toUV_one (hp : HodographPair Ω_xy Ω_uv) (p : Ω_xy) :
    hp.xy idx1 (hp.toUV p) = p.1.ofLp idx1 := by
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp idx1) (hp.left_inv p)
  have hmem : pairToAmbient hp.uv p.1 ∈ Ω_uv := hp.mapsTo_uv p.2
  have heq : (hp.xy idx1).extend (pairToAmbient hp.uv p.1) = hp.xy idx1 (hp.toUV p) :=
    (hp.xy idx1).extend_apply_of_mem hmem
  change (vec2 ((hp.xy idx0).extend (pairToAmbient hp.uv p.1))
    ((hp.xy idx1).extend (pairToAmbient hp.uv p.1))).ofLp idx1 = p.1.ofLp idx1 at h
  rw [vec2_ofLp_one, heq] at h
  exact h

@[simp]
theorem uv_toXY_zero (hp : HodographPair Ω_xy Ω_uv) (q : Ω_uv) :
    hp.uv idx0 (hp.toXY q) = q.1.ofLp idx0 := by
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp idx0) (hp.right_inv q)
  have hmem : pairToAmbient hp.xy q.1 ∈ Ω_xy := hp.mapsTo_xy q.2
  have heq : (hp.uv idx0).extend (pairToAmbient hp.xy q.1) = hp.uv idx0 (hp.toXY q) :=
    (hp.uv idx0).extend_apply_of_mem hmem
  change (vec2 ((hp.uv idx0).extend (pairToAmbient hp.xy q.1))
    ((hp.uv idx1).extend (pairToAmbient hp.xy q.1))).ofLp idx0 = q.1.ofLp idx0 at h
  rw [vec2_ofLp_zero, heq] at h
  exact h

@[simp]
theorem uv_toXY_one (hp : HodographPair Ω_xy Ω_uv) (q : Ω_uv) :
    hp.uv idx1 (hp.toXY q) = q.1.ofLp idx1 := by
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp idx1) (hp.right_inv q)
  have hmem : pairToAmbient hp.xy q.1 ∈ Ω_xy := hp.mapsTo_xy q.2
  have heq : (hp.uv idx1).extend (pairToAmbient hp.xy q.1) = hp.uv idx1 (hp.toXY q) :=
    (hp.uv idx1).extend_apply_of_mem hmem
  change (vec2 ((hp.uv idx0).extend (pairToAmbient hp.xy q.1))
    ((hp.uv idx1).extend (pairToAmbient hp.xy q.1))).ofLp idx1 = q.1.ofLp idx1 at h
  rw [vec2_ofLp_one, heq] at h
  exact h

theorem hasFDerivAt_pairToAmbient {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (f : Fin 2 → SmoothMap Ω ℝ) (p : Ω) :
    HasFDerivAt (pairToAmbient f)
      ((partialDeriv Ω idx0 (f idx0) p) •
          (EuclideanSpace.proj idx0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
            (EuclideanSpace.single idx0 1) +
        (partialDeriv Ω idx1 (f idx0) p) •
          (EuclideanSpace.proj idx1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
            (EuclideanSpace.single idx0 1) +
        (partialDeriv Ω idx0 (f idx1) p) •
          (EuclideanSpace.proj idx0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
            (EuclideanSpace.single idx1 1) +
        (partialDeriv Ω idx1 (f idx1) p) •
          (EuclideanSpace.proj idx1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
            (EuclideanSpace.single idx1 1))
      p.1 := by
  let f0 := (f idx0).extend
  let f1 := (f idx1).extend
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj idx0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj idx1
  have hf0 : HasFDerivAt f0 (fderiv ℝ f0 p.1) p.1 :=
    (((f idx0).contDiffAt_extend p.2).differentiableAt (by simp)).hasFDerivAt
  have hf1 : HasFDerivAt f1 (fderiv ℝ f1 p.1) p.1 :=
    (((f idx1).contDiffAt_extend p.2).differentiableAt (by simp)).hasFDerivAt
  have hexp0 : fderiv ℝ f0 p.1 =
      (partialDeriv Ω idx0 (f idx0) p) • p0 +
        (partialDeriv Ω idx1 (f idx0) p) • p1 := by
    ext w
    have hw : w = (w.ofLp idx0) • EuclideanSpace.single idx0 1 +
        (w.ofLp idx1) • EuclideanSpace.single idx1 1 := by
      ext i; fin_cases i <;> simp [idx0_def, idx1_def]
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, partialDeriv_apply_eq_fderiv, partialDeriv_apply_eq_fderiv]
    simp [f0, p0, p1, mul_comm]
  have hexp1 : fderiv ℝ f1 p.1 =
      (partialDeriv Ω idx0 (f idx1) p) • p0 +
        (partialDeriv Ω idx1 (f idx1) p) • p1 := by
    ext w
    have hw : w = (w.ofLp idx0) • EuclideanSpace.single idx0 1 +
        (w.ofLp idx1) • EuclideanSpace.single idx1 1 := by
      ext i; fin_cases i <;> simp [idx0_def, idx1_def]
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, partialDeriv_apply_eq_fderiv, partialDeriv_apply_eq_fderiv]
    simp [f1, p0, p1, mul_comm]
  let e0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single idx0 1)
  let e1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single idx1 1)
  have hsum : pairToAmbient f = fun z ↦ e0 (f0 z) + e1 (f1 z) := by
    ext z i
    fin_cases i <;>
      simp [pairToAmbient, vec2_ofLp_zero, vec2_ofLp_one, e0, e1, f0, f1, idx0_def, idx1_def]
  rw [hsum]
  have hcomb := (e0.hasFDerivAt.comp p.1 hf0).add (e1.hasFDerivAt.comp p.1 hf1)
  refine hcomb.congr_fderiv ?_
  ext w i
  rw [hexp0, hexp1]
  fin_cases i <;> simp [e0, e1, p0, p1, idx0_def, idx1_def, mul_comm]

/-- Chain-rule matrix entries between `uv` at `p : Ω_xy` and `xy` at `q = hp.toUV p : Ω_uv`:
`x_u u_x + x_v v_x = 1`, `x_u u_y + x_v v_y = 0`,
`y_u u_x + y_v v_x = 0`, `y_u u_y + y_v v_y = 1`. -/
theorem chainRule_entries (hp : HodographPair Ω_xy Ω_uv) (p : Ω_xy) :
    let q := hp.toUV p
    let ux := partialDeriv Ω_xy idx0 (hp.uv idx0) p
    let uy := partialDeriv Ω_xy idx1 (hp.uv idx0) p
    let vx := partialDeriv Ω_xy idx0 (hp.uv idx1) p
    let vy := partialDeriv Ω_xy idx1 (hp.uv idx1) p
    let xu := partialDeriv Ω_uv idx0 (hp.xy idx0) q
    let xv := partialDeriv Ω_uv idx1 (hp.xy idx0) q
    let yu := partialDeriv Ω_uv idx0 (hp.xy idx1) q
    let yv := partialDeriv Ω_uv idx1 (hp.xy idx1) q
    xu * ux + xv * vx = 1 ∧
      xu * uy + xv * vy = 0 ∧
      yu * ux + yv * vx = 0 ∧
      yu * uy + yv * vy = 1 := by
  intro q ux uy vx vy xu xv yu yv
  have huv := hasFDerivAt_pairToAmbient hp.uv p
  have hxy := hasFDerivAt_pairToAmbient hp.xy q
  have hcomp := hxy.comp p.1 huv
  have hev : (pairToAmbient hp.xy ∘ pairToAmbient hp.uv) =ᶠ[nhds p.1] id := by
    filter_upwards [Ω_xy.isOpen.mem_nhds p.2] with z hz
    exact hp.left_inv ⟨z, hz⟩
  have hid : HasFDerivAt (pairToAmbient hp.xy ∘ pairToAmbient hp.uv)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) p.1 :=
    (hasFDerivAt_id p.1).congr_of_eventuallyEq hev
  have heq := hcomp.unique hid
  have h00 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    (L (EuclideanSpace.single idx0 1)).ofLp idx0) heq
  have h01 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    (L (EuclideanSpace.single idx1 1)).ofLp idx0) heq
  have h10 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    (L (EuclideanSpace.single idx0 1)).ofLp idx1) heq
  have h11 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    (L (EuclideanSpace.single idx1 1)).ofLp idx1) heq
  simp [idx0_def, idx1_def] at h00 h01 h10 h11
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [xu, ux, xv, vx, partialDeriv_apply, idx0_def, idx1_def] at *
    linarith
  · simp only [xu, uy, xv, vy, partialDeriv_apply, idx0_def, idx1_def] at *
    linarith
  · simp only [yu, ux, yv, vx, partialDeriv_apply, idx0_def, idx1_def] at *
    linarith
  · simp only [yu, uy, yv, vy, partialDeriv_apply, idx0_def, idx1_def] at *
    linarith

/-- Determinant product `hodographJacobian hp.xy (hp.toUV p) * velocityJacobian hp.uv p = 1`. -/
theorem jacobian_mul_hodographJacobian (hp : HodographPair Ω_xy Ω_uv) (p : Ω_xy) :
    hodographJacobian hp.xy (hp.toUV p) * velocityJacobian hp.uv p = 1 := by
  obtain ⟨e1, e2, e3, e4⟩ := hp.chainRule_entries p
  rw [hodographJacobian_apply, velocityJacobian_apply]
  let xu := partialDeriv Ω_uv idx0 (hp.xy idx0) (hp.toUV p)
  let xv := partialDeriv Ω_uv idx1 (hp.xy idx0) (hp.toUV p)
  let yu := partialDeriv Ω_uv idx0 (hp.xy idx1) (hp.toUV p)
  let yv := partialDeriv Ω_uv idx1 (hp.xy idx1) (hp.toUV p)
  let ux := partialDeriv Ω_xy idx0 (hp.uv idx0) p
  let uy := partialDeriv Ω_xy idx1 (hp.uv idx0) p
  let vx := partialDeriv Ω_xy idx0 (hp.uv idx1) p
  let vy := partialDeriv Ω_xy idx1 (hp.uv idx1) p
  change (xu * yv - xv * yu) * (ux * vy - uy * vx) = 1
  have hdet : (xu * yv - xv * yu) * (ux * vy - uy * vx) =
      (xu * ux + xv * vx) * (yu * uy + yv * vy) -
        (xu * uy + xv * vy) * (yu * ux + yv * vx) := by
    ring
  rw [hdet, e1, e2, e3, e4]
  norm_num

/-- The velocity Jacobian `J = u_x v_y - u_y v_x` is everywhere nonzero on a `HodographPair`. -/
theorem velocityJacobian_ne_zero (hp : HodographPair Ω_xy Ω_uv) (p : Ω_xy) :
    velocityJacobian hp.uv p ≠ 0 := by
  intro hzero
  have h1 := hp.jacobian_mul_hodographJacobian p
  rw [hzero, mul_zero] at h1
  exact zero_ne_one h1

/-- **Hodograph derivative formulas** (lines 207–209):
`x_u = v_y / J`, `x_v = -u_y / J`, `y_u = -v_x / J`, `y_v = u_x / J`, where
`J = u_x v_y - u_y v_x ≠ 0`. -/
theorem hodograph_deriv_formulas (hp : HodographPair Ω_xy Ω_uv) (p : Ω_xy) :
    let q := hp.toUV p
    let J := velocityJacobian hp.uv p
    partialDeriv Ω_uv idx0 (hp.xy idx0) q = partialDeriv Ω_xy idx1 (hp.uv idx1) p / J ∧
      partialDeriv Ω_uv idx1 (hp.xy idx0) q = -partialDeriv Ω_xy idx1 (hp.uv idx0) p / J ∧
      partialDeriv Ω_uv idx0 (hp.xy idx1) q = -partialDeriv Ω_xy idx0 (hp.uv idx1) p / J ∧
      partialDeriv Ω_uv idx1 (hp.xy idx1) q = partialDeriv Ω_xy idx0 (hp.uv idx0) p / J := by
  obtain ⟨e1, e2, e3, e4⟩ := hp.chainRule_entries p
  dsimp only at e1 e2 e3 e4 ⊢
  have hJ : velocityJacobian hp.uv p ≠ 0 := hp.velocityJacobian_ne_zero p
  have hJdef : velocityJacobian hp.uv p =
      partialDeriv Ω_xy idx0 (hp.uv idx0) p * partialDeriv Ω_xy idx1 (hp.uv idx1) p -
        partialDeriv Ω_xy idx1 (hp.uv idx0) p * partialDeriv Ω_xy idx0 (hp.uv idx1) p := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff hJ, hJdef]
    linear_combination
      partialDeriv Ω_xy idx1 (hp.uv idx1) p * e1 -
        partialDeriv Ω_xy idx0 (hp.uv idx1) p * e2
  · rw [eq_div_iff hJ, hJdef]
    linear_combination
      -partialDeriv Ω_xy idx1 (hp.uv idx0) p * e1 +
        partialDeriv Ω_xy idx0 (hp.uv idx0) p * e2
  · rw [eq_div_iff hJ, hJdef]
    linear_combination
      partialDeriv Ω_xy idx1 (hp.uv idx1) p * e3 -
        partialDeriv Ω_xy idx0 (hp.uv idx1) p * e4
  · rw [eq_div_iff hJ, hJdef]
    linear_combination
      -partialDeriv Ω_xy idx1 (hp.uv idx0) p * e3 +
        partialDeriv Ω_xy idx0 (hp.uv idx0) p * e4

/-- **Equivalence of nonlinear gas dynamics (8) and linear hodograph equations (9)**
(lines 176–187, 206–210): Under a smooth `HodographPair`, `uv` satisfies the nonlinear stationary
gas dynamics system (8) on `Ω_xy` if and only if `xy` satisfies the linear hodograph
PDE system (9) on `Ω_uv`. -/
theorem gasDynamics_iff_hodograph (bs : BernoulliSoundSpeed) (hp : HodographPair Ω_xy Ω_uv) :
    IsGasDynamicsSolution bs hp.uv ↔
      IsLinearPdeSolution (hodographOperator bs Ω_uv) hp.xy := by
  rw [isLinearPdeSolution_iff, isGasDynamicsSolution_iff]
  constructor
  · intro hGD
    ext i q
    let p := hp.toXY q
    have hqp : hp.toUV p = q := hp.toUV_toXY q
    obtain ⟨hx_u, hx_v, hy_u, hy_v⟩ := hp.hodograph_deriv_formulas p
    rw [hqp] at hx_u hx_v hy_u hy_v
    have hJ : velocityJacobian hp.uv p ≠ 0 := hp.velocityJacobian_ne_zero p
    obtain ⟨hGD1, hGD2⟩ := hGD p
    have hu_eq : hp.uv idx0 p = q.1.ofLp idx0 := hp.uv_toXY_zero q
    have hv_eq : hp.uv idx1 p = q.1.ofLp idx1 := hp.uv_toXY_one q
    fin_cases i
    · change (hodographOperator bs Ω_uv).apply hp.xy idx0 q = 0
      rw [hodographOperator_apply_zero]
      change partialDeriv Ω_uv idx1 (hp.xy idx0) q - partialDeriv Ω_uv idx0 (hp.xy idx1) q = 0
      rw [hx_v, hy_u]
      field_simp [hJ]
      linarith
    · change (hodographOperator bs Ω_uv).apply hp.xy idx1 q = 0
      rw [hodographOperator_apply_one]
      change ((uCoord Ω_uv q) ^ 2 - bs.cSqSmoothMap Ω_uv q) *
          partialDeriv Ω_uv idx1 (hp.xy idx1) q -
        2 * uCoord Ω_uv q * vCoord Ω_uv q * partialDeriv Ω_uv idx1 (hp.xy idx0) q +
        ((vCoord Ω_uv q) ^ 2 - bs.cSqSmoothMap Ω_uv q) *
          partialDeriv Ω_uv idx0 (hp.xy idx0) q = 0
      rw [uCoord_apply, vCoord_apply, BernoulliSoundSpeed.cSqSmoothMap_apply,
        hx_u, hx_v, hy_v, ← hu_eq, ← hv_eq]
      field_simp [hJ]
      linarith
  · intro hHod p
    let q := hp.toUV p
    obtain ⟨hx_u, hx_v, hy_u, hy_v⟩ := hp.hodograph_deriv_formulas p
    have hJ : velocityJacobian hp.uv p ≠ 0 := hp.velocityJacobian_ne_zero p
    have h0 : (hodographOperator bs Ω_uv).apply hp.xy idx0 q = 0 := by
      rw [hHod]; rfl
    have h1 : (hodographOperator bs Ω_uv).apply hp.xy idx1 q = 0 := by
      rw [hHod]; rfl
    rw [hodographOperator_apply_zero] at h0
    rw [hodographOperator_apply_one] at h1
    have h0_val :
        partialDeriv Ω_uv idx1 (hp.xy idx0) q - partialDeriv Ω_uv idx0 (hp.xy idx1) q = 0 := h0
    have h1_val :
        ((uCoord Ω_uv q) ^ 2 - bs.cSqSmoothMap Ω_uv q) * partialDeriv Ω_uv idx1 (hp.xy idx1) q -
          2 * uCoord Ω_uv q * vCoord Ω_uv q * partialDeriv Ω_uv idx1 (hp.xy idx0) q +
          ((vCoord Ω_uv q) ^ 2 - bs.cSqSmoothMap Ω_uv q) * partialDeriv Ω_uv idx0 (hp.xy idx0) q =
        0 := h1
    rw [uCoord_apply, vCoord_apply, BernoulliSoundSpeed.cSqSmoothMap_apply] at h1_val
    have hu_eq : q.1.ofLp idx0 = hp.uv idx0 p := by
      change (pairToAmbient hp.uv p.1).ofLp idx0 = hp.uv idx0 p
      rw [pairToAmbient_mem, vec2_ofLp_zero]
    have hv_eq : q.1.ofLp idx1 = hp.uv idx1 p := by
      change (pairToAmbient hp.uv p.1).ofLp idx1 = hp.uv idx1 p
      rw [pairToAmbient_mem, vec2_ofLp_one]
    rw [hx_v, hy_u] at h0_val
    rw [hx_u, hx_v, hy_v, hu_eq, hv_eq] at h1_val
    constructor
    · have h0' := congrArg (· * velocityJacobian hp.uv p) h0_val
      field_simp [hJ] at h0'
      linarith
    · have h1' := congrArg (· * velocityJacobian hp.uv p) h1_val
      field_simp [hJ] at h1'
      linarith

end HodographPair

/-- **Local Inverse Function Theorem construction of `HodographPair`** from a hodograph map
`xy : Fin 2 → SmoothMap Ω_uv ℝ` with `hodographJacobian xy q₀ ≠ 0`, powered by
`TauCeti.ContDiffOn.exists_openPartialHomeomorph`. -/
theorem exists_local_hodographPair_of_hodographJacobian_ne_zero
    {Ω_uv : Opens (EuclideanSpace ℝ (Fin 2))}
    (xy : Fin 2 → SmoothMap Ω_uv ℝ) (q₀ : Ω_uv)
    (hJac : hodographJacobian xy q₀ ≠ 0) :
    ∃ (Ω_xy' Ω_uv' : Opens (EuclideanSpace ℝ (Fin 2))) (hle : Ω_uv' ≤ Ω_uv)
      (hp : HodographPair Ω_xy' Ω_uv'),
      q₀.1 ∈ Ω_uv' ∧
      (∀ i : Fin 2, hp.xy i = SmoothMap.restrictCLM ℝ hle (xy i)) := by
  let xu := partialDeriv Ω_uv idx0 (xy idx0) q₀
  let xv := partialDeriv Ω_uv idx1 (xy idx0) q₀
  let yu := partialDeriv Ω_uv idx0 (xy idx1) q₀
  let yv := partialDeriv Ω_uv idx1 (xy idx1) q₀
  let det := xu * yv - xv * yu
  have hdet : det ≠ 0 := hJac
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj idx0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj idx1
  let L_fwd : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    xu • p0.smulRight (EuclideanSpace.single idx0 1) +
      xv • p1.smulRight (EuclideanSpace.single idx0 1) +
      yu • p0.smulRight (EuclideanSpace.single idx1 1) +
      yv • p1.smulRight (EuclideanSpace.single idx1 1)
  let L_inv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (yv / det) • p0.smulRight (EuclideanSpace.single idx0 1) +
      (-xv / det) • p1.smulRight (EuclideanSpace.single idx0 1) +
      (-yu / det) • p0.smulRight (EuclideanSpace.single idx1 1) +
      (xu / det) • p1.smulRight (EuclideanSpace.single idx1 1)
  have L_fwd_0 : ∀ w : EuclideanSpace ℝ (Fin 2),
      (L_fwd w).ofLp idx0 = xu * w.ofLp idx0 + xv * w.ofLp idx1 := fun w ↦ by
    simp [L_fwd, p0, p1, idx0_def, idx1_def]
  have L_fwd_1 : ∀ w : EuclideanSpace ℝ (Fin 2),
      (L_fwd w).ofLp idx1 = yu * w.ofLp idx0 + yv * w.ofLp idx1 := fun w ↦ by
    simp [L_fwd, p0, p1, idx0_def, idx1_def]
  have L_inv_0 : ∀ w : EuclideanSpace ℝ (Fin 2),
      (L_inv w).ofLp idx0 = (yv / det) * w.ofLp idx0 + (-xv / det) * w.ofLp idx1 := fun w ↦ by
    simp [L_inv, p0, p1, idx0_def, idx1_def]
  have L_inv_1 : ∀ w : EuclideanSpace ℝ (Fin 2),
      (L_inv w).ofLp idx1 = (-yu / det) * w.ofLp idx0 + (xu / det) * w.ofLp idx1 := fun w ↦ by
    simp [L_inv, p0, p1, idx0_def, idx1_def]
  let f' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.equivOfInverse L_fwd L_inv
      (fun w ↦ by
        ext i
        fin_cases i
        · dsimp only
          change (L_inv (L_fwd w)).ofLp idx0 = w.ofLp idx0
          rw [L_inv_0, L_fwd_0, L_fwd_1]
          have : det = xu * yv - xv * yu := rfl
          field_simp [hdet]; ring
        · dsimp only
          change (L_inv (L_fwd w)).ofLp idx1 = w.ofLp idx1
          rw [L_inv_1, L_fwd_0, L_fwd_1]
          have : det = xu * yv - xv * yu := rfl
          field_simp [hdet]; ring)
      (fun w ↦ by
        ext i
        fin_cases i
        · dsimp only
          change (L_fwd (L_inv w)).ofLp idx0 = w.ofLp idx0
          rw [L_fwd_0, L_inv_0, L_inv_1]
          have : det = xu * yv - xv * yu := rfl
          field_simp [hdet]; ring
        · dsimp only
          change (L_fwd (L_inv w)).ofLp idx1 = w.ofLp idx1
          rw [L_fwd_1, L_inv_0, L_inv_1]
          have : det = xu * yv - xv * yu := rfl
          field_simp [hdet]; ring)
  have hf_fd : HasFDerivAt (pairToAmbient xy) (f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) q₀.1 := by
    simpa [f', L_fwd, p0, p1, xu, xv, yu, yv] using HodographPair.hasFDerivAt_pairToAmbient xy q₀
  have he : (f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) = fderiv ℝ (pairToAmbient xy) q₀.1 :=
    hf_fd.fderiv.symm
  obtain ⟨Θ, hΘ_coe, hq₀_src, hΘ_sub, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph (contDiffOn_pairToAmbient xy) Ω_uv.isOpen
      q₀.2 (by simp) he
  let Ω_uv' : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Θ.source, Θ.open_source⟩
  let Ω_xy' : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Θ.target, Θ.open_target⟩
  have hle : Ω_uv' ≤ Ω_uv := hΘ_sub
  let uv' : Fin 2 → SmoothMap Ω_xy' ℝ :=
    pair2
      (SmoothMap.ofContDiffOn (p0 ∘ Θ.symm) (p0.contDiff.comp_contDiffOn hΘ_symm))
      (SmoothMap.ofContDiffOn (p1 ∘ Θ.symm) (p1.contDiff.comp_contDiffOn hΘ_symm))
  let xy' : Fin 2 → SmoothMap Ω_uv' ℝ := fun i ↦ SmoothMap.restrictCLM ℝ hle (xy i)
  have hxy'_eq : ∀ q : Ω_uv', pairToAmbient xy' q.1 = Θ q.1 := by
    intro q
    ext i
    have hq_mem : q.1 ∈ Ω_uv := hle q.2
    fin_cases i
    · dsimp only
      change (vec2 ((xy' idx0).extend q.1) ((xy' idx1).extend q.1)).ofLp idx0 = (Θ q.1).ofLp idx0
      rw [vec2_ofLp_zero, SmoothMap.extend_coe, hΘ_coe]
      change (SmoothMap.restrictCLM ℝ hle (xy idx0) q) = (pairToAmbient xy q.1).ofLp idx0
      rw [SmoothMap.restrictCLM_apply, pairToAmbient, vec2_ofLp_zero,
        (xy idx0).extend_apply_of_mem hq_mem]
    · dsimp only
      change (vec2 ((xy' idx0).extend q.1) ((xy' idx1).extend q.1)).ofLp idx1 = (Θ q.1).ofLp idx1
      rw [vec2_ofLp_one, SmoothMap.extend_coe, hΘ_coe]
      change (SmoothMap.restrictCLM ℝ hle (xy idx1) q) = (pairToAmbient xy q.1).ofLp idx1
      rw [SmoothMap.restrictCLM_apply, pairToAmbient, vec2_ofLp_one,
        (xy idx1).extend_apply_of_mem hq_mem]
  have huv'_eq : ∀ p : Ω_xy', pairToAmbient uv' p.1 = Θ.symm p.1 := by
    intro p
    ext i
    fin_cases i <;>
      simp [pairToAmbient, uv', p0, p1, idx0_def, idx1_def]
  refine ⟨Ω_xy', Ω_uv', hle,
    { uv := uv'
      xy := xy'
      mapsTo_uv := fun p hp ↦ by
        rw [huv'_eq ⟨p, hp⟩]
        exact Θ.map_target hp
      mapsTo_xy := fun q hq ↦ by
        rw [hxy'_eq ⟨q, hq⟩]
        exact Θ.map_source hq
      left_inv := fun p ↦ by
        have h1 : pairToAmbient uv' p.1 = Θ.symm p.1 := huv'_eq p
        have h2 : Θ.symm p.1 ∈ Ω_uv' := Θ.map_target p.2
        rw [h1, hxy'_eq ⟨Θ.symm p.1, h2⟩]
        exact Θ.right_inv p.2
      right_inv := fun q ↦ by
        have h1 : pairToAmbient xy' q.1 = Θ q.1 := hxy'_eq q
        have h2 : Θ q.1 ∈ Ω_xy' := Θ.map_source q.2
        rw [h1, huv'_eq ⟨Θ q.1, h2⟩]
        exact Θ.left_inv q.2 },
    hq₀_src, fun i ↦ rfl⟩

/-- **Local Inverse Function Theorem construction of `HodographPair`** from a physical velocity
field `uv : Fin 2 → SmoothMap Ω_xy ℝ` with `velocityJacobian uv p₀ ≠ 0`. -/
theorem exists_local_hodographPair_of_velocityJacobian_ne_zero
    {Ω_xy : Opens (EuclideanSpace ℝ (Fin 2))}
    (uv : Fin 2 → SmoothMap Ω_xy ℝ) (p₀ : Ω_xy)
    (hJac : velocityJacobian uv p₀ ≠ 0) :
    ∃ (Ω_xy' Ω_uv' : Opens (EuclideanSpace ℝ (Fin 2))) (hle : Ω_xy' ≤ Ω_xy)
      (hp : HodographPair Ω_xy' Ω_uv'),
      p₀.1 ∈ Ω_xy' ∧
      (∀ i : Fin 2, hp.uv i = SmoothMap.restrictCLM ℝ hle (uv i)) := by
  obtain ⟨Ω_uv', Ω_xy', hle, hp, hp₀, hxy⟩ :=
    exists_local_hodographPair_of_hodographJacobian_ne_zero uv p₀ hJac
  exact ⟨Ω_xy', Ω_uv', hle, hp.symm, hp₀, hxy⟩

end HodographInversion

end Papers.arxiv_2405_17973
