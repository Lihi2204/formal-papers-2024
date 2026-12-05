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

public import Papers.arxiv_2405_17973.Hodograph

/-!
# Physical-Space Gas Dynamics Symmetries and Non-Vacuity Witnesses

This module completes the formalization of Section 3 of Oleg Kaptsov, *Symmetries of linear and
nonlinear partial differential equations* (`arXiv:2405.17973v1`):

* Physical-space transformation formulas `gasDynamicsTransformedX`, `gasDynamicsTransformedY`
  (Equations (12)–(13)), identification with `hodographFourParamSym`
  (`hodographFourParamSym_eq_physical`), invariance of nonlinear solutions
  (`transformed_isGasDynamicsSolution`), local IFT realization of transformed solutions
  (`exists_local_transformed_gasDynamicsSolution`), and arbitrary-order physical solution
  generation from `hodographSymmetrySeries` (`series_transformed_isGasDynamicsSolution`).
* Direct point symmetries and canonical prolonged symmetries (`gasDynamicsJetOp`,
  `admitsNonlinearCanonicalOperator_gasDynamics*`, `isGasDynamicsSolution_*`) of the nonlinear
  system (8) live in `Papers.arxiv_2405_17973.NonlinearGasSymmetries`.
* Concrete non-degenerate intended-domain witnesses (`quadSoundSpeed`, `quadHodographMap`, and
  `exists_nondegenerate_gasDynamics_hodographPair`) showing joint satisfiability of the Bernoulli
  integral, nonvanishing Jacobians, `HodographPair`, Equations (8)–(9), and transformed solutions
  from Equations (12)–(13).

## Main declarations

* `Papers.arxiv_2405_17973.gasDynamicsTransformedX`,
  `Papers.arxiv_2405_17973.gasDynamicsTransformedY`,
  `Papers.arxiv_2405_17973.hodographFourParamSym_eq_physical`,
  `Papers.arxiv_2405_17973.transformed_isGasDynamicsSolution`,
  `exists_local_transformed_gasDynamicsSolution`: Equations (12)–(13) and nonlinear gas dynamics
  solution generation.
* `Papers.arxiv_2405_17973.series_transformed_isGasDynamicsSolution`: arbitrary-order nonlinear
  solution generation from the iterated hodograph composition hierarchy.
* `Papers.arxiv_2405_17973.quadSoundSpeed`, `Papers.arxiv_2405_17973.quadHodographMap`,
  `Papers.arxiv_2405_17973.exists_nondegenerate_gasDynamics_hodographPair`: non-vacuity
  witnesses.

## Source correspondence

* `main.tex` (`arXiv:2405.17973v1`), Section 3, lines 188–190 and
  210–229: point symmetries of system (8), Equations (12)–(13),
  solution transformation (line 216), and arbitrary-order symmetries of (8) (lines 227–229).

## Formalization Notes

* None.
-/

public noncomputable section

open Finset TopologicalSpace
open scoped ContDiff

namespace Papers.arxiv_2405_17973

section PhysicalSpaceTransformations

/-- **Equation (13), `x̃`-component** (`\label{E4}`, lines 213–215): Physical-space transformed `x`
coordinate along a smooth velocity field `uv` with nonvanishing Jacobian `J = u_x v_y - u_y v_x`:
`x̃(x, y) = c₁ (-y + (v v_y + u u_y) / J) + c₂ x + c₃`. -/
def gasDynamicsTransformedX {Ω_xy : Opens (EuclideanSpace ℝ (Fin 2))}
    (c₁ c₂ c₃ : ℝ) (uv : Fin 2 → SmoothMap Ω_xy ℝ) (p : Ω_xy) : ℝ :=
  let x := p.1.ofLp idx0
  let y := p.1.ofLp idx1
  let u := uv idx0 p
  let v := uv idx1 p
  let uy := partialDeriv Ω_xy idx1 (uv idx0) p
  let vy := partialDeriv Ω_xy idx1 (uv idx1) p
  let J := velocityJacobian uv p
  c₁ * (-y + (v * vy + u * uy) / J) + c₂ * x + c₃

theorem gasDynamicsTransformedX_def {Ω_xy : Opens (EuclideanSpace ℝ (Fin 2))}
    (c₁ c₂ c₃ : ℝ) (uv : Fin 2 → SmoothMap Ω_xy ℝ) (p : Ω_xy) :
    gasDynamicsTransformedX c₁ c₂ c₃ uv p =
      c₁ * (-p.1.ofLp idx1 +
        (uv idx1 p * partialDeriv Ω_xy idx1 (uv idx1) p +
          uv idx0 p * partialDeriv Ω_xy idx1 (uv idx0) p) / velocityJacobian uv p) +
        c₂ * p.1.ofLp idx0 + c₃ := by
  rfl

/-- **Equation (13), `ỹ`-component** (`\label{E4}`, lines 213–215): Physical-space transformed `y`
coordinate along a smooth velocity field `uv` with nonvanishing Jacobian `J = u_x v_y - u_y v_x`:
`ỹ(x, y) = c₁ (x - (v v_x + u u_x) / J) + c₂ y + c₄`. -/
def gasDynamicsTransformedY {Ω_xy : Opens (EuclideanSpace ℝ (Fin 2))}
    (c₁ c₂ c₄ : ℝ) (uv : Fin 2 → SmoothMap Ω_xy ℝ) (p : Ω_xy) : ℝ :=
  let x := p.1.ofLp idx0
  let y := p.1.ofLp idx1
  let u := uv idx0 p
  let v := uv idx1 p
  let ux := partialDeriv Ω_xy idx0 (uv idx0) p
  let vx := partialDeriv Ω_xy idx0 (uv idx1) p
  let J := velocityJacobian uv p
  c₁ * (x - (v * vx + u * ux) / J) + c₂ * y + c₄

theorem gasDynamicsTransformedY_def {Ω_xy : Opens (EuclideanSpace ℝ (Fin 2))}
    (c₁ c₂ c₄ : ℝ) (uv : Fin 2 → SmoothMap Ω_xy ℝ) (p : Ω_xy) :
    gasDynamicsTransformedY c₁ c₂ c₄ uv p =
      c₁ * (p.1.ofLp idx0 -
        (uv idx1 p * partialDeriv Ω_xy idx0 (uv idx1) p +
          uv idx0 p * partialDeriv Ω_xy idx0 (uv idx0) p) / velocityJacobian uv p) +
        c₂ * p.1.ofLp idx1 + c₄ := by
  rfl

/-- **Theorem (Equivalence of Equations (10)–(11) and Equations (12)–(13))** (lines 206–215):
Along any `HodographPair`, evaluating `hodographFourParamSym` (Equation (11)) at
`q = hp.toUV p` equals `gasDynamicsTransformedX` and `gasDynamicsTransformedY` (Equations
(12)–(13)). -/
theorem hodographFourParamSym_eq_physical {Ω_xy Ω_uv : Opens (EuclideanSpace ℝ (Fin 2))}
    (hp : HodographPair Ω_xy Ω_uv) (c₁ c₂ c₃ c₄ : ℝ) (p : Ω_xy) :
    let q := hp.toUV p
    hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄ hp.xy idx0 q =
        gasDynamicsTransformedX c₁ c₂ c₃ hp.uv p ∧
      hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄ hp.xy idx1 q =
        gasDynamicsTransformedY c₁ c₂ c₄ hp.uv p := by
  obtain ⟨hx_u, hx_v, hy_u, hy_v⟩ := hp.hodograph_deriv_formulas p
  dsimp only at hx_u hx_v hy_u hy_v ⊢
  have hJ : velocityJacobian hp.uv p ≠ 0 := hp.velocityJacobian_ne_zero p
  have hx : hp.xy idx0 (hp.toUV p) = p.1.ofLp idx0 := hp.xy_toUV_zero p
  have hy : hp.xy idx1 (hp.toUV p) = p.1.ofLp idx1 := hp.xy_toUV_one p
  constructor
  · rw [hodographFourParamSym_apply_zero]
    simp [-mul_eq_mul_left_iff, gasDynamicsTransformedX_def, hx, hy, hx_u, hx_v]
    field_simp [hJ]
    ring
  · rw [hodographFourParamSym_apply_one]
    simp [-mul_eq_mul_left_iff, gasDynamicsTransformedY_def, hx, hy, hy_u, hy_v]
    field_simp [hJ]
    ring

/-- Compatibility of `hodographOperator` with restriction to an open subset `Ω_uv' ≤ Ω_uv`. -/
theorem hodographOperator_restrict (bs : BernoulliSoundSpeed)
    {Ω_uv' Ω_uv : Opens (EuclideanSpace ℝ (Fin 2))} (hle : Ω_uv' ≤ Ω_uv)
    (xy : Fin 2 → SmoothMap Ω_uv ℝ) (i : Fin 2) :
    (hodographOperator bs Ω_uv').apply (fun j ↦ SmoothMap.restrictCLM ℝ hle (xy j)) i =
      SmoothMap.restrictCLM ℝ hle ((hodographOperator bs Ω_uv).apply xy i) := by
  have hpd : ∀ (k : Fin 2) (f : SmoothMap Ω_uv ℝ),
      partialDeriv Ω_uv' k (SmoothMap.restrictCLM ℝ hle f) =
        SmoothMap.restrictCLM ℝ hle (partialDeriv Ω_uv k f) := by
    intro k f
    have hcomp := DFunLike.congr_fun
      (SmoothMap.lineDerivCLM_comp_restrictCLM ℝ hle (EuclideanSpace.single k 1)) f
    simpa [partialDeriv_def, SmoothMap.partialDerivCLM_def] using hcomp
  fin_cases i
  · change (hodographOperator bs Ω_uv').apply (fun j ↦ SmoothMap.restrictCLM ℝ hle (xy j)) idx0 =
      SmoothMap.restrictCLM ℝ hle ((hodographOperator bs Ω_uv).apply xy idx0)
    rw [hodographOperator_apply_zero, hodographOperator_apply_zero, hpd, hpd, map_sub]
  · change (hodographOperator bs Ω_uv').apply (fun j ↦ SmoothMap.restrictCLM ℝ hle (xy j)) idx1 =
      SmoothMap.restrictCLM ℝ hle ((hodographOperator bs Ω_uv).apply xy idx1)
    rw [hodographOperator_apply_one, hodographOperator_apply_one, hpd, hpd, hpd]
    ext q
    have h2' : (2 : SmoothMap Ω_uv' ℝ) q = 2 := by
      have h : (2 : SmoothMap Ω_uv' ℝ) = 1 + 1 := (one_add_one_eq_two).symm
      rw [h]
      simp
      norm_num
    have h2 : (2 : SmoothMap Ω_uv ℝ) ⟨q.1, hle q.2⟩ = 2 := by
      have h : (2 : SmoothMap Ω_uv ℝ) = 1 + 1 := (one_add_one_eq_two).symm
      rw [h]
      simp
      norm_num
    simp [sq, h2', h2, SmoothMap.restrictCLM_apply]

/-- **Theorem (Equations (12)–(13) transform gas dynamics solutions into gas dynamics solutions)**
(line 216): Let `hp : HodographPair Ω_xy Ω_uv` be a solution of the stationary gas dynamics system
(8) (`IsGasDynamicsSolution bs hp.uv`), and let
`xyTilde = hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄ hp.xy`.
Whenever `hpTilde : HodographPair Ω_xy' Ω_uv` is an inverse hodograph chart for `xyTilde`, the
transformed velocity field `hpTilde.uv` satisfies the stationary gas dynamics system (8) on
`Ω_xy'`, and pushes forward `(x, y)` to
`(gasDynamicsTransformedX, gasDynamicsTransformedY)` with `ũ = u` and `ṽ = v`. -/
theorem transformed_isGasDynamicsSolution (bs : BernoulliSoundSpeed)
    {Ω_xy Ω_uv Ω_xy' : Opens (EuclideanSpace ℝ (Fin 2))}
    (hp : HodographPair Ω_xy Ω_uv)
    (hsol : IsGasDynamicsSolution bs hp.uv)
    (c₁ c₂ c₃ c₄ : ℝ)
    (hpTilde : HodographPair Ω_xy' Ω_uv)
    (hxyTilde : hpTilde.xy = hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄ hp.xy) :
    IsGasDynamicsSolution bs hpTilde.uv ∧
      ∀ p : Ω_xy, ∀ hmem : pairToAmbient hpTilde.xy (hp.toUV p).1 ∈ Ω_xy',
        let pTilde : Ω_xy' := ⟨pairToAmbient hpTilde.xy (hp.toUV p).1, hmem⟩
        pTilde.1.ofLp idx0 = gasDynamicsTransformedX c₁ c₂ c₃ hp.uv p ∧
          pTilde.1.ofLp idx1 = gasDynamicsTransformedY c₁ c₂ c₄ hp.uv p ∧
          hpTilde.uv idx0 pTilde = hp.uv idx0 p ∧
          hpTilde.uv idx1 pTilde = hp.uv idx1 p := by
  have hHod : IsLinearPdeSolution (hodographOperator bs Ω_uv) hp.xy :=
    (hp.gasDynamics_iff_hodograph bs).mp hsol
  have hHodTilde : IsLinearPdeSolution (hodographOperator bs Ω_uv) hpTilde.xy := by
    rw [hxyTilde]
    exact (isLSymmetry_hodographFourParamSym bs Ω_uv c₁ c₂ c₃ c₄).mapsTo_solutions hHod
  refine ⟨(hpTilde.gasDynamics_iff_hodograph bs).mpr hHodTilde, fun p hmem ↦ ?_⟩
  intro pTilde
  obtain ⟨hX, hY⟩ := hodographFourParamSym_eq_physical hp c₁ c₂ c₃ c₄ p
  have hpT0 : pTilde.1.ofLp idx0 = hpTilde.xy idx0 (hp.toUV p) := by
    dsimp only [pTilde]
    rw [pairToAmbient_mem, vec2_ofLp_zero]
  have hpT1 : pTilde.1.ofLp idx1 = hpTilde.xy idx1 (hp.toUV p) := by
    dsimp only [pTilde]
    rw [pairToAmbient_mem, vec2_ofLp_one]
  have hpT_eq : pTilde = hpTilde.toXY (hp.toUV p) :=
    Subtype.ext (HodographPair.coe_toXY hpTilde (hp.toUV p)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpT0, hxyTilde, hX]
  · rw [hpT1, hxyTilde, hY]
  · rw [hpT_eq, hpTilde.uv_toXY_zero]
    simp
  · rw [hpT_eq, hpTilde.uv_toXY_one]
    simp

/-- **Local existence of transformed nonlinear gas-dynamics solutions via IFT** (lines 211–216):
Given a solution `hp : HodographPair Ω_xy Ω_uv` of (8) and parameters `(c₁, c₂, c₃, c₄)` such that
`hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄ hp.xy` has nonzero hodograph Jacobian at `hp.toUV p₀`,
there exists an open neighborhood `Ω_xy'` of the transformed physical point `(x̃₀, ỹ₀)` and a
smooth velocity solution `hpTilde.uv : Fin 2 → SmoothMap Ω_xy' ℝ` of Equation (8)
realizing Equations (12)–(13). -/
theorem exists_local_transformed_gasDynamicsSolution (bs : BernoulliSoundSpeed)
    {Ω_xy Ω_uv : Opens (EuclideanSpace ℝ (Fin 2))}
    (hp : HodographPair Ω_xy Ω_uv)
    (hsol : IsGasDynamicsSolution bs hp.uv)
    (c₁ c₂ c₃ c₄ : ℝ) (p₀ : Ω_xy)
    (hJacTilde :
      hodographJacobian (hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄ hp.xy) (hp.toUV p₀) ≠ 0) :
    ∃ (Ω_xy' Ω_uv' : Opens (EuclideanSpace ℝ (Fin 2))) (hle : Ω_uv' ≤ Ω_uv)
      (hpTilde : HodographPair Ω_xy' Ω_uv'),
      (hp.toUV p₀).1 ∈ Ω_uv' ∧
      IsGasDynamicsSolution bs hpTilde.uv ∧
      (∀ i : Fin 2, hpTilde.xy i =
        SmoothMap.restrictCLM ℝ hle (hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄ hp.xy i)) := by
  let xyT := hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄ hp.xy
  have hHod : IsLinearPdeSolution (hodographOperator bs Ω_uv) hp.xy :=
    (hp.gasDynamics_iff_hodograph bs).mp hsol
  have hHodT : IsLinearPdeSolution (hodographOperator bs Ω_uv) xyT :=
    (isLSymmetry_hodographFourParamSym bs Ω_uv c₁ c₂ c₃ c₄).mapsTo_solutions hHod
  obtain ⟨Ω_xy', Ω_uv', hle, hpTilde, hq₀, hxy_res⟩ :=
    exists_local_hodographPair_of_hodographJacobian_ne_zero xyT (hp.toUV p₀) hJacTilde
  have hHodT_res : IsLinearPdeSolution (hodographOperator bs Ω_uv') hpTilde.xy := by
    rw [isLinearPdeSolution_iff]
    have hfun : hpTilde.xy = fun j ↦ SmoothMap.restrictCLM ℝ hle (xyT j) := funext hxy_res
    ext i q
    rw [hfun, hodographOperator_restrict bs hle xyT i]
    rw [isLinearPdeSolution_iff] at hHodT
    have hzero : (hodographOperator bs Ω_uv).apply xyT i = 0 := congrFun hHodT i
    rw [hzero, map_zero]
    rfl
  exact ⟨Ω_xy', Ω_uv', hle, hpTilde, hq₀,
    (hpTilde.gasDynamics_iff_hodograph bs).mpr hHodT_res, hxy_res⟩

/-- **Arbitrary-order physical gas dynamics solutions from the composed symmetry hierarchy**
(lines 227–229): Any `$r$-th` order hodograph symmetry `hodographSymmetrySeries bs Ω_uv params r`
applied to a gas-dynamics `HodographPair` solution induces a solution of the nonlinear gas dynamics
equations (8) on every open domain `Ω_xy'` admitting a hodograph inverse chart. -/
theorem series_transformed_isGasDynamicsSolution (bs : BernoulliSoundSpeed)
    {Ω_xy Ω_uv Ω_xy' : Opens (EuclideanSpace ℝ (Fin 2))}
    (hp : HodographPair Ω_xy Ω_uv)
    (hsol : IsGasDynamicsSolution bs hp.uv)
    (params : ℕ → ℝ × ℝ × ℝ × ℝ) (r : ℕ)
    (hpTilde : HodographPair Ω_xy' Ω_uv)
    (hxyTilde : hpTilde.xy = hodographSymmetrySeries bs Ω_uv params r hp.xy) :
    IsGasDynamicsSolution bs hpTilde.uv := by
  have hHod : IsLinearPdeSolution (hodographOperator bs Ω_uv) hp.xy :=
    (hp.gasDynamics_iff_hodograph bs).mp hsol
  have hHodTilde : IsLinearPdeSolution (hodographOperator bs Ω_uv) hpTilde.xy := by
    rw [hxyTilde]
    exact hodographSymmetrySeries_mapsTo_solutions bs Ω_uv params r hHod
  exact (hpTilde.gasDynamics_iff_hodograph bs).mpr hHodTilde

end PhysicalSpaceTransformations

section NonVacuityWitnesses

private theorem smoothMap_sq_apply {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (f : SmoothMap Ω ℝ) (p : Ω) : (f ^ 2) p = (f p) ^ 2 := by
  rw [sq, sq]
  simp

private theorem smoothMap_two_apply {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (p : Ω) : (2 : SmoothMap Ω ℝ) p = 2 := by
  have h : (2 : SmoothMap Ω ℝ) = 1 + 1 := (one_add_one_eq_two).symm
  rw [h]
  simp
  norm_num

private theorem partialDeriv_smul_eq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (i : Fin n) (c : ℝ) (f : SmoothMap Ω ℝ) :
    partialDeriv Ω i (c • f) = c • partialDeriv Ω i f :=
  (partialDeriv Ω i).toLinearMap.map_smul c f

private theorem partialDeriv_sq_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (i : Fin 2)
    (f : SmoothMap Ω ℝ) :
    partialDeriv Ω i (f ^ 2) = (2 : ℝ) • (f * partialDeriv Ω i f) := by
  have h := (partialDeriv Ω i).leibniz f f
  rw [sq, h]
  ext p
  change (f * partialDeriv Ω i f + f * partialDeriv Ω i f) p =
    ((2 : ℝ) • (f * partialDeriv Ω i f)) p
  simp [two_mul]

private theorem partialDeriv_mul_eq' {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (i : Fin 2)
    (f g : SmoothMap Ω ℝ) :
    partialDeriv Ω i (f * g) = f * partialDeriv Ω i g + g * partialDeriv Ω i f := by
  have h := (partialDeriv Ω i).leibniz f g
  simpa only [smul_eq_mul, add_comm] using h

/-- Explicit smooth Bernoulli sound-speed law `c²(q) = q / 4`, obtained from Bernoulli's
integral `u² + v² + (-4) c² = 0` via `BernoulliSoundSpeed.ofBernoulliInverse`. -/
def quadSoundSpeed : BernoulliSoundSpeed :=
  BernoulliSoundSpeed.ofBernoulliInverse (fun t ↦ -t / 4)
    (contDiff_id.neg.div_const 4) 0

theorem quadSoundSpeed_eq_ofBernoulliInverse :
    quadSoundSpeed =
      BernoulliSoundSpeed.ofBernoulliInverse (fun t ↦ -t / 4)
        (contDiff_id.neg.div_const 4) 0 := by
  rfl

@[simp]
theorem quadSoundSpeed_cSqOfSpeedSq (q : ℝ) :
    quadSoundSpeed.cSqOfSpeedSq q = q / 4 := by
  simp [quadSoundSpeed]

@[simp]
theorem quadSoundSpeed_cSqSmoothMap (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    quadSoundSpeed.cSqSmoothMap Ω = (4⁻¹ : ℝ) • (uCoord Ω ^ 2 + vCoord Ω ^ 2) := by
  ext p
  simp [smoothMap_sq_apply, div_eq_inv_mul]
  ring

/-- Explicit non-degenerate quadratic hodograph map `(x, y) = (3u² + v², 2uv)` on `ℝ²`. -/
def quadHodographMap : Fin 2 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ :=
  pair2
    ((3 : ℝ) • uCoord ⊤ ^ 2 + vCoord ⊤ ^ 2)
    ((2 : ℝ) • (uCoord ⊤ * vCoord ⊤))

@[simp]
theorem quadHodographMap_apply_zero :
    quadHodographMap idx0 = (3 : ℝ) • uCoord ⊤ ^ 2 + vCoord ⊤ ^ 2 := by
  rw [quadHodographMap, pair2_zero]

@[simp]
theorem quadHodographMap_apply_one :
    quadHodographMap idx1 = (2 : ℝ) • (uCoord ⊤ * vCoord ⊤) := by
  rw [quadHodographMap, pair2_one]

/-- Exact partial derivatives of `quadHodographMap`: `x_u = 6u`, `x_v = 2v`, `y_u = 2v`,
`y_v = 2u`. -/
theorem quadHodographMap_derivs :
    partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0 (quadHodographMap idx0) =
        (6 : ℝ) • uCoord ⊤ ∧
      partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx1 (quadHodographMap idx0) =
        (2 : ℝ) • vCoord ⊤ ∧
      partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0 (quadHodographMap idx1) =
        (2 : ℝ) • vCoord ⊤ ∧
      partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx1 (quadHodographMap idx1) =
        (2 : ℝ) • uCoord ⊤ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quadHodographMap_apply_zero, map_add, partialDeriv_smul_eq, partialDeriv_sq_eq,
      partialDeriv_sq_eq]
    simp [smul_smul]
    norm_num
  · rw [quadHodographMap_apply_zero, map_add, partialDeriv_smul_eq, partialDeriv_sq_eq,
      partialDeriv_sq_eq]
    simp
  · rw [quadHodographMap_apply_one, partialDeriv_smul_eq, partialDeriv_mul_eq']
    simp
  · rw [quadHodographMap_apply_one, partialDeriv_smul_eq, partialDeriv_mul_eq']
    simp

/-- `quadHodographMap` is an exact solution of the linear hodograph system (9)
with sound-speed law `quadSoundSpeed`. -/
theorem quadHodographMap_isSolution :
    IsLinearPdeSolution (hodographOperator quadSoundSpeed ⊤) quadHodographMap := by
  obtain ⟨hx_u, hx_v, hy_u, hy_v⟩ := quadHodographMap_derivs
  rw [isLinearPdeSolution_iff]
  ext i : 1
  fin_cases i
  · dsimp only
    change (hodographOperator quadSoundSpeed ⊤).apply quadHodographMap idx0 = 0
    rw [hodographOperator_apply_zero, hx_v, hy_u, sub_self]
  · dsimp only
    change (hodographOperator quadSoundSpeed ⊤).apply quadHodographMap idx1 = 0
    rw [hodographOperator_apply_one, hx_u, hx_v, hy_v, quadSoundSpeed_cSqSmoothMap]
    ext p
    simp [smoothMap_sq_apply, smoothMap_two_apply, uCoord_apply, vCoord_apply]
    ring

/-- `quadHodographMap` is non-degenerate: its hodograph Jacobian at `(1, 0)` equals `12 ≠ 0`. -/
theorem quadHodographMap_jacobian_ne_zero :
    hodographJacobian quadHodographMap
      (⟨vec2 1 0, Set.mem_univ _⟩ : (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) ≠ 0 := by
  obtain ⟨hx_u, hx_v, hy_u, hy_v⟩ := quadHodographMap_derivs
  rw [hodographJacobian_apply, hx_u, hx_v, hy_u, hy_v]
  simp [uCoord_apply, vCoord_apply]

/-- **Intended-domain non-vacuity witness**: for `quadSoundSpeed` (`u² + v² + (-4)c² = 0`) and
`quadHodographMap` at `(u₀, v₀) = (1, 0)`, there exist a smooth `HodographPair Ω_xy Ω_uv` solving
the nonlinear gas dynamics system (8) with nonvanishing velocity Jacobian `J ≠ 0`, and a nontrivial
rotated transformed `HodographPair Ω_xy' Ω_uv'` (with `(c₁, c₂, c₃, c₄) = (1, 0, 0, 0)`) solving
Equations (8) and (12)–(13) with nonvanishing Jacobian. -/
theorem exists_nondegenerate_gasDynamics_hodographPair :
    ∃ (Ω_xy Ω_uv Ω_xy' Ω_uv' : Opens (EuclideanSpace ℝ (Fin 2)))
      (hle : Ω_uv' ≤ Ω_uv)
      (hp : HodographPair Ω_xy Ω_uv)
      (hpTilde : HodographPair Ω_xy' Ω_uv')
      (p₀ : Ω_xy)
      (hq_mem : (hp.toUV p₀).1 ∈ Ω_uv'),
      (hp.toUV p₀).1 = vec2 1 0 ∧
      IsGasDynamicsSolution quadSoundSpeed hp.uv ∧
      velocityJacobian hp.uv p₀ ≠ 0 ∧
      IsGasDynamicsSolution quadSoundSpeed hpTilde.uv ∧
      velocityJacobian hpTilde.uv (hpTilde.toXY ⟨(hp.toUV p₀).1, hq_mem⟩) ≠ 0 ∧
      (∀ i : Fin 2, hpTilde.xy i =
        SmoothMap.restrictCLM ℝ hle (hodographFourParamSym Ω_uv 1 0 0 0 hp.xy i)) := by
  let q₀ : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) := ⟨vec2 1 0, Set.mem_univ _⟩
  obtain ⟨Ω_xy, Ω_uv, hle0, hp, hq₀, hxy_res⟩ :=
    exists_local_hodographPair_of_hodographJacobian_ne_zero quadHodographMap q₀
      quadHodographMap_jacobian_ne_zero
  have hxy_fun : hp.xy = fun j ↦ SmoothMap.restrictCLM ℝ hle0 (quadHodographMap j) :=
    funext hxy_res
  have hHod : IsLinearPdeSolution (hodographOperator quadSoundSpeed Ω_uv) hp.xy := by
    rw [isLinearPdeSolution_iff]
    ext i q
    rw [hxy_fun, hodographOperator_restrict quadSoundSpeed hle0 quadHodographMap i]
    have hzero : (hodographOperator quadSoundSpeed ⊤).apply quadHodographMap i = 0 := by
      have hs := quadHodographMap_isSolution
      rw [isLinearPdeSolution_iff] at hs
      exact congrFun hs i
    rw [hzero, map_zero]
    rfl
  have hsol : IsGasDynamicsSolution quadSoundSpeed hp.uv :=
    (hp.gasDynamics_iff_hodograph quadSoundSpeed).mpr hHod
  let q₁ : Ω_uv := ⟨q₀.1, hq₀⟩
  let p₀ : Ω_xy := hp.toXY q₁
  have hq_eq : hp.toUV p₀ = q₁ := hp.toUV_toXY q₁
  have hpd_fn : ∀ (k : Fin 2) (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ),
      partialDeriv Ω_uv k (SmoothMap.restrictCLM ℝ hle0 f) =
        SmoothMap.restrictCLM ℝ hle0 (partialDeriv ⊤ k f) := by
    intro k f
    have hcomp := DFunLike.congr_fun
      (SmoothMap.lineDerivCLM_comp_restrictCLM ℝ hle0 (EuclideanSpace.single k 1)) f
    simpa [partialDeriv_def, SmoothMap.partialDerivCLM_def] using hcomp
  have hpd_res : ∀ (k : Fin 2) (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ),
      partialDeriv Ω_uv k (SmoothMap.restrictCLM ℝ hle0 f) q₁ = partialDeriv ⊤ k f q₀ := by
    intro k f
    rw [hpd_fn k f, SmoothMap.restrictCLM_apply]
  have hrot_eq :
      hodographFourParamSym Ω_uv 1 0 0 0 hp.xy =
        fun j ↦ SmoothMap.restrictCLM ℝ hle0
          (hodographFourParamSym ⊤ 1 0 0 0 quadHodographMap j) := by
    ext i q
    fin_cases i
    · change (hodographFourParamSym Ω_uv 1 0 0 0 hp.xy idx0) q =
        (SmoothMap.restrictCLM ℝ hle0
          (hodographFourParamSym ⊤ 1 0 0 0 quadHodographMap idx0)) q
      rw [hodographFourParamSym_apply_zero, SmoothMap.restrictCLM_apply,
        hodographFourParamSym_apply_zero, hxy_res idx0, hxy_res idx1, hpd_fn idx0, hpd_fn idx1]
      simp [SmoothMap.restrictCLM_apply]
    · change (hodographFourParamSym Ω_uv 1 0 0 0 hp.xy idx1) q =
        (SmoothMap.restrictCLM ℝ hle0
          (hodographFourParamSym ⊤ 1 0 0 0 quadHodographMap idx1)) q
      rw [hodographFourParamSym_apply_one, SmoothMap.restrictCLM_apply,
        hodographFourParamSym_apply_one, hxy_res idx0, hxy_res idx1, hpd_fn idx0, hpd_fn idx1]
      simp [SmoothMap.restrictCLM_apply]
  have hJacTilde :
      hodographJacobian (hodographFourParamSym Ω_uv 1 0 0 0 hp.xy) (hp.toUV p₀) ≠ 0 := by
    rw [hq_eq, hrot_eq]
    obtain ⟨hx_u, hx_v, hy_u, hy_v⟩ := quadHodographMap_derivs
    have hpd_top : ∀ k j : Fin 2,
        partialDeriv Ω_uv k (SmoothMap.restrictCLM ℝ hle0
          (hodographFourParamSym ⊤ 1 0 0 0 quadHodographMap j)) q₁ =
        partialDeriv ⊤ k (hodographFourParamSym ⊤ 1 0 0 0 quadHodographMap j) q₀ :=
      fun k j ↦ hpd_res k _
    rw [hodographJacobian_apply, hpd_top, hpd_top, hpd_top, hpd_top]
    have hsym0 :
        hodographFourParamSym ⊤ 1 0 0 0 quadHodographMap idx0 =
          (2 : ℝ) • (uCoord ⊤ * vCoord ⊤) := by
      ext p
      rw [hodographFourParamSym_apply_zero, hx_u, hx_v]
      simp [quadHodographMap, uCoord_apply, vCoord_apply]
      ring
    have hsym1 :
        hodographFourParamSym ⊤ 1 0 0 0 quadHodographMap idx1 =
          uCoord ⊤ ^ 2 + (3 : ℝ) • vCoord ⊤ ^ 2 := by
      ext p
      rw [hodographFourParamSym_apply_one, hy_u, hy_v]
      simp [quadHodographMap, smoothMap_sq_apply, uCoord_apply, vCoord_apply]
      ring
    rw [hsym0, hsym1, partialDeriv_smul_eq, partialDeriv_smul_eq, partialDeriv_mul_eq',
      partialDeriv_mul_eq', map_add, map_add, partialDeriv_smul_eq, partialDeriv_smul_eq,
      partialDeriv_sq_eq, partialDeriv_sq_eq, partialDeriv_sq_eq, partialDeriv_sq_eq]
    simp [q₀, uCoord_apply, vCoord_apply]
  obtain ⟨Ω_xy', Ω_uv', hle, hpTilde, hq_mem, hsolTilde, hxyTilde⟩ :=
    exists_local_transformed_gasDynamicsSolution quadSoundSpeed hp hsol 1 0 0 0 p₀ hJacTilde
  have hq_mem' : (hp.toUV p₀).1 ∈ Ω_uv' := hq_mem
  refine ⟨Ω_xy, Ω_uv, Ω_xy', Ω_uv', hle, hp, hpTilde, p₀, hq_mem', ?_, hsol,
    hp.velocityJacobian_ne_zero p₀, hsolTilde, hpTilde.velocityJacobian_ne_zero _, hxyTilde⟩
  rw [hq_eq]

end NonVacuityWitnesses

end Papers.arxiv_2405_17973

