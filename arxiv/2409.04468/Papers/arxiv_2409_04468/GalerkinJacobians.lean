module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Buzhardt, Phanindra Tallapragada,
   "Controlled fluid transport by the collective motion of microrotors", arXiv:2409.04468,
   https://arxiv.org/abs/2409.04468. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Controlled fluid transport by the collective motion of microrotors
- Authors: Jake Buzhardt, Phanindra Tallapragada
- Source: arXiv:2409.04468 (v1), https://arxiv.org/abs/2409.04468
- Copyright © 2024 Jake Buzhardt and Phanindra Tallapragada, retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer of warranties: Provided without warranties per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
  preprint; nothing herein implies endorsement by the original authors.
-/

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Papers.arxiv_2409_04468.PolynomialChaos

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Stochastic Galerkin State Flattening and Local Jacobian/Hessian Projections

This module formalizes the compact modal state flattening, coordinate perturbation identities,
directional partial derivatives, and parametric-integral projection formulas for the stochastic
Galerkin Jacobians and Hessians of polynomial chaos dynamics from Section 3 and Appendix A.1
(`Jacobians and Hessians of gPC dynamics`) of Jake Buzhardt and Phanindra Tallapragada,
*Controlled fluid transport by the collective motion of microrotors* (`arXiv:2409.04468v1`), under
standard Lean axioms:

1. **Row-major modal vector flattening (`Dynamics.gpcFlatIndex`, `Dynamics.gpcFlatEquiv`)**:
   bijection `(i, j) ↦ K * i + j` between `Fin n × Fin K` and `Fin (n * K)` (`l = K(i - 1) + j` in
   `1`-based indexing), linear equivalences `Dynamics.gpcMatrixVecLinearEquiv` and
   `Dynamics.gpcStateVecLinearEquiv`, and the flattened Galerkin velocity vector
   `Dynamics.GPCBasis.compactGalerkinRHS` (`dX/dt = \mathbf{f}(X, u)`).
2. **Coordinate update perturbations of `GPCBasis.stateEval`**:
   exact affine perturbation `Dynamics.GPCBasis.stateEval_update_coeff` and coordinate derivative
   `Dynamics.GPCBasis.hasDerivAt_stateEval_coord` along basis mode `\phi_b e_a`, together with
   modal coordinate updates `Dynamics.updateModalCoeff` and partial derivatives
   `Dynamics.modalPartial`.
3. **All five stochastic Galerkin Jacobian and Hessian projection formulas**:
   directional partial derivatives `Dynamics.partialX`, `Dynamics.partialXX`, `Dynamics.partialU`,
   `Dynamics.partialUU`, and `Dynamics.partialXU`, Schwarz symmetry of second partials, the
   Galerkin sensitivity projections `Dynamics.GPCBasis.galerkinStateJac`,
   `Dynamics.GPCBasis.galerkinStateHess`, `Dynamics.GPCBasis.galerkinControlJac`,
   `Dynamics.GPCBasis.galerkinControlHess`, and `Dynamics.GPCBasis.galerkinMixedHess`, and their
   local dominated-derivative proofs (both intermediate modal chain-rule inner products and expanded
   basis-product formulas). Unconditional globally-bounded `C^2` theorems and the planar Gaussian
   Hermite benchmark appear in `Papers.arxiv_2409_04468.GalerkinSensitivity`.

## Main declarations

* `Dynamics.gpcFlatIndex`, `Dynamics.gpcFlatEquiv`, `Dynamics.gpcMatrixVecLinearEquiv`,
  `Dynamics.gpcStateVecLinearEquiv`, `Dynamics.GPCBasis.compactGalerkinRHS`,
  `Dynamics.GPCBasis.hasDerivAt_gpcStateVec_iff`
* `Dynamics.updateModalCoeff`, `Dynamics.modalPartial`,
  `Dynamics.GPCBasis.stateEval_update_coeff`, `Dynamics.GPCBasis.hasDerivAt_stateEval_coord`
* `Dynamics.partialX`, `Dynamics.partialXX`, `Dynamics.partialU`, `Dynamics.partialUU`,
  `Dynamics.partialXU`, `Dynamics.partialXX_comm`, `Dynamics.partialUU_comm`
* `Dynamics.GPCBasis.galerkinStateJac`, `Dynamics.GPCBasis.galerkinStateHess`,
  `Dynamics.GPCBasis.galerkinControlJac`, `Dynamics.GPCBasis.galerkinControlHess`,
  `Dynamics.GPCBasis.galerkinMixedHess`
* `Dynamics.GPCBasis.hasDerivAt_galerkinRHS_state`,
  `Dynamics.GPCBasis.hasDerivAt_galerkinStateJac_state`,
  `Dynamics.GPCBasis.hasDerivAt_galerkinRHS_control`,
  `Dynamics.GPCBasis.hasDerivAt_galerkinControlJac_control`,
  `Dynamics.GPCBasis.hasDerivAt_galerkinStateJac_control`

## Source correspondence

- `main.tex`:
  - `\label{eq:gpc_ode_compact}` and explicit modal stacking (lines 354–360, 717–751):
    `Dynamics.gpcFlatIndex`, `Dynamics.gpcFlatEquiv`, `Dynamics.gpcMatrixVecLinearEquiv`,
    `Dynamics.gpcStateVecLinearEquiv`, `Dynamics.GPCBasis.compactGalerkinRHS`,
    `Dynamics.GPCBasis.hasDerivAt_gpcStateVec_iff`.
  - `\label{sec:ddp}`, Appendix A.1 state Jacobians and Hessians (lines 744–751):
    `Dynamics.GPCBasis.stateEval_update_coeff`, `Dynamics.GPCBasis.hasDerivAt_stateEval_coord`,
    `Dynamics.GPCBasis.galerkinStateJac`, `Dynamics.GPCBasis.galerkinStateHess`,
    `Dynamics.GPCBasis.hasDerivAt_galerkinRHS_state`,
    `Dynamics.GPCBasis.hasDerivAt_galerkinStateJac_state`.
  - `\label{sec:ddp}`, Appendix A.1 control and mixed sensitivities (lines 752–765):
    `Dynamics.GPCBasis.galerkinControlJac`, `Dynamics.GPCBasis.galerkinControlHess`,
    `Dynamics.GPCBasis.galerkinMixedHess`,
    `Dynamics.GPCBasis.hasDerivAt_galerkinRHS_control`,
    `Dynamics.GPCBasis.hasDerivAt_galerkinControlJac_control`,
    `Dynamics.GPCBasis.hasDerivAt_galerkinStateJac_control`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2409_04468

/-! ### Row-Major Flattening of Modal Polynomial Chaos State Arrays -/

section Flattening

/-- Row-major flattened coordinate index `l = K * i + j` in `Fin (n * K)` corresponding to state
coordinate `i : Fin n` and polynomial chaos mode `j : Fin K` (`l = K(i - 1) + j` in `1`-based
coordinates). -/
def gpcFlatIndex {n K : ℕ} (i : Fin n) (j : Fin K) : Fin (n * K) :=
  ⟨K * i.1 + j.1, by nlinarith [i.2, j.2]⟩

lemma gpcFlatIndex_def {n K : ℕ} (i : Fin n) (j : Fin K) :
    gpcFlatIndex i j = ⟨K * i.1 + j.1, by nlinarith [i.2, j.2]⟩ := rfl

@[simp, grind =] lemma val_gpcFlatIndex {n K : ℕ} (i : Fin n) (j : Fin K) :
    (gpcFlatIndex i j).1 = K * i.1 + j.1 := rfl

/-- One-based index relation `(gpcFlatIndex i j).1 + 1 = K * i.1 + (j.1 + 1)`, matching
`l = K(i_1 - 1) + j_1` for `i_1 = i.1 + 1` and `j_1 = j.1 + 1`. -/
theorem val_gpcFlatIndex_succ {n K : ℕ} (i : Fin n) (j : Fin K) :
    (gpcFlatIndex i j).1 + 1 = K * i.1 + (j.1 + 1) := by
  simp [add_assoc]

/-- Row-major bijection between `(i, j) : Fin n × Fin K` and the flattened modal vector index
`Fin (n * K)` via `(i, j) ↦ K * i + j`. -/
def gpcFlatEquiv (n K : ℕ) : Fin n × Fin K ≃ Fin (n * K) where
  toFun p := gpcFlatIndex p.1 p.2
  invFun l :=
    (⟨l.1 / K, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun hK0 ↦
        Nat.not_lt_zero l.1 (by simpa [hK0] using l.2))).mpr l.2⟩,
      ⟨l.1 % K, Nat.mod_lt l.1 (Nat.pos_of_ne_zero fun hK0 ↦
        Nat.not_lt_zero l.1 (by simpa [hK0] using l.2))⟩)
  left_inv := by
    rintro ⟨i, j⟩
    have hK : 0 < K := Nat.pos_of_ne_zero fun hK0 ↦ by
      have hj : j.1 < 0 := by simpa [hK0] using j.2
      exact Nat.not_lt_zero _ hj
    ext <;> dsimp
    · rw [Nat.mul_add_div hK, Nat.div_eq_of_lt j.2, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  right_inv l := Fin.ext (Nat.div_add_mod l.1 K)

@[simp, grind =] theorem gpcFlatEquiv_apply (n K : ℕ) (p : Fin n × Fin K) :
    gpcFlatEquiv n K p = gpcFlatIndex p.1 p.2 := rfl

@[simp, grind =] theorem gpcFlatEquiv_symm_apply {n K : ℕ} (l : Fin (n * K)) :
    (gpcFlatEquiv n K).symm l =
      (⟨l.1 / K, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun hK0 ↦
          Nat.not_lt_zero l.1 (by simpa [hK0] using l.2))).mpr l.2⟩,
        ⟨l.1 % K, Nat.mod_lt l.1 (Nat.pos_of_ne_zero fun hK0 ↦
          Nat.not_lt_zero l.1 (by simpa [hK0] using l.2))⟩) := rfl

/-- Round-trip inversion `(gpcFlatEquiv n K).symm (gpcFlatIndex i j) = (i, j)`. -/
theorem gpcFlatEquiv_symm_gpcFlatIndex {n K : ℕ} (i : Fin n) (j : Fin K) :
    (gpcFlatEquiv n K).symm (gpcFlatIndex i j) = (i, j) :=
  (gpcFlatEquiv n K).symm_apply_apply (i, j)

/-- Linear equivalence uncurrying a modal coefficient array `X : ι → κ → ℝ` into a vector indexed
by the product `ι × κ`. -/
def gpcMatrixVecLinearEquiv (ι κ : Type*) : (ι → κ → ℝ) ≃ₗ[ℝ] (ι × κ → ℝ) where
  toFun X p := X p.1 p.2
  invFun v i j := v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := funext fun ⟨_, _⟩ ↦ rfl

@[simp, grind =] theorem gpcMatrixVecLinearEquiv_apply (ι κ : Type*)
    (X : ι → κ → ℝ) (p : ι × κ) :
    gpcMatrixVecLinearEquiv ι κ X p = X p.1 p.2 := rfl

@[simp, grind =] theorem gpcMatrixVecLinearEquiv_symm_apply (ι κ : Type*)
    (v : ι × κ → ℝ) (i : ι) (j : κ) :
    (gpcMatrixVecLinearEquiv ι κ).symm v i j = v (i, j) := rfl

/-- Row-major linear equivalence flattening an `n × K` gPC coefficient array
`X : Fin n → Fin K → ℝ` into a compact column vector in `Fin (n * K) → ℝ`. -/
def gpcStateVecLinearEquiv (n K : ℕ) : (Fin n → Fin K → ℝ) ≃ₗ[ℝ] (Fin (n * K) → ℝ) where
  toFun X l := X ((gpcFlatEquiv n K).symm l).1 ((gpcFlatEquiv n K).symm l).2
  invFun v i j := v (gpcFlatIndex i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := funext fun i ↦ funext fun j ↦ by
    change X ((gpcFlatEquiv n K).symm (gpcFlatIndex i j)).1
      ((gpcFlatEquiv n K).symm (gpcFlatIndex i j)).2 = X i j
    rw [gpcFlatEquiv_symm_gpcFlatIndex]
  right_inv v := funext fun l ↦ by
    change v (gpcFlatEquiv n K ((gpcFlatEquiv n K).symm l)) = v l
    rw [(gpcFlatEquiv n K).apply_symm_apply]

@[simp, grind =] theorem gpcStateVecLinearEquiv_gpcFlatIndex {n K : ℕ}
    (X : Fin n → Fin K → ℝ) (i : Fin n) (j : Fin K) :
    gpcStateVecLinearEquiv n K X (gpcFlatIndex i j) = X i j := by
  change X ((gpcFlatEquiv n K).symm (gpcFlatIndex i j)).1
    ((gpcFlatEquiv n K).symm (gpcFlatIndex i j)).2 = X i j
  rw [gpcFlatEquiv_symm_gpcFlatIndex]

@[simp, grind =] theorem gpcStateVecLinearEquiv_symm_apply {n K : ℕ}
    (v : Fin (n * K) → ℝ) (i : Fin n) (j : Fin K) :
    (gpcStateVecLinearEquiv n K).symm v i j = v (gpcFlatIndex i j) := rfl

namespace GPCBasis

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Flattened stochastic Galerkin velocity vector `\mathbf{f}(X, u, t) : Fin (n * K) → ℝ` sending
`l = gpcFlatIndex i j` to `\langle f_i, \phi_j \rangle / \langle \phi_j^2 \rangle`. -/
noncomputable def compactGalerkinRHS {n K : ℕ} {U Θ : Type*} (B : GPCBasis μ (Fin K))
    (f : (Fin n → ℝ) → U → ℝ → (Θ → ℝ) → Fin n → ℝ) (θHat : Θ → Fin K → ℝ)
    (X : Fin n → Fin K → ℝ) (u : U) (t : ℝ) : Fin (n * K) → ℝ :=
  gpcStateVecLinearEquiv n K (B.galerkinRHS f θHat X u t)

lemma compactGalerkinRHS_def {n K : ℕ} {U Θ : Type*} (B : GPCBasis μ (Fin K))
    (f : (Fin n → ℝ) → U → ℝ → (Θ → ℝ) → Fin n → ℝ) (θHat : Θ → Fin K → ℝ)
    (X : Fin n → Fin K → ℝ) (u : U) (t : ℝ) :
    B.compactGalerkinRHS f θHat X u t =
      gpcStateVecLinearEquiv n K (B.galerkinRHS f θHat X u t) := rfl

@[simp, grind =] theorem compactGalerkinRHS_gpcFlatIndex {n K : ℕ} {U Θ : Type*}
    (B : GPCBasis μ (Fin K)) (f : (Fin n → ℝ) → U → ℝ → (Θ → ℝ) → Fin n → ℝ)
    (θHat : Θ → Fin K → ℝ) (X : Fin n → Fin K → ℝ) (u : U) (t : ℝ)
    (i : Fin n) (j : Fin K) :
    B.compactGalerkinRHS f θHat X u t (gpcFlatIndex i j) =
      B.galerkinRHS f θHat X u t i j := by
  rw [compactGalerkinRHS_def, gpcStateVecLinearEquiv_gpcFlatIndex]

/-- Equivalence between the compact vector Galerkin ODE `dX/dt = \mathbf{f}(X, u, t)` in
`Fin (n * K) → ℝ` and the componentwise modal Galerkin ODE system. -/
theorem hasDerivAt_gpcStateVec_iff {n K : ℕ} {U Θ : Type*} (B : GPCBasis μ (Fin K))
    {f : (Fin n → ℝ) → U → ℝ → (Θ → ℝ) → Fin n → ℝ} {θHat : Θ → Fin K → ℝ}
    {X : ℝ → Fin n → Fin K → ℝ} {u : ℝ → U} {t : ℝ} :
    HasDerivAt (fun s ↦ gpcStateVecLinearEquiv n K (X s))
        (B.compactGalerkinRHS f θHat (X t) (u t) t) t ↔
      ∀ (i : Fin n) (j : Fin K),
        HasDerivAt (fun s ↦ X s i j) (B.galerkinRHS f θHat (X t) (u t) t i j) t := by
  rw [hasDerivAt_pi]
  refine ⟨fun h i j ↦ ?_, fun h l ↦ ?_⟩
  · simpa using h (gpcFlatIndex i j)
  · obtain ⟨⟨i, j⟩, rfl⟩ := (gpcFlatEquiv n K).surjective l
    simpa using h i j

end GPCBasis

end Flattening

/-! ### Coordinate Update Perturbations of `GPCBasis.stateEval` -/

section StateEvalPerturbation

/-- Single-entry update of a modal coefficient array `X : ι → κ → ℝ` at state coordinate `a` and
polynomial chaos mode `b`. -/
def updateModalCoeff {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : ι → κ → ℝ) (a : ι) (b : κ) (ξ : ℝ) : ι → κ → ℝ :=
  Function.update X a (Function.update (X a) b ξ)

lemma updateModalCoeff_def {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : ι → κ → ℝ) (a : ι) (b : κ) (ξ : ℝ) :
    updateModalCoeff X a b ξ = Function.update X a (Function.update (X a) b ξ) := rfl

@[simp, grind =] lemma updateModalCoeff_same {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : ι → κ → ℝ) (a : ι) (b : κ) (ξ : ℝ) :
    updateModalCoeff X a b ξ a b = ξ := by
  simp [updateModalCoeff_def]

@[simp] lemma updateModalCoeff_eq_self {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : ι → κ → ℝ) (a : ι) (b : κ) :
    updateModalCoeff X a b (X a b) = X := by
  simp [updateModalCoeff_def]

lemma updateModalCoeff_apply {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : ι → κ → ℝ) (a : ι) (b : κ) (ξ : ℝ) (c : ι) (d : κ) :
    updateModalCoeff X a b ξ c d = if c = a ∧ d = b then ξ else X c d := by
  rw [updateModalCoeff_def]
  by_cases hca : c = a
  · subst hca
    by_cases hdb : d = b <;> simp [hdb]
  · simp [hca]

/-- Scalar partial derivative `\partial G / \partial X_{ab}` of a map `G : (ι → κ → ℝ) → E` with
respect to modal entry `(a, b)` at `X`. -/
noncomputable def modalPartial {ι κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] [DecidableEq κ] (G : (ι → κ → ℝ) → E) (a : ι) (b : κ)
    (X : ι → κ → ℝ) : E :=
  deriv (fun ξ ↦ G (updateModalCoeff X a b ξ)) (X a b)

lemma modalPartial_def {ι κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] [DecidableEq κ] (G : (ι → κ → ℝ) → E) (a : ι) (b : κ)
    (X : ι → κ → ℝ) :
    modalPartial G a b X = deriv (fun ξ ↦ G (updateModalCoeff X a b ξ)) (X a b) := rfl

namespace GPCBasis

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {κ : Type*} [Fintype κ]

/-- Updating modal coefficient `X_{ab}` to `ξ` shifts coordinate `c` of `B.stateEval` by
`(ξ - X a b) * B.phi b z` when `c = a` and leaves all other coordinates unchanged. -/
theorem stateEval_update_coeff {ι : Type*} [DecidableEq ι] [DecidableEq κ]
    (B : GPCBasis μ κ) (X : ι → κ → ℝ) (a : ι) (b : κ) (ξ : ℝ) (z : Ω) (c : ι) :
    B.stateEval (Function.update X a (Function.update (X a) b ξ)) z c =
      B.stateEval X z c + if c = a then (ξ - X a b) * B.phi b z else 0 := by
  by_cases hca : c = a
  · subst hca
    rw [B.stateEval_def, B.stateEval_def, Function.update_self, B.eval_def, B.eval_def,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ Function.update (X c) b ξ k * B.phi k z)
        (Finset.mem_univ b),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ X c k * B.phi k z) (Finset.mem_univ b),
      Function.update_self, ite_eq_left rfl]
    have hrest :
        (∑ k ∈ Finset.univ.erase b, Function.update (X c) b ξ k * B.phi k z) =
          ∑ k ∈ Finset.univ.erase b, X c k * B.phi k z :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    rw [hrest]
    ring
  · rw [B.stateEval_def, B.stateEval_def, Function.update_of_ne hca, ite_eq_right hca, add_zero]

/-- Vector form of `stateEval_update_coeff`: perturbing `X_{ab}` to `ξ` translates `B.stateEval X z`
along `Pi.single a (B.phi b z)` by `ξ - X a b`. -/
theorem stateEval_update_coeff_eq_add_smul_single {ι : Type*} [DecidableEq ι] [DecidableEq κ]
    (B : GPCBasis μ κ) (X : ι → κ → ℝ) (a : ι) (b : κ) (ξ : ℝ) (z : Ω) :
    B.stateEval (Function.update X a (Function.update (X a) b ξ)) z =
      B.stateEval X z + (ξ - X a b) • Pi.single a (B.phi b z) := by
  ext c
  rw [B.stateEval_update_coeff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hca : c = a
  · subst hca; simp
  · simp [Pi.single_eq_of_ne hca, ite_eq_right hca]

/-- At every parameter value `ξ₀ : ℝ`, `ξ ↦ B.stateEval (update X a (update (X a) b ξ)) z` has
exact derivative `Pi.single a (B.phi b z)`. -/
theorem hasDerivAt_stateEval_coord_at {ι : Type*} [Finite ι] [DecidableEq ι] [DecidableEq κ]
    (B : GPCBasis μ κ) (X : ι → κ → ℝ) (a : ι) (b : κ) (z : Ω) (ξ₀ : ℝ) :
    HasDerivAt (fun ξ ↦ B.stateEval (Function.update X a (Function.update (X a) b ξ)) z)
      (Pi.single a (B.phi b z)) ξ₀ := by
  have _ := Fintype.ofFinite ι
  simp_rw [B.stateEval_update_coeff_eq_add_smul_single]
  let v : ι → ℝ := Pi.single a (B.phi b z)
  have hlin : HasDerivAt (fun ξ : ℝ ↦ (ξ - X a b) • v) ((1 : ℝ) • v) ξ₀ :=
    ((hasDerivAt_id' ξ₀).sub_const (X a b)).smul_const v
  simpa [v] using hlin.const_add (B.stateEval X z)

/-- Differentiating the synthesized state `B.stateEval` with respect to modal entry `X_{ab}` at
`ξ = X a b` yields `\partial x(z) / \partial X_{ab} = \phi_b(z) e_a`. -/
theorem hasDerivAt_stateEval_coord {ι : Type*} [Finite ι] [DecidableEq ι] [DecidableEq κ]
    (B : GPCBasis μ κ) (X : ι → κ → ℝ) (a : ι) (b : κ) (z : Ω) :
    HasDerivAt (fun ξ ↦ B.stateEval (Function.update X a (Function.update (X a) b ξ)) z)
      (Pi.single a (B.phi b z)) (X a b) :=
  B.hasDerivAt_stateEval_coord_at X a b z (X a b)

end GPCBasis

end StateEvalPerturbation

/-! ### Partial Derivatives and Stochastic Galerkin Jacobians & Hessians -/

section PartialDerivatives

/-- First state partial derivative `\partial f_i / \partial x_a` evaluated at `(x, u, t, \theta)`.
-/
noncomputable def partialX {ι U Θ : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : U) (t : ℝ) (θ : Θ → ℝ) (i a : ι) : ℝ :=
  fderiv ℝ (fun y ↦ f y u t θ i) x (Pi.single a 1)

lemma partialX_def {ι U Θ : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : U) (t : ℝ) (θ : Θ → ℝ) (i a : ι) :
    partialX f x u t θ i a = fderiv ℝ (fun y ↦ f y u t θ i) x (Pi.single a 1) := rfl

/-- Second state partial derivative `\partial^2 f_i / (\partial x_a \partial x_c)` evaluated at
`(x, u, t, \theta)`. -/
noncomputable def partialXX {ι U Θ : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : U) (t : ℝ) (θ : Θ → ℝ) (i a c : ι) : ℝ :=
  fderiv ℝ (fun y ↦ partialX f y u t θ i a) x (Pi.single c 1)

lemma partialXX_def {ι U Θ : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : U) (t : ℝ) (θ : Θ → ℝ) (i a c : ι) :
    partialXX f x u t θ i a c =
      fderiv ℝ (fun y ↦ partialX f y u t θ i a) x (Pi.single c 1) := rfl

/-- First control partial derivative `\partial f_i / \partial u_g` evaluated at `(x, u, t, \theta)`.
-/
noncomputable def partialU {ι ν Θ : Type*} [DecidableEq ν]
    (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : ν → ℝ) (t : ℝ) (θ : Θ → ℝ) (i : ι) (g : ν) : ℝ :=
  fderiv ℝ (fun v ↦ f x v t θ i) u (Pi.single g 1)

lemma partialU_def {ι ν Θ : Type*} [DecidableEq ν]
    (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : ν → ℝ) (t : ℝ) (θ : Θ → ℝ) (i : ι) (g : ν) :
    partialU f x u t θ i g = fderiv ℝ (fun v ↦ f x v t θ i) u (Pi.single g 1) := rfl

/-- Second control partial derivative `\partial^2 f_i / (\partial u_g \partial u_h)` evaluated at
`(x, u, t, \theta)`. -/
noncomputable def partialUU {ι ν Θ : Type*} [DecidableEq ν]
    (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : ν → ℝ) (t : ℝ) (θ : Θ → ℝ) (i : ι) (g h : ν) : ℝ :=
  fderiv ℝ (fun v ↦ partialU f x v t θ i g) u (Pi.single h 1)

lemma partialUU_def {ι ν Θ : Type*} [DecidableEq ν]
    (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : ν → ℝ) (t : ℝ) (θ : Θ → ℝ) (i : ι) (g h : ν) :
    partialUU f x u t θ i g h =
      fderiv ℝ (fun v ↦ partialU f x v t θ i g) u (Pi.single h 1) := rfl

/-- Mixed state-control partial derivative `\partial^2 f_i / (\partial x_a \partial u_g)` evaluated
at `(x, u, t, \theta)`. -/
noncomputable def partialXU {ι ν Θ : Type*} [DecidableEq ι] [DecidableEq ν]
    (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : ν → ℝ) (t : ℝ) (θ : Θ → ℝ) (i a : ι) (g : ν) : ℝ :=
  fderiv ℝ (fun v ↦ partialX f x v t θ i a) u (Pi.single g 1)

lemma partialXU_def {ι ν Θ : Type*} [DecidableEq ι] [DecidableEq ν]
    (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : ν → ℝ) (t : ℝ) (θ : Θ → ℝ) (i a : ι) (g : ν) :
    partialXU f x u t θ i a g =
      fderiv ℝ (fun v ↦ partialX f x v t θ i a) u (Pi.single g 1) := rfl

lemma hasDerivAt_update_coord_at {ν : Type*} [Finite ν] [DecidableEq ν]
    (u : ν → ℝ) (g : ν) (ξ₀ : ℝ) :
    HasDerivAt (fun ξ ↦ Function.update u g ξ) (Pi.single g 1) ξ₀ := by
  have _ := Fintype.ofFinite ν
  have heq : (fun ξ : ℝ ↦ Function.update u g ξ) =
      fun ξ ↦ u + (ξ - u g) • Pi.single g (1 : ℝ) := by
    ext ξ c
    by_cases hcg : c = g
    · subst hcg; simp
    · simp [Function.update_of_ne hcg, Pi.single_eq_of_ne hcg]
  rw [heq]
  let v : ν → ℝ := Pi.single g 1
  have hlin : HasDerivAt (fun ξ : ℝ ↦ (ξ - u g) • v) ((1 : ℝ) • v) ξ₀ :=
    ((hasDerivAt_id' ξ₀).sub_const (u g)).smul_const v
  simpa [v] using hlin.const_add u

lemma clm_apply_pi_single {ι : Type*} [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] ℝ) (a : ι) (c : ℝ) :
    L (Pi.single a c) = L (Pi.single a 1) * c := by
  have hsmul : (Pi.single a c : ι → ℝ) = c • Pi.single a (1 : ℝ) := by
    ext d
    by_cases hda : d = a
    · subst hda; simp
    · simp [Pi.single_eq_of_ne hda]
  rw [hsmul, L.map_smul, smul_eq_mul, mul_comm]

lemma norm_pi_single_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) :
    ‖(Pi.single a (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro d
  by_cases hda : d = a
  · subst hda; simp
  · simp [Pi.single_eq_of_ne hda]

lemma norm_partialX_le {ι U Θ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : U) (t : ℝ) (θ : Θ → ℝ) (i a : ι) :
    |partialX f x u t θ i a| ≤ ‖fderiv ℝ (fun y ↦ f y u t θ i) x‖ := by
  rw [partialX_def, ← Real.norm_eq_abs]
  exact ((fderiv ℝ (fun y ↦ f y u t θ i) x).le_opNorm (Pi.single a 1)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_pi_single_one_le a))

lemma norm_partialU_le {ι ν Θ : Type*} [Fintype ν] [DecidableEq ν]
    (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : ν → ℝ) (t : ℝ) (θ : Θ → ℝ) (i : ι) (g : ν) :
    |partialU f x u t θ i g| ≤ ‖fderiv ℝ (fun v ↦ f x v t θ i) u‖ := by
  rw [partialU_def, ← Real.norm_eq_abs]
  exact ((fderiv ℝ (fun v ↦ f x v t θ i) u).le_opNorm (Pi.single g 1)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_pi_single_one_le g))

lemma norm_partialXX_le {ι U Θ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : U) (t : ℝ) (θ : Θ → ℝ) (i a c : ι) :
    |partialXX f x u t θ i a c| ≤
      ‖fderiv ℝ (fun y ↦ partialX f y u t θ i a) x‖ := by
  rw [partialXX_def, ← Real.norm_eq_abs]
  exact ((fderiv ℝ (fun y ↦ partialX f y u t θ i a) x).le_opNorm (Pi.single c 1)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_pi_single_one_le c))

lemma norm_partialUU_le {ι ν Θ : Type*} [Fintype ν] [DecidableEq ν]
    (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : ν → ℝ) (t : ℝ) (θ : Θ → ℝ) (i : ι) (g h : ν) :
    |partialUU f x u t θ i g h| ≤
      ‖fderiv ℝ (fun v ↦ partialU f x v t θ i g) u‖ := by
  rw [partialUU_def, ← Real.norm_eq_abs]
  exact ((fderiv ℝ (fun v ↦ partialU f x v t θ i g) u).le_opNorm (Pi.single h 1)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_pi_single_one_le h))

lemma norm_partialXU_le {ι ν Θ : Type*} [DecidableEq ι]
    [Fintype ν] [DecidableEq ν]
    (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ)
    (x : ι → ℝ) (u : ν → ℝ) (t : ℝ) (θ : Θ → ℝ) (i a : ι) (g : ν) :
    |partialXU f x u t θ i a g| ≤
      ‖fderiv ℝ (fun v ↦ partialX f x v t θ i a) u‖ := by
  rw [partialXU_def, ← Real.norm_eq_abs]
  exact ((fderiv ℝ (fun v ↦ partialX f x v t θ i a) u).le_opNorm (Pi.single g 1)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_pi_single_one_le g))

lemma norm_fderiv_partialX_le {ι U Θ : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ} {x : ι → ℝ} {u : U} {t : ℝ} {θ : Θ → ℝ} {i : ι}
    (hf : ContDiff ℝ 2 (fun y ↦ f y u t θ i)) (a : ι) :
    ‖fderiv ℝ (fun y ↦ partialX f y u t θ i a) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ f y u t θ i)) x‖ := by
  let G : (ι → ℝ) → ℝ := fun y ↦ f y u t θ i
  let v : ι → ℝ := Pi.single a 1
  let ev : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hDF : Differentiable ℝ (fderiv ℝ G) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have heq : fderiv ℝ (fun y ↦ partialX f y u t θ i a) x =
      ev.comp (fderiv ℝ (fderiv ℝ G) x) :=
    (ev.hasFDerivAt.comp x (hDF x).hasFDerivAt).fderiv
  have hev : ‖ev‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
    intro L
    rw [one_mul, ContinuousLinearMap.apply_apply]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_pi_single_one_le a))
  rw [heq]
  exact (ev.opNorm_comp_le (fderiv ℝ (fderiv ℝ G) x)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hev)

lemma norm_fderiv_partialU_le {ι ν Θ : Type*} [Fintype ν] [DecidableEq ν]
    {f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ}
    {x : ι → ℝ} {u : ν → ℝ} {t : ℝ} {θ : Θ → ℝ} {i : ι}
    (hf : ContDiff ℝ 2 (fun v ↦ f x v t θ i)) (g : ν) :
    ‖fderiv ℝ (fun v ↦ partialU f x v t θ i g) u‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fun v ↦ f x v t θ i)) u‖ := by
  let G : (ν → ℝ) → ℝ := fun v ↦ f x v t θ i
  let w : ν → ℝ := Pi.single g 1
  let ev : ((ν → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have hDF : Differentiable ℝ (fderiv ℝ G) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have heq : fderiv ℝ (fun v ↦ partialU f x v t θ i g) u =
      ev.comp (fderiv ℝ (fderiv ℝ G) u) :=
    (ev.hasFDerivAt.comp u (hDF u).hasFDerivAt).fderiv
  have hev : ‖ev‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
    intro L
    rw [one_mul, ContinuousLinearMap.apply_apply]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_pi_single_one_le g))
  rw [heq]
  exact (ev.opNorm_comp_le (fderiv ℝ (fderiv ℝ G) u)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hev)

/-- Schwarz symmetry `\partial^2 f_i / (\partial x_a \partial x_c) =
\partial^2 f_i / (\partial x_c \partial x_a)` for state-`C^2` vector fields. -/
theorem partialXX_comm {ι U Θ : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ} {x : ι → ℝ} {u : U} {t : ℝ} {θ : Θ → ℝ} {i : ι}
    (hf : ContDiff ℝ 2 (fun y ↦ f y u t θ i)) (a c : ι) :
    partialXX f x u t θ i a c = partialXX f x u t θ i c a := by
  let G : (ι → ℝ) → ℝ := fun y ↦ f y u t θ i
  have hDF : Differentiable ℝ (fderiv ℝ G) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have heval : ∀ b : ι, fderiv ℝ (fun y ↦ partialX f y u t θ i b) x =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ) : ι → ℝ)).comp
        (fderiv ℝ (fderiv ℝ G) x) := fun b ↦ by
    let v : ι → ℝ := Pi.single b 1
    let ev : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    exact (ev.hasFDerivAt.comp x (hDF x).hasFDerivAt).fderiv
  rw [partialXX_def, partialXX_def, heval a, heval c]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (Pi.single c 1) (Pi.single a 1)

/-- Schwarz symmetry `\partial^2 f_i / (\partial u_g \partial u_h) =
\partial^2 f_i / (\partial u_h \partial u_g)` for control-`C^2` vector fields. -/
theorem partialUU_comm {ι ν Θ : Type*} [Fintype ν] [DecidableEq ν]
    {f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ}
    {x : ι → ℝ} {u : ν → ℝ} {t : ℝ} {θ : Θ → ℝ} {i : ι}
    (hf : ContDiff ℝ 2 (fun v ↦ f x v t θ i)) (g h : ν) :
    partialUU f x u t θ i g h = partialUU f x u t θ i h g := by
  let G : (ν → ℝ) → ℝ := fun v ↦ f x v t θ i
  have hDF : Differentiable ℝ (fderiv ℝ G) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have heval : ∀ k : ν, fderiv ℝ (fun v ↦ partialU f x v t θ i k) u =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : ν → ℝ)).comp
        (fderiv ℝ (fderiv ℝ G) u) := fun k ↦ by
    let w : ν → ℝ := Pi.single k 1
    let ev : ((ν → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
    exact (ev.hasFDerivAt.comp u (hDF u).hasFDerivAt).fderiv
  rw [partialUU_def, partialUU_def, heval g, heval h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (Pi.single h 1) (Pi.single g 1)

end PartialDerivatives

namespace GPCBasis

section Sensitivities

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {κ : Type*} [Fintype κ]

/-- Stochastic Galerkin state-Jacobian entry
`\frac{\partial \mathbf{f}_{ij}}{\partial x_{ab}} =
\frac{\langle (\partial f_i / \partial x_a) \phi_b, \phi_j \rangle}{\langle \phi_j^2 \rangle}`. -/
noncomputable def galerkinStateJac {ι U Θ : Type*} [DecidableEq ι]
    (B : GPCBasis μ κ) (f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ) (θHat : Θ → κ → ℝ)
    (X : ι → κ → ℝ) (u : U) (t : ℝ) (i : ι) (j : κ) (a : ι) (b : κ) : ℝ :=
  gpcInner μ (fun z ↦ partialX f (B.stateEval X z) u t (B.stateEval θHat z) i a * B.phi b z)
    (B.phi j) / B.normSq j

lemma galerkinStateJac_def {ι U Θ : Type*} [DecidableEq ι]
    (B : GPCBasis μ κ) (f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ) (θHat : Θ → κ → ℝ)
    (X : ι → κ → ℝ) (u : U) (t : ℝ) (i : ι) (j : κ) (a : ι) (b : κ) :
    B.galerkinStateJac f θHat X u t i j a b =
      gpcInner μ (fun z ↦ partialX f (B.stateEval X z) u t (B.stateEval θHat z) i a * B.phi b z)
        (B.phi j) / B.normSq j := rfl

/-- Stochastic Galerkin state-Hessian entry
`\frac{\partial^2 \mathbf{f}_{ij}}{\partial x_{ab} \partial x_{cd}} =
\frac{\langle (\partial^2 f_i / (\partial x_a \partial x_c)) \phi_b \phi_d, \phi_j \rangle}
{\langle \phi_j^2 \rangle}`. -/
noncomputable def galerkinStateHess {ι U Θ : Type*} [DecidableEq ι]
    (B : GPCBasis μ κ) (f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ) (θHat : Θ → κ → ℝ)
    (X : ι → κ → ℝ) (u : U) (t : ℝ) (i : ι) (j : κ) (a : ι) (b : κ) (c : ι) (d : κ) : ℝ :=
  gpcInner μ
    (fun z ↦ partialXX f (B.stateEval X z) u t (B.stateEval θHat z) i a c *
      B.phi b z * B.phi d z)
    (B.phi j) / B.normSq j

lemma galerkinStateHess_def {ι U Θ : Type*} [DecidableEq ι]
    (B : GPCBasis μ κ) (f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ) (θHat : Θ → κ → ℝ)
    (X : ι → κ → ℝ) (u : U) (t : ℝ) (i : ι) (j : κ) (a : ι) (b : κ) (c : ι) (d : κ) :
    B.galerkinStateHess f θHat X u t i j a b c d =
      gpcInner μ
        (fun z ↦ partialXX f (B.stateEval X z) u t (B.stateEval θHat z) i a c *
          B.phi b z * B.phi d z)
        (B.phi j) / B.normSq j := rfl

/-- Stochastic Galerkin control-Jacobian entry
`\frac{\partial \mathbf{f}_{ij}}{\partial u_g} =
\frac{\langle \partial f_i / \partial u_g, \phi_j \rangle}{\langle \phi_j^2 \rangle}`. -/
noncomputable def galerkinControlJac {ι ν Θ : Type*} [DecidableEq ν]
    (B : GPCBasis μ κ) (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ) (θHat : Θ → κ → ℝ)
    (X : ι → κ → ℝ) (u : ν → ℝ) (t : ℝ) (i : ι) (j : κ) (g : ν) : ℝ :=
  gpcInner μ (fun z ↦ partialU f (B.stateEval X z) u t (B.stateEval θHat z) i g)
    (B.phi j) / B.normSq j

lemma galerkinControlJac_def {ι ν Θ : Type*} [DecidableEq ν]
    (B : GPCBasis μ κ) (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ) (θHat : Θ → κ → ℝ)
    (X : ι → κ → ℝ) (u : ν → ℝ) (t : ℝ) (i : ι) (j : κ) (g : ν) :
    B.galerkinControlJac f θHat X u t i j g =
      gpcInner μ (fun z ↦ partialU f (B.stateEval X z) u t (B.stateEval θHat z) i g)
        (B.phi j) / B.normSq j := rfl

/-- Stochastic Galerkin control-Hessian entry
`\frac{\partial^2 \mathbf{f}_{ij}}{\partial u_g \partial u_h} =
\frac{\langle \partial^2 f_i / (\partial u_g \partial u_h), \phi_j \rangle}
{\langle \phi_j^2 \rangle}`. -/
noncomputable def galerkinControlHess {ι ν Θ : Type*} [DecidableEq ν]
    (B : GPCBasis μ κ) (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ) (θHat : Θ → κ → ℝ)
    (X : ι → κ → ℝ) (u : ν → ℝ) (t : ℝ) (i : ι) (j : κ) (g h : ν) : ℝ :=
  gpcInner μ (fun z ↦ partialUU f (B.stateEval X z) u t (B.stateEval θHat z) i g h)
    (B.phi j) / B.normSq j

lemma galerkinControlHess_def {ι ν Θ : Type*} [DecidableEq ν]
    (B : GPCBasis μ κ) (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ) (θHat : Θ → κ → ℝ)
    (X : ι → κ → ℝ) (u : ν → ℝ) (t : ℝ) (i : ι) (j : κ) (g h : ν) :
    B.galerkinControlHess f θHat X u t i j g h =
      gpcInner μ (fun z ↦ partialUU f (B.stateEval X z) u t (B.stateEval θHat z) i g h)
        (B.phi j) / B.normSq j := rfl

/-- Stochastic Galerkin mixed state-control Hessian entry
`\frac{\partial^2 \mathbf{f}_{ij}}{\partial x_{ab} \partial u_g} =
\frac{\langle (\partial^2 f_i / (\partial x_a \partial u_g)) \phi_b, \phi_j \rangle}
{\langle \phi_j^2 \rangle}`. -/
noncomputable def galerkinMixedHess {ι ν Θ : Type*} [DecidableEq ι] [DecidableEq ν]
    (B : GPCBasis μ κ) (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ) (θHat : Θ → κ → ℝ)
    (X : ι → κ → ℝ) (u : ν → ℝ) (t : ℝ) (i : ι) (j : κ) (a : ι) (b : κ) (g : ν) : ℝ :=
  gpcInner μ (fun z ↦ partialXU f (B.stateEval X z) u t (B.stateEval θHat z) i a g * B.phi b z)
    (B.phi j) / B.normSq j

lemma galerkinMixedHess_def {ι ν Θ : Type*} [DecidableEq ι] [DecidableEq ν]
    (B : GPCBasis μ κ) (f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ) (θHat : Θ → κ → ℝ)
    (X : ι → κ → ℝ) (u : ν → ℝ) (t : ℝ) (i : ι) (j : κ) (a : ι) (b : κ) (g : ν) :
    B.galerkinMixedHess f θHat X u t i j a b g =
      gpcInner μ
        (fun z ↦ partialXU f (B.stateEval X z) u t (B.stateEval θHat z) i a g * B.phi b z)
        (B.phi j) / B.normSq j := rfl

/-- Symmetry of `B.galerkinStateHess` in the modal index pairs `(a, b)` and `(c, d)` for
state-`C^2` vector fields. -/
theorem galerkinStateHess_comm {ι U Θ : Type*} [Fintype ι] [DecidableEq ι]
    (B : GPCBasis μ κ) {f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    {X : ι → κ → ℝ} {u : U} {t : ℝ} {i : ι}
    (hf : ∀ z, ContDiff ℝ 2 (fun y ↦ f y u t (B.stateEval θHat z) i))
    (j : κ) (a : ι) (b : κ) (c : ι) (d : κ) :
    B.galerkinStateHess f θHat X u t i j a b c d =
      B.galerkinStateHess f θHat X u t i j c d a b := by
  rw [galerkinStateHess_def, galerkinStateHess_def]
  congr 1; congr 1; ext z
  rw [partialXX_comm (hf z) a c]; ring

/-- Symmetry of `B.galerkinControlHess` in `(g, h)` for control-`C^2` vector fields. -/
theorem galerkinControlHess_comm {ι ν Θ : Type*} [Fintype ν] [DecidableEq ν]
    (B : GPCBasis μ κ) {f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    {X : ι → κ → ℝ} {u : ν → ℝ} {t : ℝ} {i : ι}
    (hf : ∀ z, ContDiff ℝ 2 (fun v ↦ f (B.stateEval X z) v t (B.stateEval θHat z) i))
    (j : κ) (g h : ν) :
    B.galerkinControlHess f θHat X u t i j g h =
      B.galerkinControlHess f θHat X u t i j h g := by
  rw [galerkinControlHess_def, galerkinControlHess_def]
  congr 1; congr 1; ext z
  rw [partialUU_comm (hf z) g h]

/-! #### Pointwise Modal Chain-Rule Identities -/

/-- Pointwise chain rule for differentiating `f_i(B.stateEval (update X a (update (X a) b ξ)) z)`
with respect to `ξ`: the derivative equals `(\partial f_i / \partial x_a) \phi_b(z)`. -/
theorem hasDerivAt_comp_stateEval_coord_at {ι U Θ : Type*} [Finite ι] [DecidableEq ι]
    [DecidableEq κ] (B : GPCBasis μ κ) {f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ}
    {θHat : Θ → κ → ℝ} {X : ι → κ → ℝ} {u : U} {t : ℝ} {i a : ι} {b : κ} {z : Ω} {ξ₀ : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f y u t (B.stateEval θHat z) i)
      (B.stateEval (Function.update X a (Function.update (X a) b ξ₀)) z)) :
    HasDerivAt
      (fun ξ ↦ f (B.stateEval (Function.update X a (Function.update (X a) b ξ)) z)
        u t (B.stateEval θHat z) i)
      (partialX f (B.stateEval (Function.update X a (Function.update (X a) b ξ₀)) z)
        u t (B.stateEval θHat z) i a * B.phi b z) ξ₀ := by
  have _ := Fintype.ofFinite ι
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt ξ₀ (B.hasDerivAt_stateEval_coord_at X a b z ξ₀)
  rwa [clm_apply_pi_single] at hcomp

/-- Modal partial derivative identity `\partial f_i / \partial x_{ab} =
(\partial f_i / \partial x_a) \phi_b(z)` at sample `z : Ω`. -/
theorem modalPartial_stateEval_eq {ι U Θ : Type*} [Finite ι] [DecidableEq ι] [DecidableEq κ]
    (B : GPCBasis μ κ) {f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    {X : ι → κ → ℝ} {u : U} {t : ℝ} {i a : ι} {b : κ} {z : Ω}
    (hf : DifferentiableAt ℝ (fun y ↦ f y u t (B.stateEval θHat z) i) (B.stateEval X z)) :
    modalPartial (fun Y ↦ f (B.stateEval Y z) u t (B.stateEval θHat z) i) a b X =
      partialX f (B.stateEval X z) u t (B.stateEval θHat z) i a * B.phi b z := by
  have _ := Fintype.ofFinite ι
  have h0 : Function.update X a (Function.update (X a) b (X a b)) = X :=
    updateModalCoeff_eq_self X a b
  have hd := B.hasDerivAt_comp_stateEval_coord_at (X := X) (a := a) (b := b) (ξ₀ := X a b)
    (by rwa [h0])
  rw [h0] at hd
  exact hd.deriv

/-- Second modal partial derivative identity `\partial^2 f_i / (\partial x_{ab} \partial x_{cd}) =
(\partial^2 f_i / (\partial x_a \partial x_c)) \phi_b(z) \phi_d(z)` at sample `z : Ω`. -/
theorem modalPartial_modalPartial_stateEval_eq {ι U Θ : Type*} [Finite ι] [DecidableEq ι]
    [DecidableEq κ] (B : GPCBasis μ κ) {f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ}
    {θHat : Θ → κ → ℝ} {X : ι → κ → ℝ} {u : U} {t : ℝ} {i a c : ι} {b d : κ} {z : Ω}
    {s : Set ℝ} (hs : s ∈ 𝓝 (X c d))
    (hf : ∀ ξ ∈ s, DifferentiableAt ℝ (fun y ↦ f y u t (B.stateEval θHat z) i)
      (B.stateEval (updateModalCoeff X c d ξ) z))
    (hf' : DifferentiableAt ℝ (fun y ↦ partialX f y u t (B.stateEval θHat z) i a)
      (B.stateEval X z)) :
    modalPartial
      (modalPartial (fun Y ↦ f (B.stateEval Y z) u t (B.stateEval θHat z) i) a b) c d X =
      partialXX f (B.stateEval X z) u t (B.stateEval θHat z) i a c *
        B.phi b z * B.phi d z := by
  have _ := Fintype.ofFinite ι
  have hev : (fun ξ ↦ modalPartial
        (fun Y ↦ f (B.stateEval Y z) u t (B.stateEval θHat z) i) a b
        (updateModalCoeff X c d ξ)) =ᶠ[𝓝 (X c d)]
      fun ξ ↦ partialX f (B.stateEval (updateModalCoeff X c d ξ) z)
        u t (B.stateEval θHat z) i a * B.phi b z := by
    filter_upwards [hs] with ξ hξ
    exact B.modalPartial_stateEval_eq (hf ξ hξ)
  have hcomp : HasDerivAt
      (fun ξ ↦ partialX f (B.stateEval (updateModalCoeff X c d ξ) z)
        u t (B.stateEval θHat z) i a * B.phi b z)
      ((partialXX f (B.stateEval X z) u t (B.stateEval θHat z) i a c * B.phi d z) *
        B.phi b z) (X c d) := by
    have h0 : Function.update X c (Function.update (X c) d (X c d)) = X := by
      simp
    have hf'₀ : DifferentiableAt ℝ (fun y ↦ partialX f y u t (B.stateEval θHat z) i a)
        (B.stateEval (Function.update X c (Function.update (X c) d (X c d))) z) := by
      rwa [h0]
    have hd := hf'₀.hasFDerivAt.comp_hasDerivAt
      (X c d) (B.hasDerivAt_stateEval_coord X c d z)
    rw [clm_apply_pi_single, h0] at hd
    simpa only [updateModalCoeff_def, partialXX_def, Function.comp_apply] using
      hd.mul_const (B.phi b z)
  rw [modalPartial_def, (hev.hasDerivAt_iff.mpr hcomp).deriv]
  ring

/-! #### Exact Parametric-Integral Galerkin Sensitivity Theorems -/

private lemma hasDerivAt_gpcInner_div_normSq (B : GPCBasis μ κ) {G G' : ℝ → Ω → ℝ}
    {s : Set ℝ} {ξ₀ : ℝ} {bound : Ω → ℝ} {j : κ}
    (hs : s ∈ 𝓝 ξ₀)
    (hG_meas : ∀ᶠ ξ in 𝓝 ξ₀, AEStronglyMeasurable (G ξ) μ)
    (hG_int : Integrable (fun z ↦ G ξ₀ z * B.phi j z) μ)
    (hG'_meas : AEStronglyMeasurable (G' ξ₀) μ)
    (h_bound : ∀ᵐ z ∂μ, ∀ ξ ∈ s, |G' ξ z * B.phi j z| ≤ bound z)
    (hbound_int : Integrable bound μ)
    (h_diff : ∀ᵐ z ∂μ, ∀ ξ ∈ s, HasDerivAt (fun η ↦ G η z) (G' ξ z) ξ) :
    HasDerivAt (fun ξ ↦ gpcInner μ (G ξ) (B.phi j) / B.normSq j)
      (gpcInner μ (G' ξ₀) (B.phi j) / B.normSq j) ξ₀ := by
  have hphi_meas : AEStronglyMeasurable (B.phi j) μ := (B.memLp_phi j).aestronglyMeasurable
  have hF_meas : ∀ᶠ ξ in 𝓝 ξ₀, AEStronglyMeasurable (fun z ↦ G ξ z * B.phi j z) μ :=
    hG_meas.mono fun _ hξ ↦ hξ.mul hphi_meas
  have hF'_meas : AEStronglyMeasurable (fun z ↦ G' ξ₀ z * B.phi j z) μ :=
    hG'_meas.mul hphi_meas
  have h_norm_bound : ∀ᵐ z ∂μ, ∀ ξ ∈ s, ‖G' ξ z * B.phi j z‖ ≤ bound z :=
    h_bound.mono fun z hz ξ hξ ↦ by simpa only [Real.norm_eq_abs] using hz ξ hξ
  have hF_diff : ∀ᵐ z ∂μ, ∀ ξ ∈ s,
      HasDerivAt (fun η ↦ G η z * B.phi j z) (G' ξ z * B.phi j z) ξ :=
    h_diff.mono fun z hz ξ hξ ↦ (hz ξ hξ).mul_const (B.phi j z)
  have key := (_root_.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hG_int
    hF'_meas h_norm_bound hbound_int hF_diff).2
  simp only [← gpcInner_def] at key
  exact key.div_const (B.normSq j)

/-- Exact stochastic Galerkin state-Jacobian projection formula (both the intermediate modal
chain-rule quotient `\langle (\partial f_i / \partial x_{ab}) \phi_j \rangle / \langle \phi_j^2
\rangle` and the expanded basis-product form `B.galerkinStateJac`). -/
theorem hasDerivAt_galerkinRHS_state {ι U Θ : Type*} [Finite ι] [DecidableEq ι] [DecidableEq κ]
    (B : GPCBasis μ κ) {f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    {X : ι → κ → ℝ} {u : U} {t : ℝ} {i a : ι} {j b : κ} {s : Set ℝ} {bound : Ω → ℝ}
    (hs : s ∈ 𝓝 (X a b))
    (hf_meas : ∀ᶠ ξ in 𝓝 (X a b), AEStronglyMeasurable
      (fun z ↦ f (B.stateEval (updateModalCoeff X a b ξ) z) u t (B.stateEval θHat z) i) μ)
    (hf_int : Integrable
      (fun z ↦ f (B.stateEval X z) u t (B.stateEval θHat z) i * B.phi j z) μ)
    (hf'_meas : AEStronglyMeasurable
      (fun z ↦ partialX f (B.stateEval X z) u t (B.stateEval θHat z) i a) μ)
    (h_bound : ∀ᵐ z ∂μ, ∀ ξ ∈ s,
      |partialX f (B.stateEval (updateModalCoeff X a b ξ) z) u t (B.stateEval θHat z) i a *
        B.phi b z * B.phi j z| ≤ bound z)
    (hbound_int : Integrable bound μ)
    (hf_diff : ∀ᵐ z ∂μ, ∀ ξ ∈ s,
      DifferentiableAt ℝ (fun y ↦ f y u t (B.stateEval θHat z) i)
        (B.stateEval (updateModalCoeff X a b ξ) z)) :
    HasDerivAt
        (fun ξ ↦ B.galerkinRHS f θHat (Function.update X a (Function.update (X a) b ξ)) u t i j)
        (B.galerkinStateJac f θHat X u t i j a b) (X a b) ∧
      modalPartial (fun Y ↦ B.galerkinRHS f θHat Y u t i j) a b X =
        gpcInner μ
          (fun z ↦ modalPartial (fun Y ↦ f (B.stateEval Y z) u t (B.stateEval θHat z) i) a b X)
          (B.phi j) / B.normSq j ∧
      gpcInner μ
          (fun z ↦ modalPartial (fun Y ↦ f (B.stateEval Y z) u t (B.stateEval θHat z) i) a b X)
          (B.phi j) / B.normSq j =
        B.galerkinStateJac f θHat X u t i j a b := by
  have _ := Fintype.ofFinite ι
  have h0 : updateModalCoeff X a b (X a b) = X := updateModalCoeff_eq_self X a b
  have hderiv : HasDerivAt
      (fun ξ ↦ B.galerkinRHS f θHat (Function.update X a (Function.update (X a) b ξ)) u t i j)
      (B.galerkinStateJac f θHat X u t i j a b) (X a b) := by
    let G : ℝ → Ω → ℝ := fun ξ z ↦
      f (B.stateEval (updateModalCoeff X a b ξ) z) u t (B.stateEval θHat z) i
    let G' : ℝ → Ω → ℝ := fun ξ z ↦
      partialX f (B.stateEval (updateModalCoeff X a b ξ) z) u t (B.stateEval θHat z) i a *
        B.phi b z
    have hG_int : Integrable (fun z ↦ G (X a b) z * B.phi j z) μ := by
      simpa only [G, h0] using hf_int
    have hG'_meas : AEStronglyMeasurable (G' (X a b)) μ := by
      change AEStronglyMeasurable (fun z ↦
        partialX f (B.stateEval (updateModalCoeff X a b (X a b)) z) u t
          (B.stateEval θHat z) i a * B.phi b z) μ
      simpa only [h0] using hf'_meas.fun_mul (B.memLp_phi b).aestronglyMeasurable
    have hG_diff : ∀ᵐ z ∂μ, ∀ ξ ∈ s, HasDerivAt (fun η ↦ G η z) (G' ξ z) ξ :=
      hf_diff.mono fun z hz ξ hξ ↦ B.hasDerivAt_comp_stateEval_coord_at (hz ξ hξ)
    have h_key := B.hasDerivAt_gpcInner_div_normSq (G := G) (G' := G') (j := j)
      hs hf_meas hG_int hG'_meas h_bound hbound_int hG_diff
    have heq_lhs : (fun ξ ↦ B.galerkinRHS f θHat
        (Function.update X a (Function.update (X a) b ξ)) u t i j) =
        fun ξ ↦ gpcInner μ (G ξ) (B.phi j) / B.normSq j := by
      ext ξ
      exact B.galerkinRHS_eq_div f θHat _ u t i j
    have heq_rhs : B.galerkinStateJac f θHat X u t i j a b =
        gpcInner μ (G' (X a b)) (B.phi j) / B.normSq j := by
      rw [galerkinStateJac_def, gpcInner_def, gpcInner_def]
      congr 1; congr 1; ext z
      simp only [G', h0]
    rw [heq_lhs, heq_rhs]
    exact h_key
  have hmid : gpcInner μ
      (fun z ↦ modalPartial (fun Y ↦ f (B.stateEval Y z) u t (B.stateEval θHat z) i) a b X)
      (B.phi j) / B.normSq j = B.galerkinStateJac f θHat X u t i j a b := by
    rw [galerkinStateJac_def, gpcInner_def, gpcInner_def]
    congr 1
    refine integral_congr_ae (hf_diff.mono fun z hz ↦ ?_)
    have hx₀ : DifferentiableAt ℝ (fun y ↦ f y u t (B.stateEval θHat z) i) (B.stateEval X z) := by
      simpa only [h0] using hz (X a b) (mem_of_mem_nhds hs)
    dsimp only
    rw [B.modalPartial_stateEval_eq hx₀]
  exact ⟨hderiv, by rw [modalPartial_def]; exact hderiv.deriv.trans hmid.symm, hmid⟩

/-- Exact stochastic Galerkin state-Hessian projection formula (both the intermediate modal
second-partial quotient and the expanded basis-product form `B.galerkinStateHess`). -/
theorem hasDerivAt_galerkinStateJac_state {ι U Θ : Type*} [Finite ι] [DecidableEq ι]
    [DecidableEq κ] (B : GPCBasis μ κ) {f : (ι → ℝ) → U → ℝ → (Θ → ℝ) → ι → ℝ}
    {θHat : Θ → κ → ℝ} {X : ι → κ → ℝ} {u : U} {t : ℝ} {i a c : ι} {j b d : κ}
    {s : Set ℝ} {bound : Ω → ℝ}
    (hs : s ∈ 𝓝 (X c d))
    (hf'_meas : ∀ᶠ ξ in 𝓝 (X c d), AEStronglyMeasurable
      (fun z ↦ partialX f (B.stateEval (updateModalCoeff X c d ξ) z)
        u t (B.stateEval θHat z) i a) μ)
    (hf'_int : Integrable
      (fun z ↦ partialX f (B.stateEval X z) u t (B.stateEval θHat z) i a * B.phi b z * B.phi j z)
      μ)
    (hf''_meas : AEStronglyMeasurable
      (fun z ↦ partialXX f (B.stateEval X z) u t (B.stateEval θHat z) i a c) μ)
    (h_bound : ∀ᵐ z ∂μ, ∀ ξ ∈ s,
      |partialXX f (B.stateEval (updateModalCoeff X c d ξ) z) u t (B.stateEval θHat z) i a c *
        B.phi d z * B.phi b z * B.phi j z| ≤ bound z)
    (hbound_int : Integrable bound μ)
    (hf_diff : ∀ᵐ z ∂μ, ∀ ξ ∈ s,
      DifferentiableAt ℝ (fun y ↦ f y u t (B.stateEval θHat z) i)
        (B.stateEval (updateModalCoeff X c d ξ) z))
    (hf'_diff : ∀ᵐ z ∂μ, ∀ ξ ∈ s,
      DifferentiableAt ℝ (fun y ↦ partialX f y u t (B.stateEval θHat z) i a)
        (B.stateEval (updateModalCoeff X c d ξ) z)) :
    HasDerivAt
        (fun ξ ↦ B.galerkinStateJac f θHat
          (Function.update X c (Function.update (X c) d ξ)) u t i j a b)
        (B.galerkinStateHess f θHat X u t i j a b c d) (X c d) ∧
      modalPartial (fun Y ↦ B.galerkinStateJac f θHat Y u t i j a b) c d X =
        gpcInner μ
          (fun z ↦ modalPartial
            (modalPartial (fun Y ↦ f (B.stateEval Y z) u t (B.stateEval θHat z) i) a b) c d X)
          (B.phi j) / B.normSq j ∧
      gpcInner μ
          (fun z ↦ modalPartial
            (modalPartial (fun Y ↦ f (B.stateEval Y z) u t (B.stateEval θHat z) i) a b) c d X)
          (B.phi j) / B.normSq j =
        B.galerkinStateHess f θHat X u t i j a b c d := by
  have _ := Fintype.ofFinite ι
  have h0 : updateModalCoeff X c d (X c d) = X := updateModalCoeff_eq_self X c d
  have hderiv : HasDerivAt
      (fun ξ ↦ B.galerkinStateJac f θHat
        (Function.update X c (Function.update (X c) d ξ)) u t i j a b)
      (B.galerkinStateHess f θHat X u t i j a b c d) (X c d) := by
    let G : ℝ → Ω → ℝ := fun ξ z ↦
      partialX f (B.stateEval (updateModalCoeff X c d ξ) z)
        u t (B.stateEval θHat z) i a * B.phi b z
    let G' : ℝ → Ω → ℝ := fun ξ z ↦
      (partialXX f (B.stateEval (updateModalCoeff X c d ξ) z)
        u t (B.stateEval θHat z) i a c * B.phi d z) * B.phi b z
    have hG_meas : ∀ᶠ ξ in 𝓝 (X c d), AEStronglyMeasurable (G ξ) μ :=
      hf'_meas.mono fun _ hξ ↦ hξ.mul (B.memLp_phi b).aestronglyMeasurable
    have hG_int : Integrable (fun z ↦ G (X c d) z * B.phi j z) μ := by
      simpa only [G, h0] using hf'_int
    have hG'_meas : AEStronglyMeasurable (G' (X c d)) μ := by
      change AEStronglyMeasurable (fun z ↦
        (partialXX f (B.stateEval (updateModalCoeff X c d (X c d)) z)
          u t (B.stateEval θHat z) i a c * B.phi d z) * B.phi b z) μ
      simpa only [h0] using
        (hf''_meas.fun_mul (B.memLp_phi d).aestronglyMeasurable).fun_mul
          (B.memLp_phi b).aestronglyMeasurable
    have hG_bound : ∀ᵐ z ∂μ, ∀ ξ ∈ s, |G' ξ z * B.phi j z| ≤ bound z :=
      h_bound.mono fun z hz ξ hξ ↦ by
        simpa only [G', mul_assoc] using hz ξ hξ
    have hG_diff : ∀ᵐ z ∂μ, ∀ ξ ∈ s, HasDerivAt (fun η ↦ G η z) (G' ξ z) ξ := by
      refine hf'_diff.mono fun z hz ξ hξ ↦ ?_
      have hd := (hz ξ hξ).hasFDerivAt.comp_hasDerivAt ξ
        (B.hasDerivAt_stateEval_coord_at X c d z ξ)
      rw [clm_apply_pi_single] at hd
      exact hd.mul_const (B.phi b z)
    have h_key := B.hasDerivAt_gpcInner_div_normSq (G := G) (G' := G') (j := j)
      hs hG_meas hG_int hG'_meas hG_bound hbound_int hG_diff
    have heq_lhs : (fun ξ ↦ B.galerkinStateJac f θHat
        (Function.update X c (Function.update (X c) d ξ)) u t i j a b) =
        fun ξ ↦ gpcInner μ (G ξ) (B.phi j) / B.normSq j := by
      ext ξ
      exact B.galerkinStateJac_def f θHat _ u t i j a b
    have heq_rhs : B.galerkinStateHess f θHat X u t i j a b c d =
        gpcInner μ (G' (X c d)) (B.phi j) / B.normSq j := by
      rw [galerkinStateHess_def, gpcInner_def, gpcInner_def]
      congr 1; congr 1; ext z
      simp only [G', h0]; ring
    rw [heq_lhs, heq_rhs]
    exact h_key
  have hmid : gpcInner μ
      (fun z ↦ modalPartial
        (modalPartial (fun Y ↦ f (B.stateEval Y z) u t (B.stateEval θHat z) i) a b) c d X)
      (B.phi j) / B.normSq j = B.galerkinStateHess f θHat X u t i j a b c d := by
    rw [galerkinStateHess_def, gpcInner_def, gpcInner_def]
    congr 1
    refine integral_congr_ae ((hf_diff.and hf'_diff).mono fun z ⟨h1, h2⟩ ↦ ?_)
    have h2₀ : DifferentiableAt ℝ (fun y ↦ partialX f y u t (B.stateEval θHat z) i a)
        (B.stateEval X z) := by
      simpa only [h0] using h2 (X c d) (mem_of_mem_nhds hs)
    dsimp only
    rw [B.modalPartial_modalPartial_stateEval_eq hs h1 h2₀]
  exact ⟨hderiv, by rw [modalPartial_def]; exact hderiv.deriv.trans hmid.symm, hmid⟩

/-- Exact stochastic Galerkin control-Jacobian projection formula
`\partial \mathbf{f}_{ij} / \partial u_g =
\langle (\partial f_i / \partial u_g) \phi_j \rangle / \langle \phi_j^2 \rangle`. -/
theorem hasDerivAt_galerkinRHS_control {ι ν Θ : Type*} [Finite ν] [DecidableEq ν]
    (B : GPCBasis μ κ) {f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    {X : ι → κ → ℝ} {u : ν → ℝ} {t : ℝ} {i : ι} {j : κ} {g : ν} {s : Set ℝ} {bound : Ω → ℝ}
    (hs : s ∈ 𝓝 (u g))
    (hf_meas : ∀ᶠ ξ in 𝓝 (u g), AEStronglyMeasurable
      (fun z ↦ f (B.stateEval X z) (Function.update u g ξ) t (B.stateEval θHat z) i) μ)
    (hf_int : Integrable
      (fun z ↦ f (B.stateEval X z) u t (B.stateEval θHat z) i * B.phi j z) μ)
    (hf'_meas : AEStronglyMeasurable
      (fun z ↦ partialU f (B.stateEval X z) u t (B.stateEval θHat z) i g) μ)
    (h_bound : ∀ᵐ z ∂μ, ∀ ξ ∈ s,
      |partialU f (B.stateEval X z) (Function.update u g ξ) t (B.stateEval θHat z) i g *
        B.phi j z| ≤ bound z)
    (hbound_int : Integrable bound μ)
    (hf_diff : ∀ᵐ z ∂μ, ∀ ξ ∈ s,
      DifferentiableAt ℝ (fun v ↦ f (B.stateEval X z) v t (B.stateEval θHat z) i)
        (Function.update u g ξ)) :
    HasDerivAt
      (fun ξ ↦ B.galerkinRHS f θHat X (Function.update u g ξ) t i j)
      (B.galerkinControlJac f θHat X u t i j g) (u g) := by
  have _ := Fintype.ofFinite ν
  have h0 : Function.update u g (u g) = u := Function.update_eq_self g u
  let G : ℝ → Ω → ℝ := fun ξ z ↦
    f (B.stateEval X z) (Function.update u g ξ) t (B.stateEval θHat z) i
  let G' : ℝ → Ω → ℝ := fun ξ z ↦
    partialU f (B.stateEval X z) (Function.update u g ξ) t (B.stateEval θHat z) i g
  have hG_int : Integrable (fun z ↦ G (u g) z * B.phi j z) μ := by
    simpa only [G, h0] using hf_int
  have hG'_meas : AEStronglyMeasurable (G' (u g)) μ := by
    simpa only [G', h0] using hf'_meas
  have hG_diff : ∀ᵐ z ∂μ, ∀ ξ ∈ s, HasDerivAt (fun η ↦ G η z) (G' ξ z) ξ := by
    refine hf_diff.mono fun z hz ξ hξ ↦ ?_
    have hd := (hz ξ hξ).hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_update_coord_at u g ξ)
    rwa [← partialU_def] at hd
  have h_key := B.hasDerivAt_gpcInner_div_normSq (G := G) (G' := G') (j := j)
    hs hf_meas hG_int hG'_meas h_bound hbound_int hG_diff
  have heq_lhs : (fun ξ ↦ B.galerkinRHS f θHat X (Function.update u g ξ) t i j) =
      fun ξ ↦ gpcInner μ (G ξ) (B.phi j) / B.normSq j := by
    ext ξ
    exact B.galerkinRHS_eq_div f θHat X _ t i j
  have heq_rhs : B.galerkinControlJac f θHat X u t i j g =
      gpcInner μ (G' (u g)) (B.phi j) / B.normSq j := by
    rw [galerkinControlJac_def, gpcInner_def, gpcInner_def]
    congr 1; congr 1; ext z
    simp only [G', h0]
  rw [heq_lhs, heq_rhs]
  exact h_key

/-- Exact stochastic Galerkin control-Hessian projection formula
`\partial^2 \mathbf{f}_{ij} / (\partial u_g \partial u_h) =
\langle (\partial^2 f_i / (\partial u_g \partial u_h)) \phi_j \rangle /
\langle \phi_j^2 \rangle`. -/
theorem hasDerivAt_galerkinControlJac_control {ι ν Θ : Type*} [Finite ν] [DecidableEq ν]
    (B : GPCBasis μ κ) {f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    {X : ι → κ → ℝ} {u : ν → ℝ} {t : ℝ} {i : ι} {j : κ} {g h : ν} {s : Set ℝ} {bound : Ω → ℝ}
    (hs : s ∈ 𝓝 (u h))
    (hf'_meas : ∀ᶠ ξ in 𝓝 (u h), AEStronglyMeasurable
      (fun z ↦ partialU f (B.stateEval X z) (Function.update u h ξ) t
        (B.stateEval θHat z) i g) μ)
    (hf'_int : Integrable
      (fun z ↦ partialU f (B.stateEval X z) u t (B.stateEval θHat z) i g * B.phi j z) μ)
    (hf''_meas : AEStronglyMeasurable
      (fun z ↦ partialUU f (B.stateEval X z) u t (B.stateEval θHat z) i g h) μ)
    (h_bound : ∀ᵐ z ∂μ, ∀ ξ ∈ s,
      |partialUU f (B.stateEval X z) (Function.update u h ξ) t (B.stateEval θHat z) i g h *
        B.phi j z| ≤ bound z)
    (hbound_int : Integrable bound μ)
    (hf'_diff : ∀ᵐ z ∂μ, ∀ ξ ∈ s,
      DifferentiableAt ℝ (fun v ↦ partialU f (B.stateEval X z) v t (B.stateEval θHat z) i g)
        (Function.update u h ξ)) :
    HasDerivAt
      (fun ξ ↦ B.galerkinControlJac f θHat X (Function.update u h ξ) t i j g)
      (B.galerkinControlHess f θHat X u t i j g h) (u h) := by
  have _ := Fintype.ofFinite ν
  have h0 : Function.update u h (u h) = u := Function.update_eq_self h u
  let G : ℝ → Ω → ℝ := fun ξ z ↦
    partialU f (B.stateEval X z) (Function.update u h ξ) t (B.stateEval θHat z) i g
  let G' : ℝ → Ω → ℝ := fun ξ z ↦
    partialUU f (B.stateEval X z) (Function.update u h ξ) t (B.stateEval θHat z) i g h
  have hG_int : Integrable (fun z ↦ G (u h) z * B.phi j z) μ := by
    simpa only [G, h0] using hf'_int
  have hG'_meas : AEStronglyMeasurable (G' (u h)) μ := by
    simpa only [G', h0] using hf''_meas
  have hG_diff : ∀ᵐ z ∂μ, ∀ ξ ∈ s, HasDerivAt (fun η ↦ G η z) (G' ξ z) ξ := by
    refine hf'_diff.mono fun z hz ξ hξ ↦ ?_
    have hd := (hz ξ hξ).hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_update_coord_at u h ξ)
    rwa [← partialUU_def] at hd
  have h_key := B.hasDerivAt_gpcInner_div_normSq (G := G) (G' := G') (j := j)
    hs hf'_meas hG_int hG'_meas h_bound hbound_int hG_diff
  have heq_lhs : (fun ξ ↦ B.galerkinControlJac f θHat X (Function.update u h ξ) t i j g) =
      fun ξ ↦ gpcInner μ (G ξ) (B.phi j) / B.normSq j := by
    ext ξ
    exact B.galerkinControlJac_def f θHat X _ t i j g
  have heq_rhs : B.galerkinControlHess f θHat X u t i j g h =
      gpcInner μ (G' (u h)) (B.phi j) / B.normSq j := by
    rw [galerkinControlHess_def, gpcInner_def, gpcInner_def]
    congr 1; congr 1; ext z
    simp only [G', h0]
  rw [heq_lhs, heq_rhs]
  exact h_key

/-- Exact stochastic Galerkin mixed state-control Hessian projection formula
`\partial^2 \mathbf{f}_{ij} / (\partial x_{ab} \partial u_g) =
\langle (\partial^2 f_i / (\partial x_a \partial u_g)) \phi_b \phi_j \rangle /
\langle \phi_j^2 \rangle`. -/
theorem hasDerivAt_galerkinStateJac_control {ι ν Θ : Type*} [DecidableEq ι]
    [Finite ν] [DecidableEq ν] (B : GPCBasis μ κ)
    {f : (ι → ℝ) → (ν → ℝ) → ℝ → (Θ → ℝ) → ι → ℝ} {θHat : Θ → κ → ℝ}
    {X : ι → κ → ℝ} {u : ν → ℝ} {t : ℝ} {i a : ι} {j b : κ} {g : ν} {s : Set ℝ} {bound : Ω → ℝ}
    (hs : s ∈ 𝓝 (u g))
    (hf'_meas : ∀ᶠ ξ in 𝓝 (u g), AEStronglyMeasurable
      (fun z ↦ partialX f (B.stateEval X z) (Function.update u g ξ) t
        (B.stateEval θHat z) i a) μ)
    (hf'_int : Integrable
      (fun z ↦ partialX f (B.stateEval X z) u t (B.stateEval θHat z) i a * B.phi b z * B.phi j z)
      μ)
    (hf''_meas : AEStronglyMeasurable
      (fun z ↦ partialXU f (B.stateEval X z) u t (B.stateEval θHat z) i a g) μ)
    (h_bound : ∀ᵐ z ∂μ, ∀ ξ ∈ s,
      |partialXU f (B.stateEval X z) (Function.update u g ξ) t (B.stateEval θHat z) i a g *
        B.phi b z * B.phi j z| ≤ bound z)
    (hbound_int : Integrable bound μ)
    (hf'_diff : ∀ᵐ z ∂μ, ∀ ξ ∈ s,
      DifferentiableAt ℝ (fun v ↦ partialX f (B.stateEval X z) v t (B.stateEval θHat z) i a)
        (Function.update u g ξ)) :
    HasDerivAt
      (fun ξ ↦ B.galerkinStateJac f θHat X (Function.update u g ξ) t i j a b)
      (B.galerkinMixedHess f θHat X u t i j a b g) (u g) := by
  have _ := Fintype.ofFinite ν
  have h0 : Function.update u g (u g) = u := Function.update_eq_self g u
  let G : ℝ → Ω → ℝ := fun ξ z ↦
    partialX f (B.stateEval X z) (Function.update u g ξ) t (B.stateEval θHat z) i a * B.phi b z
  let G' : ℝ → Ω → ℝ := fun ξ z ↦
    partialXU f (B.stateEval X z) (Function.update u g ξ) t (B.stateEval θHat z) i a g * B.phi b z
  have hG_meas : ∀ᶠ ξ in 𝓝 (u g), AEStronglyMeasurable (G ξ) μ :=
    hf'_meas.mono fun _ hξ ↦ hξ.mul (B.memLp_phi b).aestronglyMeasurable
  have hG_int : Integrable (fun z ↦ G (u g) z * B.phi j z) μ := by
    simpa only [G, h0] using hf'_int
  have hG'_meas : AEStronglyMeasurable (G' (u g)) μ := by
    change AEStronglyMeasurable (fun z ↦
      partialXU f (B.stateEval X z) (Function.update u g (u g)) t
        (B.stateEval θHat z) i a g * B.phi b z) μ
    simpa only [h0] using hf''_meas.fun_mul (B.memLp_phi b).aestronglyMeasurable
  have hG_bound : ∀ᵐ z ∂μ, ∀ ξ ∈ s, |G' ξ z * B.phi j z| ≤ bound z :=
    h_bound.mono fun z hz ξ hξ ↦ by simpa only [G', mul_assoc] using hz ξ hξ
  have hG_diff : ∀ᵐ z ∂μ, ∀ ξ ∈ s, HasDerivAt (fun η ↦ G η z) (G' ξ z) ξ := by
    refine hf'_diff.mono fun z hz ξ hξ ↦ ?_
    have hd := (hz ξ hξ).hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_update_coord_at u g ξ)
    rw [← partialXU_def] at hd
    exact hd.mul_const (B.phi b z)
  have h_key := B.hasDerivAt_gpcInner_div_normSq (G := G) (G' := G') (j := j)
    hs hG_meas hG_int hG'_meas hG_bound hbound_int hG_diff
  have heq_lhs : (fun ξ ↦ B.galerkinStateJac f θHat X (Function.update u g ξ) t i j a b) =
      fun ξ ↦ gpcInner μ (G ξ) (B.phi j) / B.normSq j := by
    ext ξ
    exact B.galerkinStateJac_def f θHat X _ t i j a b
  have heq_rhs : B.galerkinMixedHess f θHat X u t i j a b g =
      gpcInner μ (G' (u g)) (B.phi j) / B.normSq j := by
    rw [galerkinMixedHess_def, gpcInner_def, gpcInner_def]
    congr 1; congr 1; ext z
    simp only [G', h0]
  rw [heq_lhs, heq_rhs]
  exact h_key

end Sensitivities

end GPCBasis

end Papers.arxiv_2409_04468
