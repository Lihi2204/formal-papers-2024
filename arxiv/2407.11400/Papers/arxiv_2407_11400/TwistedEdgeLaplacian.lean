module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumalya Joardar, Atibur Rahaman, "Twisted
   edge Laplacians on finite graphs from a K\"{a}hler structure", arXiv:2407.11400,
   https://arxiv.org/abs/2407.11400v1, DOI: https://doi.org/10.1016/j.geomphys.2025.105719.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11400.TwistedEdgeHilbert

/-!
# Twisted Edge Laplacians on Finite Graphs

This module formalizes the twisted Dolbeault-Dirac operator, the twisted edge Laplacian
$\mathcal{L} = \bar{\partial}_{\mathcal{E}}^\dagger \bar{\partial}_{\mathcal{E}}$, and the
unit-potential formulas from the second half of
Section 3 of Joardar and Rahaman (*Twisted Edge Laplacians on finite graphs from a Kähler
structure*, `arXiv:2407.11400v1`) under standard Lean axioms:

- `delBarEOnHilbert`, `dolbeaultDiracCLM`, `isSelfAdjoint_dolbeaultDiracCLM`: the block operator
  $\bar{\partial}_{\mathcal{E}}$ on `TwistedDolbeaultHilbert n E` with
  $\bar{\partial}_{\mathcal{E}}^2 = 0 = (\bar{\partial}_{\mathcal{E}}^\dagger)^2$ and the
  self-adjoint Dolbeault-Dirac operator $\mathcal{D} = \bar{\partial}_{\mathcal{E}} +
  \bar{\partial}_{\mathcal{E}}^\dagger$.
- `twistedEdgeLaplacian`, `twistedEdgeLaplacianHilbert`, `edgeHilbertEquiv_twistedEdgeLaplacian`,
  `inner_twistedEdgeLaplacianHilbert_nonneg`: the algebraic and Hilbert-space twisted edge
  Laplacians $\mathcal{L} = \bar{\partial}_{\mathcal{E}}^\dagger \bar{\partial}_{\mathcal{E}}$,
  the general potential expansion `twistedEdgeLaplacian_edgeChi`, self-adjointness, and positivity.
- `unitPotential`, `unitPotentialLaplacian`, `outDeg`, `unitPotentialLaplacian_edgeChi`,
  `unitPotentialLaplacian_apply`, `unitPotentialLaplacian_edgeChi_apply`,
  `unitPotentialLaplacian_fixedNu_counterexample`: the unit-potential ($c = 1$) formulas
  `\label{laplacian formula}` (with repaired dummy target index $\nu'$) and `\label{Euclidean}`,
  together with a directed $3$-gon counterexample showing that a fixed target index $\nu$ in
  `\label{laplacian formula}` disagrees with the operator action.
-/

public section

namespace Papers.arxiv_2407_11400

open MulOpposite QuantumKahler TauCeti
open scoped BigOperators InnerProductSpace

noncomputable section

/-! ### 1. Block Operator `∂̄_E`, `∂̄_E†`, and Dolbeault-Dirac Operator on `H` -/

/-- The `(0, 1)`-connection `∂̄_E` viewed as a bounded block operator on
`TwistedDolbeaultHilbert n E`, sending `(x₁, x₂)` to
`(0, edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap x₁)`. -/
def delBarEOnHilbert (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    TwistedDolbeaultHilbert n E →L[ℂ] TwistedDolbeaultHilbert n E :=
  ({ toFun := fun x ↦ WithLp.toLp 2
      (0, edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap x.ofLp.1)
     map_add' := fun x y ↦ (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by
       change (edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap)
           (x.ofLp.1 + y.ofLp.1) = _
       rw [map_add]; rfl))
     map_smul' := fun c x ↦ (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by
       change (edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap)
           (c • x.ofLp.1) = _
       rw [map_smul]; rfl)) } :
    TwistedDolbeaultHilbert n E →ₗ[ℂ] TwistedDolbeaultHilbert n E).toContinuousLinearMap

theorem delBarEOnHilbert_fst (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (x : TwistedDolbeaultHilbert n E) :
    (delBarEOnHilbert n E ζ x).ofLp.1 = 0 := by
  change (WithLp.toLp 2 (0, edgeOpToHilbert n E _ x.ofLp.1)).ofLp.1 = 0
  rfl

theorem delBarEOnHilbert_snd (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (x : TwistedDolbeaultHilbert n E) :
    (delBarEOnHilbert n E ζ x).ofLp.2 =
      edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap x.ofLp.1 := by
  change (WithLp.toLp 2 (0, edgeOpToHilbert n E _ x.ofLp.1)).ofLp.2 = _
  rfl

/-- Since `Ω^{0,2}(C(V)) ⊗ E = 0`, `∂̄_E^2 = 0` on `TwistedDolbeaultHilbert n E`. -/
theorem delBarEOnHilbert_sq (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    delBarEOnHilbert n E ζ ∘L delBarEOnHilbert n E ζ = 0 := by
  ext x
  refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
  · exact delBarEOnHilbert_fst n E ζ _
  · change (delBarEOnHilbert n E ζ (delBarEOnHilbert n E ζ x)).ofLp.2 = (0 : EdgeHilbert n E)
    rw [delBarEOnHilbert_snd, delBarEOnHilbert_fst, map_zero]

theorem delBarEOnHilbert_adjoint_fst (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (x : TwistedDolbeaultHilbert n E) :
    (ContinuousLinearMap.adjoint (delBarEOnHilbert n E ζ) x).ofLp.1 =
      (ContinuousLinearMap.adjoint
        (edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap)) x.ofLp.2 := by
  apply ext_inner_left ℂ
  intro u
  let y : TwistedDolbeaultHilbert n E := WithLp.toLp 2 (u, 0)
  have hy := ContinuousLinearMap.adjoint_inner_right (delBarEOnHilbert n E ζ) y x
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at hy
  have hy1 : y.ofLp.1 = u := rfl
  have hy2 : y.ofLp.2 = 0 := rfl
  rw [hy1, hy2, inner_zero_left, add_zero, delBarEOnHilbert_fst, inner_zero_left, zero_add,
    delBarEOnHilbert_snd, hy1] at hy
  rw [hy, ContinuousLinearMap.adjoint_inner_right]

theorem delBarEOnHilbert_adjoint_snd (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (x : TwistedDolbeaultHilbert n E) :
    (ContinuousLinearMap.adjoint (delBarEOnHilbert n E ζ) x).ofLp.2 = 0 := by
  apply ext_inner_left ℂ
  intro v
  let y : TwistedDolbeaultHilbert n E := WithLp.toLp 2 (0, v)
  have hy := ContinuousLinearMap.adjoint_inner_right (delBarEOnHilbert n E ζ) y x
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at hy
  have hy1 : y.ofLp.1 = 0 := rfl
  have hy2 : y.ofLp.2 = v := rfl
  rw [hy1, hy2, inner_zero_left, zero_add, delBarEOnHilbert_fst, delBarEOnHilbert_snd,
    hy1, map_zero, inner_zero_left, zero_add, inner_zero_left] at hy
  rw [inner_zero_right]
  exact hy

/-- Adjoint square vanishes: `(∂̄_E†)^2 = 0` on `TwistedDolbeaultHilbert n E`. -/
theorem delBarEOnHilbert_adjoint_sq (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    ContinuousLinearMap.adjoint (delBarEOnHilbert n E ζ) ∘L
      ContinuousLinearMap.adjoint (delBarEOnHilbert n E ζ) = 0 := by
  ext x
  refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
  · change (ContinuousLinearMap.adjoint (delBarEOnHilbert n E ζ)
        (ContinuousLinearMap.adjoint (delBarEOnHilbert n E ζ) x)).ofLp.1 = (0 : EdgeHilbert n E)
    rw [delBarEOnHilbert_adjoint_fst, delBarEOnHilbert_adjoint_snd, map_zero]
  · exact delBarEOnHilbert_adjoint_snd n E ζ _

/-- Twisted holomorphic Dolbeault-Dirac operator `D = ∂̄_E + ∂̄_E†` on
`TwistedDolbeaultHilbert n E`. -/
def dolbeaultDiracCLM (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    TwistedDolbeaultHilbert n E →L[ℂ] TwistedDolbeaultHilbert n E :=
  delBarEOnHilbert n E ζ + ContinuousLinearMap.adjoint (delBarEOnHilbert n E ζ)

theorem dolbeaultDiracCLM_def (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    dolbeaultDiracCLM n E ζ =
      delBarEOnHilbert n E ζ + ContinuousLinearMap.adjoint (delBarEOnHilbert n E ζ) := by
  change delBarEOnHilbert n E ζ + ContinuousLinearMap.adjoint (delBarEOnHilbert n E ζ) = _
  rfl

/-- `dolbeaultDiracCLM` is self-adjoint on `TwistedDolbeaultHilbert n E`. -/
theorem isSelfAdjoint_dolbeaultDiracCLM (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    IsSelfAdjoint (dolbeaultDiracCLM n E ζ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, dolbeaultDiracCLM_def, add_apply,
    inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  ring

theorem dolbeaultDiracCLM_fst (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (x : TwistedDolbeaultHilbert n E) :
    (dolbeaultDiracCLM n E ζ x).ofLp.1 =
      (ContinuousLinearMap.adjoint
        (edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap)) x.ofLp.2 := by
  rw [dolbeaultDiracCLM_def, add_apply]
  change (delBarEOnHilbert n E ζ x).ofLp.1 +
      (ContinuousLinearMap.adjoint (delBarEOnHilbert n E ζ) x).ofLp.1 = _
  rw [delBarEOnHilbert_fst, delBarEOnHilbert_adjoint_fst, zero_add]

theorem dolbeaultDiracCLM_snd (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (x : TwistedDolbeaultHilbert n E) :
    (dolbeaultDiracCLM n E ζ x).ofLp.2 =
      edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap x.ofLp.1 := by
  rw [dolbeaultDiracCLM_def, add_apply]
  change (delBarEOnHilbert n E ζ x).ofLp.2 +
      (ContinuousLinearMap.adjoint (delBarEOnHilbert n E ζ) x).ofLp.2 = _
  rw [delBarEOnHilbert_snd, delBarEOnHilbert_adjoint_snd, add_zero]

/-! ### 2. The Twisted Edge Laplacian `L = ∂̄_E† ∂̄_E` -/

/-- The twisted edge Laplacian
`L = ∂̄_E† ∂̄_E : EdgeModule (ZMod n) E →ₗ[ℂ] EdgeModule (ZMod n) E`. -/
def twistedEdgeLaplacian (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    EdgeModule (ZMod n) E →ₗ[ℂ] EdgeModule (ZMod n) E :=
  (delBarEAdjoint n E ζ).comp (edgeDelBarConnection n E ζ).toLinearMap

@[simp] theorem twistedEdgeLaplacian_apply (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (ξ : EdgeModule (ZMod n) E) :
    twistedEdgeLaplacian n E ζ ξ = delBarEAdjoint n E ζ (edgeDelBarConnection n E ζ ξ) := by
  change ((delBarEAdjoint n E ζ).comp (edgeDelBarConnection n E ζ).toLinearMap) ξ = _
  rfl

/-- Hilbert-space version `L_H = D_E^* D_E` of `twistedEdgeLaplacian` on `EdgeHilbert n E`. -/
def twistedEdgeLaplacianHilbert (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    EdgeHilbert n E →L[ℂ] EdgeHilbert n E :=
  (ContinuousLinearMap.adjoint (edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap)) ∘L
    edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap

theorem twistedEdgeLaplacianHilbert_apply (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (x : EdgeHilbert n E) :
    twistedEdgeLaplacianHilbert n E ζ x =
      (ContinuousLinearMap.adjoint
        (edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap))
          (edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap x) := by
  change ((ContinuousLinearMap.adjoint
    (edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap)) ∘L
      edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap) x = _
  rfl

/-- Transporting `twistedEdgeLaplacian n E ζ` via `edgeHilbertEquiv` agrees with
`twistedEdgeLaplacianHilbert n E ζ`. -/
theorem edgeHilbertEquiv_twistedEdgeLaplacian (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (ξ : EdgeModule (ZMod n) E) :
    edgeHilbertEquiv n E (twistedEdgeLaplacian n E ζ ξ) =
      twistedEdgeLaplacianHilbert n E ζ (edgeHilbertEquiv n E ξ) := by
  rw [twistedEdgeLaplacian_apply, delBarEAdjoint_def, edgeHilbertEquiv_edgeOpAdjoint,
    twistedEdgeLaplacianHilbert_apply, edgeOpToHilbert_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- On degree `0`, `(∂̄_E + ∂̄_E†)^2` restricts to `twistedEdgeLaplacianHilbert`. -/
theorem dolbeaultDiracCLM_sq_fst_zero (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (x : EdgeHilbert n E) :
    (dolbeaultDiracCLM n E ζ (dolbeaultDiracCLM n E ζ (WithLp.toLp 2 (x, 0)))).ofLp.1 =
      twistedEdgeLaplacianHilbert n E ζ x := by
  rw [dolbeaultDiracCLM_fst, dolbeaultDiracCLM_snd, twistedEdgeLaplacianHilbert_apply]

/-- `twistedEdgeLaplacianHilbert` is self-adjoint on `EdgeHilbert n E`. -/
theorem isSelfAdjoint_twistedEdgeLaplacianHilbert (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    IsSelfAdjoint (twistedEdgeLaplacianHilbert n E ζ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, twistedEdgeLaplacianHilbert_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- Positivity identity `⟨ξ, L ξ⟩_E = ⟨∂̄_E ξ, ∂̄_E ξ⟩_E ≥ 0`. -/
theorem edgeInner_twistedEdgeLaplacian_self (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (ξ : EdgeModule (ZMod n) E) :
    edgeInner n E ξ (twistedEdgeLaplacian n E ζ ξ) =
      form01EdgeInner n E (edgeDelBarConnection n E ζ ξ) (edgeDelBarConnection n E ζ ξ) := by
  rw [twistedEdgeLaplacian_apply, delBarEAdjoint_def]
  exact (form01EdgeInner_apply_eq_edgeInner_adjoint n E
    (edgeDelBarConnection n E ζ).toLinearMap ξ (edgeDelBarConnection n E ζ ξ)).symm

/-- Real non-negativity and vanishing imaginary part of `⟪L_H x, x⟫`. -/
theorem inner_twistedEdgeLaplacianHilbert_nonneg (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (x : EdgeHilbert n E) :
    ⟪twistedEdgeLaplacianHilbert n E ζ x, x⟫_ℂ =
      (‖edgeOpToHilbert n E (edgeDelBarConnection n E ζ).toLinearMap x‖ ^ 2 : ℂ) := by
  rw [twistedEdgeLaplacianHilbert_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Composition `ζ†(ζ(χ_{μ → ν}))` in the basis `{χ_e}`. -/
theorem potentialAdjoint_potential_edgeChi (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (e : ↥E) :
    potentialAdjoint n E ζ (ζ (edgeChi E e)) =
      ∑ e' : ↥E, if e'.1.1 = e.1.1 - 1 then
        potentialCoeffMatrix n E ζ e.1.1 e.1.2 e'.1.2 •
          ∑ e'' : ↥E, if e''.1.1 = e.1.1 then
            star (potentialCoeffMatrix n E ζ e.1.1 e''.1.2 e'.1.2) • edgeChi E e''
          else 0
      else 0 := by
  rw [potential_edgeChi_expansion, map_sum]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  by_cases he' : e'.1.1 = e.1.1 - 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h he')),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h he')), map_smul]
    conv_lhs =>
      arg 2
      rw [show BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n (e.1.1 - 1)) (edgeChi E e') =
          BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e'.1.1) (edgeChi E e') by
          rw [he']]
    rw [potentialAdjoint_tmul_xiBwd01_edgeChi, he', sub_add_cancel]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (he' h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (he' h)), map_zero]

/-- Composition `∇_0†(∇_0(χ_{μ → ν})) = χ_{μ → ν}`. -/
theorem baseDelBarAdjoint_baseDelBar_edgeChi (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (e : ↥E) :
    baseDelBarAdjoint n E (baseDelBarConnection n E (edgeChi E e)) = edgeChi E e := by
  rw [baseDelBarConnection_edgeChi, baseDelBarAdjoint_tmul_xiBwd01_edgeChi]

/-- Composition `∇_0†(ζ(χ_{μ → ν}))`. -/
theorem baseDelBarAdjoint_potential_edgeChi (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (e : ↥E) :
    baseDelBarAdjoint n E (ζ (edgeChi E e)) =
      ∑ e' : ↥E, if e'.1.1 = e.1.1 - 1 then
        potentialCoeffMatrix n E ζ e.1.1 e.1.2 e'.1.2 • edgeChi E e'
      else 0 := by
  rw [potential_edgeChi_expansion, map_sum]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  by_cases he' : e'.1.1 = e.1.1 - 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h he')),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h he')), map_smul]
    conv_lhs =>
      arg 2
      rw [show BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n (e.1.1 - 1)) (edgeChi E e') =
          BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e'.1.1) (edgeChi E e') by
          rw [he']]
    rw [baseDelBarAdjoint_tmul_xiBwd01_edgeChi]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (he' h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (he' h)), map_zero]

/-- Composition `ζ†(∇_0(χ_{μ → ν}))`. -/
theorem potentialAdjoint_baseDelBar_edgeChi (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (e : ↥E) :
    potentialAdjoint n E ζ (baseDelBarConnection n E (edgeChi E e)) =
      ∑ e' : ↥E, if e'.1.1 = e.1.1 + 1 then
        star (potentialCoeffMatrix n E ζ (e.1.1 + 1) e'.1.2 e.1.2) • edgeChi E e'
      else 0 := by
  rw [baseDelBarConnection_edgeChi, potentialAdjoint_tmul_xiBwd01_edgeChi]

/-- General expansion of `L(χ_{μ → ν})` for an arbitrary left `C(V)`-linear potential `ζ`. -/
theorem twistedEdgeLaplacian_edgeChi (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (e : ↥E) :
    twistedEdgeLaplacian n E ζ (edgeChi E e) =
      edgeChi E e +
      (∑ e' : ↥E, if e'.1.1 = e.1.1 - 1 then
        potentialCoeffMatrix n E ζ e.1.1 e.1.2 e'.1.2 • edgeChi E e'
      else 0) +
      (∑ e' : ↥E, if e'.1.1 = e.1.1 + 1 then
        star (potentialCoeffMatrix n E ζ (e.1.1 + 1) e'.1.2 e.1.2) • edgeChi E e'
      else 0) +
      (∑ e' : ↥E, if e'.1.1 = e.1.1 - 1 then
        potentialCoeffMatrix n E ζ e.1.1 e.1.2 e'.1.2 •
          ∑ e'' : ↥E, if e''.1.1 = e.1.1 then
            star (potentialCoeffMatrix n E ζ e.1.1 e''.1.2 e'.1.2) • edgeChi E e''
          else 0
      else 0) := by
  rw [twistedEdgeLaplacian_apply, delBarEAdjoint_eq_add, edgeDelBarConnection_apply,
    LinearMap.add_apply, map_add, map_add, baseDelBarAdjoint_baseDelBar_edgeChi,
    baseDelBarAdjoint_potential_edgeChi, potentialAdjoint_baseDelBar_edgeChi,
    potentialAdjoint_potential_edgeChi]
  abel

/-! ### 3. Unit-Potential Laplacian (`c = 1`), Formula `\label{laplacian formula}`, and
`\label{Euclidean}` -/

/-- The unit left `C(V)`-linear potential `ζ` with all coefficients `c^μ_{ν, ν'} = 1`. -/
def unitPotential (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E) :=
  potentialOfCoeffs n E (fun _ _ _ ↦ 1)

theorem unitPotential_def (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    unitPotential n E = potentialOfCoeffs n E (fun _ _ _ ↦ 1) := by
  change potentialOfCoeffs n E (fun _ _ _ ↦ 1) = _
  rfl

@[simp] theorem potentialCoeffMatrix_unitPotential (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (μ ν ν' : ZMod n) :
    potentialCoeffMatrix n E (unitPotential n E) μ ν ν' =
      if (μ, ν) ∈ E ∧ (μ - 1, ν') ∈ E then 1 else 0 := by
  rw [unitPotential_def, potentialCoeffMatrix_potentialOfCoeffs]

/-- The unit-potential twisted edge Laplacian (`c^μ_{ν, ν'} = 1`). -/
def unitPotentialLaplacian (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n)) :
    EdgeModule (ZMod n) E →ₗ[ℂ] EdgeModule (ZMod n) E :=
  twistedEdgeLaplacian n E (unitPotential n E)

theorem unitPotentialLaplacian_def (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n)) :
    unitPotentialLaplacian n E = twistedEdgeLaplacian n E (unitPotential n E) := by
  change twistedEdgeLaplacian n E (unitPotential n E) = _
  rfl

/-- Out-degree `deg(μ) = #{e ∈ E : s(e) = μ}` at vertex `μ : ZMod n`. -/
def outDeg (n : ℕ) (E : Finset (ZMod n × ZMod n)) (μ : ZMod n) : ℕ :=
  (E.filter fun p : ZMod n × ZMod n ↦ p.1 = μ).card

theorem outDeg_eq_sum_ite (n : ℕ) (E : Finset (ZMod n × ZMod n)) (μ : ZMod n) :
    (outDeg n E μ : ℂ) = ∑ e : ↥E, if e.1.1 = μ then (1 : ℂ) else 0 := by
  rw [outDeg, Finset.card_filter]
  push_cast
  rw [← Finset.sum_coe_sort E (fun p : ZMod n × ZMod n ↦ if p.1 = μ then (1 : ℂ) else 0)]

/-- Repaired `\label{laplacian formula}` (`c = 1`): action of `unitPotentialLaplacian` on
`χ_{μ → ν}` (summing over dummy targets `e'` with `s(e') = μ - 1` and `s(e') = μ + 1`). -/
theorem unitPotentialLaplacian_edgeChi (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (e : ↥E) :
    unitPotentialLaplacian n E (edgeChi E e) =
      (1 + (outDeg n E (e.1.1 - 1) : ℂ)) • edgeChi E e +
      (∑ e' : ↥E, if e'.1.1 = e.1.1 ∧ e'.1.2 ≠ e.1.2 then
        (outDeg n E (e.1.1 - 1) : ℂ) • edgeChi E e' else 0) +
      (∑ e' : ↥E, if e'.1.1 = e.1.1 - 1 then edgeChi E e' else 0) +
      (∑ e' : ↥E, if e'.1.1 = e.1.1 + 1 then edgeChi E e' else 0) := by
  rw [unitPotentialLaplacian_def, twistedEdgeLaplacian_edgeChi]
  have h1 : (∑ e' : ↥E, if e'.1.1 = e.1.1 - 1 then
      potentialCoeffMatrix n E (unitPotential n E) e.1.1 e.1.2 e'.1.2 • edgeChi E e' else 0) =
      ∑ e' : ↥E, if e'.1.1 = e.1.1 - 1 then edgeChi E e' else 0 := by
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    by_cases he' : e'.1.1 = e.1.1 - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h he')),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h he')),
        potentialCoeffMatrix_unitPotential]
      have hmem1 : (e.1.1, e.1.2) ∈ E := e.2
      have hmem2 : (e.1.1 - 1, e'.1.2) ∈ E := he' ▸ e'.2
      simp [hmem1, hmem2]
    · simp [he']
  have h2 : (∑ e' : ↥E, if e'.1.1 = e.1.1 + 1 then
      star (potentialCoeffMatrix n E (unitPotential n E) (e.1.1 + 1) e'.1.2 e.1.2) •
        edgeChi E e' else 0) =
      ∑ e' : ↥E, if e'.1.1 = e.1.1 + 1 then edgeChi E e' else 0 := by
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    by_cases he' : e'.1.1 = e.1.1 + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h he')),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h he')),
        potentialCoeffMatrix_unitPotential]
      have hmem1 : (e.1.1 + 1, e'.1.2) ∈ E := he' ▸ e'.2
      have hmem2 : (e.1.1 + 1 - 1, e.1.2) ∈ E := by rw [add_sub_cancel_right]; exact e.2
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hmem1, hmem2⟩)), star_one, one_smul]
    · simp [he']
  have h3 : (∑ e' : ↥E, if e'.1.1 = e.1.1 - 1 then
      potentialCoeffMatrix n E (unitPotential n E) e.1.1 e.1.2 e'.1.2 •
        ∑ e'' : ↥E, if e''.1.1 = e.1.1 then
          star (potentialCoeffMatrix n E (unitPotential n E) e.1.1 e''.1.2 e'.1.2) •
            edgeChi E e''
        else 0
      else 0) =
      (outDeg n E (e.1.1 - 1) : ℂ) • edgeChi E e +
      ∑ e'' : ↥E, if e''.1.1 = e.1.1 ∧ e''.1.2 ≠ e.1.2 then
        (outDeg n E (e.1.1 - 1) : ℂ) • edgeChi E e'' else 0 := by
    have hinner : ∀ e' : ↥E, e'.1.1 = e.1.1 - 1 →
        potentialCoeffMatrix n E (unitPotential n E) e.1.1 e.1.2 e'.1.2 •
          (∑ e'' : ↥E, if e''.1.1 = e.1.1 then
            star (potentialCoeffMatrix n E (unitPotential n E) e.1.1 e''.1.2 e'.1.2) •
              edgeChi E e''
          else 0) =
        ∑ e'' : ↥E, if e''.1.1 = e.1.1 then edgeChi E e'' else 0 := fun e' he' ↦ by
      rw [potentialCoeffMatrix_unitPotential]
      have hmem1 : (e.1.1, e.1.2) ∈ E := e.2
      have hmem2 : (e.1.1 - 1, e'.1.2) ∈ E := he' ▸ e'.2
      simp only [hmem1, hmem2, and_self, ↓reduceIte, one_smul]
      refine Finset.sum_congr rfl fun e'' _ ↦ ?_
      by_cases he'' : e''.1.1 = e.1.1
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h he'')),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h he'')),
          potentialCoeffMatrix_unitPotential]
        have hmem3 : (e.1.1, e''.1.2) ∈ E := he'' ▸ e''.2
        simp [hmem3, hmem2]
      · simp [he'']
    have hsum3 : (∑ e' : ↥E, if e'.1.1 = e.1.1 - 1 then
        potentialCoeffMatrix n E (unitPotential n E) e.1.1 e.1.2 e'.1.2 •
          (∑ e'' : ↥E, if e''.1.1 = e.1.1 then
            star (potentialCoeffMatrix n E (unitPotential n E) e.1.1 e''.1.2 e'.1.2) •
              edgeChi E e''
          else 0)
        else 0) =
        ∑ e' : ↥E, (if e'.1.1 = e.1.1 - 1 then (1 : ℂ) else 0) •
          ∑ e'' : ↥E, if e''.1.1 = e.1.1 then edgeChi E e'' else 0 := by
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      by_cases he' : e'.1.1 = e.1.1 - 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h he')),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h he')), one_smul, hinner e' he']
      · simp [he']
    rw [hsum3, ← Finset.sum_smul, ← outDeg_eq_sum_ite, Finset.smul_sum]
    have hsplit : (∑ e'' : ↥E, (outDeg n E (e.1.1 - 1) : ℂ) •
        if e''.1.1 = e.1.1 then edgeChi E e'' else 0) =
        (outDeg n E (e.1.1 - 1) : ℂ) • edgeChi E e +
        ∑ e'' : ↥E, if e''.1.1 = e.1.1 ∧ e''.1.2 ≠ e.1.2 then
          (outDeg n E (e.1.1 - 1) : ℂ) • edgeChi E e'' else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
      conv_rhs => arg 2; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
      have he_eq : (outDeg n E (e.1.1 - 1) : ℂ) •
          (if e.1.1 = e.1.1 then edgeChi E e else 0) =
          (outDeg n E (e.1.1 - 1) : ℂ) • edgeChi E e := by simp
      have he_zero : (if e.1.1 = e.1.1 ∧ e.1.2 ≠ e.1.2 then
          (outDeg n E (e.1.1 - 1) : ℂ) • edgeChi E e else 0) = 0 := by simp
      rw [he_eq, he_zero, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
      by_cases hx1 : x.1.1 = e.1.1
      · have hx2 : x.1.2 ≠ e.1.2 := fun h2 ↦ hxe (Subtype.ext (Prod.ext hx1 h2))
        simp [hx1, hx2]
      · simp [hx1]
    exact hsplit
  rw [h1, h2, h3, add_smul, one_smul]
  abel

/-- `\label{Euclidean}` (`c = 1`): coordinate evaluation `L(f)(e)` for any
`f ∈ EdgeModule (ZMod n) E`. -/
theorem unitPotentialLaplacian_apply (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (f : EdgeModule (ZMod n) E) (e : ↥E) :
    unitPotentialLaplacian n E f e =
      f e +
      ∑ e' : ↥E, (if e'.1.1 = e.1.1 then (outDeg n E (e.1.1 - 1) : ℂ) * f e' else 0) +
      ∑ e' : ↥E, (if e.1.1 = e'.1.1 + 1 then f e' else 0) +
      ∑ e' : ↥E, (if e.1.1 = e'.1.1 - 1 then f e' else 0) := by
  conv_lhs => rw [edgeModule_eq_sum_edgeChi f]
  rw [map_sum, EdgeModule.sum_apply]
  have hterm : ∀ x : ↥E,
      ((unitPotentialLaplacian n E) (f x • edgeChi E x)) e =
      (if x = e then f e else 0) +
      (if x.1.1 = e.1.1 then (outDeg n E (e.1.1 - 1) : ℂ) * f x else 0) +
      (if e.1.1 = x.1.1 + 1 then f x else 0) +
      (if e.1.1 = x.1.1 - 1 then f x else 0) := fun x ↦ by
    rw [map_smul, EdgeModule.smul_complex_apply, unitPotentialLaplacian_edgeChi]
    simp only [EdgeModule.add_apply, EdgeModule.smul_complex_apply, EdgeModule.sum_apply,
      edgeChi_apply]
    have hsum_deg :
        (∑ e' : ↥E, (if e'.1.1 = x.1.1 ∧ e'.1.2 ≠ x.1.2 then
          ((outDeg n E (x.1.1 - 1) : ℂ) • edgeChi E e') else 0) e) =
        if x.1.1 = e.1.1 ∧ e.1.2 ≠ x.1.2 then (outDeg n E (e.1.1 - 1) : ℂ) else 0 := by
      have ht : ∀ e' : ↥E,
          (if e'.1.1 = x.1.1 ∧ e'.1.2 ≠ x.1.2 then
            ((outDeg n E (x.1.1 - 1) : ℂ) • edgeChi E e') else 0) e =
          if e' = e then
            if x.1.1 = e.1.1 ∧ e.1.2 ≠ x.1.2 then (outDeg n E (e.1.1 - 1) : ℂ) else 0
          else 0 := fun e' ↦ by
        by_cases he' : e' = e
        · subst he'
          by_cases h1 : e'.1.1 = x.1.1
          · rw [← h1]
            by_cases h2 : e'.1.2 ≠ x.1.2 <;> simp [h2]
          · have h1' : x.1.1 ≠ e'.1.1 := Ne.symm h1
            simp [h1, h1']
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (he' h))]
          split_ifs
          · simp [EdgeModule.smul_complex_apply, Ne.symm he']
          · simp
      simp_rw [ht]
      simp
    have hsplit :
        ((1 + (outDeg n E (x.1.1 - 1) : ℂ)) * (if e = x then 1 else 0) +
          ∑ e' : ↥E, (if e'.1.1 = x.1.1 ∧ e'.1.2 ≠ x.1.2 then
            ((outDeg n E (x.1.1 - 1) : ℂ) • edgeChi E e') else 0) e) =
        (if x = e then 1 else 0) +
          (if x.1.1 = e.1.1 then (outDeg n E (e.1.1 - 1) : ℂ) else 0) := by
      rw [hsum_deg]
      by_cases hxe : x = e
      · subst hxe; simp
      · by_cases h1 : x.1.1 = e.1.1
        · have h2 : e.1.2 ≠ x.1.2 := fun h2 ↦ hxe (Subtype.ext (Prod.ext h1 h2.symm))
          simp [Ne.symm hxe, hxe, h1, h2]
        · simp [Ne.symm hxe, hxe, h1]
    have hs1 : (∑ e' : ↥E, (if e'.1.1 = x.1.1 - 1 then edgeChi E e' else 0) e) =
        if e.1.1 = x.1.1 - 1 then (1 : ℂ) else 0 := by
      have ht : ∀ e' : ↥E, (if e'.1.1 = x.1.1 - 1 then edgeChi E e' else 0) e =
          if e' = e then if e.1.1 = x.1.1 - 1 then (1 : ℂ) else 0 else 0 := fun e' ↦ by
        by_cases he' : e' = e
        · subst he'; by_cases h : e'.1.1 = x.1.1 - 1 <;> simp [h]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (he' h))]
          split_ifs
          · simp [Ne.symm he']
          · simp
      simp_rw [ht]
      simp
    have hs2 : (∑ e' : ↥E, (if e'.1.1 = x.1.1 + 1 then edgeChi E e' else 0) e) =
        if e.1.1 = x.1.1 + 1 then (1 : ℂ) else 0 := by
      have ht : ∀ e' : ↥E, (if e'.1.1 = x.1.1 + 1 then edgeChi E e' else 0) e =
          if e' = e then if e.1.1 = x.1.1 + 1 then (1 : ℂ) else 0 else 0 := fun e' ↦ by
        by_cases he' : e' = e
        · subst he'; by_cases h : e'.1.1 = x.1.1 + 1 <;> simp [h]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (he' h))]
          split_ifs
          · simp [Ne.symm he']
          · simp
      simp_rw [ht]
      simp
    rw [hsplit, hs1, hs2]
    by_cases hxe : x = e
    · subst hxe; split_ifs <;> ring
    · split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact matrix entry `(unitPotentialLaplacian n E (edgeChi E f)) e` in the edge basis `χ`. -/
theorem unitPotentialLaplacian_edgeChi_apply (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n)) (e f : ↥E) :
    unitPotentialLaplacian n E (edgeChi E f) e =
      (if e = f then (1 : ℂ) else 0) +
      (if e.1.1 = f.1.1 then (outDeg n E (e.1.1 - 1) : ℂ) else 0) +
      (if e.1.1 = f.1.1 + 1 then (1 : ℂ) else 0) +
      (if e.1.1 = f.1.1 - 1 then (1 : ℂ) else 0) := by
  rw [unitPotentialLaplacian_apply]
  have hf1 : (∑ x : ↥E, if x.1.1 = e.1.1 then (outDeg n E (e.1.1 - 1) : ℂ) * edgeChi E f x
      else 0) = if e.1.1 = f.1.1 then (outDeg n E (e.1.1 - 1) : ℂ) else 0 := by
    have ht : ∀ x : ↥E,
        (if x.1.1 = e.1.1 then (outDeg n E (e.1.1 - 1) : ℂ) * edgeChi E f x else 0) =
        if x = f then (if e.1.1 = f.1.1 then (outDeg n E (e.1.1 - 1) : ℂ) else 0) else 0 := by
      intro x
      by_cases hxf : x = f
      · subst hxf
        by_cases heq : e.1.1 = x.1.1
        · rw [← heq]; simp
        · simp [heq, Ne.symm heq]
      · split_ifs with h1 <;> simp [hxf]
    simp_rw [ht]
    simp
  have hf2 : (∑ x : ↥E, if e.1.1 = x.1.1 + 1 then edgeChi E f x else 0) =
      if e.1.1 = f.1.1 + 1 then (1 : ℂ) else 0 := by
    have ht : ∀ x : ↥E, (if e.1.1 = x.1.1 + 1 then edgeChi E f x else 0) =
        if x = f then (if e.1.1 = f.1.1 + 1 then (1 : ℂ) else 0) else 0 := fun x ↦ by
      by_cases hxf : x = f
      · subst hxf; by_cases h : e.1.1 = x.1.1 + 1 <;> simp [h]
      · split_ifs <;> simp [hxf]
    simp_rw [ht]
    simp
  have hf3 : (∑ x : ↥E, if e.1.1 = x.1.1 - 1 then edgeChi E f x else 0) =
      if e.1.1 = f.1.1 - 1 then (1 : ℂ) else 0 := by
    have ht : ∀ x : ↥E, (if e.1.1 = x.1.1 - 1 then edgeChi E f x else 0) =
        if x = f then (if e.1.1 = f.1.1 - 1 then (1 : ℂ) else 0) else 0 := fun x ↦ by
      by_cases hxf : x = f
      · subst hxf; by_cases h : e.1.1 = x.1.1 - 1 <;> simp [h]
      · split_ifs <;> simp [hxf]
    simp_rw [ht]
    simp
  rw [edgeChi_apply, hf1, hf2, hf3]

/-- Counterexample to the literal fixed-`ν` target index in Eq. `\label{laplacian formula}` on the
directed `3`-gon `{(0, 1), (1, 2), (2, 0)}`: at `χ_{0 → 1}`, the true Laplacian equals
`2 χ_{0 → 1} + χ_{2 → 0} + χ_{1 → 2}` (agreeing with `\label{Euclidean}`), whereas the literal
fixed-`ν` expression drops `χ_{2 → 0} + χ_{1 → 2}` and equals `2 χ_{0 → 1}`. -/
theorem unitPotentialLaplacian_fixedNu_counterexample :
    let E : Finset (ZMod 3 × ZMod 3) := {(0, 1), (1, 2), (2, 0)}
    let e01 : ↥E := ⟨(0, 1), by simp [E]⟩
    let e12 : ↥E := ⟨(1, 2), by simp [E]⟩
    let fixedNuRHS : EdgeModule (ZMod 3) E :=
      (1 + (outDeg 3 E (e01.1.1 - 1) : ℂ)) • edgeChi E e01 +
      (∑ e' : ↥E, if e'.1.1 = e01.1.1 ∧ e'.1.2 ≠ e01.1.2 then
        (outDeg 3 E (e01.1.1 - 1) : ℂ) • edgeChi E e' else 0) +
      (∑ e' : ↥E, if e'.1.1 = e01.1.1 - 1 ∧ e'.1.2 = e01.1.2 then edgeChi E e' else 0) +
      (∑ e' : ↥E, if e'.1.1 = e01.1.1 + 1 ∧ e'.1.2 = e01.1.2 then edgeChi E e' else 0)
    unitPotentialLaplacian 3 E (edgeChi E e01) e12 = 1 ∧ fixedNuRHS e12 = 0 := by
  dsimp only
  let E : Finset (ZMod 3 × ZMod 3) := {(0, 1), (1, 2), (2, 0)}
  let e01 : ↥E := ⟨(0, 1), by simp [E]⟩
  let e12 : ↥E := ⟨(1, 2), by simp [E]⟩
  constructor
  · rw [unitPotentialLaplacian_edgeChi_apply]
    have hne : e12 ≠ e01 := fun h ↦ by
      have hfst : ((1 : ZMod 3), (2 : ZMod 3)).1 = ((0 : ZMod 3), (1 : ZMod 3)).1 :=
        congrArg (fun x : ↥E ↦ x.1.1) h
      have h10 : (1 : ZMod 3) ≠ 0 := by decide
      exact h10 hfst
    have h1 : e12.1.1 ≠ e01.1.1 := by change (1 : ZMod 3) ≠ 0; decide
    have h2 : e12.1.1 = e01.1.1 + 1 := by change (1 : ZMod 3) = 0 + 1; decide
    have h3 : e12.1.1 ≠ e01.1.1 - 1 := by change (1 : ZMod 3) ≠ 0 - 1; decide
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h3 h))]
    norm_num
  · simp only [EdgeModule.add_apply, EdgeModule.smul_complex_apply, EdgeModule.sum_apply,
      edgeChi_apply]
    have hne01 : e12 ≠ e01 := fun h ↦ by
      have hfst : ((1 : ZMod 3), (2 : ZMod 3)).1 = ((0 : ZMod 3), (1 : ZMod 3)).1 :=
        congrArg (fun x : ↥E ↦ x.1.1) h
      have h10 : (1 : ZMod 3) ≠ 0 := by decide
      exact h10 hfst
    have ht1 : ∀ e' : ↥E,
        (if e'.1.1 = e01.1.1 ∧ e'.1.2 ≠ e01.1.2 then
          ((outDeg 3 E (e01.1.1 - 1) : ℂ) • edgeChi E e') else 0) e12 = 0 := fun e' ↦ by
      split_ifs with hc
      · have hne : e12 ≠ e' := fun h ↦ by
          have hfst : e12.1.1 = e'.1.1 := congrArg (fun x : ↥E ↦ x.1.1) h
          rw [hc.1] at hfst
          exact (by decide : (1 : ZMod 3) ≠ 0) hfst
        simp [EdgeModule.smul_complex_apply, hne]
      · simp
    have ht2 : ∀ e' : ↥E,
        (if e'.1.1 = e01.1.1 - 1 ∧ e'.1.2 = e01.1.2 then edgeChi E e' else 0) e12 = 0 :=
      fun e' ↦ by
        split_ifs with hc
        · have hne : e12 ≠ e' := fun h ↦ by
            have hfst : e12.1.1 = e'.1.1 := congrArg (fun x : ↥E ↦ x.1.1) h
            rw [hc.1] at hfst
            exact (by decide : (1 : ZMod 3) ≠ 0 - 1) hfst
          simp [hne]
        · simp
    have ht3 : ∀ e' : ↥E,
        (if e'.1.1 = e01.1.1 + 1 ∧ e'.1.2 = e01.1.2 then edgeChi E e' else 0) e12 = 0 :=
      fun e' ↦ by
        split_ifs with hc
        · have hne : e12 ≠ e' := fun h ↦ by
            have hsnd : e12.1.2 = e'.1.2 := congrArg (fun x : ↥E ↦ x.1.2) h
            rw [hc.2] at hsnd
            exact (by decide : (2 : ZMod 3) ≠ 1) hsnd
          simp [hne]
        · simp
    have h0 : (if e12 = e01 then (1 : ℂ) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ (hne01 h).elim
    rw [h0, mul_zero, Finset.sum_eq_zero (fun e' _ ↦ ht1 e'),
      Finset.sum_eq_zero (fun e' _ ↦ ht2 e'), Finset.sum_eq_zero (fun e' _ ↦ ht3 e'),
      add_zero, add_zero, add_zero]

end

end Papers.arxiv_2407_11400
