module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Kunal N Chaudhury, "On the
   Strong Convexity of PnP Regularization Using Linear Denoisers", arXiv:2411.01027 (v1),
   https://arxiv.org/abs/2411.01027v1, DOI: https://doi.org/10.1109/LSP.2024.3475913. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.RestartedFastGradient
public import PaperLib.Optimization.FirstOrder.VariableMetricProx
public import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Coercivity
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import PaperLib.Topology.MetricSpace.NegativeType.Basic
public import Papers.arxiv_2411_01027.ProximalDenoiser
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Basic
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Strong Convexity of Symmetric PnP Regularization

This module formalizes Section 3.1 and Appendix 6.3 of Arghya Sinha and Kunal N. Chaudhury,
*"On the Strong Convexity of PnP Regularization Using Linear Denoisers"* (`arXiv:2411.01027v1`)
using canonical `PaperLib` carriers (`Optimization.leastSquaresObj`,
`TauCeti.IsStrongConvexEReal`, `VariationalAnalysis.IsStronglyConvexWith`,
`VariationalAnalysis.InGamma0`, and `EuclideanSpace.allOnes`).

## Main declarations

- `Papers.arxiv_2411_01027.leastSquaresObj_matrix_eq_quad` and
  `Papers.arxiv_2411_01027.hasGradientAt_leastSquaresObj_matrix`: quadratic expansion and
  Fréchet gradient of `Optimization.leastSquaresObj` (`\eqref{loss}`).
- `Papers.arxiv_2411_01027.isStrongConvexEReal_iff_isStronglyConvexWith`,
  `Papers.arxiv_2411_01027.inGamma0_of_isStrongConvexEReal`, and
  `Papers.arxiv_2411_01027.strongConvexIndex`: bridges between `TauCeti.IsStrongConvexEReal`,
  `VariationalAnalysis.IsStronglyConvexWith`, and `VariationalAnalysis.InGamma0`, and the
  strong convexity index (Definition 3.1).
- `Papers.arxiv_2411_01027.existsUnique_isMinOn_of_isStrongConvexEReal`
  (Theorem 3.1): uniqueness of the global minimizer of a strongly
  convex `Γ₀` functional.
- `Papers.arxiv_2411_01027.subspaceQuadObj`,
  `Papers.arxiv_2411_01027.exists_isStrongConvexEReal_subspaceQuadObj_iff`,
  `Papers.arxiv_2411_01027.strongConvexIndex_subspaceQuadObj` (Lemma 3.1):
  strong convexity characterization and exact strong convexity index for subspace-constrained
  positive-semidefinite quadratic functionals.
- `Papers.arxiv_2411_01027.symmPnPObj`,
  `Papers.arxiv_2411_01027.exists_isStrongConvexEReal_symmPnPObj_iff`,
  `Papers.arxiv_2411_01027.strongConvexIndex_symmPnPObj` (Theorem 3.2):
  strong convexity of `ℓ_A + λ φ_W` iff `N(A) ∩ fix(W) = {0}`.
- `Papers.arxiv_2411_01027.IsInpaintingMatrix`, `Papers.arxiv_2411_01027.IsDeblurringMatrix`,
  `Papers.arxiv_2411_01027.IsSuperresolutionMatrix`, and
  `Papers.arxiv_2411_01027.exists_isStrongConvexEReal_symmPnPObj_of_isIrreducible`
  (Corollary 3.1): strong convexity for irreducible stochastic symmetric
  denoisers under inpainting, deblurring, or superresolution.
- `Papers.arxiv_2411_01027.minEigenvalue_le_strongConvexIndex` and
  `Papers.arxiv_2411_01027.minEigenvalue_eq_shifted_add_maxEigenvalue` (Appendix 6.3):
  Rayleigh eigenvalue lower bound on `μ` and shifted spectral identity.

## Source correspondence

- `mansucript.tex`, `\eqref{loss}`: `Optimization.leastSquaresObj`,
  `leastSquaresObj_matrix_eq_quad`, `hasGradientAt_leastSquaresObj_matrix`.
- `mansucript.tex`, Definition 3.1:
  `TauCeti.IsStrongConvexEReal`, `VariationalAnalysis.IsStronglyConvexWith`, `strongConvexIndex`.
- `mansucript.tex`, Theorem 3.1:
  `existsUnique_isMinOn_of_isStrongConvexEReal`.
- `mansucript.tex`, Lemma 3.1 (`\label{lemma1}`, `\eqref{formula:f}`, `\eqref{def:mu}`):
  `subspaceQuadObj`, `exists_isStrongConvexEReal_subspaceQuadObj_iff`,
  `strongConvexIndex_subspaceQuadObj`.
- `mansucript.tex`, Theorem 3.2 (`\label{thm:SC}`, `\eqref{obj}`, `\eqref{def:Q}`):
  `symmPnPObj`, `exists_isStrongConvexEReal_symmPnPObj_iff`, `strongConvexIndex_symmPnPObj`.
- `mansucript.tex`, Corollary 3.1:
  `exists_isStrongConvexEReal_symmPnPObj_of_isIrreducible` (and model specializations).
- `mansucript.tex`, Appendix 6.3: `minEigenvalue_le_strongConvexIndex`,
  `minEigenvalue_eq_shifted_add_maxEigenvalue`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology PaperLib
open scoped Matrix NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2411_01027

/-! ### Least-Squares Data-Fidelity Loss and Strong Convexity Bridges -/

section LossAndStrongConvexity

variable {m n : ℕ}

/-- Rectangular `toEuclideanLin` coordinate unfolding. -/
private lemma rect_toEuclideanLin_ofLp (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Inner-product helper on `EuclideanSpace ℝ (Fin k)`. -/
private lemma inner_eq_dotProduct {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Adjoint identity `⟪A x, y⟫_ℝ = ⟪x, Aᵀ y⟫_ℝ` on `EuclideanSpace`. -/
private lemma inner_toEuclideanLin_adj (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [inner_eq_dotProduct, inner_eq_dotProduct, rect_toEuclideanLin_ofLp, rect_toEuclideanLin_ofLp]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Quadratic expansion of `Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b`:
`(1 / 2) ⟪x, (Aᵀ * A) x⟫ - ⟪Aᵀ b, x⟫ + (1 / 2) ‖b‖²`. -/
theorem leastSquaresObj_matrix_eq_quad (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b x =
      (1 / 2 : ℝ) * ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ +
        ⟪-(Aᵀ.toEuclideanLin b), x⟫_ℝ + (1 / 2 : ℝ) * ‖b‖ ^ 2 := by
  rw [Optimization.leastSquaresObj_apply, LinearMap.coe_toContinuousLinearMap', norm_sub_sq_real]
  have h1 : ‖A.toEuclideanLin x‖ ^ 2 = ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_adj]
    congr 1
    apply WithLp.ofLp_injective 2
    simp [Matrix.mulVec_mulVec]
  have h2 : ⟪A.toEuclideanLin x, b⟫_ℝ = ⟪Aᵀ.toEuclideanLin b, x⟫_ℝ := by
    rw [inner_toEuclideanLin_adj, real_inner_comm]
  rw [h1, h2, inner_neg_left]
  ring

/-- Fréchet gradient of `Optimization.leastSquaresObj` (`∇ℓ_A(x) = Aᵀ (A x - b)`), derived from
`Optimization.hasLipschitzGrad_matrixLeastSquares`. -/
theorem hasGradientAt_leastSquaresObj_matrix (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b)
      (Aᵀ.toEuclideanLin (A.toEuclideanLin x - b)) x :=
  hasGradientAt_iff_hasFDerivAt.mpr
    ((Optimization.hasLipschitzGrad_matrixLeastSquares A b).hasFDerivAt x)

/-- Equivalence between `TauCeti.IsStrongConvexEReal` and
`VariationalAnalysis.IsStronglyConvexWith` for functionals never taking `⊥`. -/
theorem isStrongConvexEReal_iff_isStronglyConvexWith {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : ℝ} {f : H → EReal}
    (hbot : ∀ x, f x ≠ ⊥) :
    TauCeti.IsStrongConvexEReal μ f ↔ VariationalAnalysis.IsStronglyConvexWith μ f := by
  rw [TauCeti.isStrongConvexEReal_iff,
    VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hbot]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hbot, h⟩⟩

/-- Any proper, lower semicontinuous functional satisfying `TauCeti.IsStrongConvexEReal μ f` with
`0 ≤ μ` belongs to `VariationalAnalysis.InGamma0`. -/
theorem inGamma0_of_isStrongConvexEReal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : ℝ} {f : H → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hμ : 0 ≤ μ) (hsc : TauCeti.IsStrongConvexEReal μ f) :
    VariationalAnalysis.InGamma0 f :=
  ⟨hprop, hlsc,
    ((isStrongConvexEReal_iff_isStronglyConvexWith hprop.ne_bot).mp hsc).convex_epigraph hμ⟩

/-- The *strong convexity index* of `f` (Definition 3.1): the supremum in `ℝ` of all moduli
`μ ≥ 0` for which `TauCeti.IsStrongConvexEReal μ f` holds. When `dom f` has dimension `≥ 1`
(e.g., `V ≠ ⊥` in Lemma 3.1 or `R(W) ≠ ⊥` in Theorem 3.2), the set is nonempty and bounded above;
on a singleton domain `{0}` (`V = ⊥`), every `μ ≥ 0` is admissible and `sSup` returns `0` as the
real-valued totalization of `+∞`, so index formulas require `V ≠ ⊥` / `R(W) ≠ ⊥`. -/
noncomputable def strongConvexIndex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) : ℝ :=
  sSup {μ : ℝ | 0 ≤ μ ∧ TauCeti.IsStrongConvexEReal μ f}

/-- Definitional unfolding of `strongConvexIndex`. -/
theorem strongConvexIndex_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) :
    strongConvexIndex f = sSup {μ : ℝ | 0 ≤ μ ∧ TauCeti.IsStrongConvexEReal μ f} :=
  rfl

/-- **Theorem 3.1**: if `f ∈ Γ₀(H)` (`[ProperSpace H]`) satisfies
`TauCeti.IsStrongConvexEReal μ f` for some `μ > 0`, then `f` admits a unique global minimizer on
`H`. -/
theorem existsUnique_isMinOn_of_isStrongConvexEReal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    {f : H → EReal} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) {μ : ℝ} (hμ : 0 < μ)
    (hsc : TauCeti.IsStrongConvexEReal μ f) :
    ∃! xStar : H, IsMinOn f Set.univ xStar := by
  obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
  have hsw : VariationalAnalysis.IsStronglyConvexWith μ
      (fun x ↦ f x + VariationalAnalysis.charIndicator Set.univ x) := by
    have heq : (fun x ↦ f x + VariationalAnalysis.charIndicator Set.univ x) = f := by
      ext x; simp
    rw [heq]
    exact (isStrongConvexEReal_iff_isStronglyConvexWith hprop.ne_bot).mp hsc
  have hsqc := PaperLib.VariationalAnalysis.isStronglyQuasiconvexERealOn_of_isStronglyConvexWith
    hμ.le hprop.ne_bot hsw
  simpa only [mem_univ, true_and] using
    hsqc.existsUnique_isMinOn hμ isClosed_univ (hlsc.lowerSemicontinuousOn Set.univ)
      (fun y _ ↦ hprop.ne_bot y) ⟨x₀, mem_univ x₀, hx₀⟩

end LossAndStrongConvexity

/-! ### Lemma 3.1: Strong Convexity of Subspace-Constrained Quadratic Forms -/

section SubspaceQuadratic

variable {n : ℕ}

/-- Subspace-constrained quadratic objective (`\eqref{formula:f}`):
`f(x) = (1 / 2) xᵀ Q x + cᵀ x + d + ι_V(x)`. -/
noncomputable def subspaceQuadObj (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (((1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ + d : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (V : Set (EuclideanSpace ℝ (Fin n))) x

/-- Definitional unfolding of `subspaceQuadObj`. -/
theorem subspaceQuadObj_def (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    subspaceQuadObj Q c d V x =
      (((1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ + d : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (V : Set (EuclideanSpace ℝ (Fin n))) x :=
  rfl

/-- Evaluation of `subspaceQuadObj` on `x ∈ V`. -/
@[simp]
theorem subspaceQuadObj_of_mem {Q : Matrix (Fin n) (Fin n) ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {d : ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) :
    subspaceQuadObj Q c d V x =
      (((1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ + d : ℝ) : EReal) := by
  rw [subspaceQuadObj, VariationalAnalysis.charIndicator_of_mem hx, add_zero]

/-- Evaluation of `subspaceQuadObj` off `V`. -/
@[simp]
theorem subspaceQuadObj_of_notMem {Q : Matrix (Fin n) (Fin n) ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {d : ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ V) :
    subspaceQuadObj Q c d V x = ⊤ := by
  rw [subspaceQuadObj, VariationalAnalysis.charIndicator_of_notMem hx, EReal.coe_add_top]

/-- `subspaceQuadObj` never takes `⊥`. -/
theorem subspaceQuadObj_ne_bot (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    subspaceQuadObj Q c d V x ≠ ⊥ := by
  by_cases hx : x ∈ V
  · rw [subspaceQuadObj_of_mem hx]; exact EReal.coe_ne_bot _
  · rw [subspaceQuadObj_of_notMem hx]; exact top_ne_bot

/-- `subspaceQuadObj` is proper (`0 ∈ V`). -/
theorem isProperPotential_subspaceQuadObj (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (d : ℝ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    VariationalAnalysis.IsProperPotential (subspaceQuadObj Q c d V) :=
  ⟨subspaceQuadObj_ne_bot Q c d V, 0, by
    rw [subspaceQuadObj_of_mem (Submodule.zero_mem V)]; exact EReal.coe_ne_top _⟩

/-- `subspaceQuadObj` is lower semicontinuous. -/
theorem lowerSemicontinuous_subspaceQuadObj (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (d : ℝ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    LowerSemicontinuous (subspaceQuadObj Q c d V) := by
  set S : Set (EuclideanSpace ℝ (Fin n)) := (V : Set (EuclideanSpace ℝ (Fin n)))
  have hS_closed : IsClosed S := Submodule.isClosed_of_finiteDimensional V
  have hq_cont : Continuous
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ + d) := by
    fun_prop
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · convert isClosed_univ using 1; ext x; simp
  · have hpre : (subspaceQuadObj Q c d V) ⁻¹' Iic a =
        S ∩ (fun x ↦ (((1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ + d : ℝ) : EReal)) ⁻¹'
          Iic a := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_inter_iff]
      by_cases hx : x ∈ S
      · have hxV : x ∈ V := hx
        rw [subspaceQuadObj_of_mem hxV]
        simp [S, hx]
      · have hxV : x ∉ V := hx
        rw [subspaceQuadObj_of_notMem hxV]
        simp [S, hx, ha_top]
    rw [hpre]
    exact hS_closed.inter (isClosed_Iic.preimage (continuous_coe_real_ereal.comp hq_cont))

/-- Quadratic convex-combination identity for a real Hermitian matrix `Q`. -/
private lemma quad_convex_comb_identity {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (x y : EuclideanSpace ℝ (Fin n)) (a b : ℝ) (hab : a + b = 1) :
    (1 / 2 : ℝ) * ⟪a • x + b • y, Q.toEuclideanLin (a • x + b • y)⟫_ℝ =
      a * ((1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ) +
        b * ((1 / 2 : ℝ) * ⟪y, Q.toEuclideanLin y⟫_ℝ) -
        (1 / 2 : ℝ) * a * b * ⟪x - y, Q.toEuclideanLin (x - y)⟫_ℝ := by
  have hsym : ⟪x, Q.toEuclideanLin y⟫_ℝ = ⟪y, Q.toEuclideanLin x⟫_ℝ := by
    rw [inner_eq_dotProduct, inner_eq_dotProduct]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hQT : Qᵀ = Q := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hQT, dotProduct_comm]
  have h1 : ⟪a • x + b • y, Q.toEuclideanLin (a • x + b • y)⟫_ℝ =
      a ^ 2 * ⟪x, Q.toEuclideanLin x⟫_ℝ + 2 * a * b * ⟪x, Q.toEuclideanLin y⟫_ℝ +
        b ^ 2 * ⟪y, Q.toEuclideanLin y⟫_ℝ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    rw [hsym]; ring
  have h2 : ⟪x - y, Q.toEuclideanLin (x - y)⟫_ℝ =
      ⟪x, Q.toEuclideanLin x⟫_ℝ - 2 * ⟪x, Q.toEuclideanLin y⟫_ℝ + ⟪y, Q.toEuclideanLin y⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    rw [hsym]; ring
  rw [h1, h2]
  have ha2 : a ^ 2 = a - a * b := by linear_combination a * hab
  have hb2 : b ^ 2 = b - a * b := by linear_combination b * hab
  rw [ha2, hb2]
  ring

/-- Characterization of `TauCeti.IsStrongConvexEReal μ (subspaceQuadObj Q c d V)` for
`Q.PosSemidef`. -/
theorem isStrongConvexEReal_subspaceQuadObj_iff {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (μ : ℝ) :
    TauCeti.IsStrongConvexEReal μ (subspaceQuadObj Q c d V) ↔
      ∀ v ∈ V, μ * ‖v‖ ^ 2 ≤ ⟪v, Q.toEuclideanLin v⟫_ℝ := by
  have hdom : {x : EuclideanSpace ℝ (Fin n) | subspaceQuadObj Q c d V x ≠ ⊤} = (V : Set _) := by
    ext x
    change subspaceQuadObj Q c d V x ≠ ⊤ ↔ x ∈ V
    by_cases hx : x ∈ V
    · rw [subspaceQuadObj_of_mem hx]
      exact iff_of_true (EReal.coe_ne_top _) hx
    · rw [subspaceQuadObj_of_notMem hx]
      simp [hx]
  rw [TauCeti.isStrongConvexEReal_iff, hdom]
  constructor
  · intro hsc v hv
    have hmid := hsc.2.2 hv (Submodule.zero_mem V) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [subspaceQuadObj_of_mem hv, subspaceQuadObj_of_mem (Submodule.zero_mem V),
      EReal.toReal_coe, smul_zero, add_zero, sub_zero, map_zero, inner_zero_right, mul_zero,
      zero_add, smul_eq_mul] at hmid
    have hhalf : ((1 / 2 : ℝ) • v) ∈ V := V.smul_mem (1 / 2 : ℝ) hv
    rw [subspaceQuadObj_of_mem hhalf, EReal.toReal_coe] at hmid
    simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial] at hmid
    linarith
  · intro hbound
    refine ⟨subspaceQuadObj_ne_bot Q c d V, V.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxV : x ∈ V := hx
    have hyV : y ∈ V := hy
    have hcomb : a • x + b • y ∈ V := V.add_mem (V.smul_mem a hxV) (V.smul_mem b hyV)
    dsimp only
    rw [subspaceQuadObj_of_mem hcomb, subspaceQuadObj_of_mem hxV, subspaceQuadObj_of_mem hyV,
      EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe, smul_eq_mul, smul_eq_mul]
    have hquad := quad_convex_comb_identity hQ.isHermitian x y a b hab
    have hlin_c : ⟪c, a • x + b • y⟫_ℝ = a * ⟪c, x⟫_ℝ + b * ⟪c, y⟫_ℝ := by
      simp only [inner_add_right, inner_smul_right]
    have hlin_d : d = a * d + b * d := by linear_combination -d * hab
    have hbd := hbound (x - y) (V.sub_mem hxV hyV)
    have hcoef : 0 ≤ (1 / 2 : ℝ) * a * b := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbd hcoef
    linarith

/-- For a positive-semidefinite matrix `Q`, `⟪v, Q.toEuclideanLin v⟫_ℝ = 0` iff
`Q.toEuclideanLin v = 0`. -/
private lemma inner_toEuclideanLin_eq_zero_iff_of_posSemidef {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, Q.toEuclideanLin v⟫_ℝ = 0 ↔ Q.toEuclideanLin v = 0 := by
  rw [inner_eq_dotProduct]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hiff := hQ.dotProduct_mulVec_zero_iff (x := v.ofLp)
  simp only [star_trivial] at hiff
  rw [hiff]
  constructor
  · intro h; apply WithLp.ofLp_injective 2; simpa using h
  · intro h; have := congrArg WithLp.ofLp h; simpa using this

/-- **Lemma 3.1 (`\label{lemma1}`, equivalence part)**: for `Q ∈ 𝕊ⁿ₊`, `c ∈ ℝⁿ`, `d ∈ ℝ`, and
a subspace `V ≤ ℝⁿ`, `subspaceQuadObj Q c d V` is strongly convex (`∃ μ > 0,
TauCeti.IsStrongConvexEReal μ f`) if and only if `N(Q) ∩ V = {0}`. -/
theorem exists_isStrongConvexEReal_subspaceQuadObj_iff {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStrongConvexEReal μ (subspaceQuadObj Q c d V)) ↔
      LinearMap.ker Q.toEuclideanLin ⊓ V = ⊥ := by
  constructor
  · rintro ⟨μ, hμ, hsc⟩
    have hbound := (isStrongConvexEReal_subspaceQuadObj_iff hQ c d V μ).mp hsc
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, LinearMap.mem_ker] at hv
    rw [Submodule.mem_bot]
    have h0 : ⟪v, Q.toEuclideanLin v⟫_ℝ = 0 := by rw [hv.1, inner_zero_right]
    have hle := hbound v hv.2
    rw [h0] at hle
    have hnorm0 : ‖v‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hμ) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  · intro hker
    by_cases hV : V = ⊥
    · refine ⟨1, zero_lt_one,
        (isStrongConvexEReal_subspaceQuadObj_iff hQ c d V 1).mpr fun v hv ↦ ?_⟩
      rw [hV, Submodule.mem_bot] at hv
      subst hv
      simp
    · set S : Set (EuclideanSpace ℝ (Fin n)) := (V : Set _) ∩ Metric.sphere 0 1
      have hSne : S.Nonempty := by
        obtain ⟨w, hwV, hw0⟩ : ∃ w ∈ V, w ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hV
          rw [eq_bot_iff]
          intro w hw
          rw [Submodule.mem_bot]
          exact hall w hw
        refine ⟨‖w‖⁻¹ • w, V.smul_mem ‖w‖⁻¹ hwV, ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      have hScomp : IsCompact S := by
        simpa [S, Set.inter_comm] using
          (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_left
            (Submodule.isClosed_of_finiteDimensional V)
      have hcont :
          ContinuousOn (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v, Q.toEuclideanLin v⟫_ℝ) S := by
        fun_prop
      obtain ⟨v₀, hv₀S, hv₀min⟩ := hScomp.exists_isMinOn hSne hcont
      set μ : ℝ := ⟪v₀, Q.toEuclideanLin v₀⟫_ℝ
      have hμ_pos : 0 < μ := by
        have hnonneg : 0 ≤ μ := by
          dsimp only [μ]
          rw [inner_eq_dotProduct]
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg v₀.ofLp
        rcases hnonneg.eq_or_lt with h0 | hpos
        · exfalso
          have hQv₀ : Q.toEuclideanLin v₀ = 0 :=
            (inner_toEuclideanLin_eq_zero_iff_of_posSemidef hQ v₀).mp h0.symm
          have hv₀_mem : v₀ ∈ LinearMap.ker Q.toEuclideanLin ⊓ V := ⟨hQv₀, hv₀S.1⟩
          rw [hker, Submodule.mem_bot] at hv₀_mem
          have h1 : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀S.2
          rw [hv₀_mem, norm_zero] at h1
          exact zero_ne_one h1
        · exact hpos
      refine ⟨μ, hμ_pos,
        (isStrongConvexEReal_subspaceQuadObj_iff hQ c d V μ).mpr fun v hv ↦ ?_⟩
      by_cases hv0 : v = 0
      · subst hv0; simp
      · set u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
        have huS : u ∈ S := ⟨V.smul_mem ‖v‖⁻¹ hv, by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩
        have hmin_u : μ ≤ ⟪u, Q.toEuclideanLin u⟫_ℝ := isMinOn_iff.mp hv₀min u huS
        have hscale : ⟪u, Q.toEuclideanLin u⟫_ℝ = (‖v‖ ^ 2)⁻¹ * ⟪v, Q.toEuclideanLin v⟫_ℝ := by
          simp only [u, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
          ring
        rw [hscale] at hmin_u
        have hnorm_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
        have hmul := mul_le_mul_of_nonneg_left hmin_u hnorm_sq_pos.le
        rwa [mul_comm (‖v‖ ^ 2), ← mul_assoc, mul_inv_cancel₀ hnorm_sq_pos.ne', one_mul] at hmul

/-- **Lemma 3.1 (`\label{lemma1}`, strong convexity index formula `\eqref{def:mu}`)**:
when `V ≠ ⊥` and `N(Q) ∩ V = {0}`, the strong convexity index of `subspaceQuadObj Q c d V` equals
`sInf {vᵀ Q v : v ∈ V ∩ S_n}`. -/
theorem strongConvexIndex_subspaceQuadObj {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hV : V ≠ ⊥)
    (hker : LinearMap.ker Q.toEuclideanLin ⊓ V = ⊥) :
    strongConvexIndex (subspaceQuadObj Q c d V) =
      sInf ((fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v, Q.toEuclideanLin v⟫_ℝ) ''
        ((V : Set _) ∩ Metric.sphere 0 1)) := by
  set S : Set (EuclideanSpace ℝ (Fin n)) := (V : Set _) ∩ Metric.sphere 0 1
  set raySet : Set ℝ := (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v, Q.toEuclideanLin v⟫_ℝ) '' S
  have hSne : S.Nonempty := by
    obtain ⟨w, hwV, hw0⟩ : ∃ w ∈ V, w ≠ 0 := by
      by_contra hall; push Not at hall; apply hV; rw [eq_bot_iff]; intro w hw
      rw [Submodule.mem_bot]
      exact hall w hw
    refine ⟨‖w‖⁻¹ • w, V.smul_mem ‖w‖⁻¹ hwV, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hScomp : IsCompact S := by
    simpa [S, Set.inter_comm] using
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_left
        (Submodule.isClosed_of_finiteDimensional V)
  have hcont : ContinuousOn (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v, Q.toEuclideanLin v⟫_ℝ) S := by
    fun_prop
  obtain ⟨v₀, hv₀S, hv₀min⟩ := hScomp.exists_isMinOn hSne hcont
  set μ₀ : ℝ := ⟪v₀, Q.toEuclideanLin v₀⟫_ℝ
  have hμ₀_pos : 0 < μ₀ := by
    have hnonneg : 0 ≤ μ₀ := by
      dsimp only [μ₀]
      rw [inner_eq_dotProduct]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg v₀.ofLp
    rcases hnonneg.eq_or_lt with h0 | hpos
    · exfalso
      have hQv₀ : Q.toEuclideanLin v₀ = 0 :=
        (inner_toEuclideanLin_eq_zero_iff_of_posSemidef hQ v₀).mp h0.symm
      have hv₀_mem : v₀ ∈ LinearMap.ker Q.toEuclideanLin ⊓ V := ⟨hQv₀, hv₀S.1⟩
      rw [hker, Submodule.mem_bot] at hv₀_mem
      have h1 : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀S.2
      rw [hv₀_mem, norm_zero] at h1
      exact zero_ne_one h1
    · exact hpos
  have hsInf_eq : sInf raySet = μ₀ := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨v₀, hv₀S, rfl⟩
      rintro _ ⟨v, _, rfl⟩
      dsimp only
      rw [inner_eq_dotProduct]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg v.ofLp
    · refine le_csInf (hSne.image _) ?_
      rintro _ ⟨v, hvS, rfl⟩
      exact isMinOn_iff.mp hv₀min v hvS
  rw [hsInf_eq, strongConvexIndex]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, le_rfl,
        (isStrongConvexEReal_subspaceQuadObj_iff hQ c d V 0).mpr fun v _ ↦ by
          simp only [zero_mul]
          rw [inner_eq_dotProduct]
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg v.ofLp⟩ ?_
    rintro μ ⟨_, hsc⟩
    have hbound := (isStrongConvexEReal_subspaceQuadObj_iff hQ c d V μ).mp hsc v₀ hv₀S.1
    have hnorm1 : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀S.2
    rw [hnorm1, one_pow, mul_one] at hbound
    exact hbound
  · refine le_csSup ⟨μ₀, by
        rintro μ ⟨_, hsc⟩
        have hbound := (isStrongConvexEReal_subspaceQuadObj_iff hQ c d V μ).mp hsc v₀ hv₀S.1
        have hnorm1 : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀S.2
        rw [hnorm1, one_pow, mul_one] at hbound
        exact hbound⟩ ⟨hμ₀_pos.le, ?_⟩
    refine (isStrongConvexEReal_subspaceQuadObj_iff hQ c d V μ₀).mpr fun v hv ↦ ?_
    by_cases hv0 : v = 0
    · subst hv0; simp
    · set u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
      have huS : u ∈ S := ⟨V.smul_mem ‖v‖⁻¹ hv, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩
      have hmin_u : μ₀ ≤ ⟪u, Q.toEuclideanLin u⟫_ℝ := isMinOn_iff.mp hv₀min u huS
      have hscale : ⟪u, Q.toEuclideanLin u⟫_ℝ = (‖v‖ ^ 2)⁻¹ * ⟪v, Q.toEuclideanLin v⟫_ℝ := by
        simp only [u, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        ring
      rw [hscale] at hmin_u
      have hnorm_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      have hmul := mul_le_mul_of_nonneg_left hmin_u hnorm_sq_pos.le
      rwa [mul_comm (‖v‖ ^ 2), ← mul_assoc, mul_inv_cancel₀ hnorm_sq_pos.ne', one_mul] at hmul

end SubspaceQuadratic

/-! ### Theorem 3.2: Strong Convexity of Symmetric PnP Regularization -/

section SymmPnPStrongConvexity

variable {m n : ℕ}

/-- The PnP objective `f(x) = ℓ_A(x) + λ φ_W(x)` (`\eqref{obj}`) for a symmetric denoiser `W`,
built on `Optimization.leastSquaresObj`. -/
noncomputable def symmPnPObj (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b x : ℝ) : EReal) +
    ((lam : ℝ) : EReal) * symmDenoiserReg W x

/-- Definitional unfolding of `symmPnPObj`. -/
theorem symmPnPObj_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    symmPnPObj A b W lam x =
      ((Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b x : ℝ) : EReal) +
        ((lam : ℝ) : EReal) * symmDenoiserReg W x :=
  rfl

/-- Hessian matrix `Q := Aᵀ A + λ W† (I - W)` (`\eqref{def:Q}`). -/
noncomputable def symmPnPHessian (A : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * A + lam • (W.pinv * (1 - W))

/-- Definitional unfolding of `symmPnPHessian`. -/
theorem symmPnPHessian_def (A : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    symmPnPHessian A W lam = Aᵀ * A + lam • (W.pinv * (1 - W)) :=
  rfl

/-- `symmPnPHessian A W lam` is positive semidefinite for `0 ≤ lam` and
symmetric contraction `W`. -/
theorem posSemidef_symmPnPHessian (A : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSymmContractionMatrix W) {lam : ℝ} (hlam : 0 ≤ lam) :
    (symmPnPHessian A W lam).PosSemidef := by
  have hAA : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact hAA.add ((posSemidef_pinv_mul_one_sub hW).smul hlam)

private lemma toEuclideanLin_add_smul (M N : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (M + c • N).toEuclideanLin x = M.toEuclideanLin x + c • N.toEuclideanLin x := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma toEuclideanLin_sub_smul_one (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (M - c • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x = M.toEuclideanLin x - c • x := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- For `0 < lam`, `symmPnPObj A b W lam` coincides with `subspaceQuadObj` on
`range W.toEuclideanLin`. -/
theorem symmPnPObj_eq_subspaceQuadObj (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    symmPnPObj A b W lam x =
      subspaceQuadObj (symmPnPHessian A W lam) (-Aᵀ.toEuclideanLin b)
        ((1 / 2 : ℝ) * ‖b‖ ^ 2) (LinearMap.range W.toEuclideanLin) x := by
  rw [symmPnPObj_def]
  by_cases hx : x ∈ LinearMap.range W.toEuclideanLin
  · rw [symmDenoiserReg_of_mem_range hx, subspaceQuadObj_of_mem hx, leastSquaresObj_matrix_eq_quad]
    rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    rw [symmPnPHessian, toEuclideanLin_add_smul, inner_add_right, inner_smul_right]
    ring
  · rw [symmDenoiserReg_of_notMem_range hx, subspaceQuadObj_of_notMem hx]
    rw [EReal.coe_mul_top_of_pos hlam, EReal.coe_add_top]

/-- `symmPnPObj` is proper for `0 < lam`. -/
theorem isProperPotential_symmPnPObj (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    VariationalAnalysis.IsProperPotential (symmPnPObj A b W lam) := by
  have heq : symmPnPObj A b W lam =
      subspaceQuadObj (symmPnPHessian A W lam) (-Aᵀ.toEuclideanLin b)
        ((1 / 2 : ℝ) * ‖b‖ ^ 2) (LinearMap.range W.toEuclideanLin) :=
    funext (symmPnPObj_eq_subspaceQuadObj A b W hlam)
  rw [heq]
  exact isProperPotential_subspaceQuadObj _ _ _ _

/-- `symmPnPObj` is lower semicontinuous for `0 < lam`. -/
theorem lowerSemicontinuous_symmPnPObj (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    LowerSemicontinuous (symmPnPObj A b W lam) := by
  have heq : symmPnPObj A b W lam =
      subspaceQuadObj (symmPnPHessian A W lam) (-Aᵀ.toEuclideanLin b)
        ((1 / 2 : ℝ) * ‖b‖ ^ 2) (LinearMap.range W.toEuclideanLin) :=
    funext (symmPnPObj_eq_subspaceQuadObj A b W hlam)
  rw [heq]
  exact lowerSemicontinuous_subspaceQuadObj _ _ _ _

/-- Key algebraic identity (`\eqref{eq3}` and following lines in Theorem 3.2):
`N(W† (I - W)) ∩ R(W) = fix(W) = N(I - W)`. -/
theorem ker_pinv_mul_one_sub_inf_range_eq_ker_one_sub {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) :
    LinearMap.ker (W.pinv * (1 - W)).toEuclideanLin ⊓ LinearMap.range W.toEuclideanLin =
      LinearMap.ker (1 - W).toEuclideanLin := by
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · rintro ⟨hker, z, rfl⟩
    have h1 : (W.pinv * (1 - W) * W) *ᵥ z.ofLp = 0 := by
      have := congrArg WithLp.ofLp hker
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_zero] at this
      rw [Matrix.mulVec_mulVec] at this
      exact this
    have hmat : W.pinv * (1 - W) * W = W.pinv * W - W := by
      calc W.pinv * (1 - W) * W
          = W.pinv * W - W.pinv * (W * W) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = W.pinv * W - W := by rw [pinv_mul_sq_of_isHermitian hW]
    rw [hmat, Matrix.sub_mulVec, sub_eq_zero] at h1
    apply WithLp.ofLp_injective 2
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      WithLp.ofLp_zero, sub_eq_zero]
    calc W *ᵥ z.ofLp = (W * W.pinv * W) *ᵥ z.ofLp := by rw [Matrix.mul_pinv_mul_self]
      _ = (W * (W.pinv * W)) *ᵥ z.ofLp := by rw [Matrix.mul_assoc]
      _ = W *ᵥ ((W.pinv * W) *ᵥ z.ofLp) := by rw [← Matrix.mulVec_mulVec]
      _ = W *ᵥ (W *ᵥ z.ofLp) := by rw [h1]
  · intro hfix
    have hWx : W *ᵥ x.ofLp = x.ofLp := by
      have := congrArg WithLp.ofLp hfix
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        WithLp.ofLp_zero, sub_eq_zero] at this
      exact this.symm
    refine ⟨?_, x, ?_⟩
    · apply WithLp.ofLp_injective 2
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_mulVec, WithLp.ofLp_zero]
      rw [← Matrix.mulVec_mulVec, hWx, sub_self]
    · apply WithLp.ofLp_injective 2
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hWx

/-- Null-space decomposition (`\eqref{eq3}`): for `0 < lam` and symmetric contraction `W`,
`N(Aᵀ A + λ W† (I - W)) = N(A) ∩ N(W† (I - W))`. -/
theorem ker_symmPnPHessian_eq_inf (A : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSymmContractionMatrix W) {lam : ℝ} (hlam : 0 < lam) :
    LinearMap.ker (symmPnPHessian A W lam).toEuclideanLin =
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (W.pinv * (1 - W)).toEuclideanLin := by
  have hAA : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hPW : (W.pinv * (1 - W)).PosSemidef := posSemidef_pinv_mul_one_sub hW
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · intro hQx
    have hinner0 : ⟪x, (symmPnPHessian A W lam).toEuclideanLin x⟫_ℝ = 0 := by
      rw [hQx, inner_zero_right]
    rw [symmPnPHessian, toEuclideanLin_add_smul, inner_add_right, inner_smul_right] at hinner0
    have h1_nn : 0 ≤ ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ := by
      rw [inner_eq_dotProduct]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simpa only [star_trivial] using hAA.dotProduct_mulVec_nonneg x.ofLp
    have h2_nn : 0 ≤ ⟪x, (W.pinv * (1 - W)).toEuclideanLin x⟫_ℝ := by
      rw [inner_eq_dotProduct]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simpa only [star_trivial] using hPW.dotProduct_mulVec_nonneg x.ofLp
    have h1_0 : ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ = 0 := by nlinarith
    have h2_0 : ⟪x, (W.pinv * (1 - W)).toEuclideanLin x⟫_ℝ = 0 := by nlinarith
    have hAx_norm : ‖A.toEuclideanLin x‖ ^ 2 = 0 := by
      have : ⟪A.toEuclideanLin x, A.toEuclideanLin x⟫_ℝ = 0 := by
        rw [inner_toEuclideanLin_adj]
        convert h1_0 using 2
        apply WithLp.ofLp_injective 2
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rwa [real_inner_self_eq_norm_sq] at this
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hAx_norm),
      (inner_toEuclideanLin_eq_zero_iff_of_posSemidef hPW x).mp h2_0⟩
  · rintro ⟨hAx, hPWx⟩
    have hAAx : (Aᵀ * A).toEuclideanLin x = 0 := by
      apply WithLp.ofLp_injective 2
      have hAx' : A *ᵥ x.ofLp = 0 := by
        have := congrArg WithLp.ofLp hAx; simpa [rect_toEuclideanLin_ofLp] using this
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_zero]
      rw [← Matrix.mulVec_mulVec, hAx', Matrix.mulVec_zero]
    rw [symmPnPHessian, toEuclideanLin_add_smul, hAAx, hPWx, smul_zero, add_zero]

/-- **Theorem 3.2 (`\label{thm:SC}`, strong convexity criterion)**: for `A ∈ ℝ^{m × n}`,
symmetric contraction `W`, and `λ > 0`, `f(x) = ℓ_A(x) + λ φ_W(x)` is strongly convex on
`(ℝⁿ, ⟨·, ·⟩₂)` if and only if `N(A) ∩ fix(W) = {0}`. -/
theorem exists_isStrongConvexEReal_symmPnPObj_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {lam : ℝ} (hlam : 0 < lam) :
    (∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStrongConvexEReal μ (symmPnPObj A b W lam)) ↔
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (1 - W).toEuclideanLin = ⊥ := by
  have heq : symmPnPObj A b W lam =
      subspaceQuadObj (symmPnPHessian A W lam) (-Aᵀ.toEuclideanLin b)
        ((1 / 2 : ℝ) * ‖b‖ ^ 2) (LinearMap.range W.toEuclideanLin) :=
    funext (symmPnPObj_eq_subspaceQuadObj A b W hlam)
  rw [heq, exists_isStrongConvexEReal_subspaceQuadObj_iff
    (posSemidef_symmPnPHessian A hW hlam.le)]
  rw [ker_symmPnPHessian_eq_inf A hW hlam, inf_assoc,
    ker_pinv_mul_one_sub_inf_range_eq_ker_one_sub hW.isHermitian]

/-- **Theorem 3.2 (`\label{thm:SC}`, strong convexity index formula)**: when `R(W) ≠ {0}` and
`N(A) ∩ fix(W) = {0}`, the strong convexity index of `ℓ_A + λ φ_W` equals
`inf { vᵀ Q v : v ∈ R(W) ∩ S_n }` for `Q = Aᵀ A + λ W† (I - W)`.
Note that `hR : R(W) ≠ ⊥` excludes the degenerate `W = 0` case whose effective domain `{0}`
is a singleton (where the supremum over admissible moduli is `+∞` and `sSup` in `ℝ` returns `0`). -/
theorem strongConvexIndex_symmPnPObj (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {lam : ℝ} (hlam : 0 < lam)
    (hR : LinearMap.range W.toEuclideanLin ≠ ⊥)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (1 - W).toEuclideanLin = ⊥) :
    strongConvexIndex (symmPnPObj A b W lam) =
      sInf ((fun v : EuclideanSpace ℝ (Fin n) ↦
        ⟪v, (symmPnPHessian A W lam).toEuclideanLin v⟫_ℝ) ''
        ((LinearMap.range W.toEuclideanLin : Set _) ∩ Metric.sphere 0 1)) := by
  have heq : symmPnPObj A b W lam =
      subspaceQuadObj (symmPnPHessian A W lam) (-Aᵀ.toEuclideanLin b)
        ((1 / 2 : ℝ) * ‖b‖ ^ 2) (LinearMap.range W.toEuclideanLin) :=
    funext (symmPnPObj_eq_subspaceQuadObj A b W hlam)
  rw [heq]
  refine strongConvexIndex_subspaceQuadObj (posSemidef_symmPnPHessian A hW hlam.le) _ _ hR ?_
  rw [ker_symmPnPHessian_eq_inf A hW hlam, inf_assoc,
    ker_pinv_mul_one_sub_inf_range_eq_ker_one_sub hW.isHermitian]
  exact hker

end SymmPnPStrongConvexity

/-! ### Forward Models (Inpainting, Deblurring, Superresolution) and Corollary 3.1 -/

section ForwardModelsAndCorollary

variable {m n : ℕ}

/-- An **inpainting** (pixel-sampling) forward operator `A ∈ ℝ^{m × n}` (Section 2, line 185;
Section 3.1, line 329): every entry is `0` or `1`, each row has at most one `1`, and at least
one pixel is sampled (`∃ i j, A i j = 1`). -/
def IsInpaintingMatrix (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧
  (∀ i, ∑ j : Fin n, A i j ≤ 1) ∧
  (∃ i j, A i j = 1)

/-- Definitional unfolding of `IsInpaintingMatrix`. -/
theorem isInpaintingMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) :
    IsInpaintingMatrix A =
      ((∀ i j, A i j = 0 ∨ A i j = 1) ∧
        (∀ i, ∑ j : Fin n, A i j ≤ 1) ∧
        (∃ i j, A i j = 1)) :=
  rfl

@[simp, grind =]
theorem isInpaintingMatrix_iff {A : Matrix (Fin m) (Fin n) ℝ} :
    IsInpaintingMatrix A ↔
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i, ∑ j : Fin n, A i j ≤ 1) ∧
      (∃ i j, A i j = 1) :=
  Iff.rfl

/-- A **deblurring** (convolution) forward operator `A ∈ ℝ^{n × n}` (Section 2, line 185;
Section 3.1, line 329): entrywise nonnegative with constant positive row sum
(`A e = c e`, `c > 0`). -/
def IsDeblurringMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ i : Fin n, ∑ j : Fin n, A i j = c)

/-- Definitional unfolding of `IsDeblurringMatrix`. -/
theorem isDeblurringMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) :
    IsDeblurringMatrix A =
      ((∀ i j, 0 ≤ A i j) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ i : Fin n, ∑ j : Fin n, A i j = c)) :=
  rfl

@[simp, grind =]
theorem isDeblurringMatrix_iff {A : Matrix (Fin n) (Fin n) ℝ} :
    IsDeblurringMatrix A ↔
      (∀ i j, 0 ≤ A i j) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ i : Fin n, ∑ j : Fin n, A i j = c) :=
  Iff.rfl

/-- A **superresolution** forward operator `A ∈ ℝ^{m × n}` (Section 2, line 185;
Section 3.1, line 329): composition `A = S * B` of a nonnegative nonzero lowpass blur `B` and a
sampling/downsampling operator `S`. -/
def IsSuperresolutionMatrix (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (S : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
    IsInpaintingMatrix S ∧ IsDeblurringMatrix B ∧ A = S * B

/-- Definitional unfolding of `IsSuperresolutionMatrix`. -/
theorem isSuperresolutionMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) :
    IsSuperresolutionMatrix A =
      (∃ (S : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
        IsInpaintingMatrix S ∧ IsDeblurringMatrix B ∧ A = S * B) :=
  rfl

@[simp, grind =]
theorem isSuperresolutionMatrix_iff {A : Matrix (Fin m) (Fin n) ℝ} :
    IsSuperresolutionMatrix A ↔
      ∃ (S : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
        IsInpaintingMatrix S ∧ IsDeblurringMatrix B ∧ A = S * B :=
  Iff.rfl

/-- Any entrywise nonnegative matrix `A : Matrix (Fin m) (Fin n) ℝ` with at least one strictly
positive entry satisfies `A.toEuclideanLin (EuclideanSpace.allOnes (Fin n)) ≠ 0`. -/
theorem toEuclideanLin_allOnes_ne_zero_of_nonneg_of_pos_entry
    {A : Matrix (Fin m) (Fin n) ℝ} (hnn : ∀ i j, 0 ≤ A i j) (hpos : ∃ i j, 0 < A i j) :
    A.toEuclideanLin (EuclideanSpace.allOnes (Fin n)) ≠ 0 := by
  obtain ⟨i₀, j₀, hij₀⟩ := hpos
  intro hzero
  have hi₀ := congrFun (congrArg WithLp.ofLp hzero) i₀
  simp only [EuclideanSpace.allOnes_def, rect_toEuclideanLin_ofLp, Matrix.mulVec, dotProduct,
    mul_one, WithLp.ofLp_zero, Pi.zero_apply] at hi₀
  have hle := Finset.single_le_sum (fun j _ ↦ hnn i₀ j) (Finset.mem_univ j₀)
  linarith

/-- An inpainting forward operator satisfies `A e ≠ 0`. -/
theorem IsInpaintingMatrix.toEuclideanLin_allOnes_ne_zero {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsInpaintingMatrix A) :
    A.toEuclideanLin (EuclideanSpace.allOnes (Fin n)) ≠ 0 :=
  toEuclideanLin_allOnes_ne_zero_of_nonneg_of_pos_entry
    (fun i j ↦ by rcases hA.1 i j with h0 | h1 <;> linarith)
    (let ⟨i, j, hij⟩ := hA.2.2; ⟨i, j, by linarith⟩)

/-- A deblurring forward operator satisfies `A e ≠ 0`. -/
theorem IsDeblurringMatrix.toEuclideanLin_allOnes_ne_zero [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDeblurringMatrix A) :
    A.toEuclideanLin (EuclideanSpace.allOnes (Fin n)) ≠ 0 := by
  obtain ⟨_, c, hc, hsum⟩ := hA
  intro hzero
  have hi₀ := congrFun (congrArg WithLp.ofLp hzero) (0 : Fin n)
  simp only [EuclideanSpace.allOnes_def, rect_toEuclideanLin_ofLp, Matrix.mulVec, dotProduct,
    mul_one, WithLp.ofLp_zero, Pi.zero_apply] at hi₀
  rw [hsum 0] at hi₀
  linarith

/-- A superresolution forward operator satisfies `A e ≠ 0`. -/
theorem IsSuperresolutionMatrix.toEuclideanLin_allOnes_ne_zero
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSuperresolutionMatrix A) :
    A.toEuclideanLin (EuclideanSpace.allOnes (Fin n)) ≠ 0 := by
  obtain ⟨S, B, hS, ⟨_, c, hc, hsumB⟩, rfl⟩ := hA
  intro hzero
  have hBe : B *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = c • (fun _ : Fin n ↦ (1 : ℝ)) := by
    ext i
    simp [Matrix.mulVec, dotProduct, hsumB i]
  have hSBe : (S * B) *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = c • (S *ᵥ (fun _ : Fin n ↦ (1 : ℝ))) := by
    rw [← Matrix.mulVec_mulVec, hBe, Matrix.mulVec_smul]
  have h0 : (S * B) *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = 0 := by
    have := congrArg WithLp.ofLp hzero
    simpa [EuclideanSpace.allOnes_def, rect_toEuclideanLin_ofLp] using this
  rw [h0] at hSBe
  have hSe0 : S *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = 0 :=
    (smul_eq_zero.mp hSBe.symm).resolve_left hc.ne'
  apply hS.toEuclideanLin_allOnes_ne_zero
  apply WithLp.ofLp_injective 2
  simpa [EuclideanSpace.allOnes_def, rect_toEuclideanLin_ofLp] using hSe0

/-- **Perron–Frobenius fixed-point characterization**: for an irreducible matrix
`W : Matrix (Fin n) (Fin n) ℝ` with `W e = e`, `fix(W) = span {e}`. -/
theorem ker_one_sub_eq_span_allOnes_of_isIrreducible
    {W : Matrix (Fin n) (Fin n) ℝ} (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ)) :
    LinearMap.ker (1 - W).toEuclideanLin =
      Submodule.span ℝ {EuclideanSpace.allOnes (Fin n)} := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hWv : W *ᵥ v.ofLp = (1 : ℝ) • v.ofLp := by
      have := congrArg WithLp.ofLp hv
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        WithLp.ofLp_zero, sub_eq_zero] at this
      rw [one_smul]
      exact this.symm
    have hWe : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : Fin n ↦ (1 : ℝ)) := by
      rwa [one_smul]
    obtain ⟨c, hc⟩ := hIrr.exists_eq_smul_of_mulVec_eq_smul (fun _ ↦ zero_lt_one) hWe hWv
    refine ⟨c, ?_⟩
    apply WithLp.ofLp_injective 2
    ext i
    simpa [EuclideanSpace.allOnes_def] using (congrFun hc i).symm
  · rintro ⟨c, rfl⟩
    apply WithLp.ofLp_injective 2
    simp only [EuclideanSpace.allOnes_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_zero, WithLp.ofLp_smul]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, hStoch, sub_self]

/-- If `W ∈ 𝕊ⁿ₊` is entrywise nonnegative and row-stochastic (`W e = e`), then `W` is
a symmetric contraction matrix (`σ(W) ⊂ [0, 1]`). -/
theorem isSymmContractionMatrix_of_posSemidef_nonneg_stochastic
    {W : Matrix (Fin n) (Fin n) ℝ} (hPSD : W.PosSemidef) (hnn : ∀ i j, 0 ≤ W i j)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ)) :
    IsSymmContractionMatrix W := by
  have hW : W.IsHermitian := hPSD.isHermitian
  refine ⟨hW, fun i ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact i.elim0
  have : NeZero n := ⟨hn.ne'⟩
  have heig_nn : 0 ≤ hW.eigenvalues i := by
    have h1 : 0 ≤ (hW.eigenvectorBasis i).ofLp ⬝ᵥ (W *ᵥ (hW.eigenvectorBasis i).ofLp) := by
      simpa only [star_trivial] using
        hPSD.dotProduct_mulVec_nonneg (hW.eigenvectorBasis i).ofLp
    rw [hW.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul] at h1
    have hnorm1 : (hW.eigenvectorBasis i).ofLp ⬝ᵥ (hW.eigenvectorBasis i).ofLp = 1 := by
      have hn := hW.eigenvectorBasis.orthonormal.1 i
      rw [← inner_eq_dotProduct, real_inner_self_eq_norm_sq, hn, one_pow]
    rw [hnorm1, mul_one] at h1
    exact h1
  refine ⟨heig_nn, ?_⟩
  set v : EuclideanSpace ℝ (Fin n) := hW.eigenvectorBasis i
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := hW.eigenvectorBasis.orthonormal.1 i
    rw [show hW.eigenvectorBasis i = v from rfl, h0, norm_zero] at h1
    exact zero_ne_one h1
  have hv_eig : W *ᵥ v.ofLp = hW.eigenvalues i • v.ofLp := hW.mulVec_eigenvectorBasis i
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin n ↦ |v.ofLp j|) Finset.univ_nonempty
  have hvj₀_pos : 0 < |v.ofLp j₀| := by
    by_contra hle
    push Not at hle
    apply hv_ne
    apply WithLp.ofLp_injective 2
    ext j
    have hj : |v.ofLp j| ≤ 0 := (hj₀_max j (Finset.mem_univ j)).trans hle
    exact abs_nonpos_iff.mp hj
  have hrow_j₀ : ∑ k : Fin n, W j₀ k = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hStoch j₀
  have hbound : |hW.eigenvalues i| * |v.ofLp j₀| ≤ 1 * |v.ofLp j₀| := by
    calc |hW.eigenvalues i| * |v.ofLp j₀|
        = |(hW.eigenvalues i • v.ofLp) j₀| := by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      _ = |(W *ᵥ v.ofLp) j₀| := by rw [hv_eig]
      _ = |∑ k : Fin n, W j₀ k * v.ofLp k| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ k : Fin n, |W j₀ k * v.ofLp k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin n, W j₀ k * |v.ofLp k| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hnn j₀ k)]
      _ ≤ ∑ k : Fin n, W j₀ k * |v.ofLp j₀| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hj₀_max k (Finset.mem_univ k)) (hnn j₀ k)
      _ = (∑ k : Fin n, W j₀ k) * |v.ofLp j₀| := (Finset.sum_mul _ _ _).symm
      _ = 1 * |v.ofLp j₀| := by rw [hrow_j₀]
  have habs_le : |hW.eigenvalues i| ≤ 1 := le_of_mul_le_mul_right hbound hvj₀_pos
  exact (le_abs_self _).trans habs_le

/-- General forward-operator criterion for Corollary 3.1: if `W ∈ 𝕊ⁿ₊` is stochastic and
irreducible and `A e ≠ 0`, then `symmPnPObj A b W lam` is strongly convex for every `lam > 0`. -/
theorem exists_isStrongConvexEReal_symmPnPObj_of_isIrreducible_of_allOnes_ne_zero
    {A : Matrix (Fin m) (Fin n) ℝ} (hAe : A.toEuclideanLin (EuclideanSpace.allOnes (Fin n)) ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStrongConvexEReal μ (symmPnPObj A b W lam) := by
  have hW : IsSymmContractionMatrix W :=
    isSymmContractionMatrix_of_posSemidef_nonneg_stochastic hPSD hIrr.nonneg hStoch
  rw [exists_isStrongConvexEReal_symmPnPObj_iff A b hW hlam,
    ker_one_sub_eq_span_allOnes_of_isIrreducible hIrr hStoch, eq_bot_iff]
  intro v hv
  rw [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_span_singleton] at hv
  rw [Submodule.mem_bot]
  obtain ⟨c, rfl⟩ := hv.2
  rw [map_smul, smul_eq_zero] at hv
  rcases hv.1 with rfl | h0
  · exact zero_smul ℝ _
  · exact absurd h0 hAe

/-- **Corollary 3.1 (`\label{cor:sym}`, inpainting case)**: for `W ∈ 𝕊ⁿ₊` stochastic and
irreducible and an inpainting forward operator `A`, `ℓ_A + λ φ_W` is strongly convex on
`(ℝⁿ, ⟨·, ·⟩₂)` for all `λ > 0`. -/
theorem exists_isStrongConvexEReal_symmPnPObj_inpainting
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsInpaintingMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStrongConvexEReal μ (symmPnPObj A b W lam) :=
  exists_isStrongConvexEReal_symmPnPObj_of_isIrreducible_of_allOnes_ne_zero
    hA.toEuclideanLin_allOnes_ne_zero b hPSD hIrr hStoch hlam

/-- **Corollary 3.1 (`\label{cor:sym}`, deblurring case)**: for `[NeZero n]`, `W ∈ 𝕊ⁿ₊` stochastic
and irreducible, and a deblurring forward operator `A`, `ℓ_A + λ φ_W` is strongly convex on
`(ℝⁿ, ⟨·, ·⟩₂)` for all `λ > 0`. -/
theorem exists_isStrongConvexEReal_symmPnPObj_deblurring [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDeblurringMatrix A)
    (b : EuclideanSpace ℝ (Fin n)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStrongConvexEReal μ (symmPnPObj A b W lam) :=
  exists_isStrongConvexEReal_symmPnPObj_of_isIrreducible_of_allOnes_ne_zero
    hA.toEuclideanLin_allOnes_ne_zero b hPSD hIrr hStoch hlam

/-- **Corollary 3.1 (`\label{cor:sym}`, superresolution case)**: for `W ∈ 𝕊ⁿ₊` stochastic and
irreducible and a superresolution forward operator `A`, `ℓ_A + λ φ_W` is strongly convex on
`(ℝⁿ, ⟨·, ·⟩₂)` for all `λ > 0`. -/
theorem exists_isStrongConvexEReal_symmPnPObj_superresolution
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSuperresolutionMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStrongConvexEReal μ (symmPnPObj A b W lam) :=
  exists_isStrongConvexEReal_symmPnPObj_of_isIrreducible_of_allOnes_ne_zero
    hA.toEuclideanLin_allOnes_ne_zero b hPSD hIrr hStoch hlam

/-- **Corollary 3.1 (`\label{cor:sym}`, general nonnegative nonzero blur/operator case)**: for
`W ∈ 𝕊ⁿ₊` stochastic and irreducible and any entrywise nonnegative forward operator `A` with at
least one positive entry, `ℓ_A + λ φ_W` is strongly convex on `(ℝⁿ, ⟨·, ·⟩₂)` for all `λ > 0`. -/
theorem exists_isStrongConvexEReal_symmPnPObj_of_nonneg_nonzero
    {A : Matrix (Fin m) (Fin n) ℝ} (hnn : ∀ i j, 0 ≤ A i j) (hpos : ∃ i j, 0 < A i j)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStrongConvexEReal μ (symmPnPObj A b W lam) :=
  exists_isStrongConvexEReal_symmPnPObj_of_isIrreducible_of_allOnes_ne_zero
    (toEuclideanLin_allOnes_ne_zero_of_nonneg_of_pos_entry hnn hpos) b hPSD hIrr hStoch hlam

end ForwardModelsAndCorollary

/-! ### Appendix 6.3: Spectral Lower Bound on `μ` and Shifted Eigenvalue Identity -/

section SpectralLowerBound

variable {n : ℕ}

/-- **Appendix 6.3 (Rayleigh eigenvalue lower bound)**: for `Q ∈ 𝕊ⁿ₊` (`[NeZero n]`) and any
nonzero subspace `V ≤ ℝⁿ` with `N(Q) ∩ V = {0}`, the minimum eigenvalue `λ_min(Q)` is a lower
bound for the strong convexity index `μ = inf { vᵀ Q v : v ∈ V ∩ S_n }`. -/
theorem minEigenvalue_le_strongConvexIndex [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hV : V ≠ ⊥)
    (hker : LinearMap.ker Q.toEuclideanLin ⊓ V = ⊥) :
    Finset.univ.inf' Finset.univ_nonempty hQ.isHermitian.eigenvalues ≤
      strongConvexIndex (subspaceQuadObj Q c d V) := by
  rw [strongConvexIndex_subspaceQuadObj hQ c d hV hker]
  set S : Set (EuclideanSpace ℝ (Fin n)) := (V : Set _) ∩ Metric.sphere 0 1
  have hSne : S.Nonempty := by
    obtain ⟨w, hwV, hw0⟩ : ∃ w ∈ V, w ≠ 0 := by
      by_contra hall; push Not at hall; apply hV; rw [eq_bot_iff]; intro w hw
      rw [Submodule.mem_bot]
      exact hall w hw
    refine ⟨‖w‖⁻¹ • w, V.smul_mem ‖w‖⁻¹ hwV, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  refine le_csInf (hSne.image _) ?_
  rintro _ ⟨v, hvS, rfl⟩
  have hW := hQ.isHermitian
  set lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty hW.eigenvalues
  set U : Matrix (Fin n) (Fin n) ℝ := (hW.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec : Q = U * Matrix.diagonal hW.eigenvalues * Uᴴ := by
    have hs := hW.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hs
  have hUU' : U * Uᴴ = 1 :=
    congrArg Subtype.val (Unitary.mul_star_self hW.eigenvectorUnitary)
  have hdiag1 : Matrix.diagonal hW.eigenvalues - lmin • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i ↦ hW.eigenvalues i - lmin) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hsub_psd : (Q - lmin • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    have heq : Q - lmin • (1 : Matrix (Fin n) (Fin n) ℝ) =
        U * Matrix.diagonal (fun i ↦ hW.eigenvalues i - lmin) * Uᴴ := by
      conv_lhs => rw [hspec]
      rw [← hdiag1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hUU']
    rw [heq]
    have hdiag : (Matrix.diagonal (fun i ↦ hW.eigenvalues i - lmin)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact sub_nonneg.mpr (Finset.inf'_le hW.eigenvalues (Finset.mem_univ i))
    simpa [Matrix.mul_assoc] using hdiag.conjTranspose_mul_mul_same Uᴴ
  have hquad : 0 ≤ ⟪v, (Q - lmin • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v⟫_ℝ := by
    rw [inner_eq_dotProduct]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simpa only [star_trivial] using hsub_psd.dotProduct_mulVec_nonneg v.ofLp
  rw [toEuclideanLin_sub_smul_one, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq] at hquad
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hvS.2
  rw [hv_norm, one_pow, mul_one] at hquad
  linarith

/-- **Appendix 6.3 (Shifted eigenvalue identity)**: for `Q ∈ 𝕊ⁿ₊` (`[NeZero n]`) and
`d(Q) = λ_max(Q)`, the minimum eigenvalue of `Q` satisfies
`λ_min(Q) = d(Q) + inf_i (λ_i(Q) - d(Q))` and `-inf_i (λ_i(Q) - d(Q)) = sup_i |λ_i(Q) - d(Q)|`. -/
theorem minEigenvalue_eq_shifted_add_maxEigenvalue [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) :
    let dQ := Finset.univ.sup' Finset.univ_nonempty hQ.isHermitian.eigenvalues
    Finset.univ.inf' Finset.univ_nonempty hQ.isHermitian.eigenvalues =
      dQ - Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hQ.isHermitian.eigenvalues i - dQ|) := by
  intro dQ
  set lmin := Finset.univ.inf' Finset.univ_nonempty hQ.isHermitian.eigenvalues
  set dQs := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hQ.isHermitian.eigenvalues i - dQ|)
  have hlmin_le_dQ : lmin ≤ dQ := by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty hQ.isHermitian.eigenvalues
    have hle := Finset.le_sup' hQ.isHermitian.eigenvalues (Finset.mem_univ i₀)
    dsimp only [lmin]
    rw [hi₀]
    exact hle
  have hdQs_eq : dQs = dQ - lmin := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hi_le : hQ.isHermitian.eigenvalues i ≤ dQ :=
        Finset.le_sup' hQ.isHermitian.eigenvalues (Finset.mem_univ i)
      have hlmin_le : lmin ≤ hQ.isHermitian.eigenvalues i :=
        Finset.inf'_le hQ.isHermitian.eigenvalues (Finset.mem_univ i)
      rw [abs_of_nonpos (sub_nonpos.mpr hi_le)]
      linarith
    · obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty hQ.isHermitian.eigenvalues
      have hle := Finset.le_sup' (fun i ↦ |hQ.isHermitian.eigenvalues i - dQ|) (Finset.mem_univ i₀)
      rw [← hi₀, abs_of_nonpos (sub_nonpos.mpr hlmin_le_dQ)] at hle
      linarith
  linarith

end SpectralLowerBound

/-! ### Non-Vacuity and Non-Triviality Witness on `Fin 2` -/

section Witnesses

/-- Non-vacuity and non-triviality witness for symmetric PnP strong convexity on `Fin 2`:
with `W = [[2/3, 1/3], [1/3, 2/3]]` and inpainting `A = [1, 0]`, neither the least-squares loss
`ℓ_A` nor the regularizer `φ_W` is strongly convex alone, yet `symmPnPObj A b W 1` is strongly
convex and admits a unique global minimizer. -/
theorem symmPnPObj_strongConvex_fin_two_witness (b : EuclideanSpace ℝ (Fin 1)) :
    let W : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else (1 / 3 : ℝ)
    let A : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    Nontrivial (Fin 2) ∧
      W.PosSemidef ∧ W.IsIrreducible ∧
      (W *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ : Fin 2 ↦ (1 : ℝ)) ∧
      IsInpaintingMatrix A ∧
      ¬ (∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStrongConvexEReal μ
        (fun x ↦ (Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b x :
          EReal))) ∧
      ¬ (∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStrongConvexEReal μ (symmDenoiserReg W)) ∧
      ∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStrongConvexEReal μ (symmPnPObj A b W 1) := by
  dsimp only
  let W : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else (1 / 3 : ℝ)
  let A : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  have hWherm : W.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W]
  have hWpsd : W.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hWherm, fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, W, Matrix.of_apply]
    norm_num
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  have hWnn : ∀ i j : Fin 2, 0 ≤ W i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [W] <;> norm_num
  have hWirr : W.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hWnn]
    intro i j
    refine ⟨1, zero_lt_one, ?_⟩
    rw [pow_one]
    fin_cases i <;> fin_cases j <;> simp [W]
  have hWstoch : W *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ : Fin 2 ↦ (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hAinp : IsInpaintingMatrix A := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ⟨0, 0, ?_⟩⟩
    · fin_cases i; fin_cases j <;> simp [A]
    · fin_cases i; simp [A]
    · simp [A]
  refine ⟨inferInstance, hWpsd, hWirr, hWstoch, hAinp, ?_, ?_, ?_⟩
  · rintro ⟨μ, hμ, hsc⟩
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have hAv : A.toEuclideanLin v = 0 := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i
      simp [A, v, Matrix.mulVec, dotProduct]
    have hloss : ∀ t : ℝ,
        Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b (t • v) =
          Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b 0 := fun t ↦ by
      simp [Optimization.leastSquaresObj_apply, map_smul, hAv]
    have hmid := hsc.2.2 (x := v) (y := 0) (EReal.coe_ne_top _) (EReal.coe_ne_top _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at hmid
    simp only [EReal.toReal_coe, smul_zero, add_zero, sub_zero, smul_eq_mul] at hmid
    have h12 : Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b
        ((1 / 2 : ℝ) • v) =
        Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b 0 := hloss (1 / 2)
    have h1 : Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b v =
        Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b 0 := by
      simpa using hloss 1
    have hv_norm : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
    rw [h12, h1, hv_norm] at hmid
    linarith
  · rintro ⟨μ, hμ, hsc⟩
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.allOnes (Fin 2)
    have hWe : W.toEuclideanLin e = e := by
      apply WithLp.ofLp_injective 2
      simpa [e, EuclideanSpace.allOnes_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        hWstoch
    have hmem : ∀ t : ℝ, (t • e) ∈ LinearMap.range W.toEuclideanLin := fun t ↦
      ⟨t • e, by rw [map_smul, hWe]⟩
    have hphi : ∀ t : ℝ, symmDenoiserReg W (t • e) = 0 := fun t ↦ by
      rw [symmDenoiserReg_of_mem_range (hmem t)]
      have h1We : (1 - W).toEuclideanLin (t • e) = 0 := by
        apply WithLp.ofLp_injective 2
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
          Matrix.one_mulVec, WithLp.ofLp_zero, WithLp.ofLp_smul, e, EuclideanSpace.allOnes_def,
          Matrix.mulVec_smul, hWstoch, sub_self, smul_zero]
      have hPW : (W.pinv * (1 - W)).toEuclideanLin (t • e) = 0 := by
        apply WithLp.ofLp_injective 2
        have h0 := congrArg WithLp.ofLp h1We
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_zero] at h0 ⊢
        rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [hPW, inner_zero_right, mul_zero, EReal.coe_zero]
    have hx_top : symmDenoiserReg W e ≠ ⊤ := by
      simpa using (show symmDenoiserReg W ((1 : ℝ) • e) ≠ ⊤ by
        rw [hphi 1]; exact EReal.coe_ne_top 0)
    have h0_top : symmDenoiserReg W 0 ≠ ⊤ := by
      rw [symmDenoiserReg_zero]; exact EReal.coe_ne_top 0
    have hmid := hsc.2.2 hx_top h0_top (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at hmid
    have h12 : symmDenoiserReg W ((1 / 2 : ℝ) • e + (1 / 2 : ℝ) • 0) = 0 := by
      simpa using hphi (1 / 2)
    have h1 : symmDenoiserReg W e = 0 := by simpa using hphi 1
    rw [h12, h1, symmDenoiserReg_zero] at hmid
    simp only [EReal.toReal_zero, mul_zero, add_zero, zero_sub, sub_zero, smul_eq_mul] at hmid
    have he_norm : ‖e‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e, EuclideanSpace.allOnes_def]
    rw [he_norm] at hmid
    linarith
  · exact exists_isStrongConvexEReal_symmPnPObj_inpainting hAinp b hWpsd hWirr hWstoch zero_lt_one

end Witnesses

end Papers.arxiv_2411_01027
