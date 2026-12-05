module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Miranda, "Cobordism of domes over
   curves", arXiv:2408.02517, https://arxiv.org/abs/2408.02517, DOI:
   https://doi.org/10.1090/proc/17333. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02517/README.md.
-/

public import Papers.arxiv_2408_02517.Defs
public import Papers.arxiv_2408_02517.PolygonScheme
public import Papers.arxiv_2408_02517.PolyhedronIsotropy
public import Papers.arxiv_2408_02517.RhombusChart
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Geometry.RealAlgebraic.CAD.Lazard.Existence

/-!
# Analytic CAD Stratification and Measure-Zero Boundary Projection

This module formalizes Lemma 4.2 of Robert Miranda's *Cobordism of Domes Over Curves*
(arXiv:2408.02517), proving under standard Lean axioms via Lazard cylindrical algebraic
decomposition and Sard's theorem that the projection of a $3$-boundary sample polyhedron scheme
into the first two boundary moduli spaces has Lebesgue measure zero in any smooth
$\mathrm{SO}(3) \times \mathrm{SO}(3)$-invariant chart.

## Main declarations

* `lemma_two_one_measure_zero`: measure-zero boundary projection for general $3$-boundary sample
  polyhedra with at least $4$ edges per boundary satisfying $n_3 + 3 < n_1 + n_2$.
* `lemma_two_one_unitPolygon_measure_zero`: specialization to $3$-boundary sample polyhedra whose
  three boundary polygons all equal `unitSamplePolygon n` for $n \ge 4$.
* `lemma_two_one_rhombus_measure_zero`: specialization to $3$-boundary sample polyhedra whose
  boundary polygons are unit rhombi, using signed $\mathrm{SO}(3)$-invariant coordinates.
* `nonempty_polyhedronScheme_unitPrism`: concrete non-vacuity witness at $n = 4$.
* `tetrahedronThreeBdrySurface`, `tetrahedronThreeBdryPolyhedron`, `tetrahedronThreeBdryScheme`,
  `surjective_proj_polyhedronModuliBoundaryMap_three`, and `lemma_two_one_counterexample_three`:
  sharpness of $n \ge 4$ at $n = 3$.

## Source correspondence

Corresponds to `dome-cobordism.tex`:
* Section 4 (`lines 308–316`): `lemma_two_one_measure_zero`,
  `lemma_two_one_unitPolygon_measure_zero`, `lemma_two_one_rhombus_measure_zero`,
  `surjective_proj_polyhedronModuliBoundaryMap_three`, `lemma_two_one_counterexample_three`.

## Formalization Notes

In `dome-cobordism.tex` (`lines 308–315`), the rank inequality
$\frac{3}{2}m < 2m$ (`line 314`, where $m = \dim(\mathbb{E}^{P_i}/\mathrm{Isom}^+\mathbb{E}) =
2n - 6$) requires $m > 0$, i.e., $n \ge 4$. When $n = 3$, $m = 0$ and a regular unit tetrahedron
with one triangular face retained and three open faces as boundary components
(`tetrahedronThreeBdryPolyhedron`) has nonempty scheme (`tetrahedronThreeBdryScheme`) whose
boundary moduli projection surjects onto the singleton space
`PolygonModuli P₁ × PolygonModuli P₂` (`surjective_proj_polyhedronModuliBoundaryMap_three`) and has
Lebesgue volume $1 \ne 0$ in $\mathbb{R}^0$ (`lemma_two_one_counterexample_three`). All downstream
applications in Section 4 (`\label{thm:two-one}` and Theorem 1.2) use $n = 4$ and are unaffected.
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2408_02517

open scoped InnerProductSpace ContDiff Topology

/-! ### 1. Analytic CAD Stratification and Lemma 4.2 (`lemma_two_one_measure_zero`) -/

section BoundaryImageMeasureZero

private theorem fderiv_eq_zero_of_so3Invariant {P₀ P₁ : SamplePolygon} {D : ℕ}
    {F_amb : (Fin P₀.numEdges → E3) × (Fin P₁.numEdges → E3) → (Fin D → ℝ)}
    (hF : ContDiff ℝ ⊤ F_amb)
    (hInv : ∀ (g₀ g₁ : SO3) (p₀ : PolygonScheme P₀) (p₁ : PolygonScheme P₁),
      F_amb ((g₀ • p₀).1, (g₁ • p₁).1) = F_amb (p₀.1, p₁.1))
    (p₀ : PolygonScheme P₀) (p₁ : PolygonScheme P₁)
    {k₀ : PolygonTangentSpace P₀ p₀} (hk₀ : k₀ ∈ so3OrbitTangentSpace P₀ p₀)
    {k₁ : PolygonTangentSpace P₁ p₁} (hk₁ : k₁ ∈ so3OrbitTangentSpace P₁ p₁) :
    fderiv ℝ F_amb (p₀.1, p₁.1) (k₀.1, k₁.1) = 0 := by
  obtain ⟨a₀, ha₀⟩ := (mem_so3OrbitTangentSpace_iff_exists_cross3 P₀ p₀ k₀).mp hk₀
  obtain ⟨a₁, ha₁⟩ := (mem_so3OrbitTangentSpace_iff_exists_cross3 P₁ p₁ k₁).mp hk₁
  have hk₀_eq : k₀.1 = fun j ↦ cross3 a₀ (p₀.1 j) := funext ha₀
  have hk₁_eq : k₁.1 = fun j ↦ cross3 a₁ (p₁.1 j) := funext ha₁
  let γ : ℝ → (Fin P₀.numEdges → E3) × (Fin P₁.numEdges → E3) := fun t ↦
    ((so3Curve a₀ t • p₀).1, (so3Curve a₁ t • p₁).1)
  have hγ0 : γ 0 = (p₀.1, p₁.1) := by
    ext <;> simp [γ, so3Curve_zero]
  have hd₀ : HasDerivAt (fun t : ℝ ↦ (so3Curve a₀ t • p₀).1) (fun j ↦ cross3 a₀ (p₀.1 j)) 0 :=
    ((hasFDerivAt_pi.mpr fun j ↦
      (hasDerivAt_so3Curve_act a₀ (p₀.1 j)).hasFDerivAt).hasDerivAt).congr_deriv (by ext j; simp)
  have hd₁ : HasDerivAt (fun t : ℝ ↦ (so3Curve a₁ t • p₁).1) (fun j ↦ cross3 a₁ (p₁.1 j)) 0 :=
    ((hasFDerivAt_pi.mpr fun j ↦
      (hasDerivAt_so3Curve_act a₁ (p₁.1 j)).hasFDerivAt).hasDerivAt).congr_deriv (by ext j; simp)
  have hγ_deriv : HasDerivAt γ (k₀.1, k₁.1) 0 := by
    rw [hk₀_eq, hk₁_eq]
    exact hd₀.prodMk hd₁
  have hF_diff : HasFDerivAt F_amb (fderiv ℝ F_amb (p₀.1, p₁.1)) (γ 0) := by
    rw [hγ0]
    exact (hF.differentiable (by simp) (p₀.1, p₁.1)).hasFDerivAt
  have hcomp : HasDerivAt (fun t ↦ F_amb (γ t))
      (fderiv ℝ F_amb (p₀.1, p₁.1) (k₀.1, k₁.1)) 0 :=
    hF_diff.comp_hasDerivAt 0 hγ_deriv
  have hconst : (fun t ↦ F_amb (γ t)) = fun _ ↦ F_amb (p₀.1, p₁.1) := by
    ext t c
    exact congrFun (hInv (so3Curve a₀ t) (so3Curve a₁ t) p₀ p₁) c
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const 0 (F_amb (p₀.1, p₁.1)))

private theorem tangent_mem_so3Orbit_of_const_smul (P : SamplePolygon) (p : PolygonScheme P)
    (c : Fin P.numEdges → ℝ) (hp : ∀ j, p.1 j = c j • p.1 ⟨0, P.numEdges_pos⟩)
    (t : PolygonTangentSpace P p) (ht : ∀ j, t.1 j = c j • t.1 ⟨0, P.numEdges_pos⟩) :
    t ∈ so3OrbitTangentSpace P p := by
  let j₀ : Fin P.numEdges := ⟨0, P.numEdges_pos⟩
  let u : E3 := p.1 j₀
  let w : E3 := t.1 j₀
  have hu_sq : ⟪u, u⟫_ℝ = P.len j₀ ^ 2 := p.2.1 j₀
  have hu_ne : ⟪u, u⟫_ℝ ≠ 0 := by
    rw [hu_sq]
    exact pow_ne_zero 2 (P.len_pos j₀).ne'
  have huw : ⟪u, w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact t.2.1 j₀
  let a : E3 := (⟪u, u⟫_ℝ)⁻¹ • cross3 u w
  rw [mem_so3OrbitTangentSpace_iff_exists_cross3]
  refine ⟨a, fun j ↦ ?_⟩
  rw [hp j, ht j, cross3_smul_right]
  congr 1
  dsimp only [a]
  rw [cross3_smul_left, cross3_anticomm (cross3 u w) u, cross3_cross3, huw, zero_smul, zero_sub,
    neg_neg, smul_smul, inv_mul_cancel₀ hu_ne, one_smul]

private noncomputable def coordToVert (S : SamplePolyhedron 3)
    (x : Fin (S.surface.numVerts * 3) → ℝ) : Fin S.surface.numVerts → E3 :=
  fun v ↦ WithLp.toLp 2 ![x (finProdFinEquiv (v, 0)), x (finProdFinEquiv (v, 1)),
    x (finProdFinEquiv (v, 2))]

private def vertToCoord (S : SamplePolyhedron 3)
    (v : Fin S.surface.numVerts → E3) : Fin (S.surface.numVerts * 3) → ℝ :=
  fun idx ↦ (v (finProdFinEquiv.symm idx).1).ofLp (finProdFinEquiv.symm idx).2

private def coboundaryVec (S : SamplePolyhedron 3)
    (v : Fin S.surface.numVerts → E3) : Fin S.surface.numEdges → E3 :=
  fun e ↦ v (S.surface.dst e) - v (S.surface.src e)

private def VertexScheme (S : SamplePolyhedron 3) : Set (Fin (S.surface.numVerts * 3) → ℝ) :=
  {x | ∀ e : Fin S.surface.numEdges,
    ⟪coboundaryVec S (coordToVert S x) e, coboundaryVec S (coordToVert S x) e⟫_ℝ = S.len e ^ 2}

private noncomputable def polyhedronOfVertexScheme (S : SamplePolyhedron 3)
    {x : Fin (S.surface.numVerts * 3) → ℝ} (hx : x ∈ VertexScheme S) : PolyhedronScheme S :=
  ⟨coboundaryVec S (coordToVert S x),
    (polyhedronScheme_iff_exists_vertexMap S (coboundaryVec S (coordToVert S x))).mpr
      ⟨coordToVert S x, fun _ ↦ rfl, fun e ↦ by
        rw [dist_eq_norm_vsub', norm_eq_sqrt_real_inner, vsub_eq_sub]
        change √⟪coboundaryVec S (coordToVert S x) e, coboundaryVec S (coordToVert S x) e⟫_ℝ =
          S.len e
        rw [hx e, Real.sqrt_sq (S.len_pos e).le]⟩⟩

private noncomputable def varV (S : SamplePolyhedron 3) (v : Fin S.surface.numVerts) (c : Fin 3) :
    MvPolynomial (Fin (S.surface.numVerts * 3)) ℝ :=
  MvPolynomial.X (finProdFinEquiv (v, c))

private noncomputable def polyEdgeDiff (S : SamplePolyhedron 3)
    (e : Fin S.surface.numEdges) (c : Fin 3) :
    MvPolynomial (Fin (S.surface.numVerts * 3)) ℝ :=
  varV S (S.surface.dst e) c - varV S (S.surface.src e) c

private noncomputable def polyEdgeLen (S : SamplePolyhedron 3) (e : Fin S.surface.numEdges) :
    MvPolynomial (Fin (S.surface.numVerts * 3)) ℝ :=
  ∑ c : Fin 3, polyEdgeDiff S e c ^ 2 - MvPolynomial.C (S.len e ^ 2)

private noncomputable def polyEdgeInner (S : SamplePolyhedron 3)
    (e₁ e₂ : Fin S.surface.numEdges) :
    MvPolynomial (Fin (S.surface.numVerts * 3)) ℝ :=
  ∑ c : Fin 3, polyEdgeDiff S e₁ c * polyEdgeDiff S e₂ c

private noncomputable def polyEdgeCross (S : SamplePolyhedron 3)
    (e₁ e₂ : Fin S.surface.numEdges) (c : Fin 3) :
    MvPolynomial (Fin (S.surface.numVerts * 3)) ℝ :=
  match c with
  | ⟨0, _⟩ => polyEdgeDiff S e₁ 1 * polyEdgeDiff S e₂ 2 - polyEdgeDiff S e₁ 2 * polyEdgeDiff S e₂ 1
  | ⟨1, _⟩ => polyEdgeDiff S e₁ 2 * polyEdgeDiff S e₂ 0 - polyEdgeDiff S e₁ 0 * polyEdgeDiff S e₂ 2
  | ⟨2, _⟩ => polyEdgeDiff S e₁ 0 * polyEdgeDiff S e₂ 1 - polyEdgeDiff S e₁ 1 * polyEdgeDiff S e₂ 0

private noncomputable def cadPolys (S : SamplePolyhedron 3) :
    Finset (MvPolynomial (Fin (S.surface.numVerts * 3)) ℝ) :=
  (Finset.univ.image (polyEdgeLen S)) ∪
    ((Finset.univ ×ˢ Finset.univ).image fun p : Fin S.surface.numEdges × Fin S.surface.numEdges ↦
      polyEdgeInner S p.1 p.2) ∪
    (((Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ).image fun
      p : (Fin S.surface.numEdges × Fin S.surface.numEdges) × Fin 3 ↦
      polyEdgeCross S p.1.1 p.1.2 p.2)

private theorem eval_polyEdgeLen (S : SamplePolyhedron 3)
    (x : Fin (S.surface.numVerts * 3) → ℝ) (e : Fin S.surface.numEdges) :
    MvPolynomial.eval x (polyEdgeLen S e) =
      ⟪coboundaryVec S (coordToVert S x) e, coboundaryVec S (coordToVert S x) e⟫_ℝ -
        S.len e ^ 2 := by
  rw [inner_eq_dotProduct]
  simp [polyEdgeLen, polyEdgeDiff, varV, coboundaryVec, coordToVert, dotProduct,
    Fin.sum_univ_three, sq]

private theorem eval_polyEdgeInner (S : SamplePolyhedron 3)
    (x : Fin (S.surface.numVerts * 3) → ℝ) (e₁ e₂ : Fin S.surface.numEdges) :
    MvPolynomial.eval x (polyEdgeInner S e₁ e₂) =
      ⟪coboundaryVec S (coordToVert S x) e₁, coboundaryVec S (coordToVert S x) e₂⟫_ℝ := by
  rw [inner_eq_dotProduct]
  simp [polyEdgeInner, polyEdgeDiff, varV, coboundaryVec, coordToVert, dotProduct,
    Fin.sum_univ_three]

private theorem eval_polyEdgeCross (S : SamplePolyhedron 3)
    (x : Fin (S.surface.numVerts * 3) → ℝ) (e₁ e₂ : Fin S.surface.numEdges) (c : Fin 3) :
    MvPolynomial.eval x (polyEdgeCross S e₁ e₂ c) =
      (cross3 (coboundaryVec S (coordToVert S x) e₁)
        (coboundaryVec S (coordToVert S x) e₂)).ofLp c := by
  fin_cases c <;>
    simp [polyEdgeCross, polyEdgeDiff, varV, coboundaryVec, coordToVert, cross3_ofLp, crossProduct]

private theorem col_of_isSingularPolygonPoint (P' : SamplePolygon) (p' : PolygonScheme P')
    (hsing' : IsSingularPolygonPoint P' p') :
    ∃ c : Fin P'.numEdges → ℝ, ∀ j : Fin P'.numEdges,
      p'.1 j = c j • p'.1 ⟨0, P'.numEdges_pos⟩ := by
  let j₀ : Fin P'.numEdges := ⟨0, P'.numEdges_pos⟩
  have hl₀ : P'.len j₀ ^ 2 ≠ 0 := pow_ne_zero 2 (P'.len_pos j₀).ne'
  refine ⟨fun j ↦ ⟪p'.1 j, p'.1 j₀⟫_ℝ / (P'.len j₀ ^ 2), fun j ↦ ?_⟩
  have hcr : cross3 (p'.1 j₀) (cross3 (p'.1 j) (p'.1 j₀)) = 0 := by
    rw [hsing' j j₀, cross3_zero_right]
  rw [cross3_cross3, p'.2.1 j₀] at hcr
  have heq : P'.len j₀ ^ 2 • p'.1 j = ⟪p'.1 j₀, p'.1 j⟫_ℝ • p'.1 j₀ := sub_eq_zero.mp hcr
  calc p'.1 j = ((P'.len j₀ ^ 2)⁻¹ • (P'.len j₀ ^ 2 • p'.1 j)) := by
        rw [inv_smul_smul₀ hl₀]
    _ = ((P'.len j₀ ^ 2)⁻¹ • (⟪p'.1 j₀, p'.1 j⟫_ℝ • p'.1 j₀)) := by rw [heq]
    _ = (⟪p'.1 j, p'.1 j₀⟫_ℝ / (P'.len j₀ ^ 2)) • p'.1 j₀ := by
        rw [smul_smul, real_inner_comm, div_eq_inv_mul]

private theorem finrank_polygonTangentQuotient_le (P : SamplePolygon) (p : PolygonScheme P) :
    Module.finrank ℝ (PolygonTangentSpace P p ⧸ so3OrbitTangentSpace P p) ≤
      2 * P.numEdges - 4 := by
  have hq := Submodule.finrank_quotient_add_finrank (so3OrbitTangentSpace P p)
  by_cases hs : IsSingularPolygonPoint P p
  · rw [finrank_polygonTangentSpace_of_isSingular P p hs,
      finrank_so3OrbitTangentSpace_of_isSingular P p hs] at hq
    omega
  · rw [finrank_polygonTangentSpace_of_not_isSingular P p hs,
      finrank_so3OrbitTangentSpace_of_not_isSingular P p hs] at hq
    omega

private theorem finrank_polygonTangentQuotient_eq_of_not_isSingular
    (P : SamplePolygon) (p : PolygonScheme P) (hs : ¬ IsSingularPolygonPoint P p) :
    Module.finrank ℝ (PolygonTangentSpace P p ⧸ so3OrbitTangentSpace P p) =
      2 * P.numEdges - 6 := by
  have hq := Submodule.finrank_quotient_add_finrank (so3OrbitTangentSpace P p)
  rw [finrank_polygonTangentSpace_of_not_isSingular P p hs,
    finrank_so3OrbitTangentSpace_of_not_isSingular P p hs] at hq
  omega

private theorem two_mul_finrank_isotropic_le
    {Q : Type*} [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]
    (ωQ : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ) (hωQ_inj : LinearMap.ker ωQ = ⊥)
    (I : Submodule ℝ Q) (hiso : ∀ u ∈ I, ∀ v ∈ I, ωQ u v = 0) :
    2 * Module.finrank ℝ I ≤ Module.finrank ℝ Q := by
  let dualRes : (Q →ₗ[ℝ] ℝ) →ₗ[ℝ] (I →ₗ[ℝ] ℝ) :=
    { toFun := fun f ↦ f.comp I.subtype, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective dualRes := by
    obtain ⟨W', hW'⟩ := I.exists_isCompl
    intro g; refine ⟨g.comp (I.projectionOnto W' hW'), ?_⟩
    ext w; simp [dualRes, Submodule.projectionOnto_apply_left hW' w]
  let Ψ : I →ₗ[ℝ] (Q →ₗ[ℝ] ℝ) := ωQ.comp I.subtype
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
    have hu0 : u.1 ∈ LinearMap.ker ωQ := hu; rw [hωQ_inj, Submodule.mem_bot] at hu0
    exact Subtype.ext hu0
  have hle : LinearMap.range Ψ ≤ LinearMap.ker dualRes := by
    rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]; ext v; exact hiso u.1 u.2 v.1 v.2
  have hrk := LinearMap.finrank_range_add_finrank_ker dualRes
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_eq_card_basis (Module.finBasis ℝ I).dualBasis,
    Module.finrank_eq_card_basis (Module.finBasis ℝ Q).dualBasis,
    Fintype.card_fin, Fintype.card_fin] at hrk
  have hI_le := ((LinearEquiv.ofInjective Ψ hinj).finrank_eq).trans_le (Submodule.finrank_mono hle)
  omega

private noncomputable def polygonSymplecticQuotientForm (P : SamplePolygon) (p : PolygonScheme P) :
    (PolygonTangentSpace P p ⧸ so3OrbitTangentSpace P p) →ₗ[ℝ]
      (PolygonTangentSpace P p ⧸ so3OrbitTangentSpace P p) →ₗ[ℝ] ℝ :=
  let K := so3OrbitTangentSpace P p
  let ωp := polygonSymplecticForm P p
  have hker : LinearMap.ker ωp = K := ker_polygonSymplecticForm_eq_so3Orbit P p
  have hright : ∀ x : PolygonTangentSpace P p, K ≤ LinearMap.ker (ωp x) := by
    intro x k hk; rw [← hker, LinearMap.mem_ker] at hk
    rw [LinearMap.mem_ker]; change ωp x k = 0
    rw [polygonSymplecticForm_skew, congrArg (fun f ↦ f x) hk, LinearMap.zero_apply, neg_zero]
  let ω₁ : PolygonTangentSpace P p →ₗ[ℝ] ((PolygonTangentSpace P p ⧸ K) →ₗ[ℝ] ℝ) :=
    { toFun := fun x ↦ Submodule.liftQ K (ωp x) (hright x)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun u ↦ Submodule.Quotient.induction_on K u fun y ↦ by
        change ωp (x₁ + x₂) y = ωp x₁ y + ωp x₂ y; rw [map_add, LinearMap.add_apply]
      map_smul' := fun c x ↦ LinearMap.ext fun u ↦ Submodule.Quotient.induction_on K u fun y ↦ by
        change ωp (c • x) y = c • ωp x y; rw [map_smul, LinearMap.smul_apply] }
  have hleft : K ≤ LinearMap.ker ω₁ := by
    intro k hk; rw [← hker, LinearMap.mem_ker] at hk; rw [LinearMap.mem_ker]
    refine LinearMap.ext fun u ↦ Submodule.Quotient.induction_on K u fun y ↦ ?_
    change ωp k y = 0; exact congrArg (fun f ↦ f y) hk
  Submodule.liftQ K ω₁ hleft

private theorem ker_polygonSymplecticQuotientForm (P : SamplePolygon) (p : PolygonScheme P) :
    LinearMap.ker (polygonSymplecticQuotientForm P p) = ⊥ := by
  let K := so3OrbitTangentSpace P p
  rw [Submodule.eq_bot_iff]; intro u
  refine Submodule.Quotient.induction_on K u fun x hx ↦ (Submodule.Quotient.mk_eq_zero K).mpr ?_
  rw [LinearMap.mem_ker] at hx
  dsimp only [K]
  rw [← ker_polygonSymplecticForm_eq_so3Orbit P p, LinearMap.mem_ker]
  ext y
  exact congrArg (fun f ↦ f (Submodule.mkQ K y)) hx

private theorem polygonSymplecticQuotientForm_mk (P : SamplePolygon) (p : PolygonScheme P)
    (t t' : PolygonTangentSpace P p) :
    polygonSymplecticQuotientForm P p (Submodule.mkQ _ t) (Submodule.mkQ _ t') =
      polygonSymplecticForm P p t t' := rfl

private theorem rank_lt_of_isotropic_tangent
    {P₀ P₁ P₂ : SamplePolygon} {D d : ℕ}
    (hD : D = (2 * P₀.numEdges - 6) + (2 * P₁.numEdges - 6))
    (hlen0 : 4 ≤ P₀.numEdges) (hlen1 : 4 ≤ P₁.numEdges) (hlen2 : 4 ≤ P₂.numEdges)
    (hdim : P₂.numEdges + 3 < P₀.numEdges + P₁.numEdges)
    (p₀ : PolygonScheme P₀) (p₁ : PolygonScheme P₁) (p₂ : PolygonScheme P₂)
    (df₀ : ((Fin P₀.numEdges → E3) × (Fin P₁.numEdges → E3)) →L[ℝ] (Fin D → ℝ))
    (hInv₀ : ∀ k₀ ∈ so3OrbitTangentSpace P₀ p₀, df₀ (k₀.1, 0) = 0)
    (hInv₁ : ∀ k₁ ∈ so3OrbitTangentSpace P₁ p₁, df₀ (0, k₁.1) = 0)
    (L : (Fin d → ℝ) →L[ℝ] (Fin D → ℝ))
    (T : (Fin d → ℝ) →ₗ[ℝ]
      PolygonTangentSpace P₀ p₀ × PolygonTangentSpace P₁ p₁ × PolygonTangentSpace P₂ p₂)
    (hL : ∀ ξ : Fin d → ℝ, L ξ = df₀ ((T ξ).1.1, (T ξ).2.1.1))
    (hiso : ∀ ξ₁ ξ₂ : Fin d → ℝ,
      polygonSymplecticForm P₀ p₀ (T ξ₁).1 (T ξ₂).1 +
      polygonSymplecticForm P₁ p₁ (T ξ₁).2.1 (T ξ₂).2.1 +
      polygonSymplecticForm P₂ p₂ (T ξ₁).2.2 (T ξ₂).2.2 = 0)
    (hc0 : (∀ ξ : Fin d → ℝ, (T ξ).1 ∈ so3OrbitTangentSpace P₀ p₀) ∨
      ¬ IsSingularPolygonPoint P₀ p₀)
    (hc1 : (∀ ξ : Fin d → ℝ, (T ξ).2.1 ∈ so3OrbitTangentSpace P₁ p₁) ∨
      ¬ IsSingularPolygonPoint P₁ p₁)
    (hc2 : (∀ ξ : Fin d → ℝ, (T ξ).2.2 ∈ so3OrbitTangentSpace P₂ p₂) ∨
      ¬ IsSingularPolygonPoint P₂ p₂) :
    Module.finrank ℝ (LinearMap.range L.toLinearMap) < D := by
  conv_rhs => rw [hD]
  let K₀ := so3OrbitTangentSpace P₀ p₀
  let K₁ := so3OrbitTangentSpace P₁ p₁
  let K₂ := so3OrbitTangentSpace P₂ p₂
  let Q₀ := PolygonTangentSpace P₀ p₀ ⧸ K₀
  let Q₁ := PolygonTangentSpace P₁ p₁ ⧸ K₁
  let Q₂ := PolygonTangentSpace P₂ p₂ ⧸ K₂
  let prodForm : ∀ {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B],
      (A →ₗ[ℝ] A →ₗ[ℝ] ℝ) → (B →ₗ[ℝ] B →ₗ[ℝ] ℝ) → (A × B) →ₗ[ℝ] (A × B) →ₗ[ℝ] ℝ :=
    fun ωA ωB ↦
      { toFun := fun x ↦
          { toFun := fun y ↦ ωA x.1 y.1 + ωB x.2 y.2
            map_add' := fun y₁ y₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
            map_smul' := fun r y ↦ by
              simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_eq_mul]
              ring }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, map_add,
            LinearMap.add_apply]
          ring
        map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd, map_smul,
            LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
          ring }
  have ker_prodForm : ∀ {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
      (ωA : A →ₗ[ℝ] A →ₗ[ℝ] ℝ) (ωB : B →ₗ[ℝ] B →ₗ[ℝ] ℝ),
      LinearMap.ker ωA = ⊥ → LinearMap.ker ωB = ⊥ → LinearMap.ker (prodForm ωA ωB) = ⊥ := by
    intro A B _ _ _ _ ωA ωB hA hB
    rw [Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker] at hx
    ext
    · have hx1 : x.1 ∈ LinearMap.ker ωA := by
        rw [LinearMap.mem_ker]; ext yA
        have h := congrArg (fun f ↦ f (yA, (0 : B))) hx
        change ωA x.1 yA + ωB x.2 0 = 0 at h
        simpa using h
      rw [hA, Submodule.mem_bot] at hx1; exact hx1
    · have hx2 : x.2 ∈ LinearMap.ker ωB := by
        rw [LinearMap.mem_ker]; ext yB
        have h := congrArg (fun f ↦ f ((0 : A), yB)) hx
        change ωA x.1 0 + ωB x.2 yB = 0 at h
        simpa using h
      rw [hB, Submodule.mem_bot] at hx2; exact hx2
  let ω₀ : Q₀ →ₗ[ℝ] Q₀ →ₗ[ℝ] ℝ := polygonSymplecticQuotientForm P₀ p₀
  let ω₁ : Q₁ →ₗ[ℝ] Q₁ →ₗ[ℝ] ℝ := polygonSymplecticQuotientForm P₁ p₁
  let ω₂ : Q₂ →ₗ[ℝ] Q₂ →ₗ[ℝ] ℝ := polygonSymplecticQuotientForm P₂ p₂
  have hsingle0 : (∀ ξ : Fin d → ℝ, (T ξ).1 ∈ K₀) →
      Module.finrank ℝ (LinearMap.range L.toLinearMap) <
        (2 * P₀.numEdges - 6) + (2 * P₁.numEdges - 6) := by
    intro hK₀
    let g₁ : Q₁ →ₗ[ℝ] (Fin D → ℝ) :=
      Submodule.liftQ K₁
        { toFun := fun t₁ ↦ df₀ (0, t₁.1)
          map_add' := fun a b ↦ by simpa using map_add df₀ (0, a.1) (0, b.1)
          map_smul' := fun r a ↦ by simpa using map_smul df₀ r (0, a.1) }
        hInv₁
    let proj₁ : (Fin d → ℝ) →ₗ[ℝ] Q₁ :=
      { toFun := fun ξ ↦ Submodule.mkQ K₁ (T ξ).2.1
        map_add' := fun ξ₁ ξ₂ ↦ by simp [map_add]
        map_smul' := fun r ξ ↦ by simp [map_smul] }
    have hfactor₁ : ∀ ξ : Fin d → ℝ, L ξ = g₁ (proj₁ ξ) := by
      intro ξ
      have h0_zero : df₀ ((T ξ).1.1, 0) = 0 := hInv₀ (T ξ).1 (hK₀ ξ)
      have hsplit : ((T ξ).1.1, (T ξ).2.1.1) = ((T ξ).1.1, 0) + (0, (T ξ).2.1.1) := by
        ext <;> simp
      change L ξ = df₀ (0, (T ξ).2.1.1)
      rw [hL ξ, hsplit, map_add, h0_zero, zero_add]
    have hrange_le : LinearMap.range L.toLinearMap ≤
        LinearMap.range (g₁.domRestrict (LinearMap.range proj₁)) := by
      rintro _ ⟨ξ, rfl⟩
      refine ⟨⟨proj₁ ξ, ⟨ξ, rfl⟩⟩, (hfactor₁ ξ).symm⟩
    have hfin_le := (Submodule.finrank_mono hrange_le).trans
      (LinearMap.finrank_range_le (g₁.domRestrict (LinearMap.range proj₁)))
    have h0_ker : ∀ ξ₁ ξ₂ : Fin d → ℝ,
        polygonSymplecticForm P₀ p₀ (T ξ₁).1 (T ξ₂).1 = 0 := by
      intro ξ₁ ξ₂
      have hm : (T ξ₁).1 ∈ LinearMap.ker (polygonSymplecticForm P₀ p₀) := by
        rw [ker_polygonSymplecticForm_eq_so3Orbit]; exact hK₀ ξ₁
      exact congrArg (fun f ↦ f (T ξ₂).1) hm
    rcases hc2 with hK₂ | hns2
    · have hiso₁ : ∀ a ∈ LinearMap.range proj₁, ∀ b ∈ LinearMap.range proj₁, ω₁ a b = 0 := by
        rintro _ ⟨ξ₁, rfl⟩ _ ⟨ξ₂, rfl⟩
        have hm2 : (T ξ₁).2.2 ∈ LinearMap.ker (polygonSymplecticForm P₂ p₂) := by
          rw [ker_polygonSymplecticForm_eq_so3Orbit]; exact hK₂ ξ₁
        have h2_ker : polygonSymplecticForm P₂ p₂ (T ξ₁).2.2 (T ξ₂).2.2 = 0 :=
          congrArg (fun f ↦ f (T ξ₂).2.2) hm2
        have h1_eq : ω₁ (proj₁ ξ₁) (proj₁ ξ₂) =
            polygonSymplecticForm P₁ p₁ (T ξ₁).2.1 (T ξ₂).2.1 :=
          polygonSymplecticQuotientForm_mk P₁ p₁ (T ξ₁).2.1 (T ξ₂).2.1
        rw [h1_eq]; linarith [hiso ξ₁ ξ₂, h0_ker ξ₁ ξ₂]
      have hle := two_mul_finrank_isotropic_le ω₁ (ker_polygonSymplecticQuotientForm P₁ p₁)
        (LinearMap.range proj₁) hiso₁
      have hq1 : Module.finrank ℝ Q₁ ≤ 2 * P₁.numEdges - 4 :=
        finrank_polygonTangentQuotient_le P₁ p₁
      omega
    · let ω₁₂ := prodForm ω₁ ω₂
      let proj₁₂ : (Fin d → ℝ) →ₗ[ℝ] (Q₁ × Q₂) :=
        { toFun := fun ξ ↦ (proj₁ ξ, Submodule.mkQ K₂ (T ξ).2.2)
          map_add' := fun ξ₁ ξ₂ ↦ by simp [map_add]
          map_smul' := fun r ξ ↦ by simp [map_smul] }
      have hiso₁₂ : ∀ a ∈ LinearMap.range proj₁₂, ∀ b ∈ LinearMap.range proj₁₂,
          ω₁₂ a b = 0 := by
        rintro _ ⟨ξ₁, rfl⟩ _ ⟨ξ₂, rfl⟩
        have h12_eq : ω₁₂ (proj₁₂ ξ₁) (proj₁₂ ξ₂) =
            polygonSymplecticForm P₁ p₁ (T ξ₁).2.1 (T ξ₂).2.1 +
            polygonSymplecticForm P₂ p₂ (T ξ₁).2.2 (T ξ₂).2.2 :=
          congrArg₂ (· + ·) (polygonSymplecticQuotientForm_mk P₁ p₁ _ _)
            (polygonSymplecticQuotientForm_mk P₂ p₂ _ _)
        rw [h12_eq]; linarith [hiso ξ₁ ξ₂, h0_ker ξ₁ ξ₂]
      have hle := two_mul_finrank_isotropic_le ω₁₂
        (ker_prodForm ω₁ ω₂ (ker_polygonSymplecticQuotientForm P₁ p₁)
          (ker_polygonSymplecticQuotientForm P₂ p₂))
        (LinearMap.range proj₁₂) hiso₁₂
      have hdimQ : Module.finrank ℝ (Q₁ × Q₂) ≤
          (2 * P₁.numEdges - 4) + (2 * P₂.numEdges - 6) := by
        rw [Module.finrank_prod,
          finrank_polygonTangentQuotient_eq_of_not_isSingular P₂ p₂ hns2]
        have hq1 : Module.finrank ℝ Q₁ ≤ 2 * P₁.numEdges - 4 :=
          finrank_polygonTangentQuotient_le P₁ p₁
        omega
      have hproj1_eq : LinearMap.range proj₁ =
          Submodule.map (LinearMap.fst ℝ Q₁ Q₂) (LinearMap.range proj₁₂) := by
        rw [← LinearMap.range_comp]; rfl
      have hfin1 : Module.finrank ℝ (LinearMap.range proj₁) ≤
          Module.finrank ℝ (LinearMap.range proj₁₂) := by
        rw [hproj1_eq]; exact Submodule.finrank_map_le _ _
      omega
  have hsingle1 : (∀ ξ : Fin d → ℝ, (T ξ).2.1 ∈ K₁) →
      Module.finrank ℝ (LinearMap.range L.toLinearMap) <
        (2 * P₀.numEdges - 6) + (2 * P₁.numEdges - 6) := by
    intro hK₁
    let g₀ : Q₀ →ₗ[ℝ] (Fin D → ℝ) :=
      Submodule.liftQ K₀
        { toFun := fun t₀ ↦ df₀ (t₀.1, 0)
          map_add' := fun a b ↦ by simpa using map_add df₀ (a.1, 0) (b.1, 0)
          map_smul' := fun r a ↦ by simpa using map_smul df₀ r (a.1, 0) }
        hInv₀
    let proj₀ : (Fin d → ℝ) →ₗ[ℝ] Q₀ :=
      { toFun := fun ξ ↦ Submodule.mkQ K₀ (T ξ).1
        map_add' := fun ξ₁ ξ₂ ↦ by simp [map_add]
        map_smul' := fun r ξ ↦ by simp [map_smul] }
    have hfactor₀ : ∀ ξ : Fin d → ℝ, L ξ = g₀ (proj₀ ξ) := by
      intro ξ
      have h1_zero : df₀ (0, (T ξ).2.1.1) = 0 := hInv₁ (T ξ).2.1 (hK₁ ξ)
      have hsplit : ((T ξ).1.1, (T ξ).2.1.1) = ((T ξ).1.1, 0) + (0, (T ξ).2.1.1) := by
        ext <;> simp
      change L ξ = df₀ ((T ξ).1.1, 0)
      rw [hL ξ, hsplit, map_add, h1_zero, add_zero]
    have hrange_le : LinearMap.range L.toLinearMap ≤
        LinearMap.range (g₀.domRestrict (LinearMap.range proj₀)) := by
      rintro _ ⟨ξ, rfl⟩
      refine ⟨⟨proj₀ ξ, ⟨ξ, rfl⟩⟩, (hfactor₀ ξ).symm⟩
    have hfin_le := (Submodule.finrank_mono hrange_le).trans
      (LinearMap.finrank_range_le (g₀.domRestrict (LinearMap.range proj₀)))
    have h1_ker : ∀ ξ₁ ξ₂ : Fin d → ℝ,
        polygonSymplecticForm P₁ p₁ (T ξ₁).2.1 (T ξ₂).2.1 = 0 := by
      intro ξ₁ ξ₂
      have hm : (T ξ₁).2.1 ∈ LinearMap.ker (polygonSymplecticForm P₁ p₁) := by
        rw [ker_polygonSymplecticForm_eq_so3Orbit]; exact hK₁ ξ₁
      exact congrArg (fun f ↦ f (T ξ₂).2.1) hm
    rcases hc2 with hK₂ | hns2
    · have hiso₀ : ∀ a ∈ LinearMap.range proj₀, ∀ b ∈ LinearMap.range proj₀, ω₀ a b = 0 := by
        rintro _ ⟨ξ₁, rfl⟩ _ ⟨ξ₂, rfl⟩
        have hm2 : (T ξ₁).2.2 ∈ LinearMap.ker (polygonSymplecticForm P₂ p₂) := by
          rw [ker_polygonSymplecticForm_eq_so3Orbit]; exact hK₂ ξ₁
        have h2_ker : polygonSymplecticForm P₂ p₂ (T ξ₁).2.2 (T ξ₂).2.2 = 0 :=
          congrArg (fun f ↦ f (T ξ₂).2.2) hm2
        have h0_eq : ω₀ (proj₀ ξ₁) (proj₀ ξ₂) =
            polygonSymplecticForm P₀ p₀ (T ξ₁).1 (T ξ₂).1 :=
          polygonSymplecticQuotientForm_mk P₀ p₀ (T ξ₁).1 (T ξ₂).1
        rw [h0_eq]; linarith [hiso ξ₁ ξ₂, h1_ker ξ₁ ξ₂]
      have hle := two_mul_finrank_isotropic_le ω₀ (ker_polygonSymplecticQuotientForm P₀ p₀)
        (LinearMap.range proj₀) hiso₀
      have hq0 : Module.finrank ℝ Q₀ ≤ 2 * P₀.numEdges - 4 :=
        finrank_polygonTangentQuotient_le P₀ p₀
      omega
    · let ω₀₂ := prodForm ω₀ ω₂
      let proj₀₂ : (Fin d → ℝ) →ₗ[ℝ] (Q₀ × Q₂) :=
        { toFun := fun ξ ↦ (proj₀ ξ, Submodule.mkQ K₂ (T ξ).2.2)
          map_add' := fun ξ₁ ξ₂ ↦ by simp [map_add]
          map_smul' := fun r ξ ↦ by simp [map_smul] }
      have hiso₀₂ : ∀ a ∈ LinearMap.range proj₀₂, ∀ b ∈ LinearMap.range proj₀₂,
          ω₀₂ a b = 0 := by
        rintro _ ⟨ξ₁, rfl⟩ _ ⟨ξ₂, rfl⟩
        have h02_eq : ω₀₂ (proj₀₂ ξ₁) (proj₀₂ ξ₂) =
            polygonSymplecticForm P₀ p₀ (T ξ₁).1 (T ξ₂).1 +
            polygonSymplecticForm P₂ p₂ (T ξ₁).2.2 (T ξ₂).2.2 :=
          congrArg₂ (· + ·) (polygonSymplecticQuotientForm_mk P₀ p₀ _ _)
            (polygonSymplecticQuotientForm_mk P₂ p₂ _ _)
        rw [h02_eq]; linarith [hiso ξ₁ ξ₂, h1_ker ξ₁ ξ₂]
      have hle := two_mul_finrank_isotropic_le ω₀₂
        (ker_prodForm ω₀ ω₂ (ker_polygonSymplecticQuotientForm P₀ p₀)
          (ker_polygonSymplecticQuotientForm P₂ p₂))
        (LinearMap.range proj₀₂) hiso₀₂
      have hdimQ : Module.finrank ℝ (Q₀ × Q₂) ≤
          (2 * P₀.numEdges - 4) + (2 * P₂.numEdges - 6) := by
        rw [Module.finrank_prod,
          finrank_polygonTangentQuotient_eq_of_not_isSingular P₂ p₂ hns2]
        have hq0 : Module.finrank ℝ Q₀ ≤ 2 * P₀.numEdges - 4 :=
          finrank_polygonTangentQuotient_le P₀ p₀
        omega
      have hproj0_eq : LinearMap.range proj₀ =
          Submodule.map (LinearMap.fst ℝ Q₀ Q₂) (LinearMap.range proj₀₂) := by
        rw [← LinearMap.range_comp]; rfl
      have hfin0 : Module.finrank ℝ (LinearMap.range proj₀) ≤
          Module.finrank ℝ (LinearMap.range proj₀₂) := by
        rw [hproj0_eq]; exact Submodule.finrank_map_le _ _
      omega
  rcases hc0 with hK₀ | hns0
  · exact hsingle0 hK₀
  · rcases hc1 with hK₁ | hns1
    · exact hsingle1 hK₁
    · let g₀₁ : (Q₀ × Q₁) →ₗ[ℝ] (Fin D → ℝ) :=
        (Submodule.liftQ K₀
          { toFun := fun t₀ ↦ df₀ (t₀.1, 0)
            map_add' := fun a b ↦ by simpa using map_add df₀ (a.1, 0) (b.1, 0)
            map_smul' := fun r a ↦ by simpa using map_smul df₀ r (a.1, 0) }
          hInv₀).coprod
        (Submodule.liftQ K₁
          { toFun := fun t₁ ↦ df₀ (0, t₁.1)
            map_add' := fun a b ↦ by simpa using map_add df₀ (0, a.1) (0, b.1)
            map_smul' := fun r a ↦ by simpa using map_smul df₀ r (0, a.1) }
          hInv₁)
      let proj₀₁ : (Fin d → ℝ) →ₗ[ℝ] (Q₀ × Q₁) :=
        { toFun := fun ξ ↦ (Submodule.mkQ K₀ (T ξ).1, Submodule.mkQ K₁ (T ξ).2.1)
          map_add' := fun ξ₁ ξ₂ ↦ by simp [map_add]
          map_smul' := fun r ξ ↦ by simp [map_smul] }
      have hfactor₀₁ : ∀ ξ : Fin d → ℝ, L ξ = g₀₁ (proj₀₁ ξ) := by
        intro ξ
        have hsplit : ((T ξ).1.1, (T ξ).2.1.1) = ((T ξ).1.1, 0) + (0, (T ξ).2.1.1) := by
          ext <;> simp
        change L ξ = df₀ ((T ξ).1.1, 0) + df₀ (0, (T ξ).2.1.1)
        rw [hL ξ, hsplit, map_add]
      let ω₀₁ := prodForm ω₀ ω₁
      have hω₀₁_inj : LinearMap.ker ω₀₁ = ⊥ :=
        ker_prodForm ω₀ ω₁ (ker_polygonSymplecticQuotientForm P₀ p₀)
          (ker_polygonSymplecticQuotientForm P₁ p₁)
      rcases hc2 with hK₂ | hns2
      · have hiso₀₁ : ∀ a ∈ LinearMap.range proj₀₁, ∀ b ∈ LinearMap.range proj₀₁,
            ω₀₁ a b = 0 := by
          rintro _ ⟨ξ₁, rfl⟩ _ ⟨ξ₂, rfl⟩
          have h2_mem : (T ξ₁).2.2 ∈ LinearMap.ker (polygonSymplecticForm P₂ p₂) := by
            rw [ker_polygonSymplecticForm_eq_so3Orbit]; exact hK₂ ξ₁
          have h2_zero : polygonSymplecticForm P₂ p₂ (T ξ₁).2.2 (T ξ₂).2.2 = 0 :=
            congrArg (fun f ↦ f (T ξ₂).2.2) h2_mem
          have h01 : ω₀₁ (proj₀₁ ξ₁) (proj₀₁ ξ₂) =
              polygonSymplecticForm P₀ p₀ (T ξ₁).1 (T ξ₂).1 +
              polygonSymplecticForm P₁ p₁ (T ξ₁).2.1 (T ξ₂).2.1 :=
            congrArg₂ (· + ·) (polygonSymplecticQuotientForm_mk P₀ p₀ _ _)
              (polygonSymplecticQuotientForm_mk P₁ p₁ _ _)
          rw [h01]
          linarith [hiso ξ₁ ξ₂]
        have hle := two_mul_finrank_isotropic_le ω₀₁ hω₀₁_inj (LinearMap.range proj₀₁) hiso₀₁
        have hdimQ : Module.finrank ℝ (Q₀ × Q₁) =
            (2 * P₀.numEdges - 6) + (2 * P₁.numEdges - 6) := by
          rw [Module.finrank_prod,
            finrank_polygonTangentQuotient_eq_of_not_isSingular P₀ p₀ hns0,
            finrank_polygonTangentQuotient_eq_of_not_isSingular P₁ p₁ hns1]
        rw [hdimQ] at hle
        have hrange_le : LinearMap.range L.toLinearMap ≤
            LinearMap.range (g₀₁.domRestrict (LinearMap.range proj₀₁)) := by
          rintro _ ⟨ξ, rfl⟩
          change L ξ ∈ _
          rw [hfactor₀₁ ξ]
          exact ⟨⟨proj₀₁ ξ, ⟨ξ, rfl⟩⟩, rfl⟩
        have hfin_le := (Submodule.finrank_mono hrange_le).trans
          (LinearMap.finrank_range_le (g₀₁.domRestrict (LinearMap.range proj₀₁)))
        omega
      · let ω₀₁₂ := prodForm ω₀₁ ω₂
        have hω₀₁₂_inj : LinearMap.ker ω₀₁₂ = ⊥ :=
          ker_prodForm ω₀₁ ω₂ hω₀₁_inj (ker_polygonSymplecticQuotientForm P₂ p₂)
        let proj₀₁₂ : (Fin d → ℝ) →ₗ[ℝ] ((Q₀ × Q₁) × Q₂) :=
          { toFun := fun ξ ↦ (proj₀₁ ξ, Submodule.mkQ K₂ (T ξ).2.2)
            map_add' := fun ξ₁ ξ₂ ↦ by simp [map_add]
            map_smul' := fun r ξ ↦ by simp [map_smul] }
        have hiso₀₁₂ : ∀ a ∈ LinearMap.range proj₀₁₂, ∀ b ∈ LinearMap.range proj₀₁₂,
            ω₀₁₂ a b = 0 := by
          rintro _ ⟨ξ₁, rfl⟩ _ ⟨ξ₂, rfl⟩
          have h012 : ω₀₁₂ (proj₀₁₂ ξ₁) (proj₀₁₂ ξ₂) =
              polygonSymplecticForm P₀ p₀ (T ξ₁).1 (T ξ₂).1 +
              polygonSymplecticForm P₁ p₁ (T ξ₁).2.1 (T ξ₂).2.1 +
              polygonSymplecticForm P₂ p₂ (T ξ₁).2.2 (T ξ₂).2.2 :=
            congrArg₂ (· + ·)
              (congrArg₂ (· + ·) (polygonSymplecticQuotientForm_mk P₀ p₀ _ _)
                (polygonSymplecticQuotientForm_mk P₁ p₁ _ _))
              (polygonSymplecticQuotientForm_mk P₂ p₂ _ _)
          rw [h012]
          exact hiso ξ₁ ξ₂
        have hle := two_mul_finrank_isotropic_le ω₀₁₂ hω₀₁₂_inj (LinearMap.range proj₀₁₂) hiso₀₁₂
        have hdimQ : Module.finrank ℝ ((Q₀ × Q₁) × Q₂) =
            (2 * P₀.numEdges - 6) + (2 * P₁.numEdges - 6) + (2 * P₂.numEdges - 6) := by
          rw [Module.finrank_prod, Module.finrank_prod,
            finrank_polygonTangentQuotient_eq_of_not_isSingular P₀ p₀ hns0,
            finrank_polygonTangentQuotient_eq_of_not_isSingular P₁ p₁ hns1,
            finrank_polygonTangentQuotient_eq_of_not_isSingular P₂ p₂ hns2]
        rw [hdimQ] at hle
        let g_all : ((Q₀ × Q₁) × Q₂) →ₗ[ℝ] (Fin D → ℝ) := g₀₁.comp (LinearMap.fst ℝ (Q₀ × Q₁) Q₂)
        have hrange_le : LinearMap.range L.toLinearMap ≤
            LinearMap.range (g_all.domRestrict (LinearMap.range proj₀₁₂)) := by
          rintro _ ⟨ξ, rfl⟩
          refine ⟨⟨proj₀₁₂ ξ, ⟨ξ, rfl⟩⟩, ?_⟩
          exact (hfactor₀₁ ξ).symm
        have hfin_le := (Submodule.finrank_mono hrange_le).trans
          (LinearMap.finrank_range_le (g_all.domRestrict (LinearMap.range proj₀₁₂)))
        have h2_bound : 2 * P₂.numEdges - 6 < (2 * P₀.numEdges - 6) + (2 * P₁.numEdges - 6) := by
          omega
        linarith

private noncomputable def bdryProjCLM (S : SamplePolyhedron 3) :
    (Fin (S.surface.numVerts * 3) → ℝ) →L[ℝ]
      (Fin (S.bdryPolygon 0).numEdges → E3) × (Fin (S.bdryPolygon 1).numEdges → E3) :=
  let Lvert : (Fin (S.surface.numVerts * 3) → ℝ) →ₗ[ℝ] (Fin S.surface.numVerts → E3) :=
    { toFun := coordToVert S
      map_add' := fun x₁ x₂ ↦ by ext w c; fin_cases c <;> simp [coordToVert]
      map_smul' := fun r x ↦ by ext w c; fin_cases c <;> simp [coordToVert] }
  let Lcob : (Fin S.surface.numVerts → E3) →ₗ[ℝ] (Fin S.surface.numEdges → E3) :=
    { toFun := coboundaryVec S
      map_add' := fun v₁ v₂ ↦ by ext e; simp [coboundaryVec]; abel
      map_smul' := fun r v ↦ by ext e; simp [coboundaryVec, smul_sub] }
  let Lbdry₀ : (Fin S.surface.numEdges → E3) →ₗ[ℝ] (Fin (S.bdryPolygon 0).numEdges → E3) :=
    { toFun := fun s j ↦ s ((S.surface.bdry 0)[j])
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Lbdry₁ : (Fin S.surface.numEdges → E3) →ₗ[ℝ] (Fin (S.bdryPolygon 1).numEdges → E3) :=
    { toFun := fun s j ↦ s ((S.surface.bdry 1)[j])
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ((Lbdry₀.comp (Lcob.comp Lvert)).prod (Lbdry₁.comp (Lcob.comp Lvert))).toContinuousLinearMap

private noncomputable def coboundaryTangentLin {d : ℕ} (S : SamplePolyhedron 3)
    (q : PolyhedronScheme S) (df : (Fin d → ℝ) →L[ℝ] (Fin (S.surface.numVerts * 3) → ℝ))
    (htan : ∀ ξ : Fin d → ℝ,
      coboundaryVec S (coordToVert S (df ξ)) ∈ PolyhedronTangentSpace S q) :
    (Fin d → ℝ) →ₗ[ℝ] PolyhedronTangentSpace S q where
  toFun ξ := ⟨coboundaryVec S (coordToVert S (df ξ)), htan ξ⟩
  map_add' ξ₁ ξ₂ := Subtype.ext (funext fun e ↦ by
    ext c; fin_cases c <;> simp [map_add, coboundaryVec, coordToVert] <;> ring)
  map_smul' r ξ := Subtype.ext (funext fun e ↦ by
    ext c; fin_cases c <;> simp [map_smul, coboundaryVec, coordToVert] <;> ring)

private noncomputable def bdryComponentsLin {d : ℕ} (S : SamplePolyhedron 3)
    (q : PolyhedronScheme S) (sLin : (Fin d → ℝ) →ₗ[ℝ] PolyhedronTangentSpace S q) :
    (Fin d → ℝ) →ₗ[ℝ]
      PolygonTangentSpace (S.bdryPolygon 0) (polyhedronBoundaryMap S q 0) ×
      PolygonTangentSpace (S.bdryPolygon 1) (polyhedronBoundaryMap S q 1) ×
      PolygonTangentSpace (S.bdryPolygon 2) (polyhedronBoundaryMap S q 2) where
  toFun ξ :=
    let ds := polyhedronBoundaryDeriv S q (sLin ξ)
    (⟨ds.1 0, ds.2 0⟩, ⟨ds.1 1, ds.2 1⟩, ⟨ds.1 2, ds.2 2⟩)
  map_add' ξ₁ ξ₂ := Prod.ext
    (Subtype.ext (funext fun i ↦ by rw [map_add]; rfl))
    (Prod.ext
      (Subtype.ext (funext fun i ↦ by rw [map_add]; rfl))
      (Subtype.ext (funext fun i ↦ by rw [map_add]; rfl)))
  map_smul' r ξ := Prod.ext
    (Subtype.ext (funext fun i ↦ by rw [map_smul]; rfl))
    (Prod.ext
      (Subtype.ext (funext fun i ↦ by rw [map_smul]; rfl))
      (Subtype.ext (funext fun i ↦ by rw [map_smul]; rfl)))

private theorem not_surjective_fderiv_chart (S : SamplePolyhedron 3)
    (hlen : ∀ i : Fin 3, 4 ≤ (S.bdryPolygon i).numEdges)
    (hdim : (S.bdryPolygon 2).numEdges + 3 <
      (S.bdryPolygon 0).numEdges + (S.bdryPolygon 1).numEdges)
    {D d : ℕ} (hD : D = (2 * (S.bdryPolygon 0).numEdges - 6) +
      (2 * (S.bdryPolygon 1).numEdges - 6))
    (F_amb : (Fin (S.bdryPolygon 0).numEdges → E3) ×
      (Fin (S.bdryPolygon 1).numEdges → E3) → (Fin D → ℝ))
    (hF : ContDiff ℝ ⊤ F_amb)
    (hInv : ∀ (g₀ g₁ : SO3) (p₀ : PolygonScheme (S.bdryPolygon 0))
      (p₁ : PolygonScheme (S.bdryPolygon 1)),
      F_amb ((g₀ • p₀).1, (g₁ • p₁).1) = F_amb (p₀.1, p₁.1))
    (E : Set (Fin (S.surface.numVerts * 3) → ℝ)) (hEV : E ⊆ VertexScheme S)
    (Uchart : Set (Fin d → ℝ)) (hUchart : IsOpen Uchart)
    (ψ : (Fin d → ℝ) → (Fin (S.surface.numVerts * 3) → ℝ))
    (hψ_mem : ∀ u ∈ Uchart, ψ u ∈ E)
    (hψ_smooth : ∀ u ∈ Uchart, ContDiffAt ℝ ⊤ ψ u)
    (hsing_const : ∀ i : Fin 3,
      (∀ (x : Fin (S.surface.numVerts * 3) → ℝ) (hx : x ∈ E),
        IsSingularPolygonPoint (S.bdryPolygon i)
          (polyhedronBoundaryMap S (polyhedronOfVertexScheme S (hEV hx)) i)) ∨
      (∀ (x : Fin (S.surface.numVerts * 3) → ℝ) (hx : x ∈ E),
        ¬ IsSingularPolygonPoint (S.bdryPolygon i)
          (polyhedronBoundaryMap S (polyhedronOfVertexScheme S (hEV hx)) i)))
    (hcol_const : ∀ (i : Fin 3),
      (∀ (x : Fin (S.surface.numVerts * 3) → ℝ) (hx : x ∈ E),
        IsSingularPolygonPoint (S.bdryPolygon i)
          (polyhedronBoundaryMap S (polyhedronOfVertexScheme S (hEV hx)) i)) →
      ∃ c : Fin (S.bdryPolygon i).numEdges → ℝ,
        ∀ (x : Fin (S.surface.numVerts * 3) → ℝ) (hx : x ∈ E) (j : Fin (S.bdryPolygon i).numEdges),
          (polyhedronBoundaryMap S (polyhedronOfVertexScheme S (hEV hx)) i).1 j =
          c j • (polyhedronBoundaryMap S (polyhedronOfVertexScheme S (hEV hx)) i).1
            ⟨0, (S.bdryPolygon i).numEdges_pos⟩)
    (u : Fin d → ℝ) (hu : u ∈ Uchart) :
    ¬ Function.Surjective (fderiv ℝ ((F_amb ∘ bdryProjCLM S) ∘ ψ) u) := by
  let Nv := S.surface.numVerts * 3
  let Φ : (Fin Nv → ℝ) → (Fin D → ℝ) := F_amb ∘ bdryProjCLM S
  let cLproj := bdryProjCLM S
  have hψu_mem : ψ u ∈ E := hψ_mem u hu
  let q : PolyhedronScheme S := polyhedronOfVertexScheme S (hEV hψu_mem)
  let p := polyhedronBoundaryMap S q
  have hψ_diff : HasFDerivAt ψ (fderiv ℝ ψ u) u :=
    ((hψ_smooth u hu).differentiableAt (by simp)).hasFDerivAt
  have hF_diff : HasFDerivAt F_amb (fderiv ℝ F_amb (cLproj (ψ u))) (cLproj (ψ u)) :=
    (hF.differentiable (by simp) _).hasFDerivAt
  have hfderiv_eq : fderiv ℝ (Φ ∘ ψ) u =
      (fderiv ℝ F_amb (cLproj (ψ u))).comp (cLproj.comp (fderiv ℝ ψ u)) :=
    (hF_diff.comp u (cLproj.hasFDerivAt.comp u hψ_diff)).fderiv
  let Lcob : (Fin Nv → ℝ) →ₗ[ℝ] (Fin S.surface.numEdges → E3) :=
    { toFun := fun z ↦ coboundaryVec S (coordToVert S z)
      map_add' := fun x₁ x₂ ↦ by
        ext e c; fin_cases c <;> simp [coboundaryVec, coordToVert] <;> ring
      map_smul' := fun r x ↦ by
        ext e c; fin_cases c <;> simp [coboundaryVec, coordToVert] <;> ring }
  have htan : ∀ ξ : Fin d → ℝ,
      coboundaryVec S (coordToVert S (fderiv ℝ ψ u ξ)) ∈ PolyhedronTangentSpace S q := by
    intro ξ
    rw [mem_polyhedronTangentSpace_iff_exists_vertexMap]
    refine ⟨fun e ↦ ?_, ⟨coordToVert S (fderiv ℝ ψ u ξ), fun _ ↦ rfl⟩⟩
    let L_e : (Fin Nv → ℝ) →L[ℝ] E3 := ((LinearMap.proj e).comp Lcob).toContinuousLinearMap
    have hLe_diff : HasFDerivAt (fun w ↦ coboundaryVec S (coordToVert S (ψ w)) e)
        (L_e.comp (fderiv ℝ ψ u)) u :=
      L_e.hasFDerivAt.comp u hψ_diff
    have hinner_diff := hLe_diff.inner ℝ hLe_diff
    have hconst_fn : (fun w ↦ ⟪coboundaryVec S (coordToVert S (ψ w)) e,
        coboundaryVec S (coordToVert S (ψ w)) e⟫_ℝ) =ᶠ[𝓝 u] fun _ ↦ S.len e ^ 2 := by
      filter_upwards [hUchart.mem_nhds hu] with w hw
      exact hEV (hψ_mem w hw) e
    have hzero_deriv := (hinner_diff.congr_of_eventuallyEq hconst_fn.symm).unique
      (hasFDerivAt_const (S.len e ^ 2) u)
    have hξ := DFunLike.congr_fun hzero_deriv ξ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply] at hξ
    have hLe_ξ : L_e (fderiv ℝ ψ u ξ) = coboundaryVec S (coordToVert S (fderiv ℝ ψ u ξ)) e := rfl
    have hq_e : coboundaryVec S (coordToVert S (ψ u)) e = q.1 e := rfl
    rw [hLe_ξ, hq_e, real_inner_comm] at hξ
    linarith
  have hsing_tan : ∀ (i : Fin 3),
      (∀ (x : Fin Nv → ℝ) (hx : x ∈ E), IsSingularPolygonPoint (S.bdryPolygon i)
        (polyhedronBoundaryMap S (polyhedronOfVertexScheme S (hEV hx)) i)) →
      ∀ ξ : Fin d → ℝ,
        (⟨fun j ↦ coboundaryVec S (coordToVert S (fderiv ℝ ψ u ξ)) ((S.surface.bdry i)[j]),
          ((polyhedronBoundaryDeriv S q
            ⟨coboundaryVec S (coordToVert S (fderiv ℝ ψ u ξ)), htan ξ⟩).2 i)⟩ :
          PolygonTangentSpace (S.bdryPolygon i) (p i)) ∈
          so3OrbitTangentSpace (S.bdryPolygon i) (p i) := by
    intro i hsing_all ξ
    obtain ⟨ci, hci⟩ := hcol_const i hsing_all
    let j₀ : Fin (S.bdryPolygon i).numEdges := ⟨0, (S.bdryPolygon i).numEdges_pos⟩
    refine tangent_mem_so3Orbit_of_const_smul (S.bdryPolygon i) (p i) ci
      (hci (ψ u) hψu_mem) _ fun j ↦ ?_
    let L_ij : (Fin Nv → ℝ) →L[ℝ] E3 :=
      ((LinearMap.proj ((S.surface.bdry i)[j])).comp Lcob).toContinuousLinearMap
    let L_i0 : (Fin Nv → ℝ) →L[ℝ] E3 :=
      ((LinearMap.proj ((S.surface.bdry i)[j₀])).comp Lcob).toContinuousLinearMap
    have h1 : HasFDerivAt (fun w ↦ coboundaryVec S (coordToVert S (ψ w)) ((S.surface.bdry i)[j]))
        (L_ij.comp (fderiv ℝ ψ u)) u := L_ij.hasFDerivAt.comp u hψ_diff
    have h2 : HasFDerivAt
        (fun w ↦ ci j • coboundaryVec S (coordToVert S (ψ w)) ((S.surface.bdry i)[j₀]))
        ((ci j) • (L_i0.comp (fderiv ℝ ψ u))) u :=
      (L_i0.hasFDerivAt.comp u hψ_diff).const_smul (ci j)
    have heq_fn : (fun w ↦ coboundaryVec S (coordToVert S (ψ w)) ((S.surface.bdry i)[j])) =ᶠ[𝓝 u]
        (fun w ↦ ci j • coboundaryVec S (coordToVert S (ψ w)) ((S.surface.bdry i)[j₀])) := by
      filter_upwards [hUchart.mem_nhds hu] with w hw
      exact hci (ψ w) (hψ_mem w hw) j
    have hd_eq := (h1.congr_of_eventuallyEq heq_fn.symm).unique h2
    exact DFunLike.congr_fun hd_eq ξ
  let sLin := coboundaryTangentLin S q (fderiv ℝ ψ u) htan
  let T := bdryComponentsLin S q sLin
  have hrank_lt : Module.finrank ℝ (LinearMap.range (fderiv ℝ (Φ ∘ ψ) u).toLinearMap) < D := by
    refine rank_lt_of_isotropic_tangent hD (hlen 0) (hlen 1) (hlen 2) hdim
      (p 0) (p 1) (p 2) (fderiv ℝ F_amb (cLproj (ψ u)))
      (fun k₀ hk₀ ↦ fderiv_eq_zero_of_so3Invariant hF hInv (p 0) (p 1) hk₀
        (Submodule.zero_mem _))
      (fun k₁ hk₁ ↦ fderiv_eq_zero_of_so3Invariant hF hInv (p 0) (p 1)
        (Submodule.zero_mem _) hk₁)
      (fderiv ℝ (Φ ∘ ψ) u) T
      (fun ξ ↦ by rw [hfderiv_eq]; rfl)
      (fun ξ₁ ξ₂ ↦ by
        have hsum := polyhedronBoundaryDeriv_isotropic S q (sLin ξ₁) (sLin ξ₂)
        rw [multiPolygonSymplecticForm_apply, Fin.sum_univ_three] at hsum
        exact hsum)
      ?_ ?_ ?_
    · rcases hsing_const 0 with hs | hns
      · exact Or.inl (hsing_tan 0 hs)
      · exact Or.inr (hns (ψ u) hψu_mem)
    · rcases hsing_const 1 with hs | hns
      · exact Or.inl (hsing_tan 1 hs)
      · exact Or.inr (hns (ψ u) hψu_mem)
    · rcases hsing_const 2 with hs | hns
      · exact Or.inl (hsing_tan 2 hs)
      · exact Or.inr (hns (ψ u) hψu_mem)
  intro hsurj
  have htop : LinearMap.range (fderiv ℝ (Φ ∘ ψ) u).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hrank_lt
  exact lt_irrefl _ hrank_lt

private theorem chart_null_of_analyticChart (S : SamplePolyhedron 3)
    (hlen : ∀ i : Fin 3, 4 ≤ (S.bdryPolygon i).numEdges)
    (hdim : (S.bdryPolygon 2).numEdges + 3 <
      (S.bdryPolygon 0).numEdges + (S.bdryPolygon 1).numEdges)
    {D : ℕ} (hD : D = (2 * (S.bdryPolygon 0).numEdges - 6) +
      (2 * (S.bdryPolygon 1).numEdges - 6))
    (F_amb : (Fin (S.bdryPolygon 0).numEdges → E3) ×
      (Fin (S.bdryPolygon 1).numEdges → E3) → (Fin D → ℝ))
    (hF : ContDiff ℝ ⊤ F_amb)
    (hInv : ∀ (g₀ g₁ : SO3) (p₀ : PolygonScheme (S.bdryPolygon 0))
      (p₁ : PolygonScheme (S.bdryPolygon 1)),
      F_amb ((g₀ • p₀).1, (g₁ • p₁).1) = F_amb (p₀.1, p₁.1))
    (E : Set (Fin (S.surface.numVerts * 3) → ℝ)) (hEV : E ⊆ VertexScheme S)
    (hSign : ∀ f ∈ cadPolys S, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x f) E)
    {d : ℕ} (hEd : TauCeti.IsAnalyticSubmanifold d E)
    (x₀ : Fin (S.surface.numVerts * 3) → ℝ) (hx₀ : x₀ ∈ E) :
    ∃ U : Set (Fin (S.surface.numVerts * 3) → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ MeasureTheory.volume ((F_amb ∘ bdryProjCLM S) '' (E ∩ U)) = 0 := by
  let Nv := S.surface.numVerts * 3
  let Φ : (Fin Nv → ℝ) → (Fin D → ℝ) := F_amb ∘ bdryProjCLM S
  obtain ⟨ec, hx₀_ec, hec⟩ := hEd.exists_isAnalyticChart x₀ hx₀
  refine ⟨ec.source, ec.open_source, hx₀_ec, ?_⟩
  let Uchart : Set (Fin d → ℝ) := TauCeti.firstCoords ℝ d Nv ⁻¹' ec.target
  have hUchart : IsOpen Uchart :=
    ec.open_target.preimage (TauCeti.firstCoords ℝ d Nv).continuous
  let ψ : (Fin d → ℝ) → (Fin Nv → ℝ) := fun u ↦ ec.symm (TauCeti.firstCoords ℝ d Nv u)
  have hE_sub_img : E ∩ ec.source ⊆ ψ '' Uchart := by
    intro x ⟨hxE, hxSrc⟩
    refine ⟨TauCeti.firstCoords ℝ Nv d (ec x), ?_, ?_⟩
    · change TauCeti.firstCoords ℝ d Nv (TauCeti.firstCoords ℝ Nv d (ec x)) ∈ ec.target
      rw [hec.firstCoords_firstCoords_apply hxSrc hxE]
      exact ec.map_source hxSrc
    · exact hec.symm_firstCoords_firstCoords_apply hxSrc hxE
  have hψ_mem : ∀ u ∈ Uchart, ψ u ∈ E := by
    intro u hu
    have hsrc : ψ u ∈ ec.source := ec.map_target hu
    refine (hec.mem_iff hsrc).2 fun i hi ↦ ?_
    dsimp only [ψ]
    rw [ec.right_inv hu]
    exact TauCeti.firstCoords_apply_of_le u hi
  have hsing_const : ∀ i : Fin 3,
      (∀ (x : Fin Nv → ℝ) (hx : x ∈ E), IsSingularPolygonPoint (S.bdryPolygon i)
        (polyhedronBoundaryMap S (polyhedronOfVertexScheme S (hEV hx)) i)) ∨
      (∀ (x : Fin Nv → ℝ) (hx : x ∈ E), ¬ IsSingularPolygonPoint (S.bdryPolygon i)
        (polyhedronBoundaryMap S (polyhedronOfVertexScheme S (hEV hx)) i)) := by
    intro i
    by_cases hex : ∃ (x₁ : Fin Nv → ℝ) (hx₁ : x₁ ∈ E), IsSingularPolygonPoint (S.bdryPolygon i)
        (polyhedronBoundaryMap S (polyhedronOfVertexScheme S (hEV hx₁)) i)
    · left
      rcases hex with ⟨x₁, hx₁E, hsing₁⟩
      intro x hxE j₁ j₂
      ext c
      have h1 : (cross3 (coboundaryVec S (coordToVert S x₁) ((S.surface.bdry i)[j₁]))
          (coboundaryVec S (coordToVert S x₁) ((S.surface.bdry i)[j₂]))).ofLp c = 0 :=
        congrArg (fun v : E3 ↦ v.ofLp c) (hsing₁ j₁ j₂)
      have hmem : polyEdgeCross S ((S.surface.bdry i)[j₁]) ((S.surface.bdry i)[j₂]) c ∈
          cadPolys S := by simp [cadPolys]
      have hsi := TauCeti.signInvariant_def.mp (hSign _ hmem) x hxE x₁ hx₁E
      rw [eval_polyEdgeCross, eval_polyEdgeCross] at hsi
      change SignType.sign ((cross3 (coboundaryVec S (coordToVert S x) ((S.surface.bdry i)[j₁]))
          (coboundaryVec S (coordToVert S x) ((S.surface.bdry i)[j₂]))).ofLp c) =
        SignType.sign ((cross3 (coboundaryVec S (coordToVert S x₁) ((S.surface.bdry i)[j₁]))
          (coboundaryVec S (coordToVert S x₁) ((S.surface.bdry i)[j₂]))).ofLp c) at hsi
      rw [h1, sign_zero, sign_eq_zero_iff] at hsi
      exact hsi
    · right
      push Not at hex
      exact hex
  have hcol_const : ∀ (i : Fin 3),
      (∀ (x : Fin Nv → ℝ) (hx : x ∈ E), IsSingularPolygonPoint (S.bdryPolygon i)
        (polyhedronBoundaryMap S (polyhedronOfVertexScheme S (hEV hx)) i)) →
      ∃ c : Fin (S.bdryPolygon i).numEdges → ℝ, ∀ (x : Fin Nv → ℝ) (hx : x ∈ E),
        ∀ j : Fin (S.bdryPolygon i).numEdges,
          (polyhedronBoundaryMap S (polyhedronOfVertexScheme S (hEV hx)) i).1 j =
          c j • (polyhedronBoundaryMap S (polyhedronOfVertexScheme S (hEV hx)) i).1
            ⟨0, (S.bdryPolygon i).numEdges_pos⟩ := by
    intro i hsing_all
    let j₀ : Fin (S.bdryPolygon i).numEdges := ⟨0, (S.bdryPolygon i).numEdges_pos⟩
    have hl₀ : (S.bdryPolygon i).len j₀ ^ 2 ≠ 0 :=
      pow_ne_zero 2 ((S.bdryPolygon i).len_pos j₀).ne'
    obtain ⟨c₀, hc₀⟩ := col_of_isSingularPolygonPoint (S.bdryPolygon i) _ (hsing_all x₀ hx₀)
    refine ⟨fun j ↦ c₀ j, fun x hxE j ↦ ?_⟩
    obtain ⟨cx, hcx⟩ := col_of_isSingularPolygonPoint (S.bdryPolygon i) _ (hsing_all x hxE)
    have hcx_j := hcx j
    have hc₀_j := hc₀ j
    have hmem : polyEdgeInner S ((S.surface.bdry i)[j]) ((S.surface.bdry i)[j₀]) ∈ cadPolys S := by
      simp [cadPolys]
    have hsi := TauCeti.signInvariant_def.mp (hSign _ hmem) x hxE x₀ hx₀
    rw [eval_polyEdgeInner, eval_polyEdgeInner] at hsi
    let px := polyhedronBoundaryMap S (polyhedronOfVertexScheme S (hEV hxE)) i
    let px₀ := polyhedronBoundaryMap S (polyhedronOfVertexScheme S (hEV hx₀)) i
    have hinx : ⟪coboundaryVec S (coordToVert S x) ((S.surface.bdry i)[j]),
        coboundaryVec S (coordToVert S x) ((S.surface.bdry i)[j₀])⟫_ℝ =
        cx j * (S.bdryPolygon i).len j₀ ^ 2 := by
      change ⟪px.1 j, px.1 j₀⟫_ℝ = _
      rw [hcx_j, inner_smul_left, RCLike.conj_to_real, px.2.1 j₀]
    have hin0 : ⟪coboundaryVec S (coordToVert S x₀) ((S.surface.bdry i)[j]),
        coboundaryVec S (coordToVert S x₀) ((S.surface.bdry i)[j₀])⟫_ℝ =
        c₀ j * (S.bdryPolygon i).len j₀ ^ 2 := by
      change ⟪px₀.1 j, px₀.1 j₀⟫_ℝ = _
      rw [hc₀_j, inner_smul_left, RCLike.conj_to_real, px₀.2.1 j₀]
    have hsq_x : cx j ^ 2 * (S.bdryPolygon i).len j₀ ^ 2 = (S.bdryPolygon i).len j ^ 2 := by
      have h1 := px.2.1 j
      rw [hcx_j, inner_smul_left, inner_smul_right, RCLike.conj_to_real, px.2.1 j₀] at h1
      linarith
    have hsq_0 : c₀ j ^ 2 * (S.bdryPolygon i).len j₀ ^ 2 = (S.bdryPolygon i).len j ^ 2 := by
      have h1 := px₀.2.1 j
      rw [hc₀_j, inner_smul_left, inner_smul_right, RCLike.conj_to_real, px₀.2.1 j₀] at h1
      linarith
    have hc_sq : cx j ^ 2 = c₀ j ^ 2 := mul_right_cancel₀ hl₀ (hsq_x.trans hsq_0.symm)
    have hc_ne : c₀ j ≠ 0 := by
      intro hz
      rw [hz, zero_pow two_ne_zero, zero_mul] at hsq_0
      exact pow_ne_zero 2 ((S.bdryPolygon i).len_pos j).ne' hsq_0.symm
    have hsgn_c : SignType.sign (cx j) = SignType.sign (c₀ j) := by
      have hpos : 0 < (S.bdryPolygon i).len j₀ ^ 2 := sq_pos_of_pos ((S.bdryPolygon i).len_pos j₀)
      have hsi' : SignType.sign (cx j * (S.bdryPolygon i).len j₀ ^ 2) =
          SignType.sign (c₀ j * (S.bdryPolygon i).len j₀ ^ 2) := by
        rw [hinx, hin0] at hsi; exact hsi
      rwa [sign_mul, sign_mul, sign_pos hpos, mul_one, mul_one] at hsi'
    have hc_eq : cx j = c₀ j := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with heq | hneg
      · exact heq
      · exfalso
        rw [hneg] at hsgn_c
        rcases lt_trichotomy (c₀ j) 0 with hlt | heq0 | hgt
        · simp only [sign_neg hlt, sign_pos (neg_pos.mpr hlt)] at hsgn_c; cases hsgn_c
        · exact hc_ne heq0
        · simp only [sign_pos hgt, sign_neg (neg_lt_zero.mpr hgt)] at hsgn_c; cases hsgn_c
    rw [hcx_j, hc_eq]
  have hψ_smooth : ∀ u ∈ Uchart, ContDiffAt ℝ ⊤ ψ u := fun u hu ↦
    (hec.analyticOnNhd_symm _ hu).contDiffAt.comp u
      (TauCeti.firstCoords ℝ d Nv).contDiff.contDiffAt
  have hcomp_smooth : ∀ u ∈ Uchart, ContDiffAt ℝ ⊤ (Φ ∘ ψ) u := fun u hu ↦
    (hF.contDiffAt.comp (ψ u) (bdryProjCLM S).contDiff.contDiffAt).comp u (hψ_smooth u hu)
  have hnot_surj : ∀ u ∈ Uchart, ¬ Function.Surjective (fderiv ℝ (Φ ∘ ψ) u) :=
    not_surjective_fderiv_chart S hlen hdim hD F_amb hF hInv E hEV Uchart hUchart ψ
      hψ_mem hψ_smooth hsing_const hcol_const
  have hcrit_eq : Uchart ∩ {u | ¬ Function.Surjective (fderiv ℝ (Φ ∘ ψ) u)} = Uchart :=
    Set.inter_eq_left.mpr hnot_surj
  have hnull_chart : MeasureTheory.volume ((Φ ∘ ψ) '' Uchart) = 0 := by
    rw [← hcrit_eq]
    exact TauCeti.addHaar_image_criticalPoints_eq_zero MeasureTheory.volume hcomp_smooth le_top
  rw [Set.image_comp] at hnull_chart
  exact MeasureTheory.measure_mono_null (Set.image_mono hE_sub_img) hnull_chart

/-- For any `3`-boundary sample polyhedron `S` whose boundary polygons have at least $4$ edges and
satisfy $n_3 + 3 < n_1 + n_2$ (for example, three unit rhombi), the image of the polyhedron
realization space $\mathbb{E}^S/\mathcal{E}$ in $\mathbb{R}^D$ under any smooth
$\mathrm{SO}(3) \times \mathrm{SO}(3)$-invariant map into the first two boundary moduli spaces
($D = (2n_1 - 6) + (2n_2 - 6)$) has Lebesgue measure zero. -/
theorem lemma_two_one_measure_zero (S : SamplePolyhedron 3)
    (hlen : ∀ i : Fin 3, 4 ≤ (S.bdryPolygon i).numEdges)
    (hdim : (S.bdryPolygon 2).numEdges + 3 <
      (S.bdryPolygon 0).numEdges + (S.bdryPolygon 1).numEdges)
    (F_amb : (Fin (S.bdryPolygon 0).numEdges → E3) ×
      (Fin (S.bdryPolygon 1).numEdges → E3) →
      (Fin ((2 * (S.bdryPolygon 0).numEdges - 6) +
        (2 * (S.bdryPolygon 1).numEdges - 6)) → ℝ))
    (hF : ContDiff ℝ ⊤ F_amb)
    (hInv : ∀ (g₀ g₁ : SO3) (p₀ : PolygonScheme (S.bdryPolygon 0))
      (p₁ : PolygonScheme (S.bdryPolygon 1)),
      F_amb ((g₀ • p₀).1, (g₁ • p₁).1) = F_amb (p₀.1, p₁.1)) :
    MeasureTheory.volume
      ((fun q : PolyhedronScheme S ↦
        F_amb ((polyhedronBoundaryMap S q 0).1, (polyhedronBoundaryMap S q 1).1)) ''
          Set.univ) = 0 := by
  let Nv := S.surface.numVerts * 3
  obtain ⟨𝓒, h𝓒, hSub, -, hSign⟩ := TauCeti.exists_isCAD_lazardValuationReindex_eq (cadPolys S)
  let Φ := F_amb ∘ bdryProjCLM S
  have himg_eq :
      ((fun q : PolyhedronScheme S ↦
        F_amb ((polyhedronBoundaryMap S q 0).1, (polyhedronBoundaryMap S q 1).1)) '' Set.univ) =
      Φ '' VertexScheme S := by
    ext y
    constructor
    · rintro ⟨q, -, rfl⟩
      obtain ⟨v, hv, -⟩ := (polyhedronScheme_iff_exists_vertexMap S q.1).mp q.2
      let x : Fin Nv → ℝ := vertToCoord S v
      have hcv : coordToVert S x = v := by
        ext w c
        fin_cases c <;> simp [coordToVert, vertToCoord, x]
      have hxV : x ∈ VertexScheme S := by
        intro e
        have he : coboundaryVec S (coordToVert S x) e = q.1 e := by
          rw [hcv]
          exact (hv e).symm
        rw [he]
        exact q.2.1 e
      refine ⟨x, hxV, ?_⟩
      change F_amb (bdryProjCLM S x) = _
      have hproj : bdryProjCLM S x =
          ((polyhedronBoundaryMap S q 0).1, (polyhedronBoundaryMap S q 1).1) := by
        refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
        · change coboundaryVec S (coordToVert S x) ((S.surface.bdry 0)[j]) = q.1 _
          rw [hcv]; exact (hv _).symm
        · change coboundaryVec S (coordToVert S x) ((S.surface.bdry 1)[j]) = q.1 _
          rw [hcv]; exact (hv _).symm
      rw [hproj]
    · rintro ⟨x, hxV, rfl⟩
      exact ⟨polyhedronOfVertexScheme S hxV, Set.mem_univ _, rfl⟩
  rw [himg_eq]
  have hsep : ∀ E ∈ 𝓒, E ⊆ VertexScheme S ∨ Disjoint E (VertexScheme S) := by
    intro E hE
    by_cases hall : ∀ e : Fin S.surface.numEdges, ∀ x ∈ E,
        MvPolynomial.eval x (polyEdgeLen S e) = 0
    · left
      intro x hx e
      have h0 := hall e x hx
      rw [eval_polyEdgeLen] at h0
      linarith
    · right
      push Not at hall
      rcases hall with ⟨e, x₀, hx₀E, hne⟩
      rw [Set.disjoint_left]
      intro x hxE hxV
      have hmem : polyEdgeLen S e ∈ cadPolys S := by simp [cadPolys]
      have hsi := TauCeti.signInvariant_def.mp (hSign (polyEdgeLen S e) hmem E hE) x hxE x₀ hx₀E
      have hx0 : MvPolynomial.eval x (polyEdgeLen S e) = 0 := by
        rw [eval_polyEdgeLen]
        linarith [hxV e]
      rw [hx0, sign_zero, eq_comm, sign_eq_zero_iff] at hsi
      exact hne hsi
  have hVS_union : VertexScheme S = ⋃₀ {E ∈ 𝓒 | E ⊆ VertexScheme S} :=
    (h𝓒.sUnion_sep_subset hsep).symm
  rw [hVS_union, Set.image_sUnion, Set.sUnion_image, Set.biUnion_eq_iUnion]
  have hfin : {E ∈ 𝓒 | E ⊆ VertexScheme S}.Finite := h𝓒.finite.subset (Set.sep_subset _ _)
  have : Finite {E ∈ 𝓒 | E ⊆ VertexScheme S} := hfin.to_subtype
  refine MeasureTheory.measure_iUnion_null (ι := {E ∈ 𝓒 | E ⊆ VertexScheme S}) fun E_sub ↦ ?_
  rcases E_sub with ⟨E, hE, hEV⟩
  obtain ⟨d, hEd⟩ := hSub E hE
  have hchart_null : ∀ x₀ ∈ E, ∃ U : Set (Fin Nv → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ MeasureTheory.volume (Φ '' (E ∩ U)) = 0 := fun x₀ hx₀ ↦
    chart_null_of_analyticChart S hlen hdim rfl F_amb hF hInv E hEV
      (fun f hf ↦ hSign f hf E hE) hEd x₀ hx₀
  have hE_nhds : ∀ x : E, Subtype.val ⁻¹' (hchart_null x.1 x.2).choose ∈ 𝓝 x := fun x ↦
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((hchart_null x.1 x.2).choose_spec.1.mem_nhds (hchart_null x.1 x.2).choose_spec.2.1)
  obtain ⟨S_cov, hSc_cov, hScover⟩ := TopologicalSpace.countable_cover_nhds hE_nhds
  have hE_sub : E ⊆ ⋃ x : S_cov, E ∩ (hchart_null x.1.1 x.1.2).choose := by
    intro y hyE
    have hyD : (⟨y, hyE⟩ : E) ∈ (Set.univ : Set E) := Set.mem_univ _
    rw [← hScover] at hyD
    rcases Set.mem_iUnion₂.mp hyD with ⟨x, hxS, hyUx⟩
    exact Set.mem_iUnion.mpr ⟨⟨x, hxS⟩, hyE, hyUx⟩
  have : Countable S_cov := hSc_cov.to_subtype
  refine MeasureTheory.measure_mono_null (Set.image_mono hE_sub) ?_
  rw [Set.image_iUnion]
  exact MeasureTheory.measure_iUnion_null fun x : S_cov ↦
    (hchart_null x.1.1 x.1.2).choose_spec.2.2

/-- Specialization of `lemma_two_one_measure_zero` to a `3`-boundary sample polyhedron whose three
boundary polygons are `rhombusSamplePolygon`, showing that the signed invariant map
$q \mapsto (\langle p^{(1)}_0, p^{(1)}_1 \rangle,
\varepsilon_1 \det(p^{(1)}_0, p^{(1)}_1, p^{(1)}_2),
\langle p^{(2)}_0, p^{(2)}_1 \rangle, \varepsilon_2 \det(p^{(2)}_0, p^{(2)}_1, p^{(2)}_2))$ has
Lebesgue measure zero in $\mathbb{R}^4$. -/
theorem lemma_two_one_rhombus_measure_zero (S : SamplePolyhedron 3)
    (hpoly : ∀ i : Fin 3, S.bdryPolygon i = rhombusSamplePolygon) (ε₀ ε₁ : ℝ) :
    MeasureTheory.volume
      ((fun q : PolyhedronScheme S ↦
        ![⟪(polyhedronBoundaryMap S q 0).1 ⟨0, by rw [hpoly 0]; decide⟩,
            (polyhedronBoundaryMap S q 0).1 ⟨1, by rw [hpoly 0]; decide⟩⟫_ℝ,
          ε₀ * det3 ((polyhedronBoundaryMap S q 0).1 ⟨0, by rw [hpoly 0]; decide⟩)
            ((polyhedronBoundaryMap S q 0).1 ⟨1, by rw [hpoly 0]; decide⟩)
            ((polyhedronBoundaryMap S q 0).1 ⟨2, by rw [hpoly 0]; decide⟩),
          ⟪(polyhedronBoundaryMap S q 1).1 ⟨0, by rw [hpoly 1]; decide⟩,
            (polyhedronBoundaryMap S q 1).1 ⟨1, by rw [hpoly 1]; decide⟩⟫_ℝ,
          ε₁ * det3 ((polyhedronBoundaryMap S q 1).1 ⟨0, by rw [hpoly 1]; decide⟩)
            ((polyhedronBoundaryMap S q 1).1 ⟨1, by rw [hpoly 1]; decide⟩)
            ((polyhedronBoundaryMap S q 1).1 ⟨2, by rw [hpoly 1]; decide⟩)]) ''
          Set.univ) = 0 := by
  have hlen : ∀ i : Fin 3, 4 ≤ (S.bdryPolygon i).numEdges := fun i ↦ by
    rw [hpoly i]; decide
  have hdim : (S.bdryPolygon 2).numEdges + 3 <
      (S.bdryPolygon 0).numEdges + (S.bdryPolygon 1).numEdges := by
    rw [hpoly 0, hpoly 1, hpoly 2]; decide
  have hD : (2 * (S.bdryPolygon 0).numEdges - 6) +
      (2 * (S.bdryPolygon 1).numEdges - 6) = 4 := by
    rw [hpoly 0, hpoly 1]; decide
  let i0₀ : Fin (S.bdryPolygon 0).numEdges := ⟨0, by rw [hpoly 0]; decide⟩
  let i0₁ : Fin (S.bdryPolygon 0).numEdges := ⟨1, by rw [hpoly 0]; decide⟩
  let i0₂ : Fin (S.bdryPolygon 0).numEdges := ⟨2, by rw [hpoly 0]; decide⟩
  let i1₀ : Fin (S.bdryPolygon 1).numEdges := ⟨0, by rw [hpoly 1]; decide⟩
  let i1₁ : Fin (S.bdryPolygon 1).numEdges := ⟨1, by rw [hpoly 1]; decide⟩
  let i1₂ : Fin (S.bdryPolygon 1).numEdges := ⟨2, by rw [hpoly 1]; decide⟩
  let F_amb : (Fin (S.bdryPolygon 0).numEdges → E3) ×
      (Fin (S.bdryPolygon 1).numEdges → E3) →
      (Fin ((2 * (S.bdryPolygon 0).numEdges - 6) +
        (2 * (S.bdryPolygon 1).numEdges - 6)) → ℝ) :=
    fun p idx ↦
      ![⟪p.1 i0₀, p.1 i0₁⟫_ℝ, ε₀ * det3 (p.1 i0₀) (p.1 i0₁) (p.1 i0₂),
        ⟪p.2 i1₀, p.2 i1₁⟫_ℝ, ε₁ * det3 (p.2 i1₀) (p.2 i1₁) (p.2 i1₂)] ⟨idx.1, by omega⟩
  have hF : ContDiff ℝ ⊤ F_amb := by
    rw [contDiff_pi]
    intro idx
    have he0 : ∀ j, ContDiff ℝ ⊤
        (fun p : (Fin (S.bdryPolygon 0).numEdges → E3) ×
          (Fin (S.bdryPolygon 1).numEdges → E3) ↦ p.1 j) := fun j ↦
      (contDiff_apply ℝ (fun _ : Fin (S.bdryPolygon 0).numEdges ↦ E3) j).comp contDiff_fst
    have he1 : ∀ j, ContDiff ℝ ⊤
        (fun p : (Fin (S.bdryPolygon 0).numEdges → E3) ×
          (Fin (S.bdryPolygon 1).numEdges → E3) ↦ p.2 j) := fun j ↦
      (contDiff_apply ℝ (fun _ : Fin (S.bdryPolygon 1).numEdges ↦ E3) j).comp contDiff_snd
    have hdet_smooth : ∀ (f g h :
        (Fin (S.bdryPolygon 0).numEdges → E3) × (Fin (S.bdryPolygon 1).numEdges → E3) → E3),
        ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ g → ContDiff ℝ ⊤ h →
        ContDiff ℝ ⊤ (fun p ↦ det3 (f p) (g p) (h p)) := by
      intro f g h hf hg hh
      have hc : ∀ (u : (Fin (S.bdryPolygon 0).numEdges → E3) ×
          (Fin (S.bdryPolygon 1).numEdges → E3) → E3) (c : Fin 3),
          ContDiff ℝ ⊤ u → ContDiff ℝ ⊤ (fun p ↦ (u p).ofLp c) := fun u c hu ↦
        (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) c).comp
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff.comp hu)
      have hdet3_expand : (fun p ↦ det3 (f p) (g p) (h p)) = fun p ↦
          (f p).ofLp 0 * ((g p).ofLp 1 * (h p).ofLp 2 - (g p).ofLp 2 * (h p).ofLp 1) -
          (f p).ofLp 1 * ((g p).ofLp 0 * (h p).ofLp 2 - (g p).ofLp 2 * (h p).ofLp 0) +
          (f p).ofLp 2 * ((g p).ofLp 0 * (h p).ofLp 1 - (g p).ofLp 1 * (h p).ofLp 0) := by
        ext p
        rw [det3_def, Matrix.det_fin_three]
        simp
        ring
      rw [hdet3_expand]
      have hf0 := hc f 0 hf; have hf1 := hc f 1 hf; have hf2 := hc f 2 hf
      have hg0 := hc g 0 hg; have hg1 := hc g 1 hg; have hg2 := hc g 2 hg
      have hh0 := hc h 0 hh; have hh1 := hc h 1 hh; have hh2 := hc h 2 hh
      fun_prop
    rcases idx with ⟨_ | _ | _ | _ | k, hk⟩
    · exact (he0 i0₀).inner ℝ (he0 i0₁)
    · exact contDiff_const.mul (hdet_smooth _ _ _ (he0 i0₀) (he0 i0₁) (he0 i0₂))
    · exact (he1 i1₀).inner ℝ (he1 i1₁)
    · exact contDiff_const.mul (hdet_smooth _ _ _ (he1 i1₀) (he1 i1₁) (he1 i1₂))
    · omega
  have hInv : ∀ (g₀ g₁ : SO3) (p₀ : PolygonScheme (S.bdryPolygon 0))
      (p₁ : PolygonScheme (S.bdryPolygon 1)),
      F_amb ((g₀ • p₀).1, (g₁ • p₁).1) = F_amb (p₀.1, p₁.1) := by
    intro g₀ g₁ p₀ p₁
    ext idx
    rcases idx with ⟨_ | _ | _ | _ | k, hk⟩
    · simp [F_amb, inner_so3Act]
    · simp [F_amb, det3_so3Act]
    · simp [F_amb, inner_so3Act]
    · simp [F_amb, det3_so3Act]
    · omega
  have hres := lemma_two_one_measure_zero S hlen hdim F_amb hF hInv
  let eFin : (Fin ((2 * (S.bdryPolygon 0).numEdges - 6) +
      (2 * (S.bdryPolygon 1).numEdges - 6)) → ℝ) ≃ᵐ (Fin 4 → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr hD)
  have hmp : MeasureTheory.MeasurePreserving eFin MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (finCongr hD)
  have himg_proj :
      ((fun q : PolyhedronScheme S ↦
        ![⟪(polyhedronBoundaryMap S q 0).1 i0₀, (polyhedronBoundaryMap S q 0).1 i0₁⟫_ℝ,
          ε₀ * det3 ((polyhedronBoundaryMap S q 0).1 i0₀)
            ((polyhedronBoundaryMap S q 0).1 i0₁) ((polyhedronBoundaryMap S q 0).1 i0₂),
          ⟪(polyhedronBoundaryMap S q 1).1 i1₀, (polyhedronBoundaryMap S q 1).1 i1₁⟫_ℝ,
          ε₁ * det3 ((polyhedronBoundaryMap S q 1).1 i1₀)
            ((polyhedronBoundaryMap S q 1).1 i1₁) ((polyhedronBoundaryMap S q 1).1 i1₂)]) ''
        Set.univ) =
      eFin.symm ⁻¹'
      ((fun q : PolyhedronScheme S ↦
        F_amb ((polyhedronBoundaryMap S q 0).1, (polyhedronBoundaryMap S q 1).1)) ''
          Set.univ) := by
    rw [← eFin.image_eq_preimage_symm, ← Set.image_comp]
    congr 1
  rw [himg_proj, hmp.symm.measure_preimage_equiv]
  exact hres

/-- Specialization of `lemma_two_one_measure_zero` to a `3`-boundary sample polyhedron whose three
boundary polygons all equal `unitSamplePolygon n` for `n ≥ 4`: under any smooth
$\mathrm{SO}(3) \times \mathrm{SO}(3)$-invariant map into $\mathbb{R}^{4n - 12}$, the boundary
projection of `PolyhedronScheme S` has Lebesgue measure zero. -/
theorem lemma_two_one_unitPolygon_measure_zero {n : ℕ} (hn : 4 ≤ n) (S : SamplePolyhedron 3)
    (hpoly : ∀ i : Fin 3, S.bdryPolygon i = unitSamplePolygon n (by omega))
    (F_amb : (Fin (S.bdryPolygon 0).numEdges → E3) ×
      (Fin (S.bdryPolygon 1).numEdges → E3) →
      (Fin ((2 * (S.bdryPolygon 0).numEdges - 6) +
        (2 * (S.bdryPolygon 1).numEdges - 6)) → ℝ))
    (hF : ContDiff ℝ ⊤ F_amb)
    (hInv : ∀ (g₀ g₁ : SO3) (p₀ : PolygonScheme (S.bdryPolygon 0))
      (p₁ : PolygonScheme (S.bdryPolygon 1)),
      F_amb ((g₀ • p₀).1, (g₁ • p₁).1) = F_amb (p₀.1, p₁.1)) :
    MeasureTheory.volume
      ((fun q : PolyhedronScheme S ↦
        F_amb ((polyhedronBoundaryMap S q 0).1, (polyhedronBoundaryMap S q 1).1)) ''
          Set.univ) = 0 := by
  refine lemma_two_one_measure_zero S (fun i ↦ ?_) ?_ F_amb hF hInv
  · rw [hpoly i, unitSamplePolygon_numEdges]; exact hn
  · rw [hpoly 0, hpoly 1, hpoly 2, unitSamplePolygon_numEdges]; omega

/-- Non-vacuity witness for `lemma_two_one_measure_zero` and
`lemma_two_one_unitPolygon_measure_zero` at `n = 4`: `unitPrismPolyhedron` has three
`unitSamplePolygon 4` boundary components and a nonempty scheme of realizations. -/
theorem nonempty_polyhedronScheme_unitPrism :
    (∀ i : Fin 3, unitPrismPolyhedron.bdryPolygon i = unitSamplePolygon 4 (by omega)) ∧
      Nonempty (PolyhedronScheme unitPrismPolyhedron) :=
  ⟨unitPrismPolyhedron_bdryPolygon, ⟨unitPrismScheme⟩⟩

end BoundaryImageMeasureZero

end Papers.arxiv_2408_02517

end

public section

namespace Papers.arxiv_2408_02517

/-! ### 2. Sharpness of $4 \le n$: Equilateral-Triangle ($n = 3$) Counterexample -/

section CounterexampleThree

/-- Oriented genus-$3$ graph surface obtained from a regular tetrahedron by keeping one triangular
face and removing the other three open faces as boundary components. -/
def tetrahedronThreeBdrySurface : OrientedGraphSurface 3 where
  numVerts := 4
  numEdges := 12
  numTris := 1
  rev e := ⟨(e.1 + 6) % 12, Nat.mod_lt _ (by omega)⟩
  rev_rev e := by fin_cases e <;> decide
  rev_ne e := by fin_cases e <;> decide
  src e := ![0, 1, 2, 0, 1, 2, 1, 2, 0, 3, 3, 3] e
  dst e := ![1, 2, 0, 3, 3, 3, 0, 1, 2, 0, 1, 2] e
  src_rev e := by fin_cases e <;> decide
  tri _ k := match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
  tri_closed t k := by fin_cases t; fin_cases k <;> decide
  bdry i := match i with
    | ⟨0, _⟩ => [0, 4, 9]
    | ⟨1, _⟩ => [1, 5, 10]
    | ⟨2, _⟩ => [2, 3, 11]
  bdry_nonempty i := by fin_cases i <;> decide
  bdry_closed i j := by fin_cases i <;> fin_cases j <;> decide
  oriented_edge_count e := by fin_cases e <;> decide

/-- Unit-edge-length $3$-boundary sample polyhedron on `tetrahedronThreeBdrySurface` whose three
boundary components are unit equilateral triangles ($n = 3$). -/
def tetrahedronThreeBdryPolyhedron : SamplePolyhedron 3 where
  surface := tetrahedronThreeBdrySurface
  len _ := 1
  len_pos _ := zero_lt_one
  len_rev _ := rfl
  tri_ineq _ _ := by norm_num
  bdry_nondeg i _ := by
    have hlen : (tetrahedronThreeBdrySurface.bdry i).length = 3 := by fin_cases i <;> decide
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hlen, nsmul_eq_mul, mul_one]
    norm_num

/-- Every boundary polygon of `tetrahedronThreeBdryPolyhedron` equals `unitSamplePolygon 3`. -/
theorem tetrahedronThreeBdryPolyhedron_bdryPolygon (i : Fin 3) :
    tetrahedronThreeBdryPolyhedron.bdryPolygon i = unitSamplePolygon 3 (by omega) := by
  have hlen : (tetrahedronThreeBdryPolyhedron.surface.bdry i).length = 3 := by
    fin_cases i <;> decide
  ext
  · exact hlen
  · refine Function.hfunext (by simp [hlen]) fun _ _ _ ↦ ?_
    exact heq_of_eq rfl

private noncomputable def tetrahedronVertex (u : Fin 4) : E3 :=
  match u with
  | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1, 0, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![1 / 2, √3 / 2, 0]
  | ⟨3, _⟩ => WithLp.toLp 2 ![1 / 2, √3 / 6, √6 / 3]

private theorem tetrahedronVertex_dist (e : Fin 12) :
    dist (tetrahedronVertex (tetrahedronThreeBdrySurface.src e))
      (tetrahedronVertex (tetrahedronThreeBdrySurface.dst e)) = 1 := by
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : (√6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq_goal : ∀ u v : Fin 4,
      ∑ i : Fin 3, dist ((tetrahedronVertex u).ofLp i) ((tetrahedronVertex v).ofLp i) ^ 2 = 1 →
      dist (tetrahedronVertex u) (tetrahedronVertex v) = 1 := fun u v h ↦ by
    rw [EuclideanSpace.dist_eq, h, Real.sqrt_one]
  have hpair : ∀ p ∈ ([(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3),
      (1, 0), (2, 1), (0, 2), (3, 0), (3, 1), (3, 2)] : List (Fin 4 × Fin 4)),
      dist (tetrahedronVertex p.1) (tetrahedronVertex p.2) = 1 := by
    rintro ⟨u, v⟩ hp
    apply hsq_goal
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [Fin.sum_univ_three, tetrahedronVertex, Real.dist_eq, sq_abs,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [hsq3, hsq6]
  refine hpair (tetrahedronThreeBdrySurface.src e, tetrahedronThreeBdrySurface.dst e) ?_
  fin_cases e <;> decide

/-- Regular-tetrahedron realization in `PolyhedronScheme tetrahedronThreeBdryPolyhedron`. -/
noncomputable def tetrahedronThreeBdryScheme : PolyhedronScheme tetrahedronThreeBdryPolyhedron :=
  ⟨fun e ↦
    tetrahedronVertex (tetrahedronThreeBdrySurface.dst e) -
      tetrahedronVertex (tetrahedronThreeBdrySurface.src e),
    (polyhedronScheme_iff_exists_vertexMap tetrahedronThreeBdryPolyhedron _).mpr
      ⟨tetrahedronVertex, fun _ ↦ rfl, tetrahedronVertex_dist⟩⟩

/-- Intrinsic $n = 3$ counterexample to dropping $4 \le n$: `tetrahedronThreeBdryPolyhedron` has
nonempty moduli space and its boundary moduli projection $\pi \circ \delta$ surjects onto the
entire target space `PolygonModuli (bdryPolygon 0) × PolygonModuli (bdryPolygon 1)`. -/
theorem surjective_proj_polyhedronModuliBoundaryMap_three :
    Nonempty (PolyhedronModuli tetrahedronThreeBdryPolyhedron) ∧
      Function.Surjective
        (fun qbar : PolyhedronModuli tetrahedronThreeBdryPolyhedron ↦
          (polyhedronModuliBoundaryMap tetrahedronThreeBdryPolyhedron qbar 0,
           polyhedronModuliBoundaryMap tetrahedronThreeBdryPolyhedron qbar 1)) := by
  let S := tetrahedronThreeBdryPolyhedron
  have hsub0 : Subsingleton (PolygonModuli (S.bdryPolygon 0)) := by
    rw [tetrahedronThreeBdryPolyhedron_bdryPolygon 0]
    exact subsingleton_polygonModuli_three
  have hsub1 : Subsingleton (PolygonModuli (S.bdryPolygon 1)) := by
    rw [tetrahedronThreeBdryPolyhedron_bdryPolygon 1]
    exact subsingleton_polygonModuli_three
  refine ⟨⟨polyhedronModuliMk tetrahedronThreeBdryScheme⟩, fun y ↦ ?_⟩
  refine ⟨polyhedronModuliMk tetrahedronThreeBdryScheme, ?_⟩
  exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Chart-level $n = 3$ counterexample showing that the hypothesis $4 \le n$ in
`lemma_two_one_unitPolygon_measure_zero` cannot be weakened to $3 \le n$: for
`S := tetrahedronThreeBdryPolyhedron` ($n = 3$), the boundary projection into
$\mathbb{R}^{(2 \cdot 3 - 6) + (2 \cdot 3 - 6)} = \mathbb{R}^0$ has Lebesgue volume $1 \ne 0$. -/
theorem lemma_two_one_counterexample_three :
    ∃ (S : SamplePolyhedron 3),
      (∀ i : Fin 3, S.bdryPolygon i = unitSamplePolygon 3 (by omega)) ∧
      ∃ (F_amb : (Fin (S.bdryPolygon 0).numEdges → E3) ×
          (Fin (S.bdryPolygon 1).numEdges → E3) →
          (Fin ((2 * (S.bdryPolygon 0).numEdges - 6) +
            (2 * (S.bdryPolygon 1).numEdges - 6)) → ℝ)),
        ContDiff ℝ ⊤ F_amb ∧
        (∀ (g₀ g₁ : SO3) (p₀ : PolygonScheme (S.bdryPolygon 0))
          (p₁ : PolygonScheme (S.bdryPolygon 1)),
          F_amb ((g₀ • p₀).1, (g₁ • p₁).1) = F_amb (p₀.1, p₁.1)) ∧
        MeasureTheory.volume
          ((fun q : PolyhedronScheme S ↦
            F_amb ((polyhedronBoundaryMap S q 0).1, (polyhedronBoundaryMap S q 1).1)) ''
              Set.univ) = 1 := by
  let S := tetrahedronThreeBdryPolyhedron
  have hD : (2 * (S.bdryPolygon 0).numEdges - 6) +
      (2 * (S.bdryPolygon 1).numEdges - 6) = 0 := by decide
  have hempty : IsEmpty (Fin ((2 * (S.bdryPolygon 0).numEdges - 6) +
      (2 * (S.bdryPolygon 1).numEdges - 6))) := by
    rw [hD]; infer_instance
  refine ⟨S, tetrahedronThreeBdryPolyhedron_bdryPolygon, fun _ ↦ 0, contDiff_const,
    fun _ _ _ _ ↦ rfl, ?_⟩
  have himg_univ :
      ((fun _ : PolyhedronScheme S ↦
        (0 : Fin ((2 * (S.bdryPolygon 0).numEdges - 6) +
          (2 * (S.bdryPolygon 1).numEdges - 6)) → ℝ)) '' Set.univ) =
      Set.pi Set.univ (fun _ ↦ Set.univ) := by
    ext y
    exact ⟨fun _ _ _ ↦ trivial,
      fun _ ↦ ⟨tetrahedronThreeBdryScheme, Set.mem_univ _, Subsingleton.elim _ _⟩⟩
  rw [himg_univ, MeasureTheory.volume_pi_pi]
  simp only [Finset.univ_eq_empty, Finset.prod_empty]

end CounterexampleThree

end Papers.arxiv_2408_02517
