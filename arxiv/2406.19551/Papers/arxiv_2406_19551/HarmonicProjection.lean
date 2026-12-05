module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Taveras, Santiago Segarra, and César A. Uribe, "Efficient Path Planning with Soft
Homology Constraints", arXiv:2406.19551 (v1), https://arxiv.org/abs/2406.19551. Original paper
copyright (c) 2024 Carlos A. Taveras, Santiago Segarra, and César A. Uribe, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_19551.SimplicialPaths

/-!
# Discrete Hodge Theory and Harmonic Projections of Paths

Formalization of Subsection II-C (`Hodge Theory, Homology and Harmonics`) of Carlos A. Taveras,
Santiago Segarra, and César A. Uribe, *Efficient Path Planning with Soft Homology Constraints*
(`arXiv:2406.19551v1`).

## Main declarations

- **Unit-weight Hodge Laplacian, Hodge decomposition, and harmonic isomorphism**:
  `Papers.arxiv_2406_19551.unitHodgeLaplacian`,
  `Papers.arxiv_2406_19551.unitHarmonicSubspace`,
  `Papers.arxiv_2406_19551.outChainBoundary_comp_inChainBoundary`,
  `Papers.arxiv_2406_19551.existsUnique_unit_hodge_decomposition`,
  `Papers.arxiv_2406_19551.unitHarmonicHomologyEquiv`,
  `Papers.arxiv_2406_19551.finrank_unitHarmonicSubspace`.
- **Harmonic-spanning operators, canonical harmonic basis, and harmonic projection**:
  `Papers.arxiv_2406_19551.IsHarmonicSpanning`,
  `Papers.arxiv_2406_19551.ker_adjoint_eq_orthogonal_unitHarmonicSubspace`,
  `Papers.arxiv_2406_19551.canonicalHarmonicOp`,
  `Papers.arxiv_2406_19551.isHarmonicSpanning_canonicalHarmonicOp`,
  `Papers.arxiv_2406_19551.isometry_canonicalHarmonicOp`,
  `Papers.arxiv_2406_19551.norm_adjoint_canonicalHarmonicOp`,
  `Papers.arxiv_2406_19551.harmonicProj`,
  `Papers.arxiv_2406_19551.edgeHarmonicProj`,
  `Papers.arxiv_2406_19551.areHomologous_iff_harmonicProj_eq`,
  `Papers.arxiv_2406_19551.AreWalkHomotopic.harmonicProj_eq`.

## Source correspondence

Formalized against `arXiv:2406.19551v1`:

- `section2.tex`, Subsection II-C:
  - `\label{eq:laplacian}`: `unitHodgeLaplacian`, `unitHodgeLaplacian_zero`,
    `unitHodgeLaplacian_succ`, `unitHarmonicSubspace`.
  - `\label{eq:hodge}` and Hodge isomorphism: `outChainBoundary_comp_inChainBoundary`,
    `existsUnique_unit_hodge_decomposition`, `unitHarmonicHomologyEquiv`,
    `finrank_unitHarmonicSubspace`.
  - `\label{eq:proj}` and `\label{prop:1}`: `IsHarmonicSpanning`,
    `ker_adjoint_eq_orthogonal_unitHarmonicSubspace`, `canonicalHarmonicOp`,
    `isHarmonicSpanning_canonicalHarmonicOp`, `isometry_canonicalHarmonicOp`,
    `norm_adjoint_canonicalHarmonicOp`, `harmonicProj`, `edgeHarmonicProj`,
    `areHomologous_iff_harmonicProj_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2406_19551

open AbstractSimplicialComplex

/-! ### 1. Discrete Hodge decomposition and harmonic isomorphism -/

section HodgeAndHarmonicProjection

variable {ι : Type*} [LinearOrder ι]

section FiniteFaces

variable (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]

/-- The unit-weight combinatorial Hodge `k`-Laplacian
`L_k = ∂_k^⊤ ∂_k + ∂_{k+1} ∂_{k+1}^⊤ : ℋ_k(K) →L[ℝ] ℋ_k(K)`. -/
noncomputable def unitHodgeLaplacian (k : ℕ) : K.HilbertChain k →L[ℝ] K.HilbertChain k :=
  K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight k

/-- Definitional equation for `unitHodgeLaplacian`. -/
theorem unitHodgeLaplacian_def (k : ℕ) :
    unitHodgeLaplacian K k =
      K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight k := rfl

/-- In degree `0`, `unitHodgeLaplacian K 0` equals the up-Laplacian `∂_1 ∘ ∂_1^*`. -/
@[simp, grind =]
theorem unitHodgeLaplacian_zero :
    unitHodgeLaplacian K 0 =
      inChainBoundary K 0 ∘L ContinuousLinearMap.adjoint (inChainBoundary K 0) := by
  rw [unitHodgeLaplacian_def, K.hodgeLaplacian_zero, inChainBoundary_def]

/-- In degree `k + 1`, `unitHodgeLaplacian K (k + 1)` equals
`∂_{k+2} ∂_{k+2}^* + ∂_{k+1}^* ∂_{k+1}`. -/
@[simp, grind =]
theorem unitHodgeLaplacian_succ (k : ℕ) :
    unitHodgeLaplacian K (k + 1) =
      inChainBoundary K (k + 1) ∘L ContinuousLinearMap.adjoint (inChainBoundary K (k + 1)) +
        ContinuousLinearMap.adjoint (inChainBoundary K k) ∘L inChainBoundary K k := by
  rw [unitHodgeLaplacian_def, K.hodgeLaplacian_succ, inChainBoundary_def, inChainBoundary_def]

/-- The harmonic `k`-chain subspace `ker L_k ≤ ℋ_k(K)` for unit weights. -/
noncomputable def unitHarmonicSubspace (k : ℕ) : Submodule ℝ (K.HilbertChain k) :=
  K.harmonicSubspace K.isPositiveSimplicialWeight_unitSimplicialWeight k

/-- Definitional equation for `unitHarmonicSubspace`. -/
theorem unitHarmonicSubspace_def (k : ℕ) :
    unitHarmonicSubspace K k =
      K.harmonicSubspace K.isPositiveSimplicialWeight_unitSimplicialWeight k := rfl

/-- A `k`-chain belongs to `unitHarmonicSubspace K k` if and only if it is annihilated by
`unitHodgeLaplacian K k`. -/
@[simp, grind =]
theorem mem_unitHarmonicSubspace_iff (k : ℕ) {x : K.HilbertChain k} :
    x ∈ unitHarmonicSubspace K k ↔ unitHodgeLaplacian K k x = 0 :=
  K.mem_harmonicSubspace_iff K.isPositiveSimplicialWeight_unitSimplicialWeight k

/-- Chain complex identity `∂_k ∘ ∂_{k+1} = 0` for the unit-weight boundary operators. -/
@[simp, grind =]
theorem outChainBoundary_comp_inChainBoundary (k : ℕ) :
    (outChainBoundary K k).comp (inChainBoundary K k) = 0 :=
  K.weightedOutBoundary_comp_weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k

/-- Unique three-way orthogonal Hodge decomposition of every `k`-chain into a boundary, a
harmonic chain, and a coboundary for unit weights. -/
theorem existsUnique_unit_hodge_decomposition (k : ℕ) (x : K.HilbertChain k) :
    ∃! bjc :
      LinearMap.range (inChainBoundary K k).toLinearMap × unitHarmonicSubspace K k ×
        LinearMap.range (ContinuousLinearMap.adjoint (outChainBoundary K k)).toLinearMap,
      x = (bjc.1 : K.HilbertChain k) + (bjc.2.1 : K.HilbertChain k) +
        (bjc.2.2 : K.HilbertChain k) :=
  K.existsUnique_hodge_decomposition K.isPositiveSimplicialWeight_unitSimplicialWeight k x

/-- Linear isomorphism between the unit-weight harmonic `k`-chains `ker L_k` and real simplicial
homology `K.SimplicialHomology ℝ k`. -/
noncomputable def unitHarmonicHomologyEquiv (k : ℕ) :
    unitHarmonicSubspace K k ≃ₗ[ℝ] K.SimplicialHomology ℝ k :=
  K.harmonicHomologyEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight k

/-- Evaluation of `unitHarmonicHomologyEquiv K k` on a harmonic `k`-chain `h`. -/
@[simp, grind =]
theorem unitHarmonicHomologyEquiv_apply (k : ℕ) (h : unitHarmonicSubspace K k) :
    unitHarmonicHomologyEquiv K k h =
      Submodule.Quotient.mk
        ⟨K.weightScaleEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight k h.1,
          (K.weightScaleEquiv_mem_ker_iff K.isPositiveSimplicialWeight_unitSimplicialWeight k
            h.1).mpr
            (K.harmonicSubspace_le_ker_weightedOutBoundary
              K.isPositiveSimplicialWeight_unitSimplicialWeight k h.2)⟩ :=
  rfl

/-- Dimension of the unit-weight harmonic `k`-chain subspace equals the `k`-th real Betti number
`β_k(K; ℝ)`. -/
theorem finrank_unitHarmonicSubspace (k : ℕ) :
    Module.finrank ℝ (unitHarmonicSubspace K k) = K.bettiNumber ℝ k :=
  K.finrank_harmonicSubspace K.isPositiveSimplicialWeight_unitSimplicialWeight k

/-- Predicate that `H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1` has column space
spanning the `1`-st unit-weight harmonic subspace `unitHarmonicSubspace K 1`. -/
def IsHarmonicSpanning {D : ℕ} (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) : Prop :=
  LinearMap.range H.toLinearMap = unitHarmonicSubspace K 1

/-- Definitional characterization of `IsHarmonicSpanning`. -/
theorem isHarmonicSpanning_def {D : ℕ} (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) :
    IsHarmonicSpanning K H ↔ LinearMap.range H.toLinearMap = unitHarmonicSubspace K 1 := Iff.rfl

/-- Characterization of `IsHarmonicSpanning K H`: the range of `H` coincides with
`unitHarmonicSubspace K 1`. -/
@[simp, grind =]
theorem isHarmonicSpanning_iff {D : ℕ} {H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1} :
    IsHarmonicSpanning K H ↔ LinearMap.range H.toLinearMap = unitHarmonicSubspace K 1 := Iff.rfl

/-- For any harmonic-spanning operator `H`, the kernel of its adjoint `H^⊤` is the orthogonal
complement `(unitHarmonicSubspace K 1)ᗮ`. -/
theorem ker_adjoint_eq_orthogonal_unitHarmonicSubspace {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1} (hH : IsHarmonicSpanning K H) :
    LinearMap.ker (ContinuousLinearMap.adjoint H).toLinearMap = (unitHarmonicSubspace K 1)ᗮ := by
  rw [← ContinuousLinearMap.orthogonal_range]
  rw [isHarmonicSpanning_iff] at hH
  exact congrArg Submodule.orthogonal hH

/-- Canonical orthonormal harmonic-projection matrix
`H : EuclideanSpace ℝ (Fin (β₁ K)) →L[ℝ] ℋ_1(K)`, constructed from
`stdOrthonormalBasis ℝ (unitHarmonicSubspace K 1)` transported along
`finrank_unitHarmonicSubspace K 1`. -/
noncomputable def canonicalHarmonicOp :
    EuclideanSpace ℝ (Fin (K.bettiNumber ℝ 1)) →L[ℝ] K.HilbertChain 1 :=
  let b : OrthonormalBasis (Fin (K.bettiNumber ℝ 1)) ℝ (unitHarmonicSubspace K 1) :=
    (stdOrthonormalBasis ℝ (unitHarmonicSubspace K 1)).reindex
      (finCongr (finrank_unitHarmonicSubspace K 1))
  ((unitHarmonicSubspace K 1).subtypeₗᵢ.comp b.repr.symm.toLinearIsometry).toContinuousLinearMap

/-- The canonical operator `canonicalHarmonicOp K` spans `unitHarmonicSubspace K 1`. -/
theorem isHarmonicSpanning_canonicalHarmonicOp : IsHarmonicSpanning K (canonicalHarmonicOp K) := by
  rw [isHarmonicSpanning_iff, canonicalHarmonicOp]
  change LinearMap.range
      ((unitHarmonicSubspace K 1).subtype.comp
        ((stdOrthonormalBasis ℝ (unitHarmonicSubspace K 1)).reindex
          (finCongr (finrank_unitHarmonicSubspace K 1))).repr.symm.toLinearEquiv.toLinearMap) =
    unitHarmonicSubspace K 1
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype]

/-- The canonical operator `canonicalHarmonicOp K` is an isometry. -/
theorem isometry_canonicalHarmonicOp : Isometry (canonicalHarmonicOp K) := by
  let b : OrthonormalBasis (Fin (K.bettiNumber ℝ 1)) ℝ (unitHarmonicSubspace K 1) :=
    (stdOrthonormalBasis ℝ (unitHarmonicSubspace K 1)).reindex
      (finCongr (finrank_unitHarmonicSubspace K 1))
  exact ((unitHarmonicSubspace K 1).subtypeₗᵢ.comp b.repr.symm.toLinearIsometry).isometry

/-- The Euclidean norm of `H^⊤ x` for `H = canonicalHarmonicOp K` equals the norm of the
orthogonal projection of `x` onto `unitHarmonicSubspace K 1`. -/
theorem norm_adjoint_canonicalHarmonicOp (x : K.HilbertChain 1) :
    ‖ContinuousLinearMap.adjoint (canonicalHarmonicOp K) x‖ =
      ‖(unitHarmonicSubspace K 1).starProjection x‖ := by
  let b : OrthonormalBasis (Fin (K.bettiNumber ℝ 1)) ℝ (unitHarmonicSubspace K 1) :=
    (stdOrthonormalBasis ℝ (unitHarmonicSubspace K 1)).reindex
      (finCongr (finrank_unitHarmonicSubspace K 1))
  have hcomp : canonicalHarmonicOp K =
      (unitHarmonicSubspace K 1).subtypeL ∘L
        b.repr.symm.toLinearIsometry.toContinuousLinearMap := rfl
  have hadj_repr :
      ContinuousLinearMap.adjoint b.repr.symm.toLinearIsometry.toContinuousLinearMap =
        b.repr.toLinearIsometry.toContinuousLinearMap := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro y z
    simpa [LinearIsometryEquiv.apply_symm_apply] using
      (b.repr.symm.inner_map_map (b.repr y) z).symm
  rw [hcomp, ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL, hadj_repr]
  change ‖b.repr ((unitHarmonicSubspace K 1).orthogonalProjectionOnto x)‖ = _
  rw [b.repr.norm_map, ← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]

end FiniteFaces

/-! ### 2. Harmonic projection `γ(τ)` and characterization of homologous paths -/

section HarmonicProjection

/-- The harmonic projection `γ(τ) = H^⊤ Φ(τ)` of a walk `τ` with respect to a linear map
`H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1`. -/
noncomputable def harmonicProj (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) {u v : ι}
    (p : K.oneSkeleton.Walk u v) : EuclideanSpace ℝ (Fin D) :=
  ContinuousLinearMap.adjoint H (walkChain K p)

/-- Definitional equation for `harmonicProj`. -/
theorem harmonicProj_def (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) {u v : ι}
    (p : K.oneSkeleton.Walk u v) :
    harmonicProj K H p = ContinuousLinearMap.adjoint H (walkChain K p) := rfl

/-- The harmonic projection `γ(u, v) = H^⊤ ϕ(u, v)` of a single oriented edge `h`. -/
noncomputable def edgeHarmonicProj (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) {u v : ι}
    (h : K.oneSkeleton.Adj u v) : EuclideanSpace ℝ (Fin D) :=
  ContinuousLinearMap.adjoint H (edgeChain K h)

/-- Definitional equation for `edgeHarmonicProj`. -/
theorem edgeHarmonicProj_def (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) {u v : ι}
    (h : K.oneSkeleton.Adj u v) :
    edgeHarmonicProj K H h = ContinuousLinearMap.adjoint H (edgeChain K h) := rfl

/-- Reversing an edge negates its harmonic projection. -/
@[grind =]
theorem edgeHarmonicProj_symm (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) {u v : ι}
    (h : K.oneSkeleton.Adj u v) :
    edgeHarmonicProj K H h.symm = -edgeHarmonicProj K H h := by
  rw [edgeHarmonicProj_def, edgeHarmonicProj_def, edgeChain_symm, map_neg]

/-- The harmonic projection of the trivial walk is `0`. -/
@[simp, grind =]
theorem harmonicProj_nil (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) (u : ι) :
    harmonicProj K H (.nil : K.oneSkeleton.Walk u u) = 0 := by
  rw [harmonicProj_def, walkChain_nil, map_zero]

/-- Harmonic projection of `cons h p` decomposes additively as
`edgeHarmonicProj K H h + harmonicProj K H p`. -/
@[simp, grind =]
theorem harmonicProj_cons (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) {u v z : ι}
    (h : K.oneSkeleton.Adj u v) (p : K.oneSkeleton.Walk v z) :
    harmonicProj K H (.cons h p) = edgeHarmonicProj K H h + harmonicProj K H p := by
  rw [harmonicProj_def, walkChain_cons, map_add, edgeHarmonicProj_def, harmonicProj_def]

/-- Appending a single edge `h` to the end of `p` adds `edgeHarmonicProj K H h`. -/
@[simp, grind =]
theorem harmonicProj_concat (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) {u v z : ι}
    (p : K.oneSkeleton.Walk u v) (h : K.oneSkeleton.Adj v z) :
    harmonicProj K H (p.concat h) = harmonicProj K H p + edgeHarmonicProj K H h := by
  rw [harmonicProj_def, walkChain_concat, map_add, harmonicProj_def, edgeHarmonicProj_def]

/-- Harmonic projection is additive under walk concatenation. -/
@[simp, grind =]
theorem harmonicProj_append (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) {u v z : ι}
    (p : K.oneSkeleton.Walk u v) (q : K.oneSkeleton.Walk v z) :
    harmonicProj K H (p.append q) = harmonicProj K H p + harmonicProj K H q := by
  rw [harmonicProj_def, walkChain_append, map_add, harmonicProj_def, harmonicProj_def]

/-- Harmonic projection negates under walk reversal. -/
@[simp, grind =]
theorem harmonicProj_reverse (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) {u v : ι}
    (p : K.oneSkeleton.Walk u v) :
    harmonicProj K H p.reverse = -harmonicProj K H p := by
  rw [harmonicProj_def, walkChain_reverse, map_neg, harmonicProj_def]

/-- Harmonic projection maps path subtraction `walkSub` to subtraction in Euclidean space. -/
@[simp, grind =]
theorem harmonicProj_walkSub (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) {u v z : ι}
    (p : K.oneSkeleton.Walk u v) (q : K.oneSkeleton.Walk z v) :
    harmonicProj K H (walkSub K p q) = harmonicProj K H p - harmonicProj K H q := by
  rw [harmonicProj_def, walkChain_walkSub, map_sub, harmonicProj_def, harmonicProj_def]

/-- Harmonic projection of `walkStep K p h` equals `harmonicProj K H p + edgeHarmonicProj K H h`. -/
@[simp, grind =]
theorem harmonicProj_walkStep (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) {u v z : ι}
    (p : K.oneSkeleton.Walk u v) (h : K.oneSkeleton.Adj v z) :
    harmonicProj K H (walkStep K p h) = harmonicProj K H p + edgeHarmonicProj K H h := by
  rw [harmonicProj_def, walkChain_walkStep, map_add, harmonicProj_def, edgeHarmonicProj_def]

/-- Characterization of homologous walks via harmonic projection: for any operator `H` whose
range equals the `1`-st harmonic subspace `unitHarmonicSubspace K 1`, two walks `p` and `q` with
the same endpoints are homologous if and only if `harmonicProj K H p = harmonicProj K H q`. -/
theorem areHomologous_iff_harmonicProj_eq (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1} (hH : IsHarmonicSpanning K H)
    {u v : ι} {p q : K.oneSkeleton.Walk u v} :
    AreHomologous K p q ↔ harmonicProj K H p = harmonicProj K H q := by
  have hker : walkChain K p - walkChain K q ∈ (unitHarmonicSubspace K 1)ᗮ ↔
      harmonicProj K H p = harmonicProj K H q := by
    rw [← ker_adjoint_eq_orthogonal_unitHarmonicSubspace K hH, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, map_sub, harmonicProj_def, harmonicProj_def, sub_eq_zero]
  rw [← hker, areHomologous_iff]
  constructor
  · intro hmem
    exact Submodule.isOrtho_iff_le.mp
      (K.isOrtho_range_weightedBoundary_harmonicSubspace
        K.isPositiveSimplicialWeight_unitSimplicialWeight 1) hmem
  · intro horth
    have hcycle : walkChain K p - walkChain K q ∈
        LinearMap.ker (outChainBoundary K 1).toLinearMap := walkChain_sub_mem_ker K p q
    rw [outChainBoundary_def,
      K.ker_weightedOutBoundary_eq_sup K.isPositiveSimplicialWeight_unitSimplicialWeight 1]
      at hcycle
    obtain ⟨b, hb, h, hh, hbh⟩ := Submodule.mem_sup.mp hcycle
    have hb_orth : b ∈ (unitHarmonicSubspace K 1)ᗮ :=
      Submodule.isOrtho_iff_le.mp
        (K.isOrtho_range_weightedBoundary_harmonicSubspace
          K.isPositiveSimplicialWeight_unitSimplicialWeight 1) hb
    have hh_orth : h ∈ (unitHarmonicSubspace K 1)ᗮ := by
      have hh_eq : h = (walkChain K p - walkChain K q) - b := by rw [← hbh]; abel
      rw [hh_eq]
      exact Submodule.sub_mem _ horth hb_orth
    have hh0 : h = 0 := (Submodule.mem_bot ℝ).mp
      ((unitHarmonicSubspace K 1).inf_orthogonal_eq_bot ▸
        (Submodule.mem_inf.mpr ⟨hh, hh_orth⟩))
    rw [← hbh, hh0, add_zero]
    exact hb

/-- Combinatorially homotopic walks with fixed endpoints have identical harmonic projections under
any harmonic-spanning operator `H`. -/
theorem AreWalkHomotopic.harmonicProj_eq {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1} (hH : IsHarmonicSpanning K H)
    {u v : ι} {p q : K.oneSkeleton.Walk u v} (h : AreWalkHomotopic K p q) :
    harmonicProj K H p = harmonicProj K H q :=
  (areHomologous_iff_harmonicProj_eq K hH).mp h.areHomologous

end HarmonicProjection

end HodgeAndHarmonicProjection

/-! ### 3. Intended-domain witnesses on `Fin 3` -/

section TriangleWitnesses

private def finThreeOneTwoWalk (K : AbstractSimplicialComplex (Fin 3))
    (h01 : K.oneSkeleton.Adj 0 1) (h12 : K.oneSkeleton.Adj 1 2) :
    K.oneSkeleton.Walk (0 : Fin 3) 2 :=
  .cons h01 (.cons h12 .nil)

private def finThreeZeroTwoWalk (K : AbstractSimplicialComplex (Fin 3))
    (h02 : K.oneSkeleton.Adj 0 2) :
    K.oneSkeleton.Walk (0 : Fin 3) 2 :=
  .cons h02 .nil

/-- Positive homotopy/homology witness on the filled `2`-simplex `⊤` on `Fin 3`: the two-edge
path `0 → 1 → 2` and the direct edge `0 → 2` are walk-homotopic, hence homologous, and have
identical canonical harmonic projections. -/
theorem exists_homotopic_and_homologous_walks_top_fin_three :
    ∃ p q : (⊤ : AbstractSimplicialComplex (Fin 3)).oneSkeleton.Walk 0 2,
      AreWalkHomotopic (⊤ : AbstractSimplicialComplex (Fin 3)) p q ∧
      AreHomologous (⊤ : AbstractSimplicialComplex (Fin 3)) p q ∧
      harmonicProj (⊤ : AbstractSimplicialComplex (Fin 3))
          (canonicalHarmonicOp (⊤ : AbstractSimplicialComplex (Fin 3))) p =
        harmonicProj (⊤ : AbstractSimplicialComplex (Fin 3))
          (canonicalHarmonicOp (⊤ : AbstractSimplicialComplex (Fin 3))) q := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  have h01 : K.oneSkeleton.Adj 0 1 := by simp [K]
  have h12 : K.oneSkeleton.Adj 1 2 := by simp [K]
  have h02 : K.oneSkeleton.Adj 0 2 := by simp [K]
  let p := finThreeOneTwoWalk K h01 h12
  let q := finThreeZeroTwoWalk K h02
  have hhom : AreWalkHomotopic K p q :=
    AreWalkHomotopic.triangle_of_mem h01 h12 h02
      (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp))
  exact ⟨p, q, hhom, hhom.areHomologous,
    hhom.harmonicProj_eq (isHarmonicSpanning_canonicalHarmonicOp K)⟩

/-- Separation witness on the hollow triangle `S¹₃ = standardSuccSimplexBoundary 1` on `Fin 3`:
the two-edge path `0 → 1 → 2` and the direct edge `0 → 2` are not homologous and have distinct
canonical harmonic projections in `ℝ^{β₁} = ℝ^1`. -/
theorem exists_non_homologous_walks_standardSuccSimplexBoundary_one :
    ∃ p q : (standardSuccSimplexBoundary 1).oneSkeleton.Walk 0 2,
      ¬ AreHomologous (standardSuccSimplexBoundary 1) p q ∧
      harmonicProj (standardSuccSimplexBoundary 1)
          (canonicalHarmonicOp (standardSuccSimplexBoundary 1)) p ≠
        harmonicProj (standardSuccSimplexBoundary 1)
          (canonicalHarmonicOp (standardSuccSimplexBoundary 1)) q := by
  let K : AbstractSimplicialComplex (Fin 3) := standardSuccSimplexBoundary 1
  have h01 : K.oneSkeleton.Adj 0 1 := by
    rw [oneSkeleton_adj]
    exact ⟨by decide, mem_standardSuccSimplexBoundary_iff.mpr ⟨by simp, by decide⟩⟩
  have h12 : K.oneSkeleton.Adj 1 2 := by
    rw [oneSkeleton_adj]
    exact ⟨by decide, mem_standardSuccSimplexBoundary_iff.mpr ⟨by simp, by decide⟩⟩
  have h02 : K.oneSkeleton.Adj 0 2 := by
    rw [oneSkeleton_adj]
    exact ⟨by decide, mem_standardSuccSimplexBoundary_iff.mpr ⟨by simp, by decide⟩⟩
  let p := finThreeOneTwoWalk K h01 h12
  let q := finThreeZeroTwoWalk K h02
  have hnot : ¬ AreHomologous K p q := by
    rw [areHomologous_iff]
    rintro ⟨z, hz⟩
    have hempty : ∀ c : K.RealizationCell 2, False := by
      intro c
      have hsub := (mem_standardSuccSimplexBoundary_iff.mp c.1.2).2
      have hcard := Finset.card_lt_card hsub
      rw [c.2, Finset.card_fin] at hcard
      omega
    have hz0 : z = 0 := by
      ext c
      exact (hempty c).elim
    rw [hz0, ContinuousLinearMap.coe_coe, map_zero] at hz
    have hcoeff := congrArg (fun x : K.HilbertChain 1 ↦ x (edgeCell K h01)) hz.symm
    have hne12 : edgeCell K h12 ≠ edgeCell K h01 := by
      intro heq
      have hv := congrArg (fun e : K.RealizationCell 1 ↦ e.1.1) heq
      rw [edgeCell_val, edgeCell_val] at hv
      have h0mem : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by
        rw [hv]; simp
      revert h0mem; decide
    have hne02 : edgeCell K h02 ≠ edgeCell K h01 := by
      intro heq
      have hv := congrArg (fun e : K.RealizationCell 1 ↦ e.1.1) heq
      rw [edgeCell_val, edgeCell_val] at hv
      have h1mem : (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by
        rw [hv]; simp
      revert h1mem; decide
    simp only [p, q, finThreeOneTwoWalk, finThreeZeroTwoWalk, walkChain_cons, walkChain_nil,
      add_zero, edgeChain_of_lt K h01 (by decide : (0 : Fin 3) < 1),
      edgeChain_of_lt K h12 (by decide : (1 : Fin 3) < 2),
      edgeChain_of_lt K h02 (by decide : (0 : Fin 3) < 2),
      lp.coeFn_zero, Pi.zero_apply, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply,
      hilbertBasis_apply_self, hilbertBasis_apply_of_ne K 1 hne12.symm,
      hilbertBasis_apply_of_ne K 1 hne02.symm] at hcoeff
    norm_num at hcoeff
  refine ⟨p, q, hnot, ?_⟩
  exact mt (areHomologous_iff_harmonicProj_eq K (isHarmonicSpanning_canonicalHarmonicOp K)).mpr hnot

end TriangleWitnesses

end Papers.arxiv_2406_19551
