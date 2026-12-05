module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Defant, Daniel Galicer, Martín
   Mansilla, Mieczysław Mastyło, Santiago Muro, "Ryll-Wojtaszczyk Formulas for bihomogeneous
   polynomials on the sphere", arXiv:2411.12579 (v2), https://arxiv.org/abs/2411.12579v2, DOI:
   https://doi.org/10.1016/j.jfa.2026.111360. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.RudinAccessibility
public import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.UnitaryInvariance
public import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Complex Sphere Rudin Triple, Structural Preliminaries, and Degree-Swap Symmetry

Formalizes under standard Lean axioms the structural preliminaries of Section 2, the complex unit
sphere Rudin triple of Section 3.3, the accessibility scope witness for Section 3.2, and the
coordinate-conjugation isometric isomorphism `(p, q) ↔ (q, p)` of Remark 5.4 in `arXiv:2411.12579v2`
on `Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1` under the action of
`Matrix.unitaryGroup (Fin n) ℂ`.

## Main declarations

* `Papers.arxiv_2411_12579.e1`, `Papers.arxiv_2411_12579.unitaryHaarMeasure`,
  `Papers.arxiv_2411_12579.isRudinTriple_complexSphere`
* `Papers.arxiv_2411_12579.finrank_biharmonicSphere_eq_factorial_div`,
  `Papers.arxiv_2411_12579.finrank_biharmonicSphere_eq_factorial`,
  `Papers.arxiv_2411_12579.bihomogeneousSphereSubmodule_isSmulInvariant`,
  `Papers.arxiv_2411_12579.biharmonicSphereSubmodule_isSmulInvariant`,
  `Papers.arxiv_2411_12579.biharmonicSphereSubmodule_orthogonal`,
  `Papers.arxiv_2411_12579.bihomogeneousSphereSubmodule_eq_orthogonal_decomp`,
  `Papers.arxiv_2411_12579.dense_span_biharmonicSphere`
* `Papers.arxiv_2411_12579.projectionConstant_complexSphere_of_isAccessible`,
  `Papers.arxiv_2411_12579.projectionConstant_complexSphere_e1`,
  `Papers.arxiv_2411_12579.exists_retraction_biharmonicZero_ne_orthoProj`
* `Papers.arxiv_2411_12579.conjEuclideanEquiv`, `Papers.arxiv_2411_12579.conjCoordEquiv`,
  `Papers.arxiv_2411_12579.biharmonicSphereSwapEquiv`,
  `Papers.arxiv_2411_12579.bihomogeneousSphereSwapEquiv`,
  `Papers.arxiv_2411_12579.projectionConstant_biharmonicSphere_comm`,
  `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_comm`

## Source correspondence

All references are to `JFA_revised__1_.tex` (`arXiv:2411.12579v2`):
* Equation (5): `finrank_biharmonicSphere_eq_factorial_div`,
  `finrank_biharmonicSphere_eq_factorial`
* Lemma 2.1: `bihomogeneousSphereSubmodule_isSmulInvariant`,
  `biharmonicSphereSubmodule_isSmulInvariant`
* Lemma 2.2: `biharmonicSphereSubmodule_orthogonal`
* Theorem 2.3: `bihomogeneousSphereSubmodule_eq_orthogonal_decomp`
* Theorem 2.4: `dense_span_biharmonicSphere`
* Section 3.2, Definition 3.6 (lines 854–860):
  `exists_retraction_biharmonicZero_ne_orthoProj`
* Theorem 3.12: `isRudinTriple_complexSphere`, `projectionConstant_complexSphere_of_isAccessible`,
  `projectionConstant_complexSphere_e1`
* Remark 5.4: `conjEuclideanEquiv`, `conjCoordEquiv`, `biharmonicSphereSwapEquiv`,
  `bihomogeneousSphereSwapEquiv`, `projectionConstant_biharmonicSphere_comm`,
  `projectionConstant_bihomogeneousSphere_comm`

## Formalization notes

* In Definition 3.6 (`arXiv:2411.12579v2`, Section 3.2, lines 854–860), the equivariance condition
  `Q (f ∘ φ_g) = Q f ∘ φ_g` is printed with `f ∈ S` instead of `f ∈ C(K)` (whereas lines 851 and
  1027 state equivariance on all of `C(K)`). Because `Q|_S = id_S` makes equivariance on `f ∈ S`
  automatic for every retraction onto a `φ`-invariant subspace,
  `exists_retraction_biharmonicZero_ne_orthoProj` exhibits on `S³ ⊂ ℂ²` a continuous linear
  retraction onto `ℋ_{0, 0}(S³)` distinct from `π_{ℋ_{0, 0}}` that commutes with `U(2)` on all
  `f ∈ ℋ_{0, 0}(S³)`.
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix MvPolynomial NNReal

namespace Papers.arxiv_2411_12579

/-! ### Section 1: Canonical complex sphere basepoint, unitary Haar measure, and Rudin triple -/

section RudinTripleSetup

/-- First standard basis vector `e₁ = (1, 0, …, 0)` on the complex unit sphere in `ℂⁿ` (`n ≥ 1`). -/
noncomputable def e1 (n : ℕ) [NeZero n] : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  ⟨EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1, by simp⟩

/-- Defining formula for `e1`. -/
theorem e1_def (n : ℕ) [NeZero n] :
    e1 n = ⟨EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1, by simp⟩ := by rfl

@[simp, grind =]
theorem coe_e1 (n : ℕ) [NeZero n] :
    (e1 n : EuclideanSpace ℂ (Fin n)) = EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1 := by rfl

/-- Normalized Haar probability measure on `Matrix.unitaryGroup (Fin n) ℂ`. -/
noncomputable def unitaryHaarMeasure (n : ℕ) : Measure (Matrix.unitaryGroup (Fin n) ℂ) :=
  TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)

/-- Defining formula for `unitaryHaarMeasure`. -/
theorem unitaryHaarMeasure_def (n : ℕ) :
    unitaryHaarMeasure n = TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) := by rfl

/-- `unitaryHaarMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureUnitaryHaarMeasure (n : ℕ) :
    IsProbabilityMeasure (unitaryHaarMeasure n) := by rw [unitaryHaarMeasure_def]; infer_instance

/-- `unitaryHaarMeasure n` is left-translation invariant. -/
instance instIsMulLeftInvariantUnitaryHaarMeasure (n : ℕ) :
    (unitaryHaarMeasure n).IsMulLeftInvariant := by rw [unitaryHaarMeasure_def]; infer_instance

/-- Every `(p, q)`-bihomogeneous harmonic subspace on the complex unit sphere is
finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalBiharmonicSphereSubmodule (n p q : ℕ) :
    FiniteDimensional ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) := by
  rw [show MvPolynomial.biharmonicSphereSubmodule n p q =
      LinearMap.range ((MvPolynomial.complexSphereEval n).toLinearMap.comp
        (MvPolynomial.biharmonicSubmodule n p q).subtype) by
    ext; simp [MvPolynomial.biharmonicSphereSubmodule_def]]
  exact LinearMap.finiteDimensional_range _

/-- `U(n)`-invariance of the `(p, q)`-bihomogeneous polynomial subspace on the complex unit
sphere. -/
theorem bihomogeneousSphereSubmodule_isSmulInvariant (n p q : ℕ) :
    (MvPolynomial.bihomogeneousSphereSubmodule n p q).IsSmulInvariant
      (Matrix.unitaryGroup (Fin n) ℂ) := by
  rw [Submodule.isSmulInvariant_iff]; intro U f hf
  rw [show ContinuousMap.compSmulCLM U f =
      f.comp (ContinuousMap.ofClass (MvPolynomial.unitarySphereHomeomorph U)) by ext ζ; simp]
  exact MvPolynomial.bihomogeneousSphereSubmodule_unitary_invariant hf U

/-- `U(n)`-invariance of the `(p, q)`-bihomogeneous harmonic subspace on the complex unit
sphere. -/
theorem biharmonicSphereSubmodule_isSmulInvariant (n p q : ℕ) :
    (MvPolynomial.biharmonicSphereSubmodule n p q).IsSmulInvariant
      (Matrix.unitaryGroup (Fin n) ℂ) := by
  rw [Submodule.isSmulInvariant_iff]; intro U f hf
  rw [show ContinuousMap.compSmulCLM U f =
      f.comp (ContinuousMap.ofClass (MvPolynomial.unitarySphereHomeomorph U)) by ext ζ; simp]
  exact MvPolynomial.biharmonicSphereSubmodule_unitary_invariant hf U

/-- The complex unit sphere in `ℂⁿ` (`n ≥ 1`) with uniform spherical probability measure and the
compact unitary group `U(n)` with normalized Haar measure form a Rudin triple. -/
theorem isRudinTriple_complexSphere (n : ℕ) [NeZero n] :
    IsRudinTriple (G := Matrix.unitaryGroup (Fin n) ℂ)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))
      (unitaryHaarMeasure n) where
  isPretransitive := MvPolynomial.isPretransitive_unitaryGroup_sphere n
  integral_smul U f := (MvPolynomial.measurePreserving_unitarySphereHomeomorph U).integral_comp
    (MvPolynomial.unitarySphereHomeomorph U).toMeasurableEquiv.measurableEmbedding f
  exists_dense_invariant_span := by
    refine ⟨Set.range (fun pq : ℕ × ℕ ↦ MvPolynomial.biharmonicSphereSubmodule n pq.1 pq.2),
      fun _ ⟨⟨p, q⟩, h⟩ ↦ h ▸ ⟨inferInstance, biharmonicSphereSubmodule_isSmulInvariant n p q⟩, ?_⟩
    rw [sSup_range, iSup_prod]; exact MvPolynomial.dense_iSup_biharmonicSphereSubmodule

end RudinTripleSetup

/-! ### Section 2: Dimension, orthogonality, Fischer decomposition, density, and accessibility -/

section Preliminaries

/-- Exact natural-number factorial formula for the complex dimension of `(p, q)`-bihomogeneous
spherical harmonics on the unit sphere in `ℂⁿ` (`n ≥ 2`). -/
theorem finrank_biharmonicSphere_eq_factorial_div {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) =
      (n + p + q - 1) * (n - 2 + p).factorial * (n - 2 + q).factorial /
        (p.factorial * q.factorial * (n - 1).factorial * (n - 2).factorial) := by
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [MvPolynomial.finrank_biharmonicSphereSubmodule,
    MvPolynomial.finrank_biharmonicSubmodule_eq_factorial_div (by omega) p q]
  congr 1
  · rw [show m + 1 + p + q - 1 = m + p + q by omega, show m + 1 - 2 + p = p + m - 1 by omega,
      show m + 1 - 2 + q = q + m - 1 by omega]; ring
  · rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega]; ring

/-- Exact real-valued factorial formula for the complex dimension of `(p, q)`-bihomogeneous
spherical harmonics on the unit sphere in `ℂⁿ` (`n ≥ 2`). -/
theorem finrank_biharmonicSphere_eq_factorial {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) : ℝ) =
      ((n + p + q - 1 : ℕ) * (n - 2 + p).factorial * (n - 2 + q).factorial : ℝ) /
        (p.factorial * q.factorial * (n - 1).factorial * (n - 2).factorial : ℝ) := by
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hmul := MvPolynomial.finrank_biharmonicSubmodule_mul_factorial hm p q
  rw [← MvPolynomial.finrank_biharmonicSphereSubmodule] at hmul
  have hc := congrArg (Nat.cast (R := ℝ)) hmul
  push_cast at hc
  have hpos : (0 : ℝ) < p.factorial * q.factorial * m.factorial * (m - 1).factorial := by
    positivity
  rw [show m + 1 + p + q - 1 = m + p + q by omega, show m + 1 - 2 + p = p + m - 1 by omega,
    show m + 1 - 2 + q = q + m - 1 by omega, show m + 1 - 1 = m by omega,
    show m + 1 - 2 = m - 1 by omega, eq_div_iff hpos.ne']
  push_cast; linarith

/-- Distinct `(p, q)` and `(r, s)` bihomogeneous harmonic subspaces on the complex unit sphere are
orthogonal in `L²(σ_n)`. -/
theorem biharmonicSphereSubmodule_orthogonal {n p q r s : ℕ} (hne : (p, q) ≠ (r, s))
    {f g : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)}
    (hf : f ∈ MvPolynomial.biharmonicSphereSubmodule n p q)
    (hg : g ∈ MvPolynomial.biharmonicSphereSubmodule n r s) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        star (f ζ) * g ζ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0 :=
  MvPolynomial.integral_star_biharmonicSphere_mul_uniformSphereMeasure_eq_zero_of_ne hf hg hne

/-- Orthogonal direct-sum decomposition of `(p, q)`-bihomogeneous polynomials on the complex unit
sphere into harmonic subspaces `H_{p - j, q - j}` for `0 ≤ j ≤ min p q` (`n ≥ 1`). -/
theorem bihomogeneousSphereSubmodule_eq_orthogonal_decomp {n : ℕ} [NeZero n] (p q : ℕ) :
    MvPolynomial.bihomogeneousSphereSubmodule n p q =
        (⨆ j ∈ Finset.range (min p q + 1),
          MvPolynomial.biharmonicSphereSubmodule n (p - j) (q - j)) ∧
      iSupIndep (fun j : Fin (min p q + 1) ↦
        MvPolynomial.biharmonicSphereSubmodule n (p - j.1) (q - j.1)) ∧
      (∀ i ∈ Finset.range (min p q + 1), ∀ j ∈ Finset.range (min p q + 1), i ≠ j →
        ∀ f ∈ MvPolynomial.biharmonicSphereSubmodule n (p - i) (q - i),
        ∀ g ∈ MvPolynomial.biharmonicSphereSubmodule n (p - j) (q - j),
          ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, star (f ζ) * g ζ
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0) :=
  ⟨MvPolynomial.bihomogeneousSphereSubmodule_eq_iSup_biharmonic p q,
    MvPolynomial.iSupIndep_biharmonicSphere_decomp n p q, fun i hi j hj hij _ hf _ hg ↦
      have := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (min_le_left p q)
      have := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (min_le_left p q)
      biharmonicSphereSubmodule_orthogonal
        (fun h ↦ hij (by have := congrArg Prod.fst h; omega)) hf hg⟩

/-- Uniform density in `C(S^{2n-1}, ℂ)` of the linear span of all `(p, q)`-bihomogeneous spherical
harmonic subspaces (`n ≥ 1`). -/
theorem dense_span_biharmonicSphere (n : ℕ) [NeZero n] :
    Dense ((⨆ p, ⨆ q, MvPolynomial.biharmonicSphereSubmodule n p q :
      Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
        Set C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :=
  MvPolynomial.dense_iSup_biharmonicSphereSubmodule

/-- For any finite-dimensional accessible subspace `S ⊆ C(S^{2n-1}, ℂ)` (`n ≥ 1`) and any point `x`
on the complex unit sphere, the projection constant of `S` equals both the operator norm of the
orthogonal projection `π_S : C(S^{2n-1}, ℂ) →L[ℂ] S` and the `L¹(σ_n)` norm of `z ↦ k_S(x, z)`. -/
theorem projectionConstant_complexSphere_of_isAccessible {n : ℕ} [NeZero n]
    {S : Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)} [FiniteDimensional ℂ S]
    (hAcc : (isRudinTriple_complexSphere n).IsAccessible S)
    (x : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (NormedSpace.projectionConstant ℂ S).toReal =
        ‖(isRudinTriple_complexSphere n).orthoProjCLM S‖ ∧
      ‖(isRudinTriple_complexSphere n).orthoProjCLM S‖ =
        ∫ z : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          ‖(isRudinTriple_complexSphere n).reproducingKernel S (x, z)‖
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) :=
  ⟨(isRudinTriple_complexSphere n).projectionConstant_toReal_eq_opNorm_of_isAccessible hAcc,
    (isRudinTriple_complexSphere n).opNorm_orthoProjCLM_eq_integral S hAcc.isSmulInvariant x⟩

/-- Basepoint `e₁` specialization of the minimal projection and reproducing-kernel integral formula
for accessible subspaces on the complex unit sphere (`n ≥ 1`). -/
theorem projectionConstant_complexSphere_e1 {n : ℕ} [NeZero n]
    {S : Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)} [FiniteDimensional ℂ S]
    (hAcc : (isRudinTriple_complexSphere n).IsAccessible S) :
    (NormedSpace.projectionConstant ℂ S).toReal =
      ∫ z : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖(isRudinTriple_complexSphere n).reproducingKernel S (e1 n, z)‖
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) :=
  (isRudinTriple_complexSphere n).projectionConstant_toReal_eq_integral_of_isAccessible hAcc (e1 n)

end Preliminaries

/-! ### Section 3: Coordinate conjugation and `(p, q) ↔ (q, p)` isometric symmetry -/

section ConjugationSymmetry

/-- Real-linear isometric involution of `EuclideanSpace ℂ (Fin n)` given by coordinatewise complex
conjugation `r ↦ star (z r)`. -/
noncomputable def conjEuclideanEquiv (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun z := WithLp.toLp 2 (fun r ↦ star (z r))
  invFun z := WithLp.toLp 2 (fun r ↦ star (z r))
  map_add' _ _ := by ext r; simp
  map_smul' c x := by
    ext r; change star ((c : ℂ) * x r) = (c : ℂ) * star (x r)
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  left_inv _ := by ext r; simp
  right_inv _ := by ext r; simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun r _ ↦ by change ‖star (x r)‖ ^ 2 = ‖x r‖ ^ 2; rw [norm_star]

@[simp, grind =]
theorem conjEuclideanEquiv_apply {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (r : Fin n) :
    conjEuclideanEquiv n z r = star (z r) := by rfl

@[simp, grind =]
theorem conjEuclideanEquiv_symm (n : ℕ) :
    (conjEuclideanEquiv n).symm = conjEuclideanEquiv n := by ext z r; rfl

/-- Involutive homeomorphism of the complex unit sphere sending `ζ` to its coordinatewise complex
conjugate `r ↦ star (ζ r)`. -/
noncomputable def conjCoordEquiv (n : ℕ) :
    sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  (conjEuclideanEquiv n).unitSphereIsometryEquiv.toHomeomorph

/-- Defining coordinate formula for `conjCoordEquiv`. -/
theorem conjCoordEquiv_def (n : ℕ) (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (r : Fin n) :
    (conjCoordEquiv n ζ : EuclideanSpace ℂ (Fin n)) r = star (ζ.1 r) := by
  rw [show (conjCoordEquiv n ζ : EuclideanSpace ℂ (Fin n)) = conjEuclideanEquiv n ζ from
    (conjEuclideanEquiv n).coe_unitSphereIsometryEquiv_apply ζ]; rfl

@[simp, grind =]
theorem coe_conjCoordEquiv_apply {n : ℕ} (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (r : Fin n) :
    (conjCoordEquiv n ζ : EuclideanSpace ℂ (Fin n)) r = star (ζ.1 r) :=
  conjCoordEquiv_def n ζ r

@[simp, grind =]
theorem conjCoordEquiv_conjCoordEquiv {n : ℕ} (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    conjCoordEquiv n (conjCoordEquiv n ζ) = ζ := by ext r; simp

@[simp, grind =]
theorem conjCoordEquiv_symm (n : ℕ) : (conjCoordEquiv n).symm = conjCoordEquiv n := by
  ext ζ r
  change ((conjEuclideanEquiv n).unitSphereIsometryEquiv.symm ζ : EuclideanSpace ℂ (Fin n)) r = _
  simp [conjCoordEquiv]

private noncomputable def compConjCoordLIE (n : ℕ) :
    C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) ≃ₗᵢ[ℂ]
      C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) where
  toFun f := f.comp (ContinuousMap.ofClass (conjCoordEquiv n))
  invFun f := f.comp (ContinuousMap.ofClass (conjCoordEquiv n))
  map_add' _ _ := by ext ζ; rfl
  map_smul' _ _ := by ext ζ; rfl
  left_inv f := by ext ζ; simp [ContinuousMap.comp_apply]
  right_inv f := by ext ζ; simp [ContinuousMap.comp_apply]
  norm_map' f := le_antisymm
    ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun ζ ↦ f.norm_coe_le_norm (conjCoordEquiv n ζ))
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun ζ ↦ by
      set g := f.comp (ContinuousMap.ofClass (conjCoordEquiv n))
      rw [show f ζ = g (conjCoordEquiv n ζ) by simp [g, ContinuousMap.comp_apply]]
      exact g.norm_coe_le_norm (conjCoordEquiv n ζ))

@[simp] private theorem compConjCoordLIE_apply {n : ℕ}
    (f : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ))
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    compConjCoordLIE n f ζ = f (conjCoordEquiv n ζ) := rfl

private noncomputable def swapVarsPoly (n : ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  MvPolynomial.rename Sum.swap

private theorem swapVarsPoly_complexSphereEval {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    MvPolynomial.complexSphereEval n (swapVarsPoly n P) =
      compConjCoordLIE n (MvPolynomial.complexSphereEval n P) := by
  ext ζ; rw [compConjCoordLIE_apply, MvPolynomial.complexSphereEval_apply,
    MvPolynomial.complexSphereEval_apply]; dsimp only [swapVarsPoly]
  induction P using MvPolynomial.induction_on with
  | C c => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | add A B hA hB => simp [hA, hB]
  | mul_X A i hA => rw [map_mul, map_mul, hA, map_mul]; congr 1; cases i <;> simp

private theorem swapVarsPoly_mem_bihomogeneousSubmodule {n p q : ℕ}
    {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hP : P ∈ MvPolynomial.bihomogeneousSubmodule n p q) :
    swapVarsPoly n P ∈ MvPolynomial.bihomogeneousSubmodule n q p := by
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs ↦ MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr ?_
  obtain ⟨hp, hq⟩ := (MvPolynomial.mem_bihomogeneousSubmodule_iff.mp hP) s hs
  dsimp only [swapVarsPoly]; rw [MvPolynomial.rename_monomial]
  have hswap : Function.Injective (Sum.swap : Fin n ⊕ Fin n → Fin n ⊕ Fin n) :=
    fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl
  rw [← show MvPolynomial.holoDeg (Finsupp.mapDomain Sum.swap s) = q from
      (Finset.sum_congr rfl fun r _ ↦
        Finsupp.mapDomain_apply_of_injective hswap s (Sum.inr r)).trans hq,
    ← show MvPolynomial.antiHoloDeg (Finsupp.mapDomain Sum.swap s) = p from
      (Finset.sum_congr rfl fun r _ ↦
        Finsupp.mapDomain_apply_of_injective hswap s (Sum.inl r)).trans hp]
  exact MvPolynomial.isBihomogeneous_monomial _ _

private theorem swapVarsPoly_mem_biharmonicSubmodule {n p q : ℕ}
    {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hP : P ∈ MvPolynomial.biharmonicSubmodule n p q) :
    swapVarsPoly n P ∈ MvPolynomial.biharmonicSubmodule n q p := by
  have hpderiv (i : Fin n ⊕ Fin n) (Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
      MvPolynomial.pderiv i (swapVarsPoly n Q) =
        swapVarsPoly n (MvPolynomial.pderiv (Sum.swap i) Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [swapVarsPoly]
    | add A B hA hB => simp [hA, hB]
    | mul_X A s hA =>
      rw [map_mul, MvPolynomial.pderiv_mul, hA, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
      congr 2; cases i <;> cases s <;> simp [swapVarsPoly, MvPolynomial.pderiv_X, Pi.single_apply]
  obtain ⟨hbi, hΔ⟩ := MvPolynomial.mem_biharmonicSubmodule_iff.mp hP
  refine MvPolynomial.mem_biharmonicSubmodule_iff.mpr
    ⟨MvPolynomial.mem_bihomogeneousSubmodule_iff.mp
      (swapVarsPoly_mem_bihomogeneousSubmodule
        (MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr hbi)), ?_⟩
  rw [MvPolynomial.complexLaplacian_apply, show (∑ r : Fin n,
      MvPolynomial.pderiv (Sum.inl r) (MvPolynomial.pderiv (Sum.inr r) (swapVarsPoly n P))) =
      swapVarsPoly n (MvPolynomial.complexLaplacian n P) by
    rw [MvPolynomial.complexLaplacian_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [hpderiv, hpderiv, Sum.swap_inl, Sum.swap_inr, MvPolynomial.pderiv_comm], hΔ, map_zero]

private theorem compConjCoordLIE_mem_bihomogeneous {n p q : ℕ}
    {f : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)}
    (hf : f ∈ MvPolynomial.bihomogeneousSphereSubmodule n p q) :
    compConjCoordLIE n f ∈ MvPolynomial.bihomogeneousSphereSubmodule n q p :=
  let ⟨P, hP, hPf⟩ := MvPolynomial.mem_bihomogeneousSphereSubmodule_iff.mp hf
  hPf ▸ MvPolynomial.mem_bihomogeneousSphereSubmodule_iff.mpr
    ⟨swapVarsPoly n P, swapVarsPoly_mem_bihomogeneousSubmodule hP, swapVarsPoly_complexSphereEval P⟩

private theorem compConjCoordLIE_mem_biharmonic {n p q : ℕ}
    {f : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)}
    (hf : f ∈ MvPolynomial.biharmonicSphereSubmodule n p q) :
    compConjCoordLIE n f ∈ MvPolynomial.biharmonicSphereSubmodule n q p :=
  let ⟨P, hP, hPf⟩ := MvPolynomial.mem_biharmonicSphereSubmodule_iff.mp hf
  hPf ▸ MvPolynomial.mem_biharmonicSphereSubmodule_iff.mpr
    ⟨swapVarsPoly n P, swapVarsPoly_mem_biharmonicSubmodule hP, swapVarsPoly_complexSphereEval P⟩

/-- Complex-linear isometric isomorphism `H_{p,q}(S^{2n-1}) ≃ₗᵢ[ℂ] H_{q,p}(S^{2n-1})` induced by
coordinatewise conjugation `f ↦ (ζ ↦ f (conj ζ))`. -/
noncomputable def biharmonicSphereSwapEquiv (n p q : ℕ) :
    MvPolynomial.biharmonicSphereSubmodule n p q ≃ₗᵢ[ℂ]
      MvPolynomial.biharmonicSphereSubmodule n q p where
  toFun f := ⟨compConjCoordLIE n f.1, compConjCoordLIE_mem_biharmonic f.2⟩
  invFun f := ⟨compConjCoordLIE n f.1, compConjCoordLIE_mem_biharmonic f.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  left_inv f := Subtype.ext ((compConjCoordLIE n).left_inv f.1)
  right_inv f := Subtype.ext ((compConjCoordLIE n).right_inv f.1)
  norm_map' f := (compConjCoordLIE n).norm_map f.1

@[simp, grind =]
theorem coe_biharmonicSphereSwapEquiv_apply {n p q : ℕ}
    (f : MvPolynomial.biharmonicSphereSubmodule n p q)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (biharmonicSphereSwapEquiv n p q f).1 ζ = f.1 (conjCoordEquiv n ζ) := by rfl

@[simp, grind =]
theorem biharmonicSphereSwapEquiv_symm (n p q : ℕ) :
    (biharmonicSphereSwapEquiv n p q).symm = biharmonicSphereSwapEquiv n q p := by rfl

/-- Complex-linear isometric isomorphism `P_{p,q}(S^{2n-1}) ≃ₗᵢ[ℂ] P_{q,p}(S^{2n-1})` induced by
coordinatewise conjugation `f ↦ (ζ ↦ f (conj ζ))`. -/
noncomputable def bihomogeneousSphereSwapEquiv (n p q : ℕ) :
    MvPolynomial.bihomogeneousSphereSubmodule n p q ≃ₗᵢ[ℂ]
      MvPolynomial.bihomogeneousSphereSubmodule n q p where
  toFun f := ⟨compConjCoordLIE n f.1, compConjCoordLIE_mem_bihomogeneous f.2⟩
  invFun f := ⟨compConjCoordLIE n f.1, compConjCoordLIE_mem_bihomogeneous f.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  left_inv f := Subtype.ext ((compConjCoordLIE n).left_inv f.1)
  right_inv f := Subtype.ext ((compConjCoordLIE n).right_inv f.1)
  norm_map' f := (compConjCoordLIE n).norm_map f.1

@[simp, grind =]
theorem coe_bihomogeneousSphereSwapEquiv_apply {n p q : ℕ}
    (f : MvPolynomial.bihomogeneousSphereSubmodule n p q)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (bihomogeneousSphereSwapEquiv n p q f).1 ζ = f.1 (conjCoordEquiv n ζ) := by rfl

@[simp, grind =]
theorem bihomogeneousSphereSwapEquiv_symm (n p q : ℕ) :
    (bihomogeneousSphereSwapEquiv n p q).symm = bihomogeneousSphereSwapEquiv n q p := by rfl

/-- Symmetry of the projection constant of `(p, q)`-bihomogeneous spherical harmonics under
swapping `p` and `q`. -/
theorem projectionConstant_biharmonicSphere_comm (n p q : ℕ) :
    NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) =
      NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n q p) :=
  (biharmonicSphereSwapEquiv n p q).projectionConstant_eq

/-- Symmetry of the projection constant of `(p, q)`-bihomogeneous spherical polynomials under
swapping `p` and `q`. -/
theorem projectionConstant_bihomogeneousSphere_comm (n p q : ℕ) :
    NormedSpace.projectionConstant ℂ (MvPolynomial.bihomogeneousSphereSubmodule n p q) =
      NormedSpace.projectionConstant ℂ (MvPolynomial.bihomogeneousSphereSubmodule n q p) :=
  (bihomogeneousSphereSwapEquiv n p q).projectionConstant_eq

end ConjugationSymmetry

/-! ### Section 4: Equivariance domain witness for the definition of accessibility -/

section AccessibilityDomainWitness

/-- Concrete witness on the complex sphere Rudin triple (`n = 2`) showing why equivariance in the
definition of accessibility must be quantified over all `f ∈ C(K, ℂ)` rather than only `f ∈ S`:
for `S = ℋ_{0, 0}(S³)` (the constant functions), point evaluation `f ↦ f(e₁) • 1` is a continuous
linear retraction onto `S` that commutes with `U(2)` on every `f ∈ S` yet differs from the
orthogonal projection `π_S`. -/
theorem exists_retraction_biharmonicZero_ne_orthoProj :
    let S := MvPolynomial.biharmonicSphereSubmodule 2 0 0
    ∃ Q : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, ℂ) →L[ℂ] S,
      (∀ s : S, Q s.1 = s) ∧
      (∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) (f : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, ℂ)),
        f ∈ S → (Q (ContinuousMap.compSmulCLM U f)).1 = ContinuousMap.compSmulCLM U (Q f).1) ∧
      Q ≠ (isRudinTriple_complexSphere 2).orthoProjCLM S := by
  let K := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1
  let S := MvPolynomial.biharmonicSphereSubmodule 2 0 0
  have h1_mem : (1 : C(K, ℂ)) ∈ S := by
    rw [MvPolynomial.mem_biharmonicSphereSubmodule_iff]
    refine ⟨1, ?_, by ext ζ; simp⟩
    rw [MvPolynomial.biharmonicSubmodule_zero_right, MvPolynomial.mem_bihomogeneousSubmodule_iff]
    simpa using MvPolynomial.isBihomogeneous_C 2 (1 : ℂ)
  have hspan_eq : Submodule.span ℂ {(1 : C(K, ℂ))} = S := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h1_mem)) ?_
    have h1_ne : (1 : C(K, ℂ)) ≠ 0 := fun h ↦
      one_ne_zero (congrArg (fun f : C(K, ℂ) ↦ f (e1 2)) h)
    rw [finrank_span_singleton h1_ne, finrank_biharmonicSphere_eq_factorial_div le_rfl 0 0]
    norm_num
  have hconst : ∀ s : S, s.1 = s.1 (e1 2) • (1 : C(K, ℂ)) := fun s ↦ by
    have hs_span : s.1 ∈ Submodule.span ℂ {(1 : C(K, ℂ))} := hspan_eq.symm ▸ s.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hs_span
    have hce : c = s.1 (e1 2) := by
      have hv := congrArg (fun f : C(K, ℂ) ↦ f (e1 2)) hc
      simpa only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one] using hv
    rw [← hce, hc]
  have hnorm_one_le : ‖(1 : C(K, ℂ))‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp
  let Q : C(K, ℂ) →L[ℂ] S :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨f (e1 2) • (1 : C(K, ℂ)), Submodule.smul_mem S _ h1_mem⟩
        map_add' := fun _ _ ↦ Subtype.ext (by ext ζ; simp [add_smul])
        map_smul' := fun _ _ ↦ Subtype.ext (by ext ζ; simp [mul_smul]) }
      1 fun f ↦ by
        rw [one_mul]
        change ‖f (e1 2) • (1 : C(K, ℂ))‖ ≤ ‖f‖
        calc ‖f (e1 2) • (1 : C(K, ℂ))‖
            = ‖f (e1 2)‖ * ‖(1 : C(K, ℂ))‖ := norm_smul _ _
          _ ≤ ‖f (e1 2)‖ * 1 := mul_le_mul_of_nonneg_left hnorm_one_le (norm_nonneg _)
          _ = ‖f (e1 2)‖ := mul_one _
          _ ≤ ‖f‖ := f.norm_coe_le_norm (e1 2)
  refine ⟨Q, fun s ↦ Subtype.ext (hconst s).symm, fun U f hf ↦ ?_, fun hQeq ↦ ?_⟩
  · have hf_const : f = f (e1 2) • (1 : C(K, ℂ)) := hconst ⟨f, hf⟩
    have hUf : ContinuousMap.compSmulCLM U f = f := by
      ext ζ
      rw [ContinuousMap.compSmulCLM_apply]
      conv_lhs => rw [hf_const]
      conv_rhs => rw [hf_const]
      simp
    rw [hUf]
    ext ζ
    rw [ContinuousMap.compSmulCLM_apply]
    change (f (e1 2) • (1 : C(K, ℂ))) ζ = (f (e1 2) • (1 : C(K, ℂ))) (U • ζ)
    simp
  · let i0 : Fin 2 := ⟨0, NeZero.pos 2⟩
    let φ0 : C(K, ℂ) := MvPolynomial.complexSphereEval 2 (MvPolynomial.X (Sum.inl i0))
    have hφ0_mem : φ0 ∈ MvPolynomial.biharmonicSphereSubmodule 2 1 0 :=
      MvPolynomial.mem_biharmonicSphereSubmodule_iff.mpr ⟨MvPolynomial.X (Sum.inl i0), by
        rw [MvPolynomial.biharmonicSubmodule_zero_right,
          MvPolynomial.mem_bihomogeneousSubmodule_iff]
        exact MvPolynomial.isBihomogeneous_X_inl i0, rfl⟩
    have horth0 : (isRudinTriple_complexSphere 2).orthoProjCLM S φ0 = 0 := by
      rw [(isRudinTriple_complexSphere 2).orthoProjCLM_eq_iff]
      intro s hs
      simpa using biharmonicSphereSubmodule_orthogonal (by decide : (0, 0) ≠ (1, 0)) hs hφ0_mem
    have h10 := congrArg (fun u : S ↦ u.1 (e1 2))
      ((DFunLike.congr_fun hQeq φ0).trans horth0)
    have hQφ0 : (Q φ0).1 (e1 2) = 1 := by
      change (φ0 (e1 2) • (1 : C(K, ℂ))) (e1 2) = 1
      rw [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
      dsimp only [φ0]
      rw [MvPolynomial.complexSphereEval_apply, MvPolynomial.evalComplexConj_X_inl, coe_e1,
        PiLp.single_eq_same]
    rw [hQφ0] at h10
    simp at h10

end AccessibilityDomainWitness

end Papers.arxiv_2411_12579
