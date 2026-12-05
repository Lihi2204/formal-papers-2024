module

/- Source paper attribution (adapted work):
   Adapted from: Luis Chiner Carrillo, "Generalized Loci on Real Inner Product Vector Spaces",
   arXiv:2402.17884v1, https://arxiv.org/abs/2402.17884v1.
   Copyright (c) 2024 Luis Chiner Carrillo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import Papers.arxiv_2402_17884.Defs

/-!
# Coordinate Isomorphism and Gram-Matrix Loci in Real Inner Product Spaces

This module equips the coordinate space `Fin d → ℝ` associated with an ordered basis
`b : Module.Basis (Fin d) ℝ V` of a finite-dimensional real inner product space `V` with the
pulled-back real inner product and norm via a dedicated wrapper type `WithBasisInner b` (avoiding
typeclass instance diamonds on `Fin d → ℝ`), establishes the explicit Gram-matrix formulas for the
pulled-back inner product and norm, constructs the coordinate linear isometry equivalence
`basisCoordEquiv b : V ≃ₗᵢ[ℝ] WithBasisInner b`, and proves that generalized loci are preserved
under linear isometry equivalences, under coordinate isomorphisms, and under orthonormal-basis
identifications with `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Papers.arxiv_2402_17884.WithBasisInner`: coordinate wrapper over `Fin d → ℝ` carrying the
  pulled-back `NormedAddCommGroup` and `InnerProductSpace ℝ` structures from `V` along an ordered
  basis `b : Module.Basis (Fin d) ℝ V`.
* `Papers.arxiv_2402_17884.toCoordsEquiv`: coordinate linear equivalence
  `WithBasisInner b ≃ₗ[ℝ] (Fin d → ℝ)`.
* `Papers.arxiv_2402_17884.basisGramInner` and `Papers.arxiv_2402_17884.basisGramNorm`: explicit
  Gram-matrix inner product `∑ i, ∑ j, a i * c j * ⟪b i, b j⟫_ℝ` and induced norm
  `Real.sqrt (basisGramInner b a a)` on `Fin d → ℝ`.
* `basisGramInner_eq_inner`, `basisGramNorm_eq_norm`,
  `Papers.arxiv_2402_17884.inner_withBasisInner_eq_basisGramInner`,
  `Papers.arxiv_2402_17884.norm_withBasisInner_eq_basisGramNorm`,
  `Papers.arxiv_2402_17884.basisGramInner_eq_euclidean_of_orthonormal`, and
  `Papers.arxiv_2402_17884.basisGramNorm_eq_euclidean_of_orthonormal`: Gram-matrix identities and
  reduction to the standard Euclidean inner product and norm for orthonormal bases.
* `Papers.arxiv_2402_17884.basisCoordEquiv`: coordinate linear isometry equivalence
  `V ≃ₗᵢ[ℝ] WithBasisInner b`.
* `Papers.arxiv_2402_17884.focalNormSum_linearIsometryEquiv`,
  `Papers.arxiv_2402_17884.mem_generalizedLocus_linearIsometryEquiv_iff`, and
  `image_generalizedLocus_linearIsometryEquiv`: invariance of focal norm sums
  and generalized loci under arbitrary linear isometry equivalences `e : V ≃ₗᵢ[ℝ] W`.
* `Papers.arxiv_2402_17884.mem_generalizedLocus_basisCoordEquiv_iff`,
  `Papers.arxiv_2402_17884.image_generalizedLocus_basisCoordEquiv`,
  `Papers.arxiv_2402_17884.focalNormSum_eq_sum_basisGramNorm`,
  `Papers.arxiv_2402_17884.equivFun_mem_iff_mem_generalizedLocus`, and
  `Papers.arxiv_2402_17884.image_generalizedLocus_equivFun`: equivalence of generalized loci in `V`
  and in coordinate space under `basisCoordEquiv b` and `b.equivFun`.
* `Papers.arxiv_2402_17884.image_generalizedLocus_orthonormalBasis` and
  `Papers.arxiv_2402_17884.image_generalizedLocus_equivFun_of_orthonormal`: specialization to
  `EuclideanSpace ℝ (Fin d)` for orthonormal bases.

## Source correspondence

Formalizes material from Luis Chiner Carrillo, *Generalized Loci on Real Inner Product Vector
Spaces* (`arXiv:2402.17884v1`, `main.tex`):

* Section 1 (Theorem 5, coordinate-isomorphism preview, lines 317–324):
  `Papers.arxiv_2402_17884.image_generalizedLocus_basisCoordEquiv`,
  `Papers.arxiv_2402_17884.image_generalizedLocus_equivFun`.
* Section 4.1 (Theorem 20, lines 1831–2023):
  - Gram-matrix inner product and norm formulas (lines 1863, 1881–1898, 1926, 2019):
    `Papers.arxiv_2402_17884.basisGramInner`, `Papers.arxiv_2402_17884.basisGramNorm`,
    `basisGramInner_eq_inner`, `basisGramNorm_eq_norm`,
    `Papers.arxiv_2402_17884.inner_withBasisInner_eq_basisGramInner`,
    `Papers.arxiv_2402_17884.norm_withBasisInner_eq_basisGramNorm`.
  - Equivalence of generalized loci under coordinate isomorphism (Theorem 20,
    lines 1832–2010): `Papers.arxiv_2402_17884.basisCoordEquiv`,
    `Papers.arxiv_2402_17884.focalNormSum_linearIsometryEquiv`,
    `Papers.arxiv_2402_17884.mem_generalizedLocus_linearIsometryEquiv_iff`,
    `Papers.arxiv_2402_17884.image_generalizedLocus_linearIsometryEquiv`,
    `Papers.arxiv_2402_17884.mem_generalizedLocus_basisCoordEquiv_iff`,
    `Papers.arxiv_2402_17884.image_generalizedLocus_basisCoordEquiv`,
    `Papers.arxiv_2402_17884.equivFun_mem_iff_mem_generalizedLocus`,
    `Papers.arxiv_2402_17884.image_generalizedLocus_equivFun`,
    `Papers.arxiv_2402_17884.image_generalizedLocus_orthonormalBasis`.
-/

namespace Papers.arxiv_2402_17884

open scoped InnerProductSpace

public section

/-! ### Coordinate Space with Basis-Induced Inner Product -/

/-- Wrapper around coordinate tuples `Fin d → ℝ` carrying the inner product and norm induced from
a real inner product space `V` via an ordered basis `b : Module.Basis (Fin d) ℝ V`. -/
@[ext]
structure WithBasisInner {V : Type*} {d : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : Module.Basis (Fin d) ℝ V) where
  /-- Coordinate tuple in `Fin d → ℝ` with respect to the ordered basis `b`. -/
  toCoords : Fin d → ℝ

section BasisInner

variable {V : Type*} {d : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {b : Module.Basis (Fin d) ℝ V}

/-- Coordinatewise additive commutative group structure on `WithBasisInner b`. -/
instance : AddCommGroup (WithBasisInner b) where
  add x y := ⟨x.toCoords + y.toCoords⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toCoords⟩
  sub x y := ⟨x.toCoords - y.toCoords⟩
  nsmul n x := ⟨n • x.toCoords⟩
  zsmul n x := ⟨n • x.toCoords⟩
  add_assoc x y z := WithBasisInner.ext (add_assoc x.toCoords y.toCoords z.toCoords)
  zero_add x := WithBasisInner.ext (zero_add x.toCoords)
  add_zero x := WithBasisInner.ext (add_zero x.toCoords)
  nsmul_zero x := WithBasisInner.ext (zero_nsmul x.toCoords)
  nsmul_succ n x := WithBasisInner.ext (succ_nsmul x.toCoords n)
  zsmul_zero' x := WithBasisInner.ext (zero_zsmul x.toCoords)
  zsmul_succ' n x := WithBasisInner.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.toCoords = (n : ℤ) • x.toCoords + x.toCoords
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := WithBasisInner.ext (by
    change Int.negSucc n • x.toCoords = -(((n + 1 : ℕ) : ℤ) • x.toCoords)
    exact negSucc_zsmul x.toCoords n)
  neg_add_cancel x := WithBasisInner.ext (neg_add_cancel x.toCoords)
  sub_eq_add_neg x y := WithBasisInner.ext (sub_eq_add_neg x.toCoords y.toCoords)
  add_comm x y := WithBasisInner.ext (add_comm x.toCoords y.toCoords)

/-- Coordinatewise `ℝ`-module structure on `WithBasisInner b`. -/
instance : Module ℝ (WithBasisInner b) where
  smul c x := ⟨c • x.toCoords⟩
  one_smul x := WithBasisInner.ext (one_smul ℝ x.toCoords)
  mul_smul c₁ c₂ x := WithBasisInner.ext (mul_smul c₁ c₂ x.toCoords)
  smul_zero c := WithBasisInner.ext (smul_zero c)
  smul_add c x y := WithBasisInner.ext (smul_add c x.toCoords y.toCoords)
  add_smul c₁ c₂ x := WithBasisInner.ext (add_smul c₁ c₂ x.toCoords)
  zero_smul x := WithBasisInner.ext (zero_smul ℝ x.toCoords)

@[simp]
theorem toCoords_zero : (0 : WithBasisInner b).toCoords = 0 :=
  rfl

@[simp]
theorem toCoords_add (x y : WithBasisInner b) :
    (x + y).toCoords = x.toCoords + y.toCoords :=
  rfl

@[simp]
theorem toCoords_neg (x : WithBasisInner b) :
    (-x).toCoords = -x.toCoords :=
  rfl

@[simp]
theorem toCoords_sub (x y : WithBasisInner b) :
    (x - y).toCoords = x.toCoords - y.toCoords :=
  rfl

@[simp]
theorem toCoords_smul (c : ℝ) (x : WithBasisInner b) :
    (c • x).toCoords = c • x.toCoords :=
  rfl

/-- Linear equivalence identifying `WithBasisInner b` with coordinate tuples `Fin d → ℝ`. -/
def toCoordsEquiv (b : Module.Basis (Fin d) ℝ V) : WithBasisInner b ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun := WithBasisInner.toCoords
  invFun := WithBasisInner.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem toCoordsEquiv_apply (b : Module.Basis (Fin d) ℝ V) (x : WithBasisInner b) :
    toCoordsEquiv b x = x.toCoords := by
  rfl

@[simp]
theorem toCoordsEquiv_symm_apply (b : Module.Basis (Fin d) ℝ V) (a : Fin d → ℝ) :
    (toCoordsEquiv b).symm a = ⟨a⟩ := by
  rfl

/-- Normed additive commutative group structure on `WithBasisInner b` pulled back from `V` along
the inverse coordinate equivalence `b.equivFun.symm ∘ WithBasisInner.toCoords`. -/
noncomputable instance : NormedAddCommGroup (WithBasisInner b) :=
  NormedAddCommGroup.induced (WithBasisInner b) V
    ((toCoordsEquiv b).trans b.equivFun.symm)
    ((toCoordsEquiv b).trans b.equivFun.symm).injective

/-- Real inner product space structure on `WithBasisInner b` pulled back from `V` along the inverse
coordinate equivalence `b.equivFun.symm ∘ WithBasisInner.toCoords`. -/
noncomputable instance : InnerProductSpace ℝ (WithBasisInner b) :=
  InnerProductSpace.induced ((toCoordsEquiv b).trans b.equivFun.symm)

/-! ### Gram-Matrix Inner Product and Norm Formulas -/

/-- Gram-matrix inner product on coordinate tuples `Fin d → ℝ` induced by an ordered basis `b` of
a real inner product space `V`: `∑ i, ∑ j, a i * c j * ⟪b i, b j⟫_ℝ`. -/
noncomputable def basisGramInner (b : Module.Basis (Fin d) ℝ V) (a c : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, a i * c j * ⟪b i, b j⟫_ℝ

/-- Gram-matrix norm on coordinate tuples `Fin d → ℝ` induced by an ordered basis `b` of a real
inner product space `V`: `Real.sqrt (basisGramInner b a a)`. -/
noncomputable def basisGramNorm (b : Module.Basis (Fin d) ℝ V) (a : Fin d → ℝ) : ℝ :=
  Real.sqrt (basisGramInner b a a)

/-- Definitional unfolding of `basisGramInner`. -/
theorem basisGramInner_def (b : Module.Basis (Fin d) ℝ V) (a c : Fin d → ℝ) :
    basisGramInner b a c = ∑ i : Fin d, ∑ j : Fin d, a i * c j * ⟪b i, b j⟫_ℝ := by
  rfl

/-- Definitional unfolding of `basisGramNorm`. -/
theorem basisGramNorm_def (b : Module.Basis (Fin d) ℝ V) (a : Fin d → ℝ) :
    basisGramNorm b a = Real.sqrt (basisGramInner b a a) := by
  rfl

/-- The Gram-matrix inner product of the basis coordinates of `v, w : V` equals `⟪v, w⟫_ℝ`. -/
theorem basisGramInner_eq_inner (b : Module.Basis (Fin d) ℝ V) (v w : V) :
    basisGramInner b (b.equivFun v) (b.equivFun w) = ⟪v, w⟫_ℝ := by
  conv_rhs => rw [← b.sum_equivFun v, ← b.sum_equivFun w]
  rw [basisGramInner_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

/-- The Gram-matrix inner product of coordinate tuples `a, c : Fin d → ℝ` equals the inner product
in `V` of the reconstructed vectors `b.equivFun.symm a` and `b.equivFun.symm c`. -/
theorem basisGramInner_eq_inner_symm (b : Module.Basis (Fin d) ℝ V) (a c : Fin d → ℝ) :
    basisGramInner b a c = ⟪b.equivFun.symm a, b.equivFun.symm c⟫_ℝ := by
  have h := basisGramInner_eq_inner b (b.equivFun.symm a) (b.equivFun.symm c)
  rwa [b.equivFun.apply_symm_apply, b.equivFun.apply_symm_apply] at h

/-- Symmetry of the Gram-matrix inner product on coordinate tuples. -/
theorem basisGramInner_symm (b : Module.Basis (Fin d) ℝ V) (a c : Fin d → ℝ) :
    basisGramInner b a c = basisGramInner b c a := by
  rw [basisGramInner_eq_inner_symm, basisGramInner_eq_inner_symm, real_inner_comm]

/-- Non-negativity of the diagonal Gram-matrix quadratic form `basisGramInner b a a`. -/
theorem basisGramInner_self_nonneg (b : Module.Basis (Fin d) ℝ V) (a : Fin d → ℝ) :
    0 ≤ basisGramInner b a a := by
  rw [basisGramInner_eq_inner_symm]
  exact real_inner_self_nonneg

/-- Non-negativity of `basisGramNorm b a`. -/
theorem basisGramNorm_nonneg (b : Module.Basis (Fin d) ℝ V) (a : Fin d → ℝ) :
    0 ≤ basisGramNorm b a :=
  Real.sqrt_nonneg _

/-- Squaring `basisGramNorm b a` recovers the diagonal Gram-matrix inner product
`basisGramInner b a a`. -/
theorem basisGramNorm_sq (b : Module.Basis (Fin d) ℝ V) (a : Fin d → ℝ) :
    basisGramNorm b a ^ 2 = basisGramInner b a a :=
  Real.sq_sqrt (basisGramInner_self_nonneg b a)

/-- The Gram-matrix norm of the basis coordinates of `v : V` equals `‖v‖`. -/
theorem basisGramNorm_eq_norm (b : Module.Basis (Fin d) ℝ V) (v : V) :
    basisGramNorm b (b.equivFun v) = ‖v‖ := by
  rw [basisGramNorm_def, basisGramInner_eq_inner, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg v)]

/-- The Gram-matrix norm of a coordinate tuple `a : Fin d → ℝ` equals the norm of the reconstructed
vector `b.equivFun.symm a` in `V`. -/
theorem basisGramNorm_eq_norm_symm (b : Module.Basis (Fin d) ℝ V) (a : Fin d → ℝ) :
    basisGramNorm b a = ‖b.equivFun.symm a‖ := by
  have h := basisGramNorm_eq_norm b (b.equivFun.symm a)
  rwa [b.equivFun.apply_symm_apply] at h

/-- The inner product on `WithBasisInner b` is given by `basisGramInner b` on coordinate tuples. -/
theorem inner_withBasisInner_eq_basisGramInner (x y : WithBasisInner b) :
    ⟪x, y⟫_ℝ = basisGramInner b x.toCoords y.toCoords := by
  exact (basisGramInner_eq_inner_symm b x.toCoords y.toCoords).symm

/-- The norm on `WithBasisInner b` is given by `basisGramNorm b` on coordinate tuples. -/
theorem norm_withBasisInner_eq_basisGramNorm (x : WithBasisInner b) :
    ‖x‖ = basisGramNorm b x.toCoords := by
  exact (basisGramNorm_eq_norm_symm b x.toCoords).symm

/-- When the ordered basis `b` is orthonormal, `basisGramInner b` reduces to the standard dot
product `∑ i, a i * c i` on `Fin d → ℝ`. -/
theorem basisGramInner_eq_euclidean_of_orthonormal (hb : Orthonormal ℝ b) (a c : Fin d → ℝ) :
    basisGramInner b a c = ∑ i : Fin d, a i * c i := by
  rw [basisGramInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [hb.1 i]
  · intro j _ hji
    simp [orthonormal_iff_ite.mp hb i j, hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- When the ordered basis `b` is orthonormal, `basisGramNorm b a` equals the standard Euclidean
norm of `WithLp.toLp 2 a` in `EuclideanSpace ℝ (Fin d)`. -/
theorem basisGramNorm_eq_euclidean_of_orthonormal (hb : Orthonormal ℝ b) (a : Fin d → ℝ) :
    basisGramNorm b a = ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d))‖ := by
  rw [basisGramNorm_def, basisGramInner_eq_euclidean_of_orthonormal hb, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-! ### Coordinate Linear Isometry Equivalence -/

/-- Coordinate linear isometry equivalence `V ≃ₗᵢ[ℝ] WithBasisInner b` mapping each vector `v` to
its coordinate tuple `⟨b.equivFun v⟩` with respect to the ordered basis `b`. -/
noncomputable def basisCoordEquiv (b : Module.Basis (Fin d) ℝ V) :
    V ≃ₗᵢ[ℝ] WithBasisInner b where
  toLinearEquiv := b.equivFun.trans (toCoordsEquiv b).symm
  norm_map' v := by
    change ‖b.equivFun.symm (b.equivFun v)‖ = ‖v‖
    simp

/-- Evaluating `basisCoordEquiv b` on `v : V` yields `⟨b.equivFun v⟩`. -/
theorem basisCoordEquiv_apply (b : Module.Basis (Fin d) ℝ V) (v : V) :
    basisCoordEquiv b v = ⟨b.equivFun v⟩ := by
  rfl

@[simp]
theorem basisCoordEquiv_toCoords (b : Module.Basis (Fin d) ℝ V) (v : V) :
    (basisCoordEquiv b v).toCoords = b.equivFun v := by
  rfl

@[simp]
theorem basisCoordEquiv_symm_apply (b : Module.Basis (Fin d) ℝ V) (x : WithBasisInner b) :
    (basisCoordEquiv b).symm x = b.equivFun.symm x.toCoords := by
  rfl

end BasisInner

/-! ### Invariance of Generalized Loci under Linear Isometry Equivalences -/

section LinearIsometryEquiv

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A linear isometry equivalence `e : V ≃ₗᵢ[ℝ] W` preserves `focalNormSum` when both the focal
points and the evaluation point are mapped by `e`. -/
theorem focalNormSum_linearIsometryEquiv {n : ℕ} (e : V ≃ₗᵢ[ℝ] W) (α : Fin n → ℝ)
    (x : Fin n → V) (z : V) :
    focalNormSum α (fun i ↦ e (x i)) (e z) = focalNormSum α x z := by
  simp only [focalNormSum_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_sub, e.norm_map]

/-- A point `z : V` belongs to `generalizedLocus α x c` if and only if its image `e z` under a
linear isometry equivalence `e : V ≃ₗᵢ[ℝ] W` belongs to the locus with focal points `e (x i)`. -/
theorem mem_generalizedLocus_linearIsometryEquiv_iff {n : ℕ} (e : V ≃ₗᵢ[ℝ] W)
    (α : Fin n → ℝ) (x : Fin n → V) (c : ℝ) (z : V) :
    e z ∈ generalizedLocus α (fun i ↦ e (x i)) c ↔ z ∈ generalizedLocus α x c := by
  rw [mem_generalizedLocus_iff, mem_generalizedLocus_iff, focalNormSum_linearIsometryEquiv]

/-- The image of a generalized locus under a linear isometry equivalence `e : V ≃ₗᵢ[ℝ] W` equals
the generalized locus in `W` with mapped focal points `e (x i)`. -/
theorem image_generalizedLocus_linearIsometryEquiv {n : ℕ} (e : V ≃ₗᵢ[ℝ] W)
    (α : Fin n → ℝ) (x : Fin n → V) (c : ℝ) :
    e '' generalizedLocus α x c = generalizedLocus α (fun i ↦ e (x i)) c := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (mem_generalizedLocus_linearIsometryEquiv_iff e α x c z).mpr hz
  · intro hw
    refine ⟨e.symm w, (mem_generalizedLocus_linearIsometryEquiv_iff e α x c (e.symm w)).mp ?_,
      e.apply_symm_apply w⟩
    rwa [e.apply_symm_apply]

end LinearIsometryEquiv

/-! ### Equivalence of Generalized Loci under Coordinate Isomorphisms -/

section CoordinateLoci

variable {V : Type*} {d : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Under `basisCoordEquiv b : V ≃ₗᵢ[ℝ] WithBasisInner b`, the coordinate representative of `z`
belongs to the coordinate-space generalized locus with mapped focal points if and only if `z`
belongs to the original generalized locus in `V`. -/
theorem mem_generalizedLocus_basisCoordEquiv_iff {n : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (α : Fin n → ℝ) (x : Fin n → V) (c : ℝ) (z : V) :
    basisCoordEquiv b z ∈ generalizedLocus α (fun i ↦ basisCoordEquiv b (x i)) c ↔
      z ∈ generalizedLocus α x c :=
  mem_generalizedLocus_linearIsometryEquiv_iff (basisCoordEquiv b) α x c z

/-- The image of a generalized locus in `V` under `basisCoordEquiv b` equals the generalized locus
in `WithBasisInner b` with mapped focal points `basisCoordEquiv b (x i)`. -/
theorem image_generalizedLocus_basisCoordEquiv {n : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (α : Fin n → ℝ) (x : Fin n → V) (c : ℝ) :
    basisCoordEquiv b '' generalizedLocus α x c =
      generalizedLocus α (fun i ↦ basisCoordEquiv b (x i)) c :=
  image_generalizedLocus_linearIsometryEquiv (basisCoordEquiv b) α x c

/-- Evaluating `focalNormSum` in `V` agrees with the weighted sum of `basisGramNorm` distances
between the corresponding coordinate tuples in `Fin d → ℝ`. -/
theorem focalNormSum_eq_sum_basisGramNorm {n : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (α : Fin n → ℝ) (x : Fin n → V) (z : V) :
    focalNormSum α x z = ∑ i, α i * basisGramNorm b (b.equivFun z - b.equivFun (x i)) := by
  rw [focalNormSum_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_sub, basisGramNorm_eq_norm]

/-- A vector `z : V` lies in `generalizedLocus α x c` if and only if its basis coordinate tuple
`b.equivFun z : Fin d → ℝ` satisfies the corresponding Gram-norm locus equation with coordinate
focal points `b.equivFun (x i)`. -/
theorem equivFun_mem_iff_mem_generalizedLocus {n : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (α : Fin n → ℝ) (x : Fin n → V) (c : ℝ) (z : V) :
    b.equivFun z ∈ {a : Fin d → ℝ |
      ∑ i, α i * basisGramNorm b (a - b.equivFun (x i)) = c} ↔
      z ∈ generalizedLocus α x c := by
  rw [Set.mem_ofPred_eq, mem_generalizedLocus_iff, focalNormSum_eq_sum_basisGramNorm]

/-- The image of `generalizedLocus α x c` under `b.equivFun : V ≃ₗ[ℝ] (Fin d → ℝ)` equals the
coordinate-space locus defined via `basisGramNorm b` and coordinate focal points
`b.equivFun (x i)`. -/
theorem image_generalizedLocus_equivFun {n : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (α : Fin n → ℝ) (x : Fin n → V) (c : ℝ) :
    b.equivFun '' generalizedLocus α x c =
      {a : Fin d → ℝ | ∑ i, α i * basisGramNorm b (a - b.equivFun (x i)) = c} := by
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (equivFun_mem_iff_mem_generalizedLocus b α x c z).mpr hz
  · intro ha
    refine ⟨b.equivFun.symm a,
      (equivFun_mem_iff_mem_generalizedLocus b α x c (b.equivFun.symm a)).mp ?_,
      b.equivFun.apply_symm_apply a⟩
    rwa [b.equivFun.apply_symm_apply]

/-- For an orthonormal basis `e : OrthonormalBasis (Fin d) ℝ V`, the coordinate representation
`e.repr : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)` maps a generalized locus in `V` onto the generalized
locus in `EuclideanSpace ℝ (Fin d)` with mapped focal points `e.repr (x i)`. -/
theorem image_generalizedLocus_orthonormalBasis {n : ℕ} (e : OrthonormalBasis (Fin d) ℝ V)
    (α : Fin n → ℝ) (x : Fin n → V) (c : ℝ) :
    e.repr '' generalizedLocus α x c =
      generalizedLocus α (fun i ↦ e.repr (x i)) c :=
  image_generalizedLocus_linearIsometryEquiv e.repr α x c

/-- When an ordered basis `b : Module.Basis (Fin d) ℝ V` is orthonormal, the map
`v ↦ WithLp.toLp 2 (b.equivFun v)` sends `generalizedLocus α x c` onto the standard Euclidean
generalized locus in `EuclideanSpace ℝ (Fin d)` with focal points
`WithLp.toLp 2 (b.equivFun (x i))`. -/
theorem image_generalizedLocus_equivFun_of_orthonormal {n : ℕ} {b : Module.Basis (Fin d) ℝ V}
    (hb : Orthonormal ℝ b) (α : Fin n → ℝ) (x : Fin n → V) (c : ℝ) :
    (fun v ↦ (WithLp.toLp 2 (b.equivFun v) : EuclideanSpace ℝ (Fin d))) ''
        generalizedLocus α x c =
      generalizedLocus α (fun i ↦ (WithLp.toLp 2 (b.equivFun (x i)) :
        EuclideanSpace ℝ (Fin d))) c := by
  have hrepr : ∀ v : V,
      (WithLp.toLp 2 (b.equivFun v) : EuclideanSpace ℝ (Fin d)) =
        (b.toOrthonormalBasis hb).repr v := by
    intro v
    apply WithLp.ofLp_injective 2
    ext i
    rw [WithLp.ofLp_toLp, OrthonormalBasis.repr_apply_apply, Module.Basis.coe_toOrthonormalBasis]
    conv_rhs => rw [← b.sum_equivFun v]
    rw [inner_sum, Finset.sum_eq_single i]
    · simp [real_inner_smul_right, hb.1 i]
    · intro j _ hji
      simp [real_inner_smul_right, orthonormal_iff_ite.mp hb i j, hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hrepr]
  exact image_generalizedLocus_orthonormalBasis (b.toOrthonormalBasis hb) α x c

end CoordinateLoci

end

end Papers.arxiv_2402_17884
