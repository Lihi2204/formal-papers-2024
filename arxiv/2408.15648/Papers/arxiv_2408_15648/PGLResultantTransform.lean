module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Polynomial.ProjectiveLine
public import PaperLib.Dynamics.Polynomial.RationalIterate
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Papers.arxiv_2408_15648.RationalMapModels
import PaperLib.Dynamics.Polynomial.HomogeneousResultant
import PaperLib.FieldTheory.RatFunc.FractionDegree
import TauCeti.Algebra.Polynomial.Homogenize
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Resultants of Rational Maps and PGL₂(ℚ) Conjugation Transformation Law

Formalizes the integer resultant `Res(φ)` of a univariate rational map `φ ∈ ℚ(z)` via its
normalized primitive homogeneous representative, conjugation `φ^A = A⁻¹ ∘ φ ∘ A` by
`A ∈ PGL₂(K)`, compatibility with projective evaluation on `ℙ¹(K)`, degree invariance, and the
integer resultant scaling law `(g : ℤ)^(2d) |Res(φ^A)| = |Δ|^(d² + d) |Res(φ)|` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.projResultant`, `Papers.arxiv_2408_15648.ratMapResultant`,
  `Papers.arxiv_2408_15648.ratMapResultant_ne_zero`: integer resultant of a projective coefficient
  point and of a rational map in `RatFunc ℚ`.
* `Papers.arxiv_2408_15648.glActP1`, `Papers.arxiv_2408_15648.pglActP1`,
  `Papers.arxiv_2408_15648.ratMapEvalP1`, `Papers.arxiv_2408_15648.conjPairNum`,
  `Papers.arxiv_2408_15648.conjPairDen`, `Papers.arxiv_2408_15648.conjByGL`,
  `Papers.arxiv_2408_15648.conjByPGL`: `PGL(2, K)` action on `ℙ¹(K)` and conjugation of rational
  maps.
* `Papers.arxiv_2408_15648.resultant_conjPair`, `Papers.arxiv_2408_15648.ratMapDeg_conjByPGL`,
  `Papers.arxiv_2408_15648.ratMapEvalP1_conjByPGL`,
  `Papers.arxiv_2408_15648.ratMapResultant_conjByPGL_transform`,
  `Papers.arxiv_2408_15648.exists_int_matrix_lift_pgl`: resultant identity for conjugated
  polynomial pairs, degree invariance, projective evaluation equivariance, and integer resultant
  scaling law under `PGL(2, ℚ)` conjugation.

## Source correspondence

* `arXiv:2408.15648v3`, Section 4.1 (`v5_Submitted.tex:661-666`): resultant `Res(φ)` on
  normalized primitive homogeneous coordinates.
* `arXiv:2408.15648v3`, Section 4.1 (`v5_Submitted.tex:680-681, 690-699`): `PGL₂(ℚ)` conjugation
  `φ^A := A⁻¹ ∘ φ ∘ A` and resultant transformation law under primitive integer matrix lifts.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open scoped Polynomial MatrixGroups

/-! ### 1. Resultant of projective coefficient points and rational maps -/

/-- Integer resultant `𝔯(Q)` of a projective point `P = [Q] ∈ ℙ^{2d+1}(ℚ)`, evaluated on its unique
normalized primitive integer representative `projToPrimTuple P`. -/
noncomputable def projResultant {d : ℕ} (P : ProjCoeffSpace d) : ℤ :=
  MvPolynomial.eval (projToPrimTuple P).1 (genericResultant d)

theorem projResultant_def {d : ℕ} (P : ProjCoeffSpace d) :
    projResultant P = MvPolynomial.eval (projToPrimTuple P).1 (genericResultant d) :=
  rfl

@[simp, grind =]
theorem projResultant_ne_zero_iff {d : ℕ} {P : ProjCoeffSpace d} :
    projResultant P ≠ 0 ↔ P ∈ ratMapLocus d :=
  Iff.rfl

/-- Evaluating `projResultant` on `primTupleToProj Q` recovers `eval Q (genericResultant d)`. -/
@[simp]
theorem projResultant_primTupleToProj {d : ℕ}
    (Q : {Q : Fin (2 * d + 2) → ℤ // IsNormalizedPrimTuple Q}) :
    projResultant (primTupleToProj Q) = MvPolynomial.eval Q.1 (genericResultant d) := by
  rw [projResultant_def]
  have hQ : projToPrimTuple (primTupleToProj Q) = Q := (primTupleEquivProj (2 * d + 1)).left_inv Q
  rw [hQ]

/-- Because `genericResultant d` has even degree `2 * d`, `projResultant` on the projective point of
any coprime integer tuple `Q` equals `eval Q (genericResultant d)` regardless of sign. -/
theorem projResultant_mk_of_gcd_eq_one {d : ℕ} {Q : Fin (2 * d + 2) → ℤ}
    (hgcd : Finset.univ.gcd Q = 1) :
    projResultant
        (Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q)
          (intCast_comp_ne_zero (ne_zero_of_gcd_eq_one hgcd))) =
      MvPolynomial.eval Q (genericResultant d) := by
  let P : ProjCoeffSpace d :=
    Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q) (intCast_comp_ne_zero (ne_zero_of_gcd_eq_one hgcd))
  rcases isNormalizedPrimTuple_xor_neg hgcd with ⟨hQ, _⟩ | ⟨_, hnQ⟩
  · change projResultant (primTupleToProj ⟨Q, hQ⟩) = _
    exact projResultant_primTupleToProj ⟨Q, hQ⟩
  · have hP : P = primTupleToProj ⟨-Q, hnQ⟩ := by
      rw [primTupleToProj_def, Projectivization.mk_eq_mk_iff ℚ]
      exact ⟨-1, by ext i; simp⟩
    change projResultant P = _
    rw [hP, projResultant_primTupleToProj]
    have hneg : (-Q : Fin (2 * d + 2) → ℤ) = fun i ↦ (-1 : ℤ) * Q i := by ext i; simp
    change MvPolynomial.aeval (-Q) (genericResultant d) =
      MvPolynomial.aeval Q (genericResultant d)
    rw [hneg, isHomogeneous_aeval_smul (isHomogeneous_genericResultant d) (-1 : ℤ) Q]
    simp [pow_mul]

/-- Integer resultant `Res(φ)` of a univariate rational map `φ ∈ ℚ(X)`, defined via its normalized
primitive homogeneous coordinate tuple. -/
noncomputable def ratMapResultant (φ : RatFunc ℚ) : ℤ :=
  projResultant (ratMapPoint φ rfl)

theorem ratMapResultant_def (φ : RatFunc ℚ) :
    ratMapResultant φ = projResultant (ratMapPoint φ rfl) :=
  rfl

@[simp]
theorem ratMapPoint_projResultant {d : ℕ} (φ : RatFunc ℚ) (hφ : ratMapDeg φ = d) :
    projResultant (ratMapPoint φ hφ) = ratMapResultant φ := by
  subst hφ
  rfl

@[simp]
theorem ratMapResultant_locusToRatMap {d : ℕ} (hd : 1 ≤ d) (P : ratMapLocus d) :
    ratMapResultant (locusToRatMap P) = projResultant P.1 := by
  have hdeg : ratMapDeg (locusToRatMap P) = d := ratMapDeg_locusToRatMap hd P
  rw [← ratMapPoint_projResultant (locusToRatMap P) hdeg]
  have hpt : ratMapPoint (locusToRatMap P) hdeg = P.1 :=
    congrArg Subtype.val ((ratMapEquivLocus hd).right_inv P)
  rw [hpt]

/-- Every rational map `φ ∈ ℚ(X)` of degree `d ≥ 1` has nonzero integer resultant. -/
theorem ratMapResultant_ne_zero {φ : RatFunc ℚ} (hφ : 1 ≤ ratMapDeg φ) :
    ratMapResultant φ ≠ 0 :=
  ratMapPoint_mem_ratMapLocus hφ φ rfl

/-! ### 2. `PGL(2, K)` action on `ℙ¹(K)` and rational-map conjugation -/

/-- Action of `M ∈ GL₂(K)` on `ℙ¹(K)` via linear fractional transformations. -/
noncomputable def glActP1 {K : Type*} [Field K] (M : GL (Fin 2) K) (z : P1 K) : P1 K :=
  P1.mkHom (M.1 0 0 * z.toVec 0 + M.1 0 1 * z.toVec 1)
    (M.1 1 0 * z.toVec 0 + M.1 1 1 * z.toVec 1)

theorem glActP1_def {K : Type*} [Field K] (M : GL (Fin 2) K) (z : P1 K) :
    glActP1 M z =
      P1.mkHom (M.1 0 0 * z.toVec 0 + M.1 0 1 * z.toVec 1)
        (M.1 1 0 * z.toVec 0 + M.1 1 1 * z.toVec 1) :=
  rfl

private lemma glActP1_vec_ne_zero {K : Type*} [Field K] (M : GL (Fin 2) K)
    {v : Fin 2 → K} (hv : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    M.1 0 0 * v 0 + M.1 0 1 * v 1 ≠ 0 ∨ M.1 1 0 * v 0 + M.1 1 1 * v 1 ≠ 0 := by
  by_contra! h0
  have hmul : M.1.mulVec v = 0 := by
    ext i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.2
  have hv0 : v = 0 := by
    have := congrArg (M⁻¹.1.mulVec) hmul
    simpa [Matrix.mulVec_mulVec] using this
  rcases hv with h | h <;> exact h (congrFun hv0 _)

private lemma glActP1_mkHom {K : Type*} [Field K] (M : GL (Fin 2) K) {x y : K}
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    glActP1 M (P1.mkHom x y) =
      P1.mkHom (M.1 0 0 * x + M.1 0 1 * y) (M.1 1 0 * x + M.1 1 1 * y) := by
  obtain ⟨u, hu⟩ := P1.exists_smul_toVec_mkHom hxy
  have h0 : (P1.mkHom x y).toVec 0 = (u⁻¹ : Kˣ) * x := by
    have h0' := hu 0
    simp only [Matrix.cons_val_zero] at h0'
    calc (P1.mkHom x y).toVec 0 = (u⁻¹ : Kˣ) * ((u : K) * (P1.mkHom x y).toVec 0) := by
          simp
      _ = (u⁻¹ : Kˣ) * x := by rw [h0']
  have h1 : (P1.mkHom x y).toVec 1 = (u⁻¹ : Kˣ) * y := by
    have h1' := hu 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1'
    calc (P1.mkHom x y).toVec 1 = (u⁻¹ : Kˣ) * ((u : K) * (P1.mkHom x y).toVec 1) := by
          simp
      _ = (u⁻¹ : Kˣ) * y := by rw [h1']
  rw [glActP1_def, h0, h1]
  have hmul0 : M.1 0 0 * ((u⁻¹ : Kˣ) * x) + M.1 0 1 * ((u⁻¹ : Kˣ) * y) =
      (u⁻¹ : Kˣ) * (M.1 0 0 * x + M.1 0 1 * y) := by ring
  have hmul1 : M.1 1 0 * ((u⁻¹ : Kˣ) * x) + M.1 1 1 * ((u⁻¹ : Kˣ) * y) =
      (u⁻¹ : Kˣ) * (M.1 1 0 * x + M.1 1 1 * y) := by ring
  rw [hmul0, hmul1, P1.mkHom_mul_left _ _ (Units.ne_zero u⁻¹)]

private lemma glActP1_one {K : Type*} [Field K] (z : P1 K) :
    glActP1 1 z = z := by
  simp [glActP1_def]

private lemma glActP1_mul {K : Type*} [Field K] (M₁ M₂ : GL (Fin 2) K) (z : P1 K) :
    glActP1 (M₁ * M₂) z = glActP1 M₁ (glActP1 M₂ z) := by
  have hz : z.toVec 0 ≠ 0 ∨ z.toVec 1 ≠ 0 := by
    by_contra! h
    exact z.toVec_ne_zero (by ext i; fin_cases i <;> simp [h])
  rw [glActP1_def M₂ z, glActP1_mkHom M₁ (glActP1_vec_ne_zero M₂ hz), glActP1_def]
  congr 1 <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma glActP1_scalar {K : Type*} [Field K] (u : Kˣ) (z : P1 K) :
    glActP1 (Matrix.GeneralLinearGroup.scalar (Fin 2) u) z = z := by
  rw [glActP1_def]
  have h00 : (Matrix.GeneralLinearGroup.scalar (Fin 2) u).1 0 0 = (u : K) := by
    simp [Matrix.GeneralLinearGroup.coe_scalar]
  have h01 : (Matrix.GeneralLinearGroup.scalar (Fin 2) u).1 0 1 = 0 := by
    simp [Matrix.GeneralLinearGroup.coe_scalar]
  have h10 : (Matrix.GeneralLinearGroup.scalar (Fin 2) u).1 1 0 = 0 := by
    simp [Matrix.GeneralLinearGroup.coe_scalar]
  have h11 : (Matrix.GeneralLinearGroup.scalar (Fin 2) u).1 1 1 = (u : K) := by
    simp [Matrix.GeneralLinearGroup.coe_scalar]
  rw [h00, h01, h10, h11, zero_mul, zero_mul, add_zero, zero_add,
    P1.mkHom_mul_left _ _ u.ne_zero, P1.mkHom_toVec]

/-- Action of `A ∈ PGL₂(K)` on `ℙ¹(K)` induced by `glActP1`. -/
noncomputable def pglActP1 {K : Type*} [Field K] (A : PGL(2, K)) (z : P1 K) : P1 K :=
  Quotient.liftOn' A (fun M ↦ glActP1 M z) fun M₁ M₂ h ↦ by
    obtain ⟨u, hu⟩ := (Matrix.ProjGenLinGroup.mk_eq_mk_iff (g₁ := M₁) (g₂ := M₂)).mp
      (Quotient.sound h)
    rw [← hu, glActP1_mul, glActP1_scalar]

@[simp]
theorem pglActP1_mk {K : Type*} [Field K] (M : GL (Fin 2) K) (z : P1 K) :
    pglActP1 (Matrix.ProjGenLinGroup.mk M) z = glActP1 M z :=
  rfl

@[simp]
theorem pglActP1_one {K : Type*} [Field K] (z : P1 K) :
    pglActP1 1 z = z :=
  glActP1_one z

theorem pglActP1_mul {K : Type*} [Field K] (A B : PGL(2, K)) (z : P1 K) :
    pglActP1 (A * B) z = pglActP1 A (pglActP1 B z) := by
  induction A using Matrix.ProjGenLinGroup.induction_on with | mk M₁ =>
  induction B using Matrix.ProjGenLinGroup.induction_on with | mk M₂ =>
  rw [← map_mul, pglActP1_mk, pglActP1_mk, pglActP1_mk, glActP1_mul]

/-- Projective evaluation `ℙ¹(K) → ℙ¹(K)` induced by a univariate rational function `φ ∈ K(X)`. -/
noncomputable def ratMapEvalP1 {K : Type*} [Field K] (φ : RatFunc K) (z : P1 K) : P1 K :=
  Polynomial.evalP1 K (ratMapDeg φ) φ.num φ.denom z

theorem ratMapEvalP1_def {K : Type*} [Field K] (φ : RatFunc K) (z : P1 K) :
    ratMapEvalP1 φ z = Polynomial.evalP1 K (ratMapDeg φ) φ.num φ.denom z :=
  rfl

/-- Numerator polynomial of `(a b; c e)⁻¹ ∘ (p : q) ∘ (a b; c e)` using the adjugate `(e -b; -c a)`
over any commutative ring `R`. -/
noncomputable def conjPairNum {R : Type*} [CommRing R] (d : ℕ) (p q : R[X])
    (a b c e : R) : R[X] :=
  Polynomial.C e *
      Polynomial.homComp d p (Polynomial.C a * Polynomial.X + Polynomial.C b)
        (Polynomial.C c * Polynomial.X + Polynomial.C e) -
    Polynomial.C b *
      Polynomial.homComp d q (Polynomial.C a * Polynomial.X + Polynomial.C b)
        (Polynomial.C c * Polynomial.X + Polynomial.C e)

/-- Denominator polynomial of `(a b; c e)⁻¹ ∘ (p : q) ∘ (a b; c e)` using the adjugate
`(e -b; -c a)` over any commutative ring `R`. -/
noncomputable def conjPairDen {R : Type*} [CommRing R] (d : ℕ) (p q : R[X])
    (a b c e : R) : R[X] :=
  -Polynomial.C c *
      Polynomial.homComp d p (Polynomial.C a * Polynomial.X + Polynomial.C b)
        (Polynomial.C c * Polynomial.X + Polynomial.C e) +
    Polynomial.C a *
      Polynomial.homComp d q (Polynomial.C a * Polynomial.X + Polynomial.C b)
        (Polynomial.C c * Polynomial.X + Polynomial.C e)

theorem conjPairNum_def {R : Type*} [CommRing R] (d : ℕ) (p q : R[X]) (a b c e : R) :
    conjPairNum d p q a b c e =
      Polynomial.C e *
          Polynomial.homComp d p (Polynomial.C a * Polynomial.X + Polynomial.C b)
            (Polynomial.C c * Polynomial.X + Polynomial.C e) -
        Polynomial.C b *
          Polynomial.homComp d q (Polynomial.C a * Polynomial.X + Polynomial.C b)
            (Polynomial.C c * Polynomial.X + Polynomial.C e) :=
  rfl

theorem conjPairDen_def {R : Type*} [CommRing R] (d : ℕ) (p q : R[X]) (a b c e : R) :
    conjPairDen d p q a b c e =
      -Polynomial.C c *
          Polynomial.homComp d p (Polynomial.C a * Polynomial.X + Polynomial.C b)
            (Polynomial.C c * Polynomial.X + Polynomial.C e) +
        Polynomial.C a *
          Polynomial.homComp d q (Polynomial.C a * Polynomial.X + Polynomial.C b)
            (Polynomial.C c * Polynomial.X + Polynomial.C e) :=
  rfl

private lemma natDegree_linear_le {R : Type*} [CommRing R] (a b : R) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans
    (max_le ?_ ((Polynomial.natDegree_C b).le.trans (Nat.zero_le 1)))
  exact (Polynomial.natDegree_C_mul_le a Polynomial.X).trans Polynomial.natDegree_X_le

private lemma natDegree_conjPairNum_le {R : Type*} [CommRing R] (d : ℕ) (p q : R[X])
    (a b c e : R) : (conjPairNum d p q a b c e).natDegree ≤ d := by
  rw [conjPairNum_def]
  have h1 := Polynomial.natDegree_homComp_le d p (natDegree_linear_le a b) (natDegree_linear_le c e)
  have h2 := Polynomial.natDegree_homComp_le d q (natDegree_linear_le a b) (natDegree_linear_le c e)
  rw [mul_one] at h1 h2
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans h1
  · exact (Polynomial.natDegree_C_mul_le _ _).trans h2

private lemma natDegree_conjPairDen_le {R : Type*} [CommRing R] (d : ℕ) (p q : R[X])
    (a b c e : R) : (conjPairDen d p q a b c e).natDegree ≤ d := by
  rw [conjPairDen_def, ← Polynomial.C_neg]
  have h1 := Polynomial.natDegree_homComp_le d p (natDegree_linear_le a b) (natDegree_linear_le c e)
  have h2 := Polynomial.natDegree_homComp_le d q (natDegree_linear_le a b) (natDegree_linear_le c e)
  rw [mul_one] at h1 h2
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans h1
  · exact (Polynomial.natDegree_C_mul_le _ _).trans h2

private lemma map_conjPairNum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ) (p q : R[X]) (a b c e : R) :
    (conjPairNum d p q a b c e).map f =
      conjPairNum d (p.map f) (q.map f) (f a) (f b) (f c) (f e) := by
  simp [conjPairNum_def, Polynomial.map_homComp]

private lemma map_conjPairDen {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ) (p q : R[X]) (a b c e : R) :
    (conjPairDen d p q a b c e).map f =
      conjPairDen d (p.map f) (q.map f) (f a) (f b) (f c) (f e) := by
  simp [conjPairDen_def, Polynomial.map_homComp]

private lemma conjPairNum_C_mul {R : Type*} [CommRing R] (d : ℕ) (r : R) (p q : R[X])
    (a b c e : R) :
    conjPairNum d (Polynomial.C r * p) (Polynomial.C r * q) a b c e =
      Polynomial.C r * conjPairNum d p q a b c e := by
  rw [conjPairNum_def, conjPairNum_def, Polynomial.homComp_C_mul, Polynomial.homComp_C_mul]
  ring

private lemma conjPairDen_C_mul {R : Type*} [CommRing R] (d : ℕ) (r : R) (p q : R[X])
    (a b c e : R) :
    conjPairDen d (Polynomial.C r * p) (Polynomial.C r * q) a b c e =
      Polynomial.C r * conjPairDen d p q a b c e := by
  rw [conjPairDen_def, conjPairDen_def, Polynomial.homComp_C_mul, Polynomial.homComp_C_mul]
  ring

private lemma conjPairNum_scale_mat {R : Type*} [CommRing R] (d : ℕ) (p q : R[X])
    (a b c e u : R) :
    conjPairNum d p q (a * u) (b * u) (c * u) (e * u) =
      Polynomial.C (u ^ (d + 1)) * conjPairNum d p q a b c e := by
  have hu1 : Polynomial.C (a * u) * Polynomial.X + Polynomial.C (b * u) =
      Polynomial.C u * (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
    simp [mul_comm _ u, mul_add, mul_assoc]
  have hu2 : Polynomial.C (c * u) * Polynomial.X + Polynomial.C (e * u) =
      Polynomial.C u * (Polynomial.C c * Polynomial.X + Polynomial.C e) := by
    simp [mul_comm _ u, mul_add, mul_assoc]
  rw [conjPairNum_def, conjPairNum_def, hu1, hu2, Polynomial.homComp_C_mul_right,
    Polynomial.homComp_C_mul_right, pow_succ, Polynomial.C_mul, Polynomial.C_mul,
    Polynomial.C_mul]
  ring

private lemma conjPairDen_scale_mat {R : Type*} [CommRing R] (d : ℕ) (p q : R[X])
    (a b c e u : R) :
    conjPairDen d p q (a * u) (b * u) (c * u) (e * u) =
      Polynomial.C (u ^ (d + 1)) * conjPairDen d p q a b c e := by
  have hu1 : Polynomial.C (a * u) * Polynomial.X + Polynomial.C (b * u) =
      Polynomial.C u * (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
    simp [mul_comm _ u, mul_add, mul_assoc]
  have hu2 : Polynomial.C (c * u) * Polynomial.X + Polynomial.C (e * u) =
      Polynomial.C u * (Polynomial.C c * Polynomial.X + Polynomial.C e) := by
    simp [mul_comm _ u, mul_add, mul_assoc]
  rw [conjPairDen_def, conjPairDen_def, hu1, hu2, Polynomial.homComp_C_mul_right,
    Polynomial.homComp_C_mul_right, pow_succ, Polynomial.C_mul, Polynomial.C_mul,
    Polynomial.C_mul]
  ring

/-- Conjugation of `φ ∈ K(X)` by `M ∈ GL₂(K)`: `φ^M = M⁻¹ ∘ φ ∘ M`. -/
noncomputable def conjByGL {K : Type*} [Field K] (φ : RatFunc K) (M : GL (Fin 2) K) :
    RatFunc K :=
  algebraMap K[X] (RatFunc K)
      (conjPairNum (ratMapDeg φ) φ.num φ.denom (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1)) /
    algebraMap K[X] (RatFunc K)
      (conjPairDen (ratMapDeg φ) φ.num φ.denom (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1))

private lemma conjByGL_mul_scalar {K : Type*} [Field K] (φ : RatFunc K) (M : GL (Fin 2) K)
    (u : Kˣ) :
    conjByGL φ (M * Matrix.GeneralLinearGroup.scalar (Fin 2) u) = conjByGL φ M := by
  have h00 : (M * Matrix.GeneralLinearGroup.scalar (Fin 2) u).1 0 0 = M.1 0 0 * u.1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (M * Matrix.GeneralLinearGroup.scalar (Fin 2) u).1 0 1 = M.1 0 1 * u.1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (M * Matrix.GeneralLinearGroup.scalar (Fin 2) u).1 1 0 = M.1 1 0 * u.1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (M * Matrix.GeneralLinearGroup.scalar (Fin 2) u).1 1 1 = M.1 1 1 * u.1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  unfold conjByGL
  rw [h00, h01, h10, h11, conjPairNum_scale_mat, conjPairDen_scale_mat, map_mul, map_mul]
  have hc_ne : algebraMap K[X] (RatFunc K) (Polynomial.C ((u : K) ^ (ratMapDeg φ + 1))) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero _ u.ne_zero))
  exact mul_div_mul_left _ _ hc_ne

/-- Conjugation `φ^A := A⁻¹ ∘ φ ∘ A` of a rational map `φ ∈ K(X)` by `A ∈ PGL₂(K)`. -/
noncomputable def conjByPGL {K : Type*} [Field K] (φ : RatFunc K) (A : PGL(2, K)) : RatFunc K :=
  Quotient.liftOn' A (conjByGL φ) fun M₁ M₂ h ↦ by
    obtain ⟨u, hu⟩ := (Matrix.ProjGenLinGroup.mk_eq_mk_iff (g₁ := M₁) (g₂ := M₂)).mp
      (Quotient.sound h)
    rw [← hu, conjByGL_mul_scalar]

@[simp]
theorem conjByPGL_mk {K : Type*} [Field K] (φ : RatFunc K) (M : GL (Fin 2) K) :
    conjByPGL φ (Matrix.ProjGenLinGroup.mk M) = conjByGL φ M :=
  rfl

@[simp]
theorem conjByPGL_one {K : Type*} [Field K] (φ : RatFunc K) :
    conjByPGL φ 1 = φ := by
  change conjByGL φ 1 = φ
  unfold conjByGL
  have hnum_le : φ.num.natDegree ≤ ratMapDeg φ := le_max_left _ _
  have hden_le : φ.denom.natDegree ≤ ratMapDeg φ := le_max_right _ _
  simp only [Units.val_one, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    conjPairNum_def, conjPairDen_def, map_one, map_zero, one_mul, zero_mul, add_zero, zero_add,
    sub_zero, neg_zero, Polynomial.homComp_X_one hnum_le, Polynomial.homComp_X_one hden_le,
    RatFunc.num_div_denom]

private lemma neg_one_pow_mul_self {R : Type*} [CommRing R] (d : ℕ) :
    (-1 : R) ^ (d * d) = (-1 : R) ^ d := by
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : Even ((k + k) * (k + k)) := ⟨2 * k * k, by ring⟩
    have h2 : Even (k + k) := ⟨k, rfl⟩
    rw [h1.neg_one_pow, h2.neg_one_pow]
  · have h1 : Odd ((2 * k + 1) * (2 * k + 1)) := ⟨2 * k ^ 2 + 2 * k, by ring⟩
    have h2 : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [h1.neg_one_pow, h2.neg_one_pow]

private lemma resultant_linear_comb {K : Type*} [Field K] {d : ℕ} {P₁ Q₁ : K[X]}
    (hP : P₁.natDegree ≤ d) (hQ : Q₁.natDegree ≤ d) (s t w z : K) :
    Polynomial.resultant (Polynomial.C s * P₁ + Polynomial.C t * Q₁)
        (Polynomial.C w * P₁ + Polynomial.C z * Q₁) d d =
      (s * z - t * w) ^ d * Polynomial.resultant P₁ Q₁ d d := by
  let L₁ := Polynomial.C s * P₁ + Polynomial.C t * Q₁
  have hL₁ : L₁.natDegree ≤ d :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le s P₁).trans hP)
        ((Polynomial.natDegree_C_mul_le t Q₁).trans hQ))
  by_cases hs : s ≠ 0
  · have hsd : s ^ d ≠ 0 := pow_ne_zero d hs
    refine mul_left_cancel₀ hsd ?_
    calc s ^ d * Polynomial.resultant L₁ (Polynomial.C w * P₁ + Polynomial.C z * Q₁) d d
        = Polynomial.resultant L₁
            (Polynomial.C s * (Polynomial.C w * P₁ + Polynomial.C z * Q₁)) d d :=
          (Polynomial.resultant_C_mul_right L₁ _ d d s).symm
      _ = Polynomial.resultant L₁
            (Polynomial.C (s * z - t * w) * Q₁ + L₁ * Polynomial.C w) d d := by
          congr 2
          simp only [L₁, map_sub, map_mul]
          ring
      _ = Polynomial.resultant L₁ (Polynomial.C (s * z - t * w) * Q₁) d d :=
          Polynomial.resultant_add_mul_right L₁ _ (Polynomial.C w) d d
            (by have := Polynomial.natDegree_C w; omega) hL₁
      _ = (s * z - t * w) ^ d * Polynomial.resultant (Polynomial.C s * P₁ + Q₁ * Polynomial.C t)
            Q₁ d d := by
          rw [Polynomial.resultant_C_mul_right]
          congr 2
          simp only [L₁]
          ring
      _ = (s * z - t * w) ^ d * Polynomial.resultant (Polynomial.C s * P₁) Q₁ d d := by
          rw [Polynomial.resultant_add_mul_left _ Q₁ (Polynomial.C t) d d
            (by have := Polynomial.natDegree_C t; omega) hQ]
      _ = s ^ d * ((s * z - t * w) ^ d * Polynomial.resultant P₁ Q₁ d d) := by
          rw [Polynomial.resultant_C_mul_left]
          ring
  · push Not at hs
    subst hs
    have h0P : Polynomial.C (0 : K) * P₁ = 0 := by simp
    rw [h0P, zero_add, zero_mul, zero_sub]
    by_cases ht : t = 0
    · subst ht
      have h0Q : Polynomial.C (0 : K) * Q₁ = 0 := by simp
      rw [h0Q, zero_mul, neg_zero]
      rcases eq_or_ne d 0 with rfl | hd0
      · simp
      · simp [zero_pow hd0]
    · have hcomb : Polynomial.C w * P₁ + Polynomial.C z * Q₁ =
          Polynomial.C w * P₁ + (Polynomial.C t * Q₁) * Polynomial.C (z * t⁻¹) := by
        have htz : (Polynomial.C t * Q₁) * Polynomial.C (z * t⁻¹) = Polynomial.C z * Q₁ := by
          rw [mul_right_comm, ← Polynomial.C_mul]
          have hmul : t * (z * t⁻¹) = z := by field_simp [ht]
          rw [hmul]
        rw [htz]
      rw [hcomb, Polynomial.resultant_add_mul_right (Polynomial.C t * Q₁) (Polynomial.C w * P₁)
        (Polynomial.C (z * t⁻¹)) d d
        (by have := Polynomial.natDegree_C (z * t⁻¹); omega)
        ((Polynomial.natDegree_C_mul_le t Q₁).trans hQ),
        Polynomial.resultant_C_mul_left, Polynomial.resultant_C_mul_right,
        Polynomial.resultant_comm Q₁ P₁ d d, neg_one_pow_mul_self]
      have hneg : (-(t * w)) ^ d = (-1 : K) ^ d * t ^ d * w ^ d := by
        rw [show -(t * w) = (-1 : K) * t * w by ring, mul_pow, mul_pow]
      rw [hneg]
      ring

private lemma resultant_linear_one_one {R : Type*} [CommRing R] (a b c e : R) :
    Polynomial.resultant (Polynomial.C a * Polynomial.X + Polynomial.C b)
        (Polynomial.C c * Polynomial.X + Polynomial.C e) 1 1 =
      a * e - b * c := by
  rw [Polynomial.resultant, Matrix.det_fin_two]
  have h00 : Polynomial.sylvester (Polynomial.C a * Polynomial.X + Polynomial.C b)
      (Polynomial.C c * Polynomial.X + Polynomial.C e) 1 1 0 0 = e := by
    rw [Polynomial.sylvester_apply_of_lt _ _ 0 0 (by decide)]
    simp
  have h01 : Polynomial.sylvester (Polynomial.C a * Polynomial.X + Polynomial.C b)
      (Polynomial.C c * Polynomial.X + Polynomial.C e) 1 1 0 1 = b := by
    rw [Polynomial.sylvester_apply_of_le _ _ 0 1 (by decide)]
    simp
  have h10 : Polynomial.sylvester (Polynomial.C a * Polynomial.X + Polynomial.C b)
      (Polynomial.C c * Polynomial.X + Polynomial.C e) 1 1 1 0 = c := by
    rw [Polynomial.sylvester_apply_of_lt _ _ 1 0 (by decide)]
    simp
  have h11 : Polynomial.sylvester (Polynomial.C a * Polynomial.X + Polynomial.C b)
      (Polynomial.C c * Polynomial.X + Polynomial.C e) 1 1 1 1 = a := by
    rw [Polynomial.sylvester_apply_of_le _ _ 1 1 (by decide)]
    simp
  rw [h00, h01, h10, h11]
  ring

/-- Resultant identity for `(conjPairNum, conjPairDen)` over any field `K`. -/
theorem resultant_conjPair {K : Type*} [Field K] {d : ℕ} {p q : K[X]}
    (hmax : max p.natDegree q.natDegree = d) (a b c e : K) :
    Polynomial.resultant (conjPairNum d p q a b c e) (conjPairDen d p q a b c e) d d =
      (a * e - b * c) ^ (d ^ 2 + d) * Polynomial.resultant p q d d := by
  let u := Polynomial.C a * Polynomial.X + Polynomial.C b
  let v := Polynomial.C c * Polynomial.X + Polynomial.C e
  have hu : u.natDegree ≤ 1 := natDegree_linear_le a b
  have hv : v.natDegree ≤ 1 := natDegree_linear_le c e
  have hP₁ : (Polynomial.homComp d p u v).natDegree ≤ d := by
    simpa using Polynomial.natDegree_homComp_le d p hu hv
  have hQ₁ : (Polynomial.homComp d q u v).natDegree ≤ d := by
    simpa using Polynomial.natDegree_homComp_le d q hu hv
  have houter :
      Polynomial.resultant (conjPairNum d p q a b c e) (conjPairDen d p q a b c e) d d =
        (a * e - b * c) ^ d *
          Polynomial.resultant (Polynomial.homComp d p u v) (Polynomial.homComp d q u v) d d := by
    rw [conjPairNum_def, conjPairDen_def, sub_eq_add_neg]
    change Polynomial.resultant
        (Polynomial.C e * Polynomial.homComp d p u v +
          -(Polynomial.C b * Polynomial.homComp d q u v))
        (-Polynomial.C c * Polynomial.homComp d p u v +
          Polynomial.C a * Polynomial.homComp d q u v) d d = _
    rw [show -(Polynomial.C b * Polynomial.homComp d q u v) =
        Polynomial.C (-b) * Polynomial.homComp d q u v by simp,
      show -Polynomial.C c * Polynomial.homComp d p u v =
        Polynomial.C (-c) * Polynomial.homComp d p u v by simp,
      resultant_linear_comb hP₁ hQ₁ e (-b) (-c) a]
    congr 2
    ring
  have hinner :
      Polynomial.resultant (Polynomial.homComp d p u v) (Polynomial.homComp d q u v) d d =
        (a * e - b * c) ^ (d ^ 2) * Polynomial.resultant p q d d := by
    have hp_le : p.natDegree ≤ d := hmax ▸ le_max_left _ _
    have hq_le : q.natDegree ≤ d := hmax ▸ le_max_right _ _
    rcases max_choice p.natDegree q.natDegree with hpq | hqp
    · have hpd : p.natDegree = d := hpq.symm.trans hmax
      have h := Polynomial.resultant_homComp_homComp p (N := d) (d := 1) hq_le hu hv
      rw [hpd, mul_one, pow_one, resultant_linear_one_one, ← sq] at h
      rw [h, mul_comm]
    · have hqd : q.natDegree = d := hqp.symm.trans hmax
      have h := Polynomial.resultant_homComp_homComp q (N := d) (d := 1) hp_le hu hv
      rw [hqd, mul_one, pow_one, resultant_linear_one_one, ← sq] at h
      rw [Polynomial.resultant_comm (Polynomial.homComp d p u v), h,
        Polynomial.resultant_comm p q d d, ← mul_assoc, ← mul_assoc]
      ring
  rw [houter, hinner, pow_add]
  ring

/-- Conjugating any rational map `φ ∈ K(X)` by `A ∈ PGL₂(K)` preserves `ratMapDeg`. -/
@[simp]
theorem ratMapDeg_conjByPGL {K : Type*} [Field K] (φ : RatFunc K) (A : PGL(2, K)) :
    ratMapDeg (conjByPGL φ A) = ratMapDeg φ := by
  induction A using Matrix.ProjGenLinGroup.induction_on with | mk M =>
  rw [conjByPGL_mk]
  set d := ratMapDeg φ with hd_def
  rcases eq_or_ne d 0 with hd0 | hd_ne
  · have hcn : (conjPairNum d φ.num φ.denom (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1)).natDegree ≤
        0 := hd0 ▸ natDegree_conjPairNum_le d _ _ _ _ _ _
    have hcd : (conjPairDen d φ.num φ.denom (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1)).natDegree ≤
        0 := hd0 ▸ natDegree_conjPairDen_le d _ _ _ _ _ _
    have hrn : conjPairNum d φ.num φ.denom (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1) =
        Polynomial.C ((conjPairNum d φ.num φ.denom (M.1 0 0) (M.1 0 1) (M.1 1 0)
          (M.1 1 1)).coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero hcn
    have hrd : conjPairDen d φ.num φ.denom (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1) =
        Polynomial.C ((conjPairDen d φ.num φ.denom (M.1 0 0) (M.1 0 1) (M.1 1 0)
          (M.1 1 1)).coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero hcd
    unfold conjByGL
    rw [← hd_def, hrn, hrd, RatFunc.algebraMap_C, RatFunc.algebraMap_C, ← map_div₀,
      ratMapDeg_def, RatFunc.num_C, RatFunc.denom_C]
    simp [hd0]
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd_ne
    have hres_pq : Polynomial.resultant φ.num φ.denom d d ≠ 0 :=
      (resultant_ne_zero_iff_max_natDegree_eq_and_isCoprime hd1
        (le_max_left _ _) (le_max_right _ _)).mpr ⟨rfl, RatFunc.isCoprime_num_denom φ⟩
    have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 ≠ 0 := by
      simpa [Matrix.det_fin_two] using M.det_ne_zero
    have hres_conj :
        Polynomial.resultant
            (conjPairNum d φ.num φ.denom (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1))
            (conjPairDen d φ.num φ.denom (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1)) d d ≠ 0 := by
      rw [resultant_conjPair (by rw [hd_def]; rfl : max φ.num.natDegree φ.denom.natDegree = d)]
      exact mul_ne_zero (pow_ne_zero _ hdet) hres_pq
    obtain ⟨hmax, hcop⟩ := (resultant_ne_zero_iff_max_natDegree_eq_and_isCoprime hd1
      (natDegree_conjPairNum_le d _ _ _ _ _ _)
      (natDegree_conjPairDen_le d _ _ _ _ _ _)).mp hres_conj
    have hden0 : conjPairDen d φ.num φ.denom (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1) ≠ 0 := by
      intro hz
      rw [hz, isCoprime_zero_right] at hcop
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hcop
      rw [hz] at hmax
      simp [h0] at hmax
      omega
    unfold conjByGL
    rw [← hd_def, ratMapDeg_def, RatFunc.natDegree_num_div_of_isCoprime hcop hden0,
      RatFunc.natDegree_denom_div_of_isCoprime hcop hden0]
    exact hmax

/-- Projective evaluation of `conjByPGL φ A` on `ℙ¹(K)` equals `A⁻¹ • φ(A • z)` for every
`φ ∈ K(X)` with `1 ≤ ratMapDeg φ`. -/
theorem ratMapEvalP1_conjByPGL {K : Type*} [Field K] {φ : RatFunc K} (hφ : 1 ≤ ratMapDeg φ)
    (A : PGL(2, K)) (z : P1 K) :
    ratMapEvalP1 (conjByPGL φ A) z = pglActP1 A⁻¹ (ratMapEvalP1 φ (pglActP1 A z)) := by
  induction A using Matrix.ProjGenLinGroup.induction_on with | mk M =>
  rw [conjByPGL_mk, ← map_inv, pglActP1_mk, pglActP1_mk]
  set d := ratMapDeg φ with hd_def
  let a := M.1 0 0
  let b := M.1 0 1
  let c := M.1 1 0
  let e := M.1 1 1
  have hdet : a * e - b * c ≠ 0 := by simpa [a, b, c, e, Matrix.det_fin_two] using M.det_ne_zero
  have hres_pq : Polynomial.resultant φ.num φ.denom d d ≠ 0 :=
    (resultant_ne_zero_iff_max_natDegree_eq_and_isCoprime hφ
      (le_max_left _ _) (le_max_right _ _)).mpr ⟨rfl, RatFunc.isCoprime_num_denom φ⟩
  have hres_conj :
      Polynomial.resultant (conjPairNum d φ.num φ.denom a b c e)
        (conjPairDen d φ.num φ.denom a b c e) d d ≠ 0 := by
    rw [resultant_conjPair (by rw [hd_def]; rfl : max φ.num.natDegree φ.denom.natDegree = d)]
    exact mul_ne_zero (pow_ne_zero _ hdet) hres_pq
  obtain ⟨_, hcop⟩ := (resultant_ne_zero_iff_max_natDegree_eq_and_isCoprime hφ
    (natDegree_conjPairNum_le d _ _ a b c e)
    (natDegree_conjPairDen_le d _ _ a b c e)).mp hres_conj
  have hden0 : conjPairDen d φ.num φ.denom a b c e ≠ 0 := by
    intro hz
    rw [hz, isCoprime_zero_right] at hcop
    rw [hz, Polynomial.resultant_zero_right, zero_pow (by omega), zero_mul] at hres_conj
    exact hres_conj rfl
  have hdeg_conj : ratMapDeg (conjByGL φ M) = d := by
    simpa [conjByPGL_mk] using ratMapDeg_conjByPGL φ (Matrix.ProjGenLinGroup.mk M)
  have hnum_eq := RatFunc.num_div_eq_of_isCoprime hcop hden0
  have hden_eq := RatFunc.denom_div_eq_of_isCoprime hcop hden0
  have hlc_ne : (conjPairDen d φ.num φ.denom a b c e).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hden0
  rw [ratMapEvalP1_def, hdeg_conj]
  change Polynomial.evalP1 K d (conjByGL φ M).num (conjByGL φ M).denom z = _
  unfold conjByGL
  rw [← hd_def, hnum_eq, hden_eq, Polynomial.evalP1_C_mul d _ _ (inv_ne_zero hlc_ne)]
  let L_ab : MvPolynomial (Fin 2) K := MvPolynomial.C a * MvPolynomial.X 0 +
    MvPolynomial.C b * MvPolynomial.X 1
  let L_ce : MvPolynomial (Fin 2) K := MvPolynomial.C c * MvPolynomial.X 0 +
    MvPolynomial.C e * MvPolynomial.X 1
  have hhom_ab : (Polynomial.C a * Polynomial.X + Polynomial.C b).homogenize 1 = L_ab := by
    refine Polynomial.homogenize_eq_of_isHomogeneous ?_ (by simp [L_ab, Polynomial.C_eq_algebraMap])
    exact (MvPolynomial.isHomogeneous_C_mul_X a (0 : Fin 2)).add
      (MvPolynomial.isHomogeneous_C_mul_X b (1 : Fin 2))
  have hhom_ce : (Polynomial.C c * Polynomial.X + Polynomial.C e).homogenize 1 = L_ce := by
    refine Polynomial.homogenize_eq_of_isHomogeneous ?_ (by simp [L_ce, Polynomial.C_eq_algebraMap])
    exact (MvPolynomial.isHomogeneous_C_mul_X c (0 : Fin 2)).add
      (MvPolynomial.isHomogeneous_C_mul_X e (1 : Fin 2))
  have hhom_num : (conjPairNum d φ.num φ.denom a b c e).homogenize d =
      MvPolynomial.C e * MvPolynomial.mvComp (φ.num.homogenize d) L_ab L_ce -
        MvPolynomial.C b * MvPolynomial.mvComp (φ.denom.homogenize d) L_ab L_ce := by
    rw [conjPairNum_def, Polynomial.homogenize_sub, Polynomial.homogenize_C_mul,
      Polynomial.homogenize_C_mul]
    have h1 := Polynomial.homogenize_homComp d 1 φ.num (natDegree_linear_le a b)
      (natDegree_linear_le c e)
    have h2 := Polynomial.homogenize_homComp d 1 φ.denom (natDegree_linear_le a b)
      (natDegree_linear_le c e)
    rw [mul_one, hhom_ab, hhom_ce] at h1 h2
    rw [h1, h2]
  have hhom_den : (conjPairDen d φ.num φ.denom a b c e).homogenize d =
      -MvPolynomial.C c * MvPolynomial.mvComp (φ.num.homogenize d) L_ab L_ce +
        MvPolynomial.C a * MvPolynomial.mvComp (φ.denom.homogenize d) L_ab L_ce := by
    rw [conjPairDen_def, ← Polynomial.C_neg, Polynomial.homogenize_add,
      Polynomial.homogenize_C_mul, Polynomial.homogenize_C_mul]
    have h1 := Polynomial.homogenize_homComp d 1 φ.num (natDegree_linear_le a b)
      (natDegree_linear_le c e)
    have h2 := Polynomial.homogenize_homComp d 1 φ.denom (natDegree_linear_le a b)
      (natDegree_linear_le c e)
    rw [mul_one, hhom_ab, hhom_ce] at h1 h2
    rw [h1, h2, map_neg]
  rw [Polynomial.evalP1_def, hhom_num, hhom_den, MvPolynomial.homEvalP1_def]
  simp only [map_sub, map_add, map_mul, map_neg, MvPolynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, MvPolynomial.aeval_mvComp]
  have haeval_ab : MvPolynomial.aeval z.toVec L_ab = a * z.toVec 0 + b * z.toVec 1 := by
    simp [L_ab]
  have haeval_ce : MvPolynomial.aeval z.toVec L_ce = c * z.toVec 0 + e * z.toVec 1 := by
    simp [L_ce]
  rw [haeval_ab, haeval_ce]
  have hz : z.toVec 0 ≠ 0 ∨ z.toVec 1 ≠ 0 := by
    by_contra! h
    exact z.toVec_ne_zero (by ext i; fin_cases i <;> simp [h])
  obtain ⟨u₁, hu₁⟩ := P1.exists_smul_toVec_mkHom (glActP1_vec_ne_zero M hz)
  have hvec_eq : (![a * z.toVec 0 + b * z.toVec 1, c * z.toVec 0 + e * z.toVec 1] : Fin 2 → K) =
      (u₁ : K) • (glActP1 M z).toVec := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul, glActP1_def]
    exact (hu₁ i).symm
  rw [hvec_eq, (Polynomial.isHomogeneous_homogenize φ.num).aeval_smul,
    (Polynomial.isHomogeneous_homogenize φ.denom).aeval_smul, smul_eq_mul, smul_eq_mul]
  set Pz := MvPolynomial.aeval (glActP1 M z).toVec (φ.num.homogenize d)
  set Qz := MvPolynomial.aeval (glActP1 M z).toVec (φ.denom.homogenize d)
  have hpair : Polynomial.IsRationalMapPair d φ.num φ.denom := by
    refine ⟨Or.inr (RatFunc.denom_ne_zero φ), rfl, RatFunc.isCoprime_num_denom φ⟩
  have hPQ_ne : Pz ≠ 0 ∨ Qz ≠ 0 :=
    (Polynomial.IsRationalMapPair.hasNoCommonProjRoot (L := K) hpair).aeval_toVec_ne_zero
      (glActP1 M z)
  rw [ratMapEvalP1_def, ← hd_def, Polynomial.evalP1_def, MvPolynomial.homEvalP1_def,
    glActP1_mkHom M⁻¹ hPQ_ne]
  have hMinv : M⁻¹.1 = (a * e - b * c)⁻¹ • Matrix.of ![![e, -b], ![-c, a]] := by
    have hmul : M.1 * ((a * e - b * c)⁻¹ • Matrix.of ![![e, -b], ![-c, a]]) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.one_apply_eq]
      · change a * ((a * e - b * c)⁻¹ * e) + b * ((a * e - b * c)⁻¹ * -c) = 1
        field_simp [hdet]
        ring
      · change a * ((a * e - b * c)⁻¹ * -b) + b * ((a * e - b * c)⁻¹ * a) = 0
        ring
      · change c * ((a * e - b * c)⁻¹ * e) + e * ((a * e - b * c)⁻¹ * -c) = 0
        ring
      · change c * ((a * e - b * c)⁻¹ * -b) + e * ((a * e - b * c)⁻¹ * a) = 1
        calc c * ((a * e - b * c)⁻¹ * -b) + e * ((a * e - b * c)⁻¹ * a)
            = (a * e - b * c) * (a * e - b * c)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ hdet
    have hinv_coe : M⁻¹.1 = M.1⁻¹ := by simp
    rw [hinv_coe]
    exact Matrix.inv_eq_right_inv hmul
  have hM00 : M⁻¹.1 0 0 = (a * e - b * c)⁻¹ * e := by rw [hMinv]; simp
  have hM01 : M⁻¹.1 0 1 = (a * e - b * c)⁻¹ * (-b) := by rw [hMinv]; simp
  have hM10 : M⁻¹.1 1 0 = (a * e - b * c)⁻¹ * (-c) := by rw [hMinv]; simp
  have hM11 : M⁻¹.1 1 1 = (a * e - b * c)⁻¹ * a := by rw [hMinv]; simp
  rw [hM00, hM01, hM10, hM11]
  have hlhs0 : e * ((u₁ : K) ^ d * Pz) - b * ((u₁ : K) ^ d * Qz) =
      (u₁ : K) ^ d * (e * Pz - b * Qz) := by ring
  have hlhs1 : -c * ((u₁ : K) ^ d * Pz) + a * ((u₁ : K) ^ d * Qz) =
      (u₁ : K) ^ d * (-c * Pz + a * Qz) := by ring
  have hrhs0 : (a * e - b * c)⁻¹ * e * Pz + (a * e - b * c)⁻¹ * -b * Qz =
      (a * e - b * c)⁻¹ * (e * Pz - b * Qz) := by ring
  have hrhs1 : (a * e - b * c)⁻¹ * -c * Pz + (a * e - b * c)⁻¹ * a * Qz =
      (a * e - b * c)⁻¹ * (-c * Pz + a * Qz) := by ring
  rw [hlhs0, hlhs1, hrhs0, hrhs1, P1.mkHom_mul_left _ _ (pow_ne_zero d u₁.ne_zero),
    P1.mkHom_mul_left _ _ (inv_ne_zero hdet)]

/-- Integer resultant transformation law under `PGL(2, ℚ)` conjugation: for any integer `2 × 2`
matrix `M` with `det M = Δ ≠ 0` lifting `A ∈ PGL₂(ℚ)` and any `φ ∈ ℚ(X)` of degree `d ≥ 1`,
there exists a positive integer `g` (the coordinate gcd of the conjugated integer polynomials)
such that `(g : ℤ)^(2d) Res(φ^A) = Δ^(d² + d) Res(φ)` and
`(g : ℤ)^(2d) |Res(φ^A)| = |Δ|^(d² + d) |Res(φ)|`. -/
theorem ratMapResultant_conjByPGL_transform {φ : RatFunc ℚ} (hφ : 1 ≤ ratMapDeg φ)
    {A : PGL(2, ℚ)} (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det ≠ 0)
    (hM : ∃ M_gl : GL (Fin 2) ℚ,
      M_gl.1 = M.map (Int.castRingHom ℚ) ∧ Matrix.ProjGenLinGroup.mk M_gl = A) :
    ∃ g : ℕ, g ≠ 0 ∧
      (g : ℤ) ^ (2 * ratMapDeg φ) * ratMapResultant (conjByPGL φ A) =
        M.det ^ (ratMapDeg φ ^ 2 + ratMapDeg φ) * ratMapResultant φ ∧
      (g : ℤ) ^ (2 * ratMapDeg φ) * |ratMapResultant (conjByPGL φ A)| =
        |M.det| ^ (ratMapDeg φ ^ 2 + ratMapDeg φ) * |ratMapResultant φ| := by
  classical
  obtain ⟨M_gl, hM_coe, rfl⟩ := hM
  set d := ratMapDeg φ with hd_def
  let Q := (projToPrimTuple (ratMapPoint φ rfl)).1
  let F_Z : ℤ[X] := coeffPolyA d Q
  let G_Z : ℤ[X] := coeffPolyB d Q
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let e := M 1 1
  have hdet_eq : M.det = a * e - b * c := Matrix.det_fin_two M
  let F_M : ℤ[X] := conjPairNum d F_Z G_Z a b c e
  let G_M : ℤ[X] := conjPairDen d F_Z G_Z a b c e
  let V : Fin (2 * d + 2) → ℤ := fun k ↦
    if k.1 ≤ d then F_M.coeff k.1 else G_M.coeff (k.1 - (d + 1))
  have hA_V : coeffPolyA d V = F_M := by
    ext k
    rw [coeff_coeffPolyA]
    split_ifs with hk
    · simp [V, hk]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_conjPairNum_le d F_Z G_Z a b c e).trans_lt (not_le.mp hk))).symm
  have hB_V : coeffPolyB d V = G_M := by
    ext k
    rw [coeff_coeffPolyB]
    split_ifs with hk
    · have hnot : ¬ (d + 1 + k) ≤ d := by omega
      simp [V, hnot]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_conjPairDen_le d F_Z G_Z a b c e).trans_lt (not_le.mp hk))).symm
  have hmk : primTupleToProj (projToPrimTuple (ratMapPoint φ rfl)) = ratMapPoint φ rfl :=
    (primTupleEquivProj (2 * d + 1)).right_inv (ratMapPoint φ rfl)
  rw [primTupleToProj_def, ratMapPoint_def] at hmk
  obtain ⟨u_q, hu_q⟩ := (Projectivization.mk_eq_mk_iff ℚ _ _ _ _).mp hmk
  have hF_Q : F_Z.map (Int.castRingHom ℚ) = Polynomial.C (u_q : ℚ) * φ.num := by
    rw [map_coeffPolyA, ← coeffPolyA_ratMapCoordVec (le_refl d)]
    ext k
    rw [coeff_coeffPolyA, Polynomial.coeff_C_mul, coeff_coeffPolyA]
    split_ifs with hk
    · have hk_eq := congrFun hu_q ⟨k, by omega⟩
      simp only [Function.comp_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul] at hk_eq
      exact hk_eq.symm
    · simp
  have hG_Q : G_Z.map (Int.castRingHom ℚ) = Polynomial.C (u_q : ℚ) * φ.denom := by
    rw [map_coeffPolyB, ← coeffPolyB_ratMapCoordVec (le_refl d)]
    ext k
    rw [coeff_coeffPolyB, Polynomial.coeff_C_mul, coeff_coeffPolyB]
    split_ifs with hk
    · have hk_eq := congrFun hu_q ⟨d + 1 + k, by omega⟩
      simp only [Function.comp_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul] at hk_eq
      exact hk_eq.symm
    · simp
  have hmax_FG : max (F_Z.map (Int.castRingHom ℚ)).natDegree
      (G_Z.map (Int.castRingHom ℚ)).natDegree = d := by
    rw [hF_Q, hG_Q, Polynomial.natDegree_C_mul u_q.ne_zero,
      Polynomial.natDegree_C_mul u_q.ne_zero]
    rfl
  have hres_V : MvPolynomial.eval V (genericResultant d) =
      M.det ^ (d ^ 2 + d) * ratMapResultant φ := by
    apply Int.cast_injective (α := ℚ)
    have h1 := Polynomial.resultant_map_map (Int.castRingHom ℚ) (f := F_M) (g := G_M)
      (m := d) (n := d)
    have h2 := Polynomial.resultant_map_map (Int.castRingHom ℚ) (f := F_Z) (g := G_Z)
      (m := d) (n := d)
    rw [eval_genericResultant, hA_V, hB_V]
    change (Int.castRingHom ℚ) (F_M.resultant G_M d d) =
      (Int.castRingHom ℚ) (M.det ^ (d ^ 2 + d) * ratMapResultant φ)
    rw [← h1, map_conjPairNum, map_conjPairDen, resultant_conjPair hmax_FG,
      ratMapResultant_def, projResultant_def, eval_genericResultant, map_mul, map_pow, hdet_eq,
      ← h2, map_sub, map_mul, map_mul]
  have hres_V_ne : MvPolynomial.eval V (genericResultant d) ≠ 0 := by
    rw [hres_V]
    exact mul_ne_zero (pow_ne_zero _ hdet) (ratMapResultant_ne_zero hφ)
  have hV_ne : V ≠ 0 := by
    intro hV0
    have h0 : MvPolynomial.eval (0 : Fin (2 * d + 2) → ℤ) (genericResultant d) = 0 := by
      have hsmul : (0 : Fin (2 * d + 2) → ℤ) = fun _ ↦ (0 : ℤ) * (0 : ℤ) := by ext; simp
      change MvPolynomial.aeval (0 : Fin (2 * d + 2) → ℤ) (genericResultant d) = 0
      rw [hsmul, isHomogeneous_aeval_smul (isHomogeneous_genericResultant d) (0 : ℤ)
        (fun _ ↦ (0 : ℤ)), zero_pow (by omega), zero_mul]
    rw [hV0, h0] at hres_V_ne
    exact hres_V_ne rfl
  obtain ⟨Q', hVQ', hQ'_gcd⟩ := Finset.univ.extract_gcd V Finset.univ_nonempty
  let g_Z : ℤ := Finset.univ.gcd V
  have hgZ_ne : g_Z ≠ 0 := by
    intro hz
    apply hV_ne
    ext i
    have hVi := hVQ' i (Finset.mem_univ i)
    change V i = g_Z * Q' i at hVi
    rw [hz, zero_mul] at hVi
    exact hVi
  let g : ℕ := g_Z.natAbs
  have hg_ne : g ≠ 0 := Int.natAbs_ne_zero.mpr hgZ_ne
  have hg_pow : (g : ℤ) ^ (2 * d) = g_Z ^ (2 * d) := by
    rw [pow_mul, pow_mul, Int.natCast_natAbs, sq_abs]
  let P' : ProjCoeffSpace d :=
    Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q')
      (intCast_comp_ne_zero (ne_zero_of_gcd_eq_one hQ'_gcd))
  have heval_V_Q' : MvPolynomial.eval V (genericResultant d) =
      g_Z ^ (2 * d) * MvPolynomial.eval Q' (genericResultant d) := by
    have hfun : V = fun i ↦ g_Z * Q' i := by ext i; exact hVQ' i (Finset.mem_univ i)
    change MvPolynomial.aeval V (genericResultant d) =
      g_Z ^ (2 * d) * MvPolynomial.aeval Q' (genericResultant d)
    rw [hfun, isHomogeneous_aeval_smul (isHomogeneous_genericResultant d) g_Z Q']
  have hP'_mem : P' ∈ ratMapLocus d := by
    rw [mem_ratMapLocus_iff, ← projResultant_def, projResultant_mk_of_gcd_eq_one hQ'_gcd]
    intro hz
    rw [hz, mul_zero] at heval_V_Q'
    exact hres_V_ne heval_V_Q'
  have hlocus_eq : locusToRatMap ⟨P', hP'_mem⟩ = conjByPGL φ (Matrix.ProjGenLinGroup.mk M_gl) := by
    rw [locusToRatMap_def, conjByPGL_mk]
    obtain ⟨u_p, hu_p⟩ := Projectivization.exists_smul_eq_mk_rep ℚ (((↑) : ℤ → ℚ) ∘ Q')
      (intCast_comp_ne_zero (ne_zero_of_gcd_eq_one hQ'_gcd))
    have hgQ_ne : (g_Z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hgZ_ne
    have hrep_V : ∀ i : Fin (2 * d + 2),
        P'.rep i = ((u_p : ℚ) / (g_Z : ℚ)) * (V i : ℚ) := by
      intro i
      have hi := congrFun hu_p.symm i
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Function.comp_apply] at hi
      have hVi : (V i : ℚ) = (g_Z : ℚ) * (Q' i : ℚ) := by
        exact_mod_cast hVQ' i (Finset.mem_univ i)
      rw [hi, hVi]
      field_simp [hgQ_ne]
    have hM00 : M_gl.1 0 0 = (a : ℚ) := by rw [hM_coe]; simp [a]
    have hM01 : M_gl.1 0 1 = (b : ℚ) := by rw [hM_coe]; simp [b]
    have hM10 : M_gl.1 1 0 = (c : ℚ) := by rw [hM_coe]; simp [c]
    have hM11 : M_gl.1 1 1 = (e : ℚ) := by rw [hM_coe]; simp [e]
    have hA_rep : coeffPolyA d P'.rep =
        Polynomial.C (((u_p : ℚ) / (g_Z : ℚ)) * (u_q : ℚ)) *
          conjPairNum d φ.num φ.denom (M_gl.1 0 0) (M_gl.1 0 1) (M_gl.1 1 0) (M_gl.1 1 1) := by
      have h1 : coeffPolyA d P'.rep =
          Polynomial.C ((u_p : ℚ) / (g_Z : ℚ)) * (F_M.map (Int.castRingHom ℚ)) := by
        rw [← hA_V, map_coeffPolyA]
        ext k
        rw [coeff_coeffPolyA, Polynomial.coeff_C_mul, coeff_coeffPolyA]
        split_ifs with hk
        · exact hrep_V ⟨k, by omega⟩
        · simp
      rw [h1, map_conjPairNum, hF_Q, hG_Q, conjPairNum_C_mul, hM00, hM01, hM10, hM11,
        ← mul_assoc, ← Polynomial.C_mul]
      rfl
    have hB_rep : coeffPolyB d P'.rep =
        Polynomial.C (((u_p : ℚ) / (g_Z : ℚ)) * (u_q : ℚ)) *
          conjPairDen d φ.num φ.denom (M_gl.1 0 0) (M_gl.1 0 1) (M_gl.1 1 0) (M_gl.1 1 1) := by
      have h1 : coeffPolyB d P'.rep =
          Polynomial.C ((u_p : ℚ) / (g_Z : ℚ)) * (G_M.map (Int.castRingHom ℚ)) := by
        rw [← hB_V, map_coeffPolyB]
        ext k
        rw [coeff_coeffPolyB, Polynomial.coeff_C_mul, coeff_coeffPolyB]
        split_ifs with hk
        · exact hrep_V ⟨d + 1 + k, by omega⟩
        · simp
      rw [h1, map_conjPairDen, hF_Q, hG_Q, conjPairDen_C_mul, hM00, hM01, hM10, hM11,
        ← mul_assoc, ← Polynomial.C_mul]
      rfl
    have hsc_ne : algebraMap ℚ[X] (RatFunc ℚ)
        (Polynomial.C (((u_p : ℚ) / (g_Z : ℚ)) * (u_q : ℚ))) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr
        (mul_ne_zero (div_ne_zero u_p.ne_zero hgQ_ne) u_q.ne_zero))
    have hmul_num : algebraMap ℚ[X] (RatFunc ℚ)
        (Polynomial.C (((u_p : ℚ) / (g_Z : ℚ)) * (u_q : ℚ)) *
          conjPairNum d φ.num φ.denom (M_gl.1 0 0) (M_gl.1 0 1) (M_gl.1 1 0) (M_gl.1 1 1)) =
        algebraMap ℚ[X] (RatFunc ℚ)
            (Polynomial.C (((u_p : ℚ) / (g_Z : ℚ)) * (u_q : ℚ))) *
          algebraMap ℚ[X] (RatFunc ℚ)
            (conjPairNum d φ.num φ.denom (M_gl.1 0 0) (M_gl.1 0 1) (M_gl.1 1 0) (M_gl.1 1 1)) :=
      map_mul _ _ _
    have hmul_den : algebraMap ℚ[X] (RatFunc ℚ)
        (Polynomial.C (((u_p : ℚ) / (g_Z : ℚ)) * (u_q : ℚ)) *
          conjPairDen d φ.num φ.denom (M_gl.1 0 0) (M_gl.1 0 1) (M_gl.1 1 0) (M_gl.1 1 1)) =
        algebraMap ℚ[X] (RatFunc ℚ)
            (Polynomial.C (((u_p : ℚ) / (g_Z : ℚ)) * (u_q : ℚ))) *
          algebraMap ℚ[X] (RatFunc ℚ)
            (conjPairDen d φ.num φ.denom (M_gl.1 0 0) (M_gl.1 0 1) (M_gl.1 1 0) (M_gl.1 1 1)) :=
      map_mul _ _ _
    rw [hA_rep, hB_rep, hmul_num, hmul_den, mul_div_mul_left _ _ hsc_ne]
    rfl
  have hres_P' : ratMapResultant (conjByPGL φ (Matrix.ProjGenLinGroup.mk M_gl)) =
      MvPolynomial.eval Q' (genericResultant d) := by
    rw [← hlocus_eq, ratMapResultant_locusToRatMap hφ, projResultant_mk_of_gcd_eq_one hQ'_gcd]
  have hid : (g : ℤ) ^ (2 * d) *
      ratMapResultant (conjByPGL φ (Matrix.ProjGenLinGroup.mk M_gl)) =
      M.det ^ (d ^ 2 + d) * ratMapResultant φ := by
    rw [hg_pow, hres_P', ← heval_V_Q', hres_V]
  refine ⟨g, hg_ne, hid, ?_⟩
  have habs := congrArg abs hid
  rw [abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg g)] at habs
  exact habs

/-- Every element `A ∈ PGL₂(ℚ)` lifts to a nonzero-determinant integer matrix. -/
theorem exists_int_matrix_lift_pgl (A : PGL(2, ℚ)) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det ≠ 0 ∧
      ∃ M_gl : GL (Fin 2) ℚ,
        M_gl.1 = M.map (Int.castRingHom ℚ) ∧ Matrix.ProjGenLinGroup.mk M_gl = A := by
  obtain ⟨M₀, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective A
  let D : ℕ := (M₀.1 0 0).den * (M₀.1 0 1).den * (M₀.1 1 0).den * (M₀.1 1 1).den
  have hD_pos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (M₀.1 0 0).den_pos (M₀.1 0 1).den_pos)
      (M₀.1 1 0).den_pos) (M₀.1 1 1).den_pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    (M₀.1 i j).num * ↑(D / (M₀.1 i j).den)
  have hM_cast : M.map (Int.castRingHom ℚ) = (D : ℚ) • M₀.1 := by
    ext i j
    have hdvd : (M₀.1 i j).den ∣ D := by
      fin_cases i <;> fin_cases j <;> simp only [D]
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · exact dvd_mul_left _ _
    have hmul_nat : (M₀.1 i j).den * (D / (M₀.1 i j).den) = D := Nat.mul_div_cancel' hdvd
    have hden_ne : ((M₀.1 i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (M₀.1 i j).den_nz
    simp only [Matrix.map_apply, eq_intCast, Matrix.smul_apply, smul_eq_mul]
    calc (((M₀.1 i j).num * ↑(D / (M₀.1 i j).den) : ℤ) : ℚ)
        = ((M₀.1 i j).num : ℚ) * ((D / (M₀.1 i j).den : ℕ) : ℚ) := by push_cast [M]; rfl
      _ = (((M₀.1 i j).num : ℚ) / (M₀.1 i j).den) *
            (((M₀.1 i j).den : ℚ) * ((D / (M₀.1 i j).den : ℕ) : ℚ)) := by
          field_simp [hden_ne]
      _ = M₀.1 i j * (D : ℚ) := by
          rw [Rat.num_div_den]
          congr 1
          exact_mod_cast hmul_nat
      _ = (D : ℚ) * M₀.1 i j := mul_comm _ _
  let u : ℚˣ := Units.mk0 (D : ℚ) hD_ne
  let M_gl : GL (Fin 2) ℚ := M₀ * Matrix.GeneralLinearGroup.scalar (Fin 2) u
  have hM_gl_coe : M_gl.1 = M.map (Int.castRingHom ℚ) := by
    rw [hM_cast]
    have hsc : (Matrix.GeneralLinearGroup.scalar (Fin 2) u).1 =
        (u : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      ext i j
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.diagonal_apply, Matrix.one_apply]
    simp only [M_gl, Units.val_mul, hsc, Matrix.mul_smul, Matrix.mul_one, u, Units.val_mk0]
  have hdet_ne : M.det ≠ 0 := by
    intro hz
    have hcast_det : ((M.det : ℤ) : ℚ) = ((Int.castRingHom ℚ).mapMatrix M).det :=
      RingHom.map_det (Int.castRingHom ℚ) M
    have hmap : (Int.castRingHom ℚ).mapMatrix M = M.map (Int.castRingHom ℚ) := rfl
    rw [hmap, hz, Int.cast_zero, ← hM_gl_coe] at hcast_det
    exact M_gl.det_ne_zero hcast_det.symm
  refine ⟨M, hdet_ne, M_gl, hM_gl_coe, ?_⟩
  simp [M_gl]

end Papers.arxiv_2408_15648
