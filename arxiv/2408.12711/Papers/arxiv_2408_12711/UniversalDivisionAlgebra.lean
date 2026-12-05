module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehran Motiee, "A proof for a part of
   noncrossed product theorem", arXiv:2408.12711, https://arxiv.org/abs/2408.12711. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2408_12711.ValuedDivisionAlgebra

import PaperLib.Algebra.CentralSimple.CyclicHahnStep
import PaperLib.Algebra.PolynomialIdentity.AmitsurLevitzki
import PaperLib.Algebra.PolynomialIdentity.Formanek
import PaperLib.Algebra.PolynomialIdentity.Kaplansky
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.CentralSimple.Wedderburn

/-!
# Generic Matrix Algebras, Universal Division Algebras, and Amitsur's Specialization Theorem

This module formalizes the generic matrix algebra $B_n$, the universal division algebra
$UD(k, n) = B_n \otimes_R L_n$, and Amitsur's specialization theorem for $G$-crossed products from
Mehran Motiee, *A proof for a part of noncrossed product theorem* (`arXiv:2408.12711`), proved in
standard Lean axioms over arbitrary base fields $k$ (finite or infinite).

## Main declarations

* `Papers.arxiv_2408_12711.GenMatPoly`, `Papers.arxiv_2408_12711.GenMatRatFunc`,
  `Papers.arxiv_2408_12711.genericMatrix`, `Papers.arxiv_2408_12711.GenericMatrixAlgebra`,
  `Papers.arxiv_2408_12711.GenericAlgebra`, `Papers.arxiv_2408_12711.UniversalCenter`,
  `Papers.arxiv_2408_12711.UniversalDivisionAlgebra`, `Papers.arxiv_2408_12711.UD`,
  `Papers.arxiv_2408_12711.isDomain_genericMatrixAlgebra`,
  `Papers.arxiv_2408_12711.deg_universalDivisionAlgebra`,
  `Papers.arxiv_2408_12711.index_universalDivisionAlgebra`.
* `Papers.arxiv_2408_12711.isGCrossedProduct_of_universalDivisionAlgebra_of_algebra`,
  `Papers.arxiv_2408_12711.isGCrossedProduct_of_universalDivisionAlgebra`,
  `Papers.arxiv_2408_12711.theorem1_ud_isGCrossedProduct_of_algebra`,
  `Papers.arxiv_2408_12711.theorem1_ud_isGCrossedProduct`.

## Source correspondence

* `main.tex`: lines 77--88 (`GenericMatrixAlgebra`,
  `isDomain_genericMatrixAlgebra`), lines 88--94 (`UniversalDivisionAlgebra`, `UD`,
  `deg_universalDivisionAlgebra`), lines 95--98 (`\label{t1}`:
  `isGCrossedProduct_of_universalDivisionAlgebra`, `theorem1_ud_isGCrossedProduct`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2408_12711

open Module Polynomial
open scoped TensorProduct IsMulCommutative IntermediateField

universe u v w

/-! ### 1. Generic matrices and the generic matrix domain -/

/-- Index type `ι × Fin n × Fin n` of commuting indeterminates for generic $n \times n$ matrices. -/
abbrev GenMatVar (n : ℕ) (ι : Type v) : Type v := ι × Fin n × Fin n

/-- Multivariate polynomial ring $k[x_{ij}^{(r)}]$ in generic $n \times n$ matrix entries. -/
abbrev GenMatPoly (k : Type u) [CommSemiring k] (n : ℕ) (ι : Type v) : Type (max u v) :=
  MvPolynomial (GenMatVar n ι) k

/-- Rational function ring (field over a domain) $k(x_{ij}^{(r)})$ in generic matrix entries. -/
abbrev GenMatRatFunc (k : Type u) [CommRing k] (n : ℕ) (ι : Type v) : Type (max u v) :=
  FractionRing (GenMatPoly k n ι)

/-- The `r`-th generic $n \times n$ matrix $\xi^{(r)} = [x_{ij}^{(r)}]$ over `GenMatPoly k n ι`. -/
@[expose] noncomputable def genericMatrixPoly (k : Type u) [CommSemiring k] (n : ℕ) (ι : Type v)
    (r : ι) : Matrix (Fin n) (Fin n) (GenMatPoly k n ι) :=
  Matrix.of fun i j ↦ MvPolynomial.X (r, i, j)

/-- Definitional expansion of `genericMatrixPoly`. -/
theorem genericMatrixPoly_def (k : Type u) [CommSemiring k] (n : ℕ) (ι : Type v) (r : ι) :
    genericMatrixPoly k n ι r = Matrix.of fun i j ↦ MvPolynomial.X (r, i, j) := rfl

@[simp, grind =]
theorem genericMatrixPoly_apply (k : Type u) [CommSemiring k] (n : ℕ) (ι : Type v) (r : ι)
    (i j : Fin n) : genericMatrixPoly k n ι r i j = MvPolynomial.X (r, i, j) := rfl

/-- The `r`-th generic $n \times n$ matrix $\xi^{(r)}$ over `GenMatRatFunc k n ι`. -/
@[expose] noncomputable def genericMatrix (k : Type u) [CommRing k] (n : ℕ) (ι : Type v) (r : ι) :
    Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι) :=
  (genericMatrixPoly k n ι r).map (algebraMap (GenMatPoly k n ι) (GenMatRatFunc k n ι))

/-- Definitional expansion of `genericMatrix`. -/
theorem genericMatrix_def (k : Type u) [CommRing k] (n : ℕ) (ι : Type v) (r : ι) :
    genericMatrix k n ι r =
      (genericMatrixPoly k n ι r).map (algebraMap (GenMatPoly k n ι) (GenMatRatFunc k n ι)) := rfl

@[simp, grind =]
theorem genericMatrix_apply (k : Type u) [CommRing k] (n : ℕ) (ι : Type v) (r : ι) (i j : Fin n) :
    genericMatrix k n ι r i j =
      algebraMap (GenMatPoly k n ι) (GenMatRatFunc k n ι) (MvPolynomial.X (r, i, j)) := rfl

section OverField

variable (k : Type u) [Field k] (n : ℕ) (ι : Type v)

/-- The $k$-subalgebra of $M_n(k[X])$ generated by `genericMatrixPoly k n ι r` (`r : ι`). -/
noncomputable def GenericMatrixPolyAlgebra :
    Subalgebra k (Matrix (Fin n) (Fin n) (GenMatPoly k n ι)) :=
  Algebra.adjoin k (Set.range (genericMatrixPoly k n ι))

/-- Each `genericMatrixPoly k n ι r` lies in `GenericMatrixPolyAlgebra k n ι`. -/
theorem genericMatrixPoly_mem (r : ι) :
    genericMatrixPoly k n ι r ∈ GenericMatrixPolyAlgebra k n ι := Algebra.subset_adjoin ⟨r, rfl⟩

/-- The generic matrix $k$-algebra $B_n$ of degree $n$ indexed by `ι` inside $M_n(k(X))$. -/
noncomputable def GenericMatrixAlgebra :
    Subalgebra k (Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι)) :=
  Algebra.adjoin k (Set.range (genericMatrix k n ι))

/-- Definitional expansion of `GenericMatrixAlgebra`. -/
theorem genericMatrixAlgebra_def :
    GenericMatrixAlgebra k n ι = Algebra.adjoin k (Set.range (genericMatrix k n ι)) := by rfl

/-- Each `genericMatrix k n ι r` lies in `GenericMatrixAlgebra k n ι`. -/
theorem genericMatrix_mem (r : ι) : genericMatrix k n ι r ∈ GenericMatrixAlgebra k n ι :=
  Algebra.subset_adjoin ⟨r, rfl⟩

/-- Countably-indexed generic matrix $k$-algebra $B_n$ over `k` of degree `n` (`ι = ℕ`). -/
noncomputable abbrev GenericAlgebra :
    Subalgebra k (Matrix (Fin n) (Fin n) (GenMatRatFunc k n ℕ)) := GenericMatrixAlgebra k n ℕ
private noncomputable def polyToRatFuncMatrixAlgHom :
    Matrix (Fin n) (Fin n) (GenMatPoly k n ι) →ₐ[k] Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι) :=
  (IsScalarTower.toAlgHom k (GenMatPoly k n ι) (GenMatRatFunc k n ι)).mapMatrix
private theorem polyToRatFuncMatrixAlgHom_injective :
    Function.Injective (polyToRatFuncMatrixAlgHom k n ι) := fun _ _ hAB ↦
  Matrix.ext fun i j ↦ IsFractionRing.injective (GenMatPoly k n ι) (GenMatRatFunc k n ι)
    (congrArg (fun M : Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι) ↦ M i j) hAB)
private theorem polyToRatFuncMatrixAlgHom_genericMatrixPoly (r : ι) :
    polyToRatFuncMatrixAlgHom k n ι (genericMatrixPoly k n ι r) = genericMatrix k n ι r :=
  Matrix.ext fun _ _ ↦ rfl

/-- Canonical $k$-algebra isomorphism between polynomial and rational generic matrix algebras. -/
noncomputable def genericMatrixPolyAlgebraEquiv :
    GenericMatrixPolyAlgebra k n ι ≃ₐ[k] GenericMatrixAlgebra k n ι :=
  (AlgEquiv.ofInjective
    ((polyToRatFuncMatrixAlgHom k n ι).comp (GenericMatrixPolyAlgebra k n ι).val)
    ((polyToRatFuncMatrixAlgHom_injective k n ι).comp Subtype.val_injective)).trans <|
    Subalgebra.equivOfEq _ _ <| by
      rw [AlgHom.range_comp, Subalgebra.range_val, GenericMatrixPolyAlgebra, GenericMatrixAlgebra,
        AlgHom.map_adjoin]
      congr 1; ext M; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
        polyToRatFuncMatrixAlgHom_genericMatrixPoly]

@[simp, grind =]
theorem genericMatrixPolyAlgebraEquiv_genericMatrixPoly (r : ι) :
    genericMatrixPolyAlgebraEquiv k n ι ⟨genericMatrixPoly k n ι r, genericMatrixPoly_mem k n ι r⟩ =
      ⟨genericMatrix k n ι r, genericMatrix_mem k n ι r⟩ :=
  Subtype.ext (polyToRatFuncMatrixAlgHom_genericMatrixPoly k n ι r)
end OverField
private noncomputable def basisSubstAlgHom {Ω : Type*} [Field Ω] {n : ℕ} (ι : Type*)
    (bMat : Module.Basis (Fin (n ^ 2)) Ω (Matrix (Fin n) (Fin n) Ω)) :
    MvPolynomial (GenMatVar n ι) Ω →ₐ[Ω] MvPolynomial (ι × Fin (n ^ 2)) Ω :=
  MvPolynomial.aeval fun v ↦
    ∑ s : Fin (n ^ 2), ((bMat s : Matrix (Fin n) (Fin n) Ω) v.2.1 v.2.2) • MvPolynomial.X (v.1, s)
private theorem basisSubstAlgHom_injective {Ω : Type*} [Field Ω] {n : ℕ} {ι : Type*}
    (bMat : Module.Basis (Fin (n ^ 2)) Ω (Matrix (Fin n) (Fin n) Ω)) :
    Function.Injective (basisSubstAlgHom ι bMat) := by
  let ψ := basisSubstAlgHom ι bMat
  let θ : MvPolynomial (ι × Fin (n ^ 2)) Ω →ₐ[Ω] MvPolynomial (GenMatVar n ι) Ω :=
    MvPolynomial.aeval fun w ↦ ∑ i : Fin n, ∑ j : Fin n,
      (bMat.repr (Matrix.single i j (1 : Ω)) w.2) • MvPolynomial.X (w.1, i, j)
  refine Function.LeftInverse.injective (g := θ) fun p ↦ ?_
  suffices hEq : θ.comp ψ = AlgHom.id Ω (MvPolynomial (GenMatVar n ι) Ω) from AlgHom.congr_fun hEq p
  apply MvPolynomial.algHom_ext; rintro ⟨r, i₀, j₀⟩
  simp only [AlgHom.comp_apply, AlgHom.id_apply, ψ, basisSubstAlgHom, θ, MvPolynomial.aeval_X,
    map_sum, map_smul]
  simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  have hentry (i j : Fin n) : (∑ s : Fin (n ^ 2), (bMat s : Matrix (Fin n) (Fin n) Ω) i₀ j₀ *
      bMat.repr (Matrix.single i j (1 : Ω)) s) = if i = i₀ ∧ j = j₀ then (1 : Ω) else 0 := by
    have hsum := congrArg (fun M : Matrix (Fin n) (Fin n) Ω ↦ M i₀ j₀)
      (bMat.sum_repr (Matrix.single i j (1 : Ω)))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply] at hsum
    exact (Finset.sum_congr rfl fun s _ ↦ mul_comm _ _).trans hsum
  have hswap : (∑ x : Fin n, ∑ s : Fin (n ^ 2), ∑ j : Fin n,
      ((bMat s : Matrix (Fin n) (Fin n) Ω) i₀ j₀ *
        bMat.repr (Matrix.single x j (1 : Ω)) s) • MvPolynomial.X (r, x, j)) =
    ∑ i : Fin n, ∑ j : Fin n, (if i = i₀ ∧ j = j₀ then (1 : Ω) else 0) •
      (MvPolynomial.X (r, i, j) : MvPolynomial (GenMatVar n ι) Ω) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact ((Finset.sum_smul (s := Finset.univ) (f := fun s : Fin (n ^ 2) ↦
      (bMat s : Matrix (Fin n) (Fin n) Ω) i₀ j₀ * bMat.repr (Matrix.single i j (1 : Ω)) s)
      (x := (MvPolynomial.X (r, i, j) : MvPolynomial (GenMatVar n ι) Ω))).symm).trans
      (by rw [hentry])
  rw [hswap, Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]; · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro h; exact absurd (Finset.mem_univ i₀) h
private theorem exists_splitting_basis (F D : Type*) [Field F] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D] {n : ℕ} (hdeg : TauCeti.Algebra.deg F D = n) :
    ∃ (Φ : AlgebraicClosure F ⊗[F] D ≃ₐ[AlgebraicClosure F]
        Matrix (Fin n) (Fin n) (AlgebraicClosure F))
      (b : Module.Basis (Fin (n ^ 2)) F D)
      (bMat : Module.Basis (Fin (n ^ 2)) (AlgebraicClosure F)
        (Matrix (Fin n) (Fin n) (AlgebraicClosure F))),
      ∀ s : Fin (n ^ 2), bMat s = Φ ((1 : AlgebraicClosure F) ⊗ₜ[F] b s) := by
  obtain ⟨eSplit⟩ :=
    IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed F (AlgebraicClosure F) D
  let Φ := eSplit.trans (Matrix.reindexAlgEquiv (AlgebraicClosure F) (AlgebraicClosure F)
    (finCongr hdeg))
  let b := Module.finBasisOfFinrankEq F D ((TauCeti.Algebra.deg_sq F D).symm.trans (by rw [hdeg]))
  exact ⟨Φ, b, (b.baseChange (AlgebraicClosure F)).map Φ.toLinearEquiv,
    fun s ↦ by simp [Module.Basis.baseChange_apply]⟩

/-- For every field `k`, `n : ℕ`, and index type `ι`, `GenericMatrixAlgebra k n ι` has
`NoZeroDivisors`. -/
instance instNoZeroDivisorsGenericMatrixAlgebra (k : Type u) [Field k] (n : ℕ) (ι : Type v) :
    NoZeroDivisors (GenericMatrixAlgebra k n ι) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · exact inferInstance
  · obtain ⟨K, hKf, hKalg, Δ, hΔdiv, hΔalg, hΔcent, hΔfin, hdegΔ, _, _, _, _⟩ :=
      TauCeti.Algebra.exists_cyclicHahnDivisionRing_step k n (Nat.pos_of_ne_zero hn0)
    let _ : Field K := hKf; let _ : Algebra k K := hKalg
    let _ : DivisionRing Δ := hΔdiv; let _ : Algebra K Δ := hΔalg
    let _ : Algebra.IsCentral K Δ := hΔcent; let _ : FiniteDimensional K Δ := hΔfin
    let PK := MvPolynomial (ι × Fin (n ^ 2)) K; have _ : NoZeroDivisors (PK ⊗[K] Δ) :=
      TauCeti.Algebra.noZeroDivisors_mvPolynomial_tensorProduct (ι × Fin (n ^ 2)) (D := Δ)
    let Ω := AlgebraicClosure K; let PΩ := MvPolynomial (ι × Fin (n ^ 2)) Ω
    obtain ⟨Φ, b, bMat, hbMat_apply⟩ := exists_splitting_basis K Δ hdegΔ
    let mapKΩ : PK →ₐ[K] PΩ := MvPolynomial.mapAlgHom (Algebra.ofId K Ω)
    let leftHom : PK →ₐ[K] Matrix (Fin n) (Fin n) PΩ :=
      ((Algebra.ofId PΩ (Matrix (Fin n) (Fin n) PΩ)).restrictScalars K).comp mapKΩ
    let cMatHom : Matrix (Fin n) (Fin n) Ω →ₐ[K] Matrix (Fin n) (Fin n) PΩ :=
      ((Algebra.ofId Ω PΩ).restrictScalars K).mapMatrix
    let rightHom : Δ →ₐ[K] Matrix (Fin n) (Fin n) PΩ :=
      cMatHom.comp ((Φ.toAlgHom.restrictScalars K).comp Algebra.TensorProduct.includeRight)
    have hcomm_lr (p : PK) (d : Δ) : Commute (leftHom p) (rightHom d) :=
      _root_.Algebra.commutes (mapKΩ p) (rightHom d)
    let α : PK ⊗[K] Δ →ₐ[K] Matrix (Fin n) (Fin n) PΩ :=
      Algebra.TensorProduct.lift leftHom rightHom hcomm_lr
    have hα_tmul (p : PK) (s : Fin (n ^ 2)) : α (p ⊗ₜ[K] b s) =
        algebraMap PΩ (Matrix (Fin n) (Fin n) PΩ) (mapKΩ p) * (bMat s).map (algebraMap Ω PΩ) := by
      change Algebra.TensorProduct.lift leftHom rightHom hcomm_lr (p ⊗ₜ[K] b s) = _
      rw [Algebra.TensorProduct.lift_tmul]
      congr 1; exact Matrix.ext fun _ _ ↦ by simp [rightHom, cMatHom, hbMat_apply]
    have hα_inj : Function.Injective α := by
      rw [injective_iff_map_eq_zero]; intro z hz; let bPK := b.baseChange PK
      have hz_sum : z = ∑ s : Fin (n ^ 2), bPK.repr z s ⊗ₜ[K] b s := by
        conv_lhs => rw [← bPK.sum_repr z]
        exact Finset.sum_congr rfl fun s _ ↦ by
          rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hp_zero (s : Fin (n ^ 2)) : bPK.repr z s = 0 := by
        ext m; change (bPK.repr z s).coeff m = 0; have hmat : ∑ t : Fin (n ^ 2),
            algebraMap K Ω ((bPK.repr z t).coeff m) • bMat t = 0 := Matrix.ext fun i j ↦ by
          have hij : (α z i j).coeff m = 0 := by rw [hz]; rfl
          rw [hz_sum, map_sum, Matrix.sum_apply, MvPolynomial.coeff_sum] at hij
          have hterm (t : Fin (n ^ 2)) : (α (bPK.repr z t ⊗ₜ[K] b t) i j).coeff m =
              algebraMap K Ω ((bPK.repr z t).coeff m) *
                (bMat t : Matrix (Fin n) (Fin n) Ω) i j := by
            rw [hα_tmul, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
              Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm, ← Algebra.smul_def,
              MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.mapAlgHom_apply,
              MvPolynomial.coeff_map]; exact mul_comm _ _
          simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
            hterm] using hij
        exact (algebraMap K Ω).injective
          (by simpa using Fintype.linearIndependent_iff.mp bMat.linearIndependent _ hmat s)
      rw [hz_sum]; exact Finset.sum_eq_zero fun s _ ↦ by rw [hp_zero s, TensorProduct.zero_tmul]
    let ψ := basisSubstAlgHom ι bMat; let ψk : GenMatPoly k n ι →+* PΩ :=
      ψ.toRingHom.comp (MvPolynomial.map ((algebraMap K Ω).comp (algebraMap k K)))
    have hψk_inj : Function.Injective ψk := (basisSubstAlgHom_injective bMat).comp
      (MvPolynomial.map_injective _ ((algebraMap K Ω).injective.comp (algebraMap k K).injective))
    let ΨMat : Matrix (Fin n) (Fin n) (GenMatPoly k n ι) →+* Matrix (Fin n) (Fin n) PΩ :=
      ψk.mapMatrix
    have hΨMat_inj : Function.Injective ΨMat := fun _ _ hAB ↦
      Matrix.ext fun i j ↦ hψk_inj (congrArg (fun M : Matrix (Fin n) (Fin n) PΩ ↦ M i j) hAB)
    have hgen_in_range (r : ι) : ΨMat (genericMatrixPoly k n ι r) ∈ α.toRingHom.range := by
      refine ⟨∑ s : Fin (n ^ 2), MvPolynomial.X (r, s) ⊗ₜ[K] b s, ?_⟩
      change α (∑ s : Fin (n ^ 2), MvPolynomial.X (r, s) ⊗ₜ[K] b s) =
        ΨMat (genericMatrixPoly k n ι r)
      rw [map_sum]; refine Matrix.ext fun i j ↦ ?_; rw [Matrix.sum_apply]
      have hterm (s : Fin (n ^ 2)) : α (MvPolynomial.X (r, s) ⊗ₜ[K] b s) i j =
          ((bMat s : Matrix (Fin n) (Fin n) Ω) i j) • MvPolynomial.X (r, s) := by
        rw [hα_tmul, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm, ← Algebra.smul_def]
        congr 1; exact MvPolynomial.map_X _ _
      simp_rw [hterm]; simp [ΨMat, ψk, ψ, basisSubstAlgHom, genericMatrixPoly]
    have hscalar_in_range (c : k) :
        ΨMat (algebraMap k (Matrix (Fin n) (Fin n) (GenMatPoly k n ι)) c) ∈ α.toRingHom.range :=
      ⟨algebraMap K (PK ⊗[K] Δ) (algebraMap k K c), Matrix.ext fun i j ↦ by
        have hij := congrArg (fun M : Matrix (Fin n) (Fin n) PΩ ↦ M i j)
          (α.commutes (algebraMap k K c))
        rw [Matrix.algebraMap_matrix_apply] at hij
        change α (algebraMap K (PK ⊗[K] Δ) (algebraMap k K c)) i j =
          ψk ((algebraMap k (Matrix (Fin n) (Fin n) (GenMatPoly k n ι)) c) i j)
        rw [hij, Matrix.algebraMap_matrix_apply]
        by_cases heq : i = j
        · subst heq; simp only [↓reduceIte, ψk, RingHom.comp_apply, MvPolynomial.algebraMap_eq,
            MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ, basisSubstAlgHom,
            MvPolynomial.aeval_C]
          exact IsScalarTower.algebraMap_apply K Ω PΩ _
        · simp [heq]⟩
    have hmem_range (x) (hx : x ∈ GenericMatrixPolyAlgebra k n ι) : ΨMat x ∈ α.toRingHom.range :=
      Algebra.adjoin_induction (by rintro _ ⟨r, rfl⟩; exact hgen_in_range r) hscalar_in_range
        (fun _ _ _ _ hx₁ hx₂ ↦ by rw [map_add]; exact α.toRingHom.range.add_mem hx₁ hx₂)
        (fun _ _ _ _ hx₁ hx₂ ↦ by rw [map_mul]; exact α.toRingHom.range.mul_mem hx₁ hx₂) hx
    have _ : NoZeroDivisors (GenericMatrixPolyAlgebra k n ι) := ⟨fun {x y} hxy ↦ by
      obtain ⟨z₁, hz₁⟩ := hmem_range x.1 x.2; obtain ⟨z₂, hz₂⟩ := hmem_range y.1 y.2
      have h0 : z₁ * z₂ = 0 := hα_inj <| by
        change α.toRingHom (z₁ * z₂) = α.toRingHom 0
        rw [map_mul, hz₁, hz₂, ← ΨMat.map_mul, show x.1 * y.1 = (x * y).1 from rfl, hxy,
          Subalgebra.coe_zero, ΨMat.map_zero, map_zero]
      rcases mul_eq_zero.mp h0 with rfl | rfl
      · left; exact Subtype.ext (hΨMat_inj (hz₁.symm.trans ((map_zero α).trans ΨMat.map_zero.symm)))
      · right
        exact Subtype.ext (hΨMat_inj (hz₂.symm.trans ((map_zero α).trans ΨMat.map_zero.symm)))⟩
    exact Function.Injective.noZeroDivisors (genericMatrixPolyAlgebraEquiv k n ι).symm.toRingHom
      (genericMatrixPolyAlgebraEquiv k n ι).symm.injective
      (genericMatrixPolyAlgebraEquiv k n ι).symm.toRingHom.map_zero
      (genericMatrixPolyAlgebraEquiv k n ι).symm.toRingHom.map_mul

/-- For $n \ge 1$ (`[NeZero n]`), `GenericMatrixAlgebra k n ι` is a domain (`IsDomain`). -/
instance instIsDomainGenericMatrixAlgebra (k : Type u) [Field k] (n : ℕ) [NeZero n] (ι : Type v) :
    IsDomain (GenericMatrixAlgebra k n ι) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have _ : Nontrivial (GenericMatrixAlgebra k n ι) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  exact NoZeroDivisors.to_isDomain (GenericMatrixAlgebra k n ι)

/-- Explicit positivity-hypothesis form: for `0 < n`, `GenericMatrixAlgebra k n ι` is a domain. -/
theorem isDomain_genericMatrixAlgebra (k : Type u) [Field k] {n : ℕ} (hn : 0 < n) (ι : Type v) :
    IsDomain (GenericMatrixAlgebra k n ι) :=
  let _ : NeZero n := ⟨hn.ne'⟩; inferInstance

/-! ### 2. The universal division algebra $UD(k, n)$ -/

section UniversalDivisionAlgebraDefs

variable (k : Type u) [Field k] (n : ℕ) (ι : Type v)

/-- Carrier type of the center $R = Z(B_n)$ of `GenericMatrixAlgebra k n ι`. -/
@[expose] def GenericMatrixCenter : Type (max u v) :=
  ↥(Subalgebra.center k (GenericMatrixAlgebra k n ι))

/-- Commutative ring structure on `GenericMatrixCenter k n ι`. -/
noncomputable instance instCommRingGenericMatrixCenter : CommRing (GenericMatrixCenter k n ι) :=
  { (Subalgebra.center k (GenericMatrixAlgebra k n ι)).toRing with
    mul_comm := fun a b ↦ Subtype.ext (Subalgebra.mem_center_iff.mp b.2 a.1) }

/-- Base-field $k$-algebra structure on `GenericMatrixCenter k n ι`. -/
noncomputable instance instAlgebraBaseGenericMatrixCenter : Algebra k (GenericMatrixCenter k n ι) :=
  (Subalgebra.center k (GenericMatrixAlgebra k n ι)).algebra

/-- Natural $R$-algebra structure on `GenericMatrixAlgebra k n ι` over its center. -/
noncomputable instance instAlgebraCenterGenericMatrixAlgebra :
    Algebra (GenericMatrixCenter k n ι) (GenericMatrixAlgebra k n ι) where
  smul z b := z.1 * b
  algebraMap := (Subalgebra.center k (GenericMatrixAlgebra k n ι)).val.toRingHom
  commutes' z b := (Subalgebra.mem_center_iff.mp z.2 b).symm
  smul_def' _ _ := rfl

/-- `GenericMatrixCenter k n ι` has `NoZeroDivisors`. -/
instance instNoZeroDivisorsGenericMatrixCenter : NoZeroDivisors (GenericMatrixCenter k n ι) :=
  Function.Injective.noZeroDivisors (Subalgebra.center k (GenericMatrixAlgebra k n ι)).val.toRingHom
    Subtype.val_injective (map_zero _) (map_mul _)

/-- For `[NeZero n]`, `GenericMatrixCenter k n ι` is a commutative integral domain. -/
instance instIsDomainGenericMatrixCenter [NeZero n] : IsDomain (GenericMatrixCenter k n ι) := by
  have _ : Nontrivial (GenericMatrixCenter k n ι) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  exact NoZeroDivisors.to_isDomain (GenericMatrixCenter k n ι)

/-- The fraction field $L_n = \mathrm{Frac}(Z(B_n))$ of `GenericMatrixCenter k n ι`. -/
noncomputable abbrev UniversalCenter : Type (max u v) := FractionRing (GenericMatrixCenter k n ι)

/-- The universal division algebra $UD(k, n; \iota) = L_n \otimes_R B_n$ over `k` of degree `n`. -/
@[expose] def UniversalDivisionAlgebra : Type (max u v) :=
  UniversalCenter k n ι ⊗[GenericMatrixCenter k n ι] GenericMatrixAlgebra k n ι

/-- Ring structure on `UniversalDivisionAlgebra k n ι`. -/
noncomputable instance instRingUniversalDivisionAlgebra : Ring (UniversalDivisionAlgebra k n ι) :=
  inferInstanceAs
    (Ring (UniversalCenter k n ι ⊗[GenericMatrixCenter k n ι] GenericMatrixAlgebra k n ι))

/-- Canonical `UniversalCenter k n ι`-algebra structure on `UniversalDivisionAlgebra k n ι`. -/
noncomputable instance instAlgebraUniversalCenterUniversalDivisionAlgebra :
    Algebra (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) :=
  inferInstanceAs (Algebra (UniversalCenter k n ι)
    (UniversalCenter k n ι ⊗[GenericMatrixCenter k n ι] GenericMatrixAlgebra k n ι))

/-- Canonical `GenericMatrixCenter k n ι`-algebra structure on `UniversalDivisionAlgebra k n ι`. -/
noncomputable instance instAlgebraCenterUniversalDivisionAlgebra :
    Algebra (GenericMatrixCenter k n ι) (UniversalDivisionAlgebra k n ι) :=
  inferInstanceAs (Algebra (GenericMatrixCenter k n ι)
    (UniversalCenter k n ι ⊗[GenericMatrixCenter k n ι] GenericMatrixAlgebra k n ι))

/-- Scalar tower `GenericMatrixCenter → UniversalCenter → UniversalDivisionAlgebra`. -/
instance instIsScalarTowerCenterUniversalDivisionAlgebra :
    IsScalarTower (GenericMatrixCenter k n ι) (UniversalCenter k n ι)
      (UniversalDivisionAlgebra k n ι) :=
  inferInstanceAs (IsScalarTower (GenericMatrixCenter k n ι) (UniversalCenter k n ι)
    (UniversalCenter k n ι ⊗[GenericMatrixCenter k n ι] GenericMatrixAlgebra k n ι))

/-- Right-tensor $R$-algebra isomorphism `UniversalDivisionAlgebra k n ι ≃ₐ[R] (B_n ⊗[R] L_n)`. -/
noncomputable def universalDivisionAlgebraEquivRightTensor :
    UniversalDivisionAlgebra k n ι ≃ₐ[GenericMatrixCenter k n ι]
      (GenericMatrixAlgebra k n ι ⊗[GenericMatrixCenter k n ι] UniversalCenter k n ι) :=
  Algebra.TensorProduct.comm (GenericMatrixCenter k n ι)
    (UniversalCenter k n ι) (GenericMatrixAlgebra k n ι)

/-- Canonical inclusion `GenericMatrixAlgebra k n ι →ₐ[R] UniversalDivisionAlgebra k n ι`. -/
@[expose] noncomputable def includeGenericMatrixAlgebra :
    GenericMatrixAlgebra k n ι →ₐ[GenericMatrixCenter k n ι] UniversalDivisionAlgebra k n ι :=
  Algebra.TensorProduct.includeRight

/-- Center $L_n = \mathrm{Frac}(Z(B_n))$ of the countably-indexed `UD k n`. -/
noncomputable abbrev UDCenter : Type u := UniversalCenter k n ℕ

/-- Countably-indexed universal division algebra $UD(k, n)$ over `k` of degree `n` (`ι = ℕ`). -/
abbrev UD : Type u := UniversalDivisionAlgebra k n ℕ

end UniversalDivisionAlgebraDefs
private def permMatrix (R : Type*) [Semiring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if i = σ j then 1 else 0
private theorem permMatrix_pow (R : Type*) [Semiring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    permMatrix R σ ^ m = permMatrix R (σ ^ m) := by
  induction m with
  | zero => exact Matrix.ext fun i j ↦ by simp [pow_zero, permMatrix, Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]; refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
    · simp only [permMatrix, Matrix.of_apply, ↓reduceIte, mul_one, Equiv.Perm.coe_mul,
        Function.comp_apply]; split_ifs <;> simp_all
    · intro l _ hl; simp [permMatrix, hl]
    · intro h; exact absurd (Finset.mem_univ (σ j)) h
private theorem permMatrix_mul_single_mul_permMatrix (R : Type*) [Semiring R] {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) (a b : Fin n) :
    permMatrix R σ * Matrix.single a b (1 : R) * permMatrix R τ =
      Matrix.single (σ a) (τ.symm b) (1 : R) := Matrix.ext fun i j ↦ by
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ j)]
  · simp only [permMatrix, Matrix.of_apply, ↓reduceIte, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp only [Matrix.of_apply, Matrix.single_apply]
      have hiff : b = τ j ↔ τ.symm b = j :=
        ⟨fun h ↦ by rw [h, Equiv.symm_apply_apply], fun h ↦ by rw [← h, Equiv.apply_symm_apply]⟩
      split_ifs <;> simp_all
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro l _ hl; simp [permMatrix, hl]
  · intro h; exact absurd (Finset.mem_univ (τ j)) h
private theorem val_addRight_one_pow {n : ℕ} [NeZero n] (m : ℕ) (j : Fin n) :
    (((Equiv.addRight (1 : Fin n)) ^ m) j).1 = (j.1 + m) % n := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((Equiv.addRight (1 : Fin n) ^ m) j) + 1).1 = _; rw [Fin.val_add, ih]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · have h1 : (1 : Fin n).1 = 1 := Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne (NeZero.pos n) hn1.symm)
      rw [h1, Nat.mod_add_mod, Nat.add_assoc]
private theorem shiftMatrix_pow_mul_single_zero_mul_pow (R : Type*) [Semiring R] {n : ℕ}
    [NeZero n] (p q : Fin n) :
    permMatrix R (Equiv.addRight (1 : Fin n)) ^ p.1 * Matrix.single 0 0 (1 : R) *
      permMatrix R (Equiv.addRight (1 : Fin n)) ^ (n - q.1) = Matrix.single p q (1 : R) := by
  rw [permMatrix_pow, permMatrix_pow, permMatrix_mul_single_mul_permMatrix]; congr 1
  · ext; rw [val_addRight_one_pow, Fin.val_zero, zero_add, Nat.mod_eq_of_lt p.2]
  · apply (Equiv.addRight (1 : Fin n) ^ (n - q.1)).injective; rw [Equiv.apply_symm_apply]; ext
    rw [Fin.val_zero, val_addRight_one_pow, Nat.add_sub_of_le q.2.le, Nat.mod_self]
private theorem includeGenericMatrixAlgebra_smul {k : Type u} [Field k] {n : ℕ} {ι : Type v}
    (r : GenericMatrixCenter k n ι) (b : GenericMatrixAlgebra k n ι) :
    includeGenericMatrixAlgebra k n ι (r • b) =
      algebraMap (GenericMatrixCenter k n ι) (UniversalCenter k n ι) r •
        includeGenericMatrixAlgebra k n ι b := by
  rw [Algebra.smul_def, map_mul, (includeGenericMatrixAlgebra k n ι).commutes,
    IsScalarTower.algebraMap_apply (GenericMatrixCenter k n ι) (UniversalCenter k n ι)
      (UniversalDivisionAlgebra k n ι), ← Algebra.smul_def]
private theorem includeGenericMatrixAlgebra_algebraMap {k : Type u} [Field k] {n : ℕ} {ι : Type v}
    (r : GenericMatrixCenter k n ι) :
    includeGenericMatrixAlgebra k n ι (algebraMap _ _ r) =
      algebraMap (GenericMatrixCenter k n ι) (UniversalCenter k n ι) r •
        (1 : UniversalDivisionAlgebra k n ι) := by
  rw [(includeGenericMatrixAlgebra k n ι).commutes,
    IsScalarTower.algebraMap_apply (GenericMatrixCenter k n ι) (UniversalCenter k n ι)
      (UniversalDivisionAlgebra k n ι), Algebra.algebraMap_eq_smul_one]
private theorem center_algebraMap_ne_zero {k : Type u} [Field k] {n : ℕ} {ι : Type v}
    {s : GenericMatrixCenter k n ι} (hs : s ≠ 0) :
    algebraMap (GenericMatrixCenter k n ι) (UniversalCenter k n ι) s ≠ 0 :=
  fun h0 ↦ hs (IsFractionRing.injective (GenericMatrixCenter k n ι) (UniversalCenter k n ι)
    (h0.trans (map_zero _).symm))

/-- Every element of `UniversalDivisionAlgebra k n ι` (`n ≥ 1`) has the common-denominator form
`(algebraMap R L_n s)⁻¹ • includeGenericMatrixAlgebra k n ι b` with `s ≠ 0` in `R`. -/
theorem exists_inv_smul_includeGenericMatrixAlgebra (k : Type u) [Field k] (n : ℕ) [NeZero n]
    (ι : Type v) (q : UniversalDivisionAlgebra k n ι) :
    ∃ (s : GenericMatrixCenter k n ι) (b : GenericMatrixAlgebra k n ι),
      s ≠ 0 ∧ q = (algebraMap (GenericMatrixCenter k n ι) (UniversalCenter k n ι) s)⁻¹ •
        includeGenericMatrixAlgebra k n ι b := by
  let R := GenericMatrixCenter k n ι; let L := UniversalCenter k n ι
  let ιRL : R →+* L := algebraMap R L
  suffices ∀ t : L ⊗[R] GenericMatrixAlgebra k n ι, ∃ (s : R) (b : GenericMatrixAlgebra k n ι),
      s ≠ 0 ∧ t = (ιRL s)⁻¹ • ((1 : L) ⊗ₜ[R] b) from this q
  intro t; refine TensorProduct.inductionOn t (fun l x ↦ ?_) (fun q₁ q₂ ih₁ ih₂ ↦ ?_)
  · obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective R l
    refine ⟨s, a • x, nonZeroDivisors.ne_zero hs, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, Algebra.smul_def, mul_one, div_eq_mul_inv, mul_comm]
  · obtain ⟨s₁, b₁, hs₁, h₁⟩ := ih₁; obtain ⟨s₂, b₂, hs₂, h₂⟩ := ih₂
    refine ⟨s₁ * s₂, s₂ • b₁ + s₁ • b₂, mul_ne_zero hs₁ hs₂, ?_⟩
    have hs₁L := center_algebraMap_ne_zero hs₁; have hs₂L := center_algebraMap_ne_zero hs₂
    rw [TensorProduct.tmul_add, smul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul' s₂, TensorProduct.smul_tmul' s₁, map_mul, mul_inv_rev]
    have hterm1 : ((ιRL s₂)⁻¹ * (ιRL s₁)⁻¹) • ((s₂ • (1 : L)) ⊗ₜ[R] b₁) =
        (ιRL s₁)⁻¹ • ((1 : L) ⊗ₜ[R] b₁) := by
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
        Algebra.smul_def, mul_one, mul_one, mul_assoc (ιRL s₂)⁻¹,
        mul_comm (ιRL s₁)⁻¹ (ιRL s₂), ← mul_assoc, inv_mul_cancel₀ hs₂L, one_mul]
    have hterm2 : ((ιRL s₂)⁻¹ * (ιRL s₁)⁻¹) • ((s₁ • (1 : L)) ⊗ₜ[R] b₂) =
        (ιRL s₂)⁻¹ • ((1 : L) ⊗ₜ[R] b₂) := by
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
        Algebra.smul_def, mul_one, mul_one, mul_assoc (ιRL s₂)⁻¹, inv_mul_cancel₀ hs₁L, mul_one]
    rw [hterm1, hterm2, ← h₁, ← h₂]
private noncomputable def centerPolyMat {k : Type u} [Field k] {n : ℕ} {ι : Type v}
    (z : GenericMatrixCenter k n ι) : Matrix (Fin n) (Fin n) (GenMatPoly k n ι) :=
  Subtype.val ((genericMatrixPolyAlgebraEquiv k n ι).symm z.1)
private theorem map_centerPolyMat {k : Type u} [Field k] {n : ℕ} {ι : Type v}
    (z : GenericMatrixCenter k n ι) :
    polyToRatFuncMatrixAlgHom k n ι (centerPolyMat z) = Subtype.val z.1 :=
  congrArg Subtype.val ((genericMatrixPolyAlgebraEquiv k n ι).apply_symm_apply z.1)

section NontrivialIndex

variable (k : Type u) [Field k] (n : ℕ) [NeZero n] (ι : Type v) [Nontrivial ι]
private theorem exists_surjective_matrix_and_span_top :
    (∃ π : GenericMatrixAlgebra k n ι →ₐ[k] Matrix (Fin n) (Fin n) k, Function.Surjective π) ∧
      Submodule.span (GenMatRatFunc k n ι)
        (GenericMatrixAlgebra k n ι : Set (Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι))) = ⊤ := by
  classical
  obtain ⟨r₀, r₁, hr⟩ := exists_pair_ne ι
  let P : Matrix (Fin n) (Fin n) k := permMatrix k (Equiv.addRight (1 : Fin n))
  let E₀₀ : Matrix (Fin n) (Fin n) k := Matrix.single 0 0 1
  let ev : GenMatPoly k n ι →ₐ[k] k := MvPolynomial.aeval fun v ↦
    if v.1 = r₀ then P v.2.1 v.2.2 else if v.1 = r₁ then E₀₀ v.2.1 v.2.2 else 0
  have hev_r₀ : ev.mapMatrix (genericMatrixPoly k n ι r₀) = P :=
    Matrix.ext fun i j ↦ by simp [ev, genericMatrixPoly]
  have hev_r₁ : ev.mapMatrix (genericMatrixPoly k n ι r₁) = E₀₀ :=
    Matrix.ext fun i j ↦ by simp [ev, genericMatrixPoly, hr.symm]
  let WPoly (p q : Fin n) : Matrix (Fin n) (Fin n) (GenMatPoly k n ι) :=
    genericMatrixPoly k n ι r₀ ^ p.1 * genericMatrixPoly k n ι r₁ *
      genericMatrixPoly k n ι r₀ ^ (n - q.1)
  have hWPoly_mem (p q : Fin n) : WPoly p q ∈ GenericMatrixPolyAlgebra k n ι :=
    Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (genericMatrixPoly_mem k n ι r₀) p.1)
        (genericMatrixPoly_mem k n ι r₁))
      (Subalgebra.pow_mem _ (genericMatrixPoly_mem k n ι r₀) (n - q.1))
  have hev_WPoly (p q : Fin n) : ev.mapMatrix (WPoly p q) = Matrix.single p q (1 : k) := by
    simp only [WPoly, map_mul, map_pow, hev_r₀, hev_r₁]
    exact shiftMatrix_pow_mul_single_zero_mul_pow k p q
  let π : GenericMatrixAlgebra k n ι →ₐ[k] Matrix (Fin n) (Fin n) k :=
    (ev.mapMatrix.comp (GenericMatrixPolyAlgebra k n ι).val).comp
      (genericMatrixPolyAlgebraEquiv k n ι).symm.toAlgHom
  refine ⟨⟨π, fun M ↦ ?_⟩, ?_⟩
  · refine ⟨∑ p : Fin n, ∑ q : Fin n,
        M p q • genericMatrixPolyAlgebraEquiv k n ι ⟨WPoly p q, hWPoly_mem p q⟩,
        Matrix.ext fun i j ↦ ?_⟩
    simp only [π, map_sum, map_smul, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.symm_apply_apply, Subalgebra.coe_val, hev_WPoly]
    rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · rw [Matrix.sum_apply, Finset.sum_eq_single j]; · simp
      · intro q _ hq; rw [Matrix.smul_apply, Matrix.single_apply,
          ite_eq_right (fun h : i = i ∧ q = j ↦ hq h.2), smul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro p _ hp; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun q _ ↦ by
        rw [Matrix.smul_apply, Matrix.single_apply,
          ite_eq_right (fun h : p = i ∧ q = j ↦ hp h.1), smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  · let F := GenMatRatFunc k n ι; let ιPF : GenMatPoly k n ι →+* F := algebraMap _ F
    let W (p q : Fin n) : Matrix (Fin n) (Fin n) F := (WPoly p q).map ιPF
    have hW_mem (p q : Fin n) : W p q ∈ GenericMatrixAlgebra k n ι := by
      have hmem := (genericMatrixPolyAlgebraEquiv k n ι ⟨WPoly p q, hWPoly_mem p q⟩).2
      rwa [show Subtype.val (genericMatrixPolyAlgebraEquiv k n ι ⟨WPoly p q, hWPoly_mem p q⟩) =
        W p q from Matrix.ext fun _ _ ↦ rfl] at hmem
    let TPoly : Matrix (Fin n × Fin n) (Fin n × Fin n) (GenMatPoly k n ι) :=
      Matrix.of fun a b ↦ WPoly b.1 b.2 a.1 a.2
    have hTPoly_ev : TPoly.map ev.toRingHom = 1 := Matrix.ext fun a b ↦ by
      have hsingle := congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M a.1 a.2) (hev_WPoly b.1 b.2)
      change ev (WPoly b.1 b.2 a.1 a.2) = (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) k) a b
      rw [← show (ev.mapMatrix (WPoly b.1 b.2)) a.1 a.2 = ev (WPoly b.1 b.2 a.1 a.2) from rfl,
        hsingle, Matrix.single_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [ite_eq_right (fun h : b.1 = a.1 ∧ b.2 = a.2 ↦ hab (Prod.ext h.1.symm h.2.symm)),
          ite_eq_right hab]
    have hdet_ne : TPoly.det ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have h1 : ev.toRingHom TPoly.det = 1 := by
        rw [ev.toRingHom.map_det, RingHom.mapMatrix_apply, hTPoly_ev, Matrix.det_one]
      rwa [h0, map_zero] at h1
    let TRat : Matrix (Fin n × Fin n) (Fin n × Fin n) F := TPoly.map ιPF
    have hTRat_det_ne : TRat.det ≠ 0 := by
      rw [show TRat.det = ιPF TPoly.det from (ιPF.map_det TPoly).symm]
      exact fun h0 ↦ hdet_ne (IsFractionRing.injective (GenMatPoly k n ι) F
        (h0.trans (map_zero ιPF).symm))
    have hmul_inv : TRat * TRat⁻¹ = 1 := Matrix.mul_nonsing_inv TRat (IsUnit.mk0 _ hTRat_det_ne)
    rw [eq_top_iff]; intro M _
    have hsingle_mem (c : Fin n × Fin n) : Matrix.single c.1 c.2 (1 : F) ∈
        Submodule.span F (GenericMatrixAlgebra k n ι : Set (Matrix (Fin n) (Fin n) F)) := by
      have hEq : Matrix.single c.1 c.2 (1 : F) =
          ∑ b : Fin n × Fin n, (TRat⁻¹ b c) • W b.1 b.2 := Matrix.ext fun i j ↦ by
        have hentry := congrArg (fun X : Matrix (Fin n × Fin n) (Fin n × Fin n) F ↦ X (i, j) c)
          hmul_inv
        rw [Matrix.mul_apply, Matrix.one_apply] at hentry
        have hlhs : (∑ b : Fin n × Fin n, TRat (i, j) b * TRat⁻¹ b c) =
            (∑ b : Fin n × Fin n, (TRat⁻¹ b c) • W b.1 b.2) i j := by
          rw [Matrix.sum_apply]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.smul_apply, smul_eq_mul, mul_comm]; rfl
        rw [hlhs] at hentry; refine Eq.trans ?_ hentry.symm; rw [Matrix.single_apply]
        by_cases hc : (i, j) = c
        · rw [← hc]; simp
        · rw [ite_eq_right (fun h : c.1 = i ∧ c.2 = j ↦ hc (Prod.ext h.1.symm h.2.symm)),
            ite_eq_right hc]
      rw [hEq]; exact Submodule.sum_mem _ fun b _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (hW_mem b.1 b.2))
    have hM_eq : M = ∑ c : Fin n × Fin n, M c.1 c.2 • Matrix.single c.1 c.2 (1 : F) :=
      Matrix.ext fun i j ↦ by
        rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]; · simp
        · intro c _ hc; simp [show ¬ (c.1 = i ∧ c.2 = j) from fun h ↦ hc (Prod.ext h.1 h.2)]
        · intro h; exact absurd (Finset.mem_univ (i, j)) h
    rw [hM_eq]; exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (hsingle_mem c)
private theorem centerRatMat_eq_algebraMap_entry_zero (z : GenericMatrixCenter k n ι) :
    Subtype.val z.1 = algebraMap (GenMatRatFunc k n ι)
      (Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι)) ((Subtype.val z.1) 0 0) := by
  let F := GenMatRatFunc k n ι; have hspan := (exists_surjective_matrix_and_span_top k n ι).2
  have hcent : Subtype.val z.1 ∈ Subalgebra.center F (Matrix (Fin n) (Fin n) F) := by
    rw [Subalgebra.mem_center_iff]; intro M
    refine Submodule.span_induction (p := fun X _ ↦ X * Subtype.val z.1 = Subtype.val z.1 * X)
      (fun X hX ↦ congrArg Subtype.val (Subalgebra.mem_center_iff.mp z.2 ⟨X, hX⟩))
      (by simp) (fun _ _ _ _ hX hY ↦ by rw [add_mul, mul_add, hX, hY])
      (fun c _ _ hX ↦ by rw [Algebra.smul_mul_assoc, hX, Algebra.mul_smul_comm])
      (hspan ▸ Submodule.mem_top : M ∈ Submodule.span F (GenericMatrixAlgebra k n ι : Set _))
  have _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [Algebra.IsCentral.center_eq_bot F (Matrix (Fin n) (Fin n) F), Algebra.mem_bot] at hcent
  obtain ⟨c, hc⟩ := hcent
  have hc0 : (Subtype.val z.1) 0 0 = c := by
    rw [← hc, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
  rw [hc0, hc]
private theorem centerPolyMat_eq_algebraMap_entry_zero (z : GenericMatrixCenter k n ι) :
    centerPolyMat z = algebraMap (GenMatPoly k n ι)
      (Matrix (Fin n) (Fin n) (GenMatPoly k n ι)) (centerPolyMat z 0 0) := by
  apply polyToRatFuncMatrixAlgHom_injective k n ι; have h1 := map_centerPolyMat z
  have h00 : algebraMap (GenMatPoly k n ι) (GenMatRatFunc k n ι) (centerPolyMat z 0 0) =
      (Subtype.val z.1) 0 0 :=
    congrArg (fun M : Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι) ↦ M 0 0) h1
  refine Matrix.ext fun i j ↦ ?_
  rw [h1, centerRatMat_eq_algebraMap_entry_zero k n ι z, ← h00]
  simp [polyToRatFuncMatrixAlgHom, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
    Matrix.one_apply]
private noncomputable def centerToPoly : GenericMatrixCenter k n ι →ₐ[k] GenMatPoly k n ι where
  toFun z := centerPolyMat z 0 0
  map_one' := by
    have h1 : centerPolyMat (1 : GenericMatrixCenter k n ι) = 1 :=
      polyToRatFuncMatrixAlgHom_injective k n ι ((map_centerPolyMat 1).trans (map_one _).symm)
    change centerPolyMat 1 0 0 = 1; rw [h1]; rfl
  map_mul' x y := by
    have h1 : centerPolyMat (x * y) = centerPolyMat x * centerPolyMat y :=
      congrArg Subtype.val ((genericMatrixPolyAlgebraEquiv k n ι).symm.toAlgHom.map_mul x.1 y.1)
    have h2 : centerPolyMat (x * y) = centerPolyMat x 0 0 • centerPolyMat y := by
      conv_lhs => rw [h1, centerPolyMat_eq_algebraMap_entry_zero k n ι x,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    exact (congrArg (fun M : Matrix (Fin n) (Fin n) (GenMatPoly k n ι) ↦ M 0 0) h2).trans
      (by rw [Matrix.smul_apply, smul_eq_mul])
  map_zero' := by
    have h0 : centerPolyMat (0 : GenericMatrixCenter k n ι) = 0 :=
      polyToRatFuncMatrixAlgHom_injective k n ι ((map_centerPolyMat 0).trans (map_zero _).symm)
    change centerPolyMat 0 0 0 = 0; rw [h0]; rfl
  map_add' x y := congrArg (fun u : GenericMatrixPolyAlgebra k n ι ↦ Subtype.val u 0 0)
    ((genericMatrixPolyAlgebraEquiv k n ι).symm.toAlgHom.map_add x.1 y.1)
  commutes' c := by
    have hc : centerPolyMat (algebraMap k (GenericMatrixCenter k n ι) c) =
        algebraMap k (Matrix (Fin n) (Fin n) (GenMatPoly k n ι)) c :=
      polyToRatFuncMatrixAlgHom_injective k n ι
        ((map_centerPolyMat _).trans ((polyToRatFuncMatrixAlgHom k n ι).commutes c).symm)
    change centerPolyMat (algebraMap k _ c) 0 0 = algebraMap k (GenMatPoly k n ι) c
    rw [hc, Matrix.algebraMap_matrix_apply, ite_eq_left rfl]
private theorem centerToPoly_injective : Function.Injective (centerToPoly k n ι) := fun x y hxy ↦
  Subtype.ext <| (genericMatrixPolyAlgebraEquiv k n ι).symm.injective <| Subtype.ext <|
    show centerPolyMat x = centerPolyMat y from
      (centerPolyMat_eq_algebraMap_entry_zero k n ι x).trans
        (by rw [show centerPolyMat x 0 0 = centerPolyMat y 0 0 from hxy,
          ← centerPolyMat_eq_algebraMap_entry_zero k n ι y])
private noncomputable def universalCenterToRatFunc :
    UniversalCenter k n ι →+* GenMatRatFunc k n ι :=
  IsFractionRing.lift (A := GenericMatrixCenter k n ι) (K := UniversalCenter k n ι)
    (g := (algebraMap (GenMatPoly k n ι) (GenMatRatFunc k n ι)).comp
      (centerToPoly k n ι).toRingHom)
    ((IsFractionRing.injective (GenMatPoly k n ι) (GenMatRatFunc k n ι)).comp
      (centerToPoly_injective k n ι))
private theorem universalCenterToRatFunc_algebraMap (z : GenericMatrixCenter k n ι) :
    universalCenterToRatFunc k n ι (algebraMap (GenericMatrixCenter k n ι) _ z) =
      (Subtype.val z.1) 0 0 := by
  unfold universalCenterToRatFunc; rw [IsFractionRing.lift_algebraMap]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι) ↦ M 0 0)
    (map_centerPolyMat z)
section MatrixEmbedding
@[instance_reducible]
private noncomputable def centerMatAlgebra :
    Algebra (GenericMatrixCenter k n ι) (Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι)) :=
  Algebra.compHom (Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι))
    ((universalCenterToRatFunc k n ι).comp
      (algebraMap (GenericMatrixCenter k n ι) (UniversalCenter k n ι)))
attribute [local instance] centerMatAlgebra
private noncomputable def matLeftAlgHom : UniversalCenter k n ι →ₐ[GenericMatrixCenter k n ι]
    Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι) :=
  { ((algebraMap (GenMatRatFunc k n ι) (Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι))).comp
      (universalCenterToRatFunc k n ι)) with commutes' := fun _ ↦ rfl }
private noncomputable def matRightAlgHom : GenericMatrixAlgebra k n ι →ₐ[GenericMatrixCenter k n ι]
    Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι) :=
  { (GenericMatrixAlgebra k n ι).val.toRingHom with
    commutes' := fun z ↦ by
      change Subtype.val z.1 = algebraMap (GenMatRatFunc k n ι) _
        (universalCenterToRatFunc k n ι (algebraMap _ _ z))
      rw [universalCenterToRatFunc_algebraMap]
      exact centerRatMat_eq_algebraMap_entry_zero k n ι z }
private theorem matAlgHom_comm (l : UniversalCenter k n ι) (b : GenericMatrixAlgebra k n ι) :
    Commute (matLeftAlgHom k n ι l) (matRightAlgHom k n ι b) :=
  _root_.Algebra.commutes (universalCenterToRatFunc k n ι l) (Subtype.val b)
private noncomputable def universalToMatrixRingHom :
    UniversalDivisionAlgebra k n ι →+* Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι) :=
  (Algebra.TensorProduct.lift (matLeftAlgHom k n ι) (matRightAlgHom k n ι)
    (matAlgHom_comm k n ι)).toRingHom
private theorem universalToMatrixRingHom_tmul (l : UniversalCenter k n ι)
    (b : GenericMatrixAlgebra k n ι) :
    universalToMatrixRingHom k n ι
      ((l ⊗ₜ[GenericMatrixCenter k n ι] b :
        UniversalCenter k n ι ⊗[GenericMatrixCenter k n ι] GenericMatrixAlgebra k n ι)) =
      universalCenterToRatFunc k n ι l • Subtype.val b :=
  (Algebra.TensorProduct.lift_tmul (matLeftAlgHom k n ι) (matRightAlgHom k n ι)
    (matAlgHom_comm k n ι) l b).trans
    (Algebra.smul_def (universalCenterToRatFunc k n ι l) (Subtype.val b)).symm
end MatrixEmbedding
private theorem universalToMatrixRingHom_injective :
    Function.Injective (universalToMatrixRingHom k n ι) := by
  rw [injective_iff_map_eq_zero]; intro q hq
  obtain ⟨s, b, hs, hq_eq⟩ := exists_inv_smul_includeGenericMatrixAlgebra k n ι q
  have hsmul : (algebraMap (GenericMatrixCenter k n ι) (UniversalCenter k n ι) s)⁻¹ •
      includeGenericMatrixAlgebra k n ι b =
      ((algebraMap (GenericMatrixCenter k n ι) (UniversalCenter k n ι) s)⁻¹ ⊗ₜ[
        GenericMatrixCenter k n ι] b) := by
    have h1 (c : UniversalCenter k n ι) :
        c • ((1 : UniversalCenter k n ι) ⊗ₜ[GenericMatrixCenter k n ι] b) = c ⊗ₜ b := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact h1 _
  rw [hq_eq, hsmul, universalToMatrixRingHom_tmul] at hq
  have hs_ne : universalCenterToRatFunc k n ι
      (algebraMap (GenericMatrixCenter k n ι) (UniversalCenter k n ι) s)⁻¹ ≠ 0 :=
    (map_ne_zero (universalCenterToRatFunc k n ι)).mpr (inv_ne_zero (center_algebraMap_ne_zero hs))
  have hb0 : b = 0 := Subtype.ext ((smul_eq_zero.mp hq).resolve_left hs_ne)
  rw [hq_eq, hb0, map_zero, smul_zero]
private theorem includeGenericMatrixAlgebra_injective :
    Function.Injective (includeGenericMatrixAlgebra k n ι) := fun x y hxy ↦ by
  have h := congrArg (universalToMatrixRingHom k n ι) hxy
  have hval (u : GenericMatrixAlgebra k n ι) :
      universalToMatrixRingHom k n ι (includeGenericMatrixAlgebra k n ι u) = Subtype.val u := by
    change universalToMatrixRingHom k n ι (1 ⊗ₜ u) = Subtype.val u
    simpa using universalToMatrixRingHom_tmul k n ι 1 u
  exact Subtype.ext ((hval x).symm.trans (h.trans (hval y)))

/-- For `[NeZero n]` and `[Nontrivial ι]`, `UniversalDivisionAlgebra k n ι` is a domain. -/
instance instIsDomainUniversalDivisionAlgebra : IsDomain (UniversalDivisionAlgebra k n ι) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have _ : Nontrivial (UniversalDivisionAlgebra k n ι) :=
    ⟨⟨0, 1, fun h01 ↦ zero_ne_one (α := Matrix (Fin n) (Fin n) (GenMatRatFunc k n ι)) <| by
      simpa using congrArg (universalToMatrixRingHom k n ι) h01⟩⟩
  have _ : NoZeroDivisors (UniversalDivisionAlgebra k n ι) := ⟨fun {q₁ q₂} hmul ↦ by
    obtain ⟨s₁, b₁, _, rfl⟩ := exists_inv_smul_includeGenericMatrixAlgebra k n ι q₁
    obtain ⟨s₂, b₂, _, rfl⟩ := exists_inv_smul_includeGenericMatrixAlgebra k n ι q₂
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← map_mul] at hmul
    by_cases hinv : (algebraMap (GenericMatrixCenter k n ι) (UniversalCenter k n ι) s₁)⁻¹ *
        (algebraMap (GenericMatrixCenter k n ι) (UniversalCenter k n ι) s₂)⁻¹ = 0
    · rcases mul_eq_zero.mp hinv with h1 | h2
      · left; rw [h1, zero_smul]
      · right; rw [h2, zero_smul]
    · have hb0 : b₁ * b₂ = 0 := includeGenericMatrixAlgebra_injective k n ι
        (((smul_eq_zero.mp hmul).resolve_left hinv).trans (map_zero _).symm)
      rcases mul_eq_zero.mp hb0 with rfl | rfl <;> [left; right] <;> rw [map_zero, smul_zero]⟩
  exact NoZeroDivisors.to_isDomain (UniversalDivisionAlgebra k n ι)

/-- `UniversalDivisionAlgebra k n ι` is central over `UniversalCenter k n ι`. -/
instance instIsCentralUniversalDivisionAlgebra :
    Algebra.IsCentral (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) := by
  let R := GenericMatrixCenter k n ι; let L := UniversalCenter k n ι; refine ⟨fun q hq ↦ ?_⟩
  obtain ⟨s, b, hs, rfl⟩ := exists_inv_smul_includeGenericMatrixAlgebra k n ι q
  have hsL := center_algebraMap_ne_zero hs
  have hb_cent : b ∈ Subalgebra.center k (GenericMatrixAlgebra k n ι) := by
    rw [Subalgebra.mem_center_iff]; intro x
    apply includeGenericMatrixAlgebra_injective k n ι; rw [map_mul, map_mul]
    have hmul := congrArg ((algebraMap R L s) • ·)
      (Subalgebra.mem_center_iff.mp hq (includeGenericMatrixAlgebra k n ι x))
    rwa [Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hsL, one_smul,
      Algebra.smul_mul_assoc, smul_smul, mul_inv_cancel₀ hsL, one_smul] at hmul
  let r : R := ⟨b, hb_cent⟩; refine ⟨(algebraMap R L s)⁻¹ * algebraMap R L r, ?_⟩
  have hinc_r : includeGenericMatrixAlgebra k n ι b =
      algebraMap L (UniversalDivisionAlgebra k n ι) (algebraMap R L r) := by
    rw [← IsScalarTower.algebraMap_apply R L (UniversalDivisionAlgebra k n ι)]
    exact (includeGenericMatrixAlgebra k n ι).commutes r
  rw [hinc_r, Algebra.smul_def, ← map_mul]; rfl
private theorem exists_formanekEval_ne_zero_genericMatrixAlgebra :
    ∃ (x₀ : GenericMatrixAlgebra k n ι) (y₀ : Fin n → GenericMatrixAlgebra k n ι),
      Algebra.formanekEval n x₀ y₀ ≠ 0 := by
  obtain ⟨⟨π, hπ⟩, _⟩ := exists_surjective_matrix_and_span_top k n ι
  obtain ⟨Xk, Yk, hne⟩ := Matrix.exists_formanekEval_ne_zero k (NeZero.pos n)
  obtain ⟨x₀, hx₀⟩ := hπ Xk; choose y₀ hy₀ using fun i ↦ hπ (Yk i); refine ⟨x₀, y₀, fun h0 ↦ hne ?_⟩
  have hmap := π.toRingHom.map_formanekEval n x₀ y₀
  rw [h0, map_zero] at hmap; simpa [hx₀, show (⇑π ∘ y₀) = Yk from funext hy₀] using hmap.symm

/-- Using Formanek's central polynomial and the spanning of $M_n(k(X))$ by $B_n$,
`UniversalDivisionAlgebra k n ι` is a simple ring (`IsSimpleRing`). -/
instance instIsSimpleRingUniversalDivisionAlgebra :
    IsSimpleRing (UniversalDivisionAlgebra k n ι) := by
  classical
  let R := GenericMatrixCenter k n ι; let L := UniversalCenter k n ι
  let B := GenericMatrixAlgebra k n ι; let Q := UniversalDivisionAlgebra k n ι
  let F := GenMatRatFunc k n ι; let M := Matrix (Fin n) (Fin n) F
  let inc := includeGenericMatrixAlgebra k n ι; have _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  refine ⟨⟨fun J ↦ ?_⟩⟩; by_cases hJ : J = ⊥; · exact Or.inl hJ
  refine Or.inr ((TwoSidedIdeal.one_mem_iff J).mp ?_)
  obtain ⟨q, hqJ, hq0⟩ : ∃ q ∈ J, q ≠ 0 := by
    by_contra hall; push Not at hall
    exact hJ (le_antisymm (fun x hx ↦ (TwoSidedIdeal.mem_bot Q).mpr (hall x hx)) bot_le)
  obtain ⟨s, a, hs, hqa⟩ := exists_inv_smul_includeGenericMatrixAlgebra k n ι q
  have ha0 : a ≠ 0 := fun h0 ↦ hq0 (by rw [hqa, h0, map_zero, smul_zero])
  have haJ : inc a ∈ J := by
    have hmul : algebraMap L Q (algebraMap R L s) * q ∈ J := J.mul_mem_left _ _ hqJ
    rwa [hqa, ← Algebra.smul_def, smul_smul,
      mul_inv_cancel₀ (center_algebraMap_ne_zero hs), one_smul] at hmul
  let IM : Submodule F M := Submodule.span F ((Subtype.val : B → M) '' {u : B | inc u ∈ J})
  have hspanB : Submodule.span F (B : Set M) = ⊤ := (exists_surjective_matrix_and_span_top k n ι).2
  have hIM_left (X Y : M) (hY : Y ∈ IM) : X * Y ∈ IM :=
    Submodule.span_induction (p := fun Z _ ↦ Z * Y ∈ IM)
      (fun Z hZ ↦ Submodule.span_induction (p := fun W _ ↦ Z * W ∈ IM)
        (by rintro _ ⟨u, hu, rfl⟩; exact Submodule.subset_span ⟨(⟨Z, hZ⟩ : B) * u,
              by rw [Set.mem_ofPred_eq, map_mul]; exact J.mul_mem_left _ _ hu, rfl⟩)
        (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact IM.add_mem h₁ h₂)
        (fun c _ _ hx ↦ by rw [Algebra.mul_smul_comm]; exact IM.smul_mem c hx) hY)
      (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact IM.add_mem h₁ h₂)
      (fun c _ _ hZ ↦ by rw [Algebra.smul_mul_assoc]; exact IM.smul_mem c hZ)
      (hspanB ▸ Submodule.mem_top : X ∈ Submodule.span F (B : Set M))
  have hIM_right (X Y : M) (hX : X ∈ IM) : X * Y ∈ IM :=
    Submodule.span_induction (p := fun Z _ ↦ X * Z ∈ IM)
      (fun Z hZ ↦ Submodule.span_induction (p := fun W _ ↦ W * Z ∈ IM)
        (by rintro _ ⟨u, hu, rfl⟩; exact Submodule.subset_span ⟨u * (⟨Z, hZ⟩ : B),
              by rw [Set.mem_ofPred_eq, map_mul]; exact J.mul_mem_right _ _ hu, rfl⟩)
        (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact IM.add_mem h₁ h₂)
        (fun c _ _ hx ↦ by rw [Algebra.smul_mul_assoc]; exact IM.smul_mem c hx) hX)
      (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact IM.add_mem h₁ h₂)
      (fun c _ _ hZ ↦ by rw [Algebra.mul_smul_comm]; exact IM.smul_mem c hZ)
      (hspanB ▸ Submodule.mem_top : Y ∈ Submodule.span F (B : Set M))
  let JM : TwoSidedIdeal M := TwoSidedIdeal.mk' (IM : Set M) IM.zero_mem
    (fun hx hy ↦ IM.add_mem hx hy) (fun hx ↦ IM.neg_mem hx)
    (fun {x y} hy ↦ hIM_left x y hy) (fun {x y} hx ↦ hIM_right x y hx)
  have hJM_ne_bot : JM ≠ ⊥ := fun hbot ↦ ha0 <| Subtype.ext <|
    (TwoSidedIdeal.mem_bot M).mp (hbot ▸ (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr
      (Submodule.subset_span ⟨a, haJ, rfl⟩))
  have hJM_top : JM = ⊤ :=
    (IsSimpleRing.simple (R := M)).eq_bot_or_eq_top JM |>.resolve_left hJM_ne_bot
  have hIM_top : IM = ⊤ := top_unique fun X _ ↦
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ X).mp (hJM_top ▸ TwoSidedIdeal.mem_top M)
  obtain ⟨x₀, y₀, hf0_ne⟩ := exists_formanekEval_ne_zero_genericMatrixAlgebra k n ι
  let L₀ : M →ₗ[F] M :=
    { toFun := fun m ↦ Algebra.formanekMultilinearMap F n (Subtype.val x₀)
        (Function.update (fun i ↦ Subtype.val (y₀ i)) 0 m)
      map_add' := fun m₁ m₂ ↦
        (Algebra.formanekMultilinearMap F n (Subtype.val x₀)).map_update_add _ 0 m₁ m₂
      map_smul' := fun c m ↦
        (Algebra.formanekMultilinearMap F n (Subtype.val x₀)).map_update_smul _ 0 c m }
  have hL₀_y0 : L₀ (Subtype.val (y₀ 0)) ≠ 0 := by
    change Algebra.formanekEval n (Subtype.val x₀)
      (Function.update (fun i ↦ Subtype.val (y₀ i)) 0 (Subtype.val (y₀ 0))) ≠ 0
    rw [Function.update_eq_self 0]
    exact fun h0 ↦ hf0_ne (Subtype.ext ((B.val.toRingHom.map_formanekEval n x₀ y₀).trans h0))
  obtain ⟨u, huJ, hu_ne⟩ : ∃ u : B, inc u ∈ J ∧ L₀ (Subtype.val u) ≠ 0 := by
    by_contra hall; push Not at hall
    have hker : IM ≤ LinearMap.ker L₀ :=
      Submodule.span_le.mpr (by rintro _ ⟨u, huJ, rfl⟩; exact hall u huJ)
    exact hL₀_y0 (hker (hIM_top ▸ Submodule.mem_top))
  let y' : Fin n → B := Function.update y₀ 0 u; let cB : B := Algebra.formanekEval n x₀ y'
  have hcB_val : Subtype.val cB = L₀ (Subtype.val u) :=
    (B.val.toRingHom.map_formanekEval n x₀ y').trans <|
      congrArg (Algebra.formanekEval n (Subtype.val x₀)) <|
        funext fun i ↦ by by_cases hi : i = 0 <;> simp [y', hi]
  have hcB_ne : cB ≠ 0 := fun h0 ↦ hu_ne (hcB_val.symm.trans (congrArg Subtype.val h0))
  have hcB_cent : cB ∈ Subalgebra.center k B := by
    rw [Subalgebra.mem_center_iff]; intro b; apply Subtype.ext
    have hcentM : Subtype.val cB ∈ Subalgebra.center F M := by
      rw [hcB_val]; exact Matrix.formanekEval_mem_center (Subtype.val x₀) _
    exact Subalgebra.mem_center_iff.mp hcentM (Subtype.val b)
  let cR : R := ⟨cB, hcB_cent⟩; have hcR_ne : cR ≠ 0 := fun h0 ↦ hcB_ne (congrArg Subtype.val h0)
  obtain ⟨uQ, huQ⟩ : IsUnit (inc cB) := by
    rw [show inc cB = algebraMap L Q (algebraMap R L cR) by
      rw [← IsScalarTower.algebraMap_apply R L Q]; exact inc.commutes cR]
    exact (IsUnit.mk0 (algebraMap R L cR) (center_algebraMap_ne_zero hcR_ne)).map (algebraMap L Q)
  have hinc_cB_mem : inc cB ∈ J := by
    let qHom := J.ringCon.mk'
    have hker : TwoSidedIdeal.ker qHom = J := TwoSidedIdeal.ker_ringCon_mk' J
    rw [← hker, TwoSidedIdeal.mem_ker,
      show inc cB = Algebra.formanekEval n (inc x₀) (inc ∘ y') from
        inc.toRingHom.map_formanekEval n x₀ y',
      qHom.map_formanekEval, ← Algebra.formanekMultilinearMap_apply (R := ℤ)]
    refine MultilinearMap.map_coord_zero _ (0 : Fin n) ?_
    have hu_ker : inc u ∈ TwoSidedIdeal.ker qHom := hker.symm ▸ huJ
    rw [show (qHom ∘ (inc ∘ y')) 0 = qHom (inc u) by simp [y']]
    rwa [TwoSidedIdeal.mem_ker] at hu_ker
  rw [show (1 : Q) = inc cB * ↑uQ⁻¹ by rw [← huQ, Units.mul_inv]]
  exact J.mul_mem_right _ _ hinc_cB_mem
private theorem standardPoly_universalDivisionAlgebra_props :
    (FreeAlgebra.standardPoly (UniversalCenter k n ι) (2 * n) ≠ 0) ∧
      (FreeAlgebra.standardPoly (UniversalCenter k n ι) (2 * n)).totalDegree ≤ 2 * n ∧
      Algebra.SatisfiesPoly (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι)
        (FreeAlgebra.standardPoly (UniversalCenter k n ι) (2 * n)) := by
  classical
  let L := UniversalCenter k n ι; refine ⟨?_, ?_, fun x ↦ ?_⟩
  · obtain ⟨w, hw⟩ := PaperLib.FreeAlgebra.hasUnitWordCoeff_standardPoly L (2 * n)
    exact fun h0 ↦ not_isUnit_zero (by rwa [h0, FreeAlgebra.wordCoeff_zero] at hw)
  · rw [FreeAlgebra.totalDegree_le_iff]; intro w hw
    rw [FreeAlgebra.standardPoly_def, FreeAlgebra.wordCoeff_sum] at hw
    obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul L, FreeAlgebra.wordCoeff_smul] at hσ
    have hlist : (List.ofFn fun i : Fin (2 * n) ↦ FreeAlgebra.ι L (σ i)) =
        (List.ofFn σ).map (FreeAlgebra.ι L) := by rw [List.map_ofFn]; rfl
    rw [hlist, FreeAlgebra.wordCoeff_list_prod_map_ι] at hσ
    have heq : w.toList = List.ofFn σ := by by_contra hne; simp [hne] at hσ
    rw [heq, List.length_ofFn]
  · rw [FreeAlgebra.lift_standardPoly]; apply universalToMatrixRingHom_injective k n ι
    rw [(universalToMatrixRingHom k n ι).map_standardIdentity, map_zero]
    exact PaperLib.Matrix.standardIdentity_two_mul (GenMatRatFunc k n ι) n _

/-- By Amitsur--Levitzki and Kaplansky's theorem for simple PI-algebras,
`UniversalDivisionAlgebra k n ι` is finite-dimensional over `UniversalCenter k n ι`. -/
instance instFiniteDimensionalUniversalDivisionAlgebra :
    FiniteDimensional (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) := by
  obtain ⟨hf_ne, hd, hsat⟩ := standardPoly_universalDivisionAlgebra_props k n ι
  obtain ⟨_, _, m, D, hD_div, hD_alg, hm_pos, _, ⟨eQD⟩⟩ :=
    IsLeftPrimitiveRing.exists_algEquiv_matrix_divisionRing_of_satisfiesPoly
      (K := UniversalCenter k n ι) (A := UniversalDivisionAlgebra k n ι) hf_ne hd hsat
  let _ : DivisionRing D := hD_div; let _ : Algebra (UniversalCenter k n ι) D := hD_alg
  have _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have _ : Algebra.IsCentral (UniversalCenter k n ι) (Matrix (Fin m) (Fin m) D) :=
    Algebra.IsCentral.of_algEquiv (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) _ eQD
  have _ : Algebra.IsCentral (UniversalCenter k n ι) D :=
    Algebra.IsCentral.of_matrix (UniversalCenter k n ι) D (Fin m)
  have hscal_inj : Function.Injective
      (Matrix.scalarAlgHom (Fin m) (UniversalCenter k n ι) : D →ₐ[_] Matrix (Fin m) (Fin m) D) :=
    fun _ _ h ↦ Matrix.scalar_inj.mp (by simpa only [Matrix.scalarAlgHom_apply] using h)
  obtain ⟨_, _, _, _, _⟩ := DivisionRing.finiteDimensional_center_of_satisfiesPoly
    (K := UniversalCenter k n ι) (D := D) hf_ne hd
    ((eQD.satisfiesPoly_iff.mp hsat).of_injective _ hscal_inj)
  exact Module.Finite.equiv eQD.symm.toLinearEquiv

/-- For `[NeZero n]` and `[Nontrivial ι]`, `UniversalDivisionAlgebra k n ι` is a `DivisionRing`. -/
noncomputable instance instDivisionRingUniversalDivisionAlgebra :
    DivisionRing (UniversalDivisionAlgebra k n ι) :=
  divisionRingOfFiniteDimensional (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι)

/-- The degree of `UniversalDivisionAlgebra k n ι` over `UniversalCenter k n ι` is `n`. -/
@[simp]
theorem deg_universalDivisionAlgebra :
    TauCeti.Algebra.deg (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) = n := by
  obtain ⟨hf_ne, hd, hsat⟩ := standardPoly_universalDivisionAlgebra_props k n ι
  obtain ⟨_, _, _, h2deg, ⟨eSplit⟩⟩ := DivisionRing.finiteDimensional_center_of_satisfiesPoly
    (K := UniversalCenter k n ι) (D := UniversalDivisionAlgebra k n ι) hf_ne hd hsat
  refine le_antisymm (by omega) ?_; by_contra hlt; push Not at hlt
  obtain ⟨x₀, y₀, hf0_ne⟩ := exists_formanekEval_ne_zero_genericMatrixAlgebra k n ι
  let inc := includeGenericMatrixAlgebra k n ι
  have hQ_ne : Algebra.formanekEval n (inc x₀) (inc ∘ y₀) ≠ 0 := by
    have hmap : inc (Algebra.formanekEval n x₀ y₀) = Algebra.formanekEval n (inc x₀) (inc ∘ y₀) :=
      inc.toRingHom.map_formanekEval n x₀ y₀
    rw [← hmap]; exact fun h0 ↦ hf0_ne (includeGenericMatrixAlgebra_injective k n ι
      (h0.trans (map_zero inc).symm))
  have _ : Nonempty (Fin (TauCeti.Algebra.deg (UniversalCenter k n ι)
      (UniversalDivisionAlgebra k n ι))) :=
    ⟨⟨0, TauCeti.Algebra.deg_pos (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι)⟩⟩
  let ρ := eSplit.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := UniversalCenter k n ι)
      (A := AlgebraicClosure (UniversalCenter k n ι))
      (B := UniversalDivisionAlgebra k n ι)).toRingHom
  have hρ_ne : ρ (Algebra.formanekEval n (inc x₀) (inc ∘ y₀)) ≠ 0 :=
    fun h0 ↦ hQ_ne (ρ.injective (h0.trans (map_zero ρ).symm))
  rw [ρ.map_formanekEval, Matrix.formanekEval_eq_zero_of_lt hlt] at hρ_ne; exact hρ_ne rfl

/-- The Schur index of `UniversalDivisionAlgebra k n ι` over `UniversalCenter k n ι` is `n`. -/
theorem index_universalDivisionAlgebra :
    TauCeti.Algebra.index (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) = n := by
  rw [TauCeti.Algebra.index_eq_deg_of_divisionRing, deg_universalDivisionAlgebra]

/-- The vector-space dimension of `UniversalDivisionAlgebra k n ι` over `UniversalCenter k n ι` is
`n ^ 2`. -/
theorem finrank_universalDivisionAlgebra :
    finrank (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) = n ^ 2 := by
  rw [← TauCeti.Algebra.deg_sq, deg_universalDivisionAlgebra]

end NontrivialIndex

/-! ### 3. Amitsur's specialization theorem for $G$-crossed products -/
private theorem exists_polynomial_map_eq_smul {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (P : Polynomial K) :
    ∃ (s : R) (Q : Polynomial R),
      s ≠ 0 ∧ Q.map (algebraMap R K) = algebraMap R K s • P := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨s₁, Q₁, hs₁, h₁⟩ := ih₁; obtain ⟨s₂, Q₂, hs₂, h₂⟩ := ih₂
    refine ⟨s₁ * s₂, s₂ • Q₁ + s₁ • Q₂, mul_ne_zero hs₁ hs₂,
      AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)⟩
    have hc₁ := congrArg (fun q : Polynomial K ↦ q.coeff d) h₁
    have hc₂ := congrArg (fun q : Polynomial K ↦ q.coeff d) h₂
    simp only [Polynomial.coeff_map, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, map_add, map_mul] at hc₁ hc₂ ⊢; rw [hc₁, hc₂]; ring
  | monomial m l =>
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective R l
    have hsF : algebraMap R K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    exact ⟨s, Polynomial.monomial m a, nonZeroDivisors.ne_zero hs,
      by rw [Polynomial.map_monomial, Polynomial.smul_monomial, smul_eq_mul, mul_div_cancel₀ _ hsF]⟩
private theorem infinite_center_of_deg_ge_two {F D : Type*} [Field F] [DivisionRing D]
    [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D] {n : ℕ}
    (hdeg : TauCeti.Algebra.deg F D = n) (hn2 : 2 ≤ n) : Infinite F := by
  refine not_finite_iff_infinite.mp fun hfinF ↦ ?_; have _ : Finite D := Module.finite_of_finite F
  have h1 : TauCeti.Algebra.deg F D = 1 :=
    (TauCeti.Algebra.deg_eq_of_algEquiv (TauCeti.baseFieldAlgEquivOfFinite F D)).trans
      (TauCeti.Algebra.deg_self F)
  omega
private def unitConjAlgHom {F D : Type*} [CommSemiring F] [Ring D] [Algebra F D] (u : Dˣ) :
    D →ₐ[F] D where
  toFun x := (u : D) * x * (↑u⁻¹ : D)
  map_one' := by simp
  map_mul' x y := by
    calc (u : D) * (x * y) * (↑u⁻¹ : D)
        = (u : D) * x * ((↑u⁻¹ : D) * (u : D) * y) * (↑u⁻¹ : D) := by
          rw [Units.inv_mul, one_mul]; simp only [mul_assoc]
      _ = ((u : D) * x * (↑u⁻¹ : D)) * ((u : D) * y * (↑u⁻¹ : D)) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' x y := by rw [mul_add, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one,
      Algebra.smul_mul_assoc, Units.mul_inv]
private theorem exists_specialization_ringHom_center_ne_zero {k : Type*} [Field k] {n : ℕ}
    [NeZero n] {ι : Type*} [Nontrivial ι] (F : Type*) [Field F] [Infinite F] [Algebra k F]
    (D : Type*) [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    (hdeg : TauCeti.Algebra.deg F D = n) {C_tot : GenericMatrixCenter k n ι} (hC : C_tot ≠ 0) :
    ∃ (φ : GenericMatrixAlgebra k n ι →+* D) (φR : GenericMatrixCenter k n ι →+* F),
      (∀ z : GenericMatrixCenter k n ι, φ z.1 = algebraMap F D (φR z)) ∧ φR C_tot ≠ 0 := by
  classical
  let Ω := AlgebraicClosure F; obtain ⟨Ψ, bD, bMat, hbMat_apply⟩ := exists_splitting_basis F D hdeg
  let embD : D →ₐ[F] Matrix (Fin n) (Fin n) Ω :=
    (Ψ.toAlgHom.restrictScalars F).comp Algebra.TensorProduct.includeRight
  have _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hembD_inj : Function.Injective embD := embD.toRingHom.injective
  have hbMat_emb (s : Fin (n ^ 2)) : embD (bD s) = bMat s := (hbMat_apply s).symm
  let fC : GenMatPoly k n ι := centerToPoly k n ι C_tot
  have hfC_ne : fC ≠ 0 := fun h0 ↦ hC (centerToPoly_injective k n ι (h0.trans (map_zero _).symm))
  let ιkΩ : k →+* Ω := (algebraMap F Ω).comp (algebraMap k F)
  let fΩ : MvPolynomial (GenMatVar n ι) Ω := MvPolynomial.map ιkΩ fC; have hfΩ_ne : fΩ ≠ 0 :=
    fun h0 ↦ hfC_ne (MvPolynomial.map_injective _ ιkΩ.injective (h0.trans (map_zero _).symm))
  let ψ := basisSubstAlgHom ι bMat; have hgΩ_ne : ψ fΩ ≠ 0 :=
    fun h0 ↦ hfΩ_ne (basisSubstAlgHom_injective bMat (h0.trans (map_zero ψ).symm))
  have hrange_inf : (Set.range (algebraMap F Ω)).Infinite :=
    Set.infinite_range_of_injective (algebraMap F Ω).injective
  obtain ⟨xΩ, hxΩ_mem, hxΩ_ne⟩ : ∃ xΩ ∈ Set.pi Set.univ
      (fun _ : ι × Fin (n ^ 2) ↦ Set.range (algebraMap F Ω)),
      MvPolynomial.eval xΩ (ψ fΩ) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hgΩ_ne (MvPolynomial.funext_set _ (fun _ ↦ hrange_inf) fun x hx ↦
      (hall x hx).trans (map_zero _).symm)
  choose coord hcoord using fun w : ι × Fin (n ^ 2) ↦ hxΩ_mem w (Set.mem_univ w)
  let d : ι → D := fun r ↦ ∑ s : Fin (n ^ 2), coord (r, s) • bD s
  let ev_d : GenMatPoly k n ι →+* Ω := MvPolynomial.eval₂Hom ιkΩ fun v ↦ embD (d v.1) v.2.1 v.2.2
  have hev_fC_ne : ev_d fC ≠ 0 := by
    have h1 : ev_d = (MvPolynomial.eval xΩ).comp (ψ.toRingHom.comp (MvPolynomial.map ιkΩ)) :=
      MvPolynomial.ringHom_ext (fun c ↦ by simp [ev_d]) <| by
        rintro ⟨r, i, j⟩
        simp only [ev_d, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ, basisSubstAlgHom, MvPolynomial.aeval_X,
          map_sum, d, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [map_smul embD, hbMat_emb s]
        change (coord (r, s) • (bMat s : Matrix (Fin n) (Fin n) Ω)) i j = _
        rw [Matrix.smul_apply, Algebra.smul_def, hcoord (r, s),
          MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
    exact (RingHom.congr_fun h1 fC).symm ▸ hxΩ_ne
  have hmem_range (x) (hx : x ∈ GenericMatrixPolyAlgebra k n ι) :
      ev_d.mapMatrix x ∈ embD.toRingHom.range :=
    Algebra.adjoin_induction
      (by rintro _ ⟨r, rfl⟩; exact ⟨d r, Matrix.ext fun i j ↦ by simp [ev_d, genericMatrixPoly]⟩)
      (fun c ↦ ⟨algebraMap F D (algebraMap k F c), Matrix.ext fun i j ↦ by
        change embD (algebraMap F D (algebraMap k F c)) i j =
          ev_d ((algebraMap k (Matrix (Fin n) (Fin n) (GenMatPoly k n ι)) c) i j)
        rw [embD.commutes, Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
        by_cases heq : i = j <;> simp [heq, ev_d, ιkΩ, MvPolynomial.algebraMap_eq]⟩)
      (fun _ _ _ _ hx₁ hx₂ ↦ by rw [map_add]; exact embD.toRingHom.range.add_mem hx₁ hx₂)
      (fun _ _ _ _ hx₁ hx₂ ↦ by rw [map_mul]; exact embD.toRingHom.range.mul_mem hx₁ hx₂) hx
  let toRange : GenericMatrixPolyAlgebra k n ι →+* embD.toRingHom.range :=
    { toFun := fun x ↦ ⟨ev_d.mapMatrix x.1, hmem_range x.1 x.2⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1) }
  let eEmb : D ≃+* embD.toRingHom.range := RingEquiv.ofBijective embD.toRingHom.rangeRestrict
    ⟨fun a b h ↦ hembD_inj (congrArg Subtype.val h), embD.toRingHom.rangeRestrict_surjective⟩
  let φ : GenericMatrixAlgebra k n ι →+* D :=
    eEmb.symm.toRingHom.comp (toRange.comp (genericMatrixPolyAlgebraEquiv k n ι).symm.toRingHom)
  have hφ_emb (b : GenericMatrixAlgebra k n ι) :
      embD (φ b) = ev_d.mapMatrix (Subtype.val ((genericMatrixPolyAlgebraEquiv k n ι).symm b)) :=
    congrArg Subtype.val
      (eEmb.apply_symm_apply (toRange ((genericMatrixPolyAlgebraEquiv k n ι).symm b)))
  have hscal_ev (p : GenMatPoly k n ι) :
      ev_d.mapMatrix (algebraMap (GenMatPoly k n ι) (Matrix (Fin n) (Fin n) (GenMatPoly k n ι)) p) =
        ev_d p • (1 : Matrix (Fin n) (Fin n) Ω) := Matrix.ext fun i j ↦ by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply,
      Matrix.smul_apply, Matrix.one_apply]; by_cases heq : i = j <;> simp [heq]
  have hφ_center (z : GenericMatrixCenter k n ι) : φ z.1 ∈ (⊥ : Subalgebra F D) := by
    rw [← Algebra.IsCentral.center_eq_bot F D, Subalgebra.mem_center_iff]
    intro y; apply hembD_inj; rw [map_mul, map_mul, hφ_emb z.1]
    change _ * ev_d.mapMatrix (centerPolyMat z) = ev_d.mapMatrix (centerPolyMat z) * _
    rw [centerPolyMat_eq_algebraMap_entry_zero k n ι z, hscal_ev,
      Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, one_mul]
  let φBot : GenericMatrixCenter k n ι →+* (⊥ : Subalgebra F D) :=
    { toFun := fun z ↦ ⟨φ z.1, hφ_center z⟩
      map_one' := Subtype.ext φ.map_one, map_mul' := fun x y ↦ Subtype.ext (φ.map_mul x.1 y.1)
      map_zero' := Subtype.ext φ.map_zero, map_add' := fun x y ↦ Subtype.ext (φ.map_add x.1 y.1) }
  let φR : GenericMatrixCenter k n ι →+* F := (Algebra.botEquiv F D).toRingEquiv.toRingHom.comp φBot
  have hφR_spec (z : GenericMatrixCenter k n ι) : φ z.1 = algebraMap F D (φR z) :=
    (congrArg Subtype.val ((Algebra.botEquiv F D).symm_apply_apply ⟨φ z.1, hφ_center z⟩)).symm
  refine ⟨φ, φR, hφR_spec, fun h0 ↦ hev_fC_ne ?_⟩
  have h1 : embD (φ C_tot.1) = 0 := by rw [hφR_spec, h0, map_zero, map_zero]
  rw [hφ_emb] at h1; change ev_d.mapMatrix (centerPolyMat C_tot) = 0 at h1
  rw [centerPolyMat_eq_algebraMap_entry_zero k n ι C_tot, hscal_ev] at h1
  change ev_d (centerPolyMat C_tot 0 0) = 0
  simpa using congrArg (fun M : Matrix (Fin n) (Fin n) Ω ↦ M 0 0) h1
private theorem isGCrossedProduct_of_deg_eq_one {F D G : Type*} [Field F] [DivisionRing D]
    [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D] [Group G] [Finite G]
    (hdeg : TauCeti.Algebra.deg F D = 1) (hGcard : Nat.card G = 1) :
    IsGCrossedProduct F D G := by
  have _ : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by rw [hGcard])
  let K : Subalgebra F D := ⊥
  have hcommK : IsMulCommutative K := ⟨⟨fun a b ↦ Subtype.ext <| by
    obtain ⟨ca, hca⟩ := Algebra.mem_bot.mp a.2; obtain ⟨cb, hcb⟩ := Algebra.mem_bot.mp b.2
    change (a : D) * (b : D) = (b : D) * (a : D); rw [← hca, ← hcb, ← map_mul, mul_comm, map_mul]⟩⟩
  have hfinK : finrank F K = 1 :=
    (Algebra.botEquiv F D).toLinearEquiv.finrank_eq.trans (Module.finrank_self F)
  have hmaxK : IsMaximalSubfield F K :=
    isMaximalSubfield_iff_finrank_eq_deg.mpr ⟨hcommK, hfinK.trans hdeg.symm⟩
  let _ : Field K := commSubalgebraField hmaxK.1 hmaxK.2.1
  have hgalK : IsGalois F K := (Algebra.botEquiv F D).symm.transfer_galois.mp (IsGalois.self F)
  have _ : Subsingleton (K ≃ₐ[F] K) := ⟨fun σ₁ σ₂ ↦ AlgEquiv.ext fun x ↦ by
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp x.2
    rw [show x = algebraMap F K c from Subtype.ext hc.symm, σ₁.commutes, σ₂.commutes]⟩
  exact ⟨K, hmaxK, hgalK, ⟨{
    toFun := fun _ ↦ 1, invFun := fun _ ↦ 1
    left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _
    map_mul' := fun _ _ ↦ (mul_one 1).symm }⟩⟩
private theorem exists_generic_crossedProduct_data {k : Type*} [Field k] {n : ℕ} [NeZero n]
    {ι : Type*} [Nontrivial ι] {G : Type*} [Group G]
    (hUD : IsGCrossedProduct (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) G) :
    let R := GenericMatrixCenter k n ι; let B := GenericMatrixAlgebra k n ι
    ∃ (θ : B) (sPoly cConj : G → R) (QPoly : G → Polynomial R) (vConj wConj : G → B)
      (δDiff : G → G → R) (qDiff : G → G → B),
      (∀ g, sPoly g ≠ 0) ∧ (∀ g, cConj g ≠ 0) ∧ (∀ g h, δDiff g h ≠ 0) ∧
      (∀ g, vConj g * wConj g = algebraMap R B (cConj g) ∧
        wConj g * vConj g = algebraMap R B (cConj g)) ∧
      (∀ g, sPoly g • (vConj g * θ * wConj g) = cConj g • Polynomial.aeval θ (QPoly g)) ∧
      (∀ g₁ g₂, cConj (g₁ * g₂) • (vConj g₁ * (vConj g₂ * θ * wConj g₂) * wConj g₁) =
        (cConj g₁ * cConj g₂) • (vConj (g₁ * g₂) * θ * wConj (g₁ * g₂))) ∧
      (∀ g₁ g₂, g₁ ≠ g₂ →
        (cConj g₂ • (vConj g₁ * θ * wConj g₁) - cConj g₁ • (vConj g₂ * θ * wConj g₂)) *
          qDiff g₁ g₂ = algebraMap R B (δDiff g₁ g₂)) := by
  classical
  let R := GenericMatrixCenter k n ι; let L := UniversalCenter k n ι
  let B := GenericMatrixAlgebra k n ι; let Q := UniversalDivisionAlgebra k n ι
  let inc := includeGenericMatrixAlgebra k n ι
  have hinc_inj : Function.Injective inc := includeGenericMatrixAlgebra_injective k n ι
  obtain ⟨M, hmaxM, hgalM, ⟨eAutG⟩⟩ := hUD
  let _ : Field M := commSubalgebraField hmaxM.1 hmaxM.2.1; let _ : IsMulCommutative M := hmaxM.1
  have _ : IsGalois L M := hgalM; have _ : FiniteDimensional L M := inferInstance
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element L M
  obtain ⟨s₀, θ, hs₀, hα₀_eq⟩ := exists_inv_smul_includeGenericMatrixAlgebra k n ι (α₀ : Q)
  have hθ_mem : inc θ ∈ M := by
    have hsmul : algebraMap R L s₀ • (α₀ : Q) = inc θ := by
      rw [hα₀_eq, smul_smul, mul_inv_cancel₀ (center_algebraMap_ne_zero hs₀), one_smul]
    exact hsmul ▸ M.smul_mem α₀.2 _
  let θM : M := ⟨inc θ, hθ_mem⟩
  have hθM_adjoin : Algebra.adjoin L ({θM} : Set M) = ⊤ := by
    have hθM_prim : L⟮θM⟯ = (⊤ : IntermediateField L M) := top_unique <| by
      rw [← hα₀, IntermediateField.adjoin_simple_le_iff,
        show α₀ = (algebraMap R L s₀)⁻¹ • θM from Subtype.ext hα₀_eq]
      exact L⟮θM⟯.toSubalgebra.smul_mem (IntermediateField.mem_adjoin_simple_self L θM) _
    have hsub := congrArg IntermediateField.toSubalgebra hθM_prim
    rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsGalois.integral L θM).isAlgebraic, IntermediateField.top_toSubalgebra] at hsub
  let σ : G ≃* (M ≃ₐ[L] M) := eAutG.symm; have hex_poly (g : G) : ∃ (s : R) (Pg : Polynomial R),
      s ≠ 0 ∧ algebraMap R L s • ((σ g θM : M) : Q) = inc (Polynomial.aeval θ Pg) := by
    have hmem : σ g θM ∈ Algebra.adjoin L ({θM} : Set M) := hθM_adjoin ▸ Algebra.mem_top
    obtain ⟨P₀, hP₀⟩ := Algebra.adjoin_singleton_eq_range_aeval L θM ▸ hmem
    have hP₀' : Polynomial.aeval θM P₀ = σ g θM := hP₀
    obtain ⟨s, Pg, hs, hPg⟩ := exists_polynomial_map_eq_smul (R := R) P₀
    refine ⟨s, Pg, hs, ?_⟩
    have hval : ((Polynomial.aeval θM (Pg.map (algebraMap R L)) : M) : Q) =
        algebraMap R L s • ((σ g θM : M) : Q) := by rw [hPg, map_smul, hP₀']; rfl
    exact hval.symm.trans ((Polynomial.aeval_algHom_apply inc θ Pg).symm.trans <|
      (Polynomial.aeval_map_algebraMap L (inc θ) Pg).symm.trans
        (Polynomial.aeval_algHom_apply M.val θM (Pg.map (algebraMap R L)))).symm
  choose sPoly QPoly hsPoly hQPoly using hex_poly; have hex_conj (g : G) : ∃ (cg : R) (vg wg : B),
      cg ≠ 0 ∧ (vg * wg = algebraMap R B cg ∧ wg * vg = algebraMap R B cg) ∧
      ∀ x : M, algebraMap R L cg • ((σ g x : M) : Q) = inc vg * (x : Q) * inc wg := by
    obtain ⟨ug, hug⟩ := exists_unit_conj_of_algEquiv_subalgebra M (σ g)
    obtain ⟨d₁, vg, hd₁, hvg⟩ := exists_inv_smul_includeGenericMatrixAlgebra k n ι (ug : Q)
    obtain ⟨d₂, wg, hd₂, hwg⟩ := exists_inv_smul_includeGenericMatrixAlgebra k n ι (↑ug⁻¹ : Q)
    have hinc_vg : inc vg = algebraMap R L d₁ • (ug : Q) := by
      rw [hvg, smul_smul, mul_inv_cancel₀ (center_algebraMap_ne_zero hd₁), one_smul]
    have hinc_wg : inc wg = algebraMap R L d₂ • (↑ug⁻¹ : Q) := by
      rw [hwg, smul_smul, mul_inv_cancel₀ (center_algebraMap_ne_zero hd₂), one_smul]
    refine ⟨d₁ * d₂, vg, wg, mul_ne_zero hd₁ hd₂, ⟨hinc_inj ?_, hinc_inj ?_⟩, fun x ↦ ?_⟩
    · rw [map_mul, hinc_vg, hinc_wg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        Units.mul_inv, includeGenericMatrixAlgebra_algebraMap, map_mul]
    · rw [map_mul, hinc_vg, hinc_wg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        Units.inv_mul, mul_comm (algebraMap R L d₂), includeGenericMatrixAlgebra_algebraMap,
        map_mul]
    · rw [hug x, map_mul, hinc_vg, hinc_wg, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        Algebra.smul_mul_assoc, smul_smul, mul_comm (algebraMap R L d₂)]
  choose cConj vConj wConj hcConj hvwConj hConjM using hex_conj; have hConjθ (g : G) :
      algebraMap R L (cConj g) • ((σ g θM : M) : Q) = inc (vConj g * θ * wConj g) := by
    rw [hConjM g θM, map_mul, map_mul]
  have hI2 (g : G) : sPoly g • (vConj g * θ * wConj g) = cConj g • Polynomial.aeval θ (QPoly g) :=
    hinc_inj <| by
      rw [includeGenericMatrixAlgebra_smul, includeGenericMatrixAlgebra_smul, ← hConjθ, ← hQPoly,
        smul_smul, smul_smul, mul_comm]
  have hI3 (g₁ g₂ : G) :
      cConj (g₁ * g₂) • (vConj g₁ * (vConj g₂ * θ * wConj g₂) * wConj g₁) =
        (cConj g₁ * cConj g₂) • (vConj (g₁ * g₂) * θ * wConj (g₁ * g₂)) :=
    hinc_inj <| by
      rw [includeGenericMatrixAlgebra_smul, includeGenericMatrixAlgebra_smul, map_mul inc,
        map_mul inc, ← hConjθ g₂, ← hConjθ (g₁ * g₂)]
      have hstep := hConjM g₁ (σ g₂ θM)
      rw [← show σ (g₁ * g₂) θM = σ g₁ (σ g₂ θM) by rw [map_mul, AlgEquiv.mul_apply]] at hstep
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← hstep, smul_smul, smul_smul, smul_smul,
        map_mul (algebraMap R L)]
      exact congrArg (· • ((σ (g₁ * g₂) θM : M) : Q)) (by ring)
  let diffB (g₁ g₂ : G) : B :=
    cConj g₂ • (vConj g₁ * θ * wConj g₁) - cConj g₁ • (vConj g₂ * θ * wConj g₂)
  have hex_diff (g₁ g₂ : G) : ∃ (δ : R) (qInv : B),
      δ ≠ 0 ∧ (g₁ ≠ g₂ → diffB g₁ g₂ * qInv = algebraMap R B δ) := by
    by_cases hne : g₁ = g₂
    · exact ⟨1, 0, one_ne_zero, fun h ↦ absurd hne h⟩
    · have hdiff_ne : diffB g₁ g₂ ≠ 0 := fun h0 ↦ hne <| σ.injective <| by
        have hinc0 : inc (diffB g₁ g₂) = 0 := by rw [h0, map_zero]
        rw [map_sub, includeGenericMatrixAlgebra_smul, includeGenericMatrixAlgebra_smul,
          ← hConjθ, ← hConjθ, sub_eq_zero, smul_smul, smul_smul] at hinc0
        have hc₁L := center_algebraMap_ne_zero (hcConj g₁)
        have hc₂L := center_algebraMap_ne_zero (hcConj g₂)
        have hθ_eq : σ g₁ θM = σ g₂ θM := Subtype.ext <| by
          have hmul :=
            congrArg ((algebraMap R L (cConj g₁) * algebraMap R L (cConj g₂))⁻¹ • ·) hinc0
          rwa [smul_smul, smul_smul, mul_comm (algebraMap R L (cConj g₂)),
            inv_mul_cancel₀ (mul_ne_zero hc₁L hc₂L), one_smul, one_smul] at hmul
        have hle_eq : (⊤ : Subalgebra L M) ≤ AlgHom.equalizer (σ g₁).toAlgHom (σ g₂).toAlgHom := by
          rw [← hθM_adjoin, Algebra.adjoin_le_iff]
          intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hθ_eq
        exact AlgEquiv.ext fun x ↦ hle_eq Algebra.mem_top
      have hd_ne : inc (diffB g₁ g₂) ≠ 0 :=
        fun h0 ↦ hdiff_ne (hinc_inj (h0.trans (map_zero inc).symm))
      obtain ⟨δ, qInv, hδ, hqInv⟩ :=
        exists_inv_smul_includeGenericMatrixAlgebra k n ι (inc (diffB g₁ g₂))⁻¹
      refine ⟨δ, qInv, hδ, fun _ ↦ hinc_inj ?_⟩
      have hinc_q : inc qInv = algebraMap R L δ • (inc (diffB g₁ g₂))⁻¹ := by
        rw [hqInv, smul_smul, mul_inv_cancel₀ (center_algebraMap_ne_zero hδ), one_smul]
      rw [map_mul, hinc_q, Algebra.mul_smul_comm, mul_inv_cancel₀ hd_ne,
        includeGenericMatrixAlgebra_algebraMap]
  choose δDiff qDiff hδDiff hqDiff using hex_diff
  exact ⟨θ, sPoly, cConj, QPoly, vConj, wConj, δDiff, qDiff,
    hsPoly, hcConj, hδDiff, hvwConj, hI2, hI3, hqDiff⟩

/-- **Amitsur's Specialization Theorem** (`[Algebra k F]` form): if `UniversalDivisionAlgebra k n ι`
(`n ≥ 1`, `Nontrivial ι`) is a `G`-crossed product over `UniversalCenter k n ι`, then every
finite-dimensional central division algebra `D` of degree `n` over an extension `F / k` is also a
`G`-crossed product. -/
theorem isGCrossedProduct_of_universalDivisionAlgebra_of_algebra
    {k : Type*} [Field k] {n : ℕ} [NeZero n] {ι : Type*} [Nontrivial ι] {G : Type*} [Group G]
    (hUD : IsGCrossedProduct (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) G)
    (F : Type*) [Field F] [Algebra k F] (D : Type*) [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D] (hdeg : TauCeti.Algebra.deg F D = n) :
    IsGCrossedProduct F D G := by
  classical
  obtain ⟨hGfin, hGcard⟩ := card_eq_deg_of_isGCrossedProduct hUD
  rw [deg_universalDivisionAlgebra] at hGcard; have _ : Finite G := hGfin
  by_cases hn1 : n = 1
  · subst hn1; exact isGCrossedProduct_of_deg_eq_one hdeg hGcard
  · have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
    have _ : Infinite F := infinite_center_of_deg_ge_two hdeg hn2
    obtain ⟨θ, sPoly, cConj, QPoly, vConj, wConj, δDiff, qDiff,
      hsPoly, hcConj, hδDiff, hvwConj, hI2, hI3, hqDiff⟩ := exists_generic_crossedProduct_data hUD
    let _ : Fintype G := Fintype.ofFinite G
    let C_tot : GenericMatrixCenter k n ι := ∏ g : G, (cConj g * sPoly g * ∏ h : G, δDiff g h)
    have hC_ne : C_tot ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦
      mul_ne_zero (mul_ne_zero (hcConj g) (hsPoly g))
        (Finset.prod_ne_zero_iff.mpr fun h _ ↦ hδDiff g h)
    obtain ⟨φ, φR, hφR, hφR_C⟩ := exists_specialization_ringHom_center_ne_zero F D hdeg hC_ne
    have hprod_ne (g : G) : φR (cConj g) * φR (sPoly g) * ∏ h : G, φR (δDiff g h) ≠ 0 := by
      have hmap : φR C_tot = ∏ g : G, (φR (cConj g) * φR (sPoly g) * ∏ h : G, φR (δDiff g h)) := by
        simp [C_tot, map_prod, map_mul]
      exact (Finset.prod_ne_zero_iff.mp (hmap ▸ hφR_C)) g (Finset.mem_univ g)
    have hcF_ne (g : G) : φR (cConj g) ≠ 0 :=
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (hprod_ne g)).1).1
    have hsF_ne (g : G) : φR (sPoly g) ≠ 0 :=
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (hprod_ne g)).1).2
    have hδF_ne (g h : G) : φR (δDiff g h) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (hprod_ne g)).2) h (Finset.mem_univ h)
    let R := GenericMatrixCenter k n ι; let B := GenericMatrixAlgebra k n ι
    have hφ_smul (r : R) (b : B) : φ (r • b) = φR r • φ b := by
      rw [Algebra.smul_def, φ.map_mul, show algebraMap R B r = r.1 from rfl, hφR r,
        ← Algebra.smul_def]
    have hφ_aeval (P : Polynomial R) :
        φ (Polynomial.aeval θ P) = Polynomial.aeval (φ θ) (P.map φR) := by
      induction P using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [Polynomial.aeval_add, φ.map_add, Polynomial.map_add, Polynomial.aeval_add, ih₁, ih₂]
      | monomial m r =>
        rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial,
          φ.map_mul, show algebraMap R B r = r.1 from rfl, hφR r, φ.map_pow]
    let θ' : D := φ θ; let K : Subalgebra F D := Algebra.adjoin F ({θ'} : Set D)
    have hθ'_mem : θ' ∈ K := Algebra.subset_adjoin (Set.mem_singleton θ')
    have hcommK : IsMulCommutative K :=
      Algebra.isMulCommutative_adjoin F (Set.pairwise_singleton _ _)
    have _ : IsMulCommutative K := hcommK; have _ : FiniteDimensional F K := inferInstance
    have hunitK (x : K) (hx : x ≠ 0) : IsUnit x := FiniteDimensional.isUnit F hx
    let _ : Field K := commSubalgebraField hcommK hunitK
    let γ (g : G) : F := φR (cConj g); let v' (g : G) : D := φ (vConj g)
    let w' (g : G) : D := φ (wConj g); let Ug (g : G) : Dˣ :=
      ⟨v' g, (γ g)⁻¹ • w' g,
        by rw [Algebra.mul_smul_comm]; change (γ g)⁻¹ • (φ (vConj g) * φ (wConj g)) = 1
           rw [← φ.map_mul, (hvwConj g).1, show algebraMap R B (cConj g) = (cConj g).1 from rfl,
             hφR, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ (hcF_ne g), one_smul],
        by rw [Algebra.smul_mul_assoc]; change (γ g)⁻¹ • (φ (wConj g) * φ (vConj g)) = 1
           rw [← φ.map_mul, (hvwConj g).2, show algebraMap R B (cConj g) = (cConj g).1 from rfl,
             hφR, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ (hcF_ne g), one_smul]⟩
    let conjAlg (g : G) : D →ₐ[F] D := unitConjAlgHom (Ug g)
    have hconj_formula (g : G) (x : D) : conjAlg g x = (γ g)⁻¹ • (v' g * x * w' g) :=
      Algebra.mul_smul_comm _ _ _
    have hconj_K_le (g : G) : Subalgebra.map (conjAlg g) K ≤ K := by
      rw [show K = Algebra.adjoin F ({θ'} : Set D) from rfl, AlgHom.map_adjoin]
      refine Algebra.adjoin_le ?_; rintro _ ⟨_, rfl, rfl⟩
      have hmap := congrArg φ (hI2 g)
      rw [hφ_smul, hφ_smul, hφ_aeval, φ.map_mul, φ.map_mul] at hmap
      have heq : conjAlg g θ' = (φR (sPoly g))⁻¹ • Polynomial.aeval θ' ((QPoly g).map φR) := by
        rw [hconj_formula]; have hmul := congrArg ((φR (sPoly g) * γ g)⁻¹ • ·) hmap
        have hc1 : (φR (sPoly g) * γ g)⁻¹ * φR (sPoly g) = (γ g)⁻¹ := by
          have := hsF_ne g; have := hcF_ne g; field_simp [γ]
        have hc2 : (φR (sPoly g) * γ g)⁻¹ * φR (cConj g) = (φR (sPoly g))⁻¹ := by
          have := hsF_ne g; have := hcF_ne g; change (φR (sPoly g) * φR (cConj g))⁻¹ * _ = _
          field_simp
        rwa [smul_smul, smul_smul, hc1, hc2] at hmul
      rw [heq]; refine K.smul_mem ?_ _
      change Polynomial.aeval θ' ((QPoly g).map φR) ∈ Algebra.adjoin F ({θ'} : Set D)
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨(QPoly g).map φR, rfl⟩
    let τHom (g : G) : K →ₐ[F] K :=
      { toFun := fun x ↦ ⟨conjAlg g x.1, hconj_K_le g ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (conjAlg g).map_one
        map_mul' := fun x y ↦ Subtype.ext ((conjAlg g).map_mul x.1 y.1)
        map_zero' := Subtype.ext (conjAlg g).map_zero
        map_add' := fun x y ↦ Subtype.ext ((conjAlg g).map_add x.1 y.1)
        commutes' := fun c ↦ Subtype.ext ((conjAlg g).commutes c) }
    let τEquiv (g : G) : K ≃ₐ[F] K := AlgEquiv.ofBijective (τHom g) (AlgHom.bijective (τHom g))
    have hK_top : Algebra.adjoin F ({(⟨θ', hθ'_mem⟩ : K)} : Set K) = ⊤ :=
      top_unique fun x _ ↦ by
        have hx : x.1 ∈ Algebra.adjoin F ({θ'} : Set D) := x.2
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hx ⊢
        obtain ⟨P, hP⟩ := hx; change Polynomial.aeval θ' P = x.1 at hP
        refine ⟨P, Subtype.ext ?_⟩
        change Subtype.val (Polynomial.aeval (⟨θ', hθ'_mem⟩ : K) P) = x.1
        exact (Polynomial.aeval_algHom_apply K.val ⟨θ', hθ'_mem⟩ P).symm.trans hP
    have hτ_mul (g₁ g₂ : G) : τEquiv (g₁ * g₂) = τEquiv g₁ * τEquiv g₂ := by
      have hθ_eq : (τEquiv (g₁ * g₂) ⟨θ', hθ'_mem⟩ : K) =
          ((τEquiv g₁ * τEquiv g₂) ⟨θ', hθ'_mem⟩ : K) := Subtype.ext <| by
        change conjAlg (g₁ * g₂) θ' = conjAlg g₁ (conjAlg g₂ θ')
        have hcs (c : F) (x : D) : conjAlg g₁ (c • x) = c • conjAlg g₁ x := by
          rw [Algebra.smul_def, map_mul (conjAlg g₁), (conjAlg g₁).commutes, ← Algebra.smul_def]
        rw [hconj_formula (g₁ * g₂), hconj_formula g₂, hcs, hconj_formula g₁, smul_smul]
        have hmap := congrArg φ (hI3 g₁ g₂)
        rw [hφ_smul, hφ_smul, map_mul φR] at hmap; simp only [φ.map_mul] at hmap
        have hmul := congrArg ((γ (g₁ * g₂) * (γ g₁ * γ g₂))⁻¹ • ·) hmap
        have hc1 : (γ (g₁ * g₂) * (γ g₁ * γ g₂))⁻¹ * φR (cConj (g₁ * g₂)) =
            (γ g₂)⁻¹ * (γ g₁)⁻¹ := by
          have := hcF_ne (g₁ * g₂); have := hcF_ne g₁; have := hcF_ne g₂
          dsimp only [γ]; field_simp
        have hc2 : (γ (g₁ * g₂) * (γ g₁ * γ g₂))⁻¹ * (φR (cConj g₁) * φR (cConj g₂)) =
            (γ (g₁ * g₂))⁻¹ := by
          have := hcF_ne (g₁ * g₂); have := hcF_ne g₁; have := hcF_ne g₂
          dsimp only [γ]; field_simp
        rw [smul_smul, smul_smul, hc1, hc2] at hmul; exact hmul.symm
      have hle_eq : (⊤ : Subalgebra F K) ≤
          AlgHom.equalizer (τEquiv (g₁ * g₂)).toAlgHom (τEquiv g₁ * τEquiv g₂).toAlgHom := by
        rw [← hK_top, Algebra.adjoin_le_iff]
        intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hθ_eq
      exact AlgEquiv.ext fun x ↦ hle_eq Algebra.mem_top
    let τ : G →* (K ≃ₐ[F] K) := MonoidHom.mk' τEquiv hτ_mul
    have hτ_inj : Function.Injective τ := fun g₁ g₂ hEq ↦ by
      by_contra hne
      have hθ_eq := congrArg (fun ρ : K ≃ₐ[F] K ↦ (ρ ⟨θ', hθ'_mem⟩ : D)) hEq
      change conjAlg g₁ θ' = conjAlg g₂ θ' at hθ_eq; rw [hconj_formula, hconj_formula] at hθ_eq
      have hsub0 : φ (cConj g₂ • (vConj g₁ * θ * wConj g₁) -
          cConj g₁ • (vConj g₂ * θ * wConj g₂)) = 0 := by
        rw [φ.map_sub, hφ_smul, hφ_smul, sub_eq_zero]; simp only [φ.map_mul]
        have hmul := congrArg ((γ g₁ * γ g₂) • ·) hθ_eq
        have hd1 : (γ g₁ * γ g₂) * (γ g₁)⁻¹ = φR (cConj g₂) := by
          have := hcF_ne g₁; dsimp only [γ]; field_simp
        have hd2 : (γ g₁ * γ g₂) * (γ g₂)⁻¹ = φR (cConj g₁) := by
          have := hcF_ne g₂; dsimp only [γ]; field_simp
        rwa [smul_smul, smul_smul, hd1, hd2] at hmul
      have hprod := congrArg φ (hqDiff g₁ g₂ hne)
      rw [φ.map_mul, hsub0, zero_mul, show algebraMap R B (δDiff g₁ g₂) = (δDiff g₁ g₂).1 from rfl,
        hφR] at hprod
      exact hδF_ne g₁ g₂ ((algebraMap F D).injective (hprod.symm.trans (map_zero _).symm))
    let H : Subgroup (K ≃ₐ[F] K) := τ.range
    let eGH : G ≃* H := MulEquiv.ofBijective τ.rangeRestrict
      ⟨fun a b hab ↦ hτ_inj (congrArg Subtype.val hab), τ.rangeRestrict_surjective⟩
    have _ : Finite H := Finite.of_equiv G eGH.toEquiv
    have hHcard : Nat.card H = n := (Nat.card_congr eGH.symm.toEquiv).trans hGcard
    let E : IntermediateField F K := IntermediateField.fixedField H
    have hfinEK : finrank E K = n := (IntermediateField.finrank_fixedField_eq_card H).trans hHcard
    have hmul_rank : finrank F E * n = finrank F K := by
      rw [← hfinEK, Module.finrank_mul_finrank F E K]
    have hle_deg : finrank F K ≤ n := hdeg ▸ TauCeti.Algebra.finrank_le_deg K.val
    have hfinFE_pos : 0 < finrank F E := Module.finrank_pos
    have hfinFE_one : finrank F E = 1 := by have hn_pos : 0 < n := NeZero.pos n; nlinarith
    have hfinFK : finrank F K = n := by rw [← hmul_rank, hfinFE_one, one_mul]
    have hE_bot : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp hfinFE_one
    have hgalFK : IsGalois F K :=
      isGalois_iff_isGalois_bot.mp (hE_bot ▸ IsGalois.of_fixed_field K H)
    have hAut_card : Nat.card (K ≃ₐ[F] K) = n := (IsGalois.card_aut_eq_finrank F K).trans hfinFK
    have _ : Finite (K ≃ₐ[F] K) :=
      Nat.finite_of_card_ne_zero (by rw [hAut_card]; exact NeZero.ne n)
    exact ⟨K, ⟨hcommK, hunitK,
      (isMaximalSubfield_iff_finrank_eq_deg.mpr ⟨hcommK, hfinFK.trans hdeg.symm⟩).2.2⟩, hgalFK,
      ⟨(MulEquiv.ofBijective τ ((Nat.bijective_iff_injective_and_card τ).mpr
        ⟨hτ_inj, hGcard.trans hAut_card.symm⟩)).symm⟩⟩

/-- **Amitsur's Specialization Theorem**: if `UniversalDivisionAlgebra k n ι` (`n ≥ 1`,
`Nontrivial ι`) is a `G`-crossed product over `UniversalCenter k n ι`, then every central division
algebra `D` of degree `n` whose center `F` embeds `k` (`Nonempty (k →+* F)`) is a `G`-crossed
product. -/
theorem isGCrossedProduct_of_universalDivisionAlgebra
    {k : Type*} [Field k] {n : ℕ} [NeZero n] {ι : Type*} [Nontrivial ι] {G : Type*} [Group G]
    (hUD : IsGCrossedProduct (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) G)
    (F : Type*) [Field F] (D : Type*) [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D] (hdeg : TauCeti.Algebra.deg F D = n)
    (hk : Nonempty (k →+* F)) : IsGCrossedProduct F D G :=
  let _ : Algebra k F := (Classical.choice hk).toAlgebra
  isGCrossedProduct_of_universalDivisionAlgebra_of_algebra hUD F D hdeg

/-- Specialization of `isGCrossedProduct_of_universalDivisionAlgebra_of_algebra` to `UD k n`. -/
theorem theorem1_ud_isGCrossedProduct_of_algebra
    {k : Type*} [Field k] {n : ℕ} [NeZero n] {G : Type*} [Group G]
    (hUD : IsGCrossedProduct (UDCenter k n) (UD k n) G)
    (F : Type*) [Field F] [Algebra k F] (D : Type*) [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D] (hdeg : TauCeti.Algebra.deg F D = n) :
    IsGCrossedProduct F D G :=
  isGCrossedProduct_of_universalDivisionAlgebra_of_algebra hUD F D hdeg

/-- If `UD k n` (`n ≥ 1`) is a `G`-crossed product over `UDCenter k n`, then every central division
algebra `D` of degree `n` whose center `F` embeds `k` (`Nonempty (k →+* F)`) is a `G`-crossed
product. -/
theorem theorem1_ud_isGCrossedProduct
    {k : Type*} [Field k] {n : ℕ} [NeZero n] {G : Type*} [Group G]
    (hUD : IsGCrossedProduct (UDCenter k n) (UD k n) G)
    (F : Type*) [Field F] (D : Type*) [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D] (hdeg : TauCeti.Algebra.deg F D = n)
    (hk : Nonempty (k →+* F)) : IsGCrossedProduct F D G :=
  isGCrossedProduct_of_universalDivisionAlgebra hUD F D hdeg hk

end Papers.arxiv_2408_12711
