module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Hou, Zhanpeng Cui, "Quasi-triangular,
   triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation",
   arXiv:2412.20028, https://arxiv.org/abs/2412.20028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_20028/README.md.
-/

public import Papers.arxiv_2412_20028.Foundations
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Invariant Bilinear Forms, Manin Triples, and Anti-Leibniz Bialgebras

This module formalizes Subsections 2.5 and 2.6 of Bo Hou and Zhanpeng Cui, *Quasi-triangular,
triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation*
(`arXiv:2412.20028`), under standard Lean axioms: invariant skew-symmetric bilinear forms,
coregular self-duality, standard Manin triples of anti-Leibniz algebras, anti-Leibniz coalgebras
and bialgebras, the three-way equivalence between matched pairs, standard Manin triples, and
anti-Leibniz bialgebras, and dual anti-Leibniz bialgebras.

## Main declarations

- `IsNondegenerateForm`, `IsSymmetricForm`, `IsSkewSymmetricForm`, `IsInvariantForm`,
  `IsAssocInvariantForm`, `bimoduleEquivOfForm`,
  `even_finrank_of_nondegenerate_skewSymmetric`,
  `coregular_isomorphic_and_even_finrank_iff_exists_form`.
- `maninForm`, `IsStandardManinTriple`, `eq_crossedBil_of_maninForm_invariant`,
  `exists_standardManinTriple_iff_isMatchedPair`.
- `evalLeft`, `evalRight`, `dualPair2`, `dualPair3`, `IsAntiLeibnizCoalgebra`,
  `AntiLeibnizCoalgebra`, `comulDualMul`, `CoalgDual`, `isAntiLeibnizCoalgebra_iff_dual`.
- `bialgExpr₁`, `bialgExpr₂`, `IsAntiLeibnizBialgebra`, `AntiLeibnizBialgebra`,
  `AntiLeibnizBialgebraHom`, `AntiLeibnizBialgebraEquiv`, `lambda21Comul`,
  `isAntiLeibnizBialgebra_lambda21Comul`, `isAntiLeibnizBialgebra_iff_isMatchedPair`,
  `antiLeibnizBialgebra_tfae`, `mulDualComul`, `isAntiLeibnizBialgebra_dual`,
  `lambda21_nontrivial_bialgebra_witness`, `coregular_even_finrank_nontrivial_witness`,
  `odd_dim_coregular_iso_counterexample`.

## Source correspondence

- `\label{lem:dual}`, `\label{pro:manin-mat}` (`antLeib.tex`,
  lines 528–608): `IsInvariantForm`, `bimoduleEquivOfForm`,
  `coregular_isomorphic_and_even_finrank_iff_exists_form`, `maninForm`, `IsStandardManinTriple`,
  `exists_standardManinTriple_iff_isMatchedPair`.
- `\label{def:bialg}`,
  `\label{cor:dualbia}` (`antLeib.tex`, lines 610–781): `IsAntiLeibnizCoalgebra`,
  `isAntiLeibnizCoalgebra_iff_dual`, `IsAntiLeibnizBialgebra`, `lambda21Comul`,
  `isAntiLeibnizBialgebra_lambda21Comul`, `isAntiLeibnizBialgebra_iff_isMatchedPair`,
  `antiLeibnizBialgebra_tfae`, `mulDualComul`, `isAntiLeibnizBialgebra_dual`.

## Formalization notes

- In `\label{lem:dual}` (`arXiv:2412.20028`, `antLeib.tex`, lines 542–565), sufficiency holds
  unconditionally (`bimoduleEquivOfForm`), whereas over a characteristic-zero field (`antLeib.tex`,
  line 231) necessity requires even dimension
  (`coregular_isomorphic_and_even_finrank_iff_exists_form`, witnessed nontrivially by
  `coregular_even_finrank_nontrivial_witness`), because an odd-dimensional annihilator summand
  admits a symmetric nondegenerate form intertwining zero actions while no odd-dimensional
  characteristic-zero vector space carries a nondegenerate skew-symmetric bilinear form
  (`odd_dim_coregular_iso_counterexample`).
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2412_20028

/-! ### Invariant bilinear forms, coregular self-duality, and standard Manin triples -/

/-- Left nondegeneracy $\forall v_1, (\forall v_2, \mathfrak{B}(v_1, v_2) = 0) \to v_1 = 0$. -/
def IsNondegenerateForm {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (B : V →ₗ[R] V →ₗ[R] R) : Prop := ∀ v₁ : V, (∀ v₂ : V, B v₁ v₂ = 0) → v₁ = 0
/-- Equational characterization of `IsNondegenerateForm`. -/
@[simp, grind =] theorem isNondegenerateForm_iff {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (B : V →ₗ[R] V →ₗ[R] R) :
    IsNondegenerateForm B ↔ ∀ v₁ : V, (∀ v₂ : V, B v₁ v₂ = 0) → v₁ = 0 := Iff.rfl

/-- Symmetry $\varpi(v_1, v_2) = \varpi(v_2, v_1)$ of a bilinear form. -/
def IsSymmetricForm {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (B : V →ₗ[R] V →ₗ[R] R) : Prop := ∀ x y : V, B x y = B y x
/-- Equational characterization of `IsSymmetricForm`. -/
@[simp, grind =] theorem isSymmetricForm_iff {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (B : V →ₗ[R] V →ₗ[R] R) :
    IsSymmetricForm B ↔ ∀ x y : V, B x y = B y x := Iff.rfl

/-- Associative invariance $B(c_1 c_2, c_3) = B(c_1, c_2 c_3)$ of a bilinear form. -/
def IsAssocInvariantForm {R C : Type*} [CommRing R] [NonUnitalNonAssocRing C] [Module R C]
    (B : C →ₗ[R] C →ₗ[R] R) : Prop := ∀ c₁ c₂ c₃ : C, B (c₁ * c₂) c₃ = B c₁ (c₂ * c₃)
/-- Equational characterization of `IsAssocInvariantForm`. -/
@[simp, grind =] theorem isAssocInvariantForm_iff {R C : Type*} [CommRing R]
    [NonUnitalNonAssocRing C] [Module R C] (B : C →ₗ[R] C →ₗ[R] R) :
    IsAssocInvariantForm B ↔ ∀ c₁ c₂ c₃ : C, B (c₁ * c₂) c₃ = B c₁ (c₂ * c₃) := Iff.rfl

/-- Skew-symmetry $\mathfrak{B}(v_1, v_2) = -\mathfrak{B}(v_2, v_1)$ of a bilinear form. -/
def IsSkewSymmetricForm {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (B : V →ₗ[R] V →ₗ[R] R) : Prop := ∀ v₁ v₂ : V, B v₁ v₂ = -B v₂ v₁
/-- Equational characterization of `IsSkewSymmetricForm`. -/
@[simp, grind =] theorem isSkewSymmetricForm_iff {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (B : V →ₗ[R] V →ₗ[R] R) :
    IsSkewSymmetricForm B ↔ ∀ v₁ v₂ : V, B v₁ v₂ = -B v₂ v₁ := Iff.rfl

/-- Invariance $\mathfrak{B}(a_1 a_2, a_3) = \mathfrak{B}(a_1, a_2 a_3 - a_3 a_2)$. -/
def IsInvariantForm {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (B : A →ₗ[R] A →ₗ[R] R) : Prop := ∀ a₁ a₂ a₃ : A, B (a₁ * a₂) a₃ = B a₁ (a₂ * a₃ - a₃ * a₂)
/-- Equational characterization of `IsInvariantForm`. -/
@[simp, grind =] theorem isInvariantForm_iff {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] (B : A →ₗ[R] A →ₗ[R] R) :
    IsInvariantForm B ↔ ∀ a₁ a₂ a₃ : A, B (a₁ * a₂) a₃ = B a₁ (a₂ * a₃ - a₃ * a₂) := Iff.rfl

/-- Skew-symmetric invariance yields $\mathfrak{B}(a_1 a_2, a_3) = -\mathfrak{B}(a_1 a_3, a_2)$. -/
theorem IsInvariantForm.mul_right_neg {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] {B : A →ₗ[R] A →ₗ[R] R} (hskew : IsSkewSymmetricForm B)
    (hinv : IsInvariantForm B) (a₁ a₂ a₃ : A) : B (a₁ * a₂) a₃ = -B (a₁ * a₃) a₂ := by
  have h1 : B (a₂ * a₁) a₃ = B (a₃ * a₁) a₂ - B (a₁ * a₃) a₂ := by
    rw [hinv a₂ a₁ a₃, map_sub, hskew a₂ (a₁ * a₃), hskew a₂ (a₃ * a₁)]; ring
  have h2 : B (a₃ * a₁) a₂ = B (a₂ * a₁) a₃ - B (a₁ * a₂) a₃ := by
    rw [hinv a₃ a₁ a₂, map_sub, hskew a₃ (a₁ * a₂), hskew a₃ (a₂ * a₁)]; ring
  linear_combination h1 + h2

/-- Skew-symmetric invariance yields $\mathfrak{B}(a_1 a_2, a_3) = \mathfrak{B}(a_2, a_1 a_3)$. -/
theorem IsInvariantForm.mul_swap_left {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] {B : A →ₗ[R] A →ₗ[R] R} (hskew : IsSkewSymmetricForm B)
    (hinv : IsInvariantForm B) (a₁ a₂ a₃ : A) : B (a₁ * a₂) a₃ = B a₂ (a₁ * a₃) := by
  rw [hinv.mul_right_neg hskew a₁ a₂ a₃, hskew a₂ (a₁ * a₃)]

/-- Any nondegenerate skew-symmetric invariant bilinear form on a finite-dimensional anti-Leibniz
algebra induces
$(A, \mathbf{l}_A, \mathbf{r}_A) \simeq (A^*, \mathbf{l}_A^*, \mathbf{l}_A^* - \mathbf{r}_A^*)$. -/
noncomputable def bimoduleEquivOfForm {k A : Type*} [Field k] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra k A] [FiniteDimensional k A] (B : A →ₗ[k] A →ₗ[k] k)
    (hnd : IsNondegenerateForm B) (hskew : IsSkewSymmetricForm B) (hinv : IsInvariantForm B) :
    BimoduleEquiv k A (leftMul k A) (rightMul k A) (coregLeft k A) (coregRight k A) where
  toLinearEquiv := LinearEquiv.ofBijective B <| by
    have hinj : Function.Injective B :=
      LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx ↦ hnd x (LinearMap.congr_fun hx))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩
  map_left' a₁ a₂ := LinearMap.ext fun a₃ ↦ hinv.mul_swap_left hskew a₁ a₂ a₃
  map_right' a₁ a₂ := LinearMap.ext fun a₃ ↦ by
    simp only [rightMul_apply, coregRight_apply]; exact hinv a₂ a₁ a₃

/-- Every finite-dimensional vector space over a characteristic-zero field admitting a
nondegenerate skew-symmetric bilinear form has even dimension. -/
theorem even_finrank_of_nondegenerate_skewSymmetric {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {B : V →ₗ[k] V →ₗ[k] k}
    (hnd : IsNondegenerateForm B) (hskew : IsSkewSymmetricForm B) :
    Even (Module.finrank k V) := by
  rw [← Nat.not_odd_iff_even]; intro hodd
  let b := Module.finBasis k V
  let M : Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k :=
    Matrix.of fun i j ↦ B (b i) (b j)
  have hMt : Matrix.transpose M = -M := Matrix.ext fun i j ↦ hskew (b j) (b i)
  have hdet : M.det = 0 := by
    have h1 : M.det = (-M).det := by rw [← Matrix.det_transpose, hMt]
    rw [Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow] at h1
    have h2 : (2 : k) * M.det = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  obtain ⟨v, hv0, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  let x : V := ∑ i, v i • b i
  have hx0 : x = 0 := hnd x fun y ↦ by
    have hbi : ∀ j, B x (b j) = 0 := fun j ↦ by
      have hj := congrFun hvM j
      simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at hj
      simpa [x, map_sum, LinearMap.sum_apply, smul_eq_mul] using hj
    rw [← b.sum_repr y, map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hbi j]
  exact hv0 (funext (Fintype.linearIndependent_iff.mp b.linearIndependent v hx0))

private theorem exists_nondegenerate_skewSymmetric_of_even_finrank {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (heven : Even (Module.finrank k V)) :
    ∃ ω : V →ₗ[k] V →ₗ[k] k, IsNondegenerateForm ω ∧ IsSkewSymmetricForm ω := by
  rcases heven with ⟨m, hm⟩
  let b : Module.Basis (Fin m ⊕ Fin m) k V := (Module.finBasis k V).reindex
    ((finCongr hm).trans (Fintype.equivFinOfCardEq (by simp)).symm)
  let ω₀ : ((Fin m ⊕ Fin m) →₀ k) →ₗ[k] ((Fin m ⊕ Fin m) →₀ k) →ₗ[k] k :=
    LinearMap.mk₂ k
      (fun f g ↦ ∑ i : Fin m, (f (.inl i) * g (.inr i) - f (.inr i) * g (.inl i)))
      (fun _ _ _ ↦ by
        simp only [Finsupp.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ _ ↦ by
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ _ ↦ by
        simp only [Finsupp.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ _ ↦ by
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  refine ⟨ω₀.compl₁₂ b.repr.toLinearMap b.repr.toLinearMap, fun x hx ↦ b.repr.injective ?_,
    fun x y ↦ ?_⟩
  · ext s; cases s with
    | inl i =>
      have h := hx (b (.inr i))
      simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, b.repr_self, ω₀,
        LinearMap.mk₂_apply, Finsupp.single_apply] at h
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h
      simpa using h
    | inr i =>
      have h := hx (b (.inl i))
      simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, b.repr_self, ω₀,
        LinearMap.mk₂_apply, Finsupp.single_apply] at h
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h
      simp only [ite_true, mul_one, reduceCtorEq, ite_false, mul_zero, zero_sub, neg_eq_zero] at h
      simpa using h
  · simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, ω₀, LinearMap.mk₂_apply,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem coregularEquiv_mul_skew {R A : Type*} [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A]
    (φ : BimoduleEquiv R A (leftMul R A) (rightMul R A) (coregLeft R A) (coregRight R A))
    (a₁ a₂ a₃ : A) : φ (a₁ * a₂) a₃ + φ a₃ (a₁ * a₂) = 0 := by
  have hL : ∀ x y z : A, φ (x * y) z = φ y (x * z) := fun x y z ↦
    LinearMap.congr_fun (φ.map_left x y) z
  have hR : ∀ x y z : A, φ (y * x) z = φ y (x * z) - φ y (z * x) := fun x y z ↦ by
    simpa [coregRight_apply, map_sub] using LinearMap.congr_fun (φ.map_right x y) z
  have g1 : φ (a₁ * a₂) a₃ = φ (a₂ * a₁) a₃ - φ (a₃ * a₁) a₂ := by
    have := hR a₂ a₁ a₃; rw [← hL a₂ a₁ a₃, ← hL a₃ a₁ a₂] at this; exact this
  have g2 : φ (a₁ * a₃) a₂ = φ (a₃ * a₁) a₂ - φ (a₂ * a₁) a₃ := by
    have := hR a₃ a₁ a₂; rw [← hL a₃ a₁ a₂, ← hL a₂ a₁ a₃] at this; exact this
  rw [← hL a₁ a₃ a₂]; linear_combination g1 + g2

/-- Sharp repaired characterization of coregular self-duality over a characteristic-zero field:
$(A, \mathbf{l}_A, \mathbf{r}_A) \simeq (A^*, \mathbf{l}_A^*, \mathbf{l}_A^* - \mathbf{r}_A^*)$
with $\dim_k A$ even iff $A$ carries a nondegenerate skew-symmetric invariant bilinear form. -/
theorem coregular_isomorphic_and_even_finrank_iff_exists_form {k A : Type*} [Field k] [CharZero k]
    [AntiLeibnizRing A] [AntiLeibnizAlgebra k A] [FiniteDimensional k A] :
    (Nonempty (BimoduleEquiv k A (leftMul k A) (rightMul k A) (coregLeft k A) (coregRight k A)) ∧
      Even (Module.finrank k A)) ↔
      ∃ B : A →ₗ[k] A →ₗ[k] k,
        IsNondegenerateForm B ∧ IsSkewSymmetricForm B ∧ IsInvariantForm B := by
  refine ⟨fun ⟨⟨φ⟩, heven⟩ ↦ ?_, fun ⟨B, hnd, hskew, hinv⟩ ↦
    ⟨⟨bimoduleEquivOfForm B hnd hskew hinv⟩,
      even_finrank_of_nondegenerate_skewSymmetric hnd hskew⟩⟩
  let B₀ : A →ₗ[k] A →ₗ[k] k := φ.toLinearEquiv.toLinearMap
  let Bskew : A →ₗ[k] A →ₗ[k] k := (2 : k)⁻¹ • (B₀ - B₀.flip)
  let Bsym : A →ₗ[k] A →ₗ[k] k := (2 : k)⁻¹ • (B₀ + B₀.flip)
  have hskew0 : IsSkewSymmetricForm Bskew := fun x y ↦ by
    simp only [Bskew, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.flip_apply, smul_eq_mul]
    ring
  let M : Submodule k A := Submodule.span k (Set.image2 (· * ·) Set.univ Set.univ)
  have hBsym_left : ∀ m ∈ M, ∀ z : A, Bsym m z = 0 := fun m hm ↦
    Submodule.span_induction (p := fun m _ ↦ ∀ z, Bsym m z = 0)
      (by rintro _ ⟨a₁, -, a₂, -, rfl⟩ z
          change (2 : k)⁻¹ * (φ (a₁ * a₂) z + φ z (a₁ * a₂)) = 0
          rw [coregularEquiv_mul_skew φ a₁ a₂ z, mul_zero])
      (fun _ ↦ by simp) (fun _ _ _ _ hx hy z ↦ by simp [hx z, hy z])
      (fun _ _ _ hx z ↦ by simp [hx z]) hm
  have hBsym_right : ∀ z : A, ∀ m ∈ M, Bsym z m = 0 := fun z m hm ↦ by
    have : Bsym z m = Bsym m z := by
      simp only [Bsym, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply, add_comm]
    rw [this]; exact hBsym_left m hm z
  have hmul_mem : ∀ x y : A, x * y ∈ M := fun x y ↦
    Submodule.subset_span ⟨x, trivial, y, trivial, rfl⟩
  have hdecomp : ∀ x y : A, B₀ x y = Bskew x y + Bsym x y := fun x y ↦ by
    simp only [Bskew, Bsym, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.flip_apply, smul_eq_mul]
    field_simp [two_ne_zero]; ring
  have hinv0 : IsInvariantForm Bskew := fun a₁ a₂ a₃ ↦ by
    have hB0 : B₀ (a₁ * a₂) a₃ = B₀ a₁ (a₂ * a₃ - a₃ * a₂) := by
      change φ (a₁ * a₂) a₃ = φ a₁ (a₂ * a₃ - a₃ * a₂)
      simpa [coregRight_apply] using LinearMap.congr_fun (φ.map_right a₂ a₁) a₃
    rw [hdecomp (a₁ * a₂) a₃, hdecomp a₁ (a₂ * a₃ - a₃ * a₂),
      hBsym_left _ (hmul_mem a₁ a₂) a₃,
      hBsym_right a₁ _ (Submodule.sub_mem M (hmul_mem a₂ a₃) (hmul_mem a₃ a₂)),
      add_zero, add_zero] at hB0
    exact hB0
  let K : Submodule k A := LinearMap.ker Bskew
  have hMK : Disjoint M K := Submodule.disjoint_def.mpr fun x hxM hxK ↦
    φ.toLinearEquiv.injective <| LinearMap.ext fun y ↦ by
      simpa [B₀, LinearMap.congr_fun hxK y, hBsym_left x hxM y] using hdecomp x y
  have hK_right : ∀ x : A, K ≤ LinearMap.ker (Bskew x) := fun x y hy ↦ by
    change Bskew x y = 0
    have hy0 : Bskew y x = 0 := LinearMap.congr_fun hy x
    rw [hskew0 x y, hy0, neg_zero]
  let Bbar1 : A →ₗ[k] (A ⧸ K) →ₗ[k] k :=
    { toFun := fun x ↦ K.liftQ (Bskew x) (hK_right x)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on K q fun z ↦ by simp
      map_smul' := fun c x ↦ LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on K q fun z ↦ by simp }
  let Bbar : (A ⧸ K) →ₗ[k] (A ⧸ K) →ₗ[k] k := K.liftQ Bbar1 fun x hx ↦
    LinearMap.ext fun q ↦ Submodule.Quotient.induction_on K q fun z ↦ by
      change Bskew x z = 0; exact LinearMap.congr_fun hx z
  have hevenQ : Even (Module.finrank k (A ⧸ K)) :=
    even_finrank_of_nondegenerate_skewSymmetric (B := Bbar)
      (by intro q; refine Submodule.Quotient.induction_on K q fun x hq ↦
            (Submodule.Quotient.mk_eq_zero K).mpr
              (LinearMap.ext fun y ↦ hq (Submodule.Quotient.mk y)))
      (by intro q₁ q₂; refine Submodule.Quotient.induction_on K q₁ fun x ↦ ?_
          refine Submodule.Quotient.induction_on K q₂ fun y ↦ hskew0 x y)
  have hevenK : Even (Module.finrank k K) := by
    have hsum := Submodule.finrank_quotient_add_finrank K
    rcases heven with ⟨n₁, hn₁⟩; rcases hevenQ with ⟨n₂, hn₂⟩; exact ⟨n₁ - n₂, by omega⟩
  obtain ⟨ωK, hωnd, hωskew⟩ := exists_nondegenerate_skewSymmetric_of_even_finrank (V := K) hevenK
  obtain ⟨C, hC⟩ := exists_isCompl (K.map M.mkQ)
  let U : Submodule k A := C.comap M.mkQ
  have hMU : M ≤ U := fun m hm ↦ by
    change M.mkQ m ∈ C; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr hm]
    exact C.zero_mem
  have hUK : IsCompl U K := ⟨Submodule.disjoint_def.mpr fun x hxU hxK ↦ by
      have hq : M.mkQ x ∈ K.map M.mkQ ⊓ C := ⟨Submodule.mem_map_of_mem hxK, hxU⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hq
      exact Submodule.disjoint_def.mp hMK x hq hxK,
    codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ by
      have htop : M.mkQ x ∈ K.map M.mkQ ⊔ C := by rw [hC.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨_, ⟨y, hy, rfl⟩, c, hc, hyc⟩
      have hxy : x - y ∈ U := by
        change M.mkQ (x - y) ∈ C; rw [map_sub, ← hyc, add_sub_cancel_left]; exact hc
      simpa using Submodule.add_mem_sup hxy hy⟩
  let πK : A →ₗ[k] K := K.projectionOnto U hUK.symm
  have hπM : ∀ m ∈ M, πK m = 0 := fun m hm ↦
    Submodule.projectionOnto_apply_right hUK.symm ⟨m, hMU hm⟩
  refine ⟨Bskew + ωK.compl₁₂ πK πK, fun x hx ↦ ?_, fun x y ↦ ?_, fun a₁ a₂ a₃ ↦ ?_⟩
  · have hπx : πK x = 0 := hωnd (πK x) fun y ↦ by
      have hy := hx y.1
      have hy0 : Bskew y.1 x = 0 := LinearMap.congr_fun y.2 x
      have h0 : Bskew x y.1 = 0 := by rw [hskew0 x y.1, hy0, neg_zero]
      have hπy : πK y.1 = y := Submodule.projectionOnto_apply_left hUK.symm y
      simpa [h0, hπy] using hy
    have hxK : x ∈ K := LinearMap.ext fun y ↦ by simpa [hπx] using hx y
    exact congrArg Subtype.val
      ((Submodule.projectionOnto_apply_left hUK.symm ⟨x, hxK⟩).symm.trans hπx)
  · simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, hskew0 x y, hωskew (πK x) (πK y)]
    ring
  · simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, hinv0 a₁ a₂ a₃,
      hπM _ (hmul_mem a₁ a₂),
      hπM _ (Submodule.sub_mem M (hmul_mem a₂ a₃) (hmul_mem a₃ a₂)), map_zero,
      LinearMap.zero_apply, add_zero]

section ManinTriple
variable {R A : Type*} [CommRing R] [AntiLeibnizRing A] [AntiLeibnizAlgebra R A]
  (mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)

/-- Canonical skew-symmetric bilinear form
$\mathfrak{B}_d((a_1, \xi_1), (a_2, \xi_2)) = \langle \xi_1, a_2 \rangle -
\langle \xi_2, a_1 \rangle$ on $A \oplus A^*$. -/
def maninForm : (A × DualSpaceAlg mulDual) →ₗ[R] (A × DualSpaceAlg mulDual) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ x.2 y.1 - y.2 x.1)
    (fun _ _ _ ↦ by dsimp; simp only [map_add]; ring)
    (fun _ _ _ ↦ by dsimp; simp only [map_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by dsimp; simp only [map_add]; ring)
    (fun _ _ _ ↦ by dsimp; simp only [map_smul, smul_eq_mul]; ring)

/-- Evaluation of `maninForm`. -/
@[simp, grind =] theorem maninForm_apply (x y : A × DualSpaceAlg mulDual) :
    maninForm mulDual x y = x.2 y.1 - y.2 x.1 := rfl

/-- `maninForm` is skew-symmetric. -/
theorem isSkewSymmetricForm_maninForm : IsSkewSymmetricForm (maninForm mulDual) :=
  fun x y ↦ by simp [maninForm_apply]

/-- When $A$ is reflexive over $R$, `maninForm` is nondegenerate. -/
theorem isNondegenerateForm_maninForm [Module.IsReflexive R A] :
    IsNondegenerateForm (maninForm mulDual) := by
  rintro ⟨a, ξ⟩ h
  have hξ : ξ = 0 := DualSpaceAlg.ext fun a₂ ↦ by simpa using h (a₂, 0)
  have ha : a = 0 := eq_of_forall_dualSpace_eq mulDual fun η ↦ by
    have := h (0, η); simp only [maninForm_apply, map_zero, zero_sub, neg_eq_zero] at this
    rw [map_zero]; exact this
  exact Prod.ext ha hξ

/-- Predicate that a bilinear multiplication $\ast$ on $A \oplus A^*$ makes
$((A \oplus A^*, \mathfrak{B}_d), A, A^*)$ a standard Manin triple of anti-Leibniz algebras. -/
def IsStandardManinTriple
    (ast : (A × DualSpaceAlg mulDual) →ₗ[R] (A × DualSpaceAlg mulDual) →ₗ[R]
      (A × DualSpaceAlg mulDual)) : Prop :=
  IsAntiLeibnizMul ast ∧
    (∀ a₁ a₂ : A, ast (a₁, 0) (a₂, 0) = (a₁ * a₂, 0)) ∧
    (∀ ξ₁ ξ₂ : DualSpaceAlg mulDual, ast (0, ξ₁) (0, ξ₂) = (0, ξ₁ * ξ₂)) ∧
    (∀ x y z : A × DualSpaceAlg mulDual,
      maninForm mulDual (ast x y) z = maninForm mulDual x (ast y z - ast z y))

/-- Uniqueness of the standard Manin triple multiplication on $A \oplus A^*$. -/
theorem eq_crossedBil_of_maninForm_invariant [Module.IsReflexive R A]
    {ast : (A × DualSpaceAlg mulDual) →ₗ[R] (A × DualSpaceAlg mulDual) →ₗ[R]
      (A × DualSpaceAlg mulDual)}
    (hA : ∀ a₁ a₂ : A, ast (a₁, 0) (a₂, 0) = (a₁ * a₂, 0))
    (hDual : ∀ ξ₁ ξ₂ : DualSpaceAlg mulDual, ast (0, ξ₁) (0, ξ₂) = (0, ξ₁ * ξ₂))
    (hinv : ∀ x y z, maninForm mulDual (ast x y) z = maninForm mulDual x (ast y z - ast z y)) :
    ast = crossedBil (coregLeftDual mulDual) (coregRightDual mulDual)
      (coadjLeft mulDual) (coadjLeft mulDual - coadjRight mulDual) := by
  have hswap : ∀ x y z, maninForm mulDual (ast x y) z = maninForm mulDual y (ast x z) :=
    fun x y z ↦ IsInvariantForm.mul_swap_left (A := BilAlg ast)
      (isSkewSymmetricForm_maninForm mulDual) hinv x y z
  have h10_01 : ∀ (a : A) (ξ : DualSpaceAlg mulDual),
      ast (a, 0) (0, ξ) = ((coadjLeft mulDual - coadjRight mulDual) ξ a,
        coregLeftDual mulDual a ξ) := fun a ξ ↦
    sub_eq_zero.mp <| isNondegenerateForm_maninForm mulDual _ fun ⟨a₃, ξ₃⟩ ↦ by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      have split : ((a₃, ξ₃) : A × DualSpaceAlg mulDual) = (a₃, 0) + (0, ξ₃) := by ext <;> simp
      conv_lhs => rw [split]
      rw [map_add, hswap (a, 0) (0, ξ) (a₃, 0), hA a a₃, hinv (a, 0) (0, ξ) (0, ξ₃),
        hDual ξ ξ₃, hDual ξ₃ ξ]
      simp only [maninForm_apply, LinearMap.sub_apply, map_zero, sub_zero, zero_sub,
        coregLeftDual_apply, map_sub, dual_coadjLeft_apply, dual_coadjRight_apply]
      ring
  have h01_10 : ∀ (ξ : DualSpaceAlg mulDual) (a : A),
      ast (0, ξ) (a, 0) = (coadjLeft mulDual ξ a, coregRightDual mulDual a ξ) := fun ξ a ↦
    sub_eq_zero.mp <| isNondegenerateForm_maninForm mulDual _ fun ⟨a₃, ξ₃⟩ ↦ by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      have split : ((a₃, ξ₃) : A × DualSpaceAlg mulDual) = (a₃, 0) + (0, ξ₃) := by ext <;> simp
      conv_lhs => rw [split]
      rw [map_add, hinv (0, ξ) (a, 0) (a₃, 0), hA a a₃, hA a₃ a, hswap (0, ξ) (a, 0) (0, ξ₃),
        hDual ξ ξ₃]
      simp only [maninForm_apply, map_sub, map_zero, sub_zero, zero_sub, coregRightDual_apply,
        dual_coadjLeft_apply]
      ring
  refine LinearMap.ext fun ⟨a₁, ξ₁⟩ ↦ LinearMap.ext fun ⟨a₂, ξ₂⟩ ↦ ?_
  have hx : ((a₁, ξ₁) : A × DualSpaceAlg mulDual) = (a₁, 0) + (0, ξ₁) := by ext <;> simp
  have hy : ((a₂, ξ₂) : A × DualSpaceAlg mulDual) = (a₂, 0) + (0, ξ₂) := by ext <;> simp
  conv_lhs => rw [hx, hy]
  simp only [map_add, LinearMap.add_apply, hA, hDual, h10_01, h01_10, crossedBil_apply]
  ext <;> dsimp <;> abel

/-- Equivalence between standard Manin triples of anti-Leibniz algebras and matched pairs
$(A, A^*, \mathbf{l}_A^*, \mathbf{l}_A^* - \mathbf{r}_A^*,
\mathbf{l}_{A^*}^*, \mathbf{l}_{A^*}^* - \mathbf{r}_{A^*}^*)$. -/
theorem exists_standardManinTriple_iff_isMatchedPair [Module.IsReflexive R A]
    [IsAntiLeibnizMul mulDual] :
    (∃ ast, IsStandardManinTriple mulDual ast) ↔
      IsMatchedPair R A (DualSpaceAlg mulDual) (coregLeftDual mulDual) (coregRightDual mulDual)
        (coadjLeft mulDual) (coadjLeft mulDual - coadjRight mulDual) := by
  let mC := crossedBil (coregLeftDual mulDual) (coregRightDual mulDual)
    (coadjLeft mulDual) (coadjLeft mulDual - coadjRight mulDual)
  rw [← isAntiLeibniz_crossedProd_iff, BilAlg.isAntiLeibniz_iff_mul]
  refine ⟨fun ⟨ast, hast, hA, hD, hinv⟩ ↦ ?_, fun hanti ↦ ⟨mC, hanti, ?_, ?_, ?_⟩⟩
  · rwa [← eq_crossedBil_of_maninForm_invariant mulDual hA hD hinv]
  · intro a₁ a₂; simp [mC]
  · intro ξ₁ ξ₂; simp [mC]
  · intro x y z
    simp only [mC, crossedBil_apply, maninForm_apply, map_add, map_sub,
      LinearMap.sub_apply, DualSpaceAlg.add_apply, coregLeftDual_apply, coregRightDual_apply,
      dual_coadjLeft_apply, dual_coadjRight_apply]
    ring
end ManinTriple

/-! ### Anti-Leibniz coalgebras, bialgebras, three-way equivalence, and dual bialgebras -/

section TensorPairing
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Left tensor contraction $(\xi \otimes \mathrm{id}) : M \otimes_R N \to_R N$. -/
def evalLeft (ξ : Module.Dual R M) : M ⊗[R] N →ₗ[R] N :=
  (TensorProduct.lid R N).toLinearMap ∘ₗ ξ.rTensor N
/-- Right tensor contraction $(\mathrm{id} \otimes \eta) : M \otimes_R N \to_R M$. -/
def evalRight (η : Module.Dual R N) : M ⊗[R] N →ₗ[R] M :=
  (TensorProduct.rid R M).toLinearMap ∘ₗ η.lTensor M
/-- Two-fold dual pairing $\langle \xi \otimes \eta, - \rangle : M \otimes_R N \to_R R$. -/
def dualPair2 (ξ : Module.Dual R M) (η : Module.Dual R N) : M ⊗[R] N →ₗ[R] R :=
  TensorProduct.dualDistrib R M N (ξ ⊗ₜ[R] η)
/-- Three-fold dual pairing on $(M \otimes_R M) \otimes_R M$. -/
def dualPair3 (ξ₁ ξ₂ ξ₃ : Module.Dual R M) : (M ⊗[R] M) ⊗[R] M →ₗ[R] R :=
  dualPair2 ξ₁ ξ₂ ∘ₗ evalRight ξ₃

/-- Evaluation of `evalLeft` on pure tensors. -/
@[simp, grind =] theorem evalLeft_tmul (ξ : Module.Dual R M) (m : M) (n : N) :
    evalLeft ξ (m ⊗ₜ[R] n) = ξ m • n := by simp [evalLeft]
/-- Evaluation of `evalRight` on pure tensors. -/
@[simp, grind =] theorem evalRight_tmul (η : Module.Dual R N) (m : M) (n : N) :
    evalRight η (m ⊗ₜ[R] n) = η n • m := by simp [evalRight]
/-- Evaluation of `dualPair2` on pure tensors. -/
@[simp, grind =] theorem dualPair2_tmul (ξ : Module.Dual R M) (η : Module.Dual R N) (m : M)
    (n : N) : dualPair2 ξ η (m ⊗ₜ[R] n) = ξ m * η n := by simp [dualPair2]
/-- Evaluation of `dualPair3` on pure tensors. -/
@[simp, grind =] theorem dualPair3_tmul (ξ₁ ξ₂ ξ₃ : Module.Dual R M) (x y z : M) :
    dualPair3 ξ₁ ξ₂ ξ₃ ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = ξ₁ x * ξ₂ y * ξ₃ z := by
  simp [dualPair3, map_smul, smul_eq_mul, mul_comm]
private theorem dual_evalLeft (ξ : Module.Dual R M) (η : Module.Dual R N) (t : M ⊗[R] N) :
    η (evalLeft ξ t) = dualPair2 ξ η t :=
  TensorProduct.inductionOn t (fun m n ↦ by simp) fun x y hx hy ↦ by simp only [map_add, hx, hy]
private theorem dual_evalRight (ξ : Module.Dual R M) (η : Module.Dual R N) (t : M ⊗[R] N) :
    ξ (evalRight η t) = dualPair2 ξ η t :=
  TensorProduct.inductionOn t (fun m n ↦ by simp [mul_comm]) fun x y hx hy ↦ by
    simp only [map_add, hx, hy]

private theorem eq_zero_of_forall_evalRight {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] {t : U ⊗[k] V} (h : ∀ η : Module.Dual k V, evalRight η t = 0) :
    t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective ?_
  ext i; simpa [TensorProduct.equivFinsuppOfBasisRight_apply, evalRight] using h (b.coord i)

private theorem eq_zero_of_dualPair2_eq_zero {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] {t : U ⊗[k] V}
    (h : ∀ (ξ : Module.Dual k U) (η : Module.Dual k V), dualPair2 ξ η t = 0) : t = 0 :=
  eq_zero_of_forall_evalRight fun η ↦ (Module.forall_dual_apply_eq_zero_iff k _).mp fun ξ ↦ by
    rw [dual_evalRight]; exact h ξ η

private theorem eq_zero_of_dualPair3_eq_zero {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {t : (V ⊗[k] V) ⊗[k] V} (h : ∀ ξ₁ ξ₂ ξ₃ : Module.Dual k V, dualPair3 ξ₁ ξ₂ ξ₃ t = 0) :
    t = 0 :=
  eq_zero_of_forall_evalRight fun ξ₃ ↦ eq_zero_of_dualPair2_eq_zero fun ξ₁ ξ₂ ↦ h ξ₁ ξ₂ ξ₃
end TensorPairing

/-- Predicate that $(A, \Delta)$ is an anti-Leibniz coalgebra:
$(\Delta \otimes \mathrm{id} + \alpha^{-1}(\mathrm{id} \otimes \Delta) +
(\tau \otimes \mathrm{id})\alpha^{-1}(\mathrm{id} \otimes \Delta))\Delta = 0$. -/
def IsAntiLeibnizCoalgebra {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  ∀ a : A, Δ.rTensor A (Δ a) + (TensorProduct.assoc R A A A).symm (Δ.lTensor A (Δ a)) +
    (TensorProduct.comm R A A).rTensor A
      ((TensorProduct.assoc R A A A).symm (Δ.lTensor A (Δ a))) = 0

/-- Bundled anti-Leibniz coalgebra structure on an $R$-module $A$. -/
class AntiLeibnizCoalgebra (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] where
  /-- Comultiplication $\Delta : A \to_R A \otimes_R A$. -/
  comul : A →ₗ[R] A ⊗[R] A
  /-- Anti-Leibniz coidentity on `comul`. -/
  coalg_anti_leibniz : IsAntiLeibnizCoalgebra comul

/-- Dual bilinear multiplication $\Delta^* : A^* \to_R A^* \to_R A^*$,
$\langle \Delta^*(\xi_1, \xi_2), a \rangle = \langle \xi_1 \otimes \xi_2, \Delta(a) \rangle$. -/
def comulDualMul {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (Δ : A →ₗ[R] A ⊗[R] A) : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A :=
  TensorProduct.curry ((Module.Dual.transpose Δ).comp (TensorProduct.dualDistrib R A A))

/-- Evaluation of `comulDualMul` against an element of $A$. -/
@[simp, grind =] theorem comulDualMul_apply {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (Δ : A →ₗ[R] A ⊗[R] A) (ξ₁ ξ₂ : Module.Dual R A) (a : A) :
    comulDualMul Δ ξ₁ ξ₂ a = dualPair2 ξ₁ ξ₂ (Δ a) := rfl

/-- Dual algebra $(A^*, \Delta^*)$ associated to a linear map $\Delta : A \to_R A \otimes_R A$. -/
abbrev CoalgDual {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (Δ : A →ₗ[R] A ⊗[R] A) : Type _ := DualSpaceAlg (comulDualMul Δ)

private theorem dualPair3_coalg_lhs {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (Δ : A →ₗ[R] A ⊗[R] A) (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (t : A ⊗[R] A) :
    dualPair3 ξ₁ ξ₂ ξ₃ (Δ.rTensor A t + (TensorProduct.assoc R A A A).symm (Δ.lTensor A t) +
      (TensorProduct.comm R A A).rTensor A ((TensorProduct.assoc R A A A).symm (Δ.lTensor A t))) =
      dualPair2 (comulDualMul Δ ξ₁ ξ₂) ξ₃ t + dualPair2 ξ₁ (comulDualMul Δ ξ₂ ξ₃) t +
        dualPair2 ξ₂ (comulDualMul Δ ξ₁ ξ₃) t := by
  refine TensorProduct.inductionOn t (fun u v ↦ ?_) fun x y hx hy ↦ by
    simp only [map_add] at hx hy ⊢; linear_combination hx + hy
  simp only [map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, dualPair2_tmul,
    comulDualMul_apply]
  have h1 : ∀ tw : A ⊗[R] A, dualPair3 ξ₁ ξ₂ ξ₃ (tw ⊗ₜ[R] v) = dualPair2 ξ₁ ξ₂ tw * ξ₃ v :=
    fun tw ↦ TensorProduct.inductionOn tw (fun _ _ ↦ by simp [mul_assoc]) fun _ _ hx hy ↦ by
      simp only [TensorProduct.add_tmul, map_add, add_mul]; linear_combination hx + hy
  have h2 : ∀ (ξa ξb : Module.Dual R A) (tw : A ⊗[R] A),
      dualPair3 ξa ξb ξ₃ ((TensorProduct.assoc R A A A).symm (u ⊗ₜ[R] tw)) =
        ξa u * dualPair2 ξb ξ₃ tw :=
    fun ξa ξb tw ↦ TensorProduct.inductionOn tw (fun _ _ ↦ by simp [mul_assoc]) fun _ _ hx hy ↦ by
      simp only [TensorProduct.tmul_add, map_add, mul_add]; linear_combination hx + hy
  have h3 : ∀ tw : A ⊗[R] A,
      dualPair3 ξ₁ ξ₂ ξ₃
        ((TensorProduct.comm R A A).rTensor A ((TensorProduct.assoc R A A A).symm (u ⊗ₜ[R] tw))) =
        dualPair3 ξ₂ ξ₁ ξ₃ ((TensorProduct.assoc R A A A).symm (u ⊗ₜ[R] tw)) :=
    fun tw ↦ TensorProduct.inductionOn tw
      (fun x y ↦ by simp only [TensorProduct.assoc_symm_tmul, LinearEquiv.rTensor_tmul,
        TensorProduct.comm_tmul, dualPair3_tmul]; ring)
      fun _ _ hx hy ↦ by simp only [TensorProduct.tmul_add, map_add, hx, hy]
  rw [h1, h2 ξ₁ ξ₂, h3, h2 ξ₂ ξ₁]

/-- Over any commutative ring, an anti-Leibniz coalgebra induces an anti-Leibniz dual algebra. -/
theorem IsAntiLeibnizCoalgebra.isAntiLeibnizMul {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] {Δ : A →ₗ[R] A ⊗[R] A} (hΔ : IsAntiLeibnizCoalgebra Δ) :
    IsAntiLeibnizMul (comulDualMul Δ) where
  anti_leibniz ξ₁ ξ₂ ξ₃ := LinearMap.ext fun a ↦ by
    have h0 := congrArg (dualPair3 ξ₁ ξ₂ ξ₃) (hΔ a)
    rw [map_zero, dualPair3_coalg_lhs] at h0
    simp only [LinearMap.add_apply, LinearMap.zero_apply, comulDualMul_apply] at h0 ⊢
    linear_combination h0

/-- Over a field $k$, $(A, \Delta)$ is an anti-Leibniz coalgebra iff $(A^*, \Delta^*)$ is an
anti-Leibniz algebra. -/
theorem isAntiLeibnizCoalgebra_iff_dual {k A : Type*} [Field k] [AddCommGroup A] [Module k A]
    (Δ : A →ₗ[k] A ⊗[k] A) : IsAntiLeibnizCoalgebra Δ ↔ IsAntiLeibniz (CoalgDual Δ) := by
  rw [BilAlg.isAntiLeibniz_iff_mul]
  refine ⟨IsAntiLeibnizCoalgebra.isAntiLeibnizMul, fun h a ↦ eq_zero_of_dualPair3_eq_zero
    fun ξ₁ ξ₂ ξ₃ ↦ ?_⟩
  rw [dualPair3_coalg_lhs]
  have ha := LinearMap.congr_fun (h.anti_leibniz ξ₁ ξ₂ ξ₃) a
  simp only [LinearMap.add_apply, LinearMap.zero_apply, comulDualMul_apply] at ha ⊢
  linear_combination ha

/-- `IsAntiLeibnizMul` instance on `comulDualMul` for any `AntiLeibnizCoalgebra`. -/
instance instIsAntiLeibnizMulCoalg {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [h : AntiLeibnizCoalgebra R A] : IsAntiLeibnizMul (comulDualMul (h.comul (R := R))) :=
  h.coalg_anti_leibniz.isAntiLeibnizMul

section BialgebraDefs
variable {R A : Type*} [CommRing R] [AntiLeibnizRing A] [AntiLeibnizAlgebra R A]

/-- First bialgebra compatibility expression on $(a_1, a_2) \in A \times A$. -/
def bialgExpr₁ (Δ : A →ₗ[R] A ⊗[R] A) (a₁ a₂ : A) : A ⊗[R] A :=
  Δ (a₁ * a₂) + ((rightMul R A a₂).lTensor A - (rightMul R A a₂).rTensor A +
      (leftMul R A a₂).rTensor A) (Δ a₁ - TensorProduct.comm R A A (Δ a₁)) +
    ((leftMul R A a₁).lTensor A + (leftMul R A a₁).rTensor A) (Δ a₂)

/-- Second bialgebra compatibility expression on $(a_1, a_2) \in A \times A$. -/
def bialgExpr₂ (Δ : A →ₗ[R] A ⊗[R] A) (a₁ a₂ : A) : A ⊗[R] A :=
  (rightMul R A a₁).rTensor A (Δ a₂) -
    TensorProduct.comm R A A ((rightMul R A a₂).rTensor A (Δ a₁))

/-- Predicate that $(A, \cdot, \Delta)$ is an anti-Leibniz bialgebra over $R$. -/
def IsAntiLeibnizBialgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  IsAntiLeibnizCoalgebra Δ ∧ (∀ a₁ a₂ : A, bialgExpr₁ Δ a₁ a₂ = 0) ∧
    (∀ a₁ a₂ : A, bialgExpr₂ Δ a₁ a₂ = 0)
end BialgebraDefs

/-- Bundled anti-Leibniz bialgebra class extending `AntiLeibnizCoalgebra`. -/
class AntiLeibnizBialgebra (R A : Type*) [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] extends AntiLeibnizCoalgebra R A where
  /-- First bialgebra compatibility axiom. -/
  bialg_compat₁ (a₁ a₂ : A) : bialgExpr₁ comul a₁ a₂ = 0
  /-- Second bialgebra compatibility axiom. -/
  bialg_compat₂ (a₁ a₂ : A) : bialgExpr₂ comul a₁ a₂ = 0

/-- Homomorphism of anti-Leibniz bialgebras preserving multiplication and comultiplication. -/
structure AntiLeibnizBialgebraHom (R A B : Type*) [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] [AntiLeibnizRing B] [AntiLeibnizAlgebra R B]
    [AntiLeibnizBialgebra R A] [AntiLeibnizBialgebra R B] extends A →ₗ[R] B where
  /-- Multiplicativity $\psi(x * y) = \psi(x) * \psi(y)$. -/
  map_mul' (x y : A) : toFun (x * y) = toFun x * toFun y
  /-- Compatibility $(\psi \otimes \psi) \circ \Delta = \Delta' \circ \psi$. -/
  map_comul' (a : A) :
    TensorProduct.map toLinearMap toLinearMap (AntiLeibnizCoalgebra.comul a) =
      AntiLeibnizCoalgebra.comul (toFun a)

/-- Isomorphism of anti-Leibniz bialgebras preserving multiplication and comultiplication. -/
structure AntiLeibnizBialgebraEquiv (R A B : Type*) [CommRing R] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra R A] [AntiLeibnizRing B] [AntiLeibnizAlgebra R B]
    [AntiLeibnizBialgebra R A] [AntiLeibnizBialgebra R B] extends AntiLeibnizEquiv R A B where
  /-- Comultiplication preservation. -/
  map_comul' (a : A) :
    TensorProduct.map toLinearEquiv.toLinearMap toLinearEquiv.toLinearMap
      (AntiLeibnizCoalgebra.comul a) = AntiLeibnizCoalgebra.comul (toFun a)

/-- The $2$-dimensional comultiplication $\Delta_c(e_0) = c (e_1 \otimes e_1)$, $\Delta_c(e_1) = 0$
on $\Lambda^2_1$. -/
def lambda21Comul {R : Type*} [CommRing R] (c : R) :
    Lambda21 R →ₗ[R] Lambda21 R ⊗[R] Lambda21 R where
  toFun x := (c * x.1) • (Lambda21.e₁ R ⊗ₜ[R] Lambda21.e₁ R)
  map_add' x y := by change (c * (x.1 + y.1)) • _ = _; rw [mul_add, add_smul]
  map_smul' r x := by change (c * (r * x.1)) • _ = r • ((c * x.1) • _); rw [smul_smul]; ring_nf

/-- Evaluation of `lambda21Comul` on elements of `Lambda21 R`. -/
@[simp, grind =] theorem lambda21Comul_apply {R : Type*} [CommRing R] (c : R) (x : Lambda21 R) :
    lambda21Comul c x = (c * x.1) • (Lambda21.e₁ R ⊗ₜ[R] Lambda21.e₁ R) := rfl

/-- $(\Lambda^2_1, \cdot, \Delta_c)$ is an anti-Leibniz bialgebra for every scalar $c \in R$. -/
theorem isAntiLeibnizBialgebra_lambda21Comul {R : Type*} [CommRing R] (c : R) :
    IsAntiLeibnizBialgebra (lambda21Comul c) := by
  refine ⟨fun a ↦ ?_, fun a₁ a₂ ↦ ?_, fun a₁ a₂ ↦ ?_⟩
  · simp [map_smul]
  · have hmul0 : (a₁ * a₂).1 = 0 := rfl
    have hcomm : lambda21Comul c a₁ - TensorProduct.comm R _ _ (lambda21Comul c a₁) = 0 := by simp
    rw [bialgExpr₁, hcomm, map_zero]; simp [hmul0, map_smul]
  · simp [bialgExpr₂, map_smul]

section BialgebraEquivThm
variable {k A : Type*} [Field k] [AntiLeibnizRing A] [AntiLeibnizAlgebra k A]
  [FiniteDimensional k A]

private theorem coadjLeft_coalgDual (Δ : A →ₗ[k] A ⊗[k] A) (ξ : CoalgDual Δ) (a : A) :
    coadjLeft (comulDualMul Δ) ξ a = evalLeft (BilAlg.toVal (comulDualMul Δ) ξ) (Δ a) :=
  eq_of_forall_dualSpace_eq (comulDualMul Δ) fun η ↦ by
    rw [dual_coadjLeft_apply]
    exact (dual_evalLeft (BilAlg.toVal (comulDualMul Δ) ξ)
      (BilAlg.toVal (comulDualMul Δ) η) (Δ a)).symm

private theorem coadjRight_coalgDual (Δ : A →ₗ[k] A ⊗[k] A) (ξ : CoalgDual Δ) (a : A) :
    coadjRight (comulDualMul Δ) ξ a = evalRight (BilAlg.toVal (comulDualMul Δ) ξ) (Δ a) :=
  eq_of_forall_dualSpace_eq (comulDualMul Δ) fun η ↦ by
    rw [dual_coadjRight_apply]
    exact (dual_evalRight (BilAlg.toVal (comulDualMul Δ) η)
      (BilAlg.toVal (comulDualMul Δ) ξ) (Δ a)).symm

/-- Given an anti-Leibniz coalgebra $(A, \Delta)$, $(A, \cdot, \Delta)$ is an anti-Leibniz
bialgebra iff $(A, A^*, \mathbf{l}_A^*, \mathbf{l}_A^* - \mathbf{r}_A^*,
\mathbf{l}_{A^*}^*, \mathbf{l}_{A^*}^* - \mathbf{r}_{A^*}^*)$ is a matched pair. -/
theorem isAntiLeibnizBialgebra_iff_isMatchedPair (Δ : A →ₗ[k] A ⊗[k] A)
    (hΔ : IsAntiLeibnizCoalgebra Δ) :
    let _ : IsAntiLeibnizMul (comulDualMul Δ) := hΔ.isAntiLeibnizMul
    IsAntiLeibnizBialgebra Δ ↔
      IsMatchedPair k A (CoalgDual Δ) (coregLeftDual (comulDualMul Δ))
        (coregRightDual (comulDualMul Δ)) (coadjLeft (comulDualMul Δ))
        (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ)) := by
  intro
  rw [isMatchedPair_dualSpaceAlg_iff]
  have pair3 : ∀ (a₁ a₂ : A) (ξ₁ ξ₂ : CoalgDual Δ),
      ξ₁ (coadjRight (comulDualMul Δ) ξ₂ a₁ * a₂ -
        coadjLeft (comulDualMul Δ) (rightActDual (comulDualMul Δ) a₁ ξ₂) a₂) =
        -dualPair2 (BilAlg.toVal _ ξ₂) (BilAlg.toVal _ ξ₁) (bialgExpr₂ Δ a₁ a₂) := by
    intro a₁ a₂ ξ₁ ξ₂
    simp only [coadjLeft_coalgDual, coadjRight_coalgDual, bialgExpr₂, map_sub]
    have g1 : ∀ t : A ⊗[k] A, ξ₁ (evalRight (BilAlg.toVal _ ξ₂) t * a₂) =
        dualPair2 (BilAlg.toVal _ ξ₂) (BilAlg.toVal _ ξ₁)
          (TensorProduct.comm k A A ((rightMul k A a₂).rTensor A t)) := fun t ↦
      TensorProduct.inductionOn t
        (fun u v ↦ by
          simp only [evalRight_tmul, smul_mul_assoc, LinearMap.rTensor_tmul,
            TensorProduct.comm_tmul, rightMul_apply, dualPair2_tmul, DualSpaceAlg.toVal_apply,
            map_smul, smul_eq_mul])
        fun _ _ hx hy ↦ by simp only [map_add, add_mul] at hx hy ⊢; linear_combination hx + hy
    have g2 : ∀ t : A ⊗[k] A,
        ξ₁ (evalLeft (BilAlg.toVal _ (rightActDual (comulDualMul Δ) a₁ ξ₂)) t) =
        dualPair2 (BilAlg.toVal _ ξ₂) (BilAlg.toVal _ ξ₁)
          ((rightMul k A a₁).rTensor A t) := fun t ↦
      TensorProduct.inductionOn t
        (fun u v ↦ by
          simp only [evalLeft_tmul, LinearMap.rTensor_tmul, rightMul_apply, dualPair2_tmul,
            DualSpaceAlg.toVal_apply, rightActDual_apply, map_smul, smul_eq_mul])
        fun _ _ hx hy ↦ by simp only [map_add] at hx hy ⊢; linear_combination hx + hy
    rw [g1, g2]; ring
  have pair2 : ∀ (a₁ a₂ : A) (ξ₁ ξ₂ : CoalgDual Δ),
      ξ₁ (coadjLeft (comulDualMul Δ) ξ₂ (a₁ * a₂) + coadjLeft (comulDualMul Δ) ξ₂ a₁ * a₂ +
        a₁ * coadjLeft (comulDualMul Δ) ξ₂ a₂ +
        coadjLeft (comulDualMul Δ) (coregRightDual (comulDualMul Δ) a₁ ξ₂) a₂ +
        (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ))
          (coregRightDual (comulDualMul Δ) a₂ ξ₂) a₁) =
        dualPair2 (BilAlg.toVal _ ξ₂) (BilAlg.toVal _ ξ₁)
          (bialgExpr₁ Δ a₁ a₂ - bialgExpr₂ Δ a₁ a₂) := by
    intro a₁ a₂ ξ₁ ξ₂
    simp only [LinearMap.sub_apply, coadjLeft_coalgDual, coadjRight_coalgDual, bialgExpr₁,
      bialgExpr₂]
    have e1 : ∀ t : A ⊗[k] A, ξ₁ (evalLeft (BilAlg.toVal _ ξ₂) t) =
        dualPair2 (BilAlg.toVal _ ξ₂) (BilAlg.toVal _ ξ₁) t :=
      fun t ↦ dual_evalLeft _ _ t
    have e2 : ∀ t : A ⊗[k] A,
        ξ₁ (evalLeft (BilAlg.toVal _ ξ₂) t * a₂ +
          (evalLeft (BilAlg.toVal _ (coregRightDual (comulDualMul Δ) a₂ ξ₂)) t -
            evalRight (BilAlg.toVal _ (coregRightDual (comulDualMul Δ) a₂ ξ₂)) t)) =
        dualPair2 (BilAlg.toVal _ ξ₂) (BilAlg.toVal _ ξ₁)
          (((rightMul k A a₂).lTensor A - (rightMul k A a₂).rTensor A +
            (leftMul k A a₂).rTensor A) (t - TensorProduct.comm k A A t) +
            TensorProduct.comm k A A ((rightMul k A a₂).rTensor A t)) := fun t ↦
      TensorProduct.inductionOn t
        (fun u v ↦ by
          simp only [evalLeft_tmul, evalRight_tmul, smul_mul_assoc, map_sub, map_add,
            LinearMap.add_apply, LinearMap.sub_apply, LinearMap.lTensor_tmul,
            LinearMap.rTensor_tmul, TensorProduct.comm_tmul, leftMul_apply, rightMul_apply,
            dualPair2_tmul, DualSpaceAlg.toVal_apply, coregRightDual_apply, map_smul, smul_eq_mul]
          ring)
        fun _ _ hx hy ↦ by
          simp only [map_add, map_sub, add_mul] at hx hy ⊢; linear_combination hx + hy
    have e3 : ∀ t : A ⊗[k] A,
        ξ₁ (a₁ * evalLeft (BilAlg.toVal _ ξ₂) t +
          evalLeft (BilAlg.toVal _ (coregRightDual (comulDualMul Δ) a₁ ξ₂)) t) =
        dualPair2 (BilAlg.toVal _ ξ₂) (BilAlg.toVal _ ξ₁)
          (((leftMul k A a₁).lTensor A + (leftMul k A a₁).rTensor A) t -
            (rightMul k A a₁).rTensor A t) := fun t ↦
      TensorProduct.inductionOn t
        (fun u v ↦ by
          simp only [evalLeft_tmul, mul_smul_comm, map_sub, map_add, LinearMap.add_apply,
            LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, leftMul_apply, rightMul_apply,
            dualPair2_tmul, DualSpaceAlg.toVal_apply, coregRightDual_apply, map_smul, smul_eq_mul]
          ring)
        fun _ _ hx hy ↦ by
          simp only [map_add, map_sub, mul_add] at hx hy ⊢; linear_combination hx + hy
    have lhs_split : ξ₁ (evalLeft (BilAlg.toVal _ ξ₂) (Δ (a₁ * a₂)) +
        evalLeft (BilAlg.toVal _ ξ₂) (Δ a₁) * a₂ + a₁ * evalLeft (BilAlg.toVal _ ξ₂) (Δ a₂) +
        evalLeft (BilAlg.toVal _ (coregRightDual (comulDualMul Δ) a₁ ξ₂)) (Δ a₂) +
        (evalLeft (BilAlg.toVal _ (coregRightDual (comulDualMul Δ) a₂ ξ₂)) (Δ a₁) -
          evalRight (BilAlg.toVal _ (coregRightDual (comulDualMul Δ) a₂ ξ₂)) (Δ a₁))) =
        ξ₁ (evalLeft (BilAlg.toVal _ ξ₂) (Δ (a₁ * a₂))) +
        ξ₁ (evalLeft (BilAlg.toVal _ ξ₂) (Δ a₁) * a₂ +
          (evalLeft (BilAlg.toVal _ (coregRightDual (comulDualMul Δ) a₂ ξ₂)) (Δ a₁) -
            evalRight (BilAlg.toVal _ (coregRightDual (comulDualMul Δ) a₂ ξ₂)) (Δ a₁))) +
        ξ₁ (a₁ * evalLeft (BilAlg.toVal _ ξ₂) (Δ a₂) +
          evalLeft (BilAlg.toVal _ (coregRightDual (comulDualMul Δ) a₁ ξ₂)) (Δ a₂)) := by
      simp only [← map_add]; congr 1; abel
    rw [lhs_split, e1, e2, e3]; simp only [map_add, map_sub]; ring
  have pair1 : ∀ (a₁ a₂ : A) (ξ₁ ξ₂ : CoalgDual Δ),
      ξ₁ ((coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ)) ξ₂ (a₁ * a₂) +
        a₁ * (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ)) ξ₂ a₂ +
        a₂ * (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ)) ξ₂ a₁ +
        (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ))
          (coregLeftDual (comulDualMul Δ) a₂ ξ₂) a₁ +
        (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ))
          (coregLeftDual (comulDualMul Δ) a₁ ξ₂) a₂) =
        dualPair2 (BilAlg.toVal _ ξ₂) (BilAlg.toVal _ ξ₁)
          (bialgExpr₁ Δ a₁ a₂ - TensorProduct.comm k A A (bialgExpr₁ Δ a₁ a₂)) := by
    intro a₁ a₂ ξ₁ ξ₂
    simp only [LinearMap.sub_apply, coadjLeft_coalgDual, coadjRight_coalgDual, bialgExpr₁]
    have f1 : ∀ t : A ⊗[k] A,
        ξ₁ (evalLeft (BilAlg.toVal _ ξ₂) t - evalRight (BilAlg.toVal _ ξ₂) t) =
        dualPair2 (BilAlg.toVal _ ξ₂) (BilAlg.toVal _ ξ₁) (t - TensorProduct.comm k A A t) :=
      fun t ↦ TensorProduct.inductionOn t
        (fun u v ↦ by simp [map_sub, map_smul, smul_eq_mul])
        fun _ _ hx hy ↦ by simp only [map_add, map_sub] at hx hy ⊢; linear_combination hx + hy
    have f2 : ∀ t : A ⊗[k] A,
        ξ₁ (a₂ * (evalLeft (BilAlg.toVal _ ξ₂) t - evalRight (BilAlg.toVal _ ξ₂) t) +
          (evalLeft (BilAlg.toVal _ (coregLeftDual (comulDualMul Δ) a₂ ξ₂)) t -
            evalRight (BilAlg.toVal _ (coregLeftDual (comulDualMul Δ) a₂ ξ₂)) t)) =
        dualPair2 (BilAlg.toVal _ ξ₂) (BilAlg.toVal _ ξ₁)
          (((rightMul k A a₂).lTensor A - (rightMul k A a₂).rTensor A +
            (leftMul k A a₂).rTensor A) (t - TensorProduct.comm k A A t) -
          TensorProduct.comm k A A (((rightMul k A a₂).lTensor A - (rightMul k A a₂).rTensor A +
            (leftMul k A a₂).rTensor A) (t - TensorProduct.comm k A A t))) := fun t ↦
      TensorProduct.inductionOn t
        (fun u v ↦ by
          simp only [evalLeft_tmul, evalRight_tmul, mul_sub, mul_smul_comm, map_sub, map_add,
            LinearMap.add_apply, LinearMap.sub_apply, LinearMap.lTensor_tmul,
            LinearMap.rTensor_tmul, TensorProduct.comm_tmul, leftMul_apply, rightMul_apply,
            dualPair2_tmul, DualSpaceAlg.toVal_apply, coregLeftDual_apply, map_smul, smul_eq_mul]
          ring)
        fun _ _ hx hy ↦ by
          simp only [map_add, map_sub, mul_sub, mul_add] at hx hy ⊢; linear_combination hx + hy
    have f3 : ∀ t : A ⊗[k] A,
        ξ₁ (a₁ * (evalLeft (BilAlg.toVal _ ξ₂) t - evalRight (BilAlg.toVal _ ξ₂) t) +
          (evalLeft (BilAlg.toVal _ (coregLeftDual (comulDualMul Δ) a₁ ξ₂)) t -
            evalRight (BilAlg.toVal _ (coregLeftDual (comulDualMul Δ) a₁ ξ₂)) t)) =
        dualPair2 (BilAlg.toVal _ ξ₂) (BilAlg.toVal _ ξ₁)
          (((leftMul k A a₁).lTensor A + (leftMul k A a₁).rTensor A) t -
            TensorProduct.comm k A A (((leftMul k A a₁).lTensor A +
              (leftMul k A a₁).rTensor A) t)) := fun t ↦
      TensorProduct.inductionOn t
        (fun u v ↦ by
          simp only [evalLeft_tmul, evalRight_tmul, mul_sub, mul_smul_comm, map_sub, map_add,
            LinearMap.add_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
            TensorProduct.comm_tmul, leftMul_apply, dualPair2_tmul, DualSpaceAlg.toVal_apply,
            coregLeftDual_apply, map_smul, smul_eq_mul]
          ring)
        fun _ _ hx hy ↦ by
          simp only [map_add, map_sub, mul_sub, mul_add] at hx hy ⊢; linear_combination hx + hy
    have lhs_split : ξ₁ ((evalLeft (BilAlg.toVal _ ξ₂) (Δ (a₁ * a₂)) -
          evalRight (BilAlg.toVal _ ξ₂) (Δ (a₁ * a₂))) +
        a₁ * (evalLeft (BilAlg.toVal _ ξ₂) (Δ a₂) - evalRight (BilAlg.toVal _ ξ₂) (Δ a₂)) +
        a₂ * (evalLeft (BilAlg.toVal _ ξ₂) (Δ a₁) - evalRight (BilAlg.toVal _ ξ₂) (Δ a₁)) +
        (evalLeft (BilAlg.toVal _ (coregLeftDual (comulDualMul Δ) a₂ ξ₂)) (Δ a₁) -
          evalRight (BilAlg.toVal _ (coregLeftDual (comulDualMul Δ) a₂ ξ₂)) (Δ a₁)) +
        (evalLeft (BilAlg.toVal _ (coregLeftDual (comulDualMul Δ) a₁ ξ₂)) (Δ a₂) -
          evalRight (BilAlg.toVal _ (coregLeftDual (comulDualMul Δ) a₁ ξ₂)) (Δ a₂))) =
        ξ₁ (evalLeft (BilAlg.toVal _ ξ₂) (Δ (a₁ * a₂)) -
          evalRight (BilAlg.toVal _ ξ₂) (Δ (a₁ * a₂))) +
        ξ₁ (a₂ * (evalLeft (BilAlg.toVal _ ξ₂) (Δ a₁) - evalRight (BilAlg.toVal _ ξ₂) (Δ a₁)) +
          (evalLeft (BilAlg.toVal _ (coregLeftDual (comulDualMul Δ) a₂ ξ₂)) (Δ a₁) -
            evalRight (BilAlg.toVal _ (coregLeftDual (comulDualMul Δ) a₂ ξ₂)) (Δ a₁))) +
        ξ₁ (a₁ * (evalLeft (BilAlg.toVal _ ξ₂) (Δ a₂) - evalRight (BilAlg.toVal _ ξ₂) (Δ a₂)) +
          (evalLeft (BilAlg.toVal _ (coregLeftDual (comulDualMul Δ) a₁ ξ₂)) (Δ a₂) -
            evalRight (BilAlg.toVal _ (coregLeftDual (comulDualMul Δ) a₁ ξ₂)) (Δ a₂))) := by
      simp only [← map_add]; congr 1; abel
    rw [lhs_split, f1, f2, f3]; simp only [map_add, map_sub]; ring
  refine ⟨fun ⟨_, hb1, hb2⟩ ↦
      ⟨fun a₁ a₂ ξ₂ ↦ eq_of_forall_dualSpace_eq (comulDualMul Δ) fun ξ₁ ↦ ?_,
       fun a₁ a₂ ξ₂ ↦ eq_of_forall_dualSpace_eq (comulDualMul Δ) fun ξ₁ ↦ ?_,
       fun a₁ a₂ ξ₂ ↦ eq_of_forall_dualSpace_eq (comulDualMul Δ) fun ξ₁ ↦ ?_⟩,
    fun ⟨_, hm2, hm3⟩ ↦ ⟨hΔ, fun a₁ a₂ ↦ ?_, fun a₁ a₂ ↦ ?_⟩⟩
  · rw [pair1, hb1, map_zero, sub_zero, map_zero, map_zero]
  · rw [pair2, hb1, hb2, sub_zero, map_zero, map_zero]
  · rw [pair3, hb2, map_zero, neg_zero, map_zero]
  · have hb2 : bialgExpr₂ Δ a₁ a₂ = 0 := eq_zero_of_dualPair2_eq_zero fun ξ₂ ξ₁ ↦ by
      have h := congrArg (BilAlg.ofVal (comulDualMul Δ) ξ₁)
        (hm3 a₁ a₂ (BilAlg.ofVal (comulDualMul Δ) ξ₂))
      rw [pair3, map_zero, BilAlg.toVal_ofVal, BilAlg.toVal_ofVal] at h; linear_combination -h
    exact eq_zero_of_dualPair2_eq_zero fun ξ₂ ξ₁ ↦ by
      have h := congrArg (BilAlg.ofVal (comulDualMul Δ) ξ₁)
        (hm2 a₁ a₂ (BilAlg.ofVal (comulDualMul Δ) ξ₂))
      rw [pair2, hb2, sub_zero, map_zero, BilAlg.toVal_ofVal, BilAlg.toVal_ofVal] at h; exact h
  · exact eq_zero_of_dualPair2_eq_zero fun ξ₂ ξ₁ ↦ by
      have h := congrArg (BilAlg.ofVal (comulDualMul Δ) ξ₁)
        (hm3 a₁ a₂ (BilAlg.ofVal (comulDualMul Δ) ξ₂))
      rw [pair3, map_zero, BilAlg.toVal_ofVal, BilAlg.toVal_ofVal] at h; linear_combination -h

/-- Three-way equivalence of anti-Leibniz bialgebras, matched pairs $(A, A^*)$, and standard Manin
triples on $A \oplus A^*$ for any finite-dimensional anti-Leibniz coalgebra $(A, \Delta)$. -/
theorem antiLeibnizBialgebra_tfae (Δ : A →ₗ[k] A ⊗[k] A) (hΔ : IsAntiLeibnizCoalgebra Δ) :
    let _ : IsAntiLeibnizMul (comulDualMul Δ) := hΔ.isAntiLeibnizMul
    List.TFAE
      [IsMatchedPair k A (CoalgDual Δ) (coregLeftDual (comulDualMul Δ))
          (coregRightDual (comulDualMul Δ)) (coadjLeft (comulDualMul Δ))
          (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ)),
       ∃ ast, IsStandardManinTriple (comulDualMul Δ) ast,
       IsAntiLeibnizBialgebra Δ] := by
  intro
  tfae_have 1 ↔ 2 := (exists_standardManinTriple_iff_isMatchedPair (comulDualMul Δ)).symm
  tfae_have 3 ↔ 1 := isAntiLeibnizBialgebra_iff_isMatchedPair Δ hΔ
  tfae_finish

/-- Dual comultiplication $\bar{\Delta} : A^* \to_k A^* \otimes_k A^*$ characterized by
$\langle \bar{\Delta}(\xi), a_1 \otimes a_2 \rangle = \langle \xi, a_1 a_2 \rangle$. -/
noncomputable def mulDualComul (Δ : A →ₗ[k] A ⊗[k] A) :
    CoalgDual Δ →ₗ[k] CoalgDual Δ ⊗[k] CoalgDual Δ :=
  TensorProduct.map (BilAlg.ofVal (comulDualMul Δ)).toLinearMap
      (BilAlg.ofVal (comulDualMul Δ)).toLinearMap ∘ₗ
    (TensorProduct.dualDistribEquiv k A A).symm.toLinearMap ∘ₗ
    Module.Dual.transpose (TensorProduct.lift (mulBil k A)) ∘ₗ
    (BilAlg.toVal (comulDualMul Δ)).toLinearMap

/-- Defining pairing property $\langle \bar{\Delta}(\xi), a_1 \otimes a_2 \rangle =
\langle \xi, a_1 a_2 \rangle$ of `mulDualComul`. -/
theorem dualPair2_mulDualComul (Δ : A →ₗ[k] A ⊗[k] A) (ξ : CoalgDual Δ) (a₁ a₂ : A) :
    dualPair2 (Module.evalEquiv k A a₁ ∘ₗ (BilAlg.toVal (comulDualMul Δ)).toLinearMap)
      (Module.evalEquiv k A a₂ ∘ₗ (BilAlg.toVal (comulDualMul Δ)).toLinearMap)
      (mulDualComul Δ ξ) = ξ (a₁ * a₂) := by
  let φ := Module.Dual.transpose (TensorProduct.lift (mulBil k A))
    (BilAlg.toVal (comulDualMul Δ) ξ)
  have hgen : ∀ t : Module.Dual k A ⊗[k] Module.Dual k A,
      dualPair2 (Module.evalEquiv k A a₁ ∘ₗ (BilAlg.toVal (comulDualMul Δ)).toLinearMap)
        (Module.evalEquiv k A a₂ ∘ₗ (BilAlg.toVal (comulDualMul Δ)).toLinearMap)
        (TensorProduct.map (BilAlg.ofVal (comulDualMul Δ)).toLinearMap
          (BilAlg.ofVal (comulDualMul Δ)).toLinearMap t) =
        TensorProduct.dualDistribEquiv k A A t (a₁ ⊗ₜ[k] a₂) := fun t ↦
    TensorProduct.inductionOn t (fun f g ↦ by simp; ring) fun _ _ hx hy ↦ by
      simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
  change dualPair2 _ _ (TensorProduct.map _ _ ((TensorProduct.dualDistribEquiv k A A).symm φ)) = _
  rw [hgen, LinearEquiv.apply_symm_apply]; rfl

/-- If $(A, \cdot, \Delta)$ is a finite-dimensional anti-Leibniz bialgebra, then
$(A^*, \Delta^*, \bar{\Delta})$ is also an anti-Leibniz bialgebra. -/
theorem isAntiLeibnizBialgebra_dual {Δ : A →ₗ[k] A ⊗[k] A} (hbi : IsAntiLeibnizBialgebra Δ) :
    let _ : IsAntiLeibnizMul (comulDualMul Δ) := hbi.1.isAntiLeibnizMul
    IsAntiLeibnizBialgebra (mulDualComul Δ) := by
  intro
  let D := CoalgDual Δ
  let Δbar := mulDualComul Δ
  let evRaw : A ≃ₗ[k] Module.Dual k D :=
    (Module.evalEquiv k A).trans (LinearEquiv.congrLeft k k (BilAlg.toVal (comulDualMul Δ)))
  let ev : A ≃ₗ[k] CoalgDual Δbar := evRaw.trans (BilAlg.ofVal (comulDualMul Δbar))
  have hev_apply : ∀ (a : A) (ξ : D), ev a ξ = ξ a := fun _ _ ↦ rfl
  have hev_mul : ∀ a₁ a₂ : A, ev (a₁ * a₂) = ev a₁ * ev a₂ := fun a₁ a₂ ↦
    DualSpaceAlg.ext fun ξ ↦ (dualPair2_mulDualComul Δ ξ a₁ a₂).symm
  have hcoalg : IsAntiLeibnizCoalgebra Δbar := by
    rw [isAntiLeibnizCoalgebra_iff_dual]
    refine ⟨fun x y z ↦ ?_⟩
    obtain ⟨a₁, rfl⟩ := ev.surjective x; obtain ⟨a₂, rfl⟩ := ev.surjective y
    obtain ⟨a₃, rfl⟩ := ev.surjective z
    simp only [← hev_mul, ← map_add, anti_leibniz a₁ a₂ a₃, map_zero]
  let _ : IsAntiLeibnizMul (comulDualMul Δbar) := hcoalg.isAntiLeibnizMul
  refine (isAntiLeibnizBialgebra_iff_isMatchedPair Δbar hcoalg).mpr ?_
  have hmp : IsMatchedPair k D A (coadjLeft (comulDualMul Δ))
      (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ))
      (coregLeftDual (comulDualMul Δ)) (coregRightDual (comulDualMul Δ)) :=
    ((isAntiLeibnizBialgebra_iff_isMatchedPair Δ hbi.1).mp hbi).symm
  have hlA : ∀ (ξ : D) (a : A), ev (coadjLeft (comulDualMul Δ) ξ a) =
      coregLeftDual (comulDualMul Δbar) ξ (ev a) := fun ξ a ↦
    DualSpaceAlg.ext fun η ↦ dual_coadjLeft_apply (comulDualMul Δ) η ξ a
  have hrA : ∀ (ξ : D) (a : A),
      ev ((coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ)) ξ a) =
        coregRightDual (comulDualMul Δbar) ξ (ev a) := fun ξ a ↦
    DualSpaceAlg.ext fun η ↦ by
      simp only [LinearMap.sub_apply, map_sub, DualSpaceAlg.sub_apply, hev_apply,
        coregRightDual_apply]
      rw [dual_coadjLeft_apply (comulDualMul Δ), dual_coadjRight_apply (comulDualMul Δ),
        DualSpaceAlg.sub_apply]
  have hlB : ∀ (a : A) (ξ : D),
      coadjLeft (comulDualMul Δbar) (ev a) ξ = coregLeftDual (comulDualMul Δ) a ξ := fun a ξ ↦ by
    apply (Module.bijective_dual_eval k D).injective; ext ψ
    obtain ⟨b, rfl⟩ := evRaw.surjective ψ
    change ev b (coadjLeft (comulDualMul Δbar) (ev a) ξ) = ev b (coregLeftDual (comulDualMul Δ) a ξ)
    rw [dual_coadjLeft_apply (comulDualMul Δbar) (ev b) (ev a) ξ, ← hev_mul, hev_apply, hev_apply,
      coregLeftDual_apply]
  have hrB : ∀ (a : A) (ξ : D),
      coadjRight (comulDualMul Δbar) (ev a) ξ = rightActDual (comulDualMul Δ) a ξ := fun a ξ ↦ by
    apply (Module.bijective_dual_eval k D).injective; ext ψ
    obtain ⟨b, rfl⟩ := evRaw.surjective ψ
    change ev b (coadjRight (comulDualMul Δbar) (ev a) ξ) =
      ev b (rightActDual (comulDualMul Δ) a ξ)
    rw [dual_coadjRight_apply (comulDualMul Δbar) (ev b) (ev a) ξ, ← hev_mul, hev_apply, hev_apply,
      rightActDual_apply]
  have hrB_diff : ∀ (a : A) (ξ : D),
      (coadjLeft (comulDualMul Δbar) - coadjRight (comulDualMul Δbar)) (ev a) ξ =
        coregRightDual (comulDualMul Δ) a ξ := fun a ξ ↦ by
    rw [coregRightDual_def]; simp only [LinearMap.sub_apply, hlB, hrB]
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ x y; obtain ⟨a₁, rfl⟩ := ev.surjective x; obtain ⟨a₂, rfl⟩ := ev.surjective y
    have h := congrArg ev (hmp.mat1 ξ a₁ a₂)
    simpa only [map_add, map_zero, hev_mul, hrA, hlB] using h
  · intro ξ x y; obtain ⟨a₁, rfl⟩ := ev.surjective x; obtain ⟨a₂, rfl⟩ := ev.surjective y
    have h := congrArg ev (hmp.mat2 ξ a₁ a₂)
    simpa only [map_add, map_zero, hev_mul, hlA, hrA, hrB_diff] using h
  · intro ξ x y; obtain ⟨a₁, rfl⟩ := ev.surjective x; obtain ⟨a₂, rfl⟩ := ev.surjective y
    have h := congrArg ev (hmp.mat3 ξ a₁ a₂)
    simpa only [map_add, map_sub, map_zero, hev_mul, hlA, hrA, hrB_diff, hlB] using h
  · intro x ξ₁ ξ₂; obtain ⟨a, rfl⟩ := ev.surjective x
    simpa only [hrB_diff, ← hlA] using hmp.mat4 a ξ₁ ξ₂
  · intro x ξ₁ ξ₂; obtain ⟨a, rfl⟩ := ev.surjective x
    simpa only [hlB, hrB_diff, ← hrA] using hmp.mat5 a ξ₁ ξ₂
  · intro x ξ₁ ξ₂; obtain ⟨a, rfl⟩ := ev.surjective x
    simpa only [hlB, hrB_diff, ← hlA, ← hrA] using hmp.mat6 a ξ₁ ξ₂
end BialgebraEquivThm

/-! ### Non-degenerate bialgebra witness and odd-dimensional coregular counterexample -/

/-- Non-degenerate concrete instantiation of an anti-Leibniz bialgebra on $\Lambda^2_1(\mathbb{Q})$
with both nonzero multiplication and nonzero comultiplication. -/
theorem lambda21_nontrivial_bialgebra_witness :
    (Lambda21.e₀ ℚ * Lambda21.e₀ ℚ ≠ 0) ∧ (lambda21Comul (1 : ℚ) (Lambda21.e₀ ℚ) ≠ 0) ∧
      IsAntiLeibnizBialgebra (lambda21Comul (1 : ℚ)) := by
  refine ⟨?_, ?_, isAntiLeibnizBialgebra_lambda21Comul (1 : ℚ)⟩
  · intro h; rw [Lambda21.e₀_mul_e₀] at h
    exact one_ne_zero (congrArg Prod.snd h)
  · intro h
    let π₂ : Module.Dual ℚ (Lambda21 ℚ) :=
      LinearMap.snd ℚ ℚ ℚ ∘ₗ (BilAlg.toVal (lambda21Bil ℚ)).toLinearMap
    have h1 := congrArg (dualPair2 π₂ π₂) h
    simp only [lambda21Comul_apply, Lambda21.e₀_fst, mul_one, one_smul, dualPair2_tmul,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, π₂, LinearMap.snd_apply,
      map_zero] at h1
    change (1 : ℚ) * 1 = 0 at h1; rw [mul_one] at h1
    exact one_ne_zero h1

/-- Non-vacuity witness for `coregular_isomorphic_and_even_finrank_iff_exists_form`: the
$4$-dimensional Drinfeld double of $(\Lambda^2_1(\mathbb{Q}), \Delta_1)$ is a non-commutative
even-dimensional anti-Leibniz algebra over $\mathbb{Q}$ admitting both a coregular bimodule
isomorphism and a nondegenerate skew-symmetric invariant bilinear form. -/
theorem coregular_even_finrank_nontrivial_witness :
    ∃ (A : Type) (_ : AntiLeibnizRing A) (_ : AntiLeibnizAlgebra ℚ A) (_ : FiniteDimensional ℚ A),
      Module.finrank ℚ A = 4 ∧ Even (Module.finrank ℚ A) ∧ (∃ x y : A, x * y ≠ y * x) ∧
      Nonempty (BimoduleEquiv ℚ A (leftMul ℚ A) (rightMul ℚ A) (coregLeft ℚ A) (coregRight ℚ A)) ∧
      ∃ B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ,
        IsNondegenerateForm B ∧ IsSkewSymmetricForm B ∧ IsInvariantForm B := by
  let Δ := lambda21Comul (1 : ℚ)
  let _ : IsAntiLeibnizMul (comulDualMul Δ) :=
    (isAntiLeibnizBialgebra_lambda21Comul (1 : ℚ)).1.isAntiLeibnizMul
  have hmp : IsMatchedPair ℚ (Lambda21 ℚ) (CoalgDual Δ)
      (coregLeftDual (comulDualMul Δ)) (coregRightDual (comulDualMul Δ))
      (coadjLeft (comulDualMul Δ)) (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ)) :=
    (isAntiLeibnizBialgebra_iff_isMatchedPair Δ (isAntiLeibnizBialgebra_lambda21Comul 1).1).mp
      (isAntiLeibnizBialgebra_lambda21Comul 1)
  let mD := crossedBil (coregLeftDual (comulDualMul Δ)) (coregRightDual (comulDualMul Δ))
    (coadjLeft (comulDualMul Δ)) (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ))
  let _ : IsAntiLeibnizMul mD :=
    BilAlg.isAntiLeibniz_iff_mul.mp ((isAntiLeibniz_crossedProd_iff _ _ _ _).mpr hmp)
  let D := BilAlg mD
  have hdimD : Module.finrank ℚ D = 4 := by
    change Module.finrank ℚ (Lambda21 ℚ × Module.Dual ℚ (Lambda21 ℚ)) = 4
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, Lambda21.finrank_eq_two]
  have hevenD : Even (Module.finrank ℚ D) := by rw [hdimD]; exact ⟨2, rfl⟩
  obtain ⟨_, _, _, hinvD⟩ : IsStandardManinTriple (comulDualMul Δ) mD := by
    obtain ⟨ast, hast⟩ := (exists_standardManinTriple_iff_isMatchedPair (comulDualMul Δ)).mpr hmp
    rwa [eq_crossedBil_of_maninForm_invariant (comulDualMul Δ) hast.2.1 hast.2.2.1 hast.2.2.2]
      at hast
  let BD : D →ₗ[ℚ] D →ₗ[ℚ] ℚ := maninForm (comulDualMul Δ)
  let φD := bimoduleEquivOfForm (A := D) BD (isNondegenerateForm_maninForm (comulDualMul Δ))
    (isSkewSymmetricForm_maninForm (comulDualMul Δ)) hinvD
  have hnc : ∃ x y : D, x * y ≠ y * x := by
    let π₂ : CoalgDual Δ := BilAlg.ofVal (comulDualMul Δ)
      (LinearMap.snd ℚ ℚ ℚ ∘ₗ (BilAlg.toVal (lambda21Bil ℚ)).toLinearMap)
    refine ⟨(Lambda21.e₀ ℚ, 0), (0, π₂), fun h ↦ ?_⟩
    have h2 : (mD (Lambda21.e₀ ℚ, 0) (0, π₂)).2 (Lambda21.e₀ ℚ) =
        (mD (0, π₂) (Lambda21.e₀ ℚ, 0)).2 (Lambda21.e₀ ℚ) :=
      congrArg (fun p : D ↦ p.2 (Lambda21.e₀ ℚ)) h
    simp only [mD, crossedBil_apply, mul_zero, zero_mul, map_zero, zero_add,
      add_zero, coregLeftDual_apply, coregRightDual_apply, sub_self] at h2
    change π₂ (Lambda21.e₀ ℚ * Lambda21.e₀ ℚ) = 0 at h2
    rw [Lambda21.e₀_mul_e₀] at h2
    exact one_ne_zero h2
  exact ⟨D, inferInstance, inferInstance, inferInstance, hdimD, hevenD, hnc, ⟨φD⟩,
    BD, isNondegenerateForm_maninForm (comulDualMul Δ),
    isSkewSymmetricForm_maninForm (comulDualMul Δ), hinvD⟩

/-- Five-dimensional non-commutative anti-Leibniz algebra over $\mathbb{Q}$ demonstrating that
$(A, \mathbf{l}_A, \mathbf{r}_A) \simeq (A^*, \mathbf{l}_A^*, \mathbf{l}_A^* - \mathbf{r}_A^*)$
does not imply the existence of a nondegenerate skew-symmetric invariant bilinear form when
$\dim A$ is odd. -/
theorem odd_dim_coregular_iso_counterexample :
    ∃ (A : Type) (_ : AntiLeibnizRing A) (_ : AntiLeibnizAlgebra ℚ A) (_ : FiniteDimensional ℚ A),
      Module.finrank ℚ A = 5 ∧ (∃ x y : A, x * y ≠ y * x) ∧
      Nonempty (BimoduleEquiv ℚ A (leftMul ℚ A) (rightMul ℚ A) (coregLeft ℚ A) (coregRight ℚ A)) ∧
      ¬ ∃ B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ,
          IsNondegenerateForm B ∧ IsSkewSymmetricForm B ∧ IsInvariantForm B := by
  let Δ := lambda21Comul (1 : ℚ)
  let _ : IsAntiLeibnizMul (comulDualMul Δ) :=
    (isAntiLeibnizBialgebra_lambda21Comul (1 : ℚ)).1.isAntiLeibnizMul
  have hmp : IsMatchedPair ℚ (Lambda21 ℚ) (CoalgDual Δ)
      (coregLeftDual (comulDualMul Δ)) (coregRightDual (comulDualMul Δ))
      (coadjLeft (comulDualMul Δ)) (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ)) :=
    (isAntiLeibnizBialgebra_iff_isMatchedPair Δ (isAntiLeibnizBialgebra_lambda21Comul 1).1).mp
      (isAntiLeibnizBialgebra_lambda21Comul 1)
  let mD := crossedBil (coregLeftDual (comulDualMul Δ)) (coregRightDual (comulDualMul Δ))
    (coadjLeft (comulDualMul Δ)) (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ))
  let _ : IsAntiLeibnizMul mD :=
    BilAlg.isAntiLeibniz_iff_mul.mp ((isAntiLeibniz_crossedProd_iff _ _ _ _).mpr hmp)
  let D := BilAlg mD
  let mZ : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ := 0
  let _ : IsAntiLeibnizMul mZ := ⟨fun _ _ _ ↦ by simp [mZ]⟩
  let Z := BilAlg mZ
  let A := D × Z
  have hdimD : Module.finrank ℚ D = 4 := by
    change Module.finrank ℚ (Lambda21 ℚ × Module.Dual ℚ (Lambda21 ℚ)) = 4
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, Lambda21.finrank_eq_two]
  have hdimZ : Module.finrank ℚ Z = 1 := Module.finrank_self ℚ
  have hdimA : Module.finrank ℚ A = 5 := by rw [Module.finrank_prod, hdimD, hdimZ]
  obtain ⟨_, _, _, hinvD⟩ : IsStandardManinTriple (comulDualMul Δ) mD := by
    obtain ⟨ast, hast⟩ := (exists_standardManinTriple_iff_isMatchedPair (comulDualMul Δ)).mpr hmp
    rwa [eq_crossedBil_of_maninForm_invariant (comulDualMul Δ) hast.2.1 hast.2.2.1 hast.2.2.2]
      at hast
  let BD : D →ₗ[ℚ] D →ₗ[ℚ] ℚ := maninForm (comulDualMul Δ)
  let φD := bimoduleEquivOfForm (A := D) BD (isNondegenerateForm_maninForm (comulDualMul Δ))
    (isSkewSymmetricForm_maninForm (comulDualMul Δ)) hinvD
  let zVal : Z →ₗ[ℚ] ℚ := (BilAlg.toVal mZ).toLinearMap
  let Ψ : A →ₗ[ℚ] Module.Dual ℚ A :=
    LinearMap.mk₂ ℚ (fun x y ↦ φD x.1 y.1 + zVal x.2 * zVal y.2)
      (fun x₁ x₂ y ↦ by
        change φD (x₁.1 + x₂.1) y.1 + zVal (x₁.2 + x₂.2) * zVal y.2 =
          (φD x₁.1 y.1 + zVal x₁.2 * zVal y.2) + (φD x₂.1 y.1 + zVal x₂.2 * zVal y.2)
        simp only [map_add, LinearMap.add_apply]; ring)
      (fun c x y ↦ by
        change φD (c • x.1) y.1 + zVal (c • x.2) * zVal y.2 =
          c * (φD x.1 y.1 + zVal x.2 * zVal y.2)
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
      (fun x y₁ y₂ ↦ by
        change φD x.1 (y₁.1 + y₂.1) + zVal x.2 * zVal (y₁.2 + y₂.2) =
          (φD x.1 y₁.1 + zVal x.2 * zVal y₁.2) + (φD x.1 y₂.1 + zVal x.2 * zVal y₂.2)
        simp only [map_add]; ring)
      (fun c x y ↦ by
        change φD x.1 (c • y.1) + zVal x.2 * zVal (c • y.2) =
          c * (φD x.1 y.1 + zVal x.2 * zVal y.2)
        simp only [map_smul, smul_eq_mul]; ring)
  have hbij : Function.Bijective Ψ := by
    have hinj : Function.Injective Ψ := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun ⟨d, z⟩ h ↦ by
      have hd : d = 0 := φD.toLinearEquiv.injective <| LinearMap.ext fun d' ↦ by
        change φD d d' = φD 0 d'
        rw [map_zero, LinearMap.zero_apply]
        simpa [Ψ, zVal] using LinearMap.congr_fun h (d', 0)
      have hz : z = 0 := (BilAlg.toVal mZ).injective <| by
        have h1 := LinearMap.congr_fun h (0, BilAlg.ofVal mZ 1)
        simpa [Ψ, hd, zVal] using h1
      exact Prod.ext hd hz
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩
  let ev : BimoduleEquiv ℚ A (leftMul ℚ A) (rightMul ℚ A) (coregLeft ℚ A) (coregRight ℚ A) :=
    { toLinearEquiv := LinearEquiv.ofBijective Ψ hbij
      map_left' := fun a₁ a₂ ↦ LinearMap.ext fun a₃ ↦ by
        have h1 := LinearMap.congr_fun (φD.map_left a₁.1 a₂.1) a₃.1
        have hz1 : zVal (a₁.2 * a₂.2) = 0 := rfl
        have hz2 : zVal (a₁.2 * a₃.2) = 0 := rfl
        simp only [Ψ, leftMul_apply, coregLeft_apply]
        change φD (a₁.1 * a₂.1) a₃.1 + zVal (a₁.2 * a₂.2) * zVal a₃.2 =
          φD a₂.1 (a₁.1 * a₃.1) + zVal a₂.2 * zVal (a₁.2 * a₃.2)
        rw [hz1, hz2, zero_mul, mul_zero, add_zero, add_zero]
        simpa [leftMul_apply, coregLeft_apply] using h1
      map_right' := fun a₁ a₂ ↦ LinearMap.ext fun a₃ ↦ by
        have h1 := LinearMap.congr_fun (φD.map_right a₁.1 a₂.1) a₃.1
        have hz1 : zVal (a₂.2 * a₁.2) = 0 := rfl
        have hz2 : zVal (a₁.2 * a₃.2 - a₃.2 * a₁.2) = 0 := by
          rw [map_sub]; exact sub_self 0
        simp only [Ψ, rightMul_apply, coregRight_apply]
        change φD (a₂.1 * a₁.1) a₃.1 + zVal (a₂.2 * a₁.2) * zVal a₃.2 =
          φD a₂.1 (a₁.1 * a₃.1 - a₃.1 * a₁.1) + zVal a₂.2 * zVal (a₁.2 * a₃.2 - a₃.2 * a₁.2)
        rw [hz1, hz2, zero_mul, mul_zero, add_zero, add_zero]
        simpa [rightMul_apply, coregRight_apply] using h1 }
  have hnc : ∃ x y : A, x * y ≠ y * x := by
    let π₂ : CoalgDual Δ := BilAlg.ofVal (comulDualMul Δ)
      (LinearMap.snd ℚ ℚ ℚ ∘ₗ (BilAlg.toVal (lambda21Bil ℚ)).toLinearMap)
    refine ⟨((Lambda21.e₀ ℚ, 0), 0), ((0, π₂), 0), fun h ↦ ?_⟩
    have h2 : (mD (Lambda21.e₀ ℚ, 0) (0, π₂)).2 (Lambda21.e₀ ℚ) =
        (mD (0, π₂) (Lambda21.e₀ ℚ, 0)).2 (Lambda21.e₀ ℚ) :=
      congrArg (fun p : A ↦ p.1.2 (Lambda21.e₀ ℚ)) h
    simp only [mD, crossedBil_apply, mul_zero, zero_mul, map_zero, zero_add,
      add_zero, coregLeftDual_apply, coregRightDual_apply, sub_self] at h2
    change π₂ (Lambda21.e₀ ℚ * Lambda21.e₀ ℚ) = 0 at h2
    rw [Lambda21.e₀_mul_e₀] at h2
    exact one_ne_zero h2
  refine ⟨A, inferInstance, inferInstance, inferInstance, hdimA, hnc, ⟨ev⟩, ?_⟩
  rintro ⟨B, hnd, hskew, -⟩
  have heven := even_finrank_of_nondegenerate_skewSymmetric hnd hskew
  rw [hdimA] at heven; exact absurd heven (by decide)

end Papers.arxiv_2412_20028
