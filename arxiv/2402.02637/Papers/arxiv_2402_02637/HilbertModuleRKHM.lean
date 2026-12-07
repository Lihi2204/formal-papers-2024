module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuka Hashimoto, Masahiro Ikeda, Hachem
   Kadri, "$C^*$-Algebraic Machine Learning: Moving in a New Direction", arXiv:2402.02637 (v2),
   https://arxiv.org/abs/2402.02637. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02637.CStarPrelims
public import Papers.arxiv_2402_02637.HilbertCStarModule
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Finsupp.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Reproducing Kernel Hilbert $C^*$-Modules

This module formalizes the reproducing kernel Hilbert $C^*$-module (RKHM) construction of
Hashimoto, Ikeda, and Kadri (`arXiv:2402.02637v2`) on canonical `Mathlib` carriers under standard
Lean axioms:

- **$\mathcal{A}$-valued positive definite kernels and RKHMs**: formalizes `IsCStarPosDefKernel`,
  pushforward along arbitrary unital $*$-homomorphisms (`IsCStarPosDefKernel.map_starAlgHom`),
  the feature map `featureMap`, the pre-RKHM `PreRKHM` as the quotient of finitely supported
  $\mathcal{A}$-valued combinations by kernel-evaluation nullity, its Hilbert $C^*$-module
  completion `RKHMModule`, the reproducing property $\langle \phi(x), v \rangle = v(x)$,
  injectivity of point evaluation, and functorial / isometric inclusion of RKHMs under unital
  $*$-homomorphisms and $C^*$-subalgebra embeddings (`rkhmMapStarAlgHom`, `rkhmMapSubalgebra`).
-/
public section

open scoped ComplexOrder

namespace Papers.arxiv_2402_02637

/-! ### $\mathcal{A}$-Valued Positive Definite Kernels -/

section PosDefKernels

/-- The sum of two positive elements in a $C^*$-algebra is positive. -/
theorem isPositiveElem_add {A : Type*} [CStarAlgebra A] {a b : A}
    (ha : IsPositiveElem a) (hb : IsPositiveElem b) :
    IsPositiveElem (a + b) := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  rw [isPositiveElem_iff_spectralNonneg] at ha hb ⊢
  exact add_nonneg ha hb
/-- A finite sum of positive elements in a $C^*$-algebra is positive. -/
theorem isPositiveElem_sum {A ι : Type*} [CStarAlgebra A] (s : Finset ι) {f : ι → A}
    (hf : ∀ i ∈ s, IsPositiveElem (f i)) :
    IsPositiveElem (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isPositiveElem_iff.mpr ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPositiveElem_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- An $\mathcal{A}$-valued map $k : \mathcal{X} \times \mathcal{X} \to \mathcal{A}$ is a
**positive definite kernel** if $k(x, y) = k(y, x)^*$ for all $x, y \in \mathcal{X}$ and
$\sum_{i, j} c_i^* k(x_i, x_j) c_j \ge_{\mathcal{A}} 0$ for all finite families
$(c_i) \subset \mathcal{A}$ and $(x_i) \subset \mathcal{X}$. -/
def IsCStarPosDefKernel {X A : Type*} [CStarAlgebra A] (k : X → X → A) : Prop :=
  (∀ x y : X, k x y = star (k y x)) ∧
  (∀ {ι : Type} (s : Finset ι) (c : ι → A) (x : ι → X),
    IsPositiveElem (∑ i ∈ s, ∑ j ∈ s, star (c i) * k (x i) (x j) * c j))
private lemma sum_pos_of_fin {X A ι : Type*} [CStarAlgebra A] {k : X → X → A}
    (hfin : ∀ (n : ℕ) (c : Fin n → A) (x : Fin n → X),
      IsPositiveElem (∑ i : Fin n, ∑ j : Fin n, star (c i) * k (x i) (x j) * c j))
    (s : Finset ι) (c : ι → A) (x : ι → X) :
    IsPositiveElem (∑ i ∈ s, ∑ j ∈ s, star (c i) * k (x i) (x j) * c j) := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  have hsum : (∑ i ∈ s, ∑ j ∈ s, star (c i) * k (x i) (x j) * c j) =
      ∑ a : Fin s.card, ∑ b : Fin s.card, star (c (e a)) * k (x (e a)) (x (e b)) * c (e b) := by
    rw [← Finset.sum_coe_sort s (fun i ↦ ∑ j ∈ s, star (c i) * k (x i) (x j) * c j),
      ← Equiv.sum_comp e (fun i : s ↦ ∑ j ∈ s, star (c i) * k (x i) (x j) * c j)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_coe_sort s (fun j ↦ star (c (e a)) * k (x (e a)) (x j) * c j),
      ← Equiv.sum_comp e (fun j : s ↦ star (c (e a)) * k (x (e a)) (x j) * c j)]
  rw [hsum]; exact hfin s.card (fun a ↦ c (e a)) (fun a ↦ x (e a))
/-- Equivalence between `IsCStarPosDefKernel` and the `Fin n`-indexed formulation. -/
theorem isCStarPosDefKernel_iff_fin {X A : Type*} [CStarAlgebra A] (k : X → X → A) :
    IsCStarPosDefKernel k ↔
      (∀ x y : X, k x y = star (k y x)) ∧
      (∀ (n : ℕ) (c : Fin n → A) (x : Fin n → X),
        IsPositiveElem (∑ i : Fin n, ∑ j : Fin n, star (c i) * k (x i) (x j) * c j)) :=
  ⟨fun ⟨hs, hp⟩ ↦ ⟨hs, fun _ c x ↦ hp Finset.univ c x⟩,
   fun ⟨hs, hf⟩ ↦ ⟨hs, fun s c x ↦ sum_pos_of_fin hf s c x⟩⟩
/-- Conjugate symmetry of an $\mathcal{A}$-valued positive definite kernel. -/
theorem IsCStarPosDefKernel.symm {X A : Type*} [CStarAlgebra A] {k : X → X → A}
    (hk : IsCStarPosDefKernel k) (x y : X) :
    k x y = star (k y x) := hk.1 x y
/-- Universe-polymorphic quadratic-form positivity over any finite index set. -/
theorem IsCStarPosDefKernel.sum_pos {X A ι : Type*} [CStarAlgebra A] {k : X → X → A}
    (hk : IsCStarPosDefKernel k) (s : Finset ι) (c : ι → A) (x : ι → X) :
    IsPositiveElem (∑ i ∈ s, ∑ j ∈ s, star (c i) * k (x i) (x j) * c j) :=
  sum_pos_of_fin ((isCStarPosDefKernel_iff_fin k).mp hk).2 s c x
/-- Every diagonal value $k(x, x)$ of an $\mathcal{A}$-valued positive definite kernel is
positive in $\mathcal{A}$. -/
theorem IsCStarPosDefKernel.diag_isPositiveElem {X A : Type*} [CStarAlgebra A] {k : X → X → A}
    (hk : IsCStarPosDefKernel k) (x : X) :
    IsPositiveElem (k x x) := by
  have h := hk.sum_pos ({()} : Finset Unit) (fun _ ↦ (1 : A)) (fun _ ↦ x)
  simpa using h
/-- Any finite Gram kernel $k(x, y) = \sum_{r \in R} g_r(x)^* g_r(y)$ with values in a
$C^*$-algebra $\mathcal{A}$ is positive definite. -/
theorem isCStarPosDefKernel_gram {X A ι₀ : Type*} [CStarAlgebra A]
    (R : Finset ι₀) (g : ι₀ → X → A) :
    IsCStarPosDefKernel (fun x y ↦ ∑ r ∈ R, star (g r x) * g r y) := by
  refine ⟨fun x y ↦ ?_, fun s c x ↦ ?_⟩
  · simp [star_sum]
  · have hrewrite :
        (∑ i ∈ s, ∑ j ∈ s, star (c i) * (∑ r ∈ R, star (g r (x i)) * g r (x j)) * c j) =
          ∑ r ∈ R, star (∑ i ∈ s, g r (x i) * c i) * (∑ j ∈ s, g r (x j) * c j) := by
      calc (∑ i ∈ s, ∑ j ∈ s, star (c i) * (∑ r ∈ R, star (g r (x i)) * g r (x j)) * c j)
          = ∑ i ∈ s, ∑ r ∈ R, ∑ j ∈ s, star (c i) * (star (g r (x i)) * g r (x j)) * c j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
        _ = ∑ r ∈ R, ∑ i ∈ s, ∑ j ∈ s, star (c i) * (star (g r (x i)) * g r (x j)) * c j :=
              Finset.sum_comm
        _ = ∑ r ∈ R, star (∑ i ∈ s, g r (x i) * c i) * (∑ j ∈ s, g r (x j) * c j) := by
              simp only [Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, mul_assoc]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hrewrite]
    exact isPositiveElem_sum R fun r _ ↦ isPositiveElem_star_mul_self (A := A) _
/-- The sum of two $\mathcal{A}$-valued positive definite kernels is positive definite. -/
theorem IsCStarPosDefKernel.add {X A : Type*} [CStarAlgebra A] {k₁ k₂ : X → X → A}
    (hk₁ : IsCStarPosDefKernel k₁) (hk₂ : IsCStarPosDefKernel k₂) :
    IsCStarPosDefKernel (fun x y ↦ k₁ x y + k₂ x y) := by
  refine ⟨fun x y ↦ by simp [hk₁.symm x y, hk₂.symm x y], fun s c x ↦ ?_⟩
  have hsplit :
      (∑ i ∈ s, ∑ j ∈ s, star (c i) * (k₁ (x i) (x j) + k₂ (x i) (x j)) * c j) =
        (∑ i ∈ s, ∑ j ∈ s, star (c i) * k₁ (x i) (x j) * c j) +
        (∑ i ∈ s, ∑ j ∈ s, star (c i) * k₂ (x i) (x j) * c j) := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [hsplit]
  exact isPositiveElem_add (hk₁.sum_pos s c x) (hk₂.sum_pos s c x)
/-- Every complex-valued positive definite kernel lifts via `algebraMap ℂ A` to an
$\mathcal{A}$-valued positive definite kernel in any $C^*$-algebra $\mathcal{A}$. -/
theorem IsCStarPosDefKernel.map_algebraMap_complex {X A : Type*} [CStarAlgebra A]
    {k : X → X → ℂ} (hk : IsCStarPosDefKernel k) :
    IsCStarPosDefKernel (fun x y ↦ algebraMap ℂ A (k x y)) := by
  rw [isCStarPosDefKernel_iff_fin]
  refine ⟨fun x y ↦ ?_, fun n c x ↦ ?_⟩
  · rw [hk.symm x y]
    simp [Algebra.algebraMap_eq_smul_one]
  · let eCLM : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ]
        (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
      Matrix.toEuclideanCLM
    let M : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ k (x i) (x j)
    let T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := eCLM M
    have hTpos : T.IsPositive := by
      refine (ContinuousLinearMap.isPositive_iff_complex T).mpr fun v ↦ ?_
      have hquad : @inner ℂ (EuclideanSpace ℂ (Fin n)) _ (T v) v =
          ∑ i : Fin n, ∑ j : Fin n, star (v.ofLp i) * k (x i) (x j) * v.ofLp j := by
        have h1 : @inner ℂ (EuclideanSpace ℂ (Fin n)) _ (T v) v =
            ∑ j : Fin n, v.ofLp j * star (∑ i : Fin n, k (x j) (x i) * v.ofLp i) :=
          EuclideanSpace.inner_eq_star_dotProduct (T v) v
        rw [h1]
        simp only [star_sum, star_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hsymm : star (k (x j) (x i)) = k (x i) (x j) := (hk.symm (x i) (x j)).symm
        rw [hsymm]
        ring
      obtain ⟨d, hd⟩ := isPositiveElem_iff.mp (hk.sum_pos Finset.univ (fun i ↦ v.ofLp i) x)
      have hreal : @inner ℂ (EuclideanSpace ℂ (Fin n)) _ (T v) v =
          ((Complex.normSq d : ℝ) : ℂ) := by
        rw [hquad, hd, RCLike.star_def, mul_comm, Complex.mul_conj]
      rw [hreal]
      exact ⟨by simp, by simp [Complex.normSq_nonneg d]⟩
    obtain ⟨S, hS⟩ :=
      isPositiveElem_iff.mp ((continuousLinearMap_isPositiveElem_iff T).mpr hTpos)
    obtain ⟨B, hM⟩ : ∃ B : Matrix (Fin n) (Fin n) ℂ, M = star B * B := by
      refine ⟨eCLM.symm S, ?_⟩
      have h1 : eCLM.symm T = eCLM.symm (star S * S) := congrArg eCLM.symm hS
      rw [map_mul, map_star] at h1
      simpa [T] using h1
    have hentry : ∀ i j : Fin n, k (x i) (x j) = ∑ l : Fin n, star (B l i) * B l j := fun i j ↦ by
      have h := congrFun (congrFun hM i) j
      simpa [M, Matrix.mul_apply, Matrix.star_apply] using h
    have hrewrite :
        (∑ i : Fin n, ∑ j : Fin n, star (c i) * algebraMap ℂ A (k (x i) (x j)) * c j) =
          ∑ l : Fin n,
            star (∑ i : Fin n, algebraMap ℂ A (B l i) * c i) *
              (∑ j : Fin n, algebraMap ℂ A (B l j) * c j) := by
      have hstar_alg : ∀ z : ℂ, algebraMap ℂ A (star z) = star (algebraMap ℂ A z) := fun z ↦ by
        simp [Algebra.algebraMap_eq_smul_one]
      calc (∑ i : Fin n, ∑ j : Fin n, star (c i) * algebraMap ℂ A (k (x i) (x j)) * c j)
          = ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n,
              star (c i) * (star (algebraMap ℂ A (B l i)) * (algebraMap ℂ A (B l j) * c j)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [hentry, map_sum, map_mul, hstar_alg, Finset.mul_sum, Finset.sum_mul,
                mul_assoc]
              exact Finset.sum_comm
        _ = ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              star (c i) * (star (algebraMap ℂ A (B l i)) * (algebraMap ℂ A (B l j) * c j)) :=
              Finset.sum_comm
        _ = ∑ l : Fin n,
              star (∑ i : Fin n, algebraMap ℂ A (B l i) * c i) *
                (∑ j : Fin n, algebraMap ℂ A (B l j) * c j) := by
              simp only [Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, mul_assoc]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hrewrite]
    exact isPositiveElem_sum Finset.univ fun l _ ↦ isPositiveElem_star_mul_self (A := A) _
/-- Pushing forward a Gram kernel along a unital $*$-homomorphism
$\varphi : \mathcal{A}_1 \to^\star \mathcal{A}_2$ yields an $\mathcal{A}_2$-valued positive
definite kernel. -/
theorem isCStarPosDefKernel_map_starAlgHom_gram {X A₁ A₂ ι₀ : Type*}
    [CStarAlgebra A₁] [CStarAlgebra A₂]
    (φ : A₁ →⋆ₐ[ℂ] A₂) (R : Finset ι₀) (g : ι₀ → X → A₁) :
    IsCStarPosDefKernel (fun x y ↦ φ (∑ r ∈ R, star (g r x) * g r y)) := by
  have heq : (fun x y ↦ φ (∑ r ∈ R, star (g r x) * g r y)) =
      fun x y ↦ ∑ r ∈ R, star (φ (g r x)) * φ (g r y) := by
    ext x y
    simp [map_sum, map_mul, map_star]
  rw [heq]
  exact isCStarPosDefKernel_gram R (fun r x ↦ φ (g r x))
/-- Pushing forward an $\mathcal{A}_1$-valued positive definite kernel along a surjective unital
$*$-homomorphism $\varphi : \mathcal{A}_1 \to^\star \mathcal{A}_2$ yields an $\mathcal{A}_2$-valued
positive definite kernel. -/
theorem IsCStarPosDefKernel.map_starAlgHom_of_surjective {X A₁ A₂ : Type*}
    [CStarAlgebra A₁] [CStarAlgebra A₂] {k : X → X → A₁}
    (hk : IsCStarPosDefKernel k) (φ : A₁ →⋆ₐ[ℂ] A₂) (hsurj : Function.Surjective φ) :
    IsCStarPosDefKernel (fun x y ↦ φ (k x y)) := by
  refine ⟨fun x y ↦ by dsimp only; rw [hk.symm x y, map_star], fun s c x ↦ ?_⟩
  choose b hb using fun i ↦ hsurj (c i)
  obtain ⟨d, hd⟩ := isPositiveElem_iff.mp (hk.sum_pos s b x)
  refine isPositiveElem_iff.mpr ⟨φ d, ?_⟩
  have hsum :
      (∑ i ∈ s, ∑ j ∈ s, star (c i) * φ (k (x i) (x j)) * c j) =
        φ (∑ i ∈ s, ∑ j ∈ s, star (b i) * k (x i) (x j) * b j) := by
    simp [← hb, map_sum, map_mul, map_star]
  rw [hsum, hd, map_mul, map_star]

/-- Pushing forward an $\mathcal{A}_1$-valued positive definite kernel along an arbitrary unital
$*$-homomorphism $\varphi : \mathcal{A}_1 \to^\star \mathcal{A}_2$ yields an $\mathcal{A}_2$-valued
positive definite kernel. -/
theorem IsCStarPosDefKernel.map_starAlgHom {X A₁ A₂ : Type*}
    [CStarAlgebra A₁] [CStarAlgebra A₂] {k : X → X → A₁}
    (hk : IsCStarPosDefKernel k) (φ : A₁ →⋆ₐ[ℂ] A₂) :
    IsCStarPosDefKernel (fun x y ↦ φ (k x y)) := by
  rw [isCStarPosDefKernel_iff_fin]
  refine ⟨fun x y ↦ by rw [hk.symm x y, map_star], fun n c x ↦ ?_⟩
  let _ := CStarAlgebra.spectralOrder A₁
  have _ := CStarAlgebra.spectralOrderedRing A₁
  let _ := CStarAlgebra.spectralOrder A₂
  have _ := CStarAlgebra.spectralOrderedRing A₂
  let M : CStarMatrix (Fin n) (Fin n) A₁ := CStarMatrix.ofMatrix (fun i j ↦ k (x i) (x j))
  have hM : 0 ≤ M := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro b
    exact (isPositiveElem_iff_spectralNonneg _).mp (hk.sum_pos Finset.univ b x)
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  let R₂ : CStarMatrix (Fin n) (Fin n) A₂ := R.map φ
  let M₂ : CStarMatrix (Fin n) (Fin n) A₂ := M.map φ
  have hM₂_eq : M₂ = star R₂ * R₂ := by
    ext i j
    have hij := congrArg (fun Z : CStarMatrix (Fin n) (Fin n) A₁ ↦ φ (Z i j)) hR
    simpa [M₂, R₂, CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum, map_mul, map_star]
      using hij
  have hM₂ : 0 ≤ M₂ := by
    rw [hM₂_eq]
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr ⟨R₂, rfl⟩
  have hsum : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (c i) * M₂ i j * c j :=
    CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM₂ c
  exact (isPositiveElem_iff_spectralNonneg _).mpr hsum

end PosDefKernels

/-! ### Pre-RKHM and Reproducing Kernel Hilbert $C^*$-Module Construction -/

section RKHMConstruction

/-- The feature map $\phi : \mathcal{X} \to \mathcal{A}^{\mathcal{X}}$ associated with an
$\mathcal{A}$-valued kernel $k$, given by $\phi(x)(y) = k(y, x)$. -/
def featureMap {X A : Type*} (k : X → X → A) (x : X) : X → A :=
  fun y ↦ k y x
/-- Evaluation of the feature map $\phi(x)$ at $y$: $\phi(x)(y) = k(y, x)$. -/
@[simp]
theorem featureMap_apply {X A : Type*} (k : X → X → A) (x y : X) : featureMap k x y = k y x := by
  unfold featureMap; rfl
/-- Evaluation of a finitely supported formal right-$\mathcal{A}$-linear combination
$\sum_{x} \phi(x) f(x)$ at $y \in \mathcal{X}$. -/
def evalFinsupp {X A : Type*} [NonUnitalNonAssocSemiring A] (k : X → X → A)
    (f : X →₀ A) (y : X) : A :=
  f.sum fun x a ↦ k y x * a
/-- Evaluation of the zero combination vanishes identically. -/
@[simp]
theorem evalFinsupp_zero {X A : Type*} [NonUnitalNonAssocSemiring A] (k : X → X → A) (y : X) :
    evalFinsupp k 0 y = 0 := by simp [evalFinsupp]
/-- Additivity of `evalFinsupp`. -/
theorem evalFinsupp_add {X A : Type*} [NonUnitalSemiring A] (k : X → X → A) (f g : X →₀ A) (y : X) :
    evalFinsupp k (f + g) y = evalFinsupp k f y + evalFinsupp k g y :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])
/-- Right $\mathcal{A}^{\mathrm{op}}$-linearity of `evalFinsupp`. -/
theorem evalFinsupp_op_smul {X A : Type*} [Semiring A]
    (k : X → X → A) (c : Aᵐᵒᵖ) (f : X →₀ A) (y : X) :
    evalFinsupp k (c • f) y = evalFinsupp k f y * MulOpposite.unop c := by
  unfold evalFinsupp
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  simp only [Finsupp.sum, MulOpposite.smul_eq_mul_unop, ← mul_assoc, Finset.sum_mul]
/-- Evaluation of a single generator `Finsupp.single x a`. -/
theorem evalFinsupp_single {X A : Type*} [Semiring A] (k : X → X → A) (x : X) (a : A) (y : X) :
    evalFinsupp k (Finsupp.single x a) y = k y x * a :=
  Finsupp.sum_single_index (by simp)
/-- The right-$\mathcal{A}$-submodule of finitely supported combinations
$f : \mathcal{X} \to_0 \mathcal{A}$
whose induced function $y \mapsto \sum_x k(y, x) f(x)$ vanishes identically. -/
noncomputable def rkhmNullSubmodule {X A : Type*} [CStarAlgebra A] (k : X → X → A) :
    Submodule Aᵐᵒᵖ (X →₀ A) where
  carrier := {f | ∀ y : X, evalFinsupp k f y = 0}
  zero_mem' y := evalFinsupp_zero k y
  add_mem' {f g} hf hg y := by rw [evalFinsupp_add, hf y, hg y, add_zero]
  smul_mem' c {f} hf y := by rw [evalFinsupp_op_smul, hf y, zero_mul]
/-- Membership characterization for `rkhmNullSubmodule`. -/
@[simp]
theorem mem_rkhmNullSubmodule {X A : Type*} [CStarAlgebra A] (k : X → X → A) (f : X →₀ A) :
    f ∈ rkhmNullSubmodule k ↔ ∀ y : X, evalFinsupp k f y = 0 := Iff.rfl
/-- The **pre-RKHM** $\mathcal{M}_{k,0}$ associated with an $\mathcal{A}$-valued positive definite
kernel $k$, constructed as the quotient of finitely supported $\mathcal{A}$-valued combinations
by kernel-evaluation nullity. -/
structure PreRKHM {X A : Type*} [CStarAlgebra A] {k : X → X → A}
    (_hk : IsCStarPosDefKernel k) : Type _ where
  /-- Constructor wrapping a quotient class modulo kernel-evaluation nullity. -/
  ofQuot ::
  /-- Underlying quotient class modulo kernel-evaluation nullity. -/
  toQuotient : (X →₀ A) ⧸ rkhmNullSubmodule k
/-- Ring homomorphism embedding $\mathbb{C}$ into the center of $\mathcal{A}^{\mathrm{op}}$. -/
@[expose]
def opAlgebraMap (A : Type*) [CStarAlgebra A] : ℂ →+* Aᵐᵒᵖ where
  toFun z := MulOpposite.op (algebraMap ℂ A z)
  map_one' := by simp
  map_mul' z₁ z₂ := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, map_mul]
    rw [Algebra.commutes]
  map_zero' := by simp
  map_add' z₁ z₂ := by simp

namespace PreRKHM

section Algebraic

variable {X A : Type*} [CStarAlgebra A] {k : X → X → A} {hk : IsCStarPosDefKernel k}

/-- Equivalence between `PreRKHM hk` and the quotient module `(X →₀ A) ⧸ rkhmNullSubmodule k`. -/
@[expose]
noncomputable def quotEquiv : PreRKHM hk ≃ ((X →₀ A) ⧸ rkhmNullSubmodule k) where
  toFun := PreRKHM.toQuotient
  invFun := PreRKHM.ofQuot
  left_inv u := by cases u; rfl
  right_inv _ := rfl
/-- Additive commutative group structure on `PreRKHM hk` transferred from the quotient. -/
noncomputable abbrev quotAddCommGroup : AddCommGroup (PreRKHM hk) :=
  (quotEquiv (hk := hk)).addCommGroup

attribute [local instance] quotAddCommGroup

noncomputable instance instSMulOpposite : SMul Aᵐᵒᵖ (PreRKHM hk) where
  smul c u := ⟨c • u.toQuotient⟩
/-- Left `Aᵐᵒᵖ`-module structure on `PreRKHM hk`. -/
noncomputable abbrev quotModuleOpposite : Module Aᵐᵒᵖ (PreRKHM hk) where
  toSMul := instSMulOpposite
  one_smul u := by cases u; exact congrArg PreRKHM.ofQuot (one_smul _ _)
  mul_smul c d u := by cases u; exact congrArg PreRKHM.ofQuot (mul_smul _ _ _)
  smul_zero _ := by
    unfold quotAddCommGroup quotEquiv
    exact congrArg PreRKHM.ofQuot (smul_zero _)
  smul_add c u v := by cases u; cases v; exact congrArg PreRKHM.ofQuot (smul_add _ _ _)
  add_smul c d u := by cases u; exact congrArg PreRKHM.ofQuot (add_smul _ _ _)
  zero_smul u := by cases u; exact congrArg PreRKHM.ofQuot (zero_smul _ _)

attribute [local instance] quotModuleOpposite

/-- Complex vector space structure on `PreRKHM hk` induced via `opAlgebraMap A`. -/
noncomputable abbrev quotModuleComplex : Module ℂ (PreRKHM hk) :=
  Module.compHom (PreRKHM hk) (opAlgebraMap A)
/-- Canonical quotient projection $f \mapsto [f]$ into `PreRKHM hk`. -/
noncomputable def mk (f : X →₀ A) : PreRKHM hk :=
  ⟨Submodule.Quotient.mk f⟩
/-- Induction principle for elements of `PreRKHM hk` via quotient representatives. -/
@[elab_as_elim]
theorem induction_on {motive : PreRKHM hk → Prop} (u : PreRKHM hk)
    (h : ∀ f : X →₀ A, motive (mk f)) :
    motive u := by
  rcases u with ⟨q⟩
  exact Quotient.inductionOn' q h
/-- Compatibility of `PreRKHM.mk` with scalar multiplication by $\mathcal{A}^{\mathrm{op}}$. -/
@[simp]
theorem mk_op_smul (c : Aᵐᵒᵖ) (f : X →₀ A) : (mk (c • f) : PreRKHM hk) = c • mk f := by
  unfold mk; rfl
/-- Function realization $u : \mathcal{X} \to \mathcal{A}$ of $u \in \mathcal{M}_{k,0}$. -/
noncomputable def toFun (u : PreRKHM hk) : X → A :=
  Quotient.liftOn' u.toQuotient (evalFinsupp k) fun f g hrel ↦ by
    ext y
    have hmem : -f + g ∈ rkhmNullSubmodule k :=
      (Submodule.Quotient.eq' (p := rkhmNullSubmodule k)).mp (Quotient.sound hrel)
    have h0 : evalFinsupp k (-f + g) y = 0 := hmem y
    have hsum : evalFinsupp k f y + evalFinsupp k (-f + g) y = evalFinsupp k g y := by
      rw [← evalFinsupp_add, add_neg_cancel_left]
    rwa [h0, add_zero] at hsum
/-- Evaluation of `PreRKHM.mk f` as a function $\mathcal{X} \to \mathcal{A}$. -/
@[simp]
theorem toFun_mk (f : X →₀ A) (y : X) : (mk f : PreRKHM hk).toFun y = evalFinsupp k f y := by
  unfold toFun mk; rfl
/-- Injectivity of `PreRKHM.toFun`. -/
theorem toFun_injective : Function.Injective (toFun (hk := hk)) := by
  intro u v huv
  induction u using induction_on with
  | h f =>
    induction v using induction_on with
    | h g =>
      apply congrArg PreRKHM.ofQuot
      apply (Submodule.Quotient.eq (rkhmNullSubmodule k)).mpr
      intro y
      have hfg : evalFinsupp k f y = evalFinsupp k g y := congrFun huv y
      have hadd : evalFinsupp k (f - g) y + evalFinsupp k g y = evalFinsupp k f y := by
        rw [← evalFinsupp_add, sub_add_cancel]
      have hsub := eq_sub_of_add_eq hadd
      rw [hfg, sub_self] at hsub
      exact hsub
/-- Extensionality for elements of `PreRKHM hk` via pointwise evaluation. -/
@[ext]
theorem ext {u v : PreRKHM hk} (h : ∀ y : X, u.toFun y = v.toFun y) : u = v :=
  toFun_injective (funext h)
/-- Compatibility of `PreRKHM.toFun` with the right $\mathcal{A}$-action. -/
@[simp]
theorem toFun_rightAct (u : PreRKHM hk) (c : A) (y : X) :
    (rightAct u c).toFun y = u.toFun y * c := by
  induction u using induction_on with
  | h f => exact evalFinsupp_op_smul k (MulOpposite.op c) f y

end Algebraic

end PreRKHM
/-- The feature vector $\phi(x) \in \mathcal{M}_{k,0}$ corresponding to $x \in \mathcal{X}$. -/
noncomputable def preFeature {X A : Type*} [CStarAlgebra A] {k : X → X → A}
    (hk : IsCStarPosDefKernel k) (x : X) : PreRKHM hk :=
  PreRKHM.mk (Finsupp.single x 1)
/-- The function realization of `preFeature hk x` is `featureMap k x = k(·, x)`. -/
@[simp]
theorem toFun_preFeature {X A : Type*} [CStarAlgebra A] {k : X → X → A}
    (hk : IsCStarPosDefKernel k) (x : X) :
    (preFeature hk x).toFun = featureMap k x := by
  ext y
  simp [preFeature, evalFinsupp_single]

/-! #### Pre-RKHM Inner Product and Normed Hilbert $C^*$-Module Structure -/

section PreRKHMInner

variable {X A : Type*} [CStarAlgebra A] {k : X → X → A}

/-- Sesquilinear form on finitely supported $\mathcal{A}$-valued combinations induced by $k$. -/
def finsuppInner (k : X → X → A) (f g : X →₀ A) : A :=
  f.sum fun x a ↦ g.sum fun y b ↦ star a * k x y * b
/-- Expansion of `finsuppInner` in terms of `evalFinsupp` on the second argument. -/
theorem finsuppInner_eq_sum_left (f g : X →₀ A) :
    finsuppInner k f g = f.sum fun x a ↦ star a * evalFinsupp k g x := by
  simp only [finsuppInner, evalFinsupp, Finsupp.sum, Finset.mul_sum, mul_assoc]
/-- Expansion of `finsuppInner` in terms of `evalFinsupp` on the first argument. -/
theorem finsuppInner_eq_sum_right (hk : IsCStarPosDefKernel k) (f g : X →₀ A) :
    finsuppInner k f g = g.sum fun y b ↦ star (evalFinsupp k f y) * b := by
  simp only [finsuppInner, evalFinsupp, Finsupp.sum, star_sum, star_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hk.symm x y, mul_assoc]
/-- Right additivity of `finsuppInner`. -/
theorem finsuppInner_add_right (f g₁ g₂ : X →₀ A) :
    finsuppInner k f (g₁ + g₂) = finsuppInner k f g₁ + finsuppInner k f g₂ := by
  simp only [finsuppInner_eq_sum_left, evalFinsupp_add, mul_add, Finsupp.sum,
    Finset.sum_add_distrib]
/-- Left additivity of `finsuppInner`. -/
theorem finsuppInner_add_left (hk : IsCStarPosDefKernel k) (f₁ f₂ g : X →₀ A) :
    finsuppInner k (f₁ + f₂) g = finsuppInner k f₁ g + finsuppInner k f₂ g := by
  simp only [finsuppInner_eq_sum_right hk, evalFinsupp_add, star_add, add_mul, Finsupp.sum,
    Finset.sum_add_distrib]
/-- Right $\mathcal{A}^{\mathrm{op}}$-linearity of `finsuppInner`. -/
theorem finsuppInner_op_smul_right (f g : X →₀ A) (c : Aᵐᵒᵖ) :
    finsuppInner k f (c • g) = finsuppInner k f g * MulOpposite.unop c := by
  simp only [finsuppInner_eq_sum_left, evalFinsupp_op_smul, ← mul_assoc, Finsupp.sum,
    Finset.sum_mul]
/-- The $\mathcal{A}$-valued inner product on `PreRKHM hk`, defined on generators by
$\langle \sum_i \phi(x_i) c_i, \sum_j \phi(y_j) d_j \rangle = \sum_{i, j} c_i^* k(x_i, y_j) d_j$. -/
noncomputable def preRKHMInner {hk : IsCStarPosDefKernel k} (u v : PreRKHM hk) : A :=
  Quotient.liftOn₂' u.toQuotient v.toQuotient (finsuppInner k) fun f₁ g₁ f₂ g₂ hf hg ↦ by
    have hf' : -f₁ + f₂ ∈ rkhmNullSubmodule k :=
      (Submodule.Quotient.eq' (p := rkhmNullSubmodule k)).mp (Quotient.sound hf)
    have hg' : -g₁ + g₂ ∈ rkhmNullSubmodule k :=
      (Submodule.Quotient.eq' (p := rkhmNullSubmodule k)).mp (Quotient.sound hg)
    have h0g : ∀ x, evalFinsupp k (-g₁ + g₂) x = 0 := fun x ↦ hg' x
    have h0f : ∀ y, evalFinsupp k (-f₁ + f₂) y = 0 := fun y ↦ hf' y
    have h1 : finsuppInner k f₁ (-g₁ + g₂) = 0 := by
      simp [finsuppInner_eq_sum_left, h0g]
    have h2 : finsuppInner k (-f₁ + f₂) g₂ = 0 := by
      simp [finsuppInner_eq_sum_right hk, h0f]
    calc finsuppInner k f₁ g₁
        = finsuppInner k f₁ g₁ + finsuppInner k f₁ (-g₁ + g₂) := by rw [h1, add_zero]
      _ = finsuppInner k f₁ g₂ := by rw [← finsuppInner_add_right, add_neg_cancel_left]
      _ = finsuppInner k f₁ g₂ + finsuppInner k (-f₁ + f₂) g₂ := by rw [h2, add_zero]
      _ = finsuppInner k f₂ g₂ := by rw [← finsuppInner_add_left hk, add_neg_cancel_left]
/-- Evaluation of `preRKHMInner` on quotient representatives. -/
@[simp]
theorem preRKHMInner_mk {hk : IsCStarPosDefKernel k} (f g : X →₀ A) :
    preRKHMInner (PreRKHM.mk f : PreRKHM hk) (PreRKHM.mk g) = finsuppInner k f g := by
  unfold preRKHMInner PreRKHM.mk; rfl
/-- Reproducing property on `PreRKHM hk`: $\langle \phi(x), v \rangle = v(x)$. -/
theorem preRKHMInner_preFeature_left (hk : IsCStarPosDefKernel k) (x : X) (v : PreRKHM hk) :
    preRKHMInner (preFeature hk x) v = v.toFun x := by
  induction v using PreRKHM.induction_on with
  | h g =>
    simp only [preFeature, preRKHMInner_mk, finsuppInner_eq_sum_left, PreRKHM.toFun_mk]
    rw [Finsupp.sum_single_index (by simp), star_one, one_mul]
/-- Feature-vector inner product $\langle \phi(x), \phi(y) \rangle = k(x, y)$. -/
theorem preRKHMInner_preFeature_preFeature (hk : IsCStarPosDefKernel k) (x y : X) :
    preRKHMInner (preFeature hk x) (preFeature hk y) = k x y := by
  rw [preRKHMInner_preFeature_left]
  simp
/-- Right $\mathcal{A}$-linearity of `preRKHMInner`. -/
theorem preRKHMInner_rightAct_right {hk : IsCStarPosDefKernel k} (u v : PreRKHM hk) (c : A) :
    preRKHMInner u (rightAct v c) = preRKHMInner u v * c := by
  induction u using PreRKHM.induction_on with
  | h f => induction v using PreRKHM.induction_on with
    | h g =>
      rw [rightAct_def, ← PreRKHM.mk_op_smul, preRKHMInner_mk, preRKHMInner_mk,
        finsuppInner_op_smul_right, MulOpposite.unop_op]
/-- Conjugate symmetry of `preRKHMInner`. -/
theorem preRKHMInner_symm {hk : IsCStarPosDefKernel k} (v u : PreRKHM hk) :
    preRKHMInner v u = star (preRKHMInner u v) := by
  induction u using PreRKHM.induction_on with
  | h f =>
    induction v using PreRKHM.induction_on with
    | h g =>
      simp only [preRKHMInner_mk, finsuppInner, Finsupp.sum, star_sum, star_mul,
        star_star, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hk.symm x y]
/-- Positivity of the self-inner product on `PreRKHM hk`. -/
theorem isPositiveElem_preRKHMInner_self {hk : IsCStarPosDefKernel k} (u : PreRKHM hk) :
    IsPositiveElem (preRKHMInner u u) := by
  induction u using PreRKHM.induction_on with
  | h f =>
    simp only [preRKHMInner_mk, finsuppInner, Finsupp.sum]
    exact hk.sum_pos f.support f id
/-- Left conjugate-$\mathcal{A}$-linearity of `preRKHMInner`. -/
theorem preRKHMInner_rightAct_left {hk : IsCStarPosDefKernel k} (u v : PreRKHM hk) (c : A) :
    preRKHMInner (rightAct u c) v = star c * preRKHMInner u v := by
  rw [preRKHMInner_symm, preRKHMInner_rightAct_right, star_mul, ← preRKHMInner_symm]

end PreRKHMInner

/-! #### `CStarModule` and Normed Structure on `PreRKHM` -/

section PreRKHMNormed

variable {X A : Type*} [CStarAlgebra A] {k : X → X → A} {hk : IsCStarPosDefKernel k}

noncomputable instance PreRKHM.instInnerOpposite : Inner Aᵐᵒᵖ (PreRKHM hk) where
  inner u v := MulOpposite.op (preRKHMInner u v)
/-- Agreement of `rightInner` on `PreRKHM hk` with `preRKHMInner`. -/
@[simp]
theorem PreRKHM.rightInner_eq_preRKHMInner (u v : PreRKHM hk) :
    rightInner (A := A) u v = preRKHMInner u v := by
  rw [rightInner_def]; rfl
/-- Norm structure on `PreRKHM hk` induced by `‖u‖ = √‖preRKHMInner u u‖`. -/
noncomputable abbrev PreRKHM.quotNorm : Norm (PreRKHM hk) where
  norm u := √‖preRKHMInner u u‖
private lemma finsuppInner_neg_right (f₁ f₂ : X →₀ A) :
    finsuppInner k f₁ (-f₂) = -finsuppInner k f₁ f₂ := by
  have h1 : finsuppInner k f₁ (f₂ + -f₂) = 0 := by simp [finsuppInner_eq_sum_left]
  rw [finsuppInner_add_right] at h1
  exact eq_neg_of_add_eq_zero_right h1
private lemma finsuppInner_neg_left (hk : IsCStarPosDefKernel k) (f₁ f₂ : X →₀ A) :
    finsuppInner k (-f₁) f₂ = -finsuppInner k f₁ f₂ := by
  have h1 : finsuppInner k (f₁ + -f₁) f₂ = 0 := by simp [finsuppInner_eq_sum_right hk]
  rw [finsuppInner_add_left hk] at h1
  exact eq_neg_of_add_eq_zero_right h1
section PreRKHMInstances

attribute [local instance] PreRKHM.quotAddCommGroup PreRKHM.quotModuleOpposite
  PreRKHM.quotModuleComplex PreRKHM.quotNorm

/-- `CStarModule Aᵐᵒᵖ` structure on `PreRKHM hk` via `PreRKHM.quotNorm`. -/
noncomputable abbrev PreRKHM.quotCStarModule [PartialOrder Aᵐᵒᵖ] [StarOrderedRing Aᵐᵒᵖ] :
    CStarModule Aᵐᵒᵖ (PreRKHM hk) where
  toInner := PreRKHM.instInnerOpposite
  inner_add_right {u v w} := by
    induction u using PreRKHM.induction_on with
    | h f =>
      induction v using PreRKHM.induction_on with
      | h g₁ =>
        induction w using PreRKHM.induction_on with
        | h g₂ =>
          unfold PreRKHM.mk PreRKHM.quotAddCommGroup PreRKHM.quotEquiv
          change MulOpposite.op (finsuppInner k f (g₁ + g₂)) =
            MulOpposite.op (finsuppInner k f g₁) + MulOpposite.op (finsuppInner k f g₂)
          rw [finsuppInner_add_right, MulOpposite.op_add]
  inner_self_nonneg {u} := by
    obtain ⟨d, hd⟩ := isPositiveElem_iff.mp (isPositiveElem_preRKHMInner_self u)
    refine CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr ⟨star (MulOpposite.op d), ?_⟩
    change MulOpposite.op (preRKHMInner u u) =
      star (star (MulOpposite.op d)) * star (MulOpposite.op d)
    rw [hd, star_star, MulOpposite.op_mul]; rfl
  inner_self {u} := by
    change MulOpposite.op (preRKHMInner u u) = 0 ↔ u = 0
    rw [MulOpposite.op_eq_zero_iff]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · apply PreRKHM.ext; intro x
      have hzero_fun : (0 : PreRKHM hk).toFun x = 0 := by
        unfold PreRKHM.toFun PreRKHM.quotAddCommGroup PreRKHM.quotEquiv
        exact evalFinsupp_zero k x
      rw [hzero_fun, ← preRKHMInner_preFeature_left hk x u]
      set a : A := preRKHMInner (preFeature hk x) u
      have hquad : ∀ c : A, IsPositiveElem (k x x - a * c - star c * star a) := fun c ↦ by
        have hpos := isPositiveElem_preRKHMInner_self (preFeature hk x - rightAct u c)
        induction u using PreRKHM.induction_on with
        | h g =>
          have hexp : preRKHMInner (preFeature hk x - rightAct (PreRKHM.mk g) c)
              (preFeature hk x - rightAct (PreRKHM.mk g) c) =
                k x x - a * c - star c * star a := by
            unfold preFeature PreRKHM.mk PreRKHM.quotAddCommGroup PreRKHM.quotEquiv preRKHMInner
            change finsuppInner k (Finsupp.single x 1 - MulOpposite.op c • g)
              (Finsupp.single x 1 - MulOpposite.op c • g) = k x x - a * c - star c * star a
            simp only [sub_eq_add_neg, finsuppInner_add_left hk, finsuppInner_add_right,
              finsuppInner_neg_right, finsuppInner_neg_left hk]
            have h11 : finsuppInner k (Finsupp.single x 1) (Finsupp.single x 1) = k x x :=
              preRKHMInner_preFeature_preFeature hk x x
            have h12 : finsuppInner k (Finsupp.single x 1) (MulOpposite.op c • g) = a * c := by
              rw [finsuppInner_op_smul_right, MulOpposite.unop_op]
              change preRKHMInner (preFeature hk x) (PreRKHM.mk g) * c = a * c
              rfl
            have h21 : finsuppInner k (MulOpposite.op c • g) (Finsupp.single x 1) =
                star c * star a := by
              change preRKHMInner (rightAct (PreRKHM.mk g) c) (preFeature hk x) =
                star c * star a
              rw [preRKHMInner_rightAct_left, preRKHMInner_symm (PreRKHM.mk g) (preFeature hk x)]
            have h22 : finsuppInner k (MulOpposite.op c • g) (MulOpposite.op c • g) = 0 := by
              change preRKHMInner (rightAct (PreRKHM.mk g : PreRKHM hk) c)
                (rightAct (PreRKHM.mk g : PreRKHM hk) c) = 0
              rw [preRKHMInner_rightAct_left, preRKHMInner_rightAct_right, h0, zero_mul,
                mul_zero]
            rw [h11, h12, h21, h22]; abel
          rwa [hexp] at hpos
      let _ := CStarAlgebra.spectralOrder A
      have _ := CStarAlgebra.spectralOrderedRing A
      have hnorm_zero : ‖a * star a‖ = 0 := by
        by_contra hne
        have hpos_norm : 0 < ‖a * star a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        let t : ℝ := (‖k x x‖ + 1) / (2 * ‖a * star a‖)
        have ht_pos : 0 < t := div_pos (by linarith [norm_nonneg (k x x)]) (by linarith)
        have hspec : (0 : A) ≤ k x x - (2 * t) • (a * star a) := by
          have hp := (isPositiveElem_iff_spectralNonneg _).mp (hquad (t • star a))
          have heq : k x x - a * (t • star a) - star (t • star a) * star a =
              k x x - (2 * t) • (a * star a) := by
            simp only [mul_smul_comm, star_smul, star_trivial, smul_mul_assoc, star_star,
              sub_sub]
            congr 1; rw [two_mul, add_smul]
          rwa [heq] at hp
        have hle : (2 * t) • (a * star a) ≤ k x x := sub_nonneg.mp hspec
        have hnn : (0 : A) ≤ (2 * t) • (a * star a) :=
          smul_nonneg (by linarith)
            ((isPositiveElem_iff_spectralNonneg _).mp (isPositiveElem_iff.mpr ⟨star a, by simp⟩))
        have hnorm_le : ‖(2 * t) • (a * star a)‖ ≤ ‖k x x‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hnn
        rw [norm_smul, Real.norm_of_nonneg (by linarith)] at hnorm_le
        have heq_val : 2 * t * ‖a * star a‖ = ‖k x x‖ + 1 := by
          dsimp [t]; field_simp [hne]
        linarith
      have ha_sq : ‖a‖ * ‖a‖ = 0 := by rw [← CStarRing.norm_self_mul_star, hnorm_zero]
      exact norm_eq_zero.mp (mul_self_eq_zero.mp ha_sq)
    · subst h0
      unfold PreRKHM.quotAddCommGroup PreRKHM.quotEquiv preRKHMInner
      change finsuppInner k 0 0 = 0
      simp only [finsuppInner, Finsupp.sum_zero_index]
  inner_op_smul_right {c u v} := by
    change MulOpposite.op (preRKHMInner u (c • v)) = c * MulOpposite.op (preRKHMInner u v)
    have hact : c • v = rightAct v (MulOpposite.unop c) := by simp [rightAct_def]
    rw [hact, preRKHMInner_rightAct_right, MulOpposite.op_mul, MulOpposite.op_unop]
  inner_smul_right_complex {z u v} := by
    change MulOpposite.op (preRKHMInner u (rightAct v (algebraMap ℂ A z))) =
      z • MulOpposite.op (preRKHMInner u v)
    rw [preRKHMInner_rightAct_right, ← Algebra.commutes z (preRKHMInner u v), ← Algebra.smul_def,
      MulOpposite.op_smul]
  star_inner u v := by
    change star (MulOpposite.op (preRKHMInner u v)) = MulOpposite.op (preRKHMInner v u)
    rw [preRKHMInner_symm v u, MulOpposite.op_star]
  norm_eq_sqrt_norm_inner_self _ := rfl

attribute [local instance] PreRKHM.quotCStarModule

noncomputable instance PreRKHM.instNormedAddCommGroup : NormedAddCommGroup (PreRKHM hk) :=
  let _ := CStarAlgebra.spectralOrder Aᵐᵒᵖ
  have _ := CStarAlgebra.spectralOrderedRing Aᵐᵒᵖ
  CStarModule.normedAddCommGroup Aᵐᵒᵖ (E := PreRKHM hk)
noncomputable instance PreRKHM.instModuleOpposite : Module Aᵐᵒᵖ (PreRKHM hk) :=
  PreRKHM.quotModuleOpposite (hk := hk)
noncomputable instance PreRKHM.instNormedSpaceComplex : NormedSpace ℂ (PreRKHM hk) where
  norm_smul_le c u := by
    let _ := CStarAlgebra.spectralOrder Aᵐᵒᵖ
    have _ := CStarAlgebra.spectralOrderedRing Aᵐᵒᵖ
    exact le_of_eq ((CStarModule.normedSpaceCore Aᵐᵒᵖ (E := PreRKHM hk)).norm_smul c u)
noncomputable instance PreRKHM.instCStarModule [PartialOrder Aᵐᵒᵖ] [StarOrderedRing Aᵐᵒᵖ] :
    CStarModule Aᵐᵒᵖ (PreRKHM hk) :=
  PreRKHM.quotCStarModule (hk := hk)

end PreRKHMInstances

/-- Definition of the Hilbert $C^*$-module norm on `PreRKHM hk`. -/
theorem PreRKHM.norm_def (u : PreRKHM hk) : ‖u‖ = √‖preRKHMInner u u‖ := by rfl
instance PreRKHM.instIsScalarTower : IsScalarTower ℂ Aᵐᵒᵖ (PreRKHM hk) where
  smul_assoc z c u := by
    have hz : z • c = MulOpposite.op (algebraMap ℂ A z) * c := by
      apply MulOpposite.unop_injective
      simp [Algebra.smul_def]
    rw [hz, mul_smul]
    rfl
instance PreRKHM.instSMulCommClass : SMulCommClass ℂ Aᵐᵒᵖ (PreRKHM hk) where
  smul_comm z c u := by
    change MulOpposite.op (algebraMap ℂ A z) • (c • u) =
      c • (MulOpposite.op (algebraMap ℂ A z) • u)
    rw [← mul_smul, ← mul_smul]
    congr 1
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
    rw [Algebra.commutes]
/-- Complex scalar multiplication on `PreRKHM hk` agrees with right action by `algebraMap ℂ A z`. -/
theorem PreRKHM.complex_smul_eq_rightAct (z : ℂ) (u : PreRKHM hk) :
    z • u = rightAct u (algebraMap ℂ A z) := rfl
/-- Additivity of `PreRKHM.mk`. -/
@[simp]
theorem PreRKHM.mk_add (f g : X →₀ A) :
    (PreRKHM.mk (f + g) : PreRKHM hk) = PreRKHM.mk f + PreRKHM.mk g := by
  unfold PreRKHM.mk; rfl
/-- `PreRKHM.mk 0 = 0`. -/
@[simp]
theorem PreRKHM.mk_zero : (PreRKHM.mk 0 : PreRKHM hk) = 0 := by
  unfold PreRKHM.mk; rfl
/-- Function realization of `0 : PreRKHM hk`. -/
@[simp]
theorem PreRKHM.toFun_zero (y : X) : (0 : PreRKHM hk).toFun y = 0 := by
  rw [show (0 : PreRKHM hk) = PreRKHM.mk 0 from PreRKHM.mk_zero.symm, PreRKHM.toFun_mk,
    evalFinsupp_zero]

/-- Pointwise additivity of `PreRKHM.toFun`. -/
@[simp]
theorem PreRKHM.toFun_add (u v : PreRKHM hk) (y : X) : (u + v).toFun y = u.toFun y + v.toFun y := by
  induction u using PreRKHM.induction_on with
  | h f =>
    induction v using PreRKHM.induction_on with
    | h g => rw [← PreRKHM.mk_add, PreRKHM.toFun_mk, PreRKHM.toFun_mk, PreRKHM.toFun_mk,
      evalFinsupp_add]
/-- Pointwise $\mathbb{C}$-linearity of `PreRKHM.toFun`. -/
@[simp]
theorem PreRKHM.toFun_smul (z : ℂ) (u : PreRKHM hk) (y : X) : (z • u).toFun y = z • u.toFun y := by
  rw [PreRKHM.complex_smul_eq_rightAct, PreRKHM.toFun_rightAct, ← Algebra.commutes z (u.toFun y),
    ← Algebra.smul_def]
/-- Finite right-$\mathcal{A}$-linear span representation in `PreRKHM hk`. -/
theorem PreRKHM.exists_finset_sum_rightAct (u : PreRKHM hk) : ∃ (s : Finset X) (c : X → A),
      u = ∑ x ∈ s, rightAct (preFeature hk x) (c x) := by
  induction u using PreRKHM.induction_on with
  | h f =>
    refine ⟨f.support, f, ?_⟩
    ext y
    have hsum_fun :
        (∑ i ∈ f.support, rightAct (preFeature hk i) (f i)).toFun y =
          ∑ i ∈ f.support, (rightAct (preFeature hk i) (f i)).toFun y := by
      classical
      induction f.support using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, PreRKHM.toFun_add, ih, Finset.sum_insert ha]
    rw [hsum_fun]
    simp [PreRKHM.toFun_mk, evalFinsupp, Finsupp.sum]
/-- Right additivity of `preRKHMInner`. -/
@[simp]
theorem preRKHMInner_add_right (u v w : PreRKHM hk) :
    preRKHMInner u (v + w) = preRKHMInner u v + preRKHMInner u w := by
  let _ := CStarAlgebra.spectralOrder Aᵐᵒᵖ
  have _ := CStarAlgebra.spectralOrderedRing Aᵐᵒᵖ
  exact rightInner_add_right (A := A) u v w
/-- Left additivity of `preRKHMInner`. -/
@[simp]
theorem preRKHMInner_add_left (u v w : PreRKHM hk) :
    preRKHMInner (u + v) w = preRKHMInner u w + preRKHMInner v w := by
  let _ := CStarAlgebra.spectralOrder Aᵐᵒᵖ
  have _ := CStarAlgebra.spectralOrderedRing Aᵐᵒᵖ
  exact rightInner_add_left (A := A) u v w
/-- Definiteness of `preRKHMInner`: $\langle u, u \rangle_{\mathcal{M}_k} = 0 \iff u = 0$. -/
@[simp]
theorem preRKHMInner_self_eq_zero_iff (u : PreRKHM hk) : preRKHMInner u u = 0 ↔ u = 0 := by
  let _ := CStarAlgebra.spectralOrder Aᵐᵒᵖ
  have _ := CStarAlgebra.spectralOrderedRing Aᵐᵒᵖ
  exact rightInner_self_eq_zero_iff (A := A) u
instance PreRKHM.instContinuousConstSMulOpposite : ContinuousConstSMul Aᵐᵒᵖ (PreRKHM hk) where
  continuous_const_smul c := by
    let _ := CStarAlgebra.spectralOrder Aᵐᵒᵖ
    have _ := CStarAlgebra.spectralOrderedRing Aᵐᵒᵖ
    let f : PreRKHM hk →ₗ[ℂ] PreRKHM hk :=
      { toFun := fun u ↦ c • u
        map_add' := fun u v ↦ smul_add c u v
        map_smul' := fun z u ↦ smul_comm c z u }
    exact (LinearMap.mkContinuous f ‖c‖ fun u ↦ by
      have heq : c • u = rightAct u (MulOpposite.unop c) := by simp [rightAct_def]
      rw [LinearMap.coe_mk, AddHom.coe_mk, heq]
      exact (norm_rightAct_le u (MulOpposite.unop c)).trans_eq (mul_comm _ _)).continuous
instance PreRKHM.instUniformContinuousConstSMulOpposite :
    UniformContinuousConstSMul Aᵐᵒᵖ (PreRKHM hk) :=
  uniformContinuousConstSMul_of_continuousConstSMul Aᵐᵒᵖ (PreRKHM hk)
/-- Bounded point evaluation $u \mapsto u(x)$ on `PreRKHM hk`. -/
noncomputable def preRKHMEvalCLM (hk : IsCStarPosDefKernel k) (x : X) : PreRKHM hk →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.toFun x
      map_add' := fun u v ↦ PreRKHM.toFun_add u v x
      map_smul' := fun z u ↦ PreRKHM.toFun_smul z u x }
    ‖preFeature hk x‖
    fun u ↦ by
      let _ := CStarAlgebra.spectralOrder Aᵐᵒᵖ
      have _ := CStarAlgebra.spectralOrderedRing Aᵐᵒᵖ
      change ‖u.toFun x‖ ≤ ‖preFeature hk x‖ * ‖u‖
      rw [← preRKHMInner_preFeature_left hk x u]
      exact norm_rightInner_le (A := A) (preFeature hk x) u
/-- Evaluation of `preRKHMEvalCLM` on `u : PreRKHM hk`. -/
@[simp]
theorem preRKHMEvalCLM_apply (hk : IsCStarPosDefKernel k) (x : X) (u : PreRKHM hk) :
    preRKHMEvalCLM hk x u = u.toFun x := by
  cases u; unfold preRKHMEvalCLM; rfl

end PreRKHMNormed

/-! #### Completion: The Reproducing Kernel Hilbert $C^*$-Module (RKHM) -/

section RKHMCompletion

/-- The **reproducing kernel Hilbert $\mathcal{A}$-module (RKHM)** $\mathcal{M}_k$ associated with
an $\mathcal{A}$-valued positive definite kernel $k$, defined as the Banach-space completion of
the pre-RKHM $\mathcal{M}_{k,0}$. -/
abbrev RKHMModule {X A : Type*} [CStarAlgebra A] {k : X → X → A}
    (hk : IsCStarPosDefKernel k) : Type _ :=
  UniformSpace.Completion (PreRKHM hk)

namespace RKHMModule

variable {X A : Type*} [CStarAlgebra A] {k : X → X → A} {hk : IsCStarPosDefKernel k}

/-- Canonical isometric embedding $\mathcal{M}_{k,0} \hookrightarrow \mathcal{M}_k$. -/
noncomputable def ofPre : PreRKHM hk →ₗᵢ[ℂ] RKHMModule hk := UniformSpace.Completion.toComplₗᵢ

/-- Coercion from `PreRKHM hk` to `RKHMModule hk` agrees with `RKHMModule.ofPre`. -/
@[simp]
theorem ofPre_eq_coe (u : PreRKHM hk) : ofPre u = (u : RKHMModule hk) := by
  cases u; unfold ofPre; rfl
/-- `RKHMModule.ofPre` preserves norms. -/
theorem norm_ofPre (u : PreRKHM hk) : ‖ofPre u‖ = ‖u‖ := UniformSpace.Completion.norm_coe u

/-- `RKHMModule.ofPre` intertwines the right $\mathcal{A}$-action. -/
theorem ofPre_rightAct (u : PreRKHM hk) (c : A) : ofPre (rightAct u c) = rightAct (ofPre u) c :=
  UniformSpace.Completion.coe_smul (MulOpposite.op c) u
instance instIsScalarTower : IsScalarTower ℂ Aᵐᵒᵖ (RKHMModule hk) where
  smul_assoc z c u := by
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (continuous_const_smul (z • c))
        ((continuous_const_smul z).comp (continuous_const_smul c))
    | ih u =>
      rw [← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_smul,
        ← UniformSpace.Completion.coe_smul, smul_assoc]
instance instSMulCommClass : SMulCommClass ℂ Aᵐᵒᵖ (RKHMModule hk) where
  smul_comm z c u := by
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq ((continuous_const_smul z).comp (continuous_const_smul c))
        ((continuous_const_smul c).comp (continuous_const_smul z))
    | ih u =>
      rw [← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_smul,
        ← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_smul, smul_comm]
/-- Auxiliary extension of `inner Aᵐᵒᵖ u ·` from `PreRKHM hk` to `RKHMModule hk`. -/
noncomputable def innerLeftAux (u : PreRKHM hk) : RKHMModule hk →L[ℂ] Aᵐᵒᵖ :=
  let _ := CStarAlgebra.spectralOrder Aᵐᵒᵖ
  have _ := CStarAlgebra.spectralOrderedRing Aᵐᵒᵖ
  (CStarModule.innerSL (A := Aᵐᵒᵖ) (E := PreRKHM hk) u).fromCompletion
/-- Value of `innerLeftAux` on embedded elements of `PreRKHM hk`. -/
@[simp]
theorem innerLeftAux_coe (u v : PreRKHM hk) : innerLeftAux u (v : RKHMModule hk) = inner Aᵐᵒᵖ u v :=
  ContinuousLinearMap.fromCompletion_apply_coe _ v
/-- Cauchy–Schwarz bound for `innerLeftAux`. -/
theorem norm_innerLeftAux_le (u : PreRKHM hk) (v : RKHMModule hk) :
    ‖innerLeftAux u v‖ ≤ ‖u‖ * ‖v‖ := by
  let _ := CStarAlgebra.spectralOrder Aᵐᵒᵖ
  have _ := CStarAlgebra.spectralOrderedRing Aᵐᵒᵖ
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le (by fun_prop)
      (continuous_const.mul (continuous_norm : Continuous (fun z : RKHMModule hk ↦ ‖z‖)))
  | ih v =>
    rw [innerLeftAux_coe, UniformSpace.Completion.norm_coe]
    exact CStarModule.norm_inner_le (PreRKHM hk) (x := u) (y := v)
/-- Auxiliary continuous conjugate-linear map `PreRKHM hk →L⋆[ℂ] (RKHMModule hk →L[ℂ] Aᵐᵒᵖ)`. -/
noncomputable def innerSLPre : PreRKHM hk →L⋆[ℂ] (RKHMModule hk →L[ℂ] Aᵐᵒᵖ) :=
  LinearMap.mkContinuous
    { toFun := innerLeftAux
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        let _ := CStarAlgebra.spectralOrder Aᵐᵒᵖ
        have _ := CStarAlgebra.spectralOrderedRing Aᵐᵒᵖ
        induction v using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
        | ih v =>
          simp only [add_apply, innerLeftAux_coe]
          change MulOpposite.op (preRKHMInner (u₁ + u₂) v) =
            MulOpposite.op (preRKHMInner u₁ v) + MulOpposite.op (preRKHMInner u₂ v)
          rw [preRKHMInner_add_left, MulOpposite.op_add]
      map_smul' := fun z u ↦ ContinuousLinearMap.ext fun v ↦ by
        let _ := CStarAlgebra.spectralOrder Aᵐᵒᵖ
        have _ := CStarAlgebra.spectralOrderedRing Aᵐᵒᵖ
        induction v using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
        | ih v =>
          simp only [smul_apply, innerLeftAux_coe]
          exact CStarModule.inner_smul_left_complex }
    1 fun u ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) (norm_innerLeftAux_le u)
/-- Continuous sesquilinear $\mathcal{A}^{\mathrm{op}}$-valued inner product on $\mathcal{M}_k$. -/
noncomputable def innerSL : RKHMModule hk →L⋆[ℂ] RKHMModule hk →L[ℂ] Aᵐᵒᵖ :=
  innerSLPre.fromCompletion
noncomputable instance instInnerOpposite : Inner Aᵐᵒᵖ (RKHMModule hk) where
  inner u v := innerSL u v
/-- Agreement of the completed inner product on embedded elements of `PreRKHM hk`. -/
@[simp]
theorem inner_coe (u v : PreRKHM hk) :
    inner Aᵐᵒᵖ (u : RKHMModule hk) (v : RKHMModule hk) = inner Aᵐᵒᵖ u v := by
  change innerSLPre.fromCompletion (u : RKHMModule hk) (v : RKHMModule hk) = inner Aᵐᵒᵖ u v
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  exact innerLeftAux_coe u v
/-- Agreement of `rightInner` on `RKHMModule.ofPre` with `preRKHMInner`. -/
theorem rightInner_ofPre (u v : PreRKHM hk) :
    rightInner (A := A) (ofPre u) (ofPre v) = preRKHMInner u v := by
  rw [rightInner_def (A := A), ofPre_eq_coe, ofPre_eq_coe, inner_coe]
  rfl
/-- Joint continuity of the $\mathcal{A}^{\mathrm{op}}$-valued inner product on `RKHMModule hk`. -/
@[continuity, fun_prop]
theorem continuous_inner :
    Continuous (fun p : RKHMModule hk × RKHMModule hk ↦ inner Aᵐᵒᵖ p.1 p.2) := by
  change Continuous (fun p : RKHMModule hk × RKHMModule hk ↦ innerSL p.1 p.2)
  fun_prop
/-- Norm identity $\Vert z \Vert = \sqrt{\Vert \langle z, z \rangle \Vert}$ on `RKHMModule hk`. -/
theorem norm_eq_sqrt_innerSL_self (z : RKHMModule hk) : ‖z‖ = √‖innerSL z z‖ := by
  induction z using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_norm : Continuous (fun w : RKHMModule hk ↦ ‖w‖))
      (Real.continuous_sqrt.comp
        (continuous_norm.comp (continuous_inner.comp (continuous_id.prodMk continuous_id))))
  | ih w =>
    change ‖(w : RKHMModule hk)‖ = √‖inner Aᵐᵒᵖ (w : RKHMModule hk) (w : RKHMModule hk)‖
    rw [UniformSpace.Completion.norm_coe, inner_coe]
    rw [PreRKHM.norm_def, ← PreRKHM.rightInner_eq_preRKHMInner, rightInner_def,
      MulOpposite.norm_unop]
noncomputable instance instCStarModule [PartialOrder Aᵐᵒᵖ] [StarOrderedRing Aᵐᵒᵖ] :
    CStarModule Aᵐᵒᵖ (RKHMModule hk) where
  toInner := instInnerOpposite
  inner_add_right {u v w} := map_add (innerSL u) v w
  inner_self_nonneg {u} := by
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_le continuous_const
        (continuous_inner.comp (continuous_id.prodMk continuous_id))
    | ih u =>
      rw [inner_coe]
      exact (PreRKHM.instCStarModule (hk := hk)).inner_self_nonneg
  inner_self {u} := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [← norm_eq_zero, norm_eq_sqrt_innerSL_self u]
      change √‖inner Aᵐᵒᵖ u u‖ = 0
      rw [h0, norm_zero, Real.sqrt_zero]
    · subst h0
      change innerSL (0 : RKHMModule hk) 0 = 0
      simp
  inner_op_smul_right {c u v} := by
    induction u, v using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq
        (continuous_inner.comp
          (continuous_fst.prodMk ((continuous_const_smul c).comp continuous_snd)))
        ((continuous_const_mul c).comp continuous_inner)
    | ih u v =>
      rw [← UniformSpace.Completion.coe_smul, inner_coe, inner_coe]
      exact (PreRKHM.instCStarModule (hk := hk)).inner_op_smul_right
  inner_smul_right_complex {z u v} := map_smul (innerSL u) z v
  star_inner u v := by
    induction u, v using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq (continuous_star.comp continuous_inner)
        (continuous_inner.comp (continuous_snd.prodMk continuous_fst))
    | ih u v =>
      rw [inner_coe, inner_coe]
      exact (PreRKHM.instCStarModule (hk := hk)).star_inner u v
  norm_eq_sqrt_norm_inner_self u := norm_eq_sqrt_innerSL_self u

end RKHMModule

/-- The completed RKHM $\mathcal{M}_k$ is a Hilbert $C^*$-module over $\mathcal{A}$. -/
theorem rkhmModule_isHilbertCStarModule {X A : Type*} [CStarAlgebra A]
    {k : X → X → A} (hk : IsCStarPosDefKernel k) :
    IsHilbertCStarModule (RKHMModule hk) :=
  (isHilbertCStarModule_iff (RKHMModule hk)).mpr inferInstance
/-- The feature vector $\phi(x) \in \mathcal{M}_k$ corresponding to $x \in \mathcal{X}$. -/
noncomputable def rkhmFeature {X A : Type*} [CStarAlgebra A] {k : X → X → A}
    (hk : IsCStarPosDefKernel k) (x : X) : RKHMModule hk :=
  RKHMModule.ofPre (preFeature hk x)
/-- Continuous point evaluation $v \mapsto v(x)$ on the completed RKHM $\mathcal{M}_k$. -/
noncomputable def rkhmEval {X A : Type*} [CStarAlgebra A] {k : X → X → A}
    (hk : IsCStarPosDefKernel k) (x : X) : RKHMModule hk →L[ℂ] A :=
  (preRKHMEvalCLM hk x).fromCompletion
/-- Function realization $x \mapsto \mathrm{eval}_x(v)$ of $v \in \mathcal{M}_k$. -/
noncomputable def rkhmToFun {X A : Type*} [CStarAlgebra A] {k : X → X → A}
    (hk : IsCStarPosDefKernel k) (v : RKHMModule hk) : X → A :=
  fun x ↦ rkhmEval hk x v
/-- Evaluation of `RKHMModule.ofPre u` agrees with `u.toFun`. -/
theorem rkhmEval_ofPre {X A : Type*} [CStarAlgebra A] {k : X → X → A}
    (hk : IsCStarPosDefKernel k) (x : X) (u : PreRKHM hk) :
    rkhmEval hk x (RKHMModule.ofPre u) = u.toFun x :=
  ContinuousLinearMap.fromCompletion_apply_coe (preRKHMEvalCLM hk x) u
/-- **Reproducing property of the RKHM**: for every $v \in \mathcal{M}_k$ and $x \in \mathcal{X}$,
$\langle \phi(x), v \rangle_{\mathcal{M}_k} = v(x)$. -/
@[simp]
theorem rkhm_reproducing {X A : Type*} [CStarAlgebra A] {k : X → X → A}
    (hk : IsCStarPosDefKernel k) (x : X) (v : RKHMModule hk) :
    rightInner (A := A) (rkhmFeature hk x) v = rkhmEval hk x v := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (MulOpposite.continuous_unop.comp
      (RKHMModule.continuous_inner.comp (continuous_const.prodMk continuous_id)))
      (rkhmEval hk x).continuous
  | ih u =>
    change rightInner (A := A) (RKHMModule.ofPre (preFeature hk x)) (RKHMModule.ofPre u) =
      rkhmEval hk x (RKHMModule.ofPre u)
    rw [RKHMModule.rightInner_ofPre, preRKHMInner_preFeature_left, rkhmEval_ofPre]
/-- Evaluation of the feature vector: $\phi(x)(y) = k(y, x)$. -/
@[simp]
theorem rkhmEval_rkhmFeature {X A : Type*} [CStarAlgebra A] {k : X → X → A}
    (hk : IsCStarPosDefKernel k) (x y : X) :
    rkhmEval hk y (rkhmFeature hk x) = k y x := by
  change rkhmEval hk y (RKHMModule.ofPre (preFeature hk x)) = k y x
  rw [rkhmEval_ofPre, toFun_preFeature, featureMap_apply]
/-- Point evaluation on $\mathcal{M}_k$ is right-$\mathcal{A}$-linear: $(v c)(x) = v(x) c$. -/
@[simp]
theorem rkhmEval_rightAct {X A : Type*} [CStarAlgebra A] {k : X → X → A}
    (hk : IsCStarPosDefKernel k) (x : X) (v : RKHMModule hk) (c : A) :
    rkhmEval hk x (rightAct v c) = rkhmEval hk x v * c := by
  let _ := CStarAlgebra.spectralOrder Aᵐᵒᵖ
  have _ := CStarAlgebra.spectralOrderedRing Aᵐᵒᵖ
  rw [← rkhm_reproducing, rightInner_rightAct_right (A := A), rkhm_reproducing]
/-- **Faithful function-space realization of the RKHM**: the evaluation map
$v \mapsto (x \mapsto \mathrm{eval}_x(v))$ is injective on $\mathcal{M}_k$. -/
theorem rkhmToFun_injective {X A : Type*} [CStarAlgebra A] {k : X → X → A}
    (hk : IsCStarPosDefKernel k) :
    Function.Injective (rkhmToFun hk) := by
  let _ := CStarAlgebra.spectralOrder Aᵐᵒᵖ
  have _ := CStarAlgebra.spectralOrderedRing Aᵐᵒᵖ
  intro v₁ v₂ huv
  suffices hzero : v₁ - v₂ = 0 from sub_eq_zero.mp hzero
  set v : RKHMModule hk := v₁ - v₂
  have heval0 : ∀ x : X, rkhmEval hk x v = 0 := fun x ↦ by
    have hx : rkhmEval hk x v₁ = rkhmEval hk x v₂ := congrFun huv x
    simp [v, hx]
  have hpre : ∀ u : PreRKHM hk, rightInner (A := A) (RKHMModule.ofPre u) v = 0 := by
    intro u
    obtain ⟨s, c, rfl⟩ := u.exists_finset_sum_rightAct
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, map_zero]
      change MulOpposite.unop (RKHMModule.innerSL 0 v) = 0
      simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add, RKHMModule.ofPre_rightAct, rightInner_add_left (A := A),
        rightInner_rightAct_left (A := A)]
      change star (c a) * rightInner (A := A) (rkhmFeature hk a) v +
        rightInner (A := A)
          (RKHMModule.ofPre (∑ i ∈ s, rightAct (preFeature hk i) (c i))) v = 0
      rw [rkhm_reproducing, heval0, mul_zero, zero_add, ih]
  have hall : ∀ w : RKHMModule hk, rightInner (A := A) w v = 0 := fun w ↦ by
    induction w using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (MulOpposite.continuous_unop.comp
        (RKHMModule.continuous_inner.comp (continuous_id.prodMk continuous_const))) continuous_const
    | ih u => rw [← RKHMModule.ofPre_eq_coe]; exact hpre u
  exact (rightInner_self_eq_zero_iff (A := A) v).mp (hall v)

end RKHMCompletion

end RKHMConstruction

/-! ### Subalgebra and $*$-Homomorphism Inclusion of RKHMs -/

section SubalgebraInclusion

variable {X A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]

/-- Canonical map
$\mathcal{M}_{k,0}(\mathcal{A}_1) \to \mathcal{M}_{\varphi \circ k, 0}(\mathcal{A}_2)$
induced by a unital $*$-homomorphism $\varphi : \mathcal{A}_1 \to^\star \mathcal{A}_2$. -/
noncomputable def preRKHMMapStarAlgHom (φ : A₁ →⋆ₐ[ℂ] A₂) {k : X → X → A₁}
    (hk₁ : IsCStarPosDefKernel k) :
    PreRKHM hk₁ → PreRKHM (hk₁.map_starAlgHom φ) :=
  fun u ↦ Quotient.liftOn' u.toQuotient
    (fun f : X →₀ A₁ ↦ PreRKHM.mk (f.mapRange φ (map_zero φ)))
    fun f g hrel ↦ by
      apply congrArg PreRKHM.ofQuot
      apply (Submodule.Quotient.eq (rkhmNullSubmodule (fun x y ↦ φ (k x y)))).mpr
      intro y
      have hmem : -f + g ∈ rkhmNullSubmodule k :=
        (Submodule.Quotient.eq' (p := rkhmNullSubmodule k)).mp (Quotient.sound hrel)
      have hfg : ∀ z : X, evalFinsupp k f z = evalFinsupp k g z := fun z ↦ by
        have h0 : evalFinsupp k (-f + g) z = 0 := hmem z
        have hadd : evalFinsupp k f z + evalFinsupp k (-f + g) z = evalFinsupp k g z := by
          rw [← evalFinsupp_add, add_neg_cancel_left]
        rwa [h0, add_zero] at hadd
      have hmap : ∀ h : X →₀ A₁,
          evalFinsupp (fun x z ↦ φ (k x z)) (h.mapRange φ (map_zero φ)) y =
            φ (evalFinsupp k h y) := fun h ↦ by
        unfold evalFinsupp
        rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
        simp [Finsupp.sum, map_sum, map_mul]
      have hdiff :
          evalFinsupp (fun x z ↦ φ (k x z))
              (f.mapRange φ (map_zero φ) - g.mapRange φ (map_zero φ)) y +
            evalFinsupp (fun x z ↦ φ (k x z)) (g.mapRange φ (map_zero φ)) y =
            evalFinsupp (fun x z ↦ φ (k x z)) (f.mapRange φ (map_zero φ)) y := by
        rw [← evalFinsupp_add, sub_add_cancel]
      rw [hmap f, hmap g, hfg y] at hdiff
      have hsub := eq_sub_of_add_eq hdiff
      rwa [sub_self] at hsub
/-- Action of `preRKHMMapStarAlgHom` on quotient representatives. -/
@[simp]
theorem preRKHMMapStarAlgHom_mk (φ : A₁ →⋆ₐ[ℂ] A₂) {k : X → X → A₁}
    (hk₁ : IsCStarPosDefKernel k) (f : X →₀ A₁) :
    preRKHMMapStarAlgHom φ hk₁ (PreRKHM.mk f) = PreRKHM.mk (f.mapRange φ (map_zero φ)) := by
  unfold preRKHMMapStarAlgHom PreRKHM.mk; rfl
/-- `preRKHMMapStarAlgHom` maps $\phi_1(x)$ to $\phi_2(x)$. -/
@[simp]
theorem preRKHMMapStarAlgHom_preFeature (φ : A₁ →⋆ₐ[ℂ] A₂) {k : X → X → A₁}
    (hk₁ : IsCStarPosDefKernel k) (x : X) :
    preRKHMMapStarAlgHom φ hk₁ (preFeature hk₁ x) = preFeature (hk₁.map_starAlgHom φ) x := by
  simp [preFeature]
/-- `preRKHMMapStarAlgHom` intertwines the right module actions via $\varphi$. -/
@[simp]
theorem preRKHMMapStarAlgHom_rightAct (φ : A₁ →⋆ₐ[ℂ] A₂) {k : X → X → A₁}
    (hk₁ : IsCStarPosDefKernel k) (u : PreRKHM hk₁) (c : A₁) :
    preRKHMMapStarAlgHom φ hk₁ (rightAct u c) =
      rightAct (preRKHMMapStarAlgHom φ hk₁ u) (φ c) := by
  have hmap : ∀ (h : X →₀ A₁) (y : X),
      evalFinsupp (fun x z ↦ φ (k x z)) (h.mapRange φ (map_zero φ)) y =
        φ (evalFinsupp k h y) := fun h y ↦ by
    unfold evalFinsupp
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    simp [Finsupp.sum, map_sum, map_mul]
  induction u using PreRKHM.induction_on with
  | h f =>
    ext y
    rw [rightAct_def, ← PreRKHM.mk_op_smul, preRKHMMapStarAlgHom_mk, PreRKHM.toFun_mk,
      preRKHMMapStarAlgHom_mk, rightAct_def, ← PreRKHM.mk_op_smul, PreRKHM.toFun_mk,
      hmap, evalFinsupp_op_smul, MulOpposite.unop_op, map_mul, evalFinsupp_op_smul,
      MulOpposite.unop_op, hmap]
/-- `preRKHMMapStarAlgHom` intertwines the $\mathcal{A}_1$- and $\mathcal{A}_2$-valued inner
products via $\varphi$:
$\langle \Phi(u), \Phi(v) \rangle_{\mathcal{M}_{k,2}} =
\varphi(\langle u, v \rangle_{\mathcal{M}_{k,1}})$. -/
theorem preRKHMInner_map_starAlgHom (φ : A₁ →⋆ₐ[ℂ] A₂) {k : X → X → A₁}
    (hk₁ : IsCStarPosDefKernel k) (u v : PreRKHM hk₁) :
    preRKHMInner (preRKHMMapStarAlgHom φ hk₁ u) (preRKHMMapStarAlgHom φ hk₁ v) =
      φ (preRKHMInner u v) := by
  induction u using PreRKHM.induction_on with
  | h f =>
    induction v using PreRKHM.induction_on with
    | h g =>
      simp only [preRKHMMapStarAlgHom_mk, preRKHMInner_mk, finsuppInner]
      rw [Finsupp.sum_mapRange_index
        (fun _ ↦ by simp only [Finsupp.sum, star_zero, zero_mul, Finset.sum_const_zero])]
      have hinner : ∀ x : X,
          (g.mapRange φ (map_zero φ)).sum (fun y b ↦ star (φ (f x)) * φ (k x y) * b) =
            φ (g.sum fun y b ↦ star (f x) * k x y * b) := fun x ↦ by
        rw [Finsupp.sum_mapRange_index (N := A₂) (fun _ ↦ by simp only [mul_zero])]
        simp only [Finsupp.sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [map_mul, map_star]
      simp only [Finsupp.sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ hinner x
/-- Contractive continuous $\mathbb{C}$-linear map from `PreRKHM hk₁` to
`PreRKHM (hk₁.map_starAlgHom φ)` induced by an arbitrary unital $*$-homomorphism
$\varphi : \mathcal{A}_1 \to^\star \mathcal{A}_2$. -/
noncomputable def preRKHMMapStarAlgHomCLM (φ : A₁ →⋆ₐ[ℂ] A₂) {k : X → X → A₁}
    (hk₁ : IsCStarPosDefKernel k) :
    PreRKHM hk₁ →L[ℂ] PreRKHM (hk₁.map_starAlgHom φ) :=
  LinearMap.mkContinuous
    { toFun := preRKHMMapStarAlgHom φ hk₁
      map_add' := fun u v ↦ by
        induction u using PreRKHM.induction_on with
        | h f =>
          induction v using PreRKHM.induction_on with
          | h g =>
            have hfg : (f + g).mapRange φ (map_zero φ) =
                f.mapRange φ (map_zero φ) + g.mapRange φ (map_zero φ) := by
              ext x; simp
            rw [← PreRKHM.mk_add, preRKHMMapStarAlgHom_mk, hfg, PreRKHM.mk_add,
              preRKHMMapStarAlgHom_mk, preRKHMMapStarAlgHom_mk]
      map_smul' := fun z u ↦ by
        rw [PreRKHM.complex_smul_eq_rightAct, preRKHMMapStarAlgHom_rightAct,
          AlgHomClass.commutes φ z, ← PreRKHM.complex_smul_eq_rightAct]
        rfl }
    1 fun u ↦ by
      rw [one_mul]
      change ‖preRKHMMapStarAlgHom φ hk₁ u‖ ≤ ‖u‖
      rw [PreRKHM.norm_def, PreRKHM.norm_def, preRKHMInner_map_starAlgHom φ hk₁ u u]
      exact Real.sqrt_le_sqrt (NonUnitalStarAlgHom.norm_apply_le φ (preRKHMInner u u))
/-- Continuous contractive map between completed RKHMs induced by an arbitrary unital
$*$-homomorphism $\varphi : \mathcal{A}_1 \to^\star \mathcal{A}_2$. -/
noncomputable def rkhmMapStarAlgHom (φ : A₁ →⋆ₐ[ℂ] A₂) {k : X → X → A₁}
    (hk₁ : IsCStarPosDefKernel k) :
    RKHMModule hk₁ →L[ℂ] RKHMModule (hk₁.map_starAlgHom φ) :=
  (preRKHMMapStarAlgHomCLM φ hk₁).completion
/-- Compatibility of `rkhmMapStarAlgHom` with `RKHMModule.ofPre`. -/
theorem rkhmMapStarAlgHom_ofPre (φ : A₁ →⋆ₐ[ℂ] A₂) {k : X → X → A₁}
    (hk₁ : IsCStarPosDefKernel k) (u : PreRKHM hk₁) :
    rkhmMapStarAlgHom φ hk₁ (RKHMModule.ofPre u) =
      RKHMModule.ofPre (preRKHMMapStarAlgHom φ hk₁ u) :=
  ContinuousLinearMap.completion_apply_coe _ u
/-- `rkhmMapStarAlgHom` maps $\phi_1(x)$ to $\phi_2(x)$. -/
@[simp]
theorem rkhmMapStarAlgHom_rkhmFeature (φ : A₁ →⋆ₐ[ℂ] A₂) {k : X → X → A₁}
    (hk₁ : IsCStarPosDefKernel k) (x : X) :
    rkhmMapStarAlgHom φ hk₁ (rkhmFeature hk₁ x) =
      rkhmFeature (hk₁.map_starAlgHom φ) x := by
  change rkhmMapStarAlgHom φ hk₁ (RKHMModule.ofPre (preFeature hk₁ x)) =
    RKHMModule.ofPre (preFeature (hk₁.map_starAlgHom φ) x)
  rw [rkhmMapStarAlgHom_ofPre]
  exact congrArg RKHMModule.ofPre (preRKHMMapStarAlgHom_preFeature φ hk₁ x)
/-- `rkhmMapStarAlgHom` intertwines the right module actions via $\varphi$:
$\Phi(v c) = \Phi(v) \varphi(c)$. -/
@[simp]
theorem rkhmMapStarAlgHom_rightAct (φ : A₁ →⋆ₐ[ℂ] A₂) {k : X → X → A₁}
    (hk₁ : IsCStarPosDefKernel k) (v : RKHMModule hk₁) (c : A₁) :
    rkhmMapStarAlgHom φ hk₁ (rightAct v c) =
      rightAct (rkhmMapStarAlgHom φ hk₁ v) (φ c) := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((rkhmMapStarAlgHom φ hk₁).continuous.comp (continuous_const_smul (MulOpposite.op c)))
      ((continuous_const_smul (MulOpposite.op (φ c))).comp
        (rkhmMapStarAlgHom φ hk₁).continuous)
  | ih u =>
    rw [← RKHMModule.ofPre_eq_coe, ← RKHMModule.ofPre_rightAct, rkhmMapStarAlgHom_ofPre,
      rkhmMapStarAlgHom_ofPre, preRKHMMapStarAlgHom_rightAct]
    exact RKHMModule.ofPre_rightAct _ _
/-- `rkhmMapStarAlgHom` intertwines inner products via $\varphi$:
$\langle \Phi(u), \Phi(v) \rangle_{\mathcal{M}_{k,2}} =
\varphi(\langle u, v \rangle_{\mathcal{M}_{k,1}})$. -/
@[simp]
theorem rightInner_rkhmMapStarAlgHom (φ : A₁ →⋆ₐ[ℂ] A₂) {k : X → X → A₁}
    (hk₁ : IsCStarPosDefKernel k) (u v : RKHMModule hk₁) :
    rightInner (A := A₂) (rkhmMapStarAlgHom φ hk₁ u) (rkhmMapStarAlgHom φ hk₁ v) =
      φ (rightInner (A := A₁) u v) := by
  induction u, v using UniformSpace.Completion.induction_on₂ with
  | hp =>
    have hφ_cont : Continuous φ :=
      (LinearMap.mkContinuous φ.toLinearMap 1 fun a ↦ by
        simpa using NonUnitalStarAlgHom.norm_apply_le φ a).continuous
    exact isClosed_eq
      (MulOpposite.continuous_unop.comp (RKHMModule.continuous_inner.comp
        (((rkhmMapStarAlgHom φ hk₁).continuous.comp continuous_fst).prodMk
          ((rkhmMapStarAlgHom φ hk₁).continuous.comp continuous_snd))))
      (hφ_cont.comp
        (MulOpposite.continuous_unop.comp (RKHMModule.continuous_inner (A := A₁))))
  | ih u v =>
    rw [← RKHMModule.ofPre_eq_coe, ← RKHMModule.ofPre_eq_coe, rkhmMapStarAlgHom_ofPre,
      rkhmMapStarAlgHom_ofPre, RKHMModule.rightInner_ofPre, RKHMModule.rightInner_ofPre]
    exact preRKHMInner_map_starAlgHom φ hk₁ u v
/-- When $\mathcal{S} \subseteq \mathcal{A}_2$ is a closed $*$-subalgebra and $k$ is an
$\mathcal{S}$-valued positive definite kernel, $k$ pushes forward automatically to an
$\mathcal{A}_2$-valued positive definite kernel and the pre-RKHM over $\mathcal{S}$ embeds
isometrically into the pre-RKHM over $\mathcal{A}_2$. -/
noncomputable def preRKHMMapSubalgebra (S : StarSubalgebra ℂ A₂) [IsClosed (S : Set A₂)]
    {k : X → X → S} (hk₁ : IsCStarPosDefKernel k) :
    PreRKHM hk₁ →ₗᵢ[ℂ] PreRKHM (hk₁.map_starAlgHom S.subtype) where
  toFun := preRKHMMapStarAlgHom S.subtype hk₁
  map_add' u v := (preRKHMMapStarAlgHomCLM S.subtype hk₁).map_add u v
  map_smul' z u := (preRKHMMapStarAlgHomCLM S.subtype hk₁).map_smul z u
  norm_map' u := by
    change ‖preRKHMMapStarAlgHom S.subtype hk₁ u‖ = ‖u‖
    rw [PreRKHM.norm_def, PreRKHM.norm_def, preRKHMInner_map_starAlgHom S.subtype hk₁ u u]
    rfl
/-- Underlying map of `preRKHMMapSubalgebra`. -/
@[simp]
theorem preRKHMMapSubalgebra_apply (S : StarSubalgebra ℂ A₂) [IsClosed (S : Set A₂)]
    {k : X → X → S} (hk₁ : IsCStarPosDefKernel k) (u : PreRKHM hk₁) :
    preRKHMMapSubalgebra S hk₁ u = preRKHMMapStarAlgHom S.subtype hk₁ u := by
  cases u; unfold preRKHMMapSubalgebra; rfl
/-- Continuous isometric inclusion of the completed RKHM over a closed $*$-subalgebra
$\mathcal{S} \subseteq \mathcal{A}_2$ into the completed RKHM over $\mathcal{A}_2$, mapping
$\phi_1(x)$ to $\phi_2(x)$ and preserving norms. -/
noncomputable def rkhmMapSubalgebra (S : StarSubalgebra ℂ A₂) [IsClosed (S : Set A₂)]
    {k : X → X → S} (hk₁ : IsCStarPosDefKernel k) :
    RKHMModule hk₁ →ₗᵢ[ℂ] RKHMModule (hk₁.map_starAlgHom S.subtype) where
  toLinearMap := (preRKHMMapSubalgebra S hk₁).toContinuousLinearMap.completion.toLinearMap
  norm_map' v := by
    induction v using UniformSpace.Completion.induction_on with
    | hp =>
      refine isClosed_eq (continuous_norm.comp ?_) continuous_norm
      exact (preRKHMMapSubalgebra S hk₁).toContinuousLinearMap.completion.continuous
    | ih u =>
      change ‖(preRKHMMapSubalgebra S hk₁).toContinuousLinearMap.completion
        (u : RKHMModule hk₁)‖ = ‖(u : RKHMModule hk₁)‖
      rw [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, LinearIsometry.coe_toContinuousLinearMap]
      exact (preRKHMMapSubalgebra S hk₁).norm_map u
/-- Compatibility of `rkhmMapSubalgebra` with `RKHMModule.ofPre`. -/
theorem rkhmMapSubalgebra_ofPre (S : StarSubalgebra ℂ A₂) [IsClosed (S : Set A₂)]
    {k : X → X → S} (hk₁ : IsCStarPosDefKernel k) (u : PreRKHM hk₁) :
    rkhmMapSubalgebra S hk₁ (RKHMModule.ofPre u) =
      RKHMModule.ofPre (preRKHMMapSubalgebra S hk₁ u) :=
  ContinuousLinearMap.completion_apply_coe _ u
/-- `rkhmMapSubalgebra` maps $\phi_1(x)$ to $\phi_2(x)$. -/
@[simp]
theorem rkhmMapSubalgebra_rkhmFeature (S : StarSubalgebra ℂ A₂) [IsClosed (S : Set A₂)]
    {k : X → X → S} (hk₁ : IsCStarPosDefKernel k) (x : X) :
    rkhmMapSubalgebra S hk₁ (rkhmFeature hk₁ x) =
      rkhmFeature (hk₁.map_starAlgHom S.subtype) x := by
  change rkhmMapSubalgebra S hk₁ (RKHMModule.ofPre (preFeature hk₁ x)) =
    RKHMModule.ofPre (preFeature (hk₁.map_starAlgHom S.subtype) x)
  rw [rkhmMapSubalgebra_ofPre, preRKHMMapSubalgebra_apply]
  exact congrArg RKHMModule.ofPre (preRKHMMapStarAlgHom_preFeature S.subtype hk₁ x)
/-- `rkhmMapSubalgebra` intertwines the right module actions:
$\Phi(v c) = \Phi(v) c$ for all $v \in \mathcal{M}_{k,1}$ and $c \in \mathcal{S}$. -/
@[simp]
theorem rkhmMapSubalgebra_rightAct (S : StarSubalgebra ℂ A₂) [IsClosed (S : Set A₂)]
    {k : X → X → S} (hk₁ : IsCStarPosDefKernel k) (v : RKHMModule hk₁) (c : S) :
    rkhmMapSubalgebra S hk₁ (rightAct v c) =
      rightAct (rkhmMapSubalgebra S hk₁ v) (c : A₂) := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((rkhmMapSubalgebra S hk₁).continuous.comp
        (continuous_const_smul (MulOpposite.op c)))
      ((continuous_const_smul (MulOpposite.op (c : A₂))).comp
        (rkhmMapSubalgebra S hk₁).continuous)
  | ih u =>
    have hact := preRKHMMapStarAlgHom_rightAct S.subtype hk₁ u c
    rw [← RKHMModule.ofPre_eq_coe, ← RKHMModule.ofPre_rightAct, rkhmMapSubalgebra_ofPre,
      rkhmMapSubalgebra_ofPre, preRKHMMapSubalgebra_apply, preRKHMMapSubalgebra_apply]
    exact (congrArg RKHMModule.ofPre hact).trans (RKHMModule.ofPre_rightAct _ _)
/-- `rkhmMapSubalgebra` preserves inner products into $\mathcal{A}_2$:
$\langle \Phi(u), \Phi(v) \rangle_{\mathcal{M}_{k,2}} =
\langle u, v \rangle_{\mathcal{M}_{k,1}}$. -/
@[simp]
theorem rightInner_rkhmMapSubalgebra (S : StarSubalgebra ℂ A₂) [IsClosed (S : Set A₂)]
    {k : X → X → S} (hk₁ : IsCStarPosDefKernel k) (u v : RKHMModule hk₁) :
    rightInner (A := A₂) (rkhmMapSubalgebra S hk₁ u) (rkhmMapSubalgebra S hk₁ v) =
      (rightInner (A := S) u v : A₂) := by
  induction u, v using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      (MulOpposite.continuous_unop.comp (RKHMModule.continuous_inner.comp
        (((rkhmMapSubalgebra S hk₁).continuous.comp continuous_fst).prodMk
          ((rkhmMapSubalgebra S hk₁).continuous.comp continuous_snd))))
      (continuous_subtype_val.comp
        (MulOpposite.continuous_unop.comp (RKHMModule.continuous_inner (A := S))))
  | ih u v =>
    rw [← RKHMModule.ofPre_eq_coe, ← RKHMModule.ofPre_eq_coe, rkhmMapSubalgebra_ofPre,
      rkhmMapSubalgebra_ofPre, RKHMModule.rightInner_ofPre, RKHMModule.rightInner_ofPre,
      preRKHMMapSubalgebra_apply, preRKHMMapSubalgebra_apply]
    exact preRKHMInner_map_starAlgHom S.subtype hk₁ u v

end SubalgebraInclusion

end Papers.arxiv_2402_02637
