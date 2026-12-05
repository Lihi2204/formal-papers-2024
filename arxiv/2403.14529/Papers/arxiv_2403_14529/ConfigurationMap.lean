module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Papers.arxiv_2403_14529.PointsHull

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Section 3 (Part 6A): Normalized Rational Map and Submanifold Structure of $S'$

Formalization of the normalized rational map $F$, its exact Jacobian determinant, and the embedded
submanifold structure on the normalized locus $S' \subseteq \mathbb{C}^n$ in Section 3 of Marko
Slapar, *"Polynomial convexity with degree bounds"* (`arXiv:2403.14529v1`, lines 499–513):
* **Normalized rational map (`main.tex:500`)**: `normalizedRatMap` $F : U \to \mathbb{C}^n$ on
  $U = \{z \in \mathbb{C}^n \mid z_k \neq 0, 1,\; z_i \neq z_j\}$, cutting out the normalized
  non-convex locus $S'$ (`nonConvexNormalizedSet n`) as
  $\{\mathrm{Im}\,F = 0,\; \mathrm{Re}\,F > 0\}$.
* **Exact Jacobian determinant (`main.tex:503–512`)**:
  `det_jacNormalizedRatMap`, proving $\det(\partial F(z)) = n! \prod_{k=1}^n (F_k(z) / z_k) \neq 0$
  via conjugation by $\mathrm{diag}(1 - z_k)$ and an exact Vandermonde–triangular factorization
  `M' * V = V * U`.
* **Embedded submanifold $S'$ (`main.tex:499–503`)**:
  `isEmbeddedSubmanifold_nonConvexNormalizedSet`, proving that $S'$ is a $C^\infty$ embedded
  submanifold of $\mathbb{C}^n$ of real dimension $n$.

## Source correspondence

In `main.tex` (Section 3, `arXiv:2403.14529v1`):
* Normalized locus and map (`main.tex:499–503`):
  `Papers.arxiv_2403_14529.nonConvexDomain`,
  `Papers.arxiv_2403_14529.nonConvexNormalizedSet`,
  `Papers.arxiv_2403_14529.normalizedRatMap`,
  `Papers.arxiv_2403_14529.isEmbeddedSubmanifold_nonConvexNormalizedSet`.
* Exact Jacobian formula and nonvanishing (`main.tex:503–512`):
  `Papers.arxiv_2403_14529.jacNormalizedRatMap`,
  `Papers.arxiv_2403_14529.det_jacNormalizedRatMap`,
  `Papers.arxiv_2403_14529.det_jacNormalizedRatMap_ne_zero`.

## Formalization Notes

In `arXiv:2403.14529v1`, the proof at `main.tex:500–511` contains local sign and index typos
corrected here:
* `main.tex:500` omits the $(1 - z_k)$ cancellation and the overall minus sign: the actual ratio
  $D_k / D_0$ is $F_k(z) = -\frac{z_k \prod_{j \neq k} (z_k - z_j)}{\prod_{j \neq k} (1 - z_j)}$.
* `main.tex:505` writes $\partial F_k / \partial z_j = F_k (1/(z_k - z_j) - 1/(z_k - 1))$; the
  true logarithmic derivative is
  $F_k (1/(1 - z_j) - 1/(z_k - z_j)) = F_k (z_k - 1)/((1 - z_j)(z_k - z_j))$.
* `main.tex:509, 511` write off-diagonal entries $z_1/(1 - z_1) - z_1/(z_n - z_1)$ with swapped
  indices; the true $(k, j)$ entry of $M$ is $z_k (1 - z_k) / ((1 - z_j)(z_k - z_j))$, whose
  conjugate by $\mathrm{diag}(1 - z_k)$ has off-diagonal entries $-z_k / (z_k - z_j)$ (giving
  $\det M = n!$ identically).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_14529

open Complex Manifold Set Topology
open scoped Manifold Real

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 3.10A: Normalized Rational Map `F` and Its Exact Jacobian Determinant -/

/-- Open domain $U \subseteq \mathbb{C}^n$ of configurations $(1, z_1, \dots, z_n)$ avoiding $0$
and $1$ with pairwise distinct coordinates. -/
@[expose] def nonConvexDomain (n : ℕ) : Set (Fin n → ℂ) :=
  {z : Fin n → ℂ | (∀ k : Fin n, z k ≠ 0 ∧ z k ≠ 1) ∧ Function.Injective z}

theorem nonConvexDomain_def (n : ℕ) :
    nonConvexDomain n =
      {z : Fin n → ℂ | (∀ k : Fin n, z k ≠ 0 ∧ z k ≠ 1) ∧ Function.Injective z} :=
  rfl

@[simp]
theorem mem_nonConvexDomain_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ nonConvexDomain n ↔ (∀ k : Fin n, z k ≠ 0 ∧ z k ≠ 1) ∧ Function.Injective z :=
  Iff.rfl

theorem isOpen_nonConvexDomain (n : ℕ) : IsOpen (nonConvexDomain n) := by
  have heq : nonConvexDomain n =
      (⋂ k : Fin n, {z : Fin n → ℂ | z k ≠ 0} ∩ {z : Fin n → ℂ | z k ≠ 1}) ∩
        ⋂ i : Fin n, ⋂ j : Fin n,
          if i = j then Set.univ else {z : Fin n → ℂ | z i ≠ z j} := by
    ext z
    simp only [mem_nonConvexDomain_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · refine fun ⟨h01, hinj⟩ ↦ ⟨h01, fun i j ↦ ?_⟩
      by_cases hij : i = j
      · simp only [hij, ite_true, Set.mem_univ]
      · simp only [hij, ite_false, Set.mem_ofPred_eq, ne_eq]
        exact fun h ↦ hij (hinj h)
    · refine fun ⟨h01, hne⟩ ↦ ⟨h01, fun i j h ↦ ?_⟩
      by_contra hij
      have hne' := hne i j
      simp only [hij, ite_false, Set.mem_ofPred_eq, ne_eq] at hne'
      exact hne' h
  rw [heq]
  refine IsOpen.inter (isOpen_iInter_of_finite fun k ↦ ?_)
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_)
  · exact (isOpen_ne.preimage (continuous_apply k)).inter
      (isOpen_ne.preimage (continuous_apply k))
  · by_cases hij : i = j
    · simp [hij, isOpen_univ]
    · simp only [hij, ite_false]
      exact isOpen_ne_fun (f := fun z : Fin n → ℂ ↦ z i) (continuous_apply i) (continuous_apply j)

/-- The normalized non-$n$-convex locus
$S' = \{z \in U \subseteq \mathbb{C}^n \mid 0 \in \mathcal{P}_n(\{1, z_1, \dots, z_n\})\}$
(`main.tex:499`). -/
@[expose] def nonConvexNormalizedSet (n : ℕ) : Set (Fin n → ℂ) :=
  {z : Fin n → ℂ | z ∈ nonConvexDomain n ∧
    (0 : ℂ) ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (Fin.cons (1 : ℂ) z))}

theorem nonConvexNormalizedSet_def (n : ℕ) :
    nonConvexNormalizedSet n =
      {z : Fin n → ℂ | z ∈ nonConvexDomain n ∧
        (0 : ℂ) ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (Fin.cons (1 : ℂ) z))} :=
  rfl

@[simp]
theorem mem_nonConvexNormalizedSet_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ nonConvexNormalizedSet n ↔
      z ∈ nonConvexDomain n ∧ (0 : ℂ) ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (Fin.cons (1 : ℂ) z)) :=
  Iff.rfl

/-- Normalized rational map
$F(z)_k = -\frac{z_k \prod_{j \neq k} (z_k - z_j)}{\prod_{j \neq k} (1 - z_j)} =
D_k(1, z; 0) / D_0(1, z; 0)$ (`main.tex:500`, corrected sign and canceled $(1 - z_k)$). -/
@[expose] noncomputable def normalizedRatMap (n : ℕ) (z : Fin n → ℂ) (k : Fin n) : ℂ :=
  -(z k * ∏ j ∈ Finset.univ.erase k, (z k - z j)) /
    ∏ j ∈ Finset.univ.erase k, (1 - z j)

theorem normalizedRatMap_def (n : ℕ) (z : Fin n → ℂ) :
    normalizedRatMap n z = fun k ↦
      -(z k * ∏ j ∈ Finset.univ.erase k, (z k - z j)) /
        ∏ j ∈ Finset.univ.erase k, (1 - z j) :=
  rfl

@[simp, grind =]
theorem normalizedRatMap_apply (n : ℕ) (z : Fin n → ℂ) (k : Fin n) :
    normalizedRatMap n z k =
      -(z k * ∏ j ∈ Finset.univ.erase k, (z k - z j)) /
        ∏ j ∈ Finset.univ.erase k, (1 - z j) :=
  rfl

theorem injective_cons_one_of_mem_domain {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ nonConvexDomain n) :
    Function.Injective (Fin.cons (1 : ℂ) z) := by
  intro i j hij
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · rfl
  · exact absurd (by simpa using hij.symm) (hz.1 j').2
  · exact absurd (by simpa using hij) (hz.1 i').2
  · exact congrArg Fin.succ (hz.2 (by simpa using hij))

theorem zero_notMem_range_cons_one {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ nonConvexDomain n) :
    (0 : ℂ) ∉ Set.range (Fin.cons (1 : ℂ) z) := by
  rintro ⟨i, hi⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
  · simp at hi
  · exact (hz.1 k).1 (by simpa using hi)

private lemma nodalProd_cons_one_zero {n : ℕ} (z : Fin n → ℂ) :
    nodalProd (Fin.cons (1 : ℂ) z) 0 0 = ∏ j : Fin n, (1 - z j) := by
  have he : Finset.univ.erase (0 : Fin (n + 1)) =
      Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩ <;> simp
  rw [nodalProd_apply, Fin.cons_zero, sub_zero, one_mul, he, Finset.prod_map]
  simp

private lemma nodalProd_cons_one_succ {n : ℕ} (z : Fin n → ℂ) (k : Fin n) :
    nodalProd (Fin.cons (1 : ℂ) z) 0 k.succ =
      -(1 - z k) * (z k * ∏ j ∈ Finset.univ.erase k, (z k - z j)) := by
  have hmem0 : (0 : Fin (n + 1)) ∈ Finset.univ.erase k.succ :=
    Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero k).symm, Finset.mem_univ _⟩
  have he : (Finset.univ.erase k.succ).erase (0 : Fin (n + 1)) =
      (Finset.univ.erase k).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩ <;> simp [Fin.succ_inj]
  rw [nodalProd_apply, Fin.cons_succ, sub_zero, ← Finset.mul_prod_erase _ _ hmem0,
    Fin.cons_zero, he, Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk, Fin.cons_succ]
  ring

theorem normalizedRatMap_eq_div_nodalProd {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ nonConvexDomain n)
    (k : Fin n) :
    normalizedRatMap n z k =
      nodalProd (Fin.cons (1 : ℂ) z) 0 k.succ / nodalProd (Fin.cons (1 : ℂ) z) 0 0 := by
  rw [normalizedRatMap_apply, nodalProd_cons_one_succ, nodalProd_cons_one_zero,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ 1 - z j) (Finset.mem_univ k)]
  have h1zk : (1 : ℂ) - z k ≠ 0 := sub_ne_zero.mpr (hz.1 k).2.symm
  have hden : ∏ j ∈ Finset.univ.erase k, (1 - z j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hz.1 j).2.symm
  field_simp [h1zk, hden]

theorem normalizedRatMap_ne_zero {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ nonConvexDomain n)
    (k : Fin n) : normalizedRatMap n z k ≠ 0 := by
  rw [normalizedRatMap_eq_div_nodalProd hz]
  exact div_ne_zero
    (nodalProd_ne_zero (injective_cons_one_of_mem_domain hz) (zero_notMem_range_cons_one hz) k.succ)
    (nodalProd_ne_zero (injective_cons_one_of_mem_domain hz) (zero_notMem_range_cons_one hz) 0)

theorem mem_nonConvexNormalizedSet_iff_im_zero_re_pos {n : ℕ} {z : Fin n → ℂ}
    (hz : z ∈ nonConvexDomain n) :
    z ∈ nonConvexNormalizedSet n ↔
      ∀ k : Fin n, (normalizedRatMap n z k).im = 0 ∧ 0 < (normalizedRatMap n z k).re := by
  have hinj := injective_cons_one_of_mem_domain hz
  have h0 := zero_notMem_range_cons_one hz
  rw [mem_nonConvexNormalizedSet_iff, mem_polyHullDeg₁_range_iff_sameRay hinj h0]
  simp only [hz, true_and]
  constructor
  · intro hray k
    rw [normalizedRatMap_eq_div_nodalProd hz k]
    exact (sameRay_iff_div_pos_real (nodalProd_ne_zero hinj h0 k.succ)
      (nodalProd_ne_zero hinj h0 0)).mp (hray k.succ 0)
  · intro hpos i j
    have hray₀ : ∀ m : Fin (n + 1),
        SameRay ℝ (nodalProd (Fin.cons 1 z) 0 m) (nodalProd (Fin.cons 1 z) 0 0) := fun m ↦ by
      rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨k, rfl⟩
      · exact SameRay.rfl
      · rw [sameRay_iff_div_pos_real (nodalProd_ne_zero hinj h0 k.succ)
          (nodalProd_ne_zero hinj h0 0), ← normalizedRatMap_eq_div_nodalProd hz k]
        exact hpos k
    exact (hray₀ i).trans (hray₀ j).symm fun h ↦ absurd h (nodalProd_ne_zero hinj h0 0)

private lemma contDiffOn_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (u : Finset ι) (f : ι → E → ℂ) {s : Set E}
    (hf : ∀ i ∈ u, ContDiffOn ℂ ⊤ (f i) s) :
    ContDiffOn ℂ ⊤ (fun x ↦ ∏ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [contDiffOn_const]
  | insert a u ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a u, f i x) = fun x ↦ f a x * ∏ i ∈ u, f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem contDiffOn_normalizedRatMap (n : ℕ) :
    ContDiffOn ℂ ⊤ (normalizedRatMap n) (nonConvexDomain n) := by
  rw [contDiffOn_pi]
  intro k
  let proj : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj
  have heq : (fun z : Fin n → ℂ ↦ normalizedRatMap n z k) =
      (fun z ↦ -(z k * ∏ j ∈ Finset.univ.erase k, (z k - z j))) /
        (fun z ↦ ∏ j ∈ Finset.univ.erase k, (1 - z j)) := rfl
  rw [heq]
  refine ContDiffOn.div ?_ ?_ fun z hz ↦ ?_
  · exact ((proj k).contDiff.contDiffOn.mul (contDiffOn_finset_prod _ _ fun j _ ↦
      (proj k).contDiff.contDiffOn.sub (proj j).contDiff.contDiffOn)).neg
  · exact contDiffOn_finset_prod _ _ fun j _ ↦
      contDiffOn_const.sub (proj j).contDiff.contDiffOn
  · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hz.1 j).2.symm

/-- Exact complex Jacobian matrix of `normalizedRatMap n` at `z : Fin n → ℂ` (`main.tex:504–505`,
with corrected `1 / (1 - z_j)` term). -/
@[expose] noncomputable def jacNormalizedRatMap (n : ℕ) (z : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ := fun k j ↦
  if j = k then
    (normalizedRatMap n z k / z k) * (1 + ∑ l ∈ Finset.univ.erase k, z k / (z k - z l))
  else
    (normalizedRatMap n z k / z k) * (1 - z k) * (-(z k / (z k - z j))) * (1 - z j)⁻¹

theorem jacNormalizedRatMap_def (n : ℕ) (z : Fin n → ℂ) :
    jacNormalizedRatMap n z = fun k j ↦
      if j = k then
        (normalizedRatMap n z k / z k) * (1 + ∑ l ∈ Finset.univ.erase k, z k / (z k - z l))
      else
        (normalizedRatMap n z k / z k) * (1 - z k) * (-(z k / (z k - z j))) * (1 - z j)⁻¹ :=
  rfl

@[simp, grind =]
theorem jacNormalizedRatMap_apply (n : ℕ) (z : Fin n → ℂ) (k j : Fin n) :
    jacNormalizedRatMap n z k j =
      if j = k then
        (normalizedRatMap n z k / z k) * (1 + ∑ l ∈ Finset.univ.erase k, z k / (z k - z l))
      else
        (normalizedRatMap n z k / z k) * (1 - z k) * (-(z k / (z k - z j))) * (1 - z j)⁻¹ :=
  rfl

private lemma clm_eq_toLin'_of_single {n : ℕ} (L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    (M : Matrix (Fin n) (Fin n) ℂ) (h : ∀ k j : Fin n, L (Pi.single j 1) k = M k j) :
    L = (Matrix.toLin' M).toContinuousLinearMap := by
  ext v k
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℂ) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h k,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm]

theorem hasFDerivAt_normalizedRatMap {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ nonConvexDomain n) :
    HasFDerivAt (normalizedRatMap n)
      (Matrix.toLin' (jacNormalizedRatMap n z)).toContinuousLinearMap z := by
  have hk_ne : ∀ k : Fin n, z k ≠ 0 := fun k ↦ (hz.1 k).1
  have h1k_ne : ∀ k : Fin n, 1 - z k ≠ 0 := fun k ↦ sub_ne_zero.mpr (hz.1 k).2.symm
  have hdiff_ne : ∀ k j : Fin n, j ∈ Finset.univ.erase k → z k - z j ≠ 0 := fun k j hj ↦
    sub_ne_zero.mpr (hz.2.ne (Finset.mem_erase.mp hj).1.symm)
  let proj : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj
  have hcomp : ∀ k : Fin n, HasFDerivAt (fun x : Fin n → ℂ ↦ normalizedRatMap n x k)
      (∑ j : Fin n, jacNormalizedRatMap n z k j • proj j) z := by
    intro k
    let Q : (Fin n → ℂ) → ℂ := fun x ↦ ∏ l ∈ Finset.univ.erase k, (x k - x l)
    let Q' : (Fin n → ℂ) →L[ℂ] ℂ :=
      ∑ l ∈ Finset.univ.erase k, (∏ r ∈ (Finset.univ.erase k).erase l, (z k - z r)) •
        (proj k - proj l)
    have hQ : HasFDerivAt Q Q' z :=
      HasFDerivAt.finsetProd fun l _ ↦ (proj k - proj l).hasFDerivAt
    let num : (Fin n → ℂ) → ℂ := fun x ↦ -(x k * Q x)
    let num' : (Fin n → ℂ) →L[ℂ] ℂ := -(z k • Q' + Q z • proj k)
    have hnum : HasFDerivAt num num' z := ((proj k).hasFDerivAt.mul hQ).neg
    let den : (Fin n → ℂ) → ℂ := fun x ↦ ∏ l ∈ Finset.univ.erase k, (1 - x l)
    let den' : (Fin n → ℂ) →L[ℂ] ℂ :=
      ∑ l ∈ Finset.univ.erase k, (∏ r ∈ (Finset.univ.erase k).erase l, (1 - z r)) • (-proj l)
    have hden : HasFDerivAt den den' z :=
      HasFDerivAt.finsetProd fun l _ ↦
        ((hasFDerivAt_const (1 : ℂ) z).sub (proj l).hasFDerivAt).congr_fderiv (zero_sub (proj l))
    have hden_ne : den z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ h1k_ne l
    have hquot : HasFDerivAt (fun x : Fin n → ℂ ↦ normalizedRatMap n x k)
        (num z • (ContinuousLinearMap.toSpanSingleton ℂ (-(den z ^ 2)⁻¹)).comp den' +
          (den z)⁻¹ • num') z := by
      have heq : (fun x : Fin n → ℂ ↦ normalizedRatMap n x k) = fun x ↦ num x * (den x)⁻¹ :=
        funext fun x ↦ by simp [normalizedRatMap_apply, num, den, Q, div_eq_mul_inv]
      rw [heq]
      exact hnum.mul ((hasFDerivAt_inv hden_ne).comp z hden)
    refine hquot.congr_fderiv ?_
    ext v
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℂ) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, proj,
      ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (v j * ·) ?_
    by_cases hjk : j = k
    · subst hjk
      have hden'_j : den' (Pi.single j 1) = 0 := by
        simp only [den', FunLike.coe_sum, Finset.sum_apply, smul_apply,
          neg_apply, proj, ContinuousLinearMap.proj_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun l hl ↦ by
          simp [(Finset.mem_erase.mp hl).1.symm]
      have hQ'_j : Q' (Pi.single j 1) =
          ∑ l ∈ Finset.univ.erase j, ∏ r ∈ (Finset.univ.erase j).erase l, (z j - z r) := by
        simp only [Q', FunLike.coe_sum, Finset.sum_apply, smul_apply,
          sub_apply, proj, ContinuousLinearMap.proj_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun l hl ↦ by
          simp [(Finset.mem_erase.mp hl).1]
      have hsum_eq : z j * Q' (Pi.single j 1) =
          Q z * ∑ l ∈ Finset.univ.erase j, z j / (z j - z l) := by
        rw [hQ'_j, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hQ_eq := (Finset.mul_prod_erase (Finset.univ.erase j) (fun r ↦ z j - z r) hl).symm
        change Q z = (z j - z l) * ∏ r ∈ (Finset.univ.erase j).erase l, (z j - z r) at hQ_eq
        rw [hQ_eq]; field_simp [hdiff_ne j l hl]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hden'_j, zero_mul, mul_zero,
        zero_add, num', neg_apply, proj, ContinuousLinearMap.proj_apply,
        Pi.single_eq_same, mul_one, hsum_eq, jacNormalizedRatMap_apply, ite_true,
        normalizedRatMap_apply]
      change (den z)⁻¹ * -(Q z * ∑ l ∈ Finset.univ.erase j, z j / (z j - z l) + Q z) =
        (-(z j * Q z) / den z / z j) * (1 + ∑ l ∈ Finset.univ.erase j, z j / (z j - z l))
      field_simp [hk_ne j, hden_ne]; ring
    · have hj_mem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
      have hden'_j : den' (Pi.single j 1) =
          -(∏ r ∈ (Finset.univ.erase k).erase j, (1 - z r)) := by
        simp only [den', FunLike.coe_sum, Finset.sum_apply, smul_apply,
          neg_apply, proj, ContinuousLinearMap.proj_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) fun h ↦ (h hj_mem).elim]
        simp
      have hQ'_j : Q' (Pi.single j 1) =
          -(∏ r ∈ (Finset.univ.erase k).erase j, (z k - z r)) := by
        simp only [Q', FunLike.coe_sum, Finset.sum_apply, smul_apply,
          sub_apply, proj, ContinuousLinearMap.proj_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hjk, Ne.symm hlj])
          fun h ↦ (h hj_mem).elim]
        simp [hjk]
      have hQ_prod : ∏ r ∈ (Finset.univ.erase k).erase j, (z k - z r) = Q z / (z k - z j) := by
        have hQ_eq :=
          (Finset.mul_prod_erase (Finset.univ.erase k) (fun r ↦ z k - z r) hj_mem).symm
        change Q z = (z k - z j) * ∏ r ∈ (Finset.univ.erase k).erase j, (z k - z r) at hQ_eq
        rw [hQ_eq]; field_simp [hdiff_ne k j hj_mem]
      have hden_prod : ∏ r ∈ (Finset.univ.erase k).erase j, (1 - z r) = den z / (1 - z j) := by
        have hd_eq :=
          (Finset.mul_prod_erase (Finset.univ.erase k) (fun r ↦ 1 - z r) hj_mem).symm
        change den z = (1 - z j) * ∏ r ∈ (Finset.univ.erase k).erase j, (1 - z r) at hd_eq
        rw [hd_eq]; field_simp [h1k_ne j]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hden'_j, hden_prod, num',
        neg_apply, proj, ContinuousLinearMap.proj_apply, Pi.single_apply, Ne.symm hjk, ite_false,
        mul_zero, add_zero, hQ'_j, hQ_prod, jacNormalizedRatMap_apply, hjk, normalizedRatMap_apply]
      change -(z k * Q z) * (-(den z / (1 - z j)) * -(den z ^ 2)⁻¹) +
          (den z)⁻¹ * -(z k * -(Q z / (z k - z j))) =
        (-(z k * Q z) / den z / z k) * (1 - z k) * (-(z k / (z k - z j))) * (1 - z j)⁻¹
      field_simp [hk_ne k, h1k_ne j, hden_ne, hdiff_ne k j hj_mem]; ring
  refine (hasFDerivAt_pi.mpr hcomp).congr_fderiv (clm_eq_toLin'_of_single _ _ fun k j ↦ ?_)
  simp only [ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, proj,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) fun h ↦ (h (Finset.mem_univ j)).elim]
  simp

private noncomputable def auxMatrixM' (n : ℕ) (z : Fin n → ℂ) (k j : Fin n) : ℂ :=
  if j = k then 1 + ∑ l ∈ Finset.univ.erase k, z k / (z k - z l)
  else -(z k / (z k - z j))

private noncomputable def auxMatrixU (n : ℕ) (z : Fin n → ℂ) (r m : Fin n) : ℂ :=
  if (r : ℕ) ≤ (m : ℕ) then
    if r = m then
      if (m : ℕ) = 0 then 1 else ((n + 1 - (m : ℕ) : ℕ) : ℂ)
    else if (r : ℕ) = 0 then 0 else ∑ j : Fin n, z j ^ ((m : ℕ) - (r : ℕ))
  else 0

private lemma sub_pow_eq_mul_sum_Ico {a b : ℂ} :
    ∀ m : ℕ, 1 ≤ m →
      a * (a ^ m - b ^ m) = (a - b) * ∑ s ∈ Finset.Ico 1 (m + 1), a ^ s * b ^ (m - s)
  | 0, hm => by omega
  | 1, _ => by
    have h1 : Finset.Ico 1 2 = {1} := by decide
    rw [h1, Finset.sum_singleton]; simp; ring
  | m + 2, _ => by
    have ih := sub_pow_eq_mul_sum_Ico (a := a) (b := b) (m + 1) (by omega)
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 2)]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hsum_congr : ∑ s ∈ Finset.Ico 1 (m + 2), a ^ s * b ^ (m + 2 - s) =
        ∑ s ∈ Finset.Ico 1 (m + 2), (a ^ s * b ^ (m + 1 - s)) * b :=
      Finset.sum_congr rfl fun s hs ↦ by
        have hsm : s ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2
        rw [show m + 2 - s = (m + 1 - s) + 1 by omega, pow_succ]; ring
    rw [hsum_congr, ← Finset.sum_mul, mul_add, ← mul_assoc (a - b), ← ih,
      pow_succ _ (m + 1), pow_succ _ (m + 1)]
    ring

private lemma auxMatrixM'_mul_vandermonde {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    Matrix.of (auxMatrixM' n z) * Matrix.vandermonde z =
      Matrix.vandermonde z * Matrix.of (auxMatrixU n z) := by
  ext k m
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.vandermonde_apply]
  have hL : ∑ j : Fin n, auxMatrixM' n z k j * z j ^ (m : ℕ) =
      z k ^ (m : ℕ) + ∑ j ∈ Finset.univ.erase k,
        z k * (z k ^ (m : ℕ) - z j ^ (m : ℕ)) / (z k - z j) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [auxMatrixM', ite_true, add_mul, one_mul]
    rw [Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg (z k ^ (m : ℕ) + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [hjk]; ring
  rw [hL]
  by_cases hm0 : (m : ℕ) = 0
  · have hzero : ∑ j ∈ Finset.univ.erase k,
        z k * (z k ^ (m : ℕ) - z j ^ (m : ℕ)) / (z k - z j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hm0]
    rw [hzero, add_zero, hm0, pow_zero]
    rw [Finset.sum_eq_single m (fun r _ hrm ↦ by
        simp [auxMatrixU, show ¬ (r : ℕ) ≤ (m : ℕ) by omega])
      fun h ↦ (h (Finset.mem_univ m)).elim]
    simp [auxMatrixU, hm0]
  · have hm1 : 1 ≤ (m : ℕ) := Nat.pos_of_ne_zero hm0
    have hterm : ∀ j ∈ Finset.univ.erase k,
        z k * (z k ^ (m : ℕ) - z j ^ (m : ℕ)) / (z k - z j) =
          ∑ s ∈ Finset.Ico 1 ((m : ℕ) + 1), z k ^ s * z j ^ ((m : ℕ) - s) := fun j hj ↦ by
      have hkj : z k - z j ≠ 0 := sub_ne_zero.mpr (hz.ne (Finset.mem_erase.mp hj).1.symm)
      rw [sub_pow_eq_mul_sum_Ico (m : ℕ) hm1, mul_div_cancel_left₀ _ hkj]
    rw [Finset.sum_congr rfl hterm]
    have hsplit : ∑ j ∈ Finset.univ.erase k,
        ∑ s ∈ Finset.Ico 1 ((m : ℕ) + 1), z k ^ s * z j ^ ((m : ℕ) - s) =
        (∑ s ∈ Finset.Ico 1 ((m : ℕ) + 1), z k ^ s * ∑ j : Fin n, z j ^ ((m : ℕ) - s)) -
          ((m : ℕ) : ℂ) * z k ^ (m : ℕ) := by
      have hfull := (Finset.add_sum_erase Finset.univ
        (fun j : Fin n ↦ ∑ s ∈ Finset.Ico 1 ((m : ℕ) + 1), z k ^ s * z j ^ ((m : ℕ) - s))
        (Finset.mem_univ k)).symm
      have hswap : ∑ j : Fin n, ∑ s ∈ Finset.Ico 1 ((m : ℕ) + 1), z k ^ s * z j ^ ((m : ℕ) - s) =
          ∑ s ∈ Finset.Ico 1 ((m : ℕ) + 1), z k ^ s * ∑ j : Fin n, z j ^ ((m : ℕ) - s) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
      have hdiag : ∑ s ∈ Finset.Ico 1 ((m : ℕ) + 1), z k ^ s * z k ^ ((m : ℕ) - s) =
          ((m : ℕ) : ℂ) * z k ^ (m : ℕ) := by
        have hc : ∀ s ∈ Finset.Ico 1 ((m : ℕ) + 1),
            z k ^ s * z k ^ ((m : ℕ) - s) = z k ^ (m : ℕ) := fun s hs ↦ by
          have hsm : s ≤ (m : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2
          rw [← pow_add, Nat.add_sub_of_le hsm]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel]
        rw [nsmul_eq_mul]
      linear_combination -hfull - hdiag + hswap
    rw [hsplit, Finset.sum_Ico_succ_top hm1]
    simp only [Nat.sub_self, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hmain_lhs : z k ^ (m : ℕ) + ((∑ s ∈ Finset.Ico 1 (m : ℕ),
        z k ^ s * ∑ j : Fin n, z j ^ ((m : ℕ) - s)) + z k ^ (m : ℕ) * (n : ℂ) -
        ((m : ℕ) : ℂ) * z k ^ (m : ℕ)) =
        ((n + 1 - (m : ℕ) : ℕ) : ℂ) * z k ^ (m : ℕ) +
          ∑ s ∈ Finset.Ico 1 (m : ℕ), z k ^ s * ∑ j : Fin n, z j ^ ((m : ℕ) - s) := by
      rw [show (n + 1 - (m : ℕ) : ℕ) = n.succ - (m : ℕ) from rfl,
        Nat.cast_sub (Nat.le_succ_of_le m.isLt.le), Nat.cast_succ]; ring
    have hdiag_u : auxMatrixU n z m m = ((n + 1 - (m : ℕ) : ℕ) : ℂ) := by
      simp [auxMatrixU, hm0]
    rw [hmain_lhs, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), hdiag_u,
      mul_comm (z k ^ (m : ℕ))]
    refine congr_arg₂ (· + ·) rfl ?_
    let S_sub : Finset (Fin n) :=
      Finset.univ.filter fun r : Fin n ↦ 1 ≤ (r : ℕ) ∧ (r : ℕ) < (m : ℕ)
    have hS_sub : S_sub ⊆ Finset.univ.erase m := fun r hr ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_filter.mp hr).2.2.ne (congrArg Fin.val h), Finset.mem_univ r⟩
    have hrhs_sub : ∑ r ∈ Finset.univ.erase m, z k ^ (r : ℕ) * auxMatrixU n z r m =
        ∑ r ∈ S_sub, z k ^ (r : ℕ) * auxMatrixU n z r m := by
      symm
      refine Finset.sum_subset hS_sub fun r hr hrS ↦ ?_
      have hrm : r ≠ m := (Finset.mem_erase.mp hr).1
      simp only [S_sub, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hrS
      by_cases hr0 : (r : ℕ) = 0
      · simp [auxMatrixU, hrm, hr0]
      · have hnot : ¬ (r : ℕ) ≤ (m : ℕ) :=
          not_le_of_gt (lt_of_le_of_ne (hrS (Nat.pos_of_ne_zero hr0)) fun h ↦ hrm (Fin.ext h.symm))
        simp [auxMatrixU, hnot]
    rw [hrhs_sub]
    refine Finset.sum_bij (fun s hs ↦ ⟨s, lt_trans (Finset.mem_Ico.mp hs).2 m.isLt⟩)
      (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hs⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun r hr ↦ ⟨r.1, Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2, Fin.ext rfl⟩)
      (fun s hs ↦ ?_)
    have hs1 := (Finset.mem_Ico.mp hs).1
    have hsm := (Finset.mem_Ico.mp hs).2
    have hne : (⟨s, lt_trans hsm m.isLt⟩ : Fin n) ≠ m := fun h ↦ hsm.ne (congrArg Fin.val h)
    simp [auxMatrixU, hsm.le, hne, show s ≠ 0 by omega]

private lemma prod_succ_sub_eq_factorial :
    ∀ k : ℕ, ∏ i : Fin k, (k + 1 - (i : ℕ)) = (k + 1).factorial
  | 0 => by simp
  | k + 1 => by
    rw [Fin.prod_univ_succ]
    have hshift : ∏ i : Fin k, (k + 1 + 1 - (i.succ : ℕ)) = ∏ i : Fin k, (k + 1 - (i : ℕ)) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [Nat.succ_sub_succ]
    rw [Fin.val_zero, Nat.sub_zero, hshift, prod_succ_sub_eq_factorial k]
    exact (Nat.factorial_succ (k + 1)).symm

private lemma det_auxMatrixU {n : ℕ} (z : Fin n → ℂ) :
    (Matrix.of (auxMatrixU n z)).det = (n.factorial : ℂ) := by
  have hup : (Matrix.of (auxMatrixU n z)).IsUpperTriangular := fun i j hij ↦ by
    have hnot : ¬ (i : ℕ) ≤ (j : ℕ) := not_le_of_gt (Fin.lt_def.mp hij)
    simp [auxMatrixU, hnot]
  rw [Matrix.det_of_isUpperTriangular hup]
  cases n with
  | zero => simp
  | succ k =>
    rw [Fin.prod_univ_succ]
    have h0 : Matrix.of (auxMatrixU (k + 1) z) 0 0 = 1 := by simp [auxMatrixU]
    have hrest : ∏ i : Fin k, Matrix.of (auxMatrixU (k + 1) z) i.succ i.succ =
        ((∏ i : Fin k, (k + 1 - (i : ℕ)) : ℕ) : ℂ) := by
      push_cast
      exact Finset.prod_congr rfl fun i _ ↦ by simp [auxMatrixU, Nat.succ_sub_succ]
    rw [h0, one_mul, hrest, prod_succ_sub_eq_factorial k]

private lemma det_auxMatrixM' {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    (Matrix.of (auxMatrixM' n z)).det = (n.factorial : ℂ) := by
  have hmul := congrArg Matrix.det (auxMatrixM'_mul_vandermonde hz)
  rw [Matrix.det_mul, Matrix.det_mul, det_auxMatrixU z,
    mul_comm (Matrix.of (auxMatrixM' n z)).det] at hmul
  exact mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hz) hmul

/-- **Exact Jacobian determinant of `normalizedRatMap n`** (`main.tex:508–512`): for every
$z \in U \subseteq \mathbb{C}^n$,
$\det(\partial F(z)) = n! \prod_{k=0}^{n-1} F_k(z) / z_k \neq 0$. -/
theorem det_jacNormalizedRatMap {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ nonConvexDomain n) :
    (jacNormalizedRatMap n z).det =
      (n.factorial : ℂ) * ∏ k : Fin n, (normalizedRatMap n z k / z k) := by
  let d₁ : Fin n → ℂ := fun k ↦ (normalizedRatMap n z k / z k) * (1 - z k)
  let d₂ : Fin n → ℂ := fun j ↦ (1 - z j)⁻¹
  have hfac : jacNormalizedRatMap n z =
      Matrix.diagonal d₁ * Matrix.of (auxMatrixM' n z) * Matrix.diagonal d₂ := by
    ext k j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, d₁, d₂, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hjk : j = k
    · subst hjk
      have h1k : 1 - z j ≠ 0 := sub_ne_zero.mpr (hz.1 j).2.symm
      simp only [jacNormalizedRatMap_apply, auxMatrixM', ite_true, mul_assoc]
      field_simp [h1k]
    · simp [jacNormalizedRatMap_apply, auxMatrixM', hjk, mul_assoc]
  have hprod : (∏ k : Fin n, d₁ k) * (∏ j : Fin n, d₂ j) =
      ∏ k : Fin n, (normalizedRatMap n z k / z k) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have h1k : 1 - z k ≠ 0 := sub_ne_zero.mpr (hz.1 k).2.symm
    dsimp [d₁, d₂]; field_simp [h1k]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    det_auxMatrixM' hz.2]
  calc (∏ k : Fin n, d₁ k) * (n.factorial : ℂ) * (∏ j : Fin n, d₂ j)
      = (n.factorial : ℂ) * ((∏ k : Fin n, d₁ k) * (∏ j : Fin n, d₂ j)) := by ring
    _ = (n.factorial : ℂ) * ∏ k : Fin n, (normalizedRatMap n z k / z k) := by rw [hprod]

theorem det_jacNormalizedRatMap_ne_zero {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ nonConvexDomain n) :
    (jacNormalizedRatMap n z).det ≠ 0 := by
  rw [det_jacNormalizedRatMap hz]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero (normalizedRatMap_ne_zero hz k) (hz.1 k).1)

theorem isInvertible_fderiv_normalizedRatMap {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ nonConvexDomain n) :
    ∃ e : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ),
      (e : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) = fderiv ℂ (normalizedRatMap n) z := by
  let L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    (Matrix.toLin' (jacNormalizedRatMap n z)).toContinuousLinearMap
  have hL : L = fderiv ℂ (normalizedRatMap n) z := (hasFDerivAt_normalizedRatMap hz).fderiv.symm
  have hdet : L.det ≠ 0 := by
    change LinearMap.det (Matrix.toLin' (jacNormalizedRatMap n z)) ≠ 0
    rw [LinearMap.det_toLin']
    exact det_jacNormalizedRatMap_ne_zero hz
  refine ⟨L.toContinuousLinearEquivOfDetNeZero hdet, ?_⟩
  ext v k
  simp [hL]

/-! ### Section 3.10B: $S'$ as an $n$-Dim Embedded Submanifold of $\mathbb{C}^n$ -/

/-- **Embedded submanifold structure on $S'$ (`main.tex:499–503`)**: for every $n$, the normalized
non-$n$-convex locus `nonConvexNormalizedSet n` is a $C^\infty$ embedded submanifold of
$\mathbb{C}^n$ of real dimension $n$. -/
theorem isEmbeddedSubmanifold_nonConvexNormalizedSet (n : ℕ) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin n → ℂ) ⊤ n (nonConvexNormalizedSet n) := by
  have hfin : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
    rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex, mul_comm]
  have hdim_le : n ≤ Module.finrank ℝ (Fin n → ℂ) := by omega
  have hdim_sub : Module.finrank ℝ (Fin n → ℂ) - n = n := by omega
  refine Manifold.isEmbeddedSubmanifold_of_local_submersion (I := 𝓘(ℝ, Fin n → ℂ))
    (hr := by simp) hdim_le fun z₀ hz₀ ↦ ?_
  have hz₀_dom : z₀ ∈ nonConvexDomain n := hz₀.1
  let U : Set (Fin n → ℂ) :=
    nonConvexDomain n ∩ {z : Fin n → ℂ | ∀ k : Fin n, 0 < (normalizedRatMap n z k).re}
  have hU_open : IsOpen U := by
    have hpi_open : IsOpen {w : Fin n → ℂ | ∀ k : Fin n, 0 < (w k).re} := by
      have heq : {w : Fin n → ℂ | ∀ k : Fin n, 0 < (w k).re} =
          ⋂ k : Fin n, (fun w : Fin n → ℂ ↦ (w k).re) ⁻¹' Set.Ioi 0 := by ext w; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun k ↦
        isOpen_Ioi.preimage (Complex.continuous_re.comp (continuous_apply k))
    exact (contDiffOn_normalizedRatMap n).continuousOn.isOpen_inter_preimage
      (isOpen_nonConvexDomain n) hpi_open
  have hz₀_U : z₀ ∈ U :=
    ⟨hz₀_dom, fun k ↦ ((mem_nonConvexNormalizedSet_iff_im_zero_re_pos hz₀_dom).mp hz₀ k).2⟩
  let L : (Fin n → ℂ) →L[ℝ] (Fin (Module.finrank ℝ (Fin n → ℂ) - n) → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      Complex.imCLM.comp (ContinuousLinearMap.proj (Fin.cast hdim_sub i))
  let g : (Fin n → ℂ) → (Fin (Module.finrank ℝ (Fin n → ℂ) - n) → ℝ) :=
    fun z ↦ L (normalizedRatMap n z)
  have hg_smooth : ContMDiffOn 𝓘(ℝ, Fin n → ℂ)
      𝓘(ℝ, Fin (Module.finrank ℝ (Fin n → ℂ) - n) → ℝ) ⊤ g U := by
    rw [contMDiffOn_iff_contDiffOn]
    exact L.contDiff.contDiffOn.comp
      ((contDiffOn_normalizedRatMap n).restrict_scalars ℝ |>.mono Set.inter_subset_left)
      fun _ _ ↦ Set.mem_univ _
  have hZU : nonConvexNormalizedSet n ∩ U = {z ∈ U | g z = 0} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hzU⟩
      exact ⟨hzU, funext fun i ↦
        ((mem_nonConvexNormalizedSet_iff_im_zero_re_pos hzU.1).mp hz (Fin.cast hdim_sub i)).1⟩
    · rintro ⟨hzU, hgz⟩
      refine ⟨(mem_nonConvexNormalizedSet_iff_im_zero_re_pos hzU.1).mpr fun k ↦ ⟨?_, hzU.2 k⟩, hzU⟩
      have hk := congrFun hgz (Fin.cast hdim_sub.symm k)
      simpa [g, L] using hk
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, Fin n → ℂ)
      𝓘(ℝ, Fin (Module.finrank ℝ (Fin n → ℂ) - n) → ℝ) g z₀) := by
    obtain ⟨e, he⟩ := isInvertible_fderiv_normalizedRatMap hz₀_dom
    have he' : (e : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) =
        (Matrix.toLin' (jacNormalizedRatMap n z₀)).toContinuousLinearMap :=
      he.trans (hasFDerivAt_normalizedRatMap hz₀_dom).fderiv
    have hF_diff : HasFDerivAt (normalizedRatMap n)
        ((e : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).restrictScalars ℝ) z₀ :=
      (he' ▸ (hasFDerivAt_normalizedRatMap hz₀_dom)).restrictScalars ℝ
    have hg_diff : HasFDerivAt g
        (L.comp ((e : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).restrictScalars ℝ)) z₀ :=
      L.hasFDerivAt.comp z₀ hF_diff
    rw [mfderiv_eq_fderiv, hg_diff.fderiv]
    intro y
    refine ⟨e.symm (fun k ↦ (y (Fin.cast hdim_sub.symm k) : ℂ) * Complex.I), ?_⟩
    change L (e (e.symm (fun k ↦ (y (Fin.cast hdim_sub.symm k) : ℂ) * Complex.I))) = y
    rw [e.apply_symm_apply]
    ext i
    simp [L]
  exact ⟨U, g, hU_open, hz₀_U, hg_smooth, hZU, hsurj⟩

end Papers.arxiv_2403_14529
