module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Ashish Gupta and Sugata Mandal, "Linear Algebra and Galois Theory", arXiv:2405.18121,
   https://arxiv.org/abs/2405.18121. Original paper copyright (c) 2024 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import «Papers».arxiv_2405_18121.DualAndRankOne
public import «Papers».arxiv_2405_18121.GaloisDeterminant
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Sylow

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Norm.Basic

/-!
# Determinants Associated to Hyperplanes in a Galois Extension

This module formalizes Subsection 1.3 (lines 163–238) of *Linear Algebra and Galois Theory* by
Ashish Gupta and Sugata Mandal (`arXiv:2405.18121`), covering the trace-zero hyperplane
$H_0 = \ker(\mathrm{Tr}_{L/K})$, the associated determinant endomorphism $\theta(x) = \det E(x)$,
Theorem 1.2 (Gow–Quinlan Corollary 2), the repaired Corollary 1.1 (Gow–Quinlan Theorem 6), and
Theorem 1.3 for arbitrary $K$-hyperplanes $H = \ker(\mathrm{Tr} \cdot a)$ with norm factor
$N_{L/K}(a^{-1}) \det E_1$, together with an odd-degree counterexample for $E_1$ on
$\mathbb{F}_{27}/\mathbb{F}_3$.

## Main declarations

* `Algebra.traceZeroHyperplane`, `Algebra.finrank_traceZeroHyperplane`,
  `Matrix.traceZeroHyperplaneMatrix`, `Matrix.traceZeroExtensionMatrix`,
  `Algebra.traceZeroDetEnd`: the trace-zero hyperplane $H_0 = \ker(\mathrm{Tr}_{L/K})$, its
  $(m) \times (m)$ Galois matrix $E_1$, the $x$-dependent $(m + 1) \times (m + 1)$ matrix $E(x)$,
  and the induced $K$-endomorphism $\theta(x) = \det E(x)$.
* `Algebra.ker_traceZeroDetEnd_eq`, `Algebra.finrank_range_traceZeroDetEnd_eq_one`,
  `Algebra.traceZeroDetEnd_eq_tensorDualEquivEnd_det`:
  $\ker \theta = H_0$, $\mathrm{rk}(\theta) = 1$, and **Theorem 1.2** (Gow–Quinlan Corollary 2):
  $\theta = (\det E_1) \otimes \mathrm{Tr}$ (identifying $c = \det E_1$).
* `Algebra.isUnit_traceZeroHyperplaneMatrix`,
  `Algebra.det_traceZeroHyperplaneMatrix_mem_range_of_char_two_or_odd_or_not_isCyclic`,
  `Algebra.exists_unique_quadraticField_and_det_traceZeroHyperplaneMatrix_eq_mul`,
  `Algebra.det_traceZeroHyperplaneMatrix_eq_mul_of_eq_unique_quadraticField`:
  **Repaired Corollary 1.1** (Gow–Quinlan Theorem 6) with the odd-degree parity repair.
* `Algebra.hyperplane_eq_ker_dualMulRight_trace`, `Matrix.hyperplaneExtensionMatrix`,
  `Algebra.hyperplaneDetEnd`, `Algebra.hyperplaneDetEnd_eq_tensorDualEquivEnd_norm_mul_det`:
  **Theorem 1.3** characterizing every $K$-hyperplane $H \le L$ as
  $a^{-1} H_0 = \ker(\mathrm{Tr} \cdot a)$ for $a \ne 0$, showing
  $\theta_H = d \otimes (\mathrm{Tr} \cdot a)$ with $d = N_{L/K}(a^{-1}) \det E_1$.
* `Algebra.traceZeroHyperplaneMatrix_odd_degree_erratum_counterexample`: counterexample on
  $\mathbb{F}_{27}/\mathbb{F}_3$ showing that Corollary 1.1(ii) fails without the $2 \mid n$
  (nontrivial Sylow $2$-subgroup) hypothesis.

## Source correspondence

* Subsection 1.3 (*Determinants associated to hyperplanes*; all declarations scoped under
  `namespace Papers.arxiv_2405_18121`):
  * Trace-zero hyperplane and endomorphism $\theta$: `Algebra.traceZeroHyperplane`,
    `Matrix.traceZeroExtensionMatrix`, `Matrix.traceZeroHyperplaneMatrix`,
    `Algebra.traceZeroDetEnd`, `Algebra.ker_traceZeroDetEnd_eq`,
    `Algebra.finrank_range_traceZeroDetEnd_eq_one`.
  * Theorem 1.2 (Gow–Quinlan Corollary 2): `Algebra.traceZeroDetEnd_eq_tensorDualEquivEnd_det`,
    `Algebra.traceZeroDetEnd_apply`.
  * Corollary 1.1 (Gow–Quinlan Theorem 6; see `README.md` for formalization notes on the
    degree-parity hypothesis):
    `Algebra.isUnit_traceZeroHyperplaneMatrix`,
    `Algebra.det_traceZeroHyperplaneMatrix_mem_range_of_char_two_or_odd_or_not_isCyclic`,
    `Algebra.exists_unique_quadraticField_and_det_traceZeroHyperplaneMatrix_eq_mul`,
    `Algebra.det_traceZeroHyperplaneMatrix_eq_mul_of_eq_unique_quadraticField`.
  * General $K$-hyperplanes and Theorem 1.3:
    `Algebra.hyperplane_eq_ker_dualMulRight_trace`, `Algebra.hyperplane_eq_smul_inv_traceZero`,
    `Matrix.hyperplaneExtensionMatrix`, `Algebra.hyperplaneDetEnd`,
    `Algebra.hyperplaneDetEnd_eq_tensorDualEquivEnd_norm_mul_det`,
    `Algebra.hyperplaneDetEnd_apply`.
-/

@[expose] public section

open scoped IntermediateField Matrix TensorProduct

namespace Papers.arxiv_2405_18121

section HyperplaneDeterminants

namespace Algebra

/-- The trace-zero $K$-hyperplane $H_0 = \ker(\mathrm{Tr}_{L/K}) \le_K L$. -/
noncomputable def traceZeroHyperplane (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Submodule K L :=
  LinearMap.ker (Algebra.trace K L)

/-- Definitional unfolding of `Algebra.traceZeroHyperplane`. -/
theorem traceZeroHyperplane_def (K L : Type*) [Field K] [Field L] [Algebra K L] :
    traceZeroHyperplane K L = LinearMap.ker (Algebra.trace K L) :=
  rfl

/-- Membership characterization for `Algebra.traceZeroHyperplane`. -/
@[simp, grind =]
theorem mem_traceZeroHyperplane_iff {K L : Type*} [Field K] [Field L] [Algebra K L] {x : L} :
    x ∈ traceZeroHyperplane K L ↔ Algebra.trace K L x = 0 :=
  Iff.rfl

/-- For a finite separable extension $L/K$, $\mathrm{Tr}_{L/K} : L \to_K K$ is surjective and
the trace-zero hyperplane $H_0 = \ker(\mathrm{Tr}_{L/K})$ has $K$-dimension $[L : K] - 1$. -/
theorem finrank_traceZeroHyperplane (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Module.finrank K (traceZeroHyperplane K L) + 1 = Module.finrank K L := by
  have hne : (Algebra.trace K L : L →ₗ[K] K) ≠ 0 := by
    intro h0
    have h1 : (Algebra.traceDualEquiv K L) 1 = 0 := by
      ext x
      have hx := LinearMap.congr_fun h0 x
      simpa using hx
    have h10 : (1 : L) = 0 := (Algebra.traceDualEquiv K L).injective (by simp at h1)
    exact one_ne_zero h10
  obtain ⟨x, hx⟩ : ∃ x : L, Algebra.trace K L x ≠ 0 := by
    by_contra! hall
    exact hne (LinearMap.ext hall)
  have hrange : LinearMap.range (Algebra.trace K L) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    refine ⟨(c * (Algebra.trace K L x)⁻¹) • x, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  have hnull := LinearMap.finrank_range_add_finrank_ker (Algebra.trace K L)
  rw [hrange, finrank_top, Module.finrank_self, ← traceZeroHyperplane_def, add_comm] at hnull
  exact hnull

end Algebra

namespace Matrix

/-- The $m \times m$ Galois matrix $E_1 = (\sigma_{j+1}(b_i))$ formed by omitting the first column
of a Galois enumeration $\sigma : \mathrm{Fin}\,(m + 1) \simeq \mathrm{Gal}(L/K)$ and taking a
$K$-basis (or tuple) $b : \mathrm{Fin}\,m \to L$ of the trace-zero hyperplane $H_0$. -/
def traceZeroHyperplaneMatrix {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L] {m : ℕ}
    (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Fin m → L) : Matrix (Fin m) (Fin m) L :=
  Matrix.of fun i j ↦ σ j.succ (b i)

/-- Entrywise evaluation of `Matrix.traceZeroHyperplaneMatrix`. -/
@[simp, grind =]
theorem traceZeroHyperplaneMatrix_apply {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Fin m → L) (i j : Fin m) :
    traceZeroHyperplaneMatrix σ b i j = σ j.succ (b i) :=
  rfl

/-- The $x$-dependent $(m + 1) \times (m + 1)$ matrix $E(x)$ whose $0$-th row is
$(\sigma_0(x), \dots, \sigma_m(x))$ and whose remaining rows are $(\sigma_j(b_i))$. -/
def traceZeroExtensionMatrix {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L] {m : ℕ}
    (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Fin m → L) (x : L) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
  Matrix.galoisMatrix σ (Fin.cons x b)

/-- Entrywise evaluation of `Matrix.traceZeroExtensionMatrix` on the $0$-th row. -/
@[simp, grind =]
theorem traceZeroExtensionMatrix_zero {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Fin m → L) (x : L) (j : Fin (m + 1)) :
    traceZeroExtensionMatrix σ b x 0 j = σ j x :=
  rfl

/-- Entrywise evaluation of `Matrix.traceZeroExtensionMatrix` on rows `i.succ`. -/
@[simp, grind =]
theorem traceZeroExtensionMatrix_succ {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Fin m → L) (x : L)
    (i : Fin m) (j : Fin (m + 1)) :
    traceZeroExtensionMatrix σ b x i.succ j = σ j (b i) :=
  rfl

/-- The minor obtained by deleting row $0$ and column $0$ from `traceZeroExtensionMatrix σ b x`
equals `traceZeroHyperplaneMatrix σ b`. -/
@[simp, grind =]
theorem traceZeroExtensionMatrix_submatrix_succ {K L : Type*} [CommSemiring K] [Semiring L]
    [Algebra K L] {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Fin m → L) (x : L) :
    (traceZeroExtensionMatrix σ b x).submatrix Fin.succ Fin.succ =
      traceZeroHyperplaneMatrix σ b := by
  ext i j
  rfl

/-- The $x$-dependent $(m + 1) \times (m + 1)$ matrix $D(x)$ attached to a hyperplane basis
`c : Fin m → L`. -/
def hyperplaneExtensionMatrix {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L] {m : ℕ}
    (σ : Fin (m + 1) ≃ Gal(L/K)) (c : Fin m → L) (x : L) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
  Matrix.galoisMatrix σ (Fin.cons x c)

/-- Entrywise evaluation of `Matrix.hyperplaneExtensionMatrix` on row $0$. -/
@[simp, grind =]
theorem hyperplaneExtensionMatrix_zero {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K)) (c : Fin m → L) (x : L) (j : Fin (m + 1)) :
    hyperplaneExtensionMatrix σ c x 0 j = σ j x :=
  rfl

/-- Entrywise evaluation of `Matrix.hyperplaneExtensionMatrix` on rows `i.succ`. -/
@[simp, grind =]
theorem hyperplaneExtensionMatrix_succ {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K)) (c : Fin m → L) (x : L)
    (i : Fin m) (j : Fin (m + 1)) :
    hyperplaneExtensionMatrix σ c x i.succ j = σ j (c i) :=
  rfl

end Matrix

namespace Algebra

section TraceZeroEndomorphism

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

private lemma det_traceZeroExtensionMatrix_eq {m : ℕ}
    (σ : Fin (m + 1) ≃ Gal(L/K)) {b : Fin m → L}
    (hb : ∀ i : Fin m, Algebra.trace K L (b i) = 0) (x : L) :
    (Matrix.traceZeroExtensionMatrix σ b x).det =
      (Matrix.traceZeroHyperplaneMatrix σ b).det * algebraMap K L (Algebra.trace K L x) := by
  classical
  let E := Matrix.traceZeroExtensionMatrix σ b x
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
    Matrix.of fun k j ↦ if j = 0 then 1 else if k = j then 1 else 0
  have hC_tri : Cᵀ.BlockTriangular _root_.id := by
    intro k j hkj
    have hne : j ≠ k := ne_of_lt hkj
    have hk0 : k ≠ 0 := fun hk0 ↦ by
      rw [hk0] at hkj
      exact absurd hkj (not_lt_of_ge (Fin.zero_le j))
    simp [C, hk0, hne]
  have hC_det : C.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hC_tri]
    exact Finset.prod_eq_one fun j _ ↦ by
      by_cases hj0 : j = 0 <;> simp [C, hj0]
  let E' : Matrix (Fin (m + 1)) (Fin (m + 1)) L := E * C
  have hE'_col0 : ∀ r : Fin (m + 1), E' r 0 = ∑ j : Fin (m + 1), E r j := fun r ↦ by
    simp only [E', Matrix.mul_apply, C, Matrix.of_apply, ↓reduceIte, mul_one]
  have hsum_tr (y : L) : ∑ j : Fin (m + 1), σ j y = algebraMap K L (Algebra.trace K L y) := by
    rw [Equiv.sum_comp σ (fun g : Gal(L/K) ↦ g y)]
    simp [trace_eq_sum_automorphisms]
  have hE'_00 : E' 0 0 = algebraMap K L (Algebra.trace K L x) := by
    rw [hE'_col0 0]
    simp only [E, Matrix.traceZeroExtensionMatrix_zero]
    exact hsum_tr x
  have hE'_succ0 (i : Fin m) : E' i.succ 0 = 0 := by
    rw [hE'_col0 i.succ]
    simp only [E, Matrix.traceZeroExtensionMatrix_succ]
    rw [hsum_tr (b i), hb i, map_zero]
  have hE'_succ_succ (i j : Fin m) :
      E' i.succ j.succ = Matrix.traceZeroHyperplaneMatrix σ b i j := by
    dsimp only [E']
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [E, C, Fin.succ_ne_zero]
    · intro k _ hk
      have hk0 : j.succ ≠ 0 := Fin.succ_ne_zero j
      simp [C, hk0, hk]
    · intro hnot
      exact absurd (Finset.mem_univ j.succ) hnot
  have hdet_E' : E'.det =
      E' 0 0 * ((E'.submatrix Fin.succ Fin.succ).det) := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single 0]
    · simp [Fin.succAbove_zero]
    · intro r _ hr
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hr
      rw [hE'_succ0 i, mul_zero, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ 0) hnot
  have hsub : E'.submatrix Fin.succ Fin.succ = Matrix.traceZeroHyperplaneMatrix σ b := by
    ext i j
    exact hE'_succ_succ i j
  calc (Matrix.traceZeroExtensionMatrix σ b x).det
      = E.det * C.det := by rw [hC_det, mul_one]
    _ = E'.det := (Matrix.det_mul E C).symm
    _ = E' 0 0 * (Matrix.traceZeroHyperplaneMatrix σ b).det := by rw [hdet_E', hsub]
    _ = (Matrix.traceZeroHyperplaneMatrix σ b).det * algebraMap K L (Algebra.trace K L x) := by
      rw [hE'_00, mul_comm]

/-- The $K$-linear endomorphism $\theta(x) = \det E(x)$ on $L$ induced by a $K$-basis `b` of
$H_0 = \ker(\mathrm{Tr}_{L/K})$ and a Galois enumeration $\sigma : \mathrm{Fin}\,(m + 1) \simeq
\mathrm{Gal}(L/K)$. -/
noncomputable def traceZeroDetEnd {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Fin m → L)
    (hb : ∀ i : Fin m, Algebra.trace K L (b i) = 0) : Module.End K L where
  toFun x := (Matrix.traceZeroExtensionMatrix σ b x).det
  map_add' x y := by
    rw [det_traceZeroExtensionMatrix_eq σ hb (x + y),
      det_traceZeroExtensionMatrix_eq σ hb x,
      det_traceZeroExtensionMatrix_eq σ hb y,
      map_add, map_add, mul_add]
  map_smul' c x := by
    rw [det_traceZeroExtensionMatrix_eq σ hb (c • x),
      det_traceZeroExtensionMatrix_eq σ hb x,
      map_smul, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
    ring

/-- Evaluation of `Algebra.traceZeroDetEnd` at $x \in L$ gives $\det E(x)$. -/
@[simp, grind =]
theorem traceZeroDetEnd_apply_det {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Fin m → L)
    (hb : ∀ i : Fin m, Algebra.trace K L (b i) = 0) (x : L) :
    traceZeroDetEnd σ b hb x = (Matrix.traceZeroExtensionMatrix σ b x).det :=
  rfl

/-- **Theorem 1.2** (Gupta–Mandal, Subsection 1.3; Gow–Quinlan Corollary 2), tensor form:
the rank-one endomorphism $\theta(x) = \det E(x)$ corresponds under $L \otimes_K L^\ast \cong
\mathrm{End}_K(L)$ to $(\det E_1) \otimes \mathrm{Tr}_{L/K}$. -/
theorem traceZeroDetEnd_eq_tensorDualEquivEnd_det {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K))
    (b : Fin m → L) (hb : ∀ i : Fin m, Algebra.trace K L (b i) = 0) :
    traceZeroDetEnd σ b hb =
      TensorProduct.tensorDualEquivEnd K L
        ((Matrix.traceZeroHyperplaneMatrix σ b).det ⊗ₜ[K] Algebra.trace K L) := by
  ext x
  rw [traceZeroDetEnd_apply_det, det_traceZeroExtensionMatrix_eq σ hb x,
    TensorProduct.tensorDualEquivEnd_tmul, Algebra.smul_def, mul_comm]

/-- Explicit scalar formula for Theorem 1.2:
$\theta(x) = \det(E(x)) = \det(E_1) \cdot \mathrm{Tr}_{L/K}(x)$. -/
theorem traceZeroDetEnd_apply {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Fin m → L)
    (hb : ∀ i : Fin m, Algebra.trace K L (b i) = 0) (x : L) :
    traceZeroDetEnd σ b hb x =
      Algebra.trace K L x • (Matrix.traceZeroHyperplaneMatrix σ b).det := by
  rw [traceZeroDetEnd_eq_tensorDualEquivEnd_det σ b hb, TensorProduct.tensorDualEquivEnd_tmul]

/-- **Corollary 1.1(0)** (Gow–Quinlan Theorem 6):
for any $K$-basis $b$ of the trace-zero hyperplane $H_0 = \ker(\mathrm{Tr}_{L/K})$, the
$(n - 1) \times (n - 1)$ matrix $E_1 = (\sigma_j(b_i))_{2 \le i,j \le n}$ is invertible. -/
theorem isUnit_traceZeroHyperplaneMatrix {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K))
    (b : Module.Basis (Fin m) K (traceZeroHyperplane K L)) :
    IsUnit (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : L))) := by
  have hfin_eq : Module.finrank K (traceZeroHyperplane K L) = m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hfinL : Module.finrank K L = m + 1 := by
    rw [← finrank_traceZeroHyperplane K L, hfin_eq]
  obtain ⟨b₀, hb₀_ne⟩ : ∃ b₀ : L, Algebra.trace K L b₀ ≠ 0 := by
    by_contra! hall
    have htop : traceZeroHyperplane K L = ⊤ :=
      Submodule.eq_top_iff'.mpr fun x ↦ (mem_traceZeroHyperplane_iff).mpr (hall x)
    have hfin_top : Module.finrank K (traceZeroHyperplane K L) = Module.finrank K L := by
      rw [htop, finrank_top]
    omega
  let x : Fin (m + 1) → L := Fin.cons b₀ (fun i ↦ (b i : L))
  have hx_li : LinearIndependent K x := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have htr0 : Algebra.trace K L (∑ i : Fin (m + 1), a i • x i) = 0 := by
      rw [ha, map_zero]
    rw [Fin.sum_univ_succ, map_add, map_smul, smul_eq_mul] at htr0
    have hsum_tr : Algebra.trace K L (∑ i : Fin m, a i.succ • (b i : L)) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, smul_eq_mul, (mem_traceZeroHyperplane_iff).mp (b i).2, mul_zero]
    simp only [x, Fin.cons_zero, Fin.cons_succ] at htr0
    rw [hsum_tr, add_zero] at htr0
    have ha0 : a 0 = 0 := (mul_eq_zero.mp htr0).resolve_right hb₀_ne
    rw [Fin.sum_univ_succ] at ha
    simp only [x, Fin.cons_zero, Fin.cons_succ, ha0, zero_smul, zero_add] at ha
    have hsum_H : ∑ i : Fin m, a i.succ • b i = 0 := by
      apply Subtype.ext
      simpa using ha
    have ha_succ := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ a i.succ)
      hsum_H
    intro i
    cases i using Fin.cases with
    | zero => exact ha0
    | succ j => exact ha_succ j
  have hunit_E : IsUnit (Matrix.traceZeroExtensionMatrix σ (fun i ↦ (b i : L)) b₀) :=
    (linearIndependent_iff_isUnit_galoisMatrix σ x).mp hx_li
  have hdet_E_ne : (Matrix.traceZeroExtensionMatrix σ (fun i ↦ (b i : L)) b₀).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit_E)
  have hb_tr : ∀ i : Fin m, Algebra.trace K L (b i : L) = 0 := fun i ↦
    (mem_traceZeroHyperplane_iff).mp (b i).2
  rw [det_traceZeroExtensionMatrix_eq σ hb_tr b₀] at hdet_E_ne
  have hdet_E1_ne : (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : L))).det ≠ 0 :=
    left_ne_zero_of_mul hdet_E_ne
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact hdet_E1_ne

/-- When $b$ is a $K$-basis of $H_0 = \ker(\mathrm{Tr}_{L/K})$, the kernel of
$\theta = \mathrm{traceZeroDetEnd}$ is precisely $H_0$. -/
theorem ker_traceZeroDetEnd_eq {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K))
    (b : Module.Basis (Fin m) K (traceZeroHyperplane K L)) :
    LinearMap.ker (traceZeroDetEnd σ (fun i ↦ (b i : L))
      fun i ↦ (mem_traceZeroHyperplane_iff).mp (b i).2) = traceZeroHyperplane K L := by
  have hb_tr : ∀ i : Fin m, Algebra.trace K L (b i : L) = 0 := fun i ↦
    (mem_traceZeroHyperplane_iff).mp (b i).2
  have hunit := isUnit_traceZeroHyperplaneMatrix σ b
  have hdet_ne : (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : L))).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  ext x
  rw [LinearMap.mem_ker, traceZeroDetEnd_apply_det, det_traceZeroExtensionMatrix_eq σ hb_tr x,
    mul_eq_zero, or_iff_right hdet_ne, mem_traceZeroHyperplane_iff]
  exact ⟨fun h ↦ (algebraMap K L).injective (by simpa using h), fun h ↦ by simp [h]⟩

/-- When $b$ is a $K$-basis of $H_0$, $\theta(x) = \det E(x)$ is a rank-one endomorphism of
$L/K$. -/
theorem finrank_range_traceZeroDetEnd_eq_one {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K))
    (b : Module.Basis (Fin m) K (traceZeroHyperplane K L)) :
    Module.finrank K (LinearMap.range (traceZeroDetEnd σ (fun i ↦ (b i : L))
      fun i ↦ (mem_traceZeroHyperplane_iff).mp (b i).2)) = 1 := by
  have hb_tr : ∀ i : Fin m, Algebra.trace K L (b i : L) = 0 := fun i ↦
    (mem_traceZeroHyperplane_iff).mp (b i).2
  have hunit := isUnit_traceZeroHyperplaneMatrix σ b
  have hdet_ne : (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : L))).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  rw [traceZeroDetEnd_eq_tensorDualEquivEnd_det, finrank_range_end_eq_one_iff]
  refine ⟨(Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : L))).det, 1, hdet_ne, one_ne_zero,
    ?_⟩
  simp

private lemma traceZeroHyperplane_basis_exists_extension {m : ℕ}
    (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Module.Basis (Fin m) K (traceZeroHyperplane K L)) :
    ∃ x : Fin (m + 1) → L, ∃ b₀ : L,
      Algebra.trace K L b₀ = 1 ∧
      x = Fin.cons b₀ (fun i ↦ (b i : L)) ∧
      LinearIndependent K x ∧
      (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : L))).det =
        (Matrix.galoisMatrix σ x).det := by
  have hne : (Algebra.trace K L : L →ₗ[K] K) ≠ 0 := by
    intro h0
    have h1 : (Algebra.traceDualEquiv K L) 1 = 0 := by
      ext y
      have hy := LinearMap.congr_fun h0 y
      simpa using hy
    exact one_ne_zero ((Algebra.traceDualEquiv K L).injective (by simp at h1))
  obtain ⟨u, hu⟩ : ∃ u : L, Algebra.trace K L u ≠ 0 := by
    by_contra! hall
    exact hne (LinearMap.ext hall)
  let b₀ : L := (Algebra.trace K L u)⁻¹ • u
  have hb₀ : Algebra.trace K L b₀ = 1 := by
    dsimp [b₀]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
  let x : Fin (m + 1) → L := Fin.cons b₀ (fun i ↦ (b i : L))
  have hx_li : LinearIndependent K x := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have htr0 : Algebra.trace K L (∑ i : Fin (m + 1), a i • x i) = 0 := by rw [ha, map_zero]
    rw [Fin.sum_univ_succ, map_add, map_smul, smul_eq_mul] at htr0
    have hsum_tr : Algebra.trace K L (∑ i : Fin m, a i.succ • (b i : L)) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, smul_eq_mul, (mem_traceZeroHyperplane_iff).mp (b i).2, mul_zero]
    simp only [x, Fin.cons_zero, Fin.cons_succ] at htr0
    rw [hb₀, mul_one, hsum_tr, add_zero] at htr0
    rw [Fin.sum_univ_succ] at ha
    simp only [x, Fin.cons_zero, Fin.cons_succ, htr0, zero_smul, zero_add] at ha
    have hsum_H : ∑ i : Fin m, a i.succ • b i = 0 := Subtype.ext (by simpa using ha)
    have ha_succ := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ a i.succ)
      hsum_H
    intro i
    cases i using Fin.cases with
    | zero => exact htr0
    | succ j => exact ha_succ j
  have hb_tr : ∀ i : Fin m, Algebra.trace K L (b i : L) = 0 := fun i ↦
    (mem_traceZeroHyperplane_iff).mp (b i).2
  have hdet_eq : (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : L))).det =
      (Matrix.galoisMatrix σ x).det := by
    change (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : L))).det =
      (Matrix.traceZeroExtensionMatrix σ (fun i ↦ (b i : L)) b₀).det
    rw [det_traceZeroExtensionMatrix_eq σ hb_tr b₀, hb₀, map_one, mul_one]
  exact ⟨x, b₀, hb₀, rfl, hx_li, hdet_eq⟩

/-- **Repaired Corollary 1.1(i)** (Gow–Quinlan Theorem 6(i)):
if $\mathrm{char}(K) = 2$, or $[L : K]$ is odd, or a Sylow $2$-subgroup of $\mathrm{Gal}(L/K)$ is
not cyclic, then $\det E_1 \in K$. -/
theorem det_traceZeroHyperplaneMatrix_mem_range_of_char_two_or_odd_or_not_isCyclic {m : ℕ}
    (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Module.Basis (Fin m) K (traceZeroHyperplane K L))
    (h : ringChar K = 2 ∨ Odd (Module.finrank K L) ∨
      ∃ P : Sylow 2 Gal(L/K), ¬ IsCyclic P) :
    (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : L))).det ∈ Set.range (algebraMap K L) := by
  obtain ⟨x, _, _, _, _, hdet_eq⟩ := traceZeroHyperplane_basis_exists_extension σ b
  rw [hdet_eq]
  exact det_galoisMatrix_mem_range_of_char_two_or_odd_or_not_isCyclic σ x h

/-- **Repaired Corollary 1.1(ii)** (Gow–Quinlan Theorem 6(ii),
universal generator form): if $\mathrm{char}(K) \ne 2$, $[L : K]$ is even, and $\mathrm{Gal}(L/K)$
has a cyclic Sylow $2$-subgroup, then for any generator $\alpha$ of the unique quadratic extension
$F/K$ inside $L$ with $\alpha^2 \in K$, $\det E_1 = \mu \alpha$ for some $\mu \in K$. -/
theorem det_traceZeroHyperplaneMatrix_eq_mul_of_eq_unique_quadraticField {m : ℕ}
    (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Module.Basis (Fin m) K (traceZeroHyperplane K L))
    (hchar : ringChar K ≠ 2) (heven : Even (Module.finrank K L))
    (P : Sylow 2 Gal(L/K)) (hcyc : IsCyclic P)
    {α : L} (hα_sq : α ^ 2 ∈ Set.range (algebraMap K L))
    (hα_quad : Module.finrank K K⟮α⟯ = 2) :
    ∃ μ : K, (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : L))).det =
      algebraMap K L μ * α := by
  obtain ⟨x, _, _, _, _, hdet_eq⟩ := traceZeroHyperplane_basis_exists_extension σ b
  rw [hdet_eq]
  exact det_galoisMatrix_eq_mul_of_eq_unique_quadraticField σ x hchar heven P hcyc hα_sq hα_quad

/-- **Repaired Corollary 1.1(ii)** (Gow–Quinlan Theorem 6(ii)):
if $\mathrm{char}(K) \ne 2$, $[L : K]$ is even, and $\mathrm{Gal}(L/K)$ has a cyclic Sylow
$2$-subgroup, then for any $K$-basis $b$ of $H_0$, $\det E_1 = \mu \alpha$ where $\mu \in K$,
$\alpha^2 \in K$, and $K(\alpha)$ is the unique quadratic extension of $K$ contained in $L$. -/
theorem exists_unique_quadraticField_and_det_traceZeroHyperplaneMatrix_eq_mul {m : ℕ}
    (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Module.Basis (Fin m) K (traceZeroHyperplane K L))
    (hchar : ringChar K ≠ 2) (heven : Even (Module.finrank K L))
    (P : Sylow 2 Gal(L/K)) (hcyc : IsCyclic P) :
    ∃ (μ : K) (α : L),
      (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : L))).det = algebraMap K L μ * α ∧
      α ^ 2 ∈ Set.range (algebraMap K L) ∧
      Module.finrank K K⟮α⟯ = 2 ∧
      ∀ E : IntermediateField K L, Module.finrank K E = 2 → E = K⟮α⟯ := by
  obtain ⟨x, _, _, _, hx_li, hdet_eq⟩ := traceZeroHyperplane_basis_exists_extension σ b
  rw [hdet_eq]
  exact exists_unique_quadraticField_and_det_galoisMatrix_eq_mul σ hx_li hchar heven P hcyc

end TraceZeroEndomorphism

section GeneralHyperplane

/-- Scaling identification: $\ker(\mathrm{Tr}_{L/K} \cdot a) = a^{-1} \cdot H_0$ for any nonzero
$a \in L$. -/
theorem hyperplane_eq_smul_inv_traceZero {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a : L} (ha : a ≠ 0) :
    (LinearMap.ker (LinearMap.dualMulRight (Algebra.trace K L) a) : Set L) =
      (fun x ↦ a⁻¹ * x) '' (traceZeroHyperplane K L : Set L) := by
  ext x
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.dualMulRight_apply,
    Set.mem_image, mem_traceZeroHyperplane_iff]
  constructor
  · intro hx
    refine ⟨a * x, hx, ?_⟩
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  · rintro ⟨y, hy, rfl⟩
    rwa [← mul_assoc, mul_inv_cancel₀ ha, one_mul]

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Any $K$-hyperplane $H \le_K L$ (i.e., a $K$-subspace of dimension $[L : K] - 1$) arises as
$H = \ker(\mathrm{Tr}_{L/K} \cdot a)$ for some nonzero $a \in L$. -/
theorem hyperplane_eq_ker_dualMulRight_trace (H : Submodule K L)
    (hH : Module.finrank K H + 1 = Module.finrank K L) :
    ∃ a : L, a ≠ 0 ∧ H = LinearMap.ker (LinearMap.dualMulRight (Algebra.trace K L) a) := by
  have hne : H ≠ ⊤ := by
    intro htop
    have hfin := congrArg (fun S : Submodule K L ↦ Module.finrank K S) htop
    rw [finrank_top] at hfin
    omega
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : L, x₀ ∉ H := by
    by_contra! hall
    exact hne (Submodule.eq_top_iff'.mpr hall)
  let q : L →ₗ[K] (L ⧸ H) := H.mkQ
  have hfin_q : Module.finrank K (L ⧸ H) = 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank H
    omega
  let xq : L ⧸ H := q x₀
  have hxq_ne : xq ≠ 0 := by
    intro h0
    exact hx₀ ((Submodule.Quotient.mk_eq_zero H).mp h0)
  have hspan_q : K ∙ xq = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton hxq_ne, hfin_q]
  let φ : (L ⧸ H) →ₗ[K] K :=
    (LinearEquiv.toSpanNonzeroSingleton K (L ⧸ H) xq hxq_ne).symm.toLinearMap.comp
      ((LinearEquiv.ofEq (⊤ : Submodule K (L ⧸ H)) (K ∙ xq) hspan_q.symm).toLinearMap.comp
        Submodule.topEquiv.symm.toLinearMap)
  have hφ_eq (z : L ⧸ H) : φ z • xq = z := by
    have h1 := (LinearEquiv.toSpanNonzeroSingleton K (L ⧸ H) xq hxq_ne).apply_symm_apply
      (LinearEquiv.ofEq (⊤ : Submodule K (L ⧸ H)) (K ∙ xq) hspan_q.symm
        (Submodule.topEquiv.symm z))
    exact congrArg Subtype.val h1
  let f : Module.Dual K L := φ.comp q
  have hker_f : LinearMap.ker f = H := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · intro hfx
      have hqx : q x = 0 := by
        calc q x = φ (q x) • xq := (hφ_eq (q x)).symm
          _ = 0 := by rw [hfx, zero_smul]
      exact (Submodule.Quotient.mk_eq_zero H).mp hqx
    · intro hxH
      have hqx : q x = 0 := (Submodule.Quotient.mk_eq_zero H).mpr hxH
      rw [hqx, map_zero]
  obtain ⟨a, ha_eq, _⟩ := Algebra.existsUnique_eq_dualMulRight_trace K L f
  have ha_ne : a ≠ 0 := by
    rintro rfl
    have hf0 : f = 0 := by
      rw [ha_eq]
      ext x
      simp
    rw [hf0, LinearMap.ker_zero] at hker_f
    exact hne hker_f.symm
  exact ⟨a, ha_ne, hker_f.symm.trans (congrArg LinearMap.ker ha_eq)⟩

private lemma det_hyperplaneExtensionMatrix_eq {m : ℕ}
    (σ : Fin (m + 1) ≃ Gal(L/K)) {b : Fin m → L}
    (hb : ∀ i : Fin m, Algebra.trace K L (b i) = 0) {a : L} (ha : a ≠ 0) (x : L) :
    (Matrix.hyperplaneExtensionMatrix σ (fun i ↦ a⁻¹ * b i) x).det =
      algebraMap K L (Algebra.norm K a⁻¹) *
        ((Matrix.traceZeroHyperplaneMatrix σ b).det *
          algebraMap K L (Algebra.trace K L (a * x))) := by
  let D := Matrix.hyperplaneExtensionMatrix σ (fun i ↦ a⁻¹ * b i) x
  let D' := Matrix.traceZeroExtensionMatrix σ b (a * x)
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) L := Matrix.diagonal (fun j ↦ σ j a⁻¹)
  have hfac : D = D' * M := by
    ext r j
    cases r using Fin.cases with
    | zero =>
      dsimp only [D, D', M]
      rw [Matrix.mul_diagonal, Matrix.hyperplaneExtensionMatrix_zero,
        Matrix.traceZeroExtensionMatrix_zero, ← map_mul, mul_comm (a * x) a⁻¹, ← mul_assoc,
        inv_mul_cancel₀ ha, one_mul]
    | succ i =>
      dsimp only [D, D', M]
      rw [Matrix.mul_diagonal, Matrix.hyperplaneExtensionMatrix_succ,
        Matrix.traceZeroExtensionMatrix_succ, map_mul, mul_comm]
  have hnorm : M.det = algebraMap K L (Algebra.norm K a⁻¹) := by
    rw [Matrix.det_diagonal]
    rw [Equiv.prod_comp σ (fun g : Gal(L/K) ↦ g a⁻¹)]
    simp [Algebra.norm_eq_prod_automorphisms]
  calc D.det = (D' * M).det := by rw [hfac]
    _ = D'.det * M.det := Matrix.det_mul D' M
    _ = algebraMap K L (Algebra.norm K a⁻¹) * D'.det := by rw [hnorm, mul_comm]
    _ = algebraMap K L (Algebra.norm K a⁻¹) *
          ((Matrix.traceZeroHyperplaneMatrix σ b).det *
            algebraMap K L (Algebra.trace K L (a * x))) := by
        rw [det_traceZeroExtensionMatrix_eq σ hb (a * x)]

/-- The $K$-linear endomorphism $\theta_H(x) = \det D(x)$ attached to $H = a^{-1} H_0$ and
$c_i = a^{-1} b_i$ for $a \ne 0$. -/
noncomputable def hyperplaneDetEnd {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Fin m → L)
    (hb : ∀ i : Fin m, Algebra.trace K L (b i) = 0) {a : L} (ha : a ≠ 0) : Module.End K L where
  toFun x := (Matrix.hyperplaneExtensionMatrix σ (fun i ↦ a⁻¹ * b i) x).det
  map_add' x y := by
    rw [det_hyperplaneExtensionMatrix_eq σ hb ha (x + y),
      det_hyperplaneExtensionMatrix_eq σ hb ha x,
      det_hyperplaneExtensionMatrix_eq σ hb ha y,
      mul_add (a := a) x y, map_add, map_add, mul_add, mul_add]
  map_smul' r x := by
    rw [det_hyperplaneExtensionMatrix_eq σ hb ha (r • x),
      det_hyperplaneExtensionMatrix_eq σ hb ha x,
      Algebra.smul_def r x, mul_left_comm a (algebraMap K L r) x,
      ← Algebra.smul_def r (a * x), map_smul, smul_eq_mul, map_mul, RingHom.id_apply,
      Algebra.smul_def]
    ring

/-- Evaluation of `Algebra.hyperplaneDetEnd` at $x \in L$ gives $\det D(x)$. -/
@[simp, grind =]
theorem hyperplaneDetEnd_apply_det {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Fin m → L)
    (hb : ∀ i : Fin m, Algebra.trace K L (b i) = 0) {a : L} (ha : a ≠ 0) (x : L) :
    hyperplaneDetEnd σ b hb ha x =
      (Matrix.hyperplaneExtensionMatrix σ (fun i ↦ a⁻¹ * b i) x).det :=
  rfl

/-- **Theorem 1.3** (Gupta–Mandal, Subsection 1.3), tensor form:
for $H = a^{-1} H_0 = \ker(\mathrm{Tr} \cdot a)$ ($a \ne 0$), the endomorphism
$\theta_H(x) = \det D(x)$ is the rank-one tensor $d \otimes (\mathrm{Tr} \cdot a)$ where
$d = N_{L/K}(a^{-1}) \det E_1$. -/
theorem hyperplaneDetEnd_eq_tensorDualEquivEnd_norm_mul_det {m : ℕ}
    (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Fin m → L)
    (hb : ∀ i : Fin m, Algebra.trace K L (b i) = 0) {a : L} (ha : a ≠ 0) :
    hyperplaneDetEnd σ b hb ha =
      TensorProduct.tensorDualEquivEnd K L
        ((algebraMap K L (Algebra.norm K a⁻¹) * (Matrix.traceZeroHyperplaneMatrix σ b).det) ⊗ₜ[K]
          LinearMap.dualMulRight (Algebra.trace K L) a) := by
  ext x
  rw [hyperplaneDetEnd_apply_det, det_hyperplaneExtensionMatrix_eq σ hb ha x,
    TensorProduct.tensorDualEquivEnd_tmul, LinearMap.dualMulRight_apply, Algebra.smul_def]
  ring

/-- Explicit scalar formula for Theorem 1.3:
$\theta_H(x) = \mathrm{Tr}_{L/K}(ax) \cdot N_{L/K}(a^{-1}) \det E_1$. -/
theorem hyperplaneDetEnd_apply {m : ℕ} (σ : Fin (m + 1) ≃ Gal(L/K)) (b : Fin m → L)
    (hb : ∀ i : Fin m, Algebra.trace K L (b i) = 0) {a : L} (ha : a ≠ 0) (x : L) :
    hyperplaneDetEnd σ b hb ha x =
      Algebra.trace K L (a * x) •
        (algebraMap K L (Algebra.norm K a⁻¹) * (Matrix.traceZeroHyperplaneMatrix σ b).det) := by
  rw [hyperplaneDetEnd_eq_tensorDualEquivEnd_norm_mul_det σ b hb ha,
    TensorProduct.tensorDualEquivEnd_tmul, LinearMap.dualMulRight_apply]

end GeneralHyperplane

section ErratumWitness

/-- Odd-degree counterexample for `arXiv:2405.18121` Corollary 1.1 (Gow–Quinlan Theorem 6): for
$K = \mathbb{F}_3$ and
$L = \mathbb{F}_{27}$, $L/K$ is a finite Galois extension of degree $3$ with
$\mathrm{char}(K) = 3 \ne 2$, and the Sylow $2$-subgroup of $\mathrm{Gal}(L/K)$ is trivial
(hence cyclic). Thus all hypotheses of Corollary 1.1(ii) as stated in the paper hold, yet for any
$K$-basis $b$ of the $2$-dimensional trace-zero hyperplane $H_0$, $\det E_1 \in K$ and $L$ contains
no quadratic extension of $K$. -/
theorem traceZeroHyperplaneMatrix_odd_degree_erratum_counterexample :
    ∃ (σ : Fin 3 ≃ Gal(GaloisField 3 3 / ZMod 3))
      (b : Module.Basis (Fin 2) (ZMod 3) (traceZeroHyperplane (ZMod 3) (GaloisField 3 3))),
      ringChar (ZMod 3) ≠ 2 ∧
      (∀ P : Sylow 2 Gal(GaloisField 3 3 / ZMod 3), IsCyclic P) ∧
      IsUnit (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : GaloisField 3 3))) ∧
      (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : GaloisField 3 3))).det ∈
        Set.range (algebraMap (ZMod 3) (GaloisField 3 3)) ∧
      ¬ ∃ (μ : ZMod 3) (α : GaloisField 3 3),
          (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : GaloisField 3 3))).det =
            algebraMap (ZMod 3) (GaloisField 3 3) μ * α ∧
          Module.finrank (ZMod 3) (ZMod 3)⟮α⟯ = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 3) = 3 :=
    GaloisField.finrank 3 (by decide)
  have hcard : Fintype.card Gal(GaloisField 3 3 / ZMod 3) = 3 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank (ZMod 3) (GaloisField 3 3), hfin]
  let σ : Fin 3 ≃ Gal(GaloisField 3 3 / ZMod 3) := (Fintype.equivFinOfCardEq hcard).symm
  have hfinH : Module.finrank (ZMod 3) (traceZeroHyperplane (ZMod 3) (GaloisField 3 3)) = 2 := by
    have hadd := finrank_traceZeroHyperplane (ZMod 3) (GaloisField 3 3)
    omega
  let b : Module.Basis (Fin 2) (ZMod 3) (traceZeroHyperplane (ZMod 3) (GaloisField 3 3)) :=
    (Module.finBasis (ZMod 3) (traceZeroHyperplane (ZMod 3) (GaloisField 3 3))).reindex
      (finCongr hfinH)
  have hP_cyc : ∀ P : Sylow 2 Gal(GaloisField 3 3 / ZMod 3), IsCyclic P := fun P ↦ by
    have hfac : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have hP1 : Nat.card P = 1 := by
      rw [P.card_eq_multiplicity, Nat.card_eq_fintype_card, hcard, hfac, pow_zero]
    have hsub : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hP1).1
    exact ⟨1, fun g ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have hunit := isUnit_traceZeroHyperplaneMatrix σ b
  have hdet_in : (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : GaloisField 3 3))).det ∈
      Set.range (algebraMap (ZMod 3) (GaloisField 3 3)) :=
    det_traceZeroHyperplaneMatrix_mem_range_of_char_two_or_odd_or_not_isCyclic σ b
      (Or.inr (Or.inl (by rw [hfin]; exact ⟨1, rfl⟩)))
  have hno_quad : ¬ ∃ (μ : ZMod 3) (α : GaloisField 3 3),
      (Matrix.traceZeroHyperplaneMatrix σ (fun i ↦ (b i : GaloisField 3 3))).det =
        algebraMap (ZMod 3) (GaloisField 3 3) μ * α ∧
      Module.finrank (ZMod 3) (ZMod 3)⟮α⟯ = 2 := by
    rintro ⟨_, α, _, hα2⟩
    have hdvd : Module.finrank (ZMod 3) (ZMod 3)⟮α⟯ ∣
        Module.finrank (ZMod 3) (GaloisField 3 3) :=
      ⟨Module.finrank (ZMod 3)⟮α⟯ (GaloisField 3 3),
        (Module.finrank_mul_finrank (ZMod 3) (ZMod 3)⟮α⟯ (GaloisField 3 3)).symm⟩
    rw [hα2, hfin] at hdvd
    omega
  exact ⟨σ, b, by simp [ZMod.ringChar_zmod_n], hP_cyc, hunit, hdet_in, hno_quad⟩

end ErratumWitness

end Algebra

end HyperplaneDeterminants

end Papers.arxiv_2405_18121
