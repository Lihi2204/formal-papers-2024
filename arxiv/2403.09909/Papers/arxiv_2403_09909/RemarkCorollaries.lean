module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Huang, "Cokernels of random matrix
   products and flag Cohen--Lenstra heuristic", arXiv:2403.09909,
   https://arxiv.org/abs/2403.09909v1, DOI: https://doi.org/10.1515/forum-2024-0129. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.HaarMatrix
public import Papers.arxiv_2403_09909.Defs
public import Papers.arxiv_2403_09909.FlagMeasures
public import Papers.arxiv_2403_09909.MainTheorems
public import Papers.arxiv_2403_09909.QuotientCount

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Remarks and Corollaries on Cokernel Flags and Flag Cohen--Lenstra Series

Formalization of the structural remarks and series equivalence in Section 1 of Yifeng Huang,
*Cokernels of random matrix products and flag Cohen--Lenstra heuristic* (`arXiv:2403.09909`):

- **Rank bound and singular matrix-product locus (Remark after Theorem 1.1,
  `flag-cohen-lenstra-arxiv.tex:216-218`)**: for any matrix chain $M_1, \dots, M_k$ over
  $\mathbb{Z}_p$, every module in $\mathbf{cok}(M_1, \dots, M_k)$ has $\mathbb{F}_p$-rank at most
  $d(0)$ (`padicRank_cokerFlag_le`, `padicRank_cokerFlag_sq_le`); for square $n \times n$ matrices,
  an infinite top cokernel forces $\det(M_j) = 0$ for some $j$
  (`infinite_cokerFlag_sq_imp_exists_det_eq_zero`), which occurs with Haar probability zero for
  $n \ge 1$ (`addHaarProb_exists_det_eq_zero`).
- **Subproduct cokernel isomorphism (`flag-cohen-lenstra-arxiv.tex:220`)**: defining the partial
  linear product $M_{i+1} \cdots M_j : R^{d(j)} \to R^{d(i)}$ (`subprodLin`), the kernel of the
  composite flag surjection $G_j \twoheadrightarrow G_i$ in $\mathbf{cok}(M_1, \dots, M_k)$ is
  canonically isomorphic to $\mathrm{im}(M_1 \cdots M_i) / \mathrm{im}(M_1 \cdots M_j)$
  (`imQuotEquivKerCompMap`), and hence to $\mathrm{cok}(M_{i+1} \cdots M_j)$ whenever
  $M_1 \cdots M_i$ is injective (`cokerSubprodEquivKerCompMap`), which holds for all $i \le j$
  almost surely for Haar-random square $p$-adic matrices
  (`ae_nonempty_cokerSubprodEquivKerCompMap`).
- **Equivalence of Corollary 1.4 and Equation (1.8) (`flag-cohen-lenstra-arxiv.tex:270-273`)**:
  for $t_1, \dots, t_k \in [0, p)$, total probability mass
  $\sum_{\mathbf{G}} P_{\infty, t}(\mathbf{G}) = 1$ is equivalent to the real series evaluation of
  Equation (1.8) (`hasSum_flagWeightInf_one_iff_series_eval`).

## Main declarations

- `padicRank_cokerFlag_le`, `padicRank_cokerFlag_sq_le`,
  `infinite_cokerFlag_sq_imp_exists_det_eq_zero`, `addHaarProb_exists_det_eq_zero`.
- `subprodLin`, `subprodLin_refl`, `subprodLin_succ`, `chainProdLin_eq_comp_subprodLin`,
  `imQuotEquivKerCompMap`, `cokerSubprodEquivKerCompMap`,
  `ae_nonempty_cokerSubprodEquivKerCompMap`.
- `hasSum_flagWeightInf_one_iff_series_eval`.

## Source correspondence

- `flag-cohen-lenstra-arxiv.tex` (`arXiv:2403.09909`):
  - Section 1.3 Remark after Theorem 1.1 (lines 216–218): `padicRank_cokerFlag_le`,
    `padicRank_cokerFlag_sq_le`, `infinite_cokerFlag_sq_imp_exists_det_eq_zero`,
    `addHaarProb_exists_det_eq_zero`.
  - Section 1.3 Remark on subproduct cokernels (line 220): `subprodLin`, `subprodLin_refl`,
    `subprodLin_succ`, `chainProdLin_eq_comp_subprodLin`, `imQuotEquivKerCompMap`,
    `cokerSubprodEquivKerCompMap`, `ae_nonempty_cokerSubprodEquivKerCompMap`.
  - Section 1.4 Equivalence of Corollary 1.4 and Equation (1.8) (lines 270–273):
    `hasSum_flagWeightInf_one_iff_series_eval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09909

open MeasureTheory Set
open scoped ENNReal Matrix PadicInt Pointwise Topology

/-! ### 1. Remark after Theorem 1.1 (`flag-cohen-lenstra-arxiv.tex:216-218`) -/

private theorem padicRank_pi_padicInt (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    padicRank p (Fin n → ℤ_[p]) = n := by
  have hcard : Nat.card (ModPQuot p (Fin n → ℤ_[p])) = p ^ n := by
    change Nat.card ((Fin n → ℤ_[p]) ⧸
      ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (Fin n → ℤ_[p])))) = p ^ n
    simpa using PadicInt.natCard_quotient_pPow_smul_top (p := p) n 1
  have : Finite (ModPQuot p (Fin n → ℤ_[p])) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.out.ne_zero)
  have : Module.Finite (ZMod p) (ModPQuot p (Fin n → ℤ_[p])) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) (ModPQuot p (Fin n → ℤ_[p]))
  have hcard' : Nat.card (ModPQuot p (Fin n → ℤ_[p])) = p ^ padicRank p (Fin n → ℤ_[p]) := by
    rw [padicRank_def, Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  exact Nat.pow_right_injective hp.out.two_le (hcard'.symm.trans hcard)

/-- **Remark after Theorem 1.1 (rank bound)**: every quotient module in
$\mathbf{cok}(M_1, \dots, M_k)$ over $\mathbb{Z}_p$ has $\mathbb{F}_p$-rank at most $d(0)$. -/
theorem padicRank_cokerFlag_le {p : ℕ} [hp : Fact p.Prime] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain ℤ_[p] d) (i : Fin (k + 1)) :
    padicRank p ((cokerFlag M).obj i) ≤ d 0 := by
  have hcard : Nat.card (ModPQuot p (Fin (d 0) → ℤ_[p])) = p ^ d 0 := by
    change Nat.card ((Fin (d 0) → ℤ_[p]) ⧸
      ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (Fin (d 0) → ℤ_[p])))) = p ^ d 0
    simpa using PadicInt.natCard_quotient_pPow_smul_top (p := p) (d 0) 1
  have : Finite (ModPQuot p (Fin (d 0) → ℤ_[p])) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.out.ne_zero)
  have : Module.Finite (ZMod p) (ModPQuot p (Fin (d 0) → ℤ_[p])) := Module.Finite.of_finite
  let q : (Fin (d 0) → ℤ_[p]) →ₗ[ℤ_[p]] (cokerFlag M).obj i := Submodule.mkQ ((imFlag M).sub i)
  have hsub : (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (Fin (d 0) → ℤ_[p])) ≤
      Submodule.comap q ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] ((cokerFlag M).obj i))) := by
    rintro x ⟨g, -, rfl⟩
    change q ((p : ℤ_[p]) • g) ∈ (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] ((cokerFlag M).obj i))
    rw [map_smul]
    exact Submodule.smul_mem_pointwise_smul (q g) (p : ℤ_[p]) ⊤ trivial
  let fZp : ModPQuot p (Fin (d 0) → ℤ_[p]) →ₗ[ℤ_[p]] ModPQuot p ((cokerFlag M).obj i) :=
    Submodule.mapQ _ _ q hsub
  let fFp : ModPQuot p (Fin (d 0) → ℤ_[p]) →ₗ[ZMod p] ModPQuot p ((cokerFlag M).obj i) :=
    { toFun := fZp
      map_add' := fZp.map_add
      map_smul' := fun c x ↦ by
        rw [zmod_smul_modPQuot_eq, zmod_smul_modPQuot_eq, RingHom.id_apply, map_nsmul] }
  have hf_surj : Function.Surjective fFp := fun y ↦ by
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective
      ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] ((cokerFlag M).obj i))) y
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective ((imFlag M).sub i) g
    exact ⟨Submodule.mkQ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (Fin (d 0) → ℤ_[p]))) v, rfl⟩
  rw [padicRank_def, ← padicRank_pi_padicInt p (d 0), padicRank_def]
  exact LinearMap.finrank_le_finrank_of_surjective hf_surj

/-- **Remark after Theorem 1.1 (square specialization)**: for
$M_1, \dots, M_k \in M_n(\mathbb{Z}_p)$, the top cokernel $G_k = \mathrm{cok}(M_1 \cdots M_k)$ has
$\mathbb{F}_p$-rank at most $n$. -/
theorem padicRank_cokerFlag_sq_le {p : ℕ} [Fact p.Prime] {n k : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p]) :
    padicRank p ((cokerFlag (d := fun _ ↦ n) M).obj (Fin.last k)) ≤ n :=
  padicRank_cokerFlag_le (d := fun _ ↦ n) M (Fin.last k)

private theorem exists_mulVecLin_det_ne_zero_of_forall_det_ne_zero {R : Type*} [CommRing R]
    [IsDomain R] {n k : ℕ} (M : Fin k → Matrix (Fin n) (Fin n) R)
    (hdet : ∀ j : Fin k, (M j).det ≠ 0) (i : Fin (k + 1)) :
    ∃ A : Matrix (Fin n) (Fin n) R,
      chainProdLin (d := fun _ ↦ n) M i = A.mulVecLin ∧ A.det ≠ 0 := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    refine ⟨1, ?_, by simp⟩
    rw [show (⟨0, hm⟩ : Fin (k + 1)) = 0 from rfl, chainProdLin_zero, Matrix.mulVecLin_one]
  | succ m ih =>
    obtain ⟨A, hA_lin, hA_det⟩ := ih (Nat.lt_of_succ_lt hm)
    let j : Fin k := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
    have hsucc : (⟨m + 1, hm⟩ : Fin (k + 1)) = j.succ := rfl
    have hcast : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin (k + 1)) = j.castSucc := rfl
    refine ⟨A * M j, ?_, by rw [Matrix.det_mul]; exact mul_ne_zero hA_det (hdet j)⟩
    rw [hsucc, chainProdLin_succ, ← hcast, hA_lin, Matrix.mulVecLin_mul]

private theorem smul_one_mulVecLin {R : Type*} [CommRing R] {n : ℕ} (a : R)
    (v : Fin n → R) : (a • (1 : Matrix (Fin n) (Fin n) R)).mulVecLin v = a • v := by
  ext k
  simp

private theorem injective_mulVecLin_of_det_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : A.det ≠ 0) :
    Function.Injective A.mulVecLin := by
  intro x y hxy
  have hmul : A.det • x = A.det • y := by
    have h1 : (A.adjugate * A).mulVecLin x = (A.adjugate * A).mulVecLin y := by
      simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, hxy]
    simpa only [Matrix.adjugate_mul, smul_one_mulVecLin] using h1
  exact smul_right_injective (Fin n → R) hA hmul

private theorem finite_quot_range_mulVecLin_of_det_ne_zero {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ_[p]} (hA : A.det ≠ 0) :
    Finite ((Fin n → ℤ_[p]) ⧸ LinearMap.range A.mulVecLin) := by
  let v : ℕ := A.det.valuation
  let u : ℤ_[p] := ↑(PadicInt.unitCoeff hA)⁻¹
  have hpv : (p : ℤ_[p]) ^ v = A.det * u := by
    dsimp only [v, u]
    rw [eq_comm, Units.mul_inv_eq_iff_eq_mul, mul_comm]
    exact PadicInt.unitCoeff_spec hA
  let S : Submodule ℤ_[p] (Fin n → ℤ_[p]) := (p : ℤ_[p]) ^ v • ⊤
  have hS_le : S ≤ LinearMap.range A.mulVecLin := by
    rintro y hy
    rw [Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨x, -, rfl⟩ := hy
    refine ⟨A.adjugate.mulVecLin (u • x), ?_⟩
    have h1 : A.mulVecLin (A.adjugate.mulVecLin (u • x)) =
        (A * A.adjugate).mulVecLin (u • x) := by
      simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply]
    rw [h1, Matrix.mul_adjugate, smul_one_mulVecLin, ← mul_smul, ← hpv]
  have hcard : Nat.card ((Fin n → ℤ_[p]) ⧸ S) = p ^ (v * n) :=
    PadicInt.natCard_quotient_pPow_smul_top (p := p) n v
  have : Finite ((Fin n → ℤ_[p]) ⧸ S) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.out.ne_zero)
  exact Finite.of_surjective (Submodule.factor hS_le) (Submodule.factor_surjective hS_le)

/-- **Remark after Theorem 1.1 (infinite cokernel implies singular factor)**: if
$\mathrm{cok}(M_1 \cdots M_k)$ is infinite for $M_1, \dots, M_k \in M_n(\mathbb{Z}_p)$, then
$\det(M_j) = 0$ for at least one $j$. -/
theorem infinite_cokerFlag_sq_imp_exists_det_eq_zero {p : ℕ} [Fact p.Prime] {n k : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p])
    (hinf : Infinite ((cokerFlag (d := fun _ ↦ n) M).obj (Fin.last k))) :
    ∃ j : Fin k, (M j).det = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨A, hA_lin, hA_det⟩ :=
    exists_mulVecLin_det_ne_zero_of_forall_det_ne_zero M hne (Fin.last k)
  have hfin_A : Finite ((Fin n → ℤ_[p]) ⧸ LinearMap.range A.mulVecLin) :=
    finite_quot_range_mulVecLin_of_det_ne_zero hA_det
  have hfin_obj : Finite ((cokerFlag (d := fun _ ↦ n) M).obj (Fin.last k)) := by
    change Finite ((Fin n → ℤ_[p]) ⧸ LinearMap.range (chainProdLin (d := fun _ ↦ n) M (Fin.last k)))
    rwa [hA_lin]
  exact not_finite ((cokerFlag (d := fun _ ↦ n) M).obj (Fin.last k))

/-- **Remark after Theorem 1.1 (singular matrix-product locus has measure zero)**: for $n \ge 1$,
the event that at least one of $M_1, \dots, M_k \in M_n(\mathbb{Z}_p)$ has vanishing determinant
has Haar probability zero. -/
theorem addHaarProb_exists_det_eq_zero (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (Measure.addHaarProb (Fin k → Matrix (Fin n) (Fin n) ℤ_[p]))
      {M | ∃ j : Fin k, (M j).det = 0} = 0 := by
  have hunion : {M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p] | ∃ j : Fin k, (M j).det = 0} =
      ⋃ j : Fin k, (fun M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p] ↦ M j) ⁻¹'
        {A : Matrix (Fin n) (Fin n) ℤ_[p] | A.det = 0} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
  rw [hunion, measure_iUnion_null]
  intro j
  rw [Measure.addHaarProb_fun]
  have hmeas : MeasurableSet {A : Matrix (Fin n) (Fin n) ℤ_[p] | A.det = 0} :=
    (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet
  rw [(measurePreserving_eval
      (fun _ : Fin k ↦ Measure.addHaarProb (Matrix (Fin n) (Fin n) ℤ_[p])) j).measure_preimage
      hmeas.nullMeasurableSet]
  exact Measure.addHaarProb_det_eq_zero (p := p) hn

/-! ### 2. Subproduct Cokernel Isomorphism (`flag-cohen-lenstra-arxiv.tex:220`) -/

private def subprodLinAux {R : Type*} [CommRing R] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain R d) (i : Fin (k + 1)) :
    ∀ (m : ℕ) (hm : m ≤ k), i.1 ≤ m →
      (Fin (d ⟨m, Nat.lt_succ_of_le hm⟩) → R) →ₗ[R] (Fin (d i) → R)
  | 0, hm, him =>
      have hi0 : i = ⟨0, Nat.lt_succ_of_le hm⟩ := Fin.ext (Nat.le_zero.mp him)
      hi0 ▸ LinearMap.id
  | m + 1, hm, him =>
      if hEq : i.1 = m + 1 then
        (Fin.ext hEq : i = ⟨m + 1, Nat.lt_succ_of_le hm⟩) ▸ LinearMap.id
      else
        have hle : i.1 ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne him hEq)
        (subprodLinAux M i m (Nat.le_of_succ_le hm) hle).comp (M ⟨m, hm⟩).mulVecLin

/-- Partial linear map product $M_{i+1} \cdots M_j : R^{d(j)} \to R^{d(i)}$ for $i \le j$. -/
def subprodLin {R : Type*} [CommRing R] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain R d) {i j : Fin (k + 1)} (hij : i ≤ j) :
    (Fin (d j) → R) →ₗ[R] (Fin (d i) → R) :=
  subprodLinAux M i j.1 (Nat.le_of_lt_succ j.2) hij

@[simp] theorem subprodLin_refl {R : Type*} [CommRing R] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain R d) (i : Fin (k + 1)) :
    subprodLin M (le_refl i) = LinearMap.id := by
  rcases i with ⟨m, hm⟩
  cases m with
  | zero => rfl
  | succ m => simp [subprodLin, subprodLinAux]

@[simp] theorem subprodLin_succ {R : Type*} [CommRing R] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain R d) {i : Fin (k + 1)} {m : Fin k} (h : i ≤ m.castSucc) :
    subprodLin M (h.trans (Fin.castSucc_le_succ m)) = (subprodLin M h).comp (M m).mulVecLin := by
  have hne : i.1 ≠ m.1 + 1 := ne_of_lt (Nat.lt_succ_of_le h)
  change subprodLinAux M i (m.1 + 1) m.2 _ = (subprodLinAux M i m.1 _ _).comp (M m).mulVecLin
  simp [subprodLinAux, hne]

theorem chainProdLin_eq_comp_subprodLin {R : Type*} [CommRing R] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain R d) {i j : Fin (k + 1)} (hij : i ≤ j) :
    chainProdLin M j = (chainProdLin M i).comp (subprodLin M hij) := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    have hi0 : i = ⟨0, hj⟩ := Fin.ext (Nat.le_zero.mp hij)
    subst hi0
    rw [subprodLin_refl, LinearMap.comp_id]
  | succ j ih =>
    by_cases hEq : i.1 = j + 1
    · have hi : i = ⟨j + 1, hj⟩ := Fin.ext hEq
      subst hi
      rw [subprodLin_refl, LinearMap.comp_id]
    · have hile : i ≤ ⟨j, Nat.lt_of_succ_lt hj⟩ := Nat.le_of_lt_succ (lt_of_le_of_ne hij hEq)
      let m : Fin k := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have hsucc : (⟨j + 1, hj⟩ : Fin (k + 1)) = m.succ := rfl
      have hcast : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (k + 1)) = m.castSucc := rfl
      have hsub : subprodLin M hij = (subprodLin M hile).comp (M m).mulVecLin := by
        simpa [hsucc, hcast] using subprodLin_succ M (m := m) (hcast ▸ hile)
      have hprod : chainProdLin M ⟨j + 1, hj⟩ =
          (chainProdLin M ⟨j, Nat.lt_of_succ_lt hj⟩).comp (M m).mulVecLin :=
        chainProdLin_succ M m
      rw [hprod, hsub, ← LinearMap.comp_assoc, ih (Nat.lt_of_succ_lt hj) hile]

/-- Canonical $R$-linear isomorphism identifying
$\mathrm{im}(M_1 \cdots M_i) / \mathrm{im}(M_1 \cdots M_j)$ with the kernel of the composite
projection $G_j \twoheadrightarrow G_i$ in $\mathbf{cok}(M_1, \dots, M_k)$. -/
noncomputable def imQuotEquivKerCompMap {R : Type*} [CommRing R] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain R d) {i j : Fin (k + 1)} (hij : i ≤ j) :
    (LinearMap.range (chainProdLin M i) ⧸
        (LinearMap.range (chainProdLin M j)).comap (LinearMap.range (chainProdLin M i)).subtype)
      ≃ₗ[R] LinearMap.ker ((cokerFlag M).compMap hij) := by
  let Fi := LinearMap.range (chainProdLin M i)
  let Fj := LinearMap.range (chainProdLin M j)
  have hle : Fj ≤ Fi := (imFlag M).antitone_sub hij
  let φ : Fi →ₗ[R] ((Fin (d 0) → R) ⧸ Fj) := (Submodule.mkQ Fj).comp Fi.subtype
  have hker : LinearMap.ker φ = Fj.comap Fi.subtype := by
    ext v
    simp [φ, Submodule.Quotient.mk_eq_zero]
  have hcomp : (cokerFlag M).compMap hij = Submodule.factor hle :=
    quotFlag_compMap (imFlag M) hij
  have hrange : LinearMap.range φ = LinearMap.ker ((cokerFlag M).compMap hij) := by
    ext q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Fj q
    change Submodule.mkQ Fj x ∈ LinearMap.range φ ↔
      (cokerFlag M).compMap hij (Submodule.mkQ Fj x) = 0
    rw [hcomp]
    change (∃ v : Fi, Submodule.Quotient.mk (v : Fin (d 0) → R) = Submodule.Quotient.mk x) ↔
      Submodule.Quotient.mk x = (0 : (Fin (d 0) → R) ⧸ Fi)
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨⟨v, hv⟩, hvx⟩
      have hsub : v - x ∈ Fj := (Submodule.Quotient.eq Fj).mp hvx
      have hx : v - (v - x) ∈ Fi := Fi.sub_mem hv (hle hsub)
      simpa using hx
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))

/-- **Subproduct cokernel isomorphism (`flag-cohen-lenstra-arxiv.tex:220`)**: whenever
$M_1 \cdots M_i$ is injective, $\mathrm{cok}(M_{i+1} \cdots M_j)$ is canonically isomorphic to
$\ker(G_j \twoheadrightarrow G_i)$ in $\mathbf{cok}(M_1, \dots, M_k)$. -/
noncomputable def cokerSubprodEquivKerCompMap {R : Type*} [CommRing R] {k : ℕ}
    {d : Fin (k + 1) → ℕ} (M : MatrixChain R d) {i j : Fin (k + 1)} (hij : i ≤ j)
    (hinj : Function.Injective (chainProdLin M i)) :
    ((Fin (d i) → R) ⧸ LinearMap.range (subprodLin M hij)) ≃ₗ[R]
      LinearMap.ker ((cokerFlag M).compMap hij) := by
  let Fi := LinearMap.range (chainProdLin M i)
  let Fj := LinearMap.range (chainProdLin M j)
  let e : (Fin (d i) → R) ≃ₗ[R] Fi := LinearEquiv.ofInjective (chainProdLin M i) hinj
  have hmap : Submodule.map e.toLinearMap (LinearMap.range (subprodLin M hij)) =
      Fj.comap Fi.subtype := by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype,
      e]
    constructor
    · rintro ⟨x, ⟨z, rfl⟩, hxz⟩
      have hyz : chainProdLin M j z = y := by
        rw [chainProdLin_eq_comp_subprodLin M hij, LinearMap.comp_apply]
        exact congrArg Subtype.val hxz
      exact ⟨z, hyz⟩
    · rintro ⟨z, rfl⟩
      refine ⟨subprodLin M hij z, ⟨z, rfl⟩, Subtype.ext ?_⟩
      change chainProdLin M i (subprodLin M hij z) = chainProdLin M j z
      rw [chainProdLin_eq_comp_subprodLin M hij, LinearMap.comp_apply]
  exact (Submodule.Quotient.equiv _ _ e hmap).trans (imQuotEquivKerCompMap M hij)

/-- For Haar-random square $p$-adic matrices ($n \ge 1$), the subproduct cokernel isomorphism
$\mathrm{cok}(M_{i+1} \cdots M_j) \simeq \ker(G_j \twoheadrightarrow G_i)$ holds simultaneously for
all $0 \le i \le j \le k$ almost surely. -/
theorem ae_nonempty_cokerSubprodEquivKerCompMap (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∀ᵐ M ∂Measure.addHaarProb (Fin k → Matrix (Fin n) (Fin n) ℤ_[p]),
      ∀ ⦃i j : Fin (k + 1)⦄ (hij : i ≤ j),
        Nonempty (((Fin n → ℤ_[p]) ⧸ LinearMap.range (subprodLin (d := fun _ ↦ n) M hij)) ≃ₗ[ℤ_[p]]
          LinearMap.ker ((cokerFlag (d := fun _ ↦ n) M).compMap hij)) := by
  have hae : ∀ᵐ M ∂Measure.addHaarProb (Fin k → Matrix (Fin n) (Fin n) ℤ_[p]),
      ∀ r : Fin k, (M r).det ≠ 0 := by
    rw [ae_iff]
    have hcomp : {M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p] | ¬ ∀ r : Fin k, (M r).det ≠ 0} =
        {M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p] | ∃ r : Fin k, (M r).det = 0} := by
      ext M
      simp
    rw [hcomp]
    exact addHaarProb_exists_det_eq_zero p hn k
  filter_upwards [hae] with M hdet i j hij
  obtain ⟨A, hA_lin, hA_det⟩ := exists_mulVecLin_det_ne_zero_of_forall_det_ne_zero M hdet i
  have hinj : Function.Injective (chainProdLin (d := fun _ ↦ n) M i) := by
    rw [hA_lin]
    exact injective_mulVecLin_of_det_ne_zero hA_det
  exact ⟨cokerSubprodEquivKerCompMap (d := fun _ ↦ n) M hij hinj⟩

/-! ### 3. Equivalence of Corollary 1.4 and Equation (1.8)
  (`flag-cohen-lenstra-arxiv.tex:270-273`) -/

private lemma one_sub_prime_inv_pow_mul_pos_rc {p : ℕ} [hp : Fact p.Prime] {t : ℝ}
    (ht0 : 0 ≤ t) (htp : t < p) (i : ℕ) :
    0 < 1 - (p : ℝ)⁻¹ ^ (i + 1) * t := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hpow : (p : ℝ)⁻¹ ^ (i + 1) ≤ (p : ℝ)⁻¹ := by
    calc (p : ℝ)⁻¹ ^ (i + 1) ≤ (p : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) hp_lt.le (Nat.succ_le_succ (Nat.zero_le i))
      _ = (p : ℝ)⁻¹ := pow_one _
  have hlt : (p : ℝ)⁻¹ ^ (i + 1) * t < 1 := by
    calc (p : ℝ)⁻¹ ^ (i + 1) * t ≤ (p : ℝ)⁻¹ * t := mul_le_mul_of_nonneg_right hpow ht0
      _ < (p : ℝ)⁻¹ * p := mul_lt_mul_of_pos_left htp (inv_pos.mpr hp_pos)
      _ = 1 := inv_mul_cancel₀ hp_pos.ne'
  linarith

private lemma tprod_one_sub_prime_inv_pow_mul_pos_rc {p : ℕ} [hp : Fact p.Prime] {t : ℝ}
    (ht0 : 0 ≤ t) (htp : t < p) :
    0 < ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t) := by
  have hp_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hsum : Summable fun i : ℕ ↦ ‖-((p : ℝ)⁻¹ ^ (i + 1) * t)‖ := by
    refine ((summable_geometric_of_lt_one (by positivity) hp_lt).mul_left
      ((p : ℝ)⁻¹ * |t|)).congr fun i ↦ ?_
    rw [norm_neg, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, pow_succ']
    ring
  have hnn : 0 ≤ ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t) :=
    tprod_nonneg fun i ↦ (one_sub_prime_inv_pow_mul_pos_rc ht0 htp i).le
  have hne : ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t) ≠ 0 := by
    have hne' := tprod_one_add_ne_zero_of_summable
      (fun i ↦ by rw [← sub_eq_add_neg]; exact (one_sub_prime_inv_pow_mul_pos_rc ht0 htp i).ne')
      hsum
    simpa only [← sub_eq_add_neg] using hne'
  exact lt_of_le_of_ne hnn hne.symm

private lemma prod_tprod_inv_eq {p : ℕ} [hp : Fact p.Prime] (k : ℕ) {t : Fin k → ℝ}
    (ht0 : ∀ j, 0 ≤ t j) (htp : ∀ j, t j < p) :
    (∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j))⁻¹ =
      ∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j)⁻¹ := by
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hp_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hsum : Summable fun i : ℕ ↦ ‖(p : ℝ)⁻¹ ^ (i + 1) * t j‖ := by
    refine ((summable_geometric_of_lt_one (by positivity) hp_lt).mul_left
      ((p : ℝ)⁻¹ * |t j|)).congr fun i ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, pow_succ']
    ring
  have hhp : HasProd (fun i : ℕ ↦ 1 - (p : ℝ)⁻¹ ^ (i + 1) * t j)
      (∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j)) :=
    (multipliable_one_sub_of_summable hsum).hasProd
  have hinv : HasProd (fun i : ℕ ↦ (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j)⁻¹)
      (∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j))⁻¹ :=
    hhp.inv₀ (tprod_one_sub_prime_inv_pow_mul_pos_rc (ht0 j) (htp j)).ne'
  exact hinv.tprod_eq.symm

private lemma hasSum_flagWeightInf_iff_fib (p : ℕ) [Fact p.Prime] (k : ℕ) (t : Fin k → ℝ)
    (ht0 : ∀ j, 0 ≤ t j) (htp : ∀ j, t j < p) :
    HasSum (flagWeightInf p k t) 1 ↔
      HasSum (fun e : Fin k → ℕ ↦
        (let _ : Fintype {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
          @Fintype.ofFinite _ (finite_flagClass_stepExp_eq (p := p) k e);
        ((∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
          (x.1.autCard : ℝ)⁻¹) * ∏ j : Fin k, t j ^ e j) *
          (∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j)))) 1 := by
  let C : ℝ := ∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j)
  let φ : (Σ e : Fin k → ℕ, {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j}) ≃
      {x : FlagClass ℤ_[p] k // x.IsFinite} :=
    { toFun := fun z ↦ ⟨z.2.1, z.2.2.1⟩
      invFun := fun x ↦ ⟨fun j ↦ x.1.stepExp p j, ⟨x.1, x.2, fun _ ↦ rfl⟩⟩
      left_inv := fun ⟨e, ⟨x, hx, he⟩⟩ ↦ by
        have he' : (fun j ↦ x.stepExp p j) = e := funext he
        cases he'
        rfl
      right_inv := fun _ ↦ rfl }
  have hsub_iff : HasSum (flagWeightInf p k t) 1 ↔
      HasSum (fun x : {x : FlagClass ℤ_[p] k // x.IsFinite} ↦ flagWeightInf p k t x.1) 1 :=
    (hasSum_subtype_iff_of_support_subset (s := {x : FlagClass ℤ_[p] k | x.IsFinite})
      fun x hx ↦ by by_contra hnot; exact hx (flagWeightInf_eq_zero_of_not hnot)).symm
  rw [hsub_iff, ← φ.hasSum_iff]
  have hstep : ∀ e : Fin k → ℕ,
      HasSum (fun y : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} ↦
        flagWeightInf p k t y.1)
        (let _ : Fintype {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
          @Fintype.ofFinite _ (finite_flagClass_stepExp_eq (p := p) k e);
        ((∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
          (x.1.autCard : ℝ)⁻¹) * ∏ j : Fin k, t j ^ e j) * C) := fun e ↦ by
    let _ : Fintype {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
      @Fintype.ofFinite _ (finite_flagClass_stepExp_eq (p := p) k e)
    have hsum_eq :
        (∑ y : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
          flagWeightInf p k t y.1) =
        ((∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
          (x.1.autCard : ℝ)⁻¹) * ∏ j : Fin k, t j ^ e j) * C := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [flagWeightInf_of_isFinite x.2.1, div_eq_mul_inv]
      have hprod_e : ∏ j : Fin k, t j ^ x.1.stepExp p j = ∏ j : Fin k, t j ^ e j :=
        Finset.prod_congr rfl fun j _ ↦ by rw [x.2.2 j]
      rw [hprod_e]
      dsimp only [C]
      ring
    rw [← hsum_eq]
    exact hasSum_fintype _
  constructor
  · intro h
    exact h.sigma hstep
  · intro h
    have hsum_sig : Summable fun z : Σ e : Fin k → ℕ,
        {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} ↦
        flagWeightInf p k t (φ z).1 :=
      (summable_sigma_of_nonneg fun z ↦ flagWeightInf_nonneg k ht0 htp (φ z).1).mpr
        ⟨fun e ↦ have := @Fintype.ofFinite _ (finite_flagClass_stepExp_eq (p := p) k e);
          Summable.of_finite, h.summable.congr fun e ↦ (hstep e).tsum_eq.symm⟩
    have hhas_fib := hsum_sig.hasSum.sigma hstep
    rw [← hhas_fib.unique h]
    exact hsum_sig.hasSum

/-- **Equivalence of Corollary 1.4 and Equation (1.8) (`flag-cohen-lenstra-arxiv.tex:270-273`)**:
for $t_1, \dots, t_k \in [0, p)$, $\sum_{\mathbf{G} \in \mathbf{Fl}_k(\mathbb{Z}_p)}
P_{\infty, (t_1, \dots, t_k)}(\mathbf{G}) = 1$ holds if and only if the series in Equation (1.8)
converges to $\prod_{j=1}^k \prod_{i=1}^\infty (1 - p^{-i} t_j)^{-1}$. -/
theorem hasSum_flagWeightInf_one_iff_series_eval (p : ℕ) [Fact p.Prime] (k : ℕ)
    {t : Fin k → ℝ} (ht0 : ∀ j, 0 ≤ t j) (htp : ∀ j, t j < p) :
    HasSum (flagWeightInf p k t) 1 ↔
      HasSum (fun e : Fin k → ℕ ↦
        (let _ : Fintype {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
          @Fintype.ofFinite _ (finite_flagClass_stepExp_eq (p := p) k e);
        (∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
          (x.1.autCard : ℝ)⁻¹) * ∏ j : Fin k, t j ^ e j))
        (∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j)⁻¹) := by
  let C : ℝ := ∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j)
  have hC_pos : 0 < C := Finset.prod_pos fun j _ ↦
    tprod_one_sub_prime_inv_pow_mul_pos_rc (ht0 j) (htp j)
  rw [hasSum_flagWeightInf_iff_fib p k t ht0 htp, ← prod_tprod_inv_eq k ht0 htp]
  change HasSum (fun e : Fin k → ℕ ↦
      (let _ : Fintype {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
        @Fintype.ofFinite _ (finite_flagClass_stepExp_eq (p := p) k e);
      ((∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
        (x.1.autCard : ℝ)⁻¹) * ∏ j : Fin k, t j ^ e j) * C)) 1 ↔
    HasSum (fun e : Fin k → ℕ ↦
      (let _ : Fintype {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
        @Fintype.ofFinite _ (finite_flagClass_stepExp_eq (p := p) k e);
      (∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
        (x.1.autCard : ℝ)⁻¹) * ∏ j : Fin k, t j ^ e j)) C⁻¹
  constructor
  · intro h
    simpa only [mul_assoc, mul_inv_cancel₀ hC_pos.ne', mul_one, one_mul] using h.mul_right C⁻¹
  · intro h
    simpa only [inv_mul_cancel₀ hC_pos.ne'] using h.mul_right C

/-- **Theorem 1.2 (`\label{eq:prob-nonsquare-limit}`, concrete surjective flag form)**: limiting
flag cokernel distribution as $n \to \infty$ for $\mathbf{cok}(M_1, \dots, M_k) \simeq \mathbf{G}$.
-/
theorem tendsto_prob_cokerFlag_nonsquare_equiv (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (k : ℕ) (u : Fin k → ℕ)
    (G : SurjFlag ℤ_[p] k) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i))).real
        {M | Nonempty (SurjFlagEquiv (cokerFlag M) G)})
      Filter.atTop
      (nhds (@ite _ (Finite (G.obj (Fin.last k))) (Classical.propDecidable _)
        (((∏ j : Fin k, ((Nat.card (G.obj j.succ) : ℝ) /
            (Nat.card (G.obj j.castSucc) : ℝ))⁻¹ ^ u j) /
            (Nat.card (SurjFlagAut G) : ℝ)) *
          (∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1 + u j))))
        0)) := by
  have htend := tendsto_prob_cokerFlag_nonsquare p k u (toFlagClass G)
  have hcongr : (fun n : ℕ ↦ (Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i))).real
      {M | Nonempty (SurjFlagEquiv (cokerFlag M) G)}) =
      (fun n : ℕ ↦ (Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i))).real
        {M | toFlagClass (cokerFlag M) = toFlagClass G}) :=
    funext fun n ↦ congrArg _ (Set.ext fun M ↦ (toFlagClass_eq_iff (cokerFlag M) G).symm)
  rw [hcongr]
  by_cases hfin : Finite (G.obj (Fin.last k))
  · have hfin' : (toFlagClass G).IsFinite := (FlagClass.isFinite_toFlagClass_iff G).mpr hfin
    rw [ite_eq_left hfin]
    rw [ite_eq_left hfin'] at htend
    simpa only [FlagClass.objCard_toFlagClass, FlagClass.autCard_toFlagClass] using htend
  · have hfin' : ¬ (toFlagClass G).IsFinite := fun h ↦
      hfin ((FlagClass.isFinite_toFlagClass_iff G).mp h)
    rw [ite_eq_right hfin]
    rwa [ite_eq_right hfin'] at htend

private def ZModPadic (p : ℕ) := ZMod p

private instance instCommRingZModPadic (p : ℕ) : CommRing (ZModPadic p) :=
  inferInstanceAs (CommRing (ZMod p))

private instance instFintypeZModPadic (p : ℕ) [NeZero p] : Fintype (ZModPadic p) :=
  inferInstanceAs (Fintype (ZMod p))

private instance instDecidableEqZModPadic (p : ℕ) : DecidableEq (ZModPadic p) :=
  inferInstanceAs (DecidableEq (ZMod p))

private noncomputable instance instModuleZModPadic (p : ℕ) [Fact p.Prime] :
    Module ℤ_[p] (ZModPadic p) :=
  Module.compHom (ZMod p) (PadicInt.toZMod (p := p))

private abbrev zmodPadicObj (p : ℕ) : Fin 3 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => ZModPadic p
  | ⟨2, _⟩ => ZModPadic p

private instance instAddCommGroupZmodPadicObj (p : ℕ) (i : Fin 3) :
    AddCommGroup (zmodPadicObj p i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (AddCommGroup Unit)
  | ⟨1, _⟩ => inferInstanceAs (AddCommGroup (ZModPadic p))
  | ⟨2, _⟩ => inferInstanceAs (AddCommGroup (ZModPadic p))

private noncomputable instance instModuleZmodPadicObj (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    Module ℤ_[p] (zmodPadicObj p i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Module ℤ_[p] Unit)
  | ⟨1, _⟩ => instModuleZModPadic p
  | ⟨2, _⟩ => instModuleZModPadic p

private noncomputable abbrev zmodTwoFlag : SurjFlag.{0, 0} ℤ_[2] 2 where
  obj := zmodPadicObj 2
  addCommGroup := instAddCommGroupZmodPadicObj 2
  module := instModuleZmodPadicObj 2
  finite i :=
    match i with
    | ⟨0, _⟩ => @Module.Finite.of_finite _ _ _ _ (instModuleZmodPadicObj 2 ⟨0, by omega⟩)
        (Finite.of_fintype Unit)
    | ⟨1, _⟩ => @Module.Finite.of_finite _ _ _ _ (instModuleZmodPadicObj 2 ⟨1, by omega⟩)
        (Finite.of_fintype (ZModPadic 2))
    | ⟨2, _⟩ => @Module.Finite.of_finite _ _ _ _ (instModuleZmodPadicObj 2 ⟨2, by omega⟩)
        (Finite.of_fintype (ZModPadic 2))
  subsingleton_zero := inferInstanceAs (Subsingleton Unit)
  map j :=
    match j with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ =>
      { toFun := id
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  surjective j :=
    match j with
    | ⟨0, _⟩ => fun x ↦ ⟨0, Subsingleton.elim (α := Unit) _ x⟩
    | ⟨1, _⟩ => fun x ↦ ⟨x, rfl⟩

private lemma zmodTwoFlag_rank : padicRank 2 (zmodTwoFlag.obj (Fin.last 2)) = 1 := by
  change padicRank 2 (ZModPadic 2) = 1
  have hsub : (2 : ℤ_[2]) • (⊤ : Submodule ℤ_[2] (ZModPadic 2)) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨y, -, rfl⟩
    let y' : ZMod 2 := y
    change (PadicInt.toZMod (p := 2) (2 : ℤ_[2]) * y' : ZMod 2) = 0
    have h2 : PadicInt.toZMod (p := 2) (2 : ℤ_[2]) = 0 := by
      rw [map_ofNat]
      decide
    rw [h2, zero_mul]
  have hcard : Nat.card (ModPQuot 2 (ZModPadic 2)) = 2 := by
    change Nat.card ((ZModPadic 2) ⧸
      ((2 : ℤ_[2]) • (⊤ : Submodule ℤ_[2] (ZModPadic 2)))) = 2
    rw [hsub, Nat.card_congr (Submodule.quotEquivOfEqBot ⊥ rfl).toEquiv]
    exact Nat.card_zmod 2
  have hfin : Finite (ModPQuot 2 (ZModPadic 2)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have hfinM : Module.Finite (ZMod 2) (ModPQuot 2 (ZModPadic 2)) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod 2) (ModPQuot 2 (ZModPadic 2))
  have hcard' : Nat.card (ModPQuot 2 (ZModPadic 2)) = 2 ^ padicRank 2 (ZModPadic 2) := by
    rw [padicRank_def, Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
      Nat.card_fin]
  exact Nat.pow_right_injective (by decide) (hcard'.symm.trans hcard)

private lemma zmodTwoFlag_autCard : Nat.card (SurjFlagAut zmodTwoFlag) = 1 := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hsub : Subsingleton (SurjFlagAut zmodTwoFlag) := ⟨fun σ τ ↦ by
    apply SurjFlagEquiv.ext_last
    apply LinearEquiv.ext
    intro x
    change (σ.equiv (Fin.last 2) : ZModPadic 2 → ZModPadic 2) x =
      (τ.equiv (Fin.last 2) : ZModPadic 2 → ZModPadic 2) x
    change ZModPadic 2 at x
    rcases h01 x with rfl | rfl
    · exact (map_zero (σ.equiv (Fin.last 2))).trans (map_zero (τ.equiv (Fin.last 2))).symm
    · have h1 : (σ.equiv (Fin.last 2) : ZModPadic 2 → ZModPadic 2) (1 : ZModPadic 2) =
          (1 : ZModPadic 2) := by
        rcases h01 (σ.equiv (Fin.last 2) (1 : ZModPadic 2)) with hz | hone
        · exact absurd ((σ.equiv (Fin.last 2)).injective (hz.trans (map_zero _).symm))
            (by decide : (1 : ZMod 2) ≠ 0)
        · exact hone
      have h2 : (τ.equiv (Fin.last 2) : ZModPadic 2 → ZModPadic 2) (1 : ZModPadic 2) =
          (1 : ZModPadic 2) := by
        rcases h01 (τ.equiv (Fin.last 2) (1 : ZModPadic 2)) with hz | hone
        · exact absurd ((τ.equiv (Fin.last 2)).injective (hz.trans (map_zero _).symm))
            (by decide : (1 : ZMod 2) ≠ 0)
        · exact hone
      exact h1.trans h2.symm⟩
  exact Nat.card_unique

/-- Concrete non-vacuity witness for **Theorem 1.1** (`prob_cokerFlag_sq_equiv_eq`) and
**Theorem 1.2** (`prob_cokerFlag_nonsquare_equiv_eq`) on the concrete $2$-surjective flag
$\mathbb{Z}/2\mathbb{Z} \xrightarrow{\mathrm{id}} \mathbb{Z}/2\mathbb{Z} \to 0$ over
$\mathbb{Z}_2$ (with zero auxiliary typeclass assumptions): $|\mathrm{Aut}(\mathbf{G})| = 1$,
$r(G_2) = 1$, the $2 \times 2$ square cokernel probability equals $27/256$, and the $(2 + u_{i-1})
\times (2 + u_i)$ non-square cokernel probability for $u = (1, 1)$ equals $1323/8192$. -/
theorem exists_surjFlag_two_witness :
    let _ : MeasurableSpace ℤ_[2] := borel ℤ_[2]
    have _ : BorelSpace ℤ_[2] := ⟨rfl⟩
    ∃ G : SurjFlag.{0, 0} ℤ_[2] 2,
      Finite (G.obj (Fin.last 2)) ∧
      padicRank 2 (G.obj (Fin.last 2)) = 1 ∧
      Nat.card (SurjFlagAut G) = 1 ∧
      (Measure.addHaarProb (Fin 2 → Matrix (Fin 2) (Fin 2) ℤ_[2])).real
          {M | Nonempty (SurjFlagEquiv (cokerFlag (d := fun _ ↦ 2) M) G)} = 27 / 256 ∧
      (Measure.addHaarProb (MatrixChain ℤ_[2] (fun i ↦ 2 + uExt (fun _ : Fin 2 ↦ 1) i))).real
          {M | Nonempty (SurjFlagEquiv (cokerFlag M) G)} = 1323 / 8192 := by
  let _ : MeasurableSpace ℤ_[2] := borel ℤ_[2]
  have _ : BorelSpace ℤ_[2] := ⟨rfl⟩
  have hfin : Finite (zmodTwoFlag.obj (Fin.last 2)) := Finite.of_fintype (ZModPadic 2)
  refine ⟨zmodTwoFlag, hfin, zmodTwoFlag_rank, zmodTwoFlag_autCard, ?_, ?_⟩
  · rw [prob_cokerFlag_sq_equiv_eq 2 2 2 zmodTwoFlag hfin (by rw [zmodTwoFlag_rank]; decide),
      zmodTwoFlag_rank, zmodTwoFlag_autCard]
    simp only [Nat.cast_one, inv_one, one_mul,
      show Finset.Icc (2 - 1 + 1) 2 = {2} from by decide,
      show Finset.Icc 1 2 = {1, 2} from by decide,
      Finset.prod_singleton, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num
  · rw [prob_cokerFlag_nonsquare_equiv_eq 2 2 2 (fun _ : Fin 2 ↦ 1) zmodTwoFlag,
      ite_eq_left ⟨hfin, by rw [zmodTwoFlag_rank]; decide⟩, zmodTwoFlag_rank,
      zmodTwoFlag_autCard, Fin.prod_univ_two]
    have hc0 : Nat.card (zmodTwoFlag.obj (0 : Fin 2).castSucc) = 1 := by
      change Nat.card Unit = 1
      exact Nat.card_unique
    have hc1 : Nat.card (zmodTwoFlag.obj (0 : Fin 2).succ) = 2 := by
      change Nat.card (ZMod 2) = 2
      exact Nat.card_zmod 2
    have hc1' : Nat.card (zmodTwoFlag.obj (1 : Fin 2).castSucc) = 2 := by
      change Nat.card (ZMod 2) = 2
      exact Nat.card_zmod 2
    have hc2 : Nat.card (zmodTwoFlag.obj (1 : Fin 2).succ) = 2 := by
      change Nat.card (ZMod 2) = 2
      exact Nat.card_zmod 2
    rw [hc0, hc1, hc1', hc2]
    simp only [Nat.cast_one, Nat.cast_ofNat, div_one, pow_one,
      div_self (by norm_num : (2 : ℝ) ≠ 0), inv_one, mul_one,
      show Finset.Icc (2 - 1 + 1) 2 = {2} from by decide,
      show Finset.Icc 1 2 = {1, 2} from by decide,
      Finset.prod_singleton, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), Fin.prod_univ_two]
    norm_num

end Papers.arxiv_2403_09909
