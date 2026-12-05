module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. C. Hsu, P. R. Raickwade, K. C.
   Sivakumar, "Generalized Inverse Preservers of Hadamard Circulant Majorization",
   arXiv:2412.04519 (v1), https://arxiv.org/abs/2412.04519v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_04519/README.md.
-/

public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2412_04519.Defs

import Mathlib.Tactic.FinCases

/-!
# Linear Preservers of Hadamard Circulant Majorization

Formalization of the linear-preserver characterizations and subspace-invariance theorems from
C. C. Hsu, P. R. Raickwade, and K. C. Sivakumar, *Generalized Inverse Preservers of Hadamard
Circulant Majorization* (`arXiv:2412.04519v1`):

* Necessary disjointness condition for Hadamard majorization preservers on $M_n$ ($n \ge 3$):
  `hadamard_single_eq_zero_of_preservesHadamardMajorization`.
* Circulant permutation domination for Hadamard circulant majorization preservers:
  `exists_perm_hadamard_circulantPermMatrix_single_eq`.
* Characterization of linear preservers of Hadamard circulant majorization via extreme slices
  $B \odot C_k$: `preservesHadamardCirculantMajorization_iff_forall_circulantPermMatrix` and
  `preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic`.
* Disjointness of circulant slices (`hadamard_circulantPermMatrix_eq_zero_of_eq`) and permutation
  intertwining `T (C_j ⊙ B) = C_{P(j)} ⊙ T(B)` (`exists_perm_apply_hadamard_circulantPermMatrix`
  and its power extension `apply_pow_hadamard_circulantPermMatrix_of_forall`).
* Invariance of $\ker T$, $\mathrm{im}\,T$, $(\ker T)^\perp$, and $(\mathrm{im}\,T)^\perp$ under
  Hadamard multiplication by any circulant doubly stochastic matrix.

## Main declarations

* `hadamard_single_eq_zero_of_preservesHadamardMajorization`
* `exists_perm_hadamard_circulantPermMatrix_single_eq`
* `preservesHadamardCirculantMajorization_iff_forall_circulantPermMatrix`
* `hadamard_circulantPermMatrix_eq_zero_of_eq`
* `exists_perm_apply_hadamard_circulantPermMatrix`
* `hadamard_mem_ker_of_preservesHadamardCirculantMajorization`
* `hadamard_mem_range_of_preservesHadamardCirculantMajorization`
* `hadamard_mem_ker_orthogonal_of_preservesHadamardCirculantMajorization`
* `hadamard_mem_range_orthogonal_of_preservesHadamardCirculantMajorization`

## Source correspondence

* `main.tex` (`arXiv:2412.04519v1`):
  - Theorem 1.1: `hadamard_single_eq_zero_of_preservesHadamardMajorization`.
  - Lemma 1.2:
    `exists_perm_hadamard_circulantPermMatrix_single_eq`.
  - Theorem 1.3:
    `preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic`,
    `preservesHadamardCirculantMajorization_iff_forall_circulantPermMatrix`.
  - Lemma 2.1: `hadamard_circulantPermMatrix_eq_zero_of_eq`.
  - Lemma 2.2: `exists_perm_apply_hadamard_circulantPermMatrix`.
  - Lemma 2.3:
    `hadamard_mem_ker_of_preservesHadamardCirculantMajorization`,
    `hadamard_mem_range_of_preservesHadamardCirculantMajorization`,
    `hadamard_mem_ker_orthogonal_of_preservesHadamardCirculantMajorization`,
    `hadamard_mem_range_orthogonal_of_preservesHadamardCirculantMajorization`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_04519

open Finset Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Hadamard majorization necessary condition (Theorem 1.1) -/

section HadamardMajorization

private lemma exists_perm_map_eq_and_ne {n : ℕ} (hn : 3 ≤ n) {i j k l : Fin n}
    (hijkl : (i, j) ≠ (k, l)) :
    ∃ σ : Equiv.Perm (Fin n), σ i = j ∧ σ k ≠ l := by
  classical
  by_cases hik : i = k
  · subst hik
    have hjl : j ≠ l := fun h ↦ hijkl (congrArg (i, ·) h)
    exact ⟨Equiv.swap i j, Equiv.swap_apply_left i j, by simp [hjl]⟩
  · by_cases hjl : j = l
    · subst hjl
      refine ⟨Equiv.swap i j, Equiv.swap_apply_left i j, fun h ↦ hik ?_⟩
      exact (Equiv.swap i j).injective (by simpa [Equiv.swap_apply_left] using h.symm)
    · have hcard : ({j, l} : Finset (Fin n)).card < Fintype.card (Fin n) := by
        have hle : ({j, l} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        rw [Fintype.card_fin]
        omega
      obtain ⟨m, hm⟩ : ∃ m : Fin n, m ∉ ({j, l} : Finset (Fin n)) := by
        by_contra hnone
        push Not at hnone
        have huniv : ({j, l} : Finset (Fin n)) = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr hnone
        rw [huniv, Finset.card_univ] at hcard
        exact lt_irrefl _ hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      set τ := Equiv.swap i j
      set σ := τ.trans (Equiv.swap (τ k) m)
      have htkj : τ k ≠ j := fun h ↦
        hik (τ.injective (by simpa [τ, Equiv.swap_apply_left] using h.symm))
      refine ⟨σ, ?_, ?_⟩
      · simp only [σ, Equiv.trans_apply, τ, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne (Ne.symm htkj) (Ne.symm hm.1)
      · simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
        exact hm.2

/-- If $n \ge 3$ and $T : M_n \to M_n$ is a linear preserver of Hadamard majorization, then
$T(E_{ij}) \odot T(E_{kl}) = 0$ for every $(i, j) \neq (k, l)$. -/
theorem hadamard_single_eq_zero_of_preservesHadamardMajorization {n : ℕ} (hn : 3 ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : PreservesHadamardMajorization T) {i j k l : Fin n} (hijkl : (i, j) ≠ (k, l)) :
    T (Matrix.single i j 1) ⊙ T (Matrix.single k l 1) = 0 := by
  classical
  obtain ⟨σ, hσi, hσk⟩ := exists_perm_map_eq_and_ne hn hijkl
  have hP : σ.permMatrix ℝ ∈ doublyStochastic ℝ (Fin n) := permMatrix_mem_doublyStochastic
  have hslice : ∀ c : ℝ,
      HadamardMajorizedBy (c • Matrix.single i j 1)
        (c • Matrix.single i j 1 + Matrix.single k l 1) := by
    intro c
    refine ⟨σ.permMatrix ℝ, hP, ?_⟩
    ext a b
    simp only [Matrix.smul_apply, Matrix.hadamard_apply, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    dsimp only [Equiv.Perm.permMatrix]
    rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
    by_cases hai : i = a ∧ j = b
    · have hσa : b = σ a := by rw [← hai.1, hσi, hai.2]
      have hak : ¬(k = a ∧ l = σ a) := fun h ↦
        hijkl (Prod.ext (hai.1.trans h.1.symm) (hai.2.trans (hσa.trans h.2.symm)))
      simp [hai, hσa, hak]
    · by_cases hak : k = a ∧ l = b
      · have hσa : b ≠ σ a := by
          rw [← hak.1, ← hak.2]
          exact hσk.symm
        simp [hai, hak, hσa]
      · simp [hai, hak]
  ext p q
  simp only [Matrix.hadamard_apply, Matrix.zero_apply]
  by_contra hxy
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  set c := -(T (Matrix.single k l 1) p q) / (T (Matrix.single i j 1) p q)
  have hcx : c * T (Matrix.single i j 1) p q = -(T (Matrix.single k l 1) p q) := by
    simp only [c, div_mul_cancel₀ _ hx]
  have hTslice := hT _ _ (hslice c)
  obtain ⟨D, _, hDeq⟩ := (hadamardMajorizedBy_iff).mp hTslice
  have hpq := congrFun (congrFun hDeq p) q
  simp only [map_smul, map_add, Matrix.smul_apply, Matrix.hadamard_apply, Matrix.add_apply,
    smul_eq_mul] at hpq
  rw [hcx, neg_add_cancel, mul_zero] at hpq
  exact hy (neg_eq_zero.mp hpq)

end HadamardMajorization

/-! ### Disjointness of circulant slices (Lemma 2.1) -/

section CirculantDisjointness

/-- If a matrix $A \in M_n$ is dominated by $C_i$ ($A \odot C_i = A$), then $A \odot C_j = 0$
for all $j \neq i$. -/
theorem hadamard_circulantPermMatrix_eq_zero_of_eq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (hAi : A ⊙ circulantPermMatrix i = A) (hij : i ≠ j) :
    A ⊙ circulantPermMatrix j = 0 := by
  have := i.neZero
  ext h k
  simp only [Matrix.hadamard_apply, circulantPermMatrix_apply, Matrix.zero_apply]
  split_ifs with hjk
  · have hik' : h + i ≠ k := fun eq ↦ hij (add_left_cancel (eq.trans hjk.symm))
    have hentry := congrFun (congrFun hAi h) k
    simp only [Matrix.hadamard_apply, circulantPermMatrix_apply, hik', ↓reduceIte,
      mul_zero] at hentry
    rw [← hentry, zero_mul]
  · rw [mul_zero]

end CirculantDisjointness

/-! ### Characterization of Hadamard circulant majorization preservers (Theorem 1.3) -/

section Characterization

private lemma sum_smul_hadamard {n : ℕ} (r : Fin n → ℝ)
    (C : Fin n → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (∑ k : Fin n, r k • C k) ⊙ B = ∑ k : Fin n, r k • (C k ⊙ B) := by
  ext i j
  simp only [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, mul_assoc]

/-- Characterization of linear preservers of Hadamard circulant majorization: a linear map
$T : M_n \to M_n$ preserves Hadamard circulant majorization if and only if for every
$C_k \in \mathscr{C}_n$ and $B \in M_n$, there exists a circulant doubly stochastic matrix
$C_{B_k}$ such that $T(B \odot C_k) = C_{B_k} \odot T(B)$. -/
theorem preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic
    {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ} :
    PreservesHadamardCirculantMajorization T ↔
      ∀ (k : Fin n) (B : Matrix (Fin n) (Fin n) ℝ),
        ∃ C ∈ circulantDoublyStochastic n, T (B ⊙ circulantPermMatrix k) = C ⊙ T B := by
  classical
  constructor
  · intro hT k B
    exact (hadamardCirculantMajorizedBy_iff).mp
      (hT _ _ (hadamard_circulantPermMatrix_circulantMajorizedBy B k))
  · intro hslice X Y hXY
    obtain ⟨C, hC, rfl⟩ := (hadamardCirculantMajorizedBy_iff).mp hXY
    obtain ⟨r, hr0, hr1, rfl⟩ := (mem_circulantDoublyStochastic_iff).mp hC
    choose D hDmem hDeq using fun k ↦ hslice k Y
    refine (hadamardCirculantMajorizedBy_iff).mpr ⟨∑ k : Fin n, r k • D k, ?_, ?_⟩
    · exact (convex_circulantDoublyStochastic n).sum_mem (fun k _ ↦ hr0 k) hr1
        (fun k _ ↦ hDmem k)
    · calc T ((∑ k : Fin n, r k • circulantPermMatrix k) ⊙ Y)
          = T (∑ k : Fin n, r k • (Y ⊙ circulantPermMatrix k)) := by
            rw [sum_smul_hadamard]
            refine congrArg T (Finset.sum_congr rfl fun k _ ↦ ?_)
            rw [Matrix.hadamard_comm _ Y]
        _ = ∑ k : Fin n, r k • T (Y ⊙ circulantPermMatrix k) := by
            simp only [map_sum, map_smul]
        _ = ∑ k : Fin n, r k • (D k ⊙ T Y) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hDeq k]
        _ = (∑ k : Fin n, r k • D k) ⊙ T Y := (sum_smul_hadamard r D (T Y)).symm

/-- Equivalence of `PreservesHadamardCirculantMajorization T` with preservation on the extreme
circulant slices $B \odot C_k$. -/
theorem preservesHadamardCirculantMajorization_iff_forall_circulantPermMatrix {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ} :
    PreservesHadamardCirculantMajorization T ↔
      ∀ (k : Fin n) (B : Matrix (Fin n) (Fin n) ℝ),
        HadamardCirculantMajorizedBy (T (B ⊙ circulantPermMatrix k)) (T B) := by
  simp only [hadamardCirculantMajorizedBy_iff]
  exact preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic

end Characterization

/-! ### Circulant permutation domination and intertwining (Lemma 1.2 and Lemma 2.2) -/

section PermIntertwine

private lemma sub_hadamard {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    (A - B) ⊙ C = A ⊙ C - B ⊙ C := by
  ext i j
  simp [Matrix.hadamard_apply, sub_mul]

private lemma hadamard_circulantPermMatrix_eq_smul {n : ℕ}
    (C A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (hC : C = ∑ k : Fin n, r k • circulantPermMatrix k) (m : Fin n) :
    (C ⊙ A) ⊙ circulantPermMatrix m = r m • (A ⊙ circulantPermMatrix m) := by
  rw [hC, sum_smul_hadamard]
  have hsum : (∑ k : Fin n, r k • (circulantPermMatrix k ⊙ A)) ⊙ circulantPermMatrix m =
      ∑ k : Fin n, r k • ((circulantPermMatrix k ⊙ A) ⊙ circulantPermMatrix m) := by
    ext i j
    simp only [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, mul_assoc]
  rw [hsum, Finset.sum_eq_single m]
  · rw [Matrix.hadamard_comm (circulantPermMatrix m) A, Matrix.hadamard_assoc,
      circulantPermMatrix_hadamard_self]
  · intro k _ hkm
    rw [Matrix.hadamard_comm (circulantPermMatrix k) A, Matrix.hadamard_assoc,
      circulantPermMatrix_hadamard_ne hkm, Matrix.hadamard_zero, smul_zero]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

private lemma single_circulantPerm_hadamard_self {n : ℕ} (j i : Fin n) :
    Matrix.single i (circulantPerm j i) (1 : ℝ) ⊙ circulantPermMatrix j =
      Matrix.single i (circulantPerm j i) 1 := by
  ext a b
  simp only [Matrix.hadamard_apply, Matrix.single_apply, circulantPermMatrix_apply,
    circulantPerm_apply]
  split_ifs with h1 h2
  · exact mul_one _
  · exfalso; exact h2 (h1.1 ▸ h1.2 ▸ rfl)
  · exact zero_mul _
  · exact zero_mul _

private lemma single_circulantPerm_hadamard_ne {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (i : Fin n) :
    Matrix.single i (circulantPerm j i) (1 : ℝ) ⊙ circulantPermMatrix k = 0 := by
  have := j.neZero
  ext a b
  simp only [Matrix.hadamard_apply, Matrix.single_apply, circulantPermMatrix_apply,
    circulantPerm_apply, Matrix.zero_apply]
  split_ifs with h1 h2
  · exfalso
    apply hjk
    exact add_left_cancel (h1.2.trans (h1.1 ▸ h2).symm)
  · exact mul_zero _
  · exact zero_mul _
  · exact zero_mul _

private lemma dominated_unique_slice_of_preserves {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : PreservesHadamardCirculantMajorization T) {j : Fin n}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ⊙ circulantPermMatrix j = A) :
    ∃ m : Fin n, T A ⊙ circulantPermMatrix m = T A := by
  rcases n with _ | n'
  · exact j.elim0
  · obtain ⟨C, hCmem, hCeq⟩ :=
      (preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic.mp hT) j A
    rw [hA] at hCeq
    obtain ⟨r, hr0, hr1, hrC⟩ := (mem_circulantDoublyStochastic_iff).mp hCmem
    have hslice : ∀ m : Fin (n' + 1),
        T A ⊙ circulantPermMatrix m = r m • (T A ⊙ circulantPermMatrix m) := by
      intro m
      calc T A ⊙ circulantPermMatrix m = (C ⊙ T A) ⊙ circulantPermMatrix m := by rw [← hCeq]
        _ = r m • (T A ⊙ circulantPermMatrix m) :=
          hadamard_circulantPermMatrix_eq_smul C (T A) r hrC m
    by_cases hzero : T A = 0
    · exact ⟨0, by rw [hzero, Matrix.zero_hadamard]⟩
    · have hex : ∃ m : Fin (n' + 1), T A ⊙ circulantPermMatrix m ≠ 0 := by
        by_contra hnone
        push Not at hnone
        apply hzero
        rw [eq_sum_hadamard_circulantPermMatrix (T A)]
        exact Finset.sum_eq_zero fun m _ ↦ hnone m
      obtain ⟨m, hm⟩ := hex
      have hrm : r m = 1 := by
        by_contra hne
        have hsub : (1 - r m) • (T A ⊙ circulantPermMatrix m) = 0 := by
          rw [sub_smul, one_smul, ← hslice m, sub_self]
        exact hm ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))
      have hother : ∀ k : Fin (n' + 1), k ≠ m → T A ⊙ circulantPermMatrix k = 0 := by
        intro k hkm
        by_contra hk
        have hrk : r k = 1 := by
          by_contra hne
          have hsub : (1 - r k) • (T A ⊙ circulantPermMatrix k) = 0 := by
            rw [sub_smul, one_smul, ← hslice k, sub_self]
          exact hk ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))
        have hsum_le : r m + r k ≤ ∑ x : Fin (n' + 1), r x := by
          calc r m + r k = ∑ x ∈ ({m, k} : Finset (Fin (n' + 1))), r x := by
                rw [Finset.sum_pair hkm.symm]
            _ ≤ ∑ x : Fin (n' + 1), r x :=
                Finset.sum_le_univ_sum_of_nonneg hr0
        linarith
      refine ⟨m, ?_⟩
      calc T A ⊙ circulantPermMatrix m
          = ∑ k : Fin (n' + 1), T A ⊙ circulantPermMatrix k := by
            rw [Finset.sum_eq_single m]
            · intro k _ hkm
              exact hother k hkm
            · intro hm'
              exact absurd (Finset.mem_univ _) hm'
        _ = T A := (eq_sum_hadamard_circulantPermMatrix (T A)).symm

private lemma smul_add_sub_contradiction {α : Type*} [AddCommGroup α] [Module ℝ α]
    [NoZeroSMulDivisors ℝ α] {X₁ X₂ : α} (h1 : X₁ ≠ 0) (h2 : X₂ ≠ 0) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁ ∧ c₁ ≤ 1) (hc₂ : 0 ≤ c₂ ∧ c₂ ≤ 1)
    (heq₁ : X₁ = c₁ • (X₁ + X₂)) (heq₂ : X₁ = c₂ • (X₁ - X₂)) : False := by
  have hc₁_pos : 0 < c₁ := by
    refine lt_of_le_of_ne hc₁.1 fun h0 ↦ h1 ?_
    rw [heq₁, ← h0, zero_smul]
  have hc₁_lt : c₁ < 1 := by
    refine lt_of_le_of_ne hc₁.2 fun h1eq ↦ h2 ?_
    rw [h1eq, one_smul] at heq₁
    have hsub := congrArg (· - X₁) heq₁
    simp only [sub_self, add_sub_cancel_left] at hsub
    exact hsub.symm
  set lam := (1 - c₁) / c₁
  have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hc₁_lt) hc₁_pos
  have hX₂ : X₂ = lam • X₁ := by
    have hmul : c₁ • X₂ = (1 - c₁) • X₁ := by
      rw [sub_smul, one_smul]
      have : X₁ - c₁ • X₁ = c₁ • X₂ := by
        calc X₁ - c₁ • X₁ = c₁ • (X₁ + X₂) - c₁ • X₁ := by rw [← heq₁]
          _ = c₁ • X₂ := by rw [smul_add, add_sub_cancel_left]
      exact this.symm
    calc X₂ = c₁⁻¹ • (c₁ • X₂) := by rw [smul_smul, inv_mul_cancel₀ hc₁_pos.ne', one_smul]
      _ = c₁⁻¹ • ((1 - c₁) • X₁) := by rw [hmul]
      _ = lam • X₁ := by
          dsimp only [lam]
          rw [smul_smul, div_eq_mul_inv, mul_comm]
  have h1sub : X₁ - lam • X₁ = (1 - lam) • X₁ := by
    rw [sub_smul, one_smul]
  rw [hX₂, h1sub, smul_smul] at heq₂
  have hcoeff : c₂ * (1 - lam) = 1 := by
    have hsub : (1 - c₂ * (1 - lam)) • X₁ = 0 := by
      rw [sub_smul, one_smul, ← heq₂, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right h1)).symm
  rcases le_or_gt (1 - lam) 0 with hle | hlt
  · have : c₂ * (1 - lam) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₂.1 hle
    linarith
  · have hle : c₂ * (1 - lam) ≤ 1 * (1 - lam) := mul_le_mul_of_nonneg_right hc₂.2 hlt.le
    have h1le : 1 ≤ 1 - lam := by linarith
    have hlam_le : lam ≤ 0 := by linarith
    exact absurd hlam_pos (not_lt.mpr hlam_le)

private lemma exists_perm_eq_on_of_injOn {α : Type*} [Finite α]
    (s : Finset α) (f : α → α) (hf : Set.InjOn f s) :
    ∃ P : Equiv.Perm α, ∀ x ∈ s, P x = f x := by
  classical
  cases nonempty_fintype α
  set t := s.image f
  have hcard : s.card = t.card := (Finset.card_image_of_injOn hf).symm
  have hcompl_card : Fintype.card {a : α // a ∉ s} = Fintype.card {a : α // a ∉ t} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, hcard]
  have hbij_on : Function.Bijective (fun x : s ↦ (⟨f x.1, Finset.mem_image_of_mem f x.2⟩ : t)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦
      Subtype.ext (hf x.2 y.2 (congrArg Subtype.val hxy)),
      by simpa [Fintype.card_coe] using hcard⟩
  let g_on : ↥s ≃ ↥t := Equiv.ofBijective _ hbij_on
  let g_compl : {a : α // a ∉ s} ≃ {a : α // a ∉ t} :=
    Fintype.equivOfCardEq hcompl_card
  let P : Equiv.Perm α :=
    (Equiv.sumCompl (· ∈ s)).symm.trans
      ((Equiv.sumCongr g_on g_compl).trans (Equiv.sumCompl (· ∈ t)))
  refine ⟨P, fun x hx ↦ ?_⟩
  simp only [P, Equiv.trans_apply]
  have hs_symm : (Equiv.sumCompl (· ∈ s)).symm x = Sum.inl ⟨x, hx⟩ := by
    apply (Equiv.sumCompl (· ∈ s)).injective
    simp
  rw [hs_symm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  rfl

/-- If $T : M_n \to M_n$ is a linear operator preserving Hadamard circulant majorization, then
there exists a permutation $P$ on $\mathrm{Fin}\,n$ such that for each $j$, $T(E_{i, \sigma_j(i)})$
is dominated by $C_{P(j)}$ for every $i$. -/
theorem exists_perm_hadamard_circulantPermMatrix_single_eq {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : PreservesHadamardCirculantMajorization T) :
    ∃ P : Equiv.Perm (Fin n), ∀ j i : Fin n,
      T (Matrix.single i (circulantPerm j i) 1) ⊙ circulantPermMatrix (P j) =
        T (Matrix.single i (circulantPerm j i) 1) := by
  classical
  have hsingle_dom : ∀ j i : Fin n,
      ∃ k : Fin n, T (Matrix.single i (circulantPerm j i) 1) ⊙ circulantPermMatrix k =
        T (Matrix.single i (circulantPerm j i) 1) :=
    fun j i ↦ dominated_unique_slice_of_preserves hT (single_circulantPerm_hadamard_self j i)
  have hsame_j : ∀ j i₁ i₂ k₁ k₂ : Fin n,
      T (Matrix.single i₁ (circulantPerm j i₁) 1) ≠ 0 →
      T (Matrix.single i₂ (circulantPerm j i₂) 1) ≠ 0 →
      T (Matrix.single i₁ (circulantPerm j i₁) 1) ⊙ circulantPermMatrix k₁ =
        T (Matrix.single i₁ (circulantPerm j i₁) 1) →
      T (Matrix.single i₂ (circulantPerm j i₂) 1) ⊙ circulantPermMatrix k₂ =
        T (Matrix.single i₂ (circulantPerm j i₂) 1) →
      k₁ = k₂ := by
    intro j i₁ i₂ k₁ k₂ h1 h2 hk1 hk2
    by_contra hkne
    set A := Matrix.single i₁ (circulantPerm j i₁) (1 : ℝ) +
      Matrix.single i₂ (circulantPerm j i₂) 1
    have hAj : A ⊙ circulantPermMatrix j = A := by
      simp only [A, Matrix.add_hadamard, single_circulantPerm_hadamard_self]
    obtain ⟨k, hk⟩ := dominated_unique_slice_of_preserves hT hAj
    have h1_slice : T A ⊙ circulantPermMatrix k₁ = T (Matrix.single i₁ (circulantPerm j i₁) 1) := by
      simp only [A, map_add, Matrix.add_hadamard, hk1,
        hadamard_circulantPermMatrix_eq_zero_of_eq hk2 (Ne.symm hkne), add_zero]
    have h2_slice : T A ⊙ circulantPermMatrix k₂ = T (Matrix.single i₂ (circulantPerm j i₂) 1) := by
      simp only [A, map_add, Matrix.add_hadamard,
        hadamard_circulantPermMatrix_eq_zero_of_eq hk1 hkne, hk2, zero_add]
    rcases eq_or_ne k₁ k with rfl | hkm1
    · have := hadamard_circulantPermMatrix_eq_zero_of_eq hk hkne
      rw [h2_slice] at this
      exact h2 this
    · have := hadamard_circulantPermMatrix_eq_zero_of_eq hk hkm1.symm
      rw [h1_slice] at this
      exact h1 this
  let s : Finset (Fin n) := Finset.univ.filter fun j ↦
    ∃ i : Fin n, T (Matrix.single i (circulantPerm j i) 1) ≠ 0
  have hwitness : ∀ j : Fin n, ∃ k : Fin n, ∀ i : Fin n,
      T (Matrix.single i (circulantPerm j i) 1) ⊙ circulantPermMatrix k =
        T (Matrix.single i (circulantPerm j i) 1) := by
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hj).2
      obtain ⟨k, hk⟩ := hsingle_dom j i₀
      refine ⟨k, fun i ↦ ?_⟩
      by_cases hi : T (Matrix.single i (circulantPerm j i) 1) = 0
      · rw [hi, Matrix.zero_hadamard]
      · obtain ⟨k', hk'⟩ := hsingle_dom j i
        have := hsame_j j i₀ i k k' hi₀ hi hk hk'
        rwa [this]
    · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hj
      rcases n with _ | m
      · exact j.elim0
      · exact ⟨0, fun i ↦ by rw [hj i, Matrix.zero_hadamard]⟩
  choose f hf using hwitness
  have hinj : Set.InjOn f s := by
    intro j₁ hj₁ j₂ hj₂ hfeq
    by_contra hjne
    obtain ⟨i₁, hi₁⟩ := (Finset.mem_filter.mp hj₁).2
    obtain ⟨i₂, hi₂⟩ := (Finset.mem_filter.mp hj₂).2
    set X₁ := T (Matrix.single i₁ (circulantPerm j₁ i₁) 1)
    set X₂ := T (Matrix.single i₂ (circulantPerm j₂ i₂) 1)
    set m := f j₁
    have hm₁ : X₁ ⊙ circulantPermMatrix m = X₁ := hf j₁ i₁
    have hm₂ : X₂ ⊙ circulantPermMatrix m = X₂ := by rw [hfeq]; exact hf j₂ i₂
    have hcoeff_sum : ∃ c₁ : ℝ, (0 ≤ c₁ ∧ c₁ ≤ 1) ∧ X₁ = c₁ • (X₁ + X₂) := by
      set B₁ := Matrix.single i₁ (circulantPerm j₁ i₁) (1 : ℝ) +
        Matrix.single i₂ (circulantPerm j₂ i₂) 1
      obtain ⟨C₁, hC₁mem, hC₁eq⟩ :=
        (preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic.mp hT)
          j₁ B₁
      have hB₁_slice : B₁ ⊙ circulantPermMatrix j₁ = Matrix.single i₁ (circulantPerm j₁ i₁) 1 := by
        simp only [B₁, Matrix.add_hadamard, single_circulantPerm_hadamard_self,
          single_circulantPerm_hadamard_ne (Ne.symm hjne) i₂, add_zero]
      rw [hB₁_slice, map_add] at hC₁eq
      obtain ⟨r, hr0, hr1, hrC⟩ := (mem_circulantDoublyStochastic_iff).mp hC₁mem
      refine ⟨r m, ⟨hr0 m, Finset.single_le_sum (fun x _ ↦ hr0 x) (Finset.mem_univ m) |>.trans
        hr1.le⟩, ?_⟩
      have hslice := hadamard_circulantPermMatrix_eq_smul C₁ (X₁ + X₂) r hrC m
      rw [← hC₁eq, hm₁, Matrix.add_hadamard, hm₁, hm₂] at hslice
      exact hslice
    have hcoeff_sub : ∃ c₂ : ℝ, (0 ≤ c₂ ∧ c₂ ≤ 1) ∧ X₁ = c₂ • (X₁ - X₂) := by
      set B₂ := Matrix.single i₁ (circulantPerm j₁ i₁) (1 : ℝ) -
        Matrix.single i₂ (circulantPerm j₂ i₂) 1
      obtain ⟨C₂, hC₂mem, hC₂eq⟩ :=
        (preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic.mp hT)
          j₁ B₂
      have hB₂_slice : B₂ ⊙ circulantPermMatrix j₁ = Matrix.single i₁ (circulantPerm j₁ i₁) 1 := by
        simp only [B₂, sub_hadamard, single_circulantPerm_hadamard_self,
          single_circulantPerm_hadamard_ne (Ne.symm hjne) i₂, sub_zero]
      rw [hB₂_slice, map_sub] at hC₂eq
      obtain ⟨r, hr0, hr1, hrC⟩ := (mem_circulantDoublyStochastic_iff).mp hC₂mem
      refine ⟨r m, ⟨hr0 m, Finset.single_le_sum (fun x _ ↦ hr0 x) (Finset.mem_univ m) |>.trans
        hr1.le⟩, ?_⟩
      have hslice := hadamard_circulantPermMatrix_eq_smul C₂ (X₁ - X₂) r hrC m
      rw [← hC₂eq, hm₁, sub_hadamard, hm₁, hm₂] at hslice
      exact hslice
    obtain ⟨c₁, hc₁, heq₁⟩ := hcoeff_sum
    obtain ⟨c₂, hc₂, heq₂⟩ := hcoeff_sub
    exact smul_add_sub_contradiction hi₁ hi₂ hc₁ hc₂ heq₁ heq₂
  obtain ⟨P, hP⟩ := exists_perm_eq_on_of_injOn s f hinj
  refine ⟨P, fun j i ↦ ?_⟩
  by_cases hj : j ∈ s
  · rw [hP j hj]
    exact hf j i
  · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hj
    rw [hj i, Matrix.zero_hadamard]

/-- Permutation intertwining for linear preservers of Hadamard circulant majorization: there exists
a permutation $P$ on $\mathrm{Fin}\,n$ such that $T(C_j \odot B) = C_{P(j)} \odot T(B)$ for all
$j \in \mathrm{Fin}\,n$ and $B \in M_n$. -/
theorem exists_perm_apply_hadamard_circulantPermMatrix {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : PreservesHadamardCirculantMajorization T) :
    ∃ P : Equiv.Perm (Fin n), ∀ (j : Fin n) (B : Matrix (Fin n) (Fin n) ℝ),
      T (circulantPermMatrix j ⊙ B) = circulantPermMatrix (P j) ⊙ T B := by
  obtain ⟨P, hP⟩ := exists_perm_hadamard_circulantPermMatrix_single_eq hT
  refine ⟨P, fun j B ↦ ?_⟩
  have hB : B = ∑ h : Fin n, ∑ k : Fin n, B h k • Matrix.single h k (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hCB : circulantPermMatrix j ⊙ B =
      ∑ h : Fin n, B h (circulantPerm j h) • Matrix.single h (circulantPerm j h) (1 : ℝ) := by
    conv_lhs => rw [hB]
    have hsum1 : circulantPermMatrix j ⊙
          (∑ h : Fin n, ∑ k : Fin n, B h k • Matrix.single h k (1 : ℝ)) =
        ∑ h : Fin n, ∑ k : Fin n,
          B h k • (Matrix.single h k (1 : ℝ) ⊙ circulantPermMatrix j) := by
      ext a b
      simp only [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum1]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_eq_single (circulantPerm j h)]
    · rw [single_circulantPerm_hadamard_self]
    · intro k _ hkj
      have := h.neZero
      have hkr : k = circulantPerm (k - h) h := by
        simp only [circulantPerm_apply, add_sub_cancel]
      have hne : k - h ≠ j := fun eq ↦ hkj (by
        rw [circulantPerm_apply, ← eq, add_sub_cancel])
      rw [hkr, single_circulantPerm_hadamard_ne hne h, smul_zero]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  have hT_rhs : circulantPermMatrix (P j) ⊙ T B =
      ∑ h : Fin n, B h (circulantPerm j h) • T (Matrix.single h (circulantPerm j h) 1) := by
    conv_lhs => rw [hB, map_sum]
    have hsum2 : circulantPermMatrix (P j) ⊙
          (∑ h : Fin n, T (∑ k : Fin n, B h k • Matrix.single h k (1 : ℝ))) =
        ∑ h : Fin n, ∑ k : Fin n,
          B h k • (T (Matrix.single h k 1) ⊙ circulantPermMatrix (P j)) := by
      ext a b
      simp only [map_sum, map_smul, Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum2]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_eq_single (circulantPerm j h)]
    · rw [hP j h]
    · intro k _ hkj
      have := h.neZero
      have hkr : k = circulantPerm (k - h) h := by
        simp only [circulantPerm_apply, add_sub_cancel]
      have hne : k - h ≠ j := fun eq ↦ hkj (by
        rw [circulantPerm_apply, ← eq, add_sub_cancel])
      have hPne : P (k - h) ≠ P j := fun eq ↦ hne (P.injective eq)
      have hdom : T (Matrix.single h k 1) ⊙ circulantPermMatrix (P (k - h)) =
          T (Matrix.single h k 1) := by
        have hdom0 := hP (k - h) h
        rwa [← hkr] at hdom0
      rw [hadamard_circulantPermMatrix_eq_zero_of_eq hdom hPne, smul_zero]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  rw [hT_rhs, hCB, map_sum]
  refine Finset.sum_congr rfl fun h _ ↦ map_smul T _ _

/-- Iterated permutation intertwining: if $T$ satisfies
$T(C_j \odot B) = C_{P(j)} \odot T(B)$ for all $j, B$, then $T^m(C_j \odot B) =
C_{P^m(j)} \odot T^m(B)$ for all $m \in \mathbb{N}$. -/
theorem apply_pow_hadamard_circulantPermMatrix_of_forall {n : ℕ}
    {T : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)} {P : Equiv.Perm (Fin n)}
    (hTP : ∀ (j : Fin n) (B : Matrix (Fin n) (Fin n) ℝ),
      T (circulantPermMatrix j ⊙ B) = circulantPermMatrix (P j) ⊙ T B)
    (m : ℕ) (j : Fin n) (B : Matrix (Fin n) (Fin n) ℝ) :
    (T ^ m) (circulantPermMatrix j ⊙ B) = circulantPermMatrix ((P ^ m) j) ⊙ (T ^ m) B := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, ih, hTP,
      pow_succ', Equiv.Perm.mul_apply]

end PermIntertwine

/-! ### Subspace invariance under circulant doubly stochastic matrices (Lemma 2.3) -/

section SubspaceInvariance

private lemma hadamard_mem_frobeniusOrthogonal_of_forall_mem {n : ℕ}
    {K : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {C : Matrix (Fin n) (Fin n) ℝ} (hK : ∀ Z ∈ K, C ⊙ Z ∈ K)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ frobeniusOrthogonal K) :
    C ⊙ X ∈ frobeniusOrthogonal K := by
  rw [mem_frobeniusOrthogonal_iff] at hX ⊢
  intro Z hZ
  calc ⟪C ⊙ X, Z⟫_ℝ = ⟪X, C ⊙ Z⟫_ℝ := inner_hadamard_left C X Z
    _ = 0 := hX (C ⊙ Z) (hK Z hZ)

/-- If $T : M_n \to M_n$ preserves Hadamard circulant majorization and $C$ is circulant doubly
stochastic, then $X \in \ker T \implies C \odot X \in \ker T$. -/
theorem hadamard_mem_ker_of_preservesHadamardCirculantMajorization {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : PreservesHadamardCirculantMajorization T) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ circulantDoublyStochastic n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ LinearMap.ker T) :
    C ⊙ X ∈ LinearMap.ker T := by
  rw [LinearMap.mem_ker] at hX ⊢
  obtain ⟨C', _, hC'⟩ := (hadamardCirculantMajorizedBy_iff).mp (hT (C ⊙ X) X ⟨C, hC, rfl⟩)
  rw [hC', hX, Matrix.hadamard_zero]

/-- If $T : M_n \to M_n$ preserves Hadamard circulant majorization and $C$ is circulant doubly
stochastic, then $X \in \mathrm{im}\,T \implies C \odot X \in \mathrm{im}\,T$. -/
theorem hadamard_mem_range_of_preservesHadamardCirculantMajorization {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : PreservesHadamardCirculantMajorization T) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ circulantDoublyStochastic n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ LinearMap.range T) :
    C ⊙ X ∈ LinearMap.range T := by
  obtain ⟨B, rfl⟩ := hX
  obtain ⟨r, _, _, rfl⟩ := (mem_circulantDoublyStochastic_iff).mp hC
  obtain ⟨P, hTP⟩ := exists_perm_apply_hadamard_circulantPermMatrix hT
  have heq : (∑ i : Fin n, r i • circulantPermMatrix i) ⊙ T B =
      T (∑ i : Fin n, r i • (circulantPermMatrix (P.symm i) ⊙ B)) := by
    calc (∑ i : Fin n, r i • circulantPermMatrix i) ⊙ T B
        = ∑ i : Fin n, r i • (circulantPermMatrix i ⊙ T B) := sum_smul_hadamard r _ (T B)
      _ = ∑ i : Fin n, r i • T (circulantPermMatrix (P.symm i) ⊙ B) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hTP (P.symm i) B, P.apply_symm_apply]
      _ = T (∑ i : Fin n, r i • (circulantPermMatrix (P.symm i) ⊙ B)) := by
          simp only [map_sum, map_smul]
  rw [heq]
  exact LinearMap.mem_range_self T _

/-- If $T : M_n \to M_n$ preserves Hadamard circulant majorization and $C$ is circulant doubly
stochastic, then $X \in (\ker T)^\perp \implies C \odot X \in (\ker T)^\perp$. -/
theorem hadamard_mem_ker_orthogonal_of_preservesHadamardCirculantMajorization {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : PreservesHadamardCirculantMajorization T) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ circulantDoublyStochastic n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ frobeniusOrthogonal (LinearMap.ker T)) :
    C ⊙ X ∈ frobeniusOrthogonal (LinearMap.ker T) :=
  hadamard_mem_frobeniusOrthogonal_of_forall_mem
    (fun _ hZ ↦ hadamard_mem_ker_of_preservesHadamardCirculantMajorization hT hC hZ) hX

/-- If $T : M_n \to M_n$ preserves Hadamard circulant majorization and $C$ is circulant doubly
stochastic, then $X \in (\mathrm{im}\,T)^\perp \implies C \odot X \in (\mathrm{im}\,T)^\perp$. -/
theorem hadamard_mem_range_orthogonal_of_preservesHadamardCirculantMajorization {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : PreservesHadamardCirculantMajorization T) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ circulantDoublyStochastic n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ frobeniusOrthogonal (LinearMap.range T)) :
    C ⊙ X ∈ frobeniusOrthogonal (LinearMap.range T) :=
  hadamard_mem_frobeniusOrthogonal_of_forall_mem
    (fun _ hZ ↦ hadamard_mem_range_of_preservesHadamardCirculantMajorization hT hC hZ) hX

end SubspaceInvariance

end Papers.arxiv_2412_04519
