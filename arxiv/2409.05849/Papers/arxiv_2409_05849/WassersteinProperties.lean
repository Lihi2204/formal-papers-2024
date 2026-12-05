module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Richter, Abhishek Y. Dubey, Axel
   Plinge, Christopher Mutschler, Daniel D. Scherer, Michael J. Hartmann, "Quantum Wasserstein
   Compilation: Unitary Compilation using the Quantum Earth Mover's Distance", arXiv:2409.05849,
   https://arxiv.org/abs/2409.05849. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05849.WassersteinDuality
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties of the Quantum Wasserstein Distance of Order 1

This module proves the two structural properties of the quantum Wasserstein distance of order 1
highlighted in Section 2.3 (`main.tex:338-339`) of arXiv:2409.05849:

- **Super-additivity (`main.tex:339`)**: for any `n`-qubit quantum states `ρ, σ` and any split
  `k ≤ n`,
  `W₁(ρ_{1..k}, σ_{1..k}) + W₁(ρ_{k+1..n}, σ_{k+1..n}) ≤ W₁(ρ, σ)`
  (`quantumW1Dist_superadditive`).
- **Non-unitary invariance and 3-qubit GHZ discrimination (`main.tex:338`)**: for the three
  3-qubit states `|000⟩` (`stateZeroThree`), `|GHZ₂⟩|0⟩` (`stateGhzZero`), and `|GHZ₂⟩|1⟩`
  (`stateGhzOne`), both `|000⟩` and `|GHZ₂⟩|0⟩` are orthogonal to `|GHZ₂⟩|1⟩`, so there exists a
  unitary `U` mapping `|000⟩ ↦ |GHZ₂⟩|0⟩` and fixing `|GHZ₂⟩|1⟩` (hence no unitarily invariant
  distance can distinguish the two pairs), yet
  `W₁(|GHZ₂⟩|0⟩, |GHZ₂⟩|1⟩) = 1 < 2 ≤ W₁(|000⟩, |GHZ₂⟩|1⟩)`
  (`quantumW1Dist_stateGhzZero_stateGhzOne`, `two_le_quantumW1Dist_stateZeroThree_stateGhzOne`,
  `quantumW1Dist_ghz_strict_lt`, `exists_unitary_quantumW1Dist_ne`). We also record
  `inner_stateZeroThree_stateGhzZero_ne_zero` witnessing that `|000⟩` and `|GHZ₂⟩|0⟩` are not
  orthogonal (`⟨000 | GHZ₂, 0⟩ = 1 / √2`), clarifying the prose in `main.tex:338`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

namespace Papers.arxiv_2409_05849

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-! ### Part 1: Partial-trace and tensor-embedding properties for subsystem splits -/

private theorem partialTraceLast_apply {n : ℕ} (k : ℕ) (hk : k ≤ n) (X : QubitMatrix n)
    (a a' : QubitIndex k) :
    partialTraceLast k hk X a a' =
      ∑ b : QubitIndex (n - k),
        X ((subsystemSplitEquiv k hk).symm (a, b)) ((subsystemSplitEquiv k hk).symm (a', b)) := by
  rw [partialTraceLast_eq, Cslib.Quantum.partialTraceRight_apply]
  simp only [Matrix.submatrix_apply]

private theorem partialTraceFirst_apply {n : ℕ} (k : ℕ) (hk : k ≤ n) (X : QubitMatrix n)
    (b b' : QubitIndex (n - k)) :
    partialTraceFirst k hk X b b' =
      ∑ a : QubitIndex k,
        X ((subsystemSplitEquiv k hk).symm (a, b)) ((subsystemSplitEquiv k hk).symm (a, b')) := by
  rw [partialTraceFirst_eq, Cslib.Quantum.partialTraceLeft_apply]
  simp only [Matrix.submatrix_apply]

private theorem tensorSplit_apply {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (A : QubitMatrix k) (B : QubitMatrix (n - k)) (x y : QubitIndex n) :
    tensorSplit k hk A B x y =
      A ((subsystemSplitEquiv k hk x).1) ((subsystemSplitEquiv k hk y).1) *
        B ((subsystemSplitEquiv k hk x).2) ((subsystemSplitEquiv k hk y).2) := by
  rw [tensorSplit_eq, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

private theorem tensorSplit_symm_apply {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (A : QubitMatrix k) (B : QubitMatrix (n - k))
    (a a' : QubitIndex k) (b b' : QubitIndex (n - k)) :
    tensorSplit k hk A B ((subsystemSplitEquiv k hk).symm (a, b))
      ((subsystemSplitEquiv k hk).symm (a', b')) = A a a' * B b b' := by
  rw [tensorSplit_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem partialTraceLast_sub {n : ℕ} (k : ℕ) (hk : k ≤ n) (X Y : QubitMatrix n) :
    partialTraceLast k hk (X - Y) = partialTraceLast k hk X - partialTraceLast k hk Y := by
  ext a a'
  simp [partialTraceLast_apply, Finset.sum_sub_distrib]

private theorem partialTraceFirst_sub {n : ℕ} (k : ℕ) (hk : k ≤ n) (X Y : QubitMatrix n) :
    partialTraceFirst k hk (X - Y) = partialTraceFirst k hk X - partialTraceFirst k hk Y := by
  ext b b'
  simp [partialTraceFirst_apply, Finset.sum_sub_distrib]

private theorem isHermitian_tensorSplit {n : ℕ} {k : ℕ} (hk : k ≤ n)
    {A : QubitMatrix k} {B : QubitMatrix (n - k)}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (tensorSplit k hk A B).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply, tensorSplit_apply, tensorSplit_apply, star_mul']
  have hA' := congrFun (congrFun hA.eq ((subsystemSplitEquiv k hk x).1))
    ((subsystemSplitEquiv k hk y).1)
  have hB' := congrFun (congrFun hB.eq ((subsystemSplitEquiv k hk x).2))
    ((subsystemSplitEquiv k hk y).2)
  rw [Matrix.conjTranspose_apply] at hA' hB'
  rw [hA', hB', mul_comm]

private theorem trace_tensorSplit_one_right_mul {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (A : QubitMatrix k) (X : QubitMatrix n) :
    (tensorSplit k hk A 1 * X).trace = (A * partialTraceLast k hk X).trace := by
  let e := subsystemSplitEquiv k hk
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hinner : ∀ b : QubitIndex (n - k),
      ∑ y : QubitIndex n, tensorSplit k hk A 1 (e.symm (a, b)) y * X y (e.symm (a, b)) =
        ∑ a' : QubitIndex k, A a a' * X (e.symm (a', b)) (e.symm (a, b)) := by
    intro b
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp only [e, tensorSplit_symm_apply, Matrix.one_apply_eq, mul_one]
    · intro b' _ hb'
      simp only [e, tensorSplit_symm_apply, Matrix.one_apply_ne (Ne.symm hb'), mul_zero, zero_mul]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [partialTraceLast_apply, Finset.mul_sum]

private theorem trace_tensorSplit_one_left_mul {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (B : QubitMatrix (n - k)) (X : QubitMatrix n) :
    (tensorSplit k hk 1 B * X).trace = (B * partialTraceFirst k hk X).trace := by
  let e := subsystemSplitEquiv k hk
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hinner : ∀ a : QubitIndex k,
      ∑ y : QubitIndex n, tensorSplit k hk 1 B (e.symm (a, b)) y * X y (e.symm (a, b)) =
        ∑ b' : QubitIndex (n - k), B b b' * X (e.symm (a, b')) (e.symm (a, b)) := by
    intro a
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp only [e, tensorSplit_symm_apply, Matrix.one_apply_eq, one_mul]
    · intro a' _ ha'
      simp only [e, tensorSplit_symm_apply, Matrix.one_apply_ne (Ne.symm ha'), zero_mul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [partialTraceFirst_apply, Finset.mul_sum]

private theorem l2_opNorm_tensorSplit_one_right {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (A : QubitMatrix k) :
    ‖tensorSplit k hk A 1‖ ≤ ‖A‖ := by
  let e := subsystemSplitEquiv k hk
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg A) (norm_nonneg v))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hv_split : ∑ x : QubitIndex n, ‖v.ofLp x‖ ^ 2 =
      ∑ b : QubitIndex (n - k),
        ‖WithLp.toLp 2 (fun a : QubitIndex k ↦ v.ofLp (e.symm (a, b)))‖ ^ 2 := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
  have hAv_split : ∑ x : QubitIndex n, ‖((tensorSplit k hk A 1).toEuclideanLin v).ofLp x‖ ^ 2 =
      ∑ b : QubitIndex (n - k),
        ‖A.toEuclideanLin
          (WithLp.toLp 2 (fun a : QubitIndex k ↦ v.ofLp (e.symm (a, b))))‖ ^ 2 := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 2
    change ((tensorSplit k hk A 1) *ᵥ v.ofLp) (e.symm (a, b)) =
      (A *ᵥ (fun a' : QubitIndex k ↦ v.ofLp (e.symm (a', b)))) a
    simp only [Matrix.mulVec, dotProduct]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp only [e, tensorSplit_symm_apply, Matrix.one_apply_eq, mul_one]
    · intro b' _ hb'
      simp only [e, tensorSplit_symm_apply, Matrix.one_apply_ne (Ne.symm hb'), mul_zero, zero_mul]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  change ∑ x : QubitIndex n, ‖((tensorSplit k hk A 1).toEuclideanLin v).ofLp x‖ ^ 2 ≤
    ‖A‖ ^ 2 * ∑ x : QubitIndex n, ‖v.ofLp x‖ ^ 2
  rw [hAv_split, hv_split, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  let vb : QubitSpace k := WithLp.toLp 2 (fun a : QubitIndex k ↦ v.ofLp (e.symm (a, b)))
  have hle : ‖A.toEuclideanLin vb‖ ≤ ‖A‖ * ‖vb‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm A.toEuclideanLin.toContinuousLinearMap vb
  calc ‖A.toEuclideanLin vb‖ ^ 2
      ≤ (‖A‖ * ‖vb‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ‖A‖ ^ 2 * ‖vb‖ ^ 2 := mul_pow _ _ 2

private theorem l2_opNorm_tensorSplit_one_left {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (B : QubitMatrix (n - k)) :
    ‖tensorSplit k hk 1 B‖ ≤ ‖B‖ := by
  let e := subsystemSplitEquiv k hk
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg B) (norm_nonneg v))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hv_split : ∑ x : QubitIndex n, ‖v.ofLp x‖ ^ 2 =
      ∑ a : QubitIndex k,
        ‖WithLp.toLp 2 (fun b : QubitIndex (n - k) ↦ v.ofLp (e.symm (a, b)))‖ ^ 2 := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
  have hBv_split : ∑ x : QubitIndex n, ‖((tensorSplit k hk 1 B).toEuclideanLin v).ofLp x‖ ^ 2 =
      ∑ a : QubitIndex k,
        ‖B.toEuclideanLin
          (WithLp.toLp 2 (fun b : QubitIndex (n - k) ↦ v.ofLp (e.symm (a, b))))‖ ^ 2 := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 2
    change ((tensorSplit k hk 1 B) *ᵥ v.ofLp) (e.symm (a, b)) =
      (B *ᵥ (fun b' : QubitIndex (n - k) ↦ v.ofLp (e.symm (a, b')))) b
    simp only [Matrix.mulVec, dotProduct]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp only [e, tensorSplit_symm_apply, Matrix.one_apply_eq, one_mul]
    · intro a' _ ha'
      simp only [e, tensorSplit_symm_apply, Matrix.one_apply_ne (Ne.symm ha'), zero_mul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  change ∑ x : QubitIndex n, ‖((tensorSplit k hk 1 B).toEuclideanLin v).ofLp x‖ ^ 2 ≤
    ‖B‖ ^ 2 * ∑ x : QubitIndex n, ‖v.ofLp x‖ ^ 2
  rw [hBv_split, hv_split, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  let va : QubitSpace (n - k) :=
    WithLp.toLp 2 (fun b : QubitIndex (n - k) ↦ v.ofLp (e.symm (a, b)))
  have hle : ‖B.toEuclideanLin va‖ ≤ ‖B‖ * ‖va‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm B.toEuclideanLin.toContinuousLinearMap va
  calc ‖B.toEuclideanLin va‖ ^ 2
      ≤ (‖B‖ * ‖va‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ‖B‖ ^ 2 * ‖va‖ ^ 2 := mul_pow _ _ 2

private theorem qubitLipschitz_tensorSplit_sum_left {n : ℕ} {k : ℕ} (hk : k ≤ n)
    {H₁ : QubitMatrix k} {H₂ : QubitMatrix (n - k)} (hH₂ : H₂.IsHermitian)
    {i : Fin n} (hi : i.1 < k) :
    qubitLipschitz i (tensorSplit k hk H₁ 1 + tensorSplit k hk 1 H₂) ≤
      qubitLipschitz ⟨i.1, hi⟩ H₁ := by
  let i₁ : Fin k := ⟨i.1, hi⟩
  refine le_qubitLipschitz i₁ H₁ fun K₁ hK₁ ↦ ?_
  let proj₁ : ({j : Fin n // j ≠ i} → Bool) → ({j : Fin k // j ≠ i₁} → Bool) :=
    fun u j ↦ u ⟨⟨j.1.1, lt_of_lt_of_le j.1.2 hk⟩, by
      intro h; apply j.2; exact Fin.ext (by have := congrArg Fin.val h; simpa [i₁] using this)⟩
  let proj₂ : ({j : Fin n // j ≠ i} → Bool) → QubitIndex (n - k) :=
    fun u j ↦ u ⟨⟨k + j.1, by omega⟩, by
      intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  let K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ :=
    fun u v ↦
      K₁ (proj₁ u) (proj₁ v) * (if proj₂ u = proj₂ v then 1 else 0) +
        (if proj₁ u = proj₁ v then 1 else 0) * H₂ (proj₂ u) (proj₂ v)
  have hK_herm : K.IsHermitian := by
    ext u v
    rw [Matrix.conjTranspose_apply]
    dsimp only [K]
    rw [star_add, star_mul', star_mul']
    have hK₁' := congrFun (congrFun hK₁.eq (proj₁ u)) (proj₁ v)
    have hH₂' := congrFun (congrFun hH₂.eq (proj₂ u)) (proj₂ v)
    rw [Matrix.conjTranspose_apply] at hK₁' hH₂'
    have h1 : star (if proj₂ v = proj₂ u then (1 : ℂ) else 0) =
        if proj₂ u = proj₂ v then 1 else 0 := by
      by_cases h : proj₂ v = proj₂ u
      · simp [h]
      · simp [h, Ne.symm h]
    have h2 : star (if proj₁ v = proj₁ u then (1 : ℂ) else 0) =
        if proj₁ u = proj₁ v then 1 else 0 := by
      by_cases h : proj₁ v = proj₁ u
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hK₁', hH₂', h1, h2]
  have hdiff : (tensorSplit k hk H₁ 1 + tensorSplit k hk 1 H₂) - tensorIdentityQubit i K =
      tensorSplit k hk (H₁ - tensorIdentityQubit i₁ K₁) 1 := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, tensorSplit_apply, tensorIdentityQubit_apply,
      Matrix.one_apply]
    dsimp only [K, proj₁, proj₂]
    have h_eq₁ : ((subsystemSplitEquiv k hk x).1 = (subsystemSplitEquiv k hk y).1) ↔
        (x i = y i ∧ (fun j : {j : Fin k // j ≠ i₁} ↦ x ⟨j.1.1, lt_of_lt_of_le j.1.2 hk⟩) =
          (fun j : {j : Fin k // j ≠ i₁} ↦ y ⟨j.1.1, lt_of_lt_of_le j.1.2 hk⟩)) := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · have := congrFun h i₁
          simpa [subsystemSplitEquiv_fst, i₁] using this
        · funext j
          have := congrFun h j.1
          simpa [subsystemSplitEquiv_fst] using this
      · rintro ⟨hxi, hrest⟩
        funext j
        by_cases hj : j = i₁
        · subst hj
          simpa [subsystemSplitEquiv_fst, i₁] using hxi
        · have := congrFun hrest ⟨j, hj⟩
          simpa [subsystemSplitEquiv_fst] using this
    have h_eq₂ : ((subsystemSplitEquiv k hk x).2 = (subsystemSplitEquiv k hk y).2) ↔
        ((fun j : Fin (n - k) ↦ x ⟨k + j.1, by omega⟩) =
          (fun j : Fin (n - k) ↦ y ⟨k + j.1, by omega⟩)) := Iff.rfl
    have h_xi : (subsystemSplitEquiv k hk x).1 i₁ = (subsystemSplitEquiv k hk y).1 i₁ ↔
        x i = y i := Iff.rfl
    have h_K1 : K₁ (fun j : {j : Fin k // j ≠ i₁} ↦ (subsystemSplitEquiv k hk x).1 j.1)
        (fun j : {j : Fin k // j ≠ i₁} ↦ (subsystemSplitEquiv k hk y).1 j.1) =
        K₁ (fun j : {j : Fin k // j ≠ i₁} ↦ x ⟨j.1.1, lt_of_lt_of_le j.1.2 hk⟩)
          (fun j : {j : Fin k // j ≠ i₁} ↦ y ⟨j.1.1, lt_of_lt_of_le j.1.2 hk⟩) := rfl
    have h_H2 : H₂ (subsystemSplitEquiv k hk x).2 (subsystemSplitEquiv k hk y).2 =
        H₂ (fun j : Fin (n - k) ↦ x ⟨k + j.1, by omega⟩)
          (fun j : Fin (n - k) ↦ y ⟨k + j.1, by omega⟩) := rfl
    simp only [h_xi, h_K1, h_H2, h_eq₁, h_eq₂]
    by_cases h1 : x i = y i <;>
      by_cases h2 : (fun j : {j : Fin k // j ≠ i₁} ↦ x ⟨j.1.1, lt_of_lt_of_le j.1.2 hk⟩) =
        (fun j : {j : Fin k // j ≠ i₁} ↦ y ⟨j.1.1, lt_of_lt_of_le j.1.2 hk⟩) <;>
      by_cases h3 : (fun j : Fin (n - k) ↦ x ⟨k + j.1, by omega⟩) =
        (fun j : Fin (n - k) ↦ y ⟨k + j.1, by omega⟩) <;>
      simp [h1, h2, h3]
  calc qubitLipschitz i (tensorSplit k hk H₁ 1 + tensorSplit k hk 1 H₂)
      ≤ 2 * ‖(tensorSplit k hk H₁ 1 + tensorSplit k hk 1 H₂) - tensorIdentityQubit i K‖ :=
        qubitLipschitz_le i _ hK_herm
    _ = 2 * ‖tensorSplit k hk (H₁ - tensorIdentityQubit i₁ K₁) 1‖ := by rw [hdiff]
    _ ≤ 2 * ‖H₁ - tensorIdentityQubit i₁ K₁‖ := by
        linarith [l2_opNorm_tensorSplit_one_right k hk (H₁ - tensorIdentityQubit i₁ K₁)]

private theorem qubitLipschitz_tensorSplit_sum_right {n : ℕ} {k : ℕ} (hk : k ≤ n)
    {H₁ : QubitMatrix k} {H₂ : QubitMatrix (n - k)} (hH₁ : H₁.IsHermitian)
    {i : Fin n} (hi : ¬ i.1 < k) :
    qubitLipschitz i (tensorSplit k hk H₁ 1 + tensorSplit k hk 1 H₂) ≤
      qubitLipschitz ⟨i.1 - k, by omega⟩ H₂ := by
  let i₂ : Fin (n - k) := ⟨i.1 - k, by omega⟩
  refine le_qubitLipschitz i₂ H₂ fun K₂ hK₂ ↦ ?_
  let proj₁ : ({j : Fin n // j ≠ i} → Bool) → QubitIndex k :=
    fun u j ↦ u ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, by
      intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  let proj₂ : ({j : Fin n // j ≠ i} → Bool) → ({j : Fin (n - k) // j ≠ i₂} → Bool) :=
    fun u j ↦ u ⟨⟨k + j.1.1, by omega⟩, by
      intro h; apply j.2; have := congrArg Fin.val h; dsimp at this
      exact Fin.ext (by dsimp [i₂]; omega)⟩
  let K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ :=
    fun u v ↦
      H₁ (proj₁ u) (proj₁ v) * (if proj₂ u = proj₂ v then 1 else 0) +
        (if proj₁ u = proj₁ v then 1 else 0) * K₂ (proj₂ u) (proj₂ v)
  have hK_herm : K.IsHermitian := by
    ext u v
    rw [Matrix.conjTranspose_apply]
    dsimp only [K]
    rw [star_add, star_mul', star_mul']
    have hH₁' := congrFun (congrFun hH₁.eq (proj₁ u)) (proj₁ v)
    have hK₂' := congrFun (congrFun hK₂.eq (proj₂ u)) (proj₂ v)
    rw [Matrix.conjTranspose_apply] at hH₁' hK₂'
    have h1 : star (if proj₂ v = proj₂ u then (1 : ℂ) else 0) =
        if proj₂ u = proj₂ v then 1 else 0 := by
      by_cases h : proj₂ v = proj₂ u
      · simp [h]
      · simp [h, Ne.symm h]
    have h2 : star (if proj₁ v = proj₁ u then (1 : ℂ) else 0) =
        if proj₁ u = proj₁ v then 1 else 0 := by
      by_cases h : proj₁ v = proj₁ u
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hH₁', hK₂', h1, h2]
  have hdiff : (tensorSplit k hk H₁ 1 + tensorSplit k hk 1 H₂) - tensorIdentityQubit i K =
      tensorSplit k hk 1 (H₂ - tensorIdentityQubit i₂ K₂) := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, tensorSplit_apply, tensorIdentityQubit_apply,
      Matrix.one_apply]
    dsimp only [K, proj₁, proj₂]
    have h_eq₁ : ((subsystemSplitEquiv k hk x).1 = (subsystemSplitEquiv k hk y).1) ↔
        ((fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) =
          (fun j : Fin k ↦ y ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) := Iff.rfl
    have h_eq₂ : ((subsystemSplitEquiv k hk x).2 = (subsystemSplitEquiv k hk y).2) ↔
        (x i = y i ∧ (fun j : {j : Fin (n - k) // j ≠ i₂} ↦ x ⟨k + j.1.1, by omega⟩) =
          (fun j : {j : Fin (n - k) // j ≠ i₂} ↦ y ⟨k + j.1.1, by omega⟩)) := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · have := congrFun h i₂
          have hidx : (⟨k + i₂.1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [i₂]; omega)
          simpa [subsystemSplitEquiv_snd, hidx] using this
        · funext j
          have := congrFun h j.1
          simpa [subsystemSplitEquiv_snd] using this
      · rintro ⟨hxi, hrest⟩
        funext j
        by_cases hj : j = i₂
        · subst hj
          have hidx : (⟨k + i₂.1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [i₂]; omega)
          simpa [subsystemSplitEquiv_snd, hidx] using hxi
        · have := congrFun hrest ⟨j, hj⟩
          simpa [subsystemSplitEquiv_snd] using this
    have h_xi : (subsystemSplitEquiv k hk x).2 i₂ = (subsystemSplitEquiv k hk y).2 i₂ ↔
        x i = y i := by
      have hidx : (⟨k + i₂.1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [i₂]; omega)
      simp [subsystemSplitEquiv_snd, hidx]
    have h_K2 : K₂ (fun j : {j : Fin (n - k) // j ≠ i₂} ↦ (subsystemSplitEquiv k hk x).2 j.1)
        (fun j : {j : Fin (n - k) // j ≠ i₂} ↦ (subsystemSplitEquiv k hk y).2 j.1) =
        K₂ (fun j : {j : Fin (n - k) // j ≠ i₂} ↦ x ⟨k + j.1.1, by omega⟩)
          (fun j : {j : Fin (n - k) // j ≠ i₂} ↦ y ⟨k + j.1.1, by omega⟩) := rfl
    have h_H1 : H₁ (subsystemSplitEquiv k hk x).1 (subsystemSplitEquiv k hk y).1 =
        H₁ (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
          (fun j : Fin k ↦ y ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := rfl
    simp only [h_xi, h_K2, h_H1, h_eq₁, h_eq₂]
    by_cases h1 : x i = y i <;>
      by_cases h2 : (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) =
        (fun j : Fin k ↦ y ⟨j.1, lt_of_lt_of_le j.2 hk⟩) <;>
      by_cases h3 : (fun j : {j : Fin (n - k) // j ≠ i₂} ↦ x ⟨k + j.1.1, by omega⟩) =
        (fun j : {j : Fin (n - k) // j ≠ i₂} ↦ y ⟨k + j.1.1, by omega⟩) <;>
      simp [h1, h2, h3]
  calc qubitLipschitz i (tensorSplit k hk H₁ 1 + tensorSplit k hk 1 H₂)
      ≤ 2 * ‖(tensorSplit k hk H₁ 1 + tensorSplit k hk 1 H₂) - tensorIdentityQubit i K‖ :=
        qubitLipschitz_le i _ hK_herm
    _ = 2 * ‖tensorSplit k hk 1 (H₂ - tensorIdentityQubit i₂ K₂)‖ := by rw [hdiff]
    _ ≤ 2 * ‖H₂ - tensorIdentityQubit i₂ K₂‖ := by
        linarith [l2_opNorm_tensorSplit_one_left k hk (H₂ - tensorIdentityQubit i₂ K₂)]

/-- **Super-additivity of the quantum `W₁` distance** (Section 2.3, `main.tex:339`;
De Palma et al., 2022): for any `n`-qubit density matrices `ρ, σ` and any split `k ≤ n`,
`W₁(ρ_{1..k}, σ_{1..k}) + W₁(ρ_{k+1..n}, σ_{k+1..n}) ≤ W₁(ρ, σ)`. -/
theorem quantumW1Dist_superadditive {n : ℕ} {k : ℕ} (hk : k ≤ n) {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    quantumW1Dist (partialTraceLast k hk ρ) (partialTraceLast k hk σ) +
      quantumW1Dist (partialTraceFirst k hk ρ) (partialTraceFirst k hk σ) ≤
      quantumW1Dist ρ σ := by
  have hρ₁ := isDensityMatrix_partialTraceLast hk hρ
  have hσ₁ := isDensityMatrix_partialTraceLast hk hσ
  have hρ₂ := isDensityMatrix_partialTraceFirst hk hρ
  have hσ₂ := isDensityMatrix_partialTraceFirst hk hσ
  have hX₁ : (partialTraceLast k hk ρ - partialTraceLast k hk σ).IsHermitian :=
    hρ₁.posSemidef.isHermitian.sub hσ₁.posSemidef.isHermitian
  have htr₁ : (partialTraceLast k hk ρ - partialTraceLast k hk σ).trace = 0 := by
    rw [Matrix.trace_sub, hρ₁.trace_eq_one, hσ₁.trace_eq_one, sub_self]
  have hX₂ : (partialTraceFirst k hk ρ - partialTraceFirst k hk σ).IsHermitian :=
    hρ₂.posSemidef.isHermitian.sub hσ₂.posSemidef.isHermitian
  have htr₂ : (partialTraceFirst k hk ρ - partialTraceFirst k hk σ).trace = 0 := by
    rw [Matrix.trace_sub, hρ₂.trace_eq_one, hσ₂.trace_eq_one, sub_self]
  obtain ⟨H₁, hH₁, -, hLip₁, hVal₁⟩ := exists_optimal_observable_quantumW1Norm hX₁ htr₁
  obtain ⟨H₂, hH₂, -, hLip₂, hVal₂⟩ := exists_optimal_observable_quantumW1Norm hX₂ htr₂
  let H : QubitMatrix n := tensorSplit k hk H₁ 1 + tensorSplit k hk 1 H₂
  have hH_herm : H.IsHermitian :=
    (isHermitian_tensorSplit hk hH₁ Matrix.isHermitian_one).add
      (isHermitian_tensorSplit hk Matrix.isHermitian_one hH₂)
  have hH_lip : quantumLipschitzNorm H ≤ 1 := by
    rw [quantumLipschitzNorm_le_iff H zero_le_one]
    intro i
    by_cases hi : i.1 < k
    · exact (qubitLipschitz_tensorSplit_sum_left hk hH₂ hi).trans
        ((qubitLipschitz_le_quantumLipschitzNorm ⟨i.1, hi⟩ H₁).trans hLip₁)
    · exact (qubitLipschitz_tensorSplit_sum_right hk hH₁ hi).trans
        ((qubitLipschitz_le_quantumLipschitzNorm ⟨i.1 - k, by omega⟩ H₂).trans hLip₂)
  have hX : (ρ - σ).IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  have htr : (ρ - σ).trace = 0 := by
    rw [Matrix.trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self]
  have htrace : (H * (ρ - σ)).trace.re =
      (H₁ * (partialTraceLast k hk ρ - partialTraceLast k hk σ)).trace.re +
        (H₂ * (partialTraceFirst k hk ρ - partialTraceFirst k hk σ)).trace.re := by
    dsimp only [H]
    rw [add_mul, Matrix.trace_add, Complex.add_re,
      trace_tensorSplit_one_right_mul, trace_tensorSplit_one_left_mul,
      partialTraceLast_sub, partialTraceFirst_sub]
  rw [quantumW1Dist_eq_norm_sub, quantumW1Dist_eq_norm_sub, quantumW1Dist_eq_norm_sub]
  rw [← hVal₁, ← hVal₂, ← htrace]
  exact re_trace_mul_le_quantumW1Norm hH_herm hH_lip hX htr

/-! ### Part 2: Non-unitary invariance and 3-qubit GHZ discrimination (`main.tex:338`) -/

/-- The 3-qubit computational basis state `|000⟩` (`main.tex:338`). -/
def stateZeroThree : QubitSpace 3 :=
  WithLp.toLp 2 fun x : QubitIndex 3 ↦ if x 0 = false ∧ x 1 = false ∧ x 2 = false then 1 else 0

/-- The 3-qubit state `|GHZ₂⟩|0⟩ = (1 / √2)(|000⟩ + |110⟩)` (`main.tex:338`). -/
noncomputable def stateGhzZero : QubitSpace 3 :=
  WithLp.toLp 2 fun x : QubitIndex 3 ↦
    if x 0 = x 1 ∧ x 2 = false then ((Real.sqrt 2 : ℂ)⁻¹) else 0

/-- The 3-qubit state `|GHZ₂⟩|1⟩ = (1 / √2)(|001⟩ + |111⟩)` (`main.tex:338`). -/
noncomputable def stateGhzOne : QubitSpace 3 :=
  WithLp.toLp 2 fun x : QubitIndex 3 ↦
    if x 0 = x 1 ∧ x 2 = true then ((Real.sqrt 2 : ℂ)⁻¹) else 0

private def mkIdx3 (b0 b1 b2 : Bool) : QubitIndex 3 :=
  fun i ↦ match i.1 with
    | 0 => b0
    | 1 => b1
    | _ => b2

private theorem sum_qubitIndex3 {M : Type*} [AddCommMonoid M] (f : QubitIndex 3 → M) :
    ∑ x : QubitIndex 3, f x =
      f (mkIdx3 false false false) + f (mkIdx3 false false true) +
      f (mkIdx3 false true false) + f (mkIdx3 false true true) +
      f (mkIdx3 true false false) + f (mkIdx3 true false true) +
      f (mkIdx3 true true false) + f (mkIdx3 true true true) := by
  let e : QubitIndex 3 ≃ Bool × Bool × Bool :=
    { toFun := fun x ↦ (x 0, x 1, x 2)
      invFun := fun p ↦ mkIdx3 p.1 p.2.1 p.2.2
      left_inv := fun x ↦ by
        funext i
        fin_cases i <;> rfl
      right_inv := fun ⟨b0, b1, b2⟩ ↦ rfl }
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_symm_mk]
  abel

/-- `stateZeroThree` is a unit vector. -/
theorem norm_stateZeroThree : ‖stateZeroThree‖ = 1 := by
  refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg stateZeroThree])
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ x : QubitIndex 3, ‖stateZeroThree.ofLp x‖ ^ 2 = 1
  rw [sum_qubitIndex3]
  simp [stateZeroThree, mkIdx3]

/-- `stateGhzZero` is a unit vector. -/
theorem norm_stateGhzZero : ‖stateGhzZero‖ = 1 := by
  refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg stateGhzZero])
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ x : QubitIndex 3, ‖stateGhzZero.ofLp x‖ ^ 2 = 1
  rw [sum_qubitIndex3]
  simp [stateGhzZero, mkIdx3]
  norm_num

/-- `stateGhzOne` is a unit vector. -/
theorem norm_stateGhzOne : ‖stateGhzOne‖ = 1 := by
  refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg stateGhzOne])
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ x : QubitIndex 3, ‖stateGhzOne.ofLp x‖ ^ 2 = 1
  rw [sum_qubitIndex3]
  simp [stateGhzOne, mkIdx3]
  norm_num

/-- `|000⟩` and `|GHZ₂⟩|1⟩` are orthogonal. -/
theorem inner_stateZeroThree_stateGhzOne :
    @inner ℂ _ _ stateZeroThree stateGhzOne = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  rw [sum_qubitIndex3]
  simp [stateZeroThree, stateGhzOne, mkIdx3]

/-- `|GHZ₂⟩|0⟩` and `|GHZ₂⟩|1⟩` are orthogonal. -/
theorem inner_stateGhzZero_stateGhzOne :
    @inner ℂ _ _ stateGhzZero stateGhzOne = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  rw [sum_qubitIndex3]
  simp [stateGhzZero, stateGhzOne, mkIdx3]

/-- `|000⟩` and `|GHZ₂⟩|0⟩` have inner product `1 / √2 ≠ 0` (witnessing that the three states in
`main.tex:338` are not all pairwise orthogonal, though both `|000⟩` and `|GHZ₂⟩|0⟩` are orthogonal
to the target `|GHZ₂⟩|1⟩`). -/
theorem inner_stateZeroThree_stateGhzZero_ne_zero :
    @inner ℂ _ _ stateZeroThree stateGhzZero ≠ 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  have hval : (∑ x : QubitIndex 3, stateGhzZero.ofLp x * star (stateZeroThree.ofLp x)) =
      ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [sum_qubitIndex3]
    simp [stateZeroThree, stateGhzZero, mkIdx3]
  rw [hval]
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))

private theorem l2_opNorm_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ x, ‖d x‖ ≤ C) :
    ‖Matrix.diagonal d‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg v))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hentry : ((Matrix.diagonal d).toEuclideanLin v).ofLp x = d x * v.ofLp x := by
    change ((Matrix.diagonal d) *ᵥ v.ofLp) x = d x * v.ofLp x
    simp [Matrix.mulVec_diagonal]
  change ‖((Matrix.diagonal d).toEuclideanLin v).ofLp x‖ ^ 2 ≤ C ^ 2 * ‖v.ofLp x‖ ^ 2
  rw [hentry, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd x) 2) (sq_nonneg _)

private theorem qubitLipschitz_half_pauliZ_le {n : ℕ} (j i : Fin n) :
    qubitLipschitz i
      (Matrix.diagonal fun x : QubitIndex n ↦ if x j then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) ≤ 1 := by
  let Zj : QubitMatrix n :=
    Matrix.diagonal fun x : QubitIndex n ↦ if x j then (-1 / 2 : ℂ) else (1 / 2 : ℂ)
  change qubitLipschitz i Zj ≤ 1
  by_cases hji : j = i
  · subst hji
    have hle := qubitLipschitz_le j Zj (K := 0) Matrix.isHermitian_zero
    have hK0 : tensorIdentityQubit j 0 = 0 := by
      ext x y; simp [tensorIdentityQubit_apply]
    rw [hK0, sub_zero] at hle
    have hnorm : ‖Zj‖ ≤ (1 / 2 : ℝ) := by
      refine l2_opNorm_diagonal_le _ (by norm_num) fun x ↦ ?_
      split_ifs <;> norm_num
    linarith
  · let K : Matrix ({m : Fin n // m ≠ i} → Bool) ({m : Fin n // m ≠ i} → Bool) ℂ :=
      Matrix.diagonal fun u ↦ if u ⟨j, hji⟩ then (-1 / 2 : ℂ) else (1 / 2 : ℂ)
    have hK : K.IsHermitian := by
      ext u v
      simp only [Matrix.conjTranspose_apply, K, Matrix.diagonal_apply]
      by_cases huv : v = u
      · subst huv; split_ifs <;> simp
      · simp [huv, Ne.symm huv]
    have hle := qubitLipschitz_le i Zj hK
    have hdiff : Zj - tensorIdentityQubit i K = 0 := by
      ext x y
      simp only [Matrix.sub_apply, Matrix.zero_apply, Zj, tensorIdentityQubit_apply, K,
        Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hnot : ¬ (x i = y i ∧ (fun m : {m : Fin n // m ≠ i} ↦ x m.1) =
            (fun m : {m : Fin n // m ≠ i} ↦ y m.1)) := by
          rintro ⟨hi, hrest⟩
          apply hxy
          funext m
          by_cases hm : m = i
          · subst hm; exact hi
          · exact congrFun hrest ⟨m, hm⟩
        by_cases hxi : x i = y i
        · have hne : (fun m : {m : Fin n // m ≠ i} ↦ x m.1) ≠
              (fun m : {m : Fin n // m ≠ i} ↦ y m.1) := fun h ↦ hnot ⟨hxi, h⟩
          simp [hxy, hxi, hne]
        · simp [hxy, hxi]
    rw [hdiff, norm_zero, mul_zero] at hle
    linarith

private theorem qubitLipschitz_sum_half_pauliZ_le {n : ℕ} (i : Fin n) :
    qubitLipschitz i
      (Matrix.diagonal fun x : QubitIndex n ↦
        ∑ j : Fin n, if x j then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) ≤ 1 := by
  let H : QubitMatrix n :=
    Matrix.diagonal fun x : QubitIndex n ↦
      ∑ j : Fin n, if x j then (-1 / 2 : ℂ) else (1 / 2 : ℂ)
  change qubitLipschitz i H ≤ 1
  let K : Matrix ({m : Fin n // m ≠ i} → Bool) ({m : Fin n // m ≠ i} → Bool) ℂ :=
    Matrix.diagonal fun u ↦
      ∑ m : {m : Fin n // m ≠ i}, if u m then (-1 / 2 : ℂ) else (1 / 2 : ℂ)
  have hK : K.IsHermitian := by
    ext u v
    rw [Matrix.conjTranspose_apply]
    simp only [K, Matrix.diagonal_apply]
    by_cases huv : v = u
    · subst huv
      simp only [↓reduceIte, star_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
    · simp [huv, Ne.symm huv]
  have hle := qubitLipschitz_le i H hK
  have hdiff : H - tensorIdentityQubit i K =
      Matrix.diagonal fun x : QubitIndex n ↦ if x i then (-1 / 2 : ℂ) else (1 / 2 : ℂ) := by
    ext x y
    simp only [Matrix.sub_apply, H, tensorIdentityQubit_apply, K, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, one_mul]
      have hsplit : (∑ j : Fin n, if x j then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) =
          (if x i then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) +
            ∑ m : {m : Fin n // m ≠ i}, if x m.1 then (-1 / 2 : ℂ) else (1 / 2 : ℂ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        symm
        refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
        · intro m _; exact Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩
        · intro m₁ _ m₂ _ h; exact Subtype.ext h
        · intro j hj
          exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
        · intro m _; rfl
      rw [hsplit]
      ring
    · have hnot : ¬ (x i = y i ∧ (fun m : {m : Fin n // m ≠ i} ↦ x m.1) =
          (fun m : {m : Fin n // m ≠ i} ↦ y m.1)) := by
        rintro ⟨hi, hrest⟩
        apply hxy
        funext m
        by_cases hm : m = i
        · subst hm; exact hi
        · exact congrFun hrest ⟨m, hm⟩
      by_cases hxi : x i = y i
      · have hne : (fun m : {m : Fin n // m ≠ i} ↦ x m.1) ≠
            (fun m : {m : Fin n // m ≠ i} ↦ y m.1) := fun h ↦ hnot ⟨hxi, h⟩
        simp [hxy, hxi, hne]
      · simp [hxy, hxi]
  rw [hdiff] at hle
  have hnorm : ‖Matrix.diagonal fun x : QubitIndex n ↦
      if x i then (-1 / 2 : ℂ) else (1 / 2 : ℂ)‖ ≤ (1 / 2 : ℝ) := by
    refine l2_opNorm_diagonal_le _ (by norm_num) fun x ↦ ?_
    split_ifs <;> norm_num
  linarith

private theorem re_trace_diagonal_mul_pureState {n : ℕ} (d : QubitIndex n → ℝ)
    (ψ : QubitSpace n) :
    ((Matrix.diagonal fun x ↦ (d x : ℂ)) * Cslib.Quantum.pureState ψ).trace.re =
      ∑ x : QubitIndex n, d x * ‖ψ.ofLp x‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Cslib.Quantum.pureState_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    have hmul : ψ.ofLp x * star (ψ.ofLp x) = ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
  · intro y _ hy; simp [Ne.symm hy]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Exact `W₁` distance between `|GHZ₂⟩|0⟩` and `|GHZ₂⟩|1⟩`: `W₁(|GHZ₂⟩|0⟩, |GHZ₂⟩|1⟩) = 1`. -/
theorem quantumW1Dist_stateGhzZero_stateGhzOne :
    quantumW1Dist (Cslib.Quantum.pureState stateGhzZero)
      (Cslib.Quantum.pureState stateGhzOne) = 1 := by
  let ρ := Cslib.Quantum.pureState stateGhzZero
  let σ := Cslib.Quantum.pureState stateGhzOne
  have hρ : Cslib.Quantum.IsDensityMatrix ρ :=
    Cslib.Quantum.isDensityMatrix_pureState norm_stateGhzZero
  have hσ : Cslib.Quantum.IsDensityMatrix σ :=
    Cslib.Quantum.isDensityMatrix_pureState norm_stateGhzOne
  have hX_herm : (ρ - σ).IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  have hX_tr : (ρ - σ).trace = 0 := by
    rw [Matrix.trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self]
  apply le_antisymm
  · have hpt : partialTraceQubit (2 : Fin 3) (ρ - σ) = 0 := by
      ext y z
      rw [partialTraceQubit_apply]
      simp only [Matrix.sub_apply, Matrix.zero_apply, ρ, σ, Cslib.Quantum.pureState_apply,
        Fintype.sum_bool]
      have hy_t : ((qubitSplitEquiv (2 : Fin 3)).symm (true, y)) 2 = true :=
        qubitSplitEquiv_symm_self 2 true y
      have hy_f : ((qubitSplitEquiv (2 : Fin 3)).symm (false, y)) 2 = false :=
        qubitSplitEquiv_symm_self 2 false y
      have hz_t : ((qubitSplitEquiv (2 : Fin 3)).symm (true, z)) 2 = true :=
        qubitSplitEquiv_symm_self 2 true z
      have hz_f : ((qubitSplitEquiv (2 : Fin 3)).symm (false, z)) 2 = false :=
        qubitSplitEquiv_symm_self 2 false z
      have hy0_t : ((qubitSplitEquiv (2 : Fin 3)).symm (true, y)) 0 = y ⟨0, by decide⟩ :=
        qubitSplitEquiv_symm_ne 2 true y (by decide)
      have hy1_t : ((qubitSplitEquiv (2 : Fin 3)).symm (true, y)) 1 = y ⟨1, by decide⟩ :=
        qubitSplitEquiv_symm_ne 2 true y (by decide)
      have hy0_f : ((qubitSplitEquiv (2 : Fin 3)).symm (false, y)) 0 = y ⟨0, by decide⟩ :=
        qubitSplitEquiv_symm_ne 2 false y (by decide)
      have hy1_f : ((qubitSplitEquiv (2 : Fin 3)).symm (false, y)) 1 = y ⟨1, by decide⟩ :=
        qubitSplitEquiv_symm_ne 2 false y (by decide)
      have hz0_t : ((qubitSplitEquiv (2 : Fin 3)).symm (true, z)) 0 = z ⟨0, by decide⟩ :=
        qubitSplitEquiv_symm_ne 2 true z (by decide)
      have hz1_t : ((qubitSplitEquiv (2 : Fin 3)).symm (true, z)) 1 = z ⟨1, by decide⟩ :=
        qubitSplitEquiv_symm_ne 2 true z (by decide)
      have hz0_f : ((qubitSplitEquiv (2 : Fin 3)).symm (false, z)) 0 = z ⟨0, by decide⟩ :=
        qubitSplitEquiv_symm_ne 2 false z (by decide)
      have hz1_f : ((qubitSplitEquiv (2 : Fin 3)).symm (false, z)) 1 = z ⟨1, by decide⟩ :=
        qubitSplitEquiv_symm_ne 2 false z (by decide)
      simp [stateGhzZero, stateGhzOne, hy_t, hy_f, hz_t, hz_f,
        hy0_t, hy1_t, hy0_f, hy1_f, hz0_t, hz1_t, hz0_f, hz1_f]
    let D : Fin 3 → QubitMatrix 3 := fun i ↦ if i = 2 then ρ - σ else 0
    have hD : IsW1Decomposition (ρ - σ) D := by
      refine isW1Decomposition_iff.mpr ⟨fun i ↦ ?_, ?_⟩
      · dsimp only [D]
        split_ifs with hi
        · subst hi; exact ⟨hX_herm, hpt⟩
        · exact ⟨Matrix.isHermitian_zero, partialTraceQubit_zero i⟩
      · rw [Finset.sum_eq_single (2 : Fin 3)]
        · simp [D]
        · intro i _ hi; simp [D, hi]
        · simp
    have hcost := quantumW1Norm_le_of_decomp hD
    have hsum : ∑ i : Fin 3, (D i).traceNorm = (ρ - σ).traceNorm := by
      rw [Finset.sum_eq_single (2 : Fin 3)]
      · simp [D]
      · intro i _ hi; simp [D, hi, Matrix.traceNorm_zero]
      · simp
    rw [quantumW1Dist_eq_norm_sub]
    have htri : (ρ - σ).traceNorm ≤ 2 := by
      calc (ρ - σ).traceNorm = (ρ + -σ).traceNorm := by rw [sub_eq_add_neg]
        _ ≤ ρ.traceNorm + (-σ).traceNorm := Matrix.traceNorm_add_le ρ (-σ)
        _ = ρ.traceNorm + σ.traceNorm := by rw [Matrix.traceNorm_neg]
        _ = 1 + 1 := by
            rw [traceNorm_pureState stateGhzZero, traceNorm_pureState stateGhzOne,
              norm_stateGhzZero, norm_stateGhzOne]
            norm_num
        _ = 2 := by norm_num
    rw [hsum] at hcost
    linarith
  · let d : QubitIndex 3 → ℝ := fun x ↦ if x 2 then (-1 / 2 : ℝ) else (1 / 2 : ℝ)
    let H : QubitMatrix 3 := Matrix.diagonal fun x ↦ (d x : ℂ)
    have hH_herm : H.IsHermitian := by
      ext x y
      simp only [Matrix.conjTranspose_apply, H, Matrix.diagonal_apply]
      by_cases hxy : y = x
      · subst hxy; simp
      · simp [hxy, Ne.symm hxy]
    have hH_lip : quantumLipschitzNorm H ≤ 1 := by
      rw [quantumLipschitzNorm_le_iff H zero_le_one]
      intro i
      have hHeq : H = Matrix.diagonal fun x : QubitIndex 3 ↦
          if x (2 : Fin 3) then (-1 / 2 : ℂ) else (1 / 2 : ℂ) := by
        ext x y; simp only [H, d, Matrix.diagonal_apply]; split_ifs <;> norm_num
      rw [hHeq]
      exact qubitLipschitz_half_pauliZ_le (2 : Fin 3) i
    have hval : (H * (ρ - σ)).trace.re = 1 := by
      rw [mul_sub, Matrix.trace_sub, Complex.sub_re,
        re_trace_diagonal_mul_pureState, re_trace_diagonal_mul_pureState]
      rw [sum_qubitIndex3, sum_qubitIndex3]
      simp [d, stateGhzZero, stateGhzOne, mkIdx3]
      norm_num
    rw [quantumW1Dist_eq_norm_sub, ← hval]
    exact re_trace_mul_le_quantumW1Norm hH_herm hH_lip hX_herm hX_tr

/-- Lower bound `2 ≤ W₁(|000⟩, |GHZ₂⟩|1⟩)` witnessed by `H = (1 / 2)(Z₀ + Z₁ + Z₂)`. -/
theorem two_le_quantumW1Dist_stateZeroThree_stateGhzOne :
    2 ≤ quantumW1Dist (Cslib.Quantum.pureState stateZeroThree)
      (Cslib.Quantum.pureState stateGhzOne) := by
  let ρ := Cslib.Quantum.pureState stateZeroThree
  let σ := Cslib.Quantum.pureState stateGhzOne
  have hρ : Cslib.Quantum.IsDensityMatrix ρ :=
    Cslib.Quantum.isDensityMatrix_pureState norm_stateZeroThree
  have hσ : Cslib.Quantum.IsDensityMatrix σ :=
    Cslib.Quantum.isDensityMatrix_pureState norm_stateGhzOne
  have hX_herm : (ρ - σ).IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  have hX_tr : (ρ - σ).trace = 0 := by
    rw [Matrix.trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self]
  let d : QubitIndex 3 → ℝ := fun x ↦ ∑ j : Fin 3, if x j then (-1 / 2 : ℝ) else (1 / 2 : ℝ)
  let H : QubitMatrix 3 := Matrix.diagonal fun x ↦ (d x : ℂ)
  have hH_herm : H.IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, H, Matrix.diagonal_apply]
    by_cases hxy : y = x
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  have hH_lip : quantumLipschitzNorm H ≤ 1 := by
    rw [quantumLipschitzNorm_le_iff H zero_le_one]
    intro i
    have hHeq : H = Matrix.diagonal fun x : QubitIndex 3 ↦
        ∑ j : Fin 3, if x j then (-1 / 2 : ℂ) else (1 / 2 : ℂ) := by
      ext x y
      simp only [H, d, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> norm_num
      · simp [hxy]
    rw [hHeq]
    exact qubitLipschitz_sum_half_pauliZ_le i
  have hval : (H * (ρ - σ)).trace.re = 2 := by
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re,
      re_trace_diagonal_mul_pureState, re_trace_diagonal_mul_pureState]
    rw [sum_qubitIndex3, sum_qubitIndex3]
    simp [d, Fin.sum_univ_three, stateZeroThree, stateGhzOne, mkIdx3]
    norm_num
  rw [quantumW1Dist_eq_norm_sub, ← hval]
  exact re_trace_mul_le_quantumW1Norm hH_herm hH_lip hX_herm hX_tr

/-- **GHZ discrimination (`main.tex:338`)**: moving from `|000⟩` to `|GHZ₂⟩|0⟩` strictly decreases
the quantum `W₁` distance to `|GHZ₂⟩|1⟩`. -/
theorem quantumW1Dist_ghz_strict_lt :
    quantumW1Dist (Cslib.Quantum.pureState stateGhzZero) (Cslib.Quantum.pureState stateGhzOne) <
      quantumW1Dist (Cslib.Quantum.pureState stateZeroThree)
        (Cslib.Quantum.pureState stateGhzOne) := by
  rw [quantumW1Dist_stateGhzZero_stateGhzOne]
  linarith [two_le_quantumW1Dist_stateZeroThree_stateGhzOne]

/-- There exists a 3-qubit unitary `U` sending `|000⟩ ↦ |GHZ₂⟩|0⟩` while fixing `|GHZ₂⟩|1⟩`.
Hence no unitarily invariant distance can distinguish the pair `(|000⟩, |GHZ₂⟩|1⟩)` from
`(|GHZ₂⟩|0⟩, |GHZ₂⟩|1⟩)` (`main.tex:338`). -/
theorem exists_unitary_ghz_equivalence :
    ∃ U : Matrix.unitaryGroup (QubitIndex 3) ℂ,
      applyUnitary U stateZeroThree = stateGhzZero ∧
      applyUnitary U stateGhzOne = stateGhzOne := by
  let A : Matrix (QubitIndex 3) Bool ℂ :=
    fun x b ↦ if b then stateGhzOne.ofLp x else stateZeroThree.ofLp x
  let B : Matrix (QubitIndex 3) Bool ℂ :=
    fun x b ↦ if b then stateGhzOne.ofLp x else stateGhzZero.ofLp x
  have hnorm_sum : ∀ ψ : QubitSpace 3, ‖ψ‖ = 1 →
      ∑ x : QubitIndex 3, star (ψ.ofLp x) * ψ.ofLp x = 1 := by
    intro ψ hψ
    have hinner := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
    rw [hψ, EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [dotProduct, Pi.star_apply] at hinner
    norm_num at hinner
    simpa only [mul_comm, ← Complex.star_def] using hinner
  have hgram : Aᴴ * A = Bᴴ * B := by
    ext b c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    dsimp only [A, B]
    cases b <;> cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hnorm_sum stateZeroThree norm_stateZeroThree, hnorm_sum stateGhzZero norm_stateGhzZero]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := inner_stateZeroThree_stateGhzOne
      have h2 := inner_stateGhzZero_stateGhzOne
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1 h2
      simp only [dotProduct, Pi.star_apply] at h1 h2
      have h1' : ∑ x : QubitIndex 3, star (stateZeroThree.ofLp x) * stateGhzOne.ofLp x = 0 := by
        simpa only [mul_comm] using h1
      have h2' : ∑ x : QubitIndex 3, star (stateGhzZero.ofLp x) * stateGhzOne.ofLp x = 0 := by
        simpa only [mul_comm] using h2
      rw [h1', h2']
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := inner_stateZeroThree_stateGhzOne
      have h2 := inner_stateGhzZero_stateGhzOne
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1 h2
      simp only [dotProduct, Pi.star_apply] at h1 h2
      have h1' : ∑ x : QubitIndex 3, star (stateGhzOne.ofLp x) * stateZeroThree.ofLp x = 0 := by
        have := congrArg star h1
        simpa [star_sum, star_mul'] using this
      have h2' : ∑ x : QubitIndex 3, star (stateGhzOne.ofLp x) * stateGhzZero.ofLp x = 0 := by
        have := congrArg star h2
        simpa [star_sum, star_mul'] using this
      rw [h1', h2']
    · simp only [↓reduceIte]
  obtain ⟨U, hU, hUA⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq A B hgram
  refine ⟨⟨U, hU⟩, ?_, ?_⟩
  · ext x
    have h := congrFun (congrFun hUA x) false
    rw [Matrix.mul_apply] at h
    change (applyUnitary ⟨U, hU⟩ stateZeroThree).ofLp x = stateGhzZero.ofLp x
    simpa [applyUnitary_ofLp, Matrix.mulVec, dotProduct, A, B] using h
  · ext x
    have h := congrFun (congrFun hUA x) true
    rw [Matrix.mul_apply] at h
    change (applyUnitary ⟨U, hU⟩ stateGhzOne).ofLp x = stateGhzOne.ofLp x
    simpa [applyUnitary_ofLp, Matrix.mulVec, dotProduct, A, B] using h

/-- **Non-unitary invariance of the quantum `W₁` distance** (`main.tex:338`):
there exist 3-qubit states `ρ, σ` and a unitary `U` such that
`W₁(U ρ Uᴴ, U σ Uᴴ) ≠ W₁(ρ, σ)`. -/
theorem exists_unitary_quantumW1Dist_ne :
    ∃ (U : Matrix.unitaryGroup (QubitIndex 3) ℂ) (ρ σ : QubitMatrix 3),
      Cslib.Quantum.IsDensityMatrix ρ ∧ Cslib.Quantum.IsDensityMatrix σ ∧
      quantumW1Dist ((U : QubitMatrix 3) * ρ * (U : QubitMatrix 3)ᴴ)
        ((U : QubitMatrix 3) * σ * (U : QubitMatrix 3)ᴴ) ≠
      quantumW1Dist ρ σ := by
  obtain ⟨U, hU0, hU1⟩ := exists_unitary_ghz_equivalence
  refine ⟨U, Cslib.Quantum.pureState stateZeroThree, Cslib.Quantum.pureState stateGhzOne,
    Cslib.Quantum.isDensityMatrix_pureState norm_stateZeroThree,
    Cslib.Quantum.isDensityMatrix_pureState norm_stateGhzOne, ?_⟩
  have hconj : ∀ ψ : QubitSpace 3,
      (U : QubitMatrix 3) * Cslib.Quantum.pureState ψ * (U : QubitMatrix 3)ᴴ =
        Cslib.Quantum.pureState (applyUnitary U ψ) := by
    intro ψ
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Cslib.Quantum.pureState_apply,
      applyUnitary_ofLp, Matrix.mulVec, dotProduct]
    have hrhs : (∑ j : QubitIndex 3, (U : QubitMatrix 3) x j * ψ.ofLp j) *
        star (∑ k : QubitIndex 3, (U : QubitMatrix 3) y k * ψ.ofLp k) =
        ∑ j : QubitIndex 3, ∑ k : QubitIndex 3,
          (U : QubitMatrix 3) x j * ψ.ofLp j *
            (star ((U : QubitMatrix 3) y k) * star (ψ.ofLp k)) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_mul']
    calc ∑ k : QubitIndex 3,
          (∑ j : QubitIndex 3, (U : QubitMatrix 3) x j * (ψ.ofLp j * star (ψ.ofLp k))) *
            star ((U : QubitMatrix 3) y k)
        = ∑ j : QubitIndex 3, ∑ k : QubitIndex 3,
            (U : QubitMatrix 3) x j * ψ.ofLp j *
              (star ((U : QubitMatrix 3) y k) * star (ψ.ofLp k)) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = _ := hrhs.symm
  rw [hconj stateZeroThree, hconj stateGhzOne, hU0, hU1]
  exact ne_of_lt quantumW1Dist_ghz_strict_lt

end Papers.arxiv_2409_05849
