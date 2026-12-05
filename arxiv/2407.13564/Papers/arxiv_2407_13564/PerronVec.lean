module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyogi Choi, Woocheol Choi, Gwangil Kim,
   "Convergence result for the gradient-push algorithm and its application to boost up the
   Push-DIging algorithm", arXiv:2407.13564 (v1), https://arxiv.org/abs/2407.13564. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13564.Defs

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Perron–Frobenius Eigenvector and Mixing Operator Nonexpansiveness

Establishes the Perron–Frobenius stationary distribution and mixing nonexpansiveness results from
Sections 1 and 3 of `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):

- Existence and uniqueness of the strictly positive Perron right eigenvector
  $\pi \in \mathbb{R}_{>0}^n$ satisfying $W \pi = \pi$ and $\sum_{j=1}^n \pi_j = 1$ for any mixing
  matrix `W` (`IsMixingMatrix.existsUnique_perronVec`, `IsMixingMatrix.perronVec`).
- **Lemma 3.3**: nonexpansiveness of the Kronecker mixing map
  $\|J(x)\|_{\pi \otimes \mathbf{1}_d} \le \|x\|_{\pi \otimes \mathbf{1}_d}$
  (`piVecNorm_mixOp_le`), the exact squared-norm gap identity (`piVecNorm_sq_sub_mixOp_sq`), and the
  equality characterization $\|J(x)\|_{\pi \otimes \mathbf{1}_d} = \|x\|_{\pi \otimes \mathbf{1}_d}
  \iff \exists \zeta, \forall j, x_j = \pi_j \zeta$ (`piVecNorm_mixOp_eq_iff`).

## Main declarations

- `Papers.arxiv_2407_13564.IsMixingMatrix.existsUnique_perronVec`
- `Papers.arxiv_2407_13564.IsMixingMatrix.perronVec`, `perronVec_pos`, `sum_perronVec`,
  `mulVec_perronVec`, `eq_perronVec`
- `Papers.arxiv_2407_13564.piVecNorm_mixOp_le`,
  `Papers.arxiv_2407_13564.piVecNorm_sq_sub_mixOp_sq`,
  `Papers.arxiv_2407_13564.piVecNorm_mixOp_eq_iff`

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 1: `existsUnique_perronVec`, `perronVec`.
- Section 3: `piVecNorm_mixOp_le`,
  `piVecNorm_mixOp_eq_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace InnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section PerronVector

variable {n : ℕ}

/-- Every column-stochastic irreducible matrix on `Fin n` (`0 < n`) has a unique strictly
positive right eigenvector `π` for eigenvalue `1` summing to `1`. -/
theorem IsMixingMatrix.existsUnique_perronVec [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix W) :
    ∃! π : Fin n → ℝ, (∀ i, 0 < π i) ∧ (∑ i : Fin n, π i = 1) ∧ W *ᵥ π = π := by
  have hne : Nonempty (Fin n) := ⟨0⟩
  obtain ⟨r, hr_pos, v, hv_pos, hWv⟩ := hW.irreducible.exists_mulVec_eq_smul
  have hsum_v : 0 < ∑ i : Fin n, v i :=
    Finset.sum_pos (fun i _ ↦ hv_pos i) Finset.univ_nonempty
  have hr_eq : r = 1 := by
    have hsum_Wv : ∑ i : Fin n, (W *ᵥ v) i = ∑ j : Fin n, v j :=
      Matrix.sum_mulVec_of_mem_colStochastic hW.mem_colStochastic
    have hsum_rv : ∑ i : Fin n, (r • v) i = r * ∑ i : Fin n, v i := by
      simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [hWv] at hsum_Wv
    rw [hsum_rv] at hsum_Wv
    nlinarith
  set π : Fin n → ℝ := (∑ j : Fin n, v j)⁻¹ • v
  have hπ_pos : ∀ i, 0 < π i := fun i ↦ mul_pos (inv_pos.mpr hsum_v) (hv_pos i)
  have hπ_sum : ∑ i : Fin n, π i = 1 := by
    simp only [π, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hsum_v.ne'
  have hWπ : W *ᵥ π = π := by
    rw [Matrix.mulVec_smul, hWv, hr_eq, one_smul]
  refine ⟨π, ⟨hπ_pos, hπ_sum, hWπ⟩, ?_⟩
  rintro π' ⟨hπ'_pos, hπ'_sum, hWπ'⟩
  have hWπ1 : W *ᵥ π = (1 : ℝ) • π := by rwa [one_smul]
  have hWπ'1 : W *ᵥ π' = (1 : ℝ) • π' := by rwa [one_smul]
  obtain ⟨c, hc⟩ := hW.irreducible.exists_eq_smul_of_mulVec_eq_smul hπ_pos hWπ1 hWπ'1
  have hc1 : c = 1 := by
    have h := hπ'_sum
    rw [hc] at h
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ_sum, mul_one] at h
    exact h
  rw [hc, hc1, one_smul]

/-- The canonical strictly positive stationary vector `π` of a mixing matrix `W` on `Fin n`
(`0 < n`), normalized so that `∑ i, π i = 1` and `W *ᵥ π = π`. -/
noncomputable def IsMixingMatrix.perronVec [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix W) : Fin n → ℝ :=
  hW.existsUnique_perronVec.choose

/-- Every coordinate of `hW.perronVec` is strictly positive. -/
theorem IsMixingMatrix.perronVec_pos [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix W) (i : Fin n) : 0 < hW.perronVec i :=
  hW.existsUnique_perronVec.choose_spec.1.1 i

/-- The entries of `hW.perronVec` sum to `1`. -/
theorem IsMixingMatrix.sum_perronVec [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix W) : ∑ i : Fin n, hW.perronVec i = 1 :=
  hW.existsUnique_perronVec.choose_spec.1.2.1

/-- The eigenvector equation `W *ᵥ hW.perronVec = hW.perronVec`. -/
theorem IsMixingMatrix.mulVec_perronVec [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix W) : W *ᵥ hW.perronVec = hW.perronVec :=
  hW.existsUnique_perronVec.choose_spec.1.2.2

/-- Uniqueness characterization of `hW.perronVec`. -/
theorem IsMixingMatrix.eq_perronVec [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix W) {π : Fin n → ℝ} (hpos : ∀ i, 0 < π i)
    (hsum : ∑ i : Fin n, π i = 1) (hWπ : W *ᵥ π = π) :
    π = hW.perronVec :=
  hW.existsUnique_perronVec.choose_spec.2 π ⟨hpos, hsum, hWπ⟩

end PerronVector

section Lemma33

variable {n d : ℕ}

/-- Nonexpansiveness of `mixOp W`: for any column-stochastic matrix `W` and positive right
eigenvector `π` satisfying `W *ᵥ π = π`,
$\|J(x)\|_{\pi \otimes \mathbf{1}_d} \le \|x\|_{\pi \otimes \mathbf{1}_d}$. -/
theorem piVecNorm_mixOp_le {W : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hW : W ∈ Matrix.colStochastic ℝ (Fin n)) (hπ : ∀ i, 0 < π i) (hWπ : W *ᵥ π = π)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    piVecNorm π (mixOp W x) ≤ piVecNorm π x := by
  have hWnn : ∀ i j, 0 ≤ W i j := fun i j ↦ Matrix.nonneg_of_mem_colStochastic hW
  rw [← sq_le_sq₀ (piVecNorm_nonneg _ _) (piVecNorm_nonneg _ _), piVecNorm_sq hπ, piVecNorm_sq hπ]
  have hrow : ∀ k : Fin n,
      (1 / π k) * ‖∑ j : Fin n, W k j • x j‖ ^ 2 ≤
        ∑ j : Fin n, (W k j / π j) * ‖x j‖ ^ 2 := by
    intro k
    have htri : ‖∑ j : Fin n, W k j • x j‖ ≤ ∑ j : Fin n, W k j * ‖x j‖ := by
      calc ‖∑ j : Fin n, W k j • x j‖
          ≤ ∑ j : Fin n, ‖W k j • x j‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, W k j * ‖x j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hWnn k j)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun j : Fin n ↦ Real.sqrt (W k j * π j))
      (g := fun j : Fin n ↦ Real.sqrt (W k j / π j) * ‖x j‖)
    have hfg : ∑ j : Fin n,
        Real.sqrt (W k j * π j) * (Real.sqrt (W k j / π j) * ‖x j‖) =
        ∑ j : Fin n, W k j * ‖x j‖ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hWnn k j) (hπ j).le)]
      have hsimp : W k j * π j * (W k j / π j) = (W k j) ^ 2 := by
        have hπ0 : π j ≠ 0 := (hπ j).ne'
        field_simp
      rw [hsimp, Real.sqrt_sq (hWnn k j)]
    have hf2 : ∑ j : Fin n, (Real.sqrt (W k j * π j)) ^ 2 = π k := by
      have h := congrFun hWπ k
      simp only [Matrix.mulVec, dotProduct] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (mul_nonneg (hWnn k j) (hπ j).le)
    have hg2 : ∑ j : Fin n, (Real.sqrt (W k j / π j) * ‖x j‖) ^ 2 =
        ∑ j : Fin n, (W k j / π j) * ‖x j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (div_nonneg (hWnn k j) (hπ j).le)]
    rw [hfg, hf2, hg2] at hcs
    have hsq : ‖∑ j : Fin n, W k j • x j‖ ^ 2 ≤ π k * ∑ j : Fin n, (W k j / π j) * ‖x j‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg zero_le_one (hπ k).le)
    have hcancel : (1 / π k) * (π k * ∑ j : Fin n, (W k j / π j) * ‖x j‖ ^ 2) =
        ∑ j : Fin n, (W k j / π j) * ‖x j‖ ^ 2 := by
      have hπ0 : π k ≠ 0 := (hπ k).ne'
      field_simp
    exact hmul.trans_eq hcancel
  calc ∑ k : Fin n, (1 / π k) * ‖mixOp W x k‖ ^ 2
      ≤ ∑ k : Fin n, ∑ j : Fin n, (W k j / π j) * ‖x j‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hrow k
    _ = ∑ j : Fin n, ∑ k : Fin n, (W k j / π j) * ‖x j‖ ^ 2 := Finset.sum_comm
    _ = ∑ j : Fin n, (1 / π j) * ‖x j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsum : ∑ k : Fin n, (W k j / π j) * ‖x j‖ ^ 2 =
            (∑ k : Fin n, W k j) * ((1 / π j) * ‖x j‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum, Matrix.sum_col_of_mem_colStochastic hW j, one_mul]

/-- Exact squared-norm gap identity for `mixOp W` under a column-stochastic matrix `W` with
positive eigenvector `π`:
`‖x‖_{π⊗1}^2 - ‖J(x)‖_{π⊗1}^2 = ∑_k (1 / (2 π_k)) * ∑_j ∑_l (W_{kj} π_j) (W_{kl} π_l)
‖x_j / π_j - x_l / π_l‖^2`. -/
theorem piVecNorm_sq_sub_mixOp_sq {W : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hW : W ∈ Matrix.colStochastic ℝ (Fin n)) (hπ : ∀ i, 0 < π i) (hWπ : W *ᵥ π = π)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (piVecNorm π x) ^ 2 - (piVecNorm π (mixOp W x)) ^ 2 =
      ∑ k : Fin n, (1 / (2 * π k)) *
        ∑ j : Fin n, ∑ l : Fin n,
          (W k j * π j) * (W k l * π l) * ‖(π j)⁻¹ • x j - (π l)⁻¹ • x l‖ ^ 2 := by
  rw [piVecNorm_sq hπ, piVecNorm_sq hπ]
  have hlhs_first : ∑ j : Fin n, (1 / π j) * ‖x j‖ ^ 2 =
      ∑ k : Fin n, ∑ j : Fin n, (W k j / π j) * ‖x j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum : ∑ k : Fin n, (W k j / π j) * ‖x j‖ ^ 2 =
        (∑ k : Fin n, W k j) * ((1 / π j) * ‖x j‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, Matrix.sum_col_of_mem_colStochastic hW j, one_mul]
  rw [hlhs_first, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hπk : π k ≠ 0 := (hπ k).ne'
  have hWπk : ∑ j : Fin n, W k j * π j = π k := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hWπ k
  have hexp_inner : ∑ j : Fin n, ∑ l : Fin n,
      (W k j * π j) * (W k l * π l) * ‖(π j)⁻¹ • x j - (π l)⁻¹ • x l‖ ^ 2 =
      2 * π k * (∑ j : Fin n, (W k j / π j) * ‖x j‖ ^ 2) -
        2 * ‖∑ j : Fin n, W k j • x j‖ ^ 2 := by
    have hterm : ∀ j l : Fin n,
        (W k j * π j) * (W k l * π l) * ‖(π j)⁻¹ • x j - (π l)⁻¹ • x l‖ ^ 2 =
        (W k l * π l) * ((W k j / π j) * ‖x j‖ ^ 2) +
          (W k j * π j) * ((W k l / π l) * ‖x l‖ ^ 2) -
          2 * @inner ℝ _ _ (W k j • x j) (W k l • x l) := by
      intro j l
      have hπj : π j ≠ 0 := (hπ j).ne'
      have hπl : π l ≠ 0 := (hπ l).ne'
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hπ j).le),
        Real.norm_of_nonneg (inv_nonneg.mpr (hπ l).le), real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right]
      field_simp
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsum1 : ∑ j : Fin n, ∑ l : Fin n, (W k l * π l) * ((W k j / π j) * ‖x j‖ ^ 2) =
        π k * ∑ j : Fin n, (W k j / π j) * ‖x j‖ ^ 2 := by
      calc ∑ j : Fin n, ∑ l : Fin n, (W k l * π l) * ((W k j / π j) * ‖x j‖ ^ 2)
          = ∑ j : Fin n, (∑ l : Fin n, W k l * π l) * ((W k j / π j) * ‖x j‖ ^ 2) := by
              refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
        _ = ∑ j : Fin n, π k * ((W k j / π j) * ‖x j‖ ^ 2) := by
              refine Finset.sum_congr rfl fun j _ ↦ by rw [hWπk]
        _ = π k * ∑ j : Fin n, (W k j / π j) * ‖x j‖ ^ 2 := by rw [← Finset.mul_sum]
    have hsum2 : ∑ j : Fin n, ∑ l : Fin n, (W k j * π j) * ((W k l / π l) * ‖x l‖ ^ 2) =
        π k * ∑ l : Fin n, (W k l / π l) * ‖x l‖ ^ 2 := by
      rw [Finset.sum_comm]
      calc ∑ l : Fin n, ∑ j : Fin n, (W k j * π j) * ((W k l / π l) * ‖x l‖ ^ 2)
          = ∑ l : Fin n, (∑ j : Fin n, W k j * π j) * ((W k l / π l) * ‖x l‖ ^ 2) := by
              refine Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_mul]
        _ = ∑ l : Fin n, π k * ((W k l / π l) * ‖x l‖ ^ 2) := by
              refine Finset.sum_congr rfl fun l _ ↦ by rw [hWπk]
        _ = π k * ∑ l : Fin n, (W k l / π l) * ‖x l‖ ^ 2 := by rw [← Finset.mul_sum]
    have hsum3 : ∑ j : Fin n, ∑ l : Fin n, 2 * ⟪W k j • x j, W k l • x l⟫_ℝ =
        2 * ‖∑ j : Fin n, W k j • x j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, Finset.mul_sum]
    rw [hsum1, hsum2, hsum3]
    ring
  rw [hexp_inner]
  simp only [mixOp_apply]
  field_simp

/-- Equality characterization for `mixOp W`: for a mixing matrix `W` and its positive stationary
vector `π`, $\|J(x)\|_{\pi \otimes \mathbf{1}_d} = \|x\|_{\pi \otimes \mathbf{1}_d}$ if and
only if there exists $\zeta \in \mathbb{R}^d$ such that $x_j = \pi_j \zeta$ for all
$j \in \{1, \dots, n\}$. -/
theorem piVecNorm_mixOp_eq_iff [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) (hWπ : W *ᵥ π = π)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    piVecNorm π (mixOp W x) = piVecNorm π x ↔
      ∃ ζ : EuclideanSpace ℝ (Fin d), ∀ j : Fin n, x j = π j • ζ := by
  constructor
  · intro heq
    have hgap : (piVecNorm π x) ^ 2 - (piVecNorm π (mixOp W x)) ^ 2 = 0 := by
      rw [heq, sub_self]
    rw [piVecNorm_sq_sub_mixOp_sq hW.mem_colStochastic hπ hWπ] at hgap
    have hterm_nn : ∀ k : Fin n, 0 ≤ (1 / (2 * π k)) *
        ∑ j : Fin n, ∑ l : Fin n,
          (W k j * π j) * (W k l * π l) * ‖(π j)⁻¹ • x j - (π l)⁻¹ • x l‖ ^ 2 := by
      intro k
      refine mul_nonneg (div_nonneg zero_le_one (by linarith [hπ k])) ?_
      exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (hW.nonneg k j) (hπ j).le)
          (mul_nonneg (hW.nonneg k l) (hπ l).le)) (sq_nonneg _)
    have hedge : ∀ k j : Fin n, 0 < W k j → (π j)⁻¹ • x j = (π k)⁻¹ • x k := by
      intro k j hWkj
      have hk0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i).mp hgap k (Finset.mem_univ k)
      have hsum_k : ∑ a : Fin n, ∑ b : Fin n,
          (W k a * π a) * (W k b * π b) * ‖(π a)⁻¹ • x a - (π b)⁻¹ • x b‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hk0).resolve_left (div_pos zero_lt_one (by linarith [hπ k])).ne'
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (hW.nonneg k a) (hπ a).le)
            (mul_nonneg (hW.nonneg k b) (hπ b).le)) (sq_nonneg _)).mp hsum_k j (Finset.mem_univ j)
      have hjk0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (hW.nonneg k j) (hπ j).le)
          (mul_nonneg (hW.nonneg k b) (hπ b).le)) (sq_nonneg _)).mp hj0 k (Finset.mem_univ k)
      have hcoeff_pos : 0 < (W k j * π j) * (W k k * π k) :=
        mul_pos (mul_pos hWkj (hπ j)) (mul_pos (hW.diag_pos k) (hπ k))
      have hnorm0 : ‖(π j)⁻¹ • x j - (π k)⁻¹ • x k‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hjk0).resolve_left hcoeff_pos.ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    have hpow_eq : ∀ m : ℕ, ∀ i j : Fin n, 0 < (W ^ m) i j →
        (π j)⁻¹ • x j = (π i)⁻¹ • x i := by
      intro m
      induction m with
      | zero =>
        intro i j hij
        rw [pow_zero, Matrix.one_apply] at hij
        split_ifs at hij with h
        · rw [h]
        · exact absurd hij (lt_irrefl 0)
      | succ m ih =>
        intro i j hij
        rw [pow_succ, Matrix.mul_apply] at hij
        by_contra hne
        have hzero : ∑ l : Fin n, (W ^ m) i l * W l j = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          by_cases h1 : (W ^ m) i l = 0
          · simp [h1]
          · by_cases h2 : W l j = 0
            · simp [h2]
            · have hpos1 : 0 < (W ^ m) i l :=
                lt_of_le_of_ne (Matrix.pow_apply_nonneg hW.nonneg m i l) (Ne.symm h1)
              have hpos2 : 0 < W l j := lt_of_le_of_ne (hW.nonneg l j) (Ne.symm h2)
              exact absurd ((hedge l j hpos2).trans (ih i l hpos1)) hne
        linarith
    refine ⟨(π 0)⁻¹ • x 0, fun j ↦ ?_⟩
    obtain ⟨m, _, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hW.nonneg).mp hW.irreducible 0 j
    have hxj := hpow_eq m 0 j hm
    have h1 := congrArg (fun v ↦ π j • v) hxj
    change π j • (π j)⁻¹ • x j = π j • (π 0)⁻¹ • x 0 at h1
    rw [smul_smul, mul_inv_cancel₀ (hπ j).ne', one_smul] at h1
    exact h1
  · rintro ⟨ζ, hζ⟩
    have hJx : mixOp W x = x := by
      refine funext fun i ↦ ?_
      simp only [mixOp_apply, hζ, smul_smul]
      have hWπi : ∑ j : Fin n, W i j * π j = π i := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hWπ i
      calc ∑ j : Fin n, (W i j * π j) • ζ
          = (∑ j : Fin n, W i j * π j) • ζ := by rw [Finset.sum_smul]
        _ = π i • ζ := by rw [hWπi]
    rw [hJx]

end Lemma33

end Papers.arxiv_2407_13564
