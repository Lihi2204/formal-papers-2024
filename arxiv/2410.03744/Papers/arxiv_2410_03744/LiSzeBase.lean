module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v1),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.OpenProblems

import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Li–Sze Half-Space Intersection and Rank-1 Base Case

Defines the Li–Sze half-space intersection `liSzeSet`, establishes its translation, rotation, and
adjoint invariance properties together with Hermitian decomposition identities, and proves the
rank-1 inclusion `liSzeSet 1 hk A ⊆ higherRankNumericalRange 1 A` via Hahn–Banach separation.

## Main declarations

- `Papers.arxiv_2410_03744.liSzeSet`, `Papers.arxiv_2410_03744.liSzeSet_def`,
  `Papers.arxiv_2410_03744.mem_liSzeSet_iff`: the Li–Sze half-space intersection
  $\{\alpha \in \mathbb{C} \mid \forall \theta,\; \mathrm{Re}(e^{i\theta}\alpha +
  e^{-i\theta}\bar{\alpha}) \le \lambda_k(e^{i\theta}A + e^{-i\theta}A^*)\}$.
- `Papers.arxiv_2410_03744.eigenvalues₀_sub_real_smul_one`,
  `Papers.arxiv_2410_03744.eigenvalues₀_smul_nonneg`: sorted eigenvalue shift and scaling.
- `Papers.arxiv_2410_03744.mem_liSzeSet_iff_zero_mem_sub`: translation invariance.
- `Papers.arxiv_2410_03744.zero_mem_liSzeSet_smul_exp_iff`: unimodular rotation invariance at `0`.
- `Papers.arxiv_2410_03744.mem_higherRankNumericalRange_one_of_mem_liSzeSet`: rank-1 base case.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix
open scoped InnerProductSpace

/-! ### Li–Sze Set and Eigenvalue Shift/Scaling Helpers -/

/-- The Li–Sze half-space intersection of order `k` for a complex square matrix `A`:
$\{\alpha \in \mathbb{C} \mid \forall \theta \in \mathbb{R},\;
\mathrm{Re}(e^{i\theta}\alpha + e^{-i\theta}\bar{\alpha}) \le
\lambda_k(e^{i\theta} A + e^{-i\theta} A^*)\}$. -/
def liSzeSet {n : Type*} [Fintype n] [DecidableEq n] (k : ℕ)
    (hk : k - 1 < Fintype.card n) (A : Matrix n n ℂ) : Set ℂ :=
  {α : ℂ | ∀ θ : ℝ,
    (Complex.exp (Complex.I * (θ : ℂ)) * α +
      Complex.exp (-(Complex.I * (θ : ℂ))) * star α).re ≤
      (isHermitian_exp_smul_add_conjTranspose A θ).eigenvalues₀ ⟨k - 1, hk⟩}

/-- Definitional expansion of `liSzeSet`. -/
theorem liSzeSet_def {n : Type*} [Fintype n] [DecidableEq n] (k : ℕ)
    (hk : k - 1 < Fintype.card n) (A : Matrix n n ℂ) :
    liSzeSet k hk A =
      {α : ℂ | ∀ θ : ℝ,
        (Complex.exp (Complex.I * (θ : ℂ)) * α +
          Complex.exp (-(Complex.I * (θ : ℂ))) * star α).re ≤
          (isHermitian_exp_smul_add_conjTranspose A θ).eigenvalues₀ ⟨k - 1, hk⟩} := by
  rfl

/-- Membership characterization for `liSzeSet`. -/
@[simp]
theorem mem_liSzeSet_iff {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    {hk : k - 1 < Fintype.card n} {A : Matrix n n ℂ} {α : ℂ} :
    α ∈ liSzeSet k hk A ↔
      ∀ θ : ℝ,
        (Complex.exp (Complex.I * (θ : ℂ)) * α +
          Complex.exp (-(Complex.I * (θ : ℂ))) * star α).re ≤
          (isHermitian_exp_smul_add_conjTranspose A θ).eigenvalues₀ ⟨k - 1, hk⟩ := by
  rfl

/-- Shifting a Hermitian matrix by a real scalar shifts every sorted eigenvalue by `-c`. -/
theorem eigenvalues₀_sub_real_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (c : ℝ)
    (hHc : (H - (c : ℂ) • (1 : Matrix n n ℂ)).IsHermitian) (i : Fin (Fintype.card n)) :
    hHc.eigenvalues₀ i = hH.eigenvalues₀ i - c := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hH
  let hTc := isSymmetric_toEuclideanLin_iff.mpr hHc
  let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℂ) (ι := n))
  have heq : hTc.eigenvalues finrank_euclideanSpace = fun j ↦ hH.eigenvalues₀ j - c := by
    apply hTc.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace b
    · intro a b' hab
      exact sub_le_sub_right (hT.eigenvalues_antitone finrank_euclideanSpace hab) c
    · intro j
      have hj := hT.apply_eigenvectorBasis finrank_euclideanSpace j
      apply WithLp.ofLp_injective 2
      have hvec : (H - (c : ℂ) • (1 : Matrix n n ℂ)) *ᵥ (b j).ofLp =
          ((hH.eigenvalues₀ j - c : ℝ) : ℂ) • (b j).ofLp := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        have hj' : H *ᵥ (b j).ofLp = ((hH.eigenvalues₀ j : ℝ) : ℂ) • (b j).ofLp :=
          congrArg WithLp.ofLp hj
        rw [hj']
        push_cast
        rw [sub_smul]
      exact hvec
  exact congrFun heq i

/-- Scaling a Hermitian matrix by a nonnegative real number scales every sorted eigenvalue by
`r`. -/
theorem eigenvalues₀_smul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {r : ℝ} (hr : 0 ≤ r)
    (hHr : ((r : ℂ) • H).IsHermitian) (i : Fin (Fintype.card n)) :
    hHr.eigenvalues₀ i = r * hH.eigenvalues₀ i := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hH
  let hTr := isSymmetric_toEuclideanLin_iff.mpr hHr
  let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℂ) (ι := n))
  have heq : hTr.eigenvalues finrank_euclideanSpace = fun j ↦ r * hH.eigenvalues₀ j := by
    apply hTr.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace b
    · intro a b' hab
      exact mul_le_mul_of_nonneg_left (hT.eigenvalues_antitone finrank_euclideanSpace hab) hr
    · intro j
      have hj := hT.apply_eigenvectorBasis finrank_euclideanSpace j
      apply WithLp.ofLp_injective 2
      have hvec : ((r : ℂ) • H) *ᵥ (b j).ofLp =
          ((r * hH.eigenvalues₀ j : ℝ) : ℂ) • (b j).ofLp := by
        rw [Matrix.smul_mulVec]
        have hj' : H *ᵥ (b j).ofLp = ((hH.eigenvalues₀ j : ℝ) : ℂ) • (b j).ofLp :=
          congrArg WithLp.ofLp hj
        rw [hj', smul_smul]
        push_cast
        rfl
      exact hvec
  exact congrFun heq i

/-- Decomposition $e^{i\theta} A + e^{-i\theta} A^* = 2(\cos\theta\,\mathrm{Re}(A) -
\sin\theta\,\mathrm{Im}(A))$. -/
theorem exp_smul_add_conjTranspose_eq_two_smul {n : Type*} (A : Matrix n n ℂ) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) • A +
      Complex.exp (-(Complex.I * (θ : ℂ))) • Aᴴ =
      (2 : ℂ) • ((Real.cos θ : ℂ) • realPartMatrix A -
        (Real.sin θ : ℂ) • imagPartMatrix A) := by
  have hcos : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * (Real.cos θ : ℂ) := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hsin : Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [realPartMatrix_def, imagPartMatrix_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    linear_combination (hcos + hsin) / 2
  have hm : Complex.exp (-(Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    linear_combination (hcos - hsin) / 2
  rw [hp, hm]
  field_simp [Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The rotated Hermitian combination $\cos\theta\,\mathrm{Re}(A) - \sin\theta\,\mathrm{Im}(A)$
is Hermitian. -/
theorem isHermitian_cos_sub_sin {n : Type*} (A : Matrix n n ℂ) (θ : ℝ) :
    ((Real.cos θ : ℂ) • realPartMatrix A - (Real.sin θ : ℂ) • imagPartMatrix A).IsHermitian := by
  rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
    (isHermitian_realPartMatrix A).eq, (isHermitian_imagPartMatrix A).eq]
  simp only [Complex.star_def, Complex.conj_ofReal]

/-- Cartesian decomposition $A = \mathrm{Re}(A) + i\,\mathrm{Im}(A)$. -/
theorem matrix_eq_realPart_add_I_imagPart {n : Type*} (A : Matrix n n ℂ) :
    A = realPartMatrix A + Complex.I • imagPartMatrix A := by
  rw [realPartMatrix_def, imagPartMatrix_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [Complex.I_ne_zero]
  ring

/-- The real part of $e^{i\theta} A$ equals $\cos\theta\,\mathrm{Re}(A) -
\sin\theta\,\mathrm{Im}(A)$. -/
theorem realPartMatrix_exp_smul {n : Type*} (A : Matrix n n ℂ) (θ : ℝ) :
    realPartMatrix (Complex.exp (Complex.I * (θ : ℂ)) • A) =
      (Real.cos θ : ℂ) • realPartMatrix A - (Real.sin θ : ℂ) • imagPartMatrix A := by
  have hexp : star (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
  rw [realPartMatrix_def, conjTranspose_smul, hexp, exp_smul_add_conjTranspose_eq_two_smul,
    smul_smul]
  norm_num

private lemma exp_smul_add_conjTranspose_sub_smul_one {n : Type*} [DecidableEq n]
    (A : Matrix n n ℂ) (α : ℂ) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) • (A - α • (1 : Matrix n n ℂ)) +
      Complex.exp (-(Complex.I * (θ : ℂ))) • (A - α • (1 : Matrix n n ℂ))ᴴ =
      (Complex.exp (Complex.I * (θ : ℂ)) • A +
        Complex.exp (-(Complex.I * (θ : ℂ))) • Aᴴ) -
        (((Complex.exp (Complex.I * (θ : ℂ)) * α +
          Complex.exp (-(Complex.I * (θ : ℂ))) * star α).re : ℝ) : ℂ) •
          (1 : Matrix n n ℂ) := by
  have hreal : Complex.exp (Complex.I * (θ : ℂ)) * α +
      Complex.exp (-(Complex.I * (θ : ℂ))) * star α =
      (((Complex.exp (Complex.I * (θ : ℂ)) * α +
        Complex.exp (-(Complex.I * (θ : ℂ))) * star α).re : ℝ) : ℂ) := by
    have hconj : Complex.exp (-(Complex.I * (θ : ℂ))) * star α =
        star (Complex.exp (Complex.I * (θ : ℂ)) * α) := by
      have hexp : Complex.exp (-(Complex.I * (θ : ℂ))) =
          star (Complex.exp (Complex.I * (θ : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
      rw [hexp, star_mul, mul_comm]
    rw [hconj, RCLike.star_def]
    apply Complex.ext <;> simp
    ring
  rw [← hreal, conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Translation invariance of `liSzeSet`:
$\alpha \in \mathrm{LiSze}_k(A) \iff 0 \in \mathrm{LiSze}_k(A - \alpha I)$. -/
theorem mem_liSzeSet_iff_zero_mem_sub {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    {hk : k - 1 < Fintype.card n} (A : Matrix n n ℂ) (α : ℂ) :
    α ∈ liSzeSet k hk A ↔ (0 : ℂ) ∈ liSzeSet k hk (A - α • (1 : Matrix n n ℂ)) := by
  simp only [mem_liSzeSet_iff, mul_zero, star_zero, add_zero, Complex.zero_re]
  refine forall_congr' fun θ ↦ ?_
  have h1 := isHermitian_exp_smul_add_conjTranspose A θ
  have h2 := isHermitian_exp_smul_add_conjTranspose (A - α • (1 : Matrix n n ℂ)) θ
  have hsub : (Complex.exp (Complex.I * (θ : ℂ)) • A +
      Complex.exp (-(Complex.I * (θ : ℂ))) • Aᴴ -
      (((Complex.exp (Complex.I * (θ : ℂ)) * α +
        Complex.exp (-(Complex.I * (θ : ℂ))) * star α).re : ℝ) : ℂ) •
        (1 : Matrix n n ℂ)).IsHermitian := by
    rw [← exp_smul_add_conjTranspose_sub_smul_one]
    exact h2
  have heig : h2.eigenvalues₀ ⟨k - 1, hk⟩ =
      h1.eigenvalues₀ ⟨k - 1, hk⟩ -
        (Complex.exp (Complex.I * (θ : ℂ)) * α +
          Complex.exp (-(Complex.I * (θ : ℂ))) * star α).re := by
    have hcongr : h2.eigenvalues₀ ⟨k - 1, hk⟩ = hsub.eigenvalues₀ ⟨k - 1, hk⟩ := by
      congr 1
      exact exp_smul_add_conjTranspose_sub_smul_one A α θ
    rw [hcongr, eigenvalues₀_sub_real_smul_one h1]
  rw [heig, sub_nonneg]

private lemma exp_smul_rotHerm_eq {n : Type*} (A : Matrix n n ℂ) (θ₀ θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) • (Complex.exp (Complex.I * (θ₀ : ℂ)) • A) +
      Complex.exp (-(Complex.I * (θ : ℂ))) • (Complex.exp (Complex.I * (θ₀ : ℂ)) • A)ᴴ =
      Complex.exp (Complex.I * ((θ + θ₀ : ℝ) : ℂ)) • A +
        Complex.exp (-(Complex.I * ((θ + θ₀ : ℝ) : ℂ))) • Aᴴ := by
  have hstar : star (Complex.exp (Complex.I * (θ₀ : ℂ))) =
      Complex.exp (-(Complex.I * (θ₀ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
  rw [conjTranspose_smul, hstar, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
  have h1 : Complex.I * (θ : ℂ) + Complex.I * (θ₀ : ℂ) =
      Complex.I * ((θ + θ₀ : ℝ) : ℂ) := by push_cast; ring
  have h2 : -(Complex.I * (θ : ℂ)) + -(Complex.I * (θ₀ : ℂ)) =
      -(Complex.I * ((θ + θ₀ : ℝ) : ℂ)) := by push_cast; ring
  rw [h1, h2]

/-- Rotation invariance of `liSzeSet` at `0`:
$0 \in \mathrm{LiSze}_k(e^{i\theta_0} A) \iff 0 \in \mathrm{LiSze}_k(A)$. -/
theorem zero_mem_liSzeSet_smul_exp_iff {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    {hk : k - 1 < Fintype.card n} (A : Matrix n n ℂ) (θ₀ : ℝ) :
    (0 : ℂ) ∈ liSzeSet k hk (Complex.exp (Complex.I * (θ₀ : ℂ)) • A) ↔
      (0 : ℂ) ∈ liSzeSet k hk A := by
  simp only [mem_liSzeSet_iff, mul_zero, star_zero, add_zero, Complex.zero_re]
  constructor
  · intro h θ
    have h0 := h (θ - θ₀)
    have hcongr : (isHermitian_exp_smul_add_conjTranspose
        (Complex.exp (Complex.I * (θ₀ : ℂ)) • A) (θ - θ₀)).eigenvalues₀ ⟨k - 1, hk⟩ =
        (isHermitian_exp_smul_add_conjTranspose A θ).eigenvalues₀ ⟨k - 1, hk⟩ := by
      congr 1
      rw [exp_smul_rotHerm_eq]
      simp [sub_add_cancel]
    rwa [← hcongr]
  · intro h θ
    have h0 := h (θ + θ₀)
    have hcongr : (isHermitian_exp_smul_add_conjTranspose
        (Complex.exp (Complex.I * (θ₀ : ℂ)) • A) θ).eigenvalues₀ ⟨k - 1, hk⟩ =
        (isHermitian_exp_smul_add_conjTranspose A (θ + θ₀)).eigenvalues₀ ⟨k - 1, hk⟩ := by
      congr 1
      exact exp_smul_rotHerm_eq A θ₀ θ
    rwa [hcongr]

/-- Adjoint invariance of `liSzeSet` at `0`:
$0 \in \mathrm{LiSze}_k(A) \implies 0 \in \mathrm{LiSze}_k(A^*)$. -/
theorem zero_mem_liSzeSet_conjTranspose {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    {hk : k - 1 < Fintype.card n} {A : Matrix n n ℂ} (h0 : (0 : ℂ) ∈ liSzeSet k hk A) :
    (0 : ℂ) ∈ liSzeSet k hk Aᴴ := by
  simp only [mem_liSzeSet_iff, mul_zero, star_zero, add_zero, Complex.zero_re] at h0 ⊢
  intro θ
  have hcongr : (isHermitian_exp_smul_add_conjTranspose Aᴴ θ).eigenvalues₀ ⟨k - 1, hk⟩ =
      (isHermitian_exp_smul_add_conjTranspose A (-θ)).eigenvalues₀ ⟨k - 1, hk⟩ := by
    congr 1
    simp only [conjTranspose_conjTranspose, Complex.ofReal_neg, mul_neg, neg_neg]
    rw [add_comm]
  rw [hcongr]
  exact h0 (-θ)

/-- Every nonzero real pair `(a, b)` defines a unit complex exponential $e^{i\theta} = (a + ib) /
\sqrt{a^2 + b^2}$. -/
theorem exists_exp_I_eq_unit (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    ∃ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) =
      ⟨a / Real.sqrt (a ^ 2 + b ^ 2), b / Real.sqrt (a ^ 2 + b ^ 2)⟩ := by
  have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
  have hsq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  let u : ℂ := ⟨a / Real.sqrt (a ^ 2 + b ^ 2), b / Real.sqrt (a ^ 2 + b ^ 2)⟩
  have hns : Complex.normSq u = 1 := by
    rw [Complex.normSq_apply]
    dsimp [u]
    have hsne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsne]
    linear_combination -hsq
  have hun : ‖u‖ = 1 := by
    have hsq1 : ‖u‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hns]
    nlinarith [norm_nonneg u]
  refine ⟨u.arg, ?_⟩
  have hmul := Complex.norm_mul_exp_arg_mul_I u
  rw [hun, Complex.ofReal_one, one_mul, mul_comm (u.arg : ℂ) Complex.I] at hmul
  exact hmul

/-! ### Rank-1 Base Case (`k = 1`) via Hahn–Banach Separation -/

/-- For `k = 1`, `liSzeSet 1 hk A ⊆ higherRankNumericalRange 1 A`. -/
theorem mem_higherRankNumericalRange_one_of_mem_liSzeSet {n : Type*} [Fintype n] [DecidableEq n]
    (hk : 0 < Fintype.card n) {A : Matrix n n ℂ} {α : ℂ}
    (hα : α ∈ liSzeSet 1 (by simpa using hk) A) :
    α ∈ higherRankNumericalRange 1 A := by
  rw [higherRankNumericalRange_one_eq_numericalRange]
  by_contra hnot
  obtain ⟨f, u, hfu, huα⟩ := geometric_hahn_banach_closed_point A.convex_numericalRange
    A.isCompact_numericalRange.isClosed hnot
  have hne : Nonempty n := Fintype.card_pos_iff.mp hk
  obtain ⟨w₀, hw₀⟩ := (Matrix.numericalRange_nonempty_iff (A := A)).mpr hne
  have hne_f : f w₀ ≠ f α := ne_of_lt ((hfu w₀ hw₀).trans huα)
  let a : ℝ := f 1
  let b : ℝ := f Complex.I
  have hf_eq : ∀ z : ℂ, f z = a * z.re + b * z.im := by
    intro z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, smul_eq_mul, a, b, mul_comm]
  have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h0
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    apply hne_f
    rw [hf_eq w₀, hf_eq α, ha0, hb0]
    ring
  let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hab_ne))
  have hab_neg : a ^ 2 + (-b) ^ 2 ≠ 0 := by simpa using hab_ne
  obtain ⟨θ, hθ⟩ := exists_exp_I_eq_unit a (-b) hab_neg
  have hθ' : Complex.exp (Complex.I * (θ : ℂ)) = ⟨a / r, -b / r⟩ := by
    simpa [r, neg_div] using hθ
  have hre_form : ∀ z : ℂ,
      (Complex.exp (Complex.I * (θ : ℂ)) * z +
        Complex.exp (-(Complex.I * (θ : ℂ))) * star z).re = (2 / r) * f z := by
    intro z
    have hconj : Complex.exp (-(Complex.I * (θ : ℂ))) * star z =
        star (Complex.exp (Complex.I * (θ : ℂ)) * z) := by
      have hexp : Complex.exp (-(Complex.I * (θ : ℂ))) =
          star (Complex.exp (Complex.I * (θ : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
      rw [hexp, star_mul, mul_comm]
    rw [hconj, Complex.add_re, Complex.star_def, Complex.conj_re, hθ', Complex.mul_re, hf_eq z]
    simp only [neg_div]
    ring
  let Hθ := Complex.exp (Complex.I * (θ : ℂ)) • A + Complex.exp (-(Complex.I * (θ : ℂ))) • Aᴴ
  have hHθ : Hθ.IsHermitian := isHermitian_exp_smul_add_conjTranspose A θ
  let hT := isSymmetric_toEuclideanLin_iff.mpr hHθ
  let i₀ : Fin (Fintype.card n) := ⟨0, hk⟩
  let v₀ : EuclideanSpace ℂ n := hT.eigenvectorBasis finrank_euclideanSpace i₀
  have hv₀_norm : ‖v₀‖ = 1 := (hT.eigenvectorBasis finrank_euclideanSpace).norm_eq_one i₀
  let z₀ : ℂ := ⟪v₀, A.toEuclideanLin v₀⟫_ℂ
  have hz₀_mem : z₀ ∈ A.numericalRange := (Matrix.mem_numericalRange_iff).mpr ⟨v₀, hv₀_norm, rfl⟩
  have hz₀_eig : (Complex.exp (Complex.I * (θ : ℂ)) * z₀ +
      Complex.exp (-(Complex.I * (θ : ℂ))) * star z₀).re = hHθ.eigenvalues₀ i₀ := by
    have hv₀_eig := hT.apply_eigenvectorBasis finrank_euclideanSpace i₀
    have hinner_H : ⟪v₀, Hθ.toEuclideanLin v₀⟫_ℂ = (hHθ.eigenvalues₀ i₀ : ℂ) := by
      rw [hv₀_eig, inner_smul_right]
      have hvv : ⟪v₀, v₀⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hv₀_norm, RCLike.ofReal_one, one_pow]
      rw [hvv, mul_one]
      rfl
    have hinner_split : ⟪v₀, Hθ.toEuclideanLin v₀⟫_ℂ =
        Complex.exp (Complex.I * (θ : ℂ)) * z₀ +
          Complex.exp (-(Complex.I * (θ : ℂ))) * star z₀ := by
      simp only [Hθ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
        inner_smul_right, z₀]
      have hAstar : ⟪v₀, Aᴴ.toEuclideanLin v₀⟫_ℂ = star ⟪v₀, A.toEuclideanLin v₀⟫_ℂ := by
        rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, RCLike.star_def,
          inner_conj_symm]
      rw [hAstar]
    have hre := congrArg Complex.re (hinner_split.symm.trans hinner_H)
    simpa using hre
  have hlt : hHθ.eigenvalues₀ i₀ <
      (Complex.exp (Complex.I * (θ : ℂ)) * α +
        Complex.exp (-(Complex.I * (θ : ℂ))) * star α).re := by
    rw [← hz₀_eig, hre_form z₀, hre_form α]
    exact mul_lt_mul_of_pos_left ((hfu z₀ hz₀_mem).trans huα) (by positivity)
  have hle := (mem_liSzeSet_iff).mp hα θ
  exact absurd hle (not_le_of_gt hlt)

end Papers.arxiv_2410_03744
