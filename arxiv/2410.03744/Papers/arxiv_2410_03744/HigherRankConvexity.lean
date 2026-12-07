module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v3),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.OpenProblems

import Papers.arxiv_2410_03744.HigherRankRiccati
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Convexity of the Higher-Rank Numerical Range

Proof of Theorem 1.3 (Woerdeman's theorem on convexity of the rank-$k$ numerical range
$\Lambda_k(A)$) for every $k \in \mathbb{N}$ and $A \in M_n(\mathbb{C})$.

## Main declarations

- `Papers.arxiv_2410_03744.higherRankNumericalRange_zero`: $\Lambda_0(A) = \mathbb{C}$.
- `Papers.arxiv_2410_03744.higherRankNumericalRange_smul_add_smul_one`: affine invariance
  $\alpha \in \Lambda_k(A) \iff a\alpha + b \in \Lambda_k(aA + bI)$ for $a \ne 0$.
- `Papers.arxiv_2410_03744.convex_higherRankNumericalRange`: $\Lambda_k(A)$ is convex over
  $\mathbb{R}$.

## Source correspondence

- `covalnumrange3rev.tex` §5 (`arXiv:2410.03744v3`, L2103–2105): convexity of $\Lambda_k(A)$
  via affine reduction to $0, 1 \in \Lambda_k(A)$, CARE solver (`exists_care_solution`), and
  compactness of the Stiefel manifold $\{W : W^* W = I_k\}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix
open scoped ComplexOrder

/-- For `k = 0`, `higherRankNumericalRange 0 A = Set.univ`. -/
theorem higherRankNumericalRange_zero {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    higherRankNumericalRange 0 A = Set.univ := by
  ext α
  simp only [mem_higherRankNumericalRange_iff, Set.mem_univ, iff_true]
  refine ⟨0, ?_, ?_⟩ <;> ext i <;> exact Fin.elim0 i

/-- Affine invariance of `higherRankNumericalRange`: for `a ≠ 0`,
$\alpha \in \Lambda_k(A) \iff a\alpha + b \in \Lambda_k(aA + bI)$. -/
theorem higherRankNumericalRange_smul_add_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℕ) (A : Matrix n n ℂ) {a : ℂ} (ha : a ≠ 0) (b α : ℂ) :
    α ∈ higherRankNumericalRange k A ↔
      a * α + b ∈ higherRankNumericalRange k (a • A + b • (1 : Matrix n n ℂ)) := by
  simp only [mem_higherRankNumericalRange_iff]
  constructor
  · rintro ⟨V, hV1, hVA⟩
    refine ⟨V, hV1, ?_⟩
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hVA, hV1, smul_smul, add_smul]
  · rintro ⟨V, hV1, hVAB⟩
    refine ⟨V, hV1, ?_⟩
    have h1 : a • (Vᴴ * A * V) + b • (1 : Matrix (Fin k) (Fin k) ℂ) =
        a • (α • (1 : Matrix (Fin k) (Fin k) ℂ)) + b • (1 : Matrix (Fin k) (Fin k) ℂ) := by
      have h0 := hVAB
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hV1] at h0
      simpa [smul_smul, add_smul] using h0
    have h2 : a • (Vᴴ * A * V) = a • (α • (1 : Matrix (Fin k) (Fin k) ℂ)) :=
      add_right_cancel h1
    have h3 := congrArg (a⁻¹ • ·) h2
    simp only [smul_smul, ← mul_assoc, inv_mul_cancel₀ ha, one_mul, one_smul] at h3
    exact h3

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hf' : ∀ j ∈ s, Continuous (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih hf')

private lemma eq_zero_of_star_dotProduct_self_eq_zero {m : Type*} [Fintype m] {x : m → ℂ}
    (hx : star x ⬝ᵥ x = 0) : x = 0 := by
  have hr : (star x ⬝ᵥ x).re = 0 := by rw [hx, Complex.zero_re]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re] at hr
  have hzero : ∀ i ∈ (Finset.univ : Finset m), ‖x i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖x i‖).mp hr
  ext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i)))

private lemma fromCols_mulVec_eq {n p q : Type*} [Fintype p] [Fintype q]
    (U : Matrix n p ℂ) (V : Matrix n q ℂ) (z : p ⊕ q → ℂ) :
    Matrix.fromCols U V *ᵥ z = U *ᵥ (z ∘ Sum.inl) + V *ᵥ (z ∘ Sum.inr) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma invSqrt_posDef_spec {k : ℕ} {G : Matrix (Fin k) (Fin k) ℂ} (hG : G.PosDef) :
    ∃ R : Matrix (Fin k) (Fin k) ℂ, R.IsHermitian ∧ R * G * R = 1 := by
  let U : Matrix (Fin k) (Fin k) ℂ :=
    (hG.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
  let d : Fin k → ℝ := hG.isHermitian.eigenvalues
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin k) ℂ := hG.isHermitian.eigenvectorUnitary.2
  have hUU' : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU'U : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hspec : G = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
    have hs := hG.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, d, star_eq_conjTranspose, Function.comp_def] using hs
  let rinv : Fin k → ℂ := fun i ↦ ((Real.sqrt (d i))⁻¹ : ℂ)
  let R : Matrix (Fin k) (Fin k) ℂ := U * Matrix.diagonal rinv * Uᴴ
  refine ⟨R, ?_, ?_⟩
  · rw [IsHermitian]
    have hr_herm : (Matrix.diagonal rinv)ᴴ = Matrix.diagonal rinv := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [rinv, conjTranspose_apply]
      · simp [conjTranspose_apply, hij, Ne.symm hij]
    simp only [R, conjTranspose_mul, conjTranspose_conjTranspose, hr_herm, Matrix.mul_assoc]
  · have hprod : (Matrix.diagonal rinv * Matrix.diagonal (fun i ↦ (d i : ℂ))) *
        Matrix.diagonal rinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      have hdiag : (fun i : Fin k ↦ rinv i * (d i : ℂ) * rinv i) = fun _ ↦ (1 : ℂ) := by
        ext i
        have hpos : 0 < d i := hG.eigenvalues_pos i
        have hsq : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt hpos.le
        have hne : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hreal : (Real.sqrt (d i))⁻¹ * d i * (Real.sqrt (d i))⁻¹ = 1 := by
          nth_rw 2 [← hsq]
          field_simp [hne]
        have hc : rinv i * (d i : ℂ) * rinv i =
            (((Real.sqrt (d i))⁻¹ * d i * (Real.sqrt (d i))⁻¹ : ℝ) : ℂ) := by
          dsimp [rinv]; push_cast; rfl
        rw [hc, hreal, Complex.ofReal_one]
      rw [hdiag, Matrix.diagonal_one]
    calc
      R * G * R = U * (Matrix.diagonal rinv * (Uᴴ * U) *
          Matrix.diagonal (fun i ↦ (d i : ℂ)) * (Uᴴ * U) * Matrix.diagonal rinv) * Uᴴ := by
        conv_lhs => rw [hspec]
        simp only [R, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal rinv * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
          Matrix.diagonal rinv) * Uᴴ := by
        rw [hU'U, Matrix.mul_one, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by rw [hprod]
      _ = 1 := by rw [Matrix.mul_one, hUU']

private lemma mem_higherRankNumericalRange_of_zero_one_mem {n : Type*} [Fintype n]
    {k : ℕ} {A : Matrix n n ℂ}
    (h0 : (0 : ℂ) ∈ higherRankNumericalRange k A)
    (h1 : (1 : ℂ) ∈ higherRankNumericalRange k A)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (t : ℂ) ∈ higherRankNumericalRange k A := by
  classical
  obtain ⟨U, hU1, hUA⟩ := (mem_higherRankNumericalRange_iff).mp h0
  obtain ⟨V, hV1, hVA⟩ := (mem_higherRankNumericalRange_iff).mp h1
  rw [zero_smul] at hUA
  rw [one_smul] at hVA
  let T₀ : Matrix n (Fin k ⊕ Fin k) ℂ := Matrix.fromCols U V
  have hT₀_inj : Function.Injective T₀.mulVec := by
    rw [Function.Injective]
    intro z₁ z₂ hzeq
    let z := z₁ - z₂
    have hz : T₀ *ᵥ z = 0 := by rw [Matrix.mulVec_sub, hzeq, sub_self]
    rw [fromCols_mulVec_eq] at hz
    let x := z ∘ Sum.inl
    let y := z ∘ Sum.inr
    have hxy : U *ᵥ x = -(V *ᵥ y) := eq_neg_of_add_eq_zero_left hz
    have hleft : star (U *ᵥ x) ⬝ᵥ A *ᵥ (U *ᵥ x) = 0 := by
      calc
        star (U *ᵥ x) ⬝ᵥ A *ᵥ (U *ᵥ x) = (star x ᵥ* Uᴴ) ⬝ᵥ (A * U) *ᵥ x := by
          rw [Matrix.star_mulVec, Matrix.mulVec_mulVec]
        _ = star x ⬝ᵥ (Uᴴ * A * U) *ᵥ x := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hUA, Matrix.zero_mulVec, dotProduct_zero]
    have hright : star (U *ᵥ x) ⬝ᵥ A *ᵥ (U *ᵥ x) = star y ⬝ᵥ y := by
      rw [hxy, star_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      calc
        star (V *ᵥ y) ⬝ᵥ A *ᵥ (V *ᵥ y) = (star y ᵥ* Vᴴ) ⬝ᵥ (A * V) *ᵥ y := by
          rw [Matrix.star_mulVec, Matrix.mulVec_mulVec]
        _ = star y ⬝ᵥ (Vᴴ * A * V) *ᵥ y := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = star y ⬝ᵥ y := by rw [hVA, Matrix.one_mulVec]
    have hy0 : y = 0 := eq_zero_of_star_dotProduct_self_eq_zero (hright.symm.trans hleft)
    have hUx0 : U *ᵥ x = 0 := by rw [hxy, hy0, Matrix.mulVec_zero, neg_zero]
    have hx_dot : star x ⬝ᵥ x = 0 := by
      calc
        star x ⬝ᵥ x = star x ⬝ᵥ (Uᴴ * U) *ᵥ x := by rw [hU1, Matrix.one_mulVec]
        _ = (star x ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) := by rw [Matrix.star_mulVec]
        _ = 0 := by rw [hUx0, star_zero, zero_dotProduct]
    have hx0 : x = 0 := eq_zero_of_star_dotProduct_self_eq_zero hx_dot
    have hz0 : z = 0 := by
      ext (i | i)
      · exact congrFun hx0 i
      · exact congrFun hy0 i
    exact sub_eq_zero.mp hz0
  let G₀ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := T₀ᴴ * T₀
  have hG₀_pos : G₀.PosDef := Matrix.PosDef.conjTranspose_mul_self T₀ hT₀_inj
  have hG₀_det : IsUnit G₀.det := (Matrix.isUnit_iff_isUnit_det G₀).mp hG₀_pos.isUnit
  let B : Matrix n n ℂ := A - (t : ℂ) • (1 : Matrix n n ℂ)
  let N : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := T₀ᴴ * B * T₀
  let N₁₂ : Matrix (Fin k) (Fin k) ℂ := Uᴴ * B * V
  let N₂₁ : Matrix (Fin k) (Fin k) ℂ := Vᴴ * B * U
  have hN₁₁ : Uᴴ * B * U = -(t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUA, hU1, zero_sub, neg_smul]
  have hN₂₂ : Vᴴ * B * V = ((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    have hsub : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    calc
      Vᴴ * B * V = Vᴴ * A * V - (t : ℂ) • (Vᴴ * V) := by
        simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one]
      _ = (1 : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) -
          (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by rw [hVA, hV1, one_smul]
      _ = ((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by rw [← sub_smul, hsub]
  have hN_blocks : N =
      Matrix.fromBlocks (-(t : ℂ) • 1) N₁₂ N₂₁ (((1 - t : ℝ) : ℂ) • 1) := by
    change T₀ᴴ * B * T₀ = _
    rw [Matrix.mul_assoc, show T₀ = Matrix.fromCols U V from rfl,
      Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.mul_fromCols,
      Matrix.fromRows_mul_fromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hN₁₁, hN₂₂]
  let H_tilde : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := (1 / 2 : ℂ) • (N + Nᴴ)
  let G_tilde : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := (1 / (2 * Complex.I) : ℂ) • (N - Nᴴ)
  have hN_split : N = H_tilde + Complex.I • G_tilde := by
    ext i j
    simp only [H_tilde, G_tilde, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [Complex.I_ne_zero]
    ring
  let R₀ : Matrix (Fin k) (Fin k) ℂ := (1 / 2 : ℂ) • (N₁₂ + N₂₁ᴴ)
  let S₀ : Matrix (Fin k) (Fin k) ℂ := (1 / (2 * Complex.I) : ℂ) • (N₁₂ - N₂₁ᴴ)
  have hNH_blocks : Nᴴ =
      Matrix.fromBlocks (-(t : ℂ) • 1) N₂₁ᴴ N₁₂ᴴ (((1 - t : ℝ) : ℂ) • 1) := by
    rw [hN_blocks, Matrix.fromBlocks_conjTranspose]
    have h11 : (-(t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ = -(t : ℂ) • 1 := by
      simp [conjTranspose_smul, conjTranspose_one]
    have h22 : (((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ = ((1 - t : ℝ) : ℂ) • 1 := by
      simp [conjTranspose_smul, conjTranspose_one]
    rw [h11, h22]
  have hH_blocks : H_tilde =
      Matrix.fromBlocks (-(t : ℂ) • 1) R₀ R₀ᴴ (((1 - t : ℝ) : ℂ) • 1) := by
    have hR₀H : R₀ᴴ = (1 / 2 : ℂ) • (N₂₁ + N₁₂ᴴ) := by
      simp only [R₀, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
      have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
      rw [hs, add_comm]
    have h11 : (1 / 2 : ℂ) • (-(t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + -(t : ℂ) • 1) =
        -(t : ℂ) • 1 := by
      rw [← two_smul ℂ (-(t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)), smul_smul]; norm_num
    have h22 : (1 / 2 : ℂ) • (((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) +
        ((1 - t : ℝ) : ℂ) • 1) = ((1 - t : ℝ) : ℂ) • 1 := by
      rw [← two_smul ℂ (((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)), smul_smul]; norm_num
    have hsum : N + Nᴴ = Matrix.fromBlocks (-(t : ℂ) • 1 + -(t : ℂ) • 1) (N₁₂ + N₂₁ᴴ)
        (N₂₁ + N₁₂ᴴ) (((1 - t : ℝ) : ℂ) • 1 + ((1 - t : ℝ) : ℂ) • 1) := by
      rw [← Matrix.fromBlocks_add, ← hN_blocks, ← hNH_blocks]
    dsimp only [H_tilde]
    rw [hsum, Matrix.fromBlocks_smul, h11, h22, hR₀H]
  have hG_blocks : G_tilde = Matrix.fromBlocks 0 S₀ S₀ᴴ 0 := by
    have hS₀H : S₀ᴴ = (1 / (2 * Complex.I) : ℂ) • (N₂₁ - N₁₂ᴴ) := by
      simp only [S₀, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      have hs : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I) : ℂ) := by
        simp [div_eq_mul_inv]
      rw [hs, neg_smul, ← smul_neg, neg_sub]
    dsimp only [G_tilde]
    rw [sub_eq_add_neg]
    nth_rw 1 [hN_blocks]
    rw [hNH_blocks, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
    simp only [add_neg_cancel, smul_zero, ← sub_eq_add_neg]
    rw [hS₀H]
  let J_off : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
    Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℂ) 1 1 0
  have hseq : ∀ m : ℕ, ∃ (ε : ℝ) (W : Matrix n (Fin k) ℂ),
      0 < ε ∧ ε < 1 / ((m : ℝ) + 1) ∧ Wᴴ * W = 1 ∧
      Wᴴ * B * W = -(Complex.I * (ε : ℂ)) •
        ((G₀⁻¹ * (T₀ᴴ * W))ᴴ * J_off * (G₀⁻¹ * (T₀ᴴ * W))) := by
    intro m
    have hinf : (Set.Ioo (0 : ℝ) (1 / ((m : ℝ) + 1))).Infinite :=
      Set.Ioo_infinite (by positivity)
    obtain ⟨ε, hε_mem, hε_not⟩ := hinf.exists_notMem_finset
      ((-S₀).charpoly.roots.map Complex.re |>.toFinset)
    let S : Matrix (Fin k) (Fin k) ℂ := S₀ + (ε : ℂ) • 1
    have hS_unit : IsUnit S := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro hdet
      have hroot : (ε : ℂ) ∈ (-S₀).charpoly.roots := by
        rw [Polynomial.mem_roots (Matrix.charpoly_monic (-S₀)).ne_zero, Polynomial.IsRoot,
          Matrix.eval_charpoly]
        have hsc : Matrix.scalar (Fin k) (ε : ℂ) = (ε : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
        rw [hsc, sub_neg_eq_add, add_comm, hdet]
      apply hε_not
      simp only [Multiset.mem_toFinset, Multiset.mem_map]
      exact ⟨(ε : ℂ), hroot, Complex.ofReal_re ε⟩
    obtain ⟨K, hW_H, hW_G⟩ := exists_care_solution ht R₀ S hS_unit
    let W₀ : Matrix (Fin k ⊕ Fin k) (Fin k) ℂ := Matrix.fromRows 1 K
    have hW₀_H : W₀ᴴ * H_tilde * W₀ = 0 := by simpa [H_tilde, hH_blocks, W₀] using hW_H
    have hG_pert : Matrix.fromBlocks 0 S Sᴴ 0 = G_tilde + (ε : ℂ) • J_off := by
      have hSH : Sᴴ = S₀ᴴ + (ε : ℂ) • 1 := by
        simp [S, conjTranspose_add, conjTranspose_smul, conjTranspose_one]
      rw [show S = S₀ + (ε : ℂ) • 1 from rfl, hSH, hG_blocks]
      dsimp only [J_off]
      rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
      simp
    have hW₀_G : W₀ᴴ * (G_tilde + (ε : ℂ) • J_off) * W₀ = 0 := by
      simpa [hG_pert, W₀] using hW_G
    have hW₀_inj : Function.Injective W₀.mulVec := by
      rw [Function.Injective]
      intro z₁ z₂ hzeq
      have hz : W₀ *ᵥ (z₁ - z₂) = 0 := by rw [Matrix.mulVec_sub, hzeq, sub_self]
      have htop : (1 : Matrix (Fin k) (Fin k) ℂ) *ᵥ (z₁ - z₂) = 0 := by
        ext i
        simpa [W₀, Matrix.fromRows_mulVec] using congrFun hz (Sum.inl i)
      rw [Matrix.one_mulVec] at htop
      exact sub_eq_zero.mp htop
    let Y : Matrix n (Fin k) ℂ := T₀ * W₀
    have hY_inj : Function.Injective Y.mulVec := by
      have hcomp : Y.mulVec = T₀.mulVec ∘ W₀.mulVec := by
        ext z i; simp [Y, Matrix.mulVec_mulVec]
      rw [hcomp]
      exact hT₀_inj.comp hW₀_inj
    let G_Y : Matrix (Fin k) (Fin k) ℂ := Yᴴ * Y
    obtain ⟨R_sq, hR_herm, hR_eq⟩ :=
      invSqrt_posDef_spec (Matrix.PosDef.conjTranspose_mul_self Y hY_inj)
    let W : Matrix n (Fin k) ℂ := Y * R_sq
    let W_tilde : Matrix (Fin k ⊕ Fin k) (Fin k) ℂ := W₀ * R_sq
    have hW_iso : Wᴴ * W = 1 := by
      calc
        Wᴴ * W = R_sqᴴ * (Yᴴ * Y) * R_sq := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = R_sq * G_Y * R_sq := by rw [hR_herm.eq]
        _ = 1 := hR_eq
    have hW_eq : W = T₀ * W_tilde := by simp only [W, Y, W_tilde, Matrix.mul_assoc]
    have hW_tilde_eq : W_tilde = G₀⁻¹ * (T₀ᴴ * W) := by
      calc
        W_tilde = (G₀⁻¹ * G₀) * W_tilde := by
          rw [Matrix.nonsing_inv_mul G₀ hG₀_det, Matrix.one_mul]
        _ = G₀⁻¹ * (T₀ᴴ * (T₀ * W_tilde)) := by simp only [G₀, Matrix.mul_assoc]
        _ = G₀⁻¹ * (T₀ᴴ * W) := by rw [hW_eq]
    have hWt_H : W_tildeᴴ * H_tilde * W_tilde = 0 := by
      calc
        W_tildeᴴ * H_tilde * W_tilde = R_sqᴴ * (W₀ᴴ * H_tilde * W₀) * R_sq := by
          simp only [W_tilde, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hW₀_H, Matrix.mul_zero, Matrix.zero_mul]
    have hWt_G : W_tildeᴴ * G_tilde * W_tilde = -(ε : ℂ) • (W_tildeᴴ * J_off * W_tilde) := by
      have h0 : W_tildeᴴ * (G_tilde + (ε : ℂ) • J_off) * W_tilde = 0 := by
        calc
          W_tildeᴴ * (G_tilde + (ε : ℂ) • J_off) * W_tilde =
              R_sqᴴ * (W₀ᴴ * (G_tilde + (ε : ℂ) • J_off) * W₀) * R_sq := by
            simp only [W_tilde, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 0 := by rw [hW₀_G, Matrix.mul_zero, Matrix.zero_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at h0
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h0
    have hWBW : Wᴴ * B * W = -(Complex.I * (ε : ℂ)) • (W_tildeᴴ * J_off * W_tilde) := by
      calc
        Wᴴ * B * W = W_tildeᴴ * (T₀ᴴ * B * T₀) * W_tilde := by
          rw [hW_eq, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = W_tildeᴴ * (H_tilde + Complex.I • G_tilde) * W_tilde := by rw [← hN_split]
        _ = W_tildeᴴ * H_tilde * W_tilde + Complex.I • (W_tildeᴴ * G_tilde * W_tilde) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = -(Complex.I * (ε : ℂ)) • (W_tildeᴴ * J_off * W_tilde) := by
          rw [hWt_H, zero_add, hWt_G, neg_smul, smul_neg, smul_smul, neg_smul]
    rw [hW_tilde_eq] at hWBW
    exact ⟨ε, W, hε_mem.1, hε_mem.2, hW_iso, hWBW⟩
  choose ε W hε_pos hε_lt hW_iso hWBW using hseq
  let Φ : Matrix n (Fin k) ℂ → (n × Fin k → ℂ) := fun M p ↦ M p.1 p.2
  let Ψ : (n × Fin k → ℂ) → Matrix n (Fin k) ℂ := fun f ↦ Matrix.of fun i j ↦ f (i, j)
  have hΨΦ : ∀ M : Matrix n (Fin k) ℂ, Ψ (Φ M) = M := fun M ↦ by ext i j; rfl
  let K_set : Set (n × Fin k → ℂ) := {w | (Ψ w)ᴴ * Ψ w = 1}
  have hK_closed : IsClosed K_set := by
    let g : (n × Fin k → ℂ) → (Fin k × Fin k → ℂ) := fun w p ↦ ((Ψ w)ᴴ * Ψ w) p.1 p.2
    have hg_cont : Continuous g := by
      refine continuous_pi fun p ↦ ?_
      simp only [g, Ψ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      exact continuous_finset_sum' Finset.univ fun i _ ↦
        (continuous_star.comp (continuous_apply (i, p.1))).mul (continuous_apply (i, p.2))
    let target : Fin k × Fin k → ℂ := fun p ↦ (1 : Matrix (Fin k) (Fin k) ℂ) p.1 p.2
    have hpre : K_set = g ⁻¹' {target} := by
      ext w
      simp only [K_set, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, g, target]
      constructor
      · intro h; ext p; simp [h]
      · intro h; ext a b; exact congrFun h (a, b)
    rw [hpre]
    exact isClosed_singleton.preimage hg_cont
  have hK_sub : K_set ⊆ Set.univ.pi fun _ : n × Fin k ↦ Metric.closedBall (0 : ℂ) 1 := by
    intro w hw p _
    simp only [K_set, Set.mem_ofPred_eq] at hw
    have hdiag : ((Ψ w)ᴴ * Ψ w) p.2 p.2 = 1 := by rw [hw]; simp
    have hsum : ∑ i : n, ‖w (i, p.2)‖ ^ 2 = 1 := by
      have hr := congrArg Complex.re hdiag
      simpa [Ψ, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re,
        Complex.one_re] using hr
    have hle : ‖w p‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖w (i, p.2)‖) (Finset.mem_univ p.1)
    have hnorm : ‖w p‖ ≤ 1 := by nlinarith [norm_nonneg (w p)]
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
  have hK_compact : IsCompact K_set :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1)
      hK_closed hK_sub
  obtain ⟨w_lim, hw_mem, φ, hφ_mono, hφ_lim⟩ :=
    hK_compact.tendsto_subseq (x := fun m ↦ Φ (W m)) fun m ↦ by
      simpa [K_set, hΨΦ] using hW_iso m
  have hε_tend : Filter.Tendsto (fun m ↦ ε (φ m)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · intro m; exact (hε_pos (φ m)).le
    · intro m
      refine (hε_lt (φ m)).le.trans ?_
      have hle : (m : ℝ) + 1 ≤ (φ m : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (StrictMono.id_le hφ_mono m)
      exact one_div_le_one_div_of_le (by positivity) hle
  let W_lim : Matrix n (Fin k) ℂ := Ψ w_lim
  have hW_lim_iso : W_limᴴ * W_lim = 1 := hw_mem
  have hW_lim_B : W_limᴴ * B * W_lim = 0 := by
    ext a b
    let lhsFn : (n × Fin k → ℂ) → ℂ := fun w ↦ ((Ψ w)ᴴ * B * Ψ w) a b
    have hlhs_cont : Continuous lhsFn := by
      simp only [lhsFn, Matrix.mul_apply, Matrix.conjTranspose_apply, Ψ, Matrix.of_apply]
      refine continuous_finset_sum' Finset.univ fun i _ ↦
        Continuous.mul ?_ (continuous_apply (i, b))
      refine continuous_finset_sum' Finset.univ fun r _ ↦ ?_
      exact (continuous_star.comp (continuous_apply (r, a))).mul continuous_const
    let Mfn : (n × Fin k → ℂ) → Matrix (Fin k ⊕ Fin k) (Fin k) ℂ :=
      fun w ↦ G₀⁻¹ * (T₀ᴴ * Ψ w)
    have hM_cont : ∀ (r : Fin k ⊕ Fin k) (c : Fin k), Continuous fun w ↦ Mfn w r c := by
      intro r c
      simp only [Mfn, Matrix.mul_apply, Ψ, Matrix.of_apply]
      refine continuous_finset_sum' Finset.univ fun s _ ↦ Continuous.mul continuous_const ?_
      refine continuous_finset_sum' Finset.univ fun i _ ↦ Continuous.mul continuous_const ?_
      exact continuous_apply (i, c)
    let rhsQuad : (n × Fin k → ℂ) → ℂ := fun w ↦ ((Mfn w)ᴴ * J_off * Mfn w) a b
    have hrhs_cont : Continuous rhsQuad := by
      simp only [rhsQuad, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine continuous_finset_sum' Finset.univ fun r _ ↦ Continuous.mul ?_ (hM_cont r b)
      refine continuous_finset_sum' Finset.univ fun s _ ↦ ?_
      exact (continuous_star.comp (hM_cont s a)).mul continuous_const
    have ht1 : Filter.Tendsto (fun m ↦ lhsFn (Φ (W (φ m)))) Filter.atTop (nhds (lhsFn w_lim)) :=
      hlhs_cont.continuousAt.tendsto.comp hφ_lim
    have ht2 : Filter.Tendsto (fun m ↦ -(Complex.I * (ε (φ m) : ℂ)) * rhsQuad (Φ (W (φ m))))
        Filter.atTop (nhds 0) := by
      have hc : Filter.Tendsto (fun m ↦ -(Complex.I * (ε (φ m) : ℂ))) Filter.atTop (nhds 0) := by
        simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp hε_tend).const_mul
          Complex.I).neg
      have hq : Filter.Tendsto (fun m ↦ rhsQuad (Φ (W (φ m)))) Filter.atTop
          (nhds (rhsQuad w_lim)) := hrhs_cont.continuousAt.tendsto.comp hφ_lim
      simpa using hc.mul hq
    have heq_seq : ∀ m : ℕ, lhsFn (Φ (W (φ m))) =
        -(Complex.I * (ε (φ m) : ℂ)) * rhsQuad (Φ (W (φ m))) := by
      intro m
      have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ ↦ M a b) (hWBW (φ m))
      simpa [lhsFn, rhsQuad, Mfn, hΨΦ] using h
    have ht2' : Filter.Tendsto (fun m ↦ lhsFn (Φ (W (φ m)))) Filter.atTop (nhds 0) := by
      simpa only [← heq_seq] using ht2
    exact tendsto_nhds_unique ht1 ht2'
  refine (mem_higherRankNumericalRange_iff).mpr ⟨W_lim, hW_lim_iso, ?_⟩
  have h1 : W_limᴴ * (A - (t : ℂ) • (1 : Matrix n n ℂ)) * W_lim = 0 := hW_lim_B
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hW_lim_iso] at h1
  exact sub_eq_zero.mp h1

/-- Woerdeman's theorem: `higherRankNumericalRange k A` is convex over `ℝ` for every `k : ℕ` and
`A : Matrix n n ℂ`. -/
theorem convex_higherRankNumericalRange {n : Type*} [Fintype n] (k : ℕ) (A : Matrix n n ℂ) :
    Convex ℝ (higherRankNumericalRange k A) := by
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [higherRankNumericalRange_zero]
    exact convex_univ
  intro x hx y hy a b ha hb hab
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_add] at hab; subst hab; simpa using hy
  by_cases hb0 : b = 0
  · subst hb0; rw [add_zero] at hab; subst hab; simpa using hx
  by_cases hxy : x = y
  · subst hxy
    rw [← add_smul, hab, one_smul]
    exact hx
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hb_lt : b < 1 := by linarith
  have hdiff : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  let c : ℂ := (y - x)⁻¹
  let d : ℂ := -((y - x)⁻¹ * x)
  have hc : c ≠ 0 := inv_ne_zero hdiff
  let B : Matrix n n ℂ := c • A + d • (1 : Matrix n n ℂ)
  have h0B : (0 : ℂ) ∈ higherRankNumericalRange k B := by
    have h0eq : c * x + d = 0 := by simp [c, d]
    rw [← h0eq]
    exact (higherRankNumericalRange_smul_add_smul_one k A hc d x).mp hx
  have h1B : (1 : ℂ) ∈ higherRankNumericalRange k B := by
    have h1eq : c * y + d = 1 := by
      simp only [c, d]
      calc
        (y - x)⁻¹ * y + -((y - x)⁻¹ * x) = (y - x)⁻¹ * (y - x) := by ring
        _ = 1 := inv_mul_cancel₀ hdiff
    rw [← h1eq]
    exact (higherRankNumericalRange_smul_add_smul_one k A hc d y).mp hy
  have hcombB : (b : ℂ) ∈ higherRankNumericalRange k B :=
    mem_higherRankNumericalRange_of_zero_one_mem h0B h1B ⟨hb_pos, hb_lt⟩
  have hcomb_eq : c * (a • x + b • y) + d = (b : ℂ) := by
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    simp only [Complex.real_smul, ha_eq, c, d]
    push_cast
    calc
      (y - x)⁻¹ * ((1 - (b : ℂ)) * x + (b : ℂ) * y) + -((y - x)⁻¹ * x)
          = (b : ℂ) * ((y - x)⁻¹ * (y - x)) := by ring
      _ = (b : ℂ) := by rw [inv_mul_cancel₀ hdiff, mul_one]
  rw [← hcomb_eq] at hcombB
  exact (higherRankNumericalRange_smul_add_smul_one k A hc d (a • x + b • y)).mpr hcombB

end Papers.arxiv_2410_03744
