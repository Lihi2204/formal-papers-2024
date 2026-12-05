module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kexiang Cao, Fangyang Zheng, "Streets-Tian
   Conjecture on Lie algebras with codimension $2$ abelian ideals", arXiv:2410.04791 (v1),
   https://arxiv.org/abs/2410.04791. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04791.AdaptedFrames
public import Papers.arxiv_2410_04791.HermitianSymplecticSystem

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Elimination of the Non-Abelian Quotient Case

Proof that a finite-dimensional unimodular Lie algebra $L$ containing a codimension-$2$ abelian
ideal $\mathfrak{a}$ with $J\mathfrak{a} \neq \mathfrak{a}$ and non-abelian quotient
$L / \mathfrak{a}$ cannot admit a Hermitian-symplectic metric, formalizing the Case 1 proof
in Section 4 (lines 406–431) of Kexiang Cao and Fangyang Zheng,
*"Streets-Tian Conjecture on Lie algebras with codimension $2$ abelian ideals"*
(`arXiv:2410.04791v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_04791.not_isHermitianSymplecticMetric_of_nonabelian`: no Hermitian metric
  on $(L, J)$ can be Hermitian-symplectic when $L$ is unimodular, $J\mathfrak{a} \neq \mathfrak{a}$,
  and $L / \mathfrak{a}$ is non-abelian.

## Source correspondence

In `main.tex` (`arXiv:2410.04791v1`, Section 4, lines 406–431):
- Lines 408–412: vanishing of $Y_1$, Hermitian symmetry of $Y_2$, unimodularity relation
  $d' = 2\sigma - c$, and elimination of generic complex structures (`IsGenericJ`).
- Lines 413–425: elimination of degenerate complex structures (`IsDegenerateJ`).
- Lines 426–430: elimination of half-generic complex structures (`IsHalfGenericJ`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04791

noncomputable section

open scoped ComplexConjugate Matrix

section NonAbelianCaseElimination

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private lemma dotProduct_mulVec_eq_zero_of_skew {m : ℕ} {S : Matrix (Fin m) (Fin m) ℂ}
    (hS : Sᵀ = -S) (w : Fin m → ℂ) :
    dotProduct w (S *ᵥ w) = 0 := by
  have hskew : ∀ i j : Fin m, S j i = -S i j := fun i j ↦ by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hS i) j
  have hneg : dotProduct w (S *ᵥ w) = -dotProduct w (S *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hskew i j]; ring
  linear_combination (2 : ℂ)⁻¹ * hneg

private lemma eq_zero_of_skew_mulVec_star_eq_I_smul {m : ℕ} {S : Matrix (Fin m) (Fin m) ℂ}
    (hS : Sᵀ = -S) {v : Fin m → ℂ} (hv : S *ᵥ star v = Complex.I • v) :
    v = 0 := by
  have hdot := congrArg (dotProduct (star v)) hv
  rw [dotProduct_mulVec_eq_zero_of_skew hS (star v), dotProduct_smul, smul_eq_mul] at hdot
  have hnorm : dotProduct (star v) v = ∑ r : Fin m, ((‖v r‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_pow]
  rw [hnorm] at hdot
  have hsumC : ∑ r : Fin m, ((‖v r‖ ^ 2 : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hdot.symm).resolve_left Complex.I_ne_zero
  have hsumR : ∑ r : Fin m, ‖v r‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re hsumC
    simpa only [← Complex.ofReal_sum, Complex.ofReal_re, Complex.zero_re] using hre
  have hzero : ∀ r : Fin m, ‖v r‖ ^ 2 = 0 :=
    fun r ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ sq_nonneg _)).mp
      hsumR r (Finset.mem_univ r)
  ext r
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero r))

private lemma matrix_eq_zero_of_hermitian_comm_nilp {m : ℕ} {Y₀ Y₁ : Matrix (Fin m) (Fin m) ℂ}
    {q : ℂ} (hq : q ≠ 0) (hY₀_herm : Y₀ᴴ = Y₀) (hcomm : Y₀ * Y₁ - Y₁ * Y₀ = q • Y₀) :
    Y₀ = 0 := by
  have htr_zero : Matrix.trace (Y₀ * (Y₀ * Y₁ - Y₁ * Y₀)) = 0 := by
    have h1 : Y₀ * (Y₀ * Y₁ - Y₁ * Y₀) = (Y₀ * Y₀) * Y₁ - Y₀ * (Y₁ * Y₀) := by
      rw [Matrix.mul_sub, Matrix.mul_assoc]
    have h2 : Matrix.trace (Y₀ * (Y₁ * Y₀)) = Matrix.trace ((Y₀ * Y₀) * Y₁) := by
      calc
        Matrix.trace (Y₀ * (Y₁ * Y₀)) = Matrix.trace ((Y₁ * Y₀) * Y₀) :=
          Matrix.trace_mul_comm Y₀ (Y₁ * Y₀)
        _ = Matrix.trace (Y₁ * (Y₀ * Y₀)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace ((Y₀ * Y₀) * Y₁) := Matrix.trace_mul_comm Y₁ (Y₀ * Y₀)
    rw [h1, Matrix.trace_sub, h2, sub_self]
  have htr_q : Matrix.trace (Y₀ * (q • Y₀)) = q * Matrix.trace (Y₀ᴴ * Y₀) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hY₀_herm]
  rw [hcomm, htr_q] at htr_zero
  have htr_sq : Matrix.trace (Y₀ᴴ * Y₀) = 0 := (mul_eq_zero.mp htr_zero).resolve_left hq
  have hsumR : ∑ r : Fin m, ∑ s : Fin m, ‖Y₀ s r‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re htr_sq
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_mul', Complex.zero_re] at hre
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re] using hre
  have hrow : ∀ r : Fin m, ∑ s : Fin m, ‖Y₀ s r‖ ^ 2 = 0 :=
    fun r ↦ (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
      hsumR r (Finset.mem_univ r)
  ext s r
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (hrow r) s (Finset.mem_univ s)))

/-- **Non-abelian quotient vanishing (Section 4, Case 1)**: if $L$ is a finite-dimensional
unimodular real Lie algebra with integrable complex structure $J$, Hermitian metric $g$, and
codimension-$2$ abelian ideal $\mathfrak{a}$ such that $J\mathfrak{a} \neq \mathfrak{a}$ and
$L / \mathfrak{a}$ is non-abelian, then $g$ cannot be Hermitian-symplectic. -/
theorem not_isHermitianSymplecticMetric_of_nonabelian
    [FiniteDimensional ℝ L] [LieAlgebra.IsUnimodular ℝ L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hnonab : ¬IsLieAbelian (L ⧸ 𝔞)) :
    ¬IsHermitianSymplecticMetric J g := by
  intro hHS
  let n := Module.finrank ℂ (Module.End.eigenspace (J.baseChange ℂ) Complex.I)
  have hdim : 2 * n = Module.finrank ℝ L := finrank_oneZero_mul_two hJ.1
  have hn : 2 ≤ n := two_le_of_two_mul_eq_finrank hJ.1 hcodim hJ𝔞 hdim
  obtain ⟨e, x, y, a, b, c, c', d', σ, hadm, hbc, hσ, _, hxB⟩ :=
    exists_admissibleFrame_nonabelian hJ hg hcodim hJ𝔞 hnonab hdim hn
  obtain ⟨p, u, S, hS_skew, ⟨hL1_0, hL1_1⟩, hL2, _, hL4, hL5, _⟩ :=
    hadm.exists_skewBlock_of_isHermitianSymplectic hJ hg hcodim hJ𝔞 hHS
  have hδ'_ne : (paramDeltaPrime J g x y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (hadm.paramDeltaPrime_pos hJ.1 hg))
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  let q : ℂ := Complex.I * (σ : ℂ) / ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ))
  have hq_ne : q ≠ 0 :=
    div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hσ))
      (mul_ne_zero hsqrt2_ne hδ'_ne)
  let Y₀ := blockY hn hJ.1 hadm.isFrame 0
  let Y₁ := blockY hn hJ.1 hadm.isFrame 1
  have hY₀_herm : Y₀ᴴ = Y₀ := (sub_eq_zero.mp hL1_0).symm
  have hY₀ : Y₀ = 0 :=
    matrix_eq_zero_of_hermitian_comm_nilp hq_ne hY₀_herm
      (hadm.commutator_blockY hJ hg hcodim hJ𝔞 hbc)
  have hY₁_herm : Y₁ᴴ = Y₁ := by
    have h1 := hL1_1
    change Y₁ - Y₁ᴴ + (2 * paramT J g x y) • Y₀ᴴ = 0 at h1
    rw [hY₀_herm, hY₀, smul_zero, add_zero, sub_eq_zero] at h1
    exact h1.symm
  have hd' : d' = 2 * σ - c := by
    have hunim := hadm.trace_blockY_unimodular hJ hg hbc
    have htrY₀ : Matrix.trace Y₀ = 0 := by rw [hY₀, Matrix.trace_zero]
    have htrY₁ : star (Matrix.trace Y₁) = Matrix.trace Y₁ := by
      simp only [Matrix.trace, Matrix.diag_apply, star_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change star (Y₁ r r) = Y₁ r r
      simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hY₁_herm r) r
    change Matrix.trace Y₁ - star (Matrix.trace Y₁) +
        2 * paramT J g x y * star (Matrix.trace Y₀) = _ at hunim
    rw [htrY₀, htrY₁, star_zero, mul_zero, add_zero, sub_self] at hunim
    have hcoeff : Complex.I / ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ)) ≠ 0 :=
      div_ne_zero Complex.I_ne_zero (mul_ne_zero hsqrt2_ne hδ'_ne)
    have hC : 2 * (σ : ℂ) - (d' : ℂ) - (c : ℂ) = 0 :=
      (mul_eq_zero.mp hunim.symm).resolve_left hcoeff
    have hR : 2 * σ - d' - c = 0 := by
      exact_mod_cast hC
    linarith
  obtain ⟨hgen, hhalf, hdeg⟩ := hadm.abcd_cases hJ hg hcodim hJ𝔞 hnonab hxB hbc hσ
  have hpart := (isGenericJ_or_isHalfGenericJ_or_isDegenerateJ J 𝔞).1
  rcases hpart with hG | hH | hD
  · obtain ⟨_, _, _, hd'_gen⟩ := hgen hG
    have h4σ : 4 * σ = 0 := by linarith
    exact hσ (by linarith)
  · -- Half-generic case.
    obtain ⟨hc_ne, ha, hb, hd'_c⟩ := hhalf hH
    have hcσ : c = σ := by linarith
    have hd'σ : d' = σ := by linarith
    have hE0_00 : blockE hn hJ.1 hadm.isFrame 0 0 0 = 0 := by
      rw [blockE_apply, hadm.structD_head0_head0_head0 hJ hg hbc, ha, hb]
      simp
    have hE0_10 : blockE hn hJ.1 hadm.isFrame 0 1 0 = 0 := by
      rw [blockE_apply, hadm.structD_head0_head1_head0 hJ hg hbc, hb]
      simp
    have hE0_01 : blockE hn hJ.1 hadm.isFrame 0 0 1 = q := by
      rw [blockE_apply, hadm.structD_head1_head0_head0 hJ hg hbc, ha, hb, hcσ]
      simp [q]
    have hE0_11 : blockE hn hJ.1 hadm.isFrame 0 1 1 = 0 := by
      rw [blockE_apply, hadm.structD_head1_head1_head0 hJ hg hbc, ha, hb]
      simp
    have hE1_11 : blockE hn hJ.1 hadm.isFrame 1 1 1 = q := by
      rw [blockE_apply, hadm.structD_head1_head1_head1 hJ hg hbc, hb, hd'σ]
      simp [q]
    have hv00 : colV hn hJ.1 hadm.isFrame 0 0 = 0 := by
      have h4 := hL4 0 0
      rw [Fin.sum_univ_two, hE0_00, hE0_10, star_zero, zero_smul, zero_smul, add_zero, zero_add]
        at h4
      change S *ᵥ star (colV hn hJ.1 hadm.isFrame 0 0) + Y₀ᴴ *ᵥ u 0 =
        Complex.I • colV hn hJ.1 hadm.isFrame 0 0 at h4
      rw [hY₀_herm, hY₀, Matrix.zero_mulVec, add_zero] at h4
      exact eq_zero_of_skew_mulVec_star_eq_I_smul hS_skew h4
    let ξ : Fin (n - 2) → ℂ := colV hn hJ.1 hadm.isFrame 0 1
    have hξ_eq : colV hn hJ.1 hadm.isFrame 1 0 = ξ := by
      have h2 := hL2
      rw [hv00, smul_zero, sub_zero, sub_eq_zero] at h2
      exact h2.symm
    have hY₁ξ : Y₁ *ᵥ ξ = (-q) • ξ := by
      have hjac := hadm.jacobi_blockV hJ hg hcodim hJ𝔞 hbc
      change blockV hn hJ.1 hadm.isFrame 0 * blockE hn hJ.1 hadm.isFrame 1 +
          Y₀ * blockV hn hJ.1 hadm.isFrame 1 -
          blockV hn hJ.1 hadm.isFrame 1 * blockE hn hJ.1 hadm.isFrame 0 -
          Y₁ * blockV hn hJ.1 hadm.isFrame 0 = q • blockV hn hJ.1 hadm.isFrame 0 at hjac
      rw [hY₀, Matrix.zero_mul, add_zero] at hjac
      ext r
      have hjac_r1 := congrFun (congrFun hjac r) 1
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hjac_r1
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at hjac_r1
      have hv00_r : blockV hn hJ.1 hadm.isFrame 0 r 0 = 0 := congrFun hv00 r
      have hv01_r : ∀ s, blockV hn hJ.1 hadm.isFrame 0 s 1 = ξ s := fun _ ↦ rfl
      have hv10_r : blockV hn hJ.1 hadm.isFrame 1 r 0 = ξ r := congrFun hξ_eq r
      rw [hv00_r, hE1_11, hv10_r, hE0_01, hE0_11] at hjac_r1
      simp only [hv01_r, zero_mul, mul_zero, zero_add, add_zero] at hjac_r1
      change ∑ x, Y₁ r x * ξ x = (-q) * ξ r
      linear_combination -hjac_r1
    have hξ : ξ = 0 := by
      have hdot := congrArg (dotProduct (star ξ)) hY₁ξ
      have hreal : star (dotProduct (star ξ) (Y₁ *ᵥ ξ)) = dotProduct (star ξ) (Y₁ *ᵥ ξ) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        have hrs : star (Y₁ r s) = Y₁ s r := by
          simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hY₁_herm s) r
        rw [star_mul, star_mul, star_star, hrs]
        ring
      have him_zero : (dotProduct (star ξ) (Y₁ *ᵥ ξ)).im = 0 :=
        Complex.conj_eq_iff_im.mp hreal
      rw [hdot, dotProduct_smul, smul_eq_mul] at him_zero
      have hnorm : dotProduct (star ξ) ξ = ∑ r : Fin (n - 2), ((‖ξ r‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          Complex.ofReal_pow]
      rw [hnorm] at him_zero
      have hq_eq : -q = Complex.I * (-(σ / (Real.sqrt 2 * paramDeltaPrime J g x y)) : ℝ) := by
        dsimp only [q]
        push_cast
        ring
      rw [hq_eq, mul_assoc] at him_zero
      have him' : -(σ / (Real.sqrt 2 * paramDeltaPrime J g x y)) *
          ∑ r : Fin (n - 2), ‖ξ r‖ ^ 2 = 0 := by
        simpa only [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.I_mul_im,
          Complex.ofReal_re] using him_zero
      have hc0 : -(σ / (Real.sqrt 2 * paramDeltaPrime J g x y)) ≠ 0 :=
        neg_ne_zero.mpr (div_ne_zero hσ (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
          (hadm.paramDeltaPrime_pos hJ.1 hg).ne'))
      have hsumR : ∑ r : Fin (n - 2), ‖ξ r‖ ^ 2 = 0 :=
        (mul_eq_zero.mp him').resolve_left hc0
      have hzero : ∀ r : Fin (n - 2), ‖ξ r‖ ^ 2 = 0 :=
        fun r ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ sq_nonneg _)).mp
          hsumR r (Finset.mem_univ r)
      ext r
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero r))
    have hL5_0 := hL5 0
    have htrE₀ : Matrix.trace (blockE hn hJ.1 hadm.isFrame 0) = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, hE0_00, hE0_11, add_zero]
    have hcol01 : colV hn hJ.1 hadm.isFrame 0 1 = 0 := hξ
    simp only [htrE₀, hv00, hcol01, star_zero, dotProduct_zero, mul_zero, sub_zero, add_zero]
      at hL5_0
    have hT0 : chernTorsion hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 1) = 0 :=
      (mul_eq_zero.mp hL5_0.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    have hT_val :
        chernTorsion hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 1) = q := by
      rw [chernTorsion_def, hadm.structC_head0_head0_head1 hJ hg hbc,
        hadm.structD_head0_head0_head1 hJ hg hbc, hadm.structD_head0_head1_head0 hJ hg hbc,
        hb, hcσ]
      dsimp only [q]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, zero_div, add_zero]
      ring
    exact hq_ne (hT_val ▸ hT0)
  · -- Degenerate case.
    obtain ⟨ha, hb, hc⟩ := hdeg hD
    have hd'σ : d' = 2 * σ := by linarith
    have hE0_00 : blockE hn hJ.1 hadm.isFrame 0 0 0 = 0 := by
      rw [blockE_apply, hadm.structD_head0_head0_head0 hJ hg hbc, ha, hb]; simp
    have hE0_10 : blockE hn hJ.1 hadm.isFrame 0 1 0 = 0 := by
      rw [blockE_apply, hadm.structD_head0_head1_head0 hJ hg hbc, hb]; simp
    have hE0_01 : blockE hn hJ.1 hadm.isFrame 0 0 1 = 0 := by
      rw [blockE_apply, hadm.structD_head1_head0_head0 hJ hg hbc, ha, hb, hc]; simp
    have hE0_11 : blockE hn hJ.1 hadm.isFrame 0 1 1 = 0 := by
      rw [blockE_apply, hadm.structD_head1_head1_head0 hJ hg hbc, ha, hb]; simp
    have hv00 : colV hn hJ.1 hadm.isFrame 0 0 = 0 := by
      have h4 := hL4 0 0
      rw [Fin.sum_univ_two, hE0_00, hE0_10, star_zero, zero_smul, zero_smul, add_zero, zero_add]
        at h4
      change S *ᵥ star (colV hn hJ.1 hadm.isFrame 0 0) + Y₀ᴴ *ᵥ u 0 =
        Complex.I • colV hn hJ.1 hadm.isFrame 0 0 at h4
      rw [hY₀_herm, hY₀, Matrix.zero_mulVec, add_zero] at h4
      exact eq_zero_of_skew_mulVec_star_eq_I_smul hS_skew h4
    let ξ : Fin (n - 2) → ℂ := colV hn hJ.1 hadm.isFrame 0 1
    have hξ_eq : colV hn hJ.1 hadm.isFrame 1 0 = ξ := by
      have h2 := hL2
      rw [hv00, smul_zero, sub_zero, sub_eq_zero] at h2
      exact h2.symm
    have hξ : ξ = 0 := by
      have h4 := hL4 0 1
      rw [Fin.sum_univ_two, hE0_01, hE0_11, star_zero, zero_smul, zero_smul, add_zero, zero_add]
        at h4
      change S *ᵥ star ξ + Y₀ᴴ *ᵥ u 1 = Complex.I • colV hn hJ.1 hadm.isFrame 1 0 at h4
      rw [hY₀_herm, hY₀, Matrix.zero_mulVec, add_zero, hξ_eq] at h4
      exact eq_zero_of_skew_mulVec_star_eq_I_smul hS_skew h4
    have hL5_0 := hL5 0
    have htrE₀ : Matrix.trace (blockE hn hJ.1 hadm.isFrame 0) = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, hE0_00, hE0_11, add_zero]
    have hcol01 : colV hn hJ.1 hadm.isFrame 0 1 = 0 := hξ
    simp only [htrE₀, hv00, hcol01, star_zero, dotProduct_zero, mul_zero, sub_zero, add_zero]
      at hL5_0
    have hT0 : chernTorsion hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 1) = 0 :=
      (mul_eq_zero.mp hL5_0.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    have hT_val :
        chernTorsion hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 1) = 2 * q := by
      rw [chernTorsion_def, hadm.structC_head0_head0_head1 hJ hg hbc,
        hadm.structD_head0_head0_head1 hJ hg hbc, hadm.structD_head0_head1_head0 hJ hg hbc,
        hb, hc]
      dsimp only [q]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, zero_div, add_zero]
      ring
    exact mul_ne_zero two_ne_zero hq_ne (hT_val ▸ hT0)

end NonAbelianCaseElimination

end

end Papers.arxiv_2410_04791
