/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Monkman, J. Sirker, "Hidden zero modes
   and topology of multiband non-Hermitian systems", arXiv:2405.09728 (v4),
   https://arxiv.org/abs/2405.09728v4, DOI: https://doi.org/10.1103/PhysRevLett.134.056601.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09728.SublatticeDeformation

import Papers.arxiv_2405_09728.BulkBoundary
import TauCeti.Analysis.Complex.Sqrt

/-!
# Sum/Difference Invariants, Zero-Converging Modes, and Adiabatic Deformation (`arXiv:2405.09728v4`)

This module completes the formalization of Section 6 (`hidden_arxiv_v4.tex`, lines 194–195,
`Fig_example_chiral2` right column) of Monkman and Sirker (`arXiv:2405.09728v4`):

1. **Sublattice sum/difference topological invariants**:
   equivalence `(ℐ₁, ℐ₂) ↔ (ℐ₁ + ℐ₂, ℐ₁ - ℐ₂)` onto parity-constrained integer pairs, the
   norm identity `|ℐ₁| + |ℐ₂| = max(|ℐ₁ + ℐ₂|, |ℐ₁ - ℐ₂|)`, the boundary-nullity lower bound
   `max(|ℐ₁ + ℐ₂|, |ℐ₁ - ℐ₂|) ≤ splittingNullity`, and exact invariants `ℐ₁ = 1`, `ℐ₂ = -1`,
   `ℐ = 0`, `K = 2` for `α = -1`, `x > 0.9 y`.
2. **Zero-converging open-boundary eigenvalues for `α = -1, x > 0.9 y, x ≠ 0.9`**:
   explicit block off-diagonal factorization `H_m = [[0, B_m], [C_m, 0]]`, explicit triangular
   inverses `B_m⁻¹` and `C_m⁻¹`, exact trace formula for `(C_m⁻¹ B_m⁻¹)` showing
   `‖tr(C_m⁻¹ B_m⁻¹)‖ / (2m + 2) → ∞`, and existence of nonzero eigenvalues `±λ_m → 0`.
3. **Gap-preserving adiabatic Hermitian deformation**:
   continuous 4-stage sublattice-symmetric path `sublatticeAdiabaticPath x y s` from
   `sublatticeModelSymbol (-1) x y` (`s = 0`) to a pointwise Hermitian Bloch Hamiltonian (`s = 1`)
   keeping `det ≠ 0` and `ℐ = 0` throughout, yielding self-adjoint finite sections with `K = 2`
   and two orthonormal real eigenmodes converging to `0` as `m → ∞`.

## Source correspondence

Monkman and Sirker (`arXiv:2405.09728v4`, `hidden_arxiv_v4.tex`):
Section 6, lines 194–195, and `Fig_example_chiral2` (right column).
-/

public section

noncomputable section

open PaperLib PaperLib.BlockToeplitz Filter MeasureTheory Module Polynomial TauCeti
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2405_09728

section SumDiffInvariants

/-- Equivalence between block winding pairs `(w₁, w₂) : ℤ × ℤ` and parity-constrained
sum/difference pairs `(w₁ + w₂, w₁ - w₂)`. -/
def sublattice_sum_diff_invariants_equiv :
    (ℤ × ℤ) ≃ { p : ℤ × ℤ // (p.1 + p.2) % 2 = 0 } where
  toFun p := ⟨(p.1 + p.2, p.1 - p.2), by omega⟩
  invFun p := ((p.1.1 + p.1.2) / 2, (p.1.1 - p.1.2) / 2)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by ext1; ext <;> dsimp <;> omega

theorem sublattice_sum_diff_invariants_equiv_def :
    sublattice_sum_diff_invariants_equiv =
      { toFun := fun p : ℤ × ℤ ↦ ⟨(p.1 + p.2, p.1 - p.2), by omega⟩
        invFun := fun p : { q : ℤ × ℤ // (q.1 + q.2) % 2 = 0 } ↦
          ((p.1.1 + p.1.2) / 2, (p.1.1 - p.1.2) / 2)
        left_inv := fun p ↦ by ext <;> dsimp <;> omega
        right_inv := fun p ↦ by ext1; ext <;> dsimp <;> omega } := by
  simp only [sublattice_sum_diff_invariants_equiv]

@[simp]
theorem sublattice_sum_diff_invariants_equiv_apply (w₁ w₂ : ℤ) :
    (sublattice_sum_diff_invariants_equiv (w₁, w₂)).1 = (w₁ + w₂, w₁ - w₂) := by
  simp only [sublattice_sum_diff_invariants_equiv]; rfl

@[simp]
theorem sublattice_sum_diff_invariants_equiv_symm_apply
    (p : { q : ℤ × ℤ // (q.1 + q.2) % 2 = 0 }) :
    sublattice_sum_diff_invariants_equiv.symm p =
      ((p.1.1 + p.1.2) / 2, (p.1.1 - p.1.2) / 2) := by
  simp only [sublattice_sum_diff_invariants_equiv]; rfl

private lemma sublattice_sum_diff_natAbs_eq (w₁ w₂ : ℤ) :
    w₁.natAbs + w₂.natAbs = max (w₁ + w₂).natAbs (w₁ - w₂).natAbs := by
  omega

theorem sublattice_splittingNullity_ge_sum_natAbs {k : ℕ}
    {B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)}
    (hB : ∀ t : UnitAddCircle, (B t).det ≠ 0)
    (hC : ∀ t : UnitAddCircle, (C t).det ≠ 0) :
    let I₁ := circleWindingNumber (detContinuousMap B)
    let I₂ := circleWindingNumber (detContinuousMap C)
    I₁.natAbs + I₂.natAbs ≤ splittingNullity (sublatticeOffDiagSymbol B C) ∧
      max (I₁ + I₂).natAbs (I₁ - I₂).natAbs ≤
        splittingNullity (sublatticeOffDiagSymbol B C) := by
  intro I₁ I₂
  have hle := natAbs_winding_le_splittingNullity_sublatticeOffDiag hB hC
  exact ⟨hle, (sublattice_sum_diff_natAbs_eq I₁ I₂).symm ▸ hle⟩

theorem sublattice_neg_one_gt_invariants {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : (9 / 10 : ℝ) * y < x) :
    circleWindingNumber (detContinuousMap sublatticeUpperBlock) = 1 ∧
    circleWindingNumber (detContinuousMap (sublatticeLowerBlock (-1) x y)) = -1 ∧
    circleWindingNumber (detContinuousMap (sublatticeModelSymbol (-1) x y)) = 0 ∧
    splittingNullity (sublatticeModelSymbol (-1) x y) = 2 := by
  refine ⟨winding_sublatticeUpperBlock, winding_sublatticeLowerBlock_gt (-1) hy.le hxy, ?_, ?_⟩
  · rw [winding_sublatticeModelSymbol (-1) hx.le hy.le hxy.ne']; split_ifs; norm_num
  · rw [splittingNullity_sublatticeModelSymbol (Or.inr rfl) hx hy hxy.ne']; split_ifs; rfl

end SumDiffInvariants

section UndeformedZeroConvergingEigenvalues

private lemma prod_linear_coeff_zero_one {n : Type*} (s : Finset n) (g : n → ℂ) :
    (∏ i ∈ s, (C (g i) * X - 1)).coeff 0 = (-1 : ℂ) ^ s.card ∧
    (∏ i ∈ s, (C (g i) * X - 1)).coeff 1 = -((-1 : ℂ) ^ s.card) * ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, Finset.sum_insert has]
    have h0 : ((C (g a) * X - 1) * ∏ i ∈ s, (C (g i) * X - 1)).coeff 0 =
        -(∏ i ∈ s, (C (g i) * X - 1)).coeff 0 := by simp [sub_mul]
    have h1 : ((C (g a) * X - 1) * ∏ i ∈ s, (C (g i) * X - 1)).coeff 1 =
        g a * (∏ i ∈ s, (C (g i) * X - 1)).coeff 0 -
          (∏ i ∈ s, (C (g i) * X - 1)).coeff 1 := by
      simp [sub_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
    rw [h0, h1, ih.1, ih.2]
    constructor <;> ring

private lemma prod_X_sub_C_coeff_one (s : Multiset ℂ) (hs : ∀ μ ∈ s, μ ≠ 0) :
    (s.map fun μ ↦ X - C μ).prod.coeff 1 =
      -((s.map fun μ ↦ X - C μ).prod.coeff 0) * (s.map Inv.inv).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun μ hμ ↦ hs μ (Multiset.mem_cons_of_mem hμ)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have h0 : ((X - C a) * (s.map fun μ ↦ X - C μ).prod).coeff 0 =
        -a * (s.map fun μ ↦ X - C μ).prod.coeff 0 := by simp [sub_mul]
    have h1 : ((X - C a) * (s.map fun μ ↦ X - C μ).prod).coeff 1 =
        (s.map fun μ ↦ X - C μ).prod.coeff 0 - a * (s.map fun μ ↦ X - C μ).prod.coeff 1 := by
      simp [sub_mul, coeff_X_mul, coeff_C_mul]
    rw [h0, h1, ih']
    calc (s.map fun μ ↦ X - C μ).prod.coeff 0 -
          a * (-((s.map fun μ ↦ X - C μ).prod.coeff 0) * (s.map Inv.inv).sum)
        = (s.map fun μ ↦ X - C μ).prod.coeff 0 * (a * a⁻¹) +
            a * (s.map fun μ ↦ X - C μ).prod.coeff 0 * (s.map Inv.inv).sum := by
          rw [mul_inv_cancel₀ ha]; ring
      _ = -(-a * (s.map fun μ ↦ X - C μ).prod.coeff 0) * (a⁻¹ + (s.map Inv.inv).sum) := by ring

private lemma det_X_smul_sub_one_coeff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    ((X : ℂ[X]) • M.map C - 1).det.coeff 0 = (-1 : ℂ) ^ Fintype.card n ∧
    ((X : ℂ[X]) • M.map C - 1).det.coeff 1 = -((-1 : ℂ) ^ Fintype.card n) * M.trace := by
  let Q : Matrix n n ℂ[X] := (X : ℂ[X]) • M.map C - 1
  have hperm (σ : Equiv.Perm n) (hσ : σ ≠ 1) :
      (∏ i : n, Q (σ i) i).coeff 0 = 0 ∧ (∏ i : n, Q (σ i) i).coeff 1 = 0 := by
    obtain ⟨i₁, hi₁⟩ : ∃ i : n, σ i ≠ i :=
      by_contra fun h ↦ hσ (Equiv.ext fun i ↦ by_contra fun hi ↦ h ⟨i, hi⟩)
    let i₂ := σ i₁
    have hi₁₂ : i₁ ≠ i₂ := hi₁.symm
    have hi₂ : σ i₂ ≠ i₂ := fun h ↦ hi₁ (σ.injective h)
    have hq (i : n) (hi : σ i ≠ i) : Q (σ i) i = X * C (M (σ i) i) := by
      have hsub : (1 : Matrix n n ℂ[X]) (σ i) i = 0 := Matrix.one_apply_ne hi
      change ((X : ℂ[X]) • M.map C) (σ i) i - (1 : Matrix n n ℂ[X]) (σ i) i = X * C (M (σ i) i)
      rw [Matrix.smul_apply, Matrix.map_apply, hsub, sub_zero, smul_eq_mul, mul_comm]
    have hfac : X ^ 2 ∣ ∏ i : n, Q (σ i) i := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Q (σ i) i) (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i ↦ Q (σ i) i)
          (Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_univ i₂⟩),
        hq i₁ hi₁, hq i₂ hi₂]
      exact ⟨C (M (σ i₁) i₁) * C (M (σ i₂) i₂) *
        ∏ x ∈ (Finset.univ.erase i₁).erase i₂, Q (σ x) x, by ring⟩
    rcases hfac with ⟨p, hp⟩
    rw [hp, sq, mul_assoc, coeff_X_mul_zero, coeff_X_mul, coeff_X_mul_zero]
    exact ⟨rfl, rfl⟩
  have hdet_eq (k : ℕ) (hk : k ≤ 1) :
      Q.det.coeff k = (∏ i : n, (C (M i i) * X - 1)).coeff k := by
    rw [Matrix.det_apply]
    have hsum : ∀ (s : Finset (Equiv.Perm n)) (f : Equiv.Perm n → ℂ[X]),
        (∑ σ ∈ s, f σ).coeff k = ∑ σ ∈ s, (f σ).coeff k := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, coeff_add, ih]
    rw [hsum, Finset.sum_eq_single 1]
    · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
      have hprod_eq : (∏ i : n, Q i i) = ∏ i : n, (C (M i i) * X - 1) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        change ((X : ℂ[X]) • M.map C) i i - (1 : Matrix n n ℂ[X]) i i = C (M i i) * X - 1
        rw [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq, smul_eq_mul, mul_comm]
      rw [hprod_eq]
    · intro σ _ hσ
      rw [Units.smul_def, zsmul_eq_mul, coeff_intCast_mul]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · rw [(hperm σ hσ).1, mul_zero]
      · rw [(hperm σ hσ).2, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hdet_eq 0 (by omega), hdet_eq 1 (by omega)]
  simpa [Matrix.trace, Finset.card_univ] using
    prod_linear_coeff_zero_one Finset.univ fun i ↦ M i i

private lemma trace_inv_eq_sum_inv_roots_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    {M M_inv : Matrix n n ℂ} (hinv : M * M_inv = 1) :
    (∀ μ ∈ M.charpoly.roots, μ ≠ 0) ∧
      (M.charpoly.roots.map Inv.inv).sum = M_inv.trace := by
  have hdetM : M.det ≠ 0 := by
    have hd := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact left_ne_zero_of_mul_eq_one hd
  have hmul : M.map C * ((X : ℂ[X]) • M_inv.map C - 1) = M.charmatrix := by
    rw [mul_sub, mul_one, Matrix.mul_smul, ← Matrix.map_mul, hinv,
      Matrix.map_one C (map_zero C) (map_one C)]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.charmatrix_apply]
    split_ifs with hij
    · simp only [hij, Matrix.diagonal_apply_eq, sub_eq_add_neg, mul_one]
    · simp only [Matrix.diagonal_apply_ne _ hij, mul_zero]
  have hchar_eq : C M.det * ((X : ℂ[X]) • M_inv.map C - 1).det = M.charpoly := by
    have hmap : C M.det = (C.mapMatrix M).det := RingHom.map_det C M
    change C M.det * ((X : ℂ[X]) • M_inv.map C - 1).det = M.charmatrix.det
    rw [hmap, ← Matrix.det_mul]
    congr 1
  have hsplit : M.charpoly = (M.charpoly.roots.map fun μ ↦ X - C μ).prod := by
    simpa [M.charpoly_monic.leadingCoeff] using (IsAlgClosed.splits M.charpoly).eq_prod_roots
  have hc0 : M.charpoly.coeff 0 = M.det * (-1 : ℂ) ^ Fintype.card n := by
    rw [← hchar_eq, coeff_C_mul, (det_X_smul_sub_one_coeff M_inv).1]
  have hc0_ne : M.charpoly.coeff 0 ≠ 0 := by
    rw [hc0]; exact mul_ne_zero hdetM (pow_ne_zero _ (by norm_num))
  have hroots_ne : ∀ μ ∈ M.charpoly.roots, μ ≠ 0 := by
    rintro μ hμ rfl
    have hr : M.charpoly.IsRoot 0 := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hμ
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero] at hr
    exact hc0_ne hr
  refine ⟨hroots_ne, ?_⟩
  have hc1 : M.charpoly.coeff 1 = -(M.charpoly.coeff 0) * M_inv.trace := by
    conv_lhs => rw [← hchar_eq, coeff_C_mul, (det_X_smul_sub_one_coeff M_inv).2]
    rw [hc0]; ring
  have hc1' : M.charpoly.coeff 1 =
      -(M.charpoly.coeff 0) * (M.charpoly.roots.map Inv.inv).sum := by
    conv_lhs => rw [hsplit]
    rw [prod_X_sub_C_coeff_one _ hroots_ne, ← hsplit]
  exact mul_left_cancel₀ (neg_ne_zero.mpr hc0_ne) (hc1'.symm.trans hc1)

private lemma charpoly_fromBlocks_zero {n : Type*} [Fintype n] [DecidableEq n]
    (B C : Matrix n n ℂ) :
    (Matrix.fromBlocks 0 B C 0).charpoly = (B * C).charpoly.comp (X ^ 2) := by
  have hch : (Matrix.fromBlocks (0 : Matrix n n ℂ) B C 0).charmatrix =
      Matrix.fromBlocks ((X : ℂ[X]) • 1) (-B.map Polynomial.C)
        (-C.map Polynomial.C) ((X : ℂ[X]) • 1) := by
    ext (i | i) (j | j) <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hmul :
      Matrix.fromBlocks ((X : ℂ[X]) • (1 : Matrix n n ℂ[X])) (-B.map Polynomial.C)
        (-C.map Polynomial.C) ((X : ℂ[X]) • 1) *
      Matrix.fromBlocks ((X : ℂ[X]) • (1 : Matrix n n ℂ[X])) 0 (C.map Polynomial.C) 1 =
      Matrix.fromBlocks ((X : ℂ[X]) ^ 2 • 1 - (B * C).map Polynomial.C)
        (-B.map Polynomial.C) 0 ((X : ℂ[X]) • 1) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.neg_apply, Matrix.map_apply, smul_eq_mul, sq]
      simp [sub_eq_add_neg]
    · simp
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.neg_apply, Matrix.map_apply, Matrix.zero_apply, smul_eq_mul, mul_comm]
      simp
    · simp
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, ← hch,
    Matrix.det_one, mul_one] at hdet
  have hX : ((X : ℂ[X]) • (1 : Matrix n n ℂ[X])).det = X ^ Fintype.card n := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.det_diagonal]; simp
  have hcomp : (B * C).charpoly.comp (X ^ 2) =
      ((X : ℂ[X]) ^ 2 • 1 - (B * C).map Polynomial.C).det := by
    let φ : ℂ[X] →+* ℂ[X] := Polynomial.compRingHom (X ^ 2)
    have hmap : φ (B * C).charmatrix.det =
        (φ.mapMatrix (B * C).charmatrix).det := RingHom.map_det φ (B * C).charmatrix
    rw [Matrix.charpoly]
    change φ (B * C).charmatrix.det = ((X : ℂ[X]) ^ 2 • 1 - (B * C).map Polynomial.C).det
    rw [hmap]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
      Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      φ, Polynomial.coe_compRingHom]
    split_ifs <;> simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [hX, ← hcomp, ← Matrix.charpoly] at hdet
  exact mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hdet

private def sublatticeNegOneGenFiniteMatrix (x y : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1) × Fin 4) (Fin (m + 1) × Fin 4) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then sublatticeH0 x y p.2 q.2
    else if (p.1 : ℕ) = (q.1 : ℕ) + 1 then sublatticeHMinusNeg1 p.2 q.2
    else if (q.1 : ℕ) = (p.1 : ℕ) + 1 then sublatticeHMinusPos1 p.2 q.2
    else 0

private lemma toEuclideanLin_sublatticeNegOneGenFiniteMatrix (x y : ℝ) (m : ℕ) :
    Matrix.toEuclideanLin (sublatticeNegOneGenFiniteMatrix x y m) =
      (blockFiniteSection (sublatticeModelSymbol (-1) x y) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) := by
  ext v ⟨r, a⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    ContinuousLinearMap.coe_coe, blockFiniteSection_apply_coord,
    blochFourierCoeff_sublatticeModelSymbol_neg_one]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : (c : ℤ) - r = 0 ↔ r = c := ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; simp⟩
  have h2 : (c : ℤ) - r = -1 ↔ (r : ℕ) = (c : ℕ) + 1 := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have h3 : (c : ℤ) - r = 1 ↔ (c : ℕ) = (r : ℕ) + 1 := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  simp only [sublatticeNegOneGenFiniteMatrix, Matrix.of_apply, h1, h2, h3]
  split_ifs <;> simp

private def splitOrbitalEquiv (m : ℕ) :
    Fin (m + 1) × Fin 4 ≃ (Fin (m + 1) × Fin 2) ⊕ (Fin (m + 1) × Fin 2) where
  toFun p := if h : (p.2 : ℕ) < 2 then Sum.inl (p.1, ⟨p.2, h⟩)
    else Sum.inr (p.1, ⟨(p.2 : ℕ) - 2, by omega⟩)
  invFun s := match s with
    | Sum.inl (r, a) => (r, ⟨a, by omega⟩)
    | Sum.inr (r, a) => (r, ⟨a + 2, by omega⟩)
  left_inv p := by rcases p with ⟨r, a⟩; fin_cases a <;> rfl
  right_inv s := by rcases s with (⟨r, a⟩ | ⟨r, a⟩) <;> fin_cases a <;> rfl

private def block2 {m : ℕ}
    (M : Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) ℂ)
    (r c : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ M (r, a) (c, b)

private lemma block2_mul {m : ℕ}
    (M N : Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) ℂ) (r c : Fin (m + 1)) :
    block2 (M * N) r c = ∑ d : Fin (m + 1), block2 M r d * block2 N d c := by
  ext a b
  simp only [block2, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    Fin.sum_univ_two]

private def sublatticeBlockB (m : ℕ) :
    Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    (if p.1 = q.1 then !![(9 / 10 : ℂ), 0; 1, 1]
     else if (p.1 : ℕ) = (q.1 : ℕ) + 1 then !![0, (1 : ℂ); 0, 0] else 0) p.2 q.2

private def sublatticeBlockC (x y : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    (if p.1 = q.1 then !![-(9 / 10 : ℂ), 0; (x : ℂ), (y : ℂ)]
     else if (q.1 : ℕ) = (p.1 : ℕ) + 1 then !![0, (1 : ℂ); 0, 0] else 0) p.2 q.2

private lemma reindex_sublatticeNegOneGenFiniteMatrix (x y : ℝ) (m : ℕ) :
    (sublatticeNegOneGenFiniteMatrix x y m).reindex
        (splitOrbitalEquiv m) (splitOrbitalEquiv m) =
      Matrix.fromBlocks 0 (sublatticeBlockB m) (sublatticeBlockC x y m) 0 := by
  ext (⟨r, a⟩ | ⟨r, a⟩) (⟨c, b⟩ | ⟨c, b⟩) <;>
    (simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitOrbitalEquiv,
      Equiv.coe_fn_symm_mk, sublatticeNegOneGenFiniteMatrix, Matrix.of_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, sublatticeBlockB, sublatticeBlockC];
     by_cases hrc : r = c
     · subst hrc; fin_cases a <;> fin_cases b <;> simp [sublatticeH0_apply]
     · by_cases hm1 : (r : ℕ) = (c : ℕ) + 1
       · have hne1 : (c : ℕ) ≠ (r : ℕ) + 1 := by omega
         fin_cases a <;> fin_cases b <;>
           simp only [ite_eq_right hrc, ite_eq_left hm1, ite_eq_right hne1,
             sublatticeHMinusNeg1_apply] <;> simp
       · by_cases hp1 : (c : ℕ) = (r : ℕ) + 1
         · have hm1' : (r : ℕ) ≠ (c : ℕ) + 1 := hm1
           fin_cases a <;> fin_cases b <;>
             simp only [ite_eq_right hrc, ite_eq_right hm1', ite_eq_left hp1,
               sublatticeHMinusPos1_apply] <;> simp
         · fin_cases a <;> fin_cases b <;>
             simp only [ite_eq_right hrc, ite_eq_right hm1, ite_eq_right hp1] <;> simp)

private def sublatticeBlockBInv (m : ℕ) :
    Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    (if (q.1 : ℕ) ≤ (p.1 : ℕ) then
      if p.1 = q.1 then !![(10 / 9 : ℂ), 0; -(10 / 9 : ℂ), 1]
      else ((10 / 9 : ℂ) ^ ((p.1 : ℕ) - (q.1 : ℕ))) •
        !![(10 / 9 : ℂ), -1; -(10 / 9 : ℂ), 1]
    else 0) p.2 q.2

private def sublatticeBlockCInv (x y : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) ℂ :=
  let κ : ℂ := -((10 : ℂ) * (x : ℂ)) / ((9 : ℂ) * (y : ℂ))
  Matrix.of fun p q ↦
    (if (p.1 : ℕ) ≤ (q.1 : ℕ) then
      if p.1 = q.1 then !![-(10 / 9 : ℂ), 0; -κ, (y : ℂ)⁻¹]
      else (κ ^ ((q.1 : ℕ) - (p.1 : ℕ) - 1)) •
        !![-(10 / 9 : ℂ) * κ, 10 / (9 * (y : ℂ)); -κ ^ 2, (y : ℂ)⁻¹ * κ]
    else 0) p.2 q.2

private lemma sum_eq_add_of_ne {ι : Type*} [Fintype ι]
    {f : ι → Matrix (Fin 2) (Fin 2) ℂ} {d₁ d₂ : ι} (hne : d₁ ≠ d₂)
    (h0 : ∀ d, d ≠ d₁ → d ≠ d₂ → f d = 0) :
    ∑ d : ι, f d = f d₁ + f d₂ := by
  classical
  rw [← Finset.sum_add_sum_compl {d₁, d₂}]
  have hc : ∑ d ∈ ({d₁, d₂} : Finset ι)ᶜ, f d = 0 :=
    Finset.sum_eq_zero fun d hd ↦ h0 d (fun h ↦ by simp [h] at hd) (fun h ↦ by simp [h] at hd)
  rw [hc, add_zero, Finset.sum_pair hne]

private lemma sublatticeBlockB_mul_inv (m : ℕ) :
    sublatticeBlockB m * sublatticeBlockBInv m = 1 := by
  have hb (r d : Fin (m + 1)) : block2 (sublatticeBlockB m) r d =
      if r = d then !![(9 / 10 : ℂ), 0; 1, 1]
      else if (r : ℕ) = (d : ℕ) + 1 then !![0, (1 : ℂ); 0, 0] else 0 := by
    ext a b; simp [block2, sublatticeBlockB]
  have hbi (d c : Fin (m + 1)) : block2 (sublatticeBlockBInv m) d c =
      if (c : ℕ) ≤ (d : ℕ) then
        if d = c then !![(10 / 9 : ℂ), 0; -(10 / 9 : ℂ), 1]
        else ((10 / 9 : ℂ) ^ ((d : ℕ) - (c : ℕ))) • !![(10 / 9 : ℂ), -1; -(10 / 9 : ℂ), 1]
      else 0 := by
    ext a b; simp [block2, sublatticeBlockBInv]
  have hm0 : (!![(9 / 10 : ℂ), 0; 1, 1]) * !![(10 / 9 : ℂ), 0; -(10 / 9 : ℂ), 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hm1 : !![(9 / 10 : ℂ), 0; 1, 1] *
        ((10 / 9 : ℂ) • !![(10 / 9 : ℂ), -1; -(10 / 9 : ℂ), 1]) +
      !![0, (1 : ℂ); 0, 0] * !![(10 / 9 : ℂ), 0; -(10 / 9 : ℂ), 1] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hm2 : (10 / 9 : ℂ) • (!![(9 / 10 : ℂ), 0; 1, 1] * !![(10 / 9 : ℂ), -1; -(10 / 9 : ℂ), 1]) +
      !![0, (1 : ℂ); 0, 0] * !![(10 / 9 : ℂ), -1; -(10 / 9 : ℂ), 1] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hblk (r c : Fin (m + 1)) :
      block2 (sublatticeBlockB m * sublatticeBlockBInv m) r c = if r = c then 1 else 0 := by
    rw [block2_mul]
    by_cases hr0 : (r : ℕ) = 0
    · rw [Finset.sum_eq_single r]
      · rw [hb r r, ite_eq_left rfl, hbi r c]
        rcases eq_or_ne r c with rfl | hne
        · simp [hm0]
        · have hnle : ¬ (c : ℕ) ≤ (r : ℕ) := by
            have := Fin.val_ne_of_ne hne; omega
          simp [hne, hnle]
      · intro d _ hdr
        have hnd : (r : ℕ) ≠ (d : ℕ) + 1 := by omega
        rw [hb r d, ite_eq_right hdr.symm, ite_eq_right hnd, Matrix.zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · let r' : Fin (m + 1) := ⟨(r : ℕ) - 1, by omega⟩
      have hne : r ≠ r' := fun h ↦ by have := congrArg Fin.val h; dsimp [r'] at this; omega
      rw [sum_eq_add_of_ne hne (fun d hdr hdr' ↦ by
        have hnd : (r : ℕ) ≠ (d : ℕ) + 1 := fun h ↦ hdr' (Fin.ext (by dsimp [r']; omega))
        rw [hb r d, ite_eq_right hdr.symm, ite_eq_right hnd, Matrix.zero_mul])]
      rw [hb r r, ite_eq_left rfl, hb r r', ite_eq_right hne,
        ite_eq_left (show (r : ℕ) = (r' : ℕ) + 1 by dsimp [r']; omega), hbi r c, hbi r' c]
      rcases lt_trichotomy (c : ℕ) (r : ℕ) with hlt | heq | hgt
      · have hne_rc : r ≠ c := fun h ↦ by subst h; omega
        have hc_le_r : (c : ℕ) ≤ (r : ℕ) := by omega
        have hc_le_r' : (c : ℕ) ≤ (r' : ℕ) := by dsimp [r']; omega
        rw [ite_eq_left hc_le_r, ite_eq_right hne_rc, ite_eq_left hc_le_r']
        by_cases hr'c : r' = c
        · subst hr'c
          rw [ite_eq_left rfl, show (r : ℕ) - (r' : ℕ) = 1 by dsimp [r']; omega, pow_one,
            ite_eq_right hne_rc]
          exact hm1
        · have hexp : (r : ℕ) - (c : ℕ) = ((r' : ℕ) - (c : ℕ)) + 1 := by dsimp [r']; omega
          rw [ite_eq_right hr'c, hexp, pow_succ, Matrix.mul_smul, Matrix.mul_smul,
            ← smul_smul ((10 / 9 : ℂ) ^ ((r' : ℕ) - (c : ℕ))) (10 / 9 : ℂ),
            ← smul_add, hm2, smul_zero, ite_eq_right hne_rc]
      · have hrc : r = c := Fin.ext heq.symm
        subst hrc
        have hnle : ¬ (r : ℕ) ≤ (r' : ℕ) := by dsimp [r']; omega
        rw [ite_eq_left le_rfl, ite_eq_left rfl, ite_eq_right hnle, hm0, Matrix.mul_zero,
          add_zero, ite_eq_left rfl]
      · have hne_rc : r ≠ c := fun h ↦ by subst h; omega
        have hnle1 : ¬ (c : ℕ) ≤ (r : ℕ) := by omega
        have hnle2 : ¬ (c : ℕ) ≤ (r' : ℕ) := by dsimp [r']; omega
        simp [hnle1, hnle2, hne_rc]
  ext ⟨r, a⟩ ⟨c, b⟩
  have h := congrFun (congrFun (hblk r c) a) b
  by_cases hrc : r = c
  · subst hrc
    fin_cases a <;> fin_cases b <;> simpa [block2, Matrix.one_apply] using h
  · have hp : (r, a) ≠ (c, b) := fun he ↦ hrc (congrArg Prod.fst he)
    fin_cases a <;> fin_cases b <;> simpa [block2, Matrix.one_apply, hrc, hp] using h

private lemma sublatticeBlockC_mul_inv (x : ℝ) {y : ℝ} (hy : y ≠ 0) (m : ℕ) :
    sublatticeBlockC x y m * sublatticeBlockCInv x y m = 1 := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  let κ : ℂ := -((10 : ℂ) * (x : ℂ)) / ((9 : ℂ) * (y : ℂ))
  let C₀ : Matrix (Fin 2) (Fin 2) ℂ := !![-(9 / 10 : ℂ), 0; (x : ℂ), (y : ℂ)]
  let Ci₀ : Matrix (Fin 2) (Fin 2) ℂ := !![-(10 / 9 : ℂ), 0; -κ, (y : ℂ)⁻¹]
  let Ci₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![-(10 / 9 : ℂ) * κ, 10 / (9 * (y : ℂ)); -κ ^ 2, (y : ℂ)⁻¹ * κ]
  have hc (r d : Fin (m + 1)) : block2 (sublatticeBlockC x y m) r d =
      if r = d then C₀ else if (d : ℕ) = (r : ℕ) + 1 then !![0, (1 : ℂ); 0, 0] else 0 := by
    ext a b; simp [block2, sublatticeBlockC, C₀]
  have hci (d c : Fin (m + 1)) : block2 (sublatticeBlockCInv x y m) d c =
      if (d : ℕ) ≤ (c : ℕ) then
        if d = c then Ci₀ else (κ ^ ((c : ℕ) - (d : ℕ) - 1)) • Ci₁
      else 0 := by
    ext a b; simp [block2, sublatticeBlockCInv, Ci₀, Ci₁, κ]
  have hm0 : C₀ * Ci₀ = 1 := by
    have h1 : (C₀ * Ci₀) 0 0 = 1 := by simp [C₀, Ci₀, Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : (C₀ * Ci₀) 0 1 = 0 := by simp [C₀, Ci₀, Matrix.mul_apply, Fin.sum_univ_two]
    have h3 : (C₀ * Ci₀) 1 0 = 0 := by
      simp [C₀, Ci₀, κ, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hyc]; ring
    have h4 : (C₀ * Ci₀) 1 1 = 1 := by
      simp [C₀, Ci₀, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hyc]
    rw [Matrix.eta_fin_two (C₀ * Ci₀), Matrix.eta_fin_two 1, h1, h2, h3, h4]
    simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hm1 : C₀ * Ci₁ + !![0, (1 : ℂ); 0, 0] * Ci₀ = 0 := by
    have h (i j : Fin 2) (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) :
        (C₀ * Ci₁ + !![0, (1 : ℂ); 0, 0] * Ci₀) i j = 0 := by
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, C₀, Ci₀, Ci₁, κ,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; field_simp [hyc]; ring)
    rw [Matrix.eta_fin_two (C₀ * Ci₁ + !![0, (1 : ℂ); 0, 0] * Ci₀),
      h 0 0 (Or.inl rfl) (Or.inl rfl), h 0 1 (Or.inl rfl) (Or.inr rfl),
      h 1 0 (Or.inr rfl) (Or.inl rfl), h 1 1 (Or.inr rfl) (Or.inr rfl)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hm2 : κ • (C₀ * Ci₁) + !![0, (1 : ℂ); 0, 0] * Ci₁ = 0 := by
    have h (i j : Fin 2) (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) :
        (κ • (C₀ * Ci₁) + !![0, (1 : ℂ); 0, 0] * Ci₁) i j = 0 := by
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        (simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Fin.sum_univ_two, C₀, Ci₁, κ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp [hyc]; ring)
    rw [Matrix.eta_fin_two (κ • (C₀ * Ci₁) + !![0, (1 : ℂ); 0, 0] * Ci₁),
      h 0 0 (Or.inl rfl) (Or.inl rfl), h 0 1 (Or.inl rfl) (Or.inr rfl),
      h 1 0 (Or.inr rfl) (Or.inl rfl), h 1 1 (Or.inr rfl) (Or.inr rfl)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hblk (r c : Fin (m + 1)) :
      block2 (sublatticeBlockC x y m * sublatticeBlockCInv x y m) r c = if r = c then 1 else 0 := by
    rw [block2_mul]
    by_cases hrm : (r : ℕ) = m
    · rw [Finset.sum_eq_single r]
      · rw [hc r r, ite_eq_left rfl, hci r c]
        rcases eq_or_ne r c with rfl | hne
        · simp [hm0]
        · have hnle : ¬ (r : ℕ) ≤ (c : ℕ) := by
            have := Fin.val_ne_of_ne hne; have := c.isLt; omega
          simp [hne, hnle]
      · intro d _ hdr
        have hnd : (d : ℕ) ≠ (r : ℕ) + 1 := by have := d.isLt; omega
        rw [hc r d, ite_eq_right hdr.symm, ite_eq_right hnd, Matrix.zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · let r' : Fin (m + 1) := ⟨(r : ℕ) + 1, by have := r.isLt; omega⟩
      have hne : r ≠ r' := fun h ↦ by have := congrArg Fin.val h; dsimp [r'] at this; omega
      rw [sum_eq_add_of_ne hne (fun d hdr hdr' ↦ by
        have hnd : (d : ℕ) ≠ (r : ℕ) + 1 := fun h ↦ hdr' (Fin.ext (by dsimp [r']; omega))
        rw [hc r d, ite_eq_right hdr.symm, ite_eq_right hnd, Matrix.zero_mul])]
      rw [hc r r, ite_eq_left rfl, hc r r', ite_eq_right hne]
      have hr'eq : (r' : ℕ) = (r : ℕ) + 1 := rfl
      rw [ite_eq_left hr'eq, hci r c, hci r' c]
      rcases lt_trichotomy (r : ℕ) (c : ℕ) with hlt | heq | hgt
      · have hne_rc : r ≠ c := fun h ↦ by subst h; omega
        have hr_le_c : (r : ℕ) ≤ (c : ℕ) := by omega
        have hr'_le_c : (r' : ℕ) ≤ (c : ℕ) := by dsimp [r']; omega
        rw [ite_eq_left hr_le_c, ite_eq_right hne_rc, ite_eq_left hr'_le_c]
        by_cases hr'c : r' = c
        · subst hr'c
          rw [ite_eq_left rfl, show (r' : ℕ) - (r : ℕ) - 1 = 0 by dsimp [r']; omega,
            pow_zero, one_smul, ite_eq_right hne_rc]
          exact hm1
        · have hne_val : (r' : ℕ) ≠ (c : ℕ) := Fin.val_ne_of_ne hr'c
          have hexp : (c : ℕ) - (r : ℕ) - 1 = ((c : ℕ) - (r' : ℕ) - 1) + 1 := by omega
          rw [ite_eq_right hr'c, hexp, pow_succ, Matrix.mul_smul, Matrix.mul_smul,
            ← smul_smul (κ ^ ((c : ℕ) - (r' : ℕ) - 1)) κ, ← smul_add, hm2, smul_zero,
            ite_eq_right hne_rc]
      · have hrc : r = c := Fin.ext heq
        subst hrc
        have hnle : ¬ (r' : ℕ) ≤ (r : ℕ) := by dsimp [r']; omega
        rw [ite_eq_left le_rfl, ite_eq_left rfl, ite_eq_right hnle, hm0, Matrix.mul_zero,
          add_zero, ite_eq_left rfl]
      · have hne_rc : r ≠ c := fun h ↦ by subst h; omega
        have hnle1 : ¬ (r : ℕ) ≤ (c : ℕ) := by omega
        have hnle2 : ¬ (r' : ℕ) ≤ (c : ℕ) := by dsimp [r']; omega
        simp [hnle1, hnle2, hne_rc]
  ext ⟨r, a⟩ ⟨c, b⟩
  have h := congrFun (congrFun (hblk r c) a) b
  by_cases hrc : r = c
  · subst hrc
    fin_cases a <;> fin_cases b <;> simpa [block2, Matrix.one_apply] using h
  · have hp : (r, a) ≠ (c, b) := fun he ↦ hrc (congrArg Prod.fst he)
    fin_cases a <;> fin_cases b <;> simpa [block2, Matrix.one_apply, hrc, hp] using h

private lemma sum_lt_fin_eq_Icc (m : ℕ) (f : ℕ → ℂ) :
    (∑ r : Fin (m + 1), ∑ c : Fin (m + 1),
      if (r : ℕ) < (c : ℕ) then f ((c : ℕ) - (r : ℕ)) else 0) =
      ∑ p ∈ Finset.Icc 1 m, ((m + 1 - p : ℕ) : ℂ) * f p := by
  let s : Finset (Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.filter fun q ↦ (q.1 : ℕ) < (q.2 : ℕ)
  have h1 : (∑ r : Fin (m + 1), ∑ c : Fin (m + 1),
      if (r : ℕ) < (c : ℕ) then f ((c : ℕ) - (r : ℕ)) else 0) =
      ∑ q ∈ s, f ((q.2 : ℕ) - (q.1 : ℕ)) := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : Fin (m + 1) × Fin (m + 1) ↦
    (q.2 : ℕ) - (q.1 : ℕ)) (t := Finset.Icc 1 m) (fun q hq ↦ by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hc := q.2.isLt
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases Finset.mem_Icc.mp hp with ⟨hp1, hpm⟩
  let fib := s.filter fun q ↦ (q.2 : ℕ) - (q.1 : ℕ) = p
  have hsum : ∑ q ∈ fib, f ((q.2 : ℕ) - (q.1 : ℕ)) = ∑ _ ∈ fib, f p :=
    Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  congr 1
  let e : Fin (m + 1 - p) ≃ fib :=
    { toFun := fun r ↦ ⟨(⟨r, by omega⟩, ⟨r + p, by omega⟩), by simp [fib, s]; omega⟩
      invFun := fun q ↦ ⟨q.1.1, by
        have hq := Finset.mem_filter.mp q.2
        have hs := (Finset.mem_filter.mp hq.1).1
        have hc := q.1.2.isLt; omega⟩
      left_inv := fun r ↦ by ext; rfl
      right_inv := fun q ↦ by
        have hq := Finset.mem_filter.mp q.2
        have hs := (Finset.mem_filter.mp hq.1).1
        ext <;> simp; omega }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]

private lemma trace_CInv_mul_BInv (x : ℝ) {y : ℝ} (hy : y ≠ 0) (m : ℕ) :
    (sublatticeBlockCInv x y m * sublatticeBlockBInv m).trace =
      (m + 1 : ℂ) * ((y : ℂ)⁻¹ - 100 / 81) +
        (10 * (100 * (x : ℂ) - 90) * (9 * (x : ℂ) + 10 * (y : ℂ)) / (6561 * (y : ℂ) ^ 2)) *
          ∑ p ∈ Finset.Icc 1 m,
            ((m + 1 - p : ℕ) : ℂ) * (-((100 * (x : ℂ)) / (81 * (y : ℂ)))) ^ (p - 1) := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  let κ : ℂ := -((10 : ℂ) * (x : ℂ)) / ((9 : ℂ) * (y : ℂ))
  let Ci₀ : Matrix (Fin 2) (Fin 2) ℂ := !![-(10 / 9 : ℂ), 0; -κ, (y : ℂ)⁻¹]
  let Ci₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![-(10 / 9 : ℂ) * κ, 10 / (9 * (y : ℂ)); -κ ^ 2, (y : ℂ)⁻¹ * κ]
  let Bi₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(10 / 9 : ℂ), 0; -(10 / 9 : ℂ), 1]
  let Bi₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(10 / 9 : ℂ), -1; -(10 / 9 : ℂ), 1]
  have htr0 : (Ci₀ * Bi₀).trace = (y : ℂ)⁻¹ - 100 / 81 := by
    simp [Ci₀, Bi₀, Matrix.trace_fin_two]; ring
  have htr1 : (10 / 9 : ℂ) * (Ci₁ * Bi₁).trace =
      10 * (100 * (x : ℂ) - 90) * (9 * (x : ℂ) + 10 * (y : ℂ)) / (6561 * (y : ℂ) ^ 2) := by
    simp only [Ci₁, Bi₁, κ, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hyc]; ring
  have hterm (r c : Fin (m + 1)) :
      (block2 (sublatticeBlockCInv x y m) r c * block2 (sublatticeBlockBInv m) c r).trace =
      (if r = c then (y : ℂ)⁻¹ - 100 / 81 else 0) +
      (if (r : ℕ) < (c : ℕ) then
        (10 * (100 * (x : ℂ) - 90) * (9 * (x : ℂ) + 10 * (y : ℂ)) / (6561 * (y : ℂ) ^ 2)) *
          (-((100 * (x : ℂ)) / (81 * (y : ℂ)))) ^ ((c : ℕ) - (r : ℕ) - 1) else 0) := by
    rcases lt_trichotomy (r : ℕ) (c : ℕ) with hlt | heq | hgt
    · have hle : (r : ℕ) ≤ (c : ℕ) := by omega
      have hne : r ≠ c := fun h ↦ by subst h; omega
      have hne' : c ≠ r := hne.symm
      have hexp : (c : ℕ) - (r : ℕ) = ((c : ℕ) - (r : ℕ) - 1) + 1 := by omega
      have hci : block2 (sublatticeBlockCInv x y m) r c =
          (κ ^ ((c : ℕ) - (r : ℕ) - 1)) • Ci₁ := by
        ext a b
        simp only [block2, sublatticeBlockCInv, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        rw [ite_eq_left hle, ite_eq_right hne]
        rfl
      have hbi : block2 (sublatticeBlockBInv m) c r =
          ((10 / 9 : ℂ) ^ ((c : ℕ) - (r : ℕ))) • Bi₁ := by
        ext a b
        simp only [block2, sublatticeBlockBInv, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        rw [ite_eq_left hle, ite_eq_right hne']
        rfl
      rw [ite_eq_right hne, zero_add, ite_eq_left hlt, hci, hbi, hexp, pow_succ (10 / 9 : ℂ),
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
      calc (κ ^ ((c : ℕ) - (r : ℕ) - 1) * ((10 / 9 : ℂ) ^ ((c : ℕ) - (r : ℕ) - 1) * (10 / 9 : ℂ))) *
              (Ci₁ * Bi₁).trace
          = ((10 / 9 : ℂ) * (Ci₁ * Bi₁).trace) *
              (κ * (10 / 9 : ℂ)) ^ ((c : ℕ) - (r : ℕ) - 1) := by rw [mul_pow]; ring
        _ = (10 * (100 * (x : ℂ) - 90) * (9 * (x : ℂ) + 10 * (y : ℂ)) / (6561 * (y : ℂ) ^ 2)) *
              (-((100 * (x : ℂ)) / (81 * (y : ℂ)))) ^ ((c : ℕ) - (r : ℕ) - 1) := by
            rw [htr1]; congr 2; dsimp [κ]; field_simp [hyc]; ring
    · have hrc : r = c := Fin.ext heq
      subst hrc
      have hci : block2 (sublatticeBlockCInv x y m) r r = Ci₀ := by
        ext a b
        change (if (r : ℕ) ≤ (r : ℕ) then
          if r = r then Ci₀ else _ else 0) a b = Ci₀ a b
        rw [ite_eq_left le_rfl, ite_eq_left rfl]
      have hbi : block2 (sublatticeBlockBInv m) r r = Bi₀ := by
        ext a b
        change (if (r : ℕ) ≤ (r : ℕ) then
          if r = r then Bi₀ else _ else 0) a b = Bi₀ a b
        rw [ite_eq_left le_rfl, ite_eq_left rfl]
      rw [ite_eq_left rfl, ite_eq_right (lt_irrefl _), add_zero, hci, hbi, htr0]
    · have hnle : ¬ (r : ℕ) ≤ (c : ℕ) := by omega
      have hne : r ≠ c := fun h ↦ by subst h; omega
      have hci : block2 (sublatticeBlockCInv x y m) r c = 0 := by
        ext a b
        simp only [block2, sublatticeBlockCInv, Matrix.of_apply, Matrix.zero_apply]
        rw [ite_eq_right hnle]
        rfl
      rw [ite_eq_right hne, ite_eq_right (by omega : ¬ (r : ℕ) < (c : ℕ)), hci, Matrix.zero_mul,
        Matrix.trace_zero, add_zero]
  have hre : (sublatticeBlockCInv x y m * sublatticeBlockBInv m).trace =
      ∑ r : Fin (m + 1), ∑ c : Fin (m + 1),
        (block2 (sublatticeBlockCInv x y m) r c * block2 (sublatticeBlockBInv m) c r).trace := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Matrix.trace_sum, ← block2_mul]
    simp [Matrix.trace, block2]
  rw [hre]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdiag : (∑ r : Fin (m + 1), ∑ c : Fin (m + 1),
      if r = c then (y : ℂ)⁻¹ - 100 / 81 else (0 : ℂ)) =
      (m + 1 : ℂ) * ((y : ℂ)⁻¹ - 100 / 81) := by
    simp; ring
  have hsub : (∑ r : Fin (m + 1), ∑ c : Fin (m + 1),
      if (r : ℕ) < (c : ℕ) then
        (10 * (100 * (x : ℂ) - 90) * (9 * (x : ℂ) + 10 * (y : ℂ)) / (6561 * (y : ℂ) ^ 2)) *
          (-((100 * (x : ℂ)) / (81 * (y : ℂ)))) ^ ((c : ℕ) - (r : ℕ) - 1) else 0) =
      (10 * (100 * (x : ℂ) - 90) * (9 * (x : ℂ) + 10 * (y : ℂ)) / (6561 * (y : ℂ) ^ 2)) *
        ∑ p ∈ Finset.Icc 1 m,
          ((m + 1 - p : ℕ) : ℂ) * (-((100 * (x : ℂ)) / (81 * (y : ℂ)))) ^ (p - 1) := by
    rw [sum_lt_fin_eq_Icc m (fun p ↦
      (10 * (100 * (x : ℂ) - 90) * (9 * (x : ℂ) + 10 * (y : ℂ)) / (6561 * (y : ℂ) ^ 2)) *
        (-((100 * (x : ℂ)) / (81 * (y : ℂ)))) ^ (p - 1)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hdiag, hsub]

private def weightedAltSum (r : ℂ) (m : ℕ) : ℂ :=
  ∑ p ∈ Finset.Icc 1 m, ((m + 1 - p : ℕ) : ℂ) * (-r) ^ (p - 1)

private lemma weightedAltSum_spec (r : ℂ) (m : ℕ) :
    (r + 1) ^ 2 * weightedAltSum r m =
      (-1 : ℂ) ^ (m + 1) * r ^ (m + 1) + (m + 1 : ℂ) * r + (m : ℂ) := by
  have hgeom (k : ℕ) : (r + 1) * ∑ q ∈ Finset.range k, (-r) ^ q = 1 - (-r) ^ k := by
    induction k with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring
  induction m with
  | zero => simp [weightedAltSum]
  | succ k ih =>
    have hstep : weightedAltSum r (k + 1) =
        weightedAltSum r k + ∑ q ∈ Finset.range (k + 1), (-r) ^ q := by
      rw [weightedAltSum, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hterm : ∑ p ∈ Finset.Icc 1 k, ((k + 1 + 1 - p : ℕ) : ℂ) * (-r) ^ (p - 1) =
          weightedAltSum r k + ∑ p ∈ Finset.Icc 1 k, (-r) ^ (p - 1) := by
        rw [weightedAltSum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp' := (Finset.mem_Icc.mp hp).2
        rw [show k + 1 + 1 - p = (k + 1 - p) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
      have hrange : (∑ p ∈ Finset.Icc 1 k, (-r) ^ (p - 1)) + (-r) ^ k =
          ∑ q ∈ Finset.range (k + 1), (-r) ^ q := by
        rw [Finset.sum_range_succ]
        congr 1
        refine Finset.sum_bij (fun p _ ↦ p - 1)
          (fun p hp ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hp; omega))
          (fun p₁ hp₁ p₂ hp₂ h ↦ by
            have := (Finset.mem_Icc.mp hp₁).1; have := (Finset.mem_Icc.mp hp₂).1; omega)
          (fun q hq ↦ ⟨q + 1,
            Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hq; omega⟩, by omega⟩)
          (fun _ _ ↦ rfl)
      rw [hterm, show k + 1 + 1 - (k + 1) = 1 by omega, Nat.cast_one, one_mul,
        Nat.add_sub_cancel, add_assoc, hrange]
    rw [hstep, mul_add, ih, show (r + 1) ^ 2 * ∑ q ∈ Finset.range (k + 1), (-r) ^ q =
      (r + 1) * ((r + 1) * ∑ q ∈ Finset.range (k + 1), (-r) ^ q) by ring, hgeom (k + 1)]
    have hneg : (-r) ^ (k + 1) = (-1 : ℂ) ^ (k + 1) * r ^ (k + 1) := by
      rw [← mul_pow, neg_one_mul]
    rw [hneg, pow_succ' (-1 : ℂ) (k + 1), pow_succ' r (k + 1)]
    push_cast; ring

private lemma trace_norm_div_tendsto_atTop {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : (9 / 10 : ℝ) * y < x) (hx9 : x ≠ 9 / 10) :
    Tendsto (fun m : ℕ ↦ ‖(sublatticeBlockCInv x y m * sublatticeBlockBInv m).trace‖ /
      (2 * ((m : ℝ) + 1))) atTop atTop := by
  let r : ℝ := (100 * x) / (81 * y)
  have hr1 : 1 < r := by dsimp [r]; rw [one_lt_div (by positivity)]; linarith
  let A : ℂ :=
    10 * (100 * (x : ℂ) - 90) * (9 * (x : ℂ) + 10 * (y : ℂ)) / (6561 * (y : ℂ) ^ 2)
  have hA_ne : A ≠ 0 := by
    have h1 : (100 * (x : ℂ) - 90) ≠ 0 := fun h ↦ hx9 <| Complex.ofReal_injective <| by
      push_cast; linear_combination h / 100
    have h2 : (9 * (x : ℂ) + 10 * (y : ℂ)) ≠ 0 := fun h ↦ by
      have hr := congrArg Complex.re h; simp at hr; linarith
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hy.ne')))
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA_ne
  let c₀ : ℂ := (y : ℂ)⁻¹ - 100 / 81
  let δ : ℝ := r - 1
  have hδ : 0 < δ := sub_pos.mpr hr1
  have hr_pow (m : ℕ) (hm : 2 ≤ m) : ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2 ≤ r ^ m := by
    have had := add_pow δ (1 : ℝ) m
    rw [show δ + (1 : ℝ) = r by dsimp [δ]; ring] at had
    have hle : δ ^ 2 * (1 : ℝ) ^ (m - 2) * ((m.choose 2 : ℕ) : ℝ) ≤ r ^ m := by
      rw [had]
      exact Finset.single_le_sum (f := fun k ↦ δ ^ k * 1 ^ (m - k) * ((m.choose k : ℕ) : ℝ))
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr (show 2 < m + 1 by omega))
    have hm1_le : 1 ≤ m := by omega
    have hch : ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self m).two_dvd (by norm_num),
        Nat.cast_mul, Nat.cast_sub hm1_le, Nat.cast_one, Nat.cast_ofNat]
    simpa [hch, mul_comm] using hle
  have htr_lb (m : ℕ) (hm : 2 ≤ m) :
      ‖A‖ * (r * ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2 - ((m : ℝ) + 1) * r - m) / (r + 1) ^ 2 -
        ((m : ℝ) + 1) * ‖c₀‖ ≤
      ‖(sublatticeBlockCInv x y m * sublatticeBlockBInv m).trace‖ := by
    have htr_eq : (sublatticeBlockCInv x y m * sublatticeBlockBInv m).trace =
        ((m : ℂ) + 1) * c₀ + A * weightedAltSum (r : ℂ) m := by
      rw [trace_CInv_mul_BInv x hy.ne' m]; simp [A, c₀, weightedAltSum, r]
    have hws := weightedAltSum_spec (r : ℂ) m
    have hr1c : ((r : ℂ) + 1) ^ 2 = (((r + 1) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hws_norm : (r ^ (m + 1) - ((m : ℝ) + 1) * r - m) / (r + 1) ^ 2 ≤
        ‖weightedAltSum (r : ℂ) m‖ := by
      have hmul_norm : ‖((r : ℂ) + 1) ^ 2 * weightedAltSum (r : ℂ) m‖ =
          (r + 1) ^ 2 * ‖weightedAltSum (r : ℂ) m‖ := by
        rw [norm_mul, hr1c, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := norm_sub_norm_le ((-1 : ℂ) ^ (m + 1) * (r : ℂ) ^ (m + 1))
        (-(((m : ℂ) + 1) * (r : ℂ) + (m : ℂ)))
      rw [sub_neg_eq_add, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_neg] at h1
      have hm1_c : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      have h2 : ‖((m : ℂ) + 1) * (r : ℂ) + (m : ℂ)‖ ≤ ((m : ℝ) + 1) * r + m := by
        calc ‖((m : ℂ) + 1) * (r : ℂ) + (m : ℂ)‖
            ≤ ‖((m : ℂ) + 1) * (r : ℂ)‖ + ‖(m : ℂ)‖ := norm_add_le _ _
          _ = ((m : ℝ) + 1) * r + m := by
            rw [hm1_c, norm_mul, Complex.norm_real, Complex.norm_real, norm_natCast,
              Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have hws' : (-1 : ℂ) ^ (m + 1) * (r : ℂ) ^ (m + 1) + (((m : ℂ) + 1) * (r : ℂ) + (m : ℂ)) =
          ((r : ℂ) + 1) ^ 2 * weightedAltSum (r : ℂ) m := by
        linear_combination -hws
      rw [hws', hmul_norm] at h1
      rw [div_le_iff₀' (by positivity)]
      linarith
    have hpow_succ : r * ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2 ≤ r ^ (m + 1) := by
      have hmul := mul_le_mul_of_nonneg_left (hr_pow m hm) (by positivity : 0 ≤ r)
      have hpow : r * r ^ m = r ^ (m + 1) := by rw [pow_succ']
      linarith
    have hws_lb2 : (r * ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2 - ((m : ℝ) + 1) * r - m) /
        (r + 1) ^ 2 ≤ ‖weightedAltSum (r : ℂ) m‖ :=
      le_trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) hws_norm
    have hm1_norm : ‖((m : ℂ) + 1) * c₀‖ = ((m : ℝ) + 1) * ‖c₀‖ := by
      have hc : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri := norm_sub_norm_le (A * weightedAltSum (r : ℂ) m) (-(((m : ℂ) + 1) * c₀))
    rw [sub_neg_eq_add, norm_neg, norm_mul, hm1_norm, add_comm (A * weightedAltSum (r : ℂ) m),
      ← htr_eq] at htri
    have hmul_a : ‖A‖ * (r * ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2 - ((m : ℝ) + 1) * r - m) /
        (r + 1) ^ 2 ≤ ‖A‖ * ‖weightedAltSum (r : ℂ) m‖ := by
      rw [mul_div_assoc ‖A‖]; exact mul_le_mul_of_nonneg_left hws_lb2 hA_pos.le
    linarith
  rw [tendsto_atTop]; intro B
  let slope : ℝ := ‖A‖ * r * δ ^ 2 / (3 * (r + 1) ^ 2)
  have hslope : 0 < slope := by positivity
  let offset : ℝ := ‖A‖ * (r + 1) / (r + 1) ^ 2 + ‖c₀‖ + 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * max B 0 + offset) / slope + 2)
  rw [eventually_atTop]; refine ⟨N₀, fun m hm ↦ ?_⟩
  have hm_real : (2 * max B 0 + offset) / slope + 2 < (m : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hm)
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) < (m : ℝ) := by
      have : 0 < (2 * max B 0 + offset) / slope := by positivity
      linarith
    exact_mod_cast this.le
  have hm_pos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  have hm_m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_ratio : (2 : ℝ) / 3 * ((m : ℝ) + 1) ≤ (m : ℝ) := by linarith
  have hm1_nn : 0 ≤ (m : ℝ) - 1 := by linarith
  have hquad : slope * ((m : ℝ) + 1) * ((m : ℝ) - 1) ≤
      ‖A‖ * (r * ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2) / (r + 1) ^ 2 := by
    have hcalc : slope * ((m : ℝ) + 1) * ((m : ℝ) - 1) =
        ‖A‖ * (r * (((2 / 3 * ((m : ℝ) + 1)) * ((m : ℝ) - 1)) / 2) * δ ^ 2) / (r + 1) ^ 2 := by
      dsimp [slope]; field_simp
    rw [hcalc]
    have hstep1 : 2 / 3 * ((m : ℝ) + 1) * ((m : ℝ) - 1) / 2 ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_ratio hm1_nn) (by norm_num)
    have hstep2 : r * (2 / 3 * ((m : ℝ) + 1) * ((m : ℝ) - 1) / 2) * δ ^ 2 ≤
        r * ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep1 (by positivity)) (sq_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep2 hA_pos.le) (sq_nonneg _)
  have hlin : ‖A‖ * (((m : ℝ) + 1) * r + m) / (r + 1) ^ 2 + ((m : ℝ) + 1) * ‖c₀‖ ≤
      offset * ((m : ℝ) + 1) := by
    have h1 : ((m : ℝ) + 1) * r + m ≤ ((m : ℝ) + 1) * (r + 1) := by nlinarith
    have h2 : ‖A‖ * (((m : ℝ) + 1) * r + m) / (r + 1) ^ 2 ≤
        (‖A‖ * (r + 1) / (r + 1) ^ 2) * ((m : ℝ) + 1) := by
      rw [show (‖A‖ * (r + 1) / (r + 1) ^ 2) * ((m : ℝ) + 1) =
        ‖A‖ * (((m : ℝ) + 1) * (r + 1)) / (r + 1) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hA_pos.le) (sq_nonneg _)
    dsimp [offset]; linarith
  have hm1_gt : 2 * max B 0 < slope * ((m : ℝ) - 1) - offset := by
    rw [lt_sub_iff_add_lt, ← div_lt_iff₀' hslope]; linarith
  have htr_lb' := htr_lb m hm2
  have hsplit : ‖A‖ * (r * ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2 - ((m : ℝ) + 1) * r - m) /
      (r + 1) ^ 2 - ((m : ℝ) + 1) * ‖c₀‖ =
      ‖A‖ * (r * ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2) / (r + 1) ^ 2 -
      (‖A‖ * (((m : ℝ) + 1) * r + m) / (r + 1) ^ 2 + ((m : ℝ) + 1) * ‖c₀‖) := by ring
  rw [hsplit] at htr_lb'
  have hcomb : (slope * ((m : ℝ) - 1) - offset) * ((m : ℝ) + 1) ≤
      ‖(sublatticeBlockCInv x y m * sublatticeBlockBInv m).trace‖ := by nlinarith
  have hbig : B * (2 * ((m : ℝ) + 1)) ≤
      ‖(sublatticeBlockCInv x y m * sublatticeBlockBInv m).trace‖ := by
    calc B * (2 * ((m : ℝ) + 1))
        ≤ (2 * max B 0) * ((m : ℝ) + 1) := by have : B ≤ max B 0 := le_max_left B 0; nlinarith
      _ ≤ (slope * ((m : ℝ) - 1) - offset) * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hm1_gt.le (by positivity)
      _ ≤ ‖(sublatticeBlockCInv x y m * sublatticeBlockBInv m).trace‖ := hcomb
  exact (le_div_iff₀ hm_pos).mpr hbig

private lemma multiset_norm_sum_le (s : Multiset ℂ) : ‖s.sum‖ ≤ (s.map norm).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact norm_add_le_of_le le_rfl ih

private lemma exists_small_root_of_trace_inv {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 0 < Fintype.card n) {M M_inv : Matrix n n ℂ} (hinv : M * M_inv = 1) :
    ∃ μ ∈ M.charpoly.roots,
      μ ≠ 0 ∧ (M_inv.trace ≠ 0 → ‖μ‖ ≤ (Fintype.card n : ℝ) / ‖M_inv.trace‖) := by
  obtain ⟨hroots_ne, hsum⟩ := trace_inv_eq_sum_inv_roots_charpoly hinv
  have hsplit := IsAlgClosed.splits M.charpoly
  have hcard : M.charpoly.roots.card = Fintype.card n :=
    (Polynomial.splits_iff_card_roots.mp hsplit).trans M.charpoly_natDegree_eq_dim
  have hne_empty : M.charpoly.roots ≠ 0 := Multiset.card_pos.mp (hcard ▸ hn)
  obtain ⟨μ₀, hμ₀⟩ := Multiset.exists_mem_of_ne_zero hne_empty
  by_cases htr : M_inv.trace = 0
  · exact ⟨μ₀, hμ₀, hroots_ne μ₀ hμ₀, fun h ↦ absurd htr h⟩
  · have hlt_exists : ∃ μ ∈ M.charpoly.roots, ‖μ‖ ≤ (Fintype.card n : ℝ) / ‖M_inv.trace‖ := by
      by_contra hnot
      push Not at hnot
      have htr_pos : 0 < ‖M_inv.trace‖ := norm_pos_iff.mpr htr
      have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
      have hinv_lt : ∀ μ ∈ M.charpoly.roots, ‖μ⁻¹‖ < ‖M_inv.trace‖ / (Fintype.card n : ℝ) := by
        intro μ hμ
        have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr (hroots_ne μ hμ)
        rw [norm_inv, inv_lt_comm₀ hμ_pos (div_pos htr_pos hn_pos), inv_div]
        exact hnot μ hμ
      have hsum_lt : (M.charpoly.roots.map fun μ ↦ ‖μ⁻¹‖).sum <
          (M.charpoly.roots.map fun _ : ℂ ↦ ‖M_inv.trace‖ / (Fintype.card n : ℝ)).sum :=
        Multiset.sum_lt_sum_of_nonempty hne_empty hinv_lt
      rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard,
        mul_div_cancel₀ _ hn_pos.ne'] at hsum_lt
      have htri : ‖M_inv.trace‖ ≤ (M.charpoly.roots.map fun μ ↦ ‖μ⁻¹‖).sum := by
        rw [← hsum]
        simpa [Function.comp_def] using multiset_norm_sum_le (M.charpoly.roots.map Inv.inv)
      linarith
    obtain ⟨μ, hμ, hle⟩ := hlt_exists
    exact ⟨μ, hμ, hroots_ne μ hμ, fun _ ↦ hle⟩

theorem sublattice_neg_one_gt_exists_eigenvalues_tendsto_zero
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : (9 / 10 : ℝ) * y < x) (hx9 : x ≠ 9 / 10) :
    ∃ lam : ℕ → ℂ,
      (∀ m : ℕ, lam m ≠ 0) ∧
      (∀ m : ℕ, Module.End.HasEigenvalue
        (blockFiniteSection (sublatticeModelSymbol (-1) x y) m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) (lam m)) ∧
      (∀ m : ℕ, Module.End.HasEigenvalue
        (blockFiniteSection (sublatticeModelSymbol (-1) x y) m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) (-lam m)) ∧
      Tendsto lam atTop (𝓝 0) := by
  have hprod_inv (m : ℕ) :
      (sublatticeBlockB m * sublatticeBlockC x y m) *
        (sublatticeBlockCInv x y m * sublatticeBlockBInv m) = 1 := by
    calc (sublatticeBlockB m * sublatticeBlockC x y m) *
          (sublatticeBlockCInv x y m * sublatticeBlockBInv m)
        = sublatticeBlockB m * (sublatticeBlockC x y m * sublatticeBlockCInv x y m) *
            sublatticeBlockBInv m := by simp only [Matrix.mul_assoc]
      _ = sublatticeBlockB m * 1 * sublatticeBlockBInv m := by
          rw [sublatticeBlockC_mul_inv x hy.ne' m]
      _ = 1 := by rw [Matrix.mul_one, sublatticeBlockB_mul_inv m]
  have hcard (m : ℕ) : Fintype.card (Fin (m + 1) × Fin 2) = 2 * (m + 1) := by simp [mul_comm]
  let chooseMu (m : ℕ) : ℂ :=
    Classical.choose (exists_small_root_of_trace_inv (by rw [hcard]; positivity) (hprod_inv m))
  have hMu_spec (m : ℕ) :
      chooseMu m ∈ (sublatticeBlockB m * sublatticeBlockC x y m).charpoly.roots ∧
      chooseMu m ≠ 0 ∧ ((sublatticeBlockCInv x y m * sublatticeBlockBInv m).trace ≠ 0 →
        ‖chooseMu m‖ ≤ (2 * ((m : ℝ) + 1)) /
          ‖(sublatticeBlockCInv x y m * sublatticeBlockBInv m).trace‖) := by
    simpa [chooseMu, hcard] using
      Classical.choose_spec (exists_small_root_of_trace_inv
        (by rw [hcard]; positivity) (hprod_inv m))
  let lam : ℕ → ℂ := fun m ↦ Complex.sqrt (chooseMu m)
  refine ⟨lam, fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_, ?_⟩
  · intro h0
    have hsq := Complex.sq_sqrt (chooseMu m)
    rw [show Complex.sqrt (chooseMu m) = lam m from rfl, h0, zero_pow two_ne_zero] at hsq
    exact (hMu_spec m).2.1 hsq.symm
  · rw [← toEuclideanLin_sublatticeNegOneGenFiniteMatrix,
      Module.End.hasEigenvalue_iff_isRoot_charpoly,
      show Matrix.toEuclideanLin (sublatticeNegOneGenFiniteMatrix x y m) =
        Matrix.toLin (EuclideanSpace.basisFun (Fin (m + 1) × Fin 4) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin (m + 1) × Fin 4) ℂ).toBasis
          (sublatticeNegOneGenFiniteMatrix x y m) from rfl,
      Matrix.charpoly_toLin, ← Matrix.charpoly_reindex (splitOrbitalEquiv m),
      reindex_sublatticeNegOneGenFiniteMatrix, charpoly_fromBlocks_zero, Polynomial.IsRoot.def,
      Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, Complex.sq_sqrt]
    exact (Polynomial.mem_roots
      (sublatticeBlockB m * sublatticeBlockC x y m).charpoly_monic.ne_zero).mp (hMu_spec m).1
  · rw [← toEuclideanLin_sublatticeNegOneGenFiniteMatrix,
      Module.End.hasEigenvalue_iff_isRoot_charpoly,
      show Matrix.toEuclideanLin (sublatticeNegOneGenFiniteMatrix x y m) =
        Matrix.toLin (EuclideanSpace.basisFun (Fin (m + 1) × Fin 4) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin (m + 1) × Fin 4) ℂ).toBasis
          (sublatticeNegOneGenFiniteMatrix x y m) from rfl,
      Matrix.charpoly_toLin, ← Matrix.charpoly_reindex (splitOrbitalEquiv m),
      reindex_sublatticeNegOneGenFiniteMatrix, charpoly_fromBlocks_zero, Polynomial.IsRoot.def,
      Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, neg_sq, Complex.sq_sqrt]
    exact (Polynomial.mem_roots
      (sublatticeBlockB m * sublatticeBlockC x y m).charpoly_monic.ne_zero).mp (hMu_spec m).1
  · have htop := trace_norm_div_tendsto_atTop hx hy hxy hx9
    have htend : Tendsto (fun m : ℕ ↦ (2 * ((m : ℝ) + 1)) /
        ‖(sublatticeBlockCInv x y m * sublatticeBlockBInv m).trace‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp htop
    have hnorm_sq : Tendsto (fun m : ℕ ↦ ‖lam m‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ htend
      have hev : ∀ᶠ m : ℕ in atTop,
          1 < ‖(sublatticeBlockCInv x y m * sublatticeBlockBInv m).trace‖ /
            (2 * ((m : ℝ) + 1)) := htop.eventually (eventually_gt_atTop 1)
      filter_upwards [hev] with m hm
      have htr_ne : (sublatticeBlockCInv x y m * sublatticeBlockBInv m).trace ≠ 0 := by
        intro h0; rw [h0, norm_zero, zero_div] at hm; linarith
      rw [← norm_pow, Complex.sq_sqrt]
      exact (hMu_spec m).2.2 htr_ne
    have hnorm : Tendsto (fun m : ℕ ↦ ‖lam m‖) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

end UndeformedZeroConvergingEigenvalues

section AdiabaticDeformation

private def adiabaticStage1 (x y s : ℝ) (t : UnitAddCircle) : Matrix (Fin 2) (Fin 2) ℂ :=
  let u : ℝ := 4 * s
  !![-(9 / 10 : ℂ), fourier (T := 1) (-1) t;
     (((1 - u) * x + u : ℝ) : ℂ), (((1 - u) * y + u : ℝ) : ℂ)]

private def adiabaticStage2 (s : ℝ) (t : UnitAddCircle) : Matrix (Fin 2) (Fin 2) ℂ :=
  let u : ℝ := 4 * s - 1
  !![-(9 / 10 : ℂ) * ((1 - u : ℝ) : ℂ), fourier (T := 1) (-1) t; 1, ((1 - u : ℝ) : ℂ)]

private def adiabaticU (u : ℝ) (t : UnitAddCircle) : Matrix (Fin 2) (Fin 2) ℂ :=
  let w : ℂ := ((Real.sqrt (u * (1 - u)) : ℝ) : ℂ)
  let e1 : ℂ := fourier (T := 1) 1 t
  let em1 : ℂ := fourier (T := 1) (-1) t
  !![((1 - u : ℝ) : ℂ) + (u : ℂ) * e1, -w * (1 - e1);
     w * (1 - em1), ((1 - u : ℝ) : ℂ) + (u : ℂ) * em1]

private def adiabaticStage3 (s : ℝ) (t : UnitAddCircle) : Matrix (Fin 2) (Fin 2) ℂ :=
  adiabaticU (4 * s - 2) t * !![0, fourier (T := 1) (-1) t; 1, 0]

private def adiabaticStage4 (s : ℝ) (t : UnitAddCircle) : Matrix (Fin 2) (Fin 2) ℂ :=
  let u : ℝ := 4 * s - 3
  !![(9 / 10 : ℂ) * ((u : ℝ) : ℂ), 1; fourier (T := 1) (-1) t, ((u : ℝ) : ℂ)]

private def lowerBlockRaw (x y : ℝ) (p : ℝ × UnitAddCircle) : Matrix (Fin 2) (Fin 2) ℂ :=
  if p.1 ≤ 1 / 4 then adiabaticStage1 x y p.1 p.2
  else if p.1 ≤ 1 / 2 then adiabaticStage2 p.1 p.2
  else if p.1 ≤ 3 / 4 then adiabaticStage3 p.1 p.2
  else adiabaticStage4 p.1 p.2

private lemma fourier_one_mul_neg_one (t : UnitAddCircle) :
    (fourier (T := 1) 1 t : ℂ) * (fourier (T := 1) (-1) t : ℂ) = 1 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (r : ℂ) / ((1 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (r : ℂ) / ((1 : ℝ) : ℂ) = 0 := by
    push_cast; ring
  rw [hexp, Complex.exp_zero]

private lemma fourier_neg_one_eq_star_one (t : UnitAddCircle) :
    (fourier (T := 1) (-1) t : ℂ) = star (fourier (T := 1) 1 t : ℂ) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [fourier_coe_apply, fourier_coe_apply]
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (r : ℂ) / ((1 : ℝ) : ℂ) =
      ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (r : ℂ) / ((1 : ℝ) : ℂ) =
      -(((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, h2, RCLike.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

private lemma continuous_lowerBlockRaw (x y : ℝ) : Continuous (lowerBlockRaw x y) := by
  have hc1 : Continuous (fun p : ℝ × UnitAddCircle ↦ adiabaticStage1 x y p.1 p.2) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp [adiabaticStage1] <;> fun_prop
  have hc2 : Continuous (fun p : ℝ × UnitAddCircle ↦ adiabaticStage2 p.1 p.2) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp [adiabaticStage2] <;> fun_prop
  have hc3 : Continuous (fun p : ℝ × UnitAddCircle ↦ adiabaticStage3 p.1 p.2) := by
    have hU : Continuous (fun p : ℝ × UnitAddCircle ↦ adiabaticU (4 * p.1 - 2) p.2) := by
      refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> dsimp [adiabaticU] <;> fun_prop
    have hM : Continuous (fun p : ℝ × UnitAddCircle ↦
        (!![0, fourier (T := 1) (-1) p.2; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by
      refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop
    exact hU.mul hM
  have hc4 : Continuous (fun p : ℝ × UnitAddCircle ↦ adiabaticStage4 p.1 p.2) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp [adiabaticStage4] <;> fun_prop
  have h12 : ∀ p : ℝ × UnitAddCircle, p.1 = 1 / 4 →
      adiabaticStage1 x y p.1 p.2 = adiabaticStage2 p.1 p.2 := fun p hp ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [adiabaticStage1, adiabaticStage2, hp]
  have h23 : ∀ p : ℝ × UnitAddCircle, p.1 = 1 / 2 →
      adiabaticStage2 p.1 p.2 = adiabaticStage3 p.1 p.2 := fun p hp ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [adiabaticStage2, adiabaticStage3, adiabaticU, hp, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num
  have h34 : ∀ p : ℝ × UnitAddCircle, p.1 = 3 / 4 →
      adiabaticStage3 p.1 p.2 = adiabaticStage4 p.1 p.2 := fun p hp ↦ by
    have h01 : adiabaticStage3 p.1 p.2 0 1 = adiabaticStage4 p.1 p.2 0 1 := by
      have hmul := fourier_one_mul_neg_one p.2
      simp only [adiabaticStage3, adiabaticStage4, adiabaticU, hp, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [show (4 : ℝ) * (3 / 4) - 2 = 1 by norm_num,
        show ((1 - (1 : ℝ) : ℝ) : ℂ) = 0 by norm_num, show ((1 : ℝ) : ℂ) = 1 by norm_num,
        show ((Real.sqrt (1 * (1 - 1)) : ℝ) : ℂ) = 0 by norm_num]
      linear_combination hmul
    ext i j; fin_cases i <;> fin_cases j
    · simp [adiabaticStage3, adiabaticStage4, adiabaticU, hp, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    · exact h01
    · simp only [adiabaticStage3, adiabaticStage4, adiabaticU, hp, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_zero]; norm_num
    · simp [adiabaticStage3, adiabaticStage4, adiabaticU, hp, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
  refine Continuous.if_le hc1 (Continuous.if_le hc2 (Continuous.if_le hc3 hc4
    continuous_fst continuous_const h34) continuous_fst continuous_const
    (fun p hp ↦ by rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h)]; exact h23 p hp))
    continuous_fst continuous_const
    (fun p hp ↦ by rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h)]; exact h12 p hp)

/-- Continuous 4-stage sublattice-symmetric Bloch Hamiltonian path deforming
`sublatticeModelSymbol (-1) x y` (`s = 0`) to a pointwise Hermitian Hamiltonian (`s = 1`). -/
def sublatticeAdiabaticPath (x y : ℝ) :
    unitInterval → C(UnitAddCircle, Matrix (Fin 4) (Fin 4) ℂ) :=
  fun s ↦ sublatticeOffDiagSymbol sublatticeUpperBlock
    { toFun := fun t ↦ lowerBlockRaw x y (s.1, t)
      continuous_toFun :=
        (continuous_lowerBlockRaw x y).comp (continuous_const.prodMk continuous_id) }

private def lowerBlockPath (x y : ℝ) (s : unitInterval) :
    C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ) where
  toFun := fun t ↦ lowerBlockRaw x y (s.1, t)
  continuous_toFun := (continuous_lowerBlockRaw x y).comp (continuous_const.prodMk continuous_id)

private lemma sublatticeAdiabaticPath_eq_lower (x y : ℝ) (s : unitInterval) :
    sublatticeAdiabaticPath x y s =
      sublatticeOffDiagSymbol sublatticeUpperBlock (lowerBlockPath x y s) := rfl

private lemma norm_fourier_unit_adiabatic (k : ℤ) (t : UnitAddCircle) :
    ‖(fourier (T := 1) k t : ℂ)‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

private lemma lowerBlockRaw_det_ne_zero {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : (9 / 10 : ℝ) * y < x)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : UnitAddCircle) :
    (lowerBlockRaw x y (s, t)).det ≠ 0 := by
  dsimp only [lowerBlockRaw]
  split_ifs with h1 h2 h3
  · let u : ℝ := 4 * s
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have h1u : 0 ≤ 1 - u := by linarith
    let xt : ℝ := (1 - u) * x + u
    let yt : ℝ := (1 - u) * y + u
    have hxt : 0 < xt := by
      dsimp [xt]; nlinarith [mul_nonneg h1u hx.le]
    have hyt : 0 < yt := by
      dsimp [yt]; nlinarith [mul_nonneg h1u hy.le]
    have hgap : (9 / 10 : ℝ) * yt < xt := by
      dsimp [xt, yt]
      rcases eq_or_lt_of_le h1u with h1u0 | h1upos
      · have hu_eq : u = 1 := by linarith
        rw [hu_eq]; norm_num
      · nlinarith
    intro hd
    rw [Matrix.det_fin_two] at hd
    simp only [adiabaticStage1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] at hd
    have heq : (xt : ℂ) * fourier (T := 1) (-1) t = -((9 / 10 : ℂ) * (yt : ℂ)) := by
      linear_combination -hd
    have hnorm := congrArg norm heq
    rw [norm_mul, norm_fourier_unit_adiabatic, mul_one, norm_neg, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hxt.le, Real.norm_of_nonneg hyt.le,
      show ‖(9 / 10 : ℂ)‖ = (9 / 10 : ℝ) by norm_num] at hnorm
    linarith
  · let u : ℝ := 4 * s - 1
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    intro hd
    rw [Matrix.det_fin_two] at hd
    simp only [adiabaticStage2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at hd
    have heq : fourier (T := 1) (-1) t = -(9 / 10 : ℂ) * ((1 - u : ℝ) : ℂ) ^ 2 := by
      linear_combination -hd
    have hnorm := congrArg norm heq
    rw [norm_fourier_unit_adiabatic, norm_mul, norm_neg,
      show ‖(9 / 10 : ℂ)‖ = (9 / 10 : ℝ) by norm_num, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)] at hnorm
    have hsq : (1 - u) ^ 2 ≤ 1 := by nlinarith
    linarith
  · let u : ℝ := 4 * s - 2
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hU : (adiabaticU u t).det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [adiabaticU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hsq : (((Real.sqrt (u * (1 - u)) : ℝ) : ℂ)) ^ 2 = (u : ℂ) * (1 - (u : ℂ)) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg hu0 (by linarith))]
        push_cast; rfl
      have hfou := fourier_one_mul_neg_one t
      calc (((1 - u : ℝ) : ℂ) + (u : ℂ) * fourier (T := 1) 1 t) *
              (((1 - u : ℝ) : ℂ) + (u : ℂ) * fourier (T := 1) (-1) t) -
            (-((Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * (1 - fourier (T := 1) 1 t)) *
              (((Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * (1 - fourier (T := 1) (-1) t))
          = ((1 - u : ℝ) : ℂ) ^ 2 +
              ((u : ℂ) * (1 - (u : ℂ))) * ((fourier (T := 1) 1 t : ℂ) +
                fourier (T := 1) (-1) t) +
              (u : ℂ) ^ 2 * ((fourier (T := 1) 1 t : ℂ) * fourier (T := 1) (-1) t) +
              (((Real.sqrt (u * (1 - u)) : ℝ) : ℂ)) ^ 2 *
                (1 - (fourier (T := 1) 1 t : ℂ) - fourier (T := 1) (-1) t +
                  (fourier (T := 1) 1 t : ℂ) * fourier (T := 1) (-1) t) := by push_cast; ring
        _ = ((1 - u : ℝ) : ℂ) ^ 2 + 2 * ((u : ℂ) * (1 - (u : ℂ))) + (u : ℂ) ^ 2 := by
            rw [hsq, hfou]; ring
        _ = 1 := by push_cast; ring
    have hM : (!![0, (fourier (T := 1) (-1) t : ℂ); 1, 0]).det =
        -fourier (T := 1) (-1) t := by rw [Matrix.det_fin_two]; simp
    rw [adiabaticStage3, Matrix.det_mul, hU, hM, one_mul, neg_ne_zero]
    exact fourier_apply_ne_zero (-1) t
  · let u : ℝ := 4 * s - 3
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    intro hd
    rw [Matrix.det_fin_two] at hd
    simp only [adiabaticStage4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul] at hd
    have heq : fourier (T := 1) (-1) t = (9 / 10 : ℂ) * ((u : ℝ) : ℂ) ^ 2 := by
      linear_combination -hd
    have hnorm := congrArg norm heq
    rw [norm_fourier_unit_adiabatic, norm_mul,
      show ‖(9 / 10 : ℂ)‖ = (9 / 10 : ℝ) by norm_num, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hu0] at hnorm
    have hsq : u ^ 2 ≤ 1 := by nlinarith
    linarith

private lemma winding_lowerBlockPath {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : (9 / 10 : ℝ) * y < x) (s : unitInterval) :
    circleWindingNumber (detContinuousMap (lowerBlockPath x y s)) = -1 := by
  let u : Set.Icc (0 : ℝ) s.1 → (C(UnitAddCircle, ℂ))ˣ := fun r ↦
    { val := detContinuousMap (lowerBlockPath x y ⟨r.1, r.2.1, r.2.2.trans s.2.2⟩)
      inv := ⟨fun t ↦ ((lowerBlockRaw x y (r.1, t)).det)⁻¹,
        ((continuous_lowerBlockRaw x y).comp
          (continuous_const.prodMk continuous_id)).matrix_det.inv₀
          (fun t ↦ lowerBlockRaw_det_ne_zero hx hy hxy r.2.1 (r.2.2.trans s.2.2) t)⟩
      val_inv := by
        ext t
        exact mul_inv_cancel₀ (lowerBlockRaw_det_ne_zero hx hy hxy r.2.1 (r.2.2.trans s.2.2) t)
      inv_val := by
        ext t
        exact inv_mul_cancel₀ (lowerBlockRaw_det_ne_zero hx hy hxy r.2.1 (r.2.2.trans s.2.2) t) }
  have hcont : Continuous (fun p : Set.Icc (0 : ℝ) s.1 × UnitAddCircle ↦
      (lowerBlockRaw x y (p.1.1, p.2)).det) :=
    ((continuous_lowerBlockRaw x y).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).matrix_det
  have hu : Continuous u := Units.continuous_iff.mpr
    ⟨ContinuousMap.continuous_of_continuous_uncurry _ hcont,
      ContinuousMap.continuous_of_continuous_uncurry _
        (hcont.inv₀ fun p ↦ lowerBlockRaw_det_ne_zero hx hy hxy p.1.2.1 (p.1.2.2.trans s.2.2) p.2)⟩
  have hpre : PreconnectedSpace (Set.Icc (0 : ℝ) s.1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hconst := congrFun (IsLocallyConstant.eq_const
    (isLocallyConstant_circleWindingNumber.comp_continuous hu)
    ⟨0, Set.left_mem_Icc.mpr s.2.1⟩) ⟨s.1, Set.right_mem_Icc.mpr s.2.1⟩
  have h0 : (u ⟨0, Set.left_mem_Icc.mpr s.2.1⟩ : C(UnitAddCircle, ℂ)) =
      detContinuousMap (sublatticeLowerBlock (-1) x y) := by
    ext t
    change (lowerBlockRaw x y (0, t)).det = (sublatticeLowerBlock (-1) x y t).det
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowerBlockRaw, adiabaticStage1, sublatticeLowerBlock_apply]
  have hs : (u ⟨s.1, Set.right_mem_Icc.mpr s.2.1⟩ : C(UnitAddCircle, ℂ)) =
      detContinuousMap (lowerBlockPath x y s) := by ext t; rfl
  change circleWindingNumber (u ⟨s.1, Set.right_mem_Icc.mpr s.2.1⟩ : C(UnitAddCircle, ℂ)) = -1
  change (circleWindingNumber ∘ (fun x : (C(UnitAddCircle, ℂ))ˣ ↦ (x : C(UnitAddCircle, ℂ))))
    (u ⟨s.1, Set.right_mem_Icc.mpr s.2.1⟩) =
    (circleWindingNumber ∘ (fun x : (C(UnitAddCircle, ℂ))ˣ ↦ (x : C(UnitAddCircle, ℂ))))
      (u ⟨0, Set.left_mem_Icc.mpr s.2.1⟩) at hconst
  dsimp [Function.comp_def] at hconst
  rw [hconst, h0]
  exact winding_sublatticeLowerBlock_gt (-1) hy.le hxy

private lemma lowerBlockPath_one_eq_star (x y : ℝ) :
    lowerBlockPath x y 1 = star sublatticeUpperBlock := by
  ext t i j
  have hstar := fourier_neg_one_eq_star_one t
  have h1 : (lowerBlockPath x y 1) t = adiabaticStage4 1 t := by
    change lowerBlockRaw x y ((1 : ℝ), t) = adiabaticStage4 1 t
    dsimp only [lowerBlockRaw]
    rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num),
      ite_eq_right_iff.mpr (by norm_num)]
  rw [ContinuousMap.star_apply, Matrix.star_apply, h1]
  fin_cases i <;> fin_cases j
  · simp [adiabaticStage4, sublatticeUpperBlock_apply]; norm_num
  · simp [adiabaticStage4, sublatticeUpperBlock_apply]
  · simp only [adiabaticStage4, sublatticeUpperBlock_apply, Matrix.of_apply, Matrix.cons_val',
      ↓reduceIte, RCLike.star_def]
    exact hstar
  · simp [adiabaticStage4, sublatticeUpperBlock_apply]; norm_num

theorem sublattice_neg_one_adiabatic_hermitian_deformation
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : (9 / 10 : ℝ) * y < x) :
    Continuous (fun p : unitInterval × UnitAddCircle ↦ sublatticeAdiabaticPath x y p.1 p.2) ∧
    sublatticeAdiabaticPath x y 0 = sublatticeModelSymbol (-1) x y ∧
    (∀ t : UnitAddCircle, (sublatticeAdiabaticPath x y 1 t).IsHermitian) ∧
    (∀ (s : unitInterval) (t : UnitAddCircle),
      sublatticeSigmaZ 2 * sublatticeAdiabaticPath x y s t * sublatticeSigmaZ 2 =
        -sublatticeAdiabaticPath x y s t) ∧
    (∀ (s : unitInterval) (t : UnitAddCircle), (sublatticeAdiabaticPath x y s t).det ≠ 0) ∧
    (∀ s : unitInterval,
      circleWindingNumber (detContinuousMap (sublatticeAdiabaticPath x y s)) = 0) := by
  have hcont_low : Continuous (lowerBlockPath x y) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      ((continuous_lowerBlockRaw x y).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hcont : Continuous (fun p : unitInterval × UnitAddCircle ↦
      sublatticeAdiabaticPath x y p.1 p.2) :=
    continuous_eval.comp
      (((continuous_sublatticeOffDiagSymbol_right sublatticeUpperBlock).comp hcont_low).prodMap
        continuous_id)
  have hs0 : sublatticeAdiabaticPath x y 0 = sublatticeModelSymbol (-1) x y := by
    have hlow0 : lowerBlockPath x y 0 = sublatticeLowerBlock (-1) x y := by
      ext t i j
      fin_cases i <;> fin_cases j <;> simp [lowerBlockPath, lowerBlockRaw, adiabaticStage1]
    rw [sublatticeAdiabaticPath_eq_lower, hlow0, ← sublatticeModelSymbol_eq_offDiag]
  have hs1 : ∀ t : UnitAddCircle, (sublatticeAdiabaticPath x y 1 t).IsHermitian := fun t ↦ by
    rw [Matrix.IsHermitian, sublatticeAdiabaticPath_eq_lower, lowerBlockPath_one_eq_star]
    change (sublatticeOffDiagSymbol sublatticeUpperBlock (star sublatticeUpperBlock) t)ᴴ =
      sublatticeOffDiagSymbol sublatticeUpperBlock (star sublatticeUpperBlock) t
    change star (sublatticeOffDiagSymbol sublatticeUpperBlock (star sublatticeUpperBlock) t) = _
    have hst := congrArg (fun M : C(UnitAddCircle, Matrix (Fin 4) (Fin 4) ℂ) ↦ M t)
      (star_sublatticeOffDiagSymbol sublatticeUpperBlock (star sublatticeUpperBlock))
    simpa [ContinuousMap.star_apply, star_star] using hst
  have hsym : ∀ (s : unitInterval) (t : UnitAddCircle),
      sublatticeSigmaZ 2 * sublatticeAdiabaticPath x y s t * sublatticeSigmaZ 2 =
        -sublatticeAdiabaticPath x y s t := fun s t ↦
    sublatticeOffDiagSymbol_sublatticeSymmetry sublatticeUpperBlock (lowerBlockPath x y s) t
  have hdet : ∀ (s : unitInterval) (t : UnitAddCircle),
      (sublatticeAdiabaticPath x y s t).det ≠ 0 := fun s t ↦ by
    rw [sublatticeAdiabaticPath_eq_lower, det_sublatticeOffDiagSymbol_two]
    exact mul_ne_zero (sublatticeUpperBlock_det_ne_zero t)
      (lowerBlockRaw_det_ne_zero hx hy hxy s.2.1 s.2.2 t)
  have hwind : ∀ s : unitInterval,
      circleWindingNumber (detContinuousMap (sublatticeAdiabaticPath x y s)) = 0 := fun s ↦ by
    have hmul : detContinuousMap (sublatticeAdiabaticPath x y s) =
        detContinuousMap sublatticeUpperBlock * detContinuousMap (lowerBlockPath x y s) := by
      ext t; simp [sublatticeAdiabaticPath_eq_lower, det_sublatticeOffDiagSymbol_two]
    rw [hmul, circleWindingNumber_mul sublatticeUpperBlock_det_ne_zero
      (fun t ↦ lowerBlockRaw_det_ne_zero hx hy hxy s.2.1 s.2.2 t),
      winding_sublatticeUpperBlock, winding_lowerBlockPath hx hy hxy s]
    norm_num
  exact ⟨hcont, hs0, hs1, hsym, hdet, hwind⟩

theorem sublattice_neg_one_deformed_hermitian_zero_eigenmodes
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : (9 / 10 : ℝ) * y < x) :
    let A₁ := sublatticeAdiabaticPath x y 1
    let H : ∀ m : ℕ, EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →L[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4) := fun m ↦ blockFiniteSection A₁ m
    (∀ m : ℕ, IsSelfAdjoint (H m)) ∧
    splittingNullity A₁ = 2 ∧
    ∃ (lam₁ lam₂ : ℕ → ℝ)
      (u₁ u₂ : ∀ m : ℕ, EuclideanSpace ℂ (Fin (m + 1) × Fin 4)),
      (∀ m : ℕ, ‖u₁ m‖ = 1 ∧ ‖u₂ m‖ = 1 ∧ ⟪u₁ m, u₂ m⟫_ℂ = 0) ∧
      (∀ m : ℕ, (H m : EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) (u₁ m) = (lam₁ m : ℂ) • u₁ m ∧
        Module.End.HasEigenvalue (H m : EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) (lam₁ m : ℂ)) ∧
      (∀ m : ℕ, (H m : EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) (u₂ m) = (lam₂ m : ℂ) • u₂ m ∧
        Module.End.HasEigenvalue (H m : EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) (lam₂ m : ℂ)) ∧
      Tendsto lam₁ atTop (𝓝 0) ∧ Tendsto lam₂ atTop (𝓝 0) := by
  intro A₁ H
  obtain ⟨-, -, hHerm, -, hDetAll, -⟩ :=
    sublattice_neg_one_adiabatic_hermitian_deformation hx hy hxy
  have hDet : ∀ t : UnitAddCircle, (A₁ t).det ≠ 0 := hDetAll 1
  have hadj (m : ℕ) : (H m).adjoint = H m := by
    have hstar : star A₁ = A₁ := by
      ext t i j; exact congrFun (congrFun (hHerm t).eq i) j
    dsimp [H]; rw [adjoint_blockFiniteSection, hstar]
  have hSelf : ∀ m : ℕ, IsSelfAdjoint (H m) := fun m ↦ hadj m
  have hSplit : splittingNullity A₁ = 2 := by
    have hStarDet : ∀ t : UnitAddCircle, (star sublatticeUpperBlock t).det ≠ 0 := fun t ↦ by
      change (sublatticeUpperBlock t)ᴴ.det ≠ 0
      rw [Matrix.det_conjTranspose]
      exact star_ne_zero.mpr (sublatticeUpperBlock_det_ne_zero t)
    have hStarSplit : splittingNullity (star sublatticeUpperBlock) = 1 := by
      have h := multiband_splittingNullity_adjoint_eq sublatticeUpperBlock_det_ne_zero
      rw [adjoint_continuousBlockToeplitz, adjoint_continuousBlockToeplitz,
        ← reflectedSymbol_star, ← splittingNullity_def, splittingNullity_sublatticeUpperBlock] at h
      exact h.symm
    change splittingNullity (sublatticeAdiabaticPath x y 1) = 2
    rw [sublatticeAdiabaticPath_eq_lower, lowerBlockPath_one_eq_star,
      splittingNullity_sublatticeOffDiagSymbol sublatticeUpperBlock_det_ne_zero hStarDet,
      splittingNullity_sublatticeUpperBlock, hStarSplit]
  have hSym : ∀ m : ℕ, (H m : EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin (m + 1) × Fin 4)).IsSymmetric := fun m u v ↦ by
    change ⟪H m u, v⟫_ℂ = ⟪u, H m v⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj m]
  let N (m : ℕ) : ℕ := Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin 4))
  have hN (m : ℕ) : N m = (m + 1) * 4 := by
    dsimp [N]; rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let π : ∀ m : ℕ, Fin (N m) ≃ Fin (N m) := fun m ↦
    Classical.choose (singularValues_hermitian_eq_abs_eigenvalues (hSym m)).2
  have hπ (m : ℕ) : ∀ k : Fin (N m),
      (H m : EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4)).singularValues k =
        |(hSym m).eigenvalues rfl (π m k)| :=
    (Classical.choose_spec (singularValues_hermitian_eq_abs_eigenvalues (hSym m)).2).2
  let k₀ (m : ℕ) : Fin (N m) := ⟨N m - 1 - 0, by rw [hN m]; omega⟩
  let k₁ (m : ℕ) : Fin (N m) := ⟨N m - 1 - 1, by rw [hN m]; omega⟩
  have hk_ne (m : ℕ) : π m (k₀ m) ≠ π m (k₁ m) := by
    refine (π m).injective.ne fun h ↦ ?_
    have hv := congrArg Fin.val h
    dsimp [k₀, k₁] at hv
    rw [hN m] at hv; omega
  let lam₁ : ℕ → ℝ := fun m ↦ (hSym m).eigenvalues rfl (π m (k₀ m))
  let lam₂ : ℕ → ℝ := fun m ↦ (hSym m).eigenvalues rfl (π m (k₁ m))
  let u₁ : ∀ m : ℕ, EuclideanSpace ℂ (Fin (m + 1) × Fin 4) :=
    fun m ↦ (hSym m).eigenvectorBasis rfl (π m (k₀ m))
  let u₂ : ∀ m : ℕ, EuclideanSpace ℂ (Fin (m + 1) × Fin 4) :=
    fun m ↦ (hSym m).eigenvectorBasis rfl (π m (k₁ m))
  refine ⟨hSelf, hSplit, lam₁, lam₂, u₁, u₂, fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_, ?_, ?_⟩
  · have horth := ((hSym m).eigenvectorBasis rfl).orthonormal
    refine ⟨horth.1 _, horth.1 _, ?_⟩
    rw [(orthonormal_iff_ite.mp horth) (π m (k₀ m)) (π m (k₁ m)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hk_ne m))]
  · exact ⟨(hSym m).apply_eigenvectorBasis rfl _, (hSym m).hasEigenvalue_eigenvalues rfl _⟩
  · exact ⟨(hSym m).apply_eigenvectorBasis rfl _, (hSym m).hasEigenvalue_eigenvalues rfl _⟩
  · have ht0 := (k_splitting_theorem hDet).2.1 0 (by rw [hSplit]; omega)
    have habs : Tendsto (fun m : ℕ ↦ |lam₁ m|) atTop (𝓝 0) :=
      ht0.congr fun m ↦ by dsimp only [lam₁, H]; exact hπ m (k₀ m)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  · have ht1 := (k_splitting_theorem hDet).2.1 1 (by rw [hSplit]; omega)
    have habs : Tendsto (fun m : ℕ ↦ |lam₂ m|) atTop (𝓝 0) :=
      ht1.congr fun m ↦ by dsimp only [lam₂, H]; exact hπ m (k₁ m)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

/-- At `x = 9 / 10` (`α = -1`) and `y > 0`, no sequence of open-boundary eigenvalues converges to
`0` as `m → ∞`, since every eigenvalue has modulus `√y > 0` or `9 / 10 > 0`. -/
theorem sublattice_neg_one_fineTuned_no_eigenvalues_tendsto_zero
    {y : ℝ} (hy : 0 < y) (lam : ℕ → ℂ)
    (hlam : ∀ m : ℕ, Module.End.HasEigenvalue
      (blockFiniteSection (sublatticeModelSymbol (-1) (9 / 10) y) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) (lam m)) :
    ¬Tendsto lam atTop (𝓝 0) := by
  intro ht
  let c : ℝ := min (Real.sqrt y) (9 / 10)
  have hc : 0 < c := lt_min (Real.sqrt_pos.mpr hy) (by norm_num)
  have hnorm_ge (m : ℕ) : c ≤ ‖lam m‖ := by
    have heig := (sublattice_neg_one_fineTuned_eigenvalue_iff hy.le m (lam m)).mp (hlam m)
    rcases heig with h | h | h | h <;> rw [h]
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg y)]; exact min_le_left _ _
    · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg y)]
      exact min_le_left _ _
    · rw [norm_mul, Complex.norm_I, mul_one, show ‖(9 / 10 : ℂ)‖ = (9 / 10 : ℝ) by norm_num]
      exact min_le_right _ _
    · rw [norm_neg, norm_mul, Complex.norm_I, mul_one,
        show ‖(9 / 10 : ℂ)‖ = (9 / 10 : ℝ) by norm_num]; exact min_le_right _ _
  have hnorm_lim : Tendsto (fun m : ℕ ↦ ‖lam m‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp ht
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm_lim hnorm_ge]

end AdiabaticDeformation

end Papers.arxiv_2405_09728

end
end
