module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v2, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.CompletePick
public import PaperLib.Analysis.ReproducingKernel.Holomorphic
public import PaperLib.Analysis.ReproducingKernel.Leech
public import PaperLib.Analysis.ReproducingKernel.Multipliers
public import Papers.arxiv_2405_16319.Defs

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# General Necessary Conditions for Complete Pick Pairs

This module establishes the general necessary conditions for a pair of scalar reproducing kernels
`(k, ℓ)` to satisfy the complete Pick property from McCullough and Tsikalas, *"The complete Pick
property for pairs of kernels and Shimorin's factorization"* (`arXiv:2405.16319v2`):

1. **Shimorin's factorization necessity**: `diag_ne_zero_of_isCompletePickPair` and
   `exists_posSemidef_mul_of_isCompletePickPair'`, establishing `ℓ = k * g` for some
   positive-semidefinite kernel `g`.
2. **Schur-complement and finite zero-set preservation**: `isCompletePickPair_schurKernel`,
   `isCompletePickPair_schurKernel_any`, `isCompletePickPair_zeroKernel_singleton`,
   `isCompletePickPair_zeroKernel_of_finite`, and
   `exists_posSemidef_mul_zeroKernel_of_isCompletePickPair`.
3. **Zero-based restrictions and nonvanishing for holomorphic pairs**:
   `zero_restrictions_of_isCompletePickPair_of_diag_ne_zero`,
   `zero_restrictions_of_isCompletePickPair`, and `ne_zero_of_isCompletePickPair_of_holomorphic`.
4. **Multiplier-invariant subspace quotient positivity**:
   `posSemidef_div_of_isMultInvariant_of_posSemidef_quotients` and
   `posSemidef_div_of_isMultInvariant_scalarOpKernel_of_posSemidef_quotients`.

## Main declarations

* `Papers.arxiv_2405_16319.diag_ne_zero_of_isCompletePickPair`,
  `Papers.arxiv_2405_16319.exists_posSemidef_mul_of_isCompletePickPair'`.
* `Papers.arxiv_2405_16319.isCompletePickPair_schurKernel`,
  `Papers.arxiv_2405_16319.isCompletePickPair_schurKernel_any`,
  `Papers.arxiv_2405_16319.isCompletePickPair_zeroKernel_singleton`,
  `Papers.arxiv_2405_16319.isCompletePickPair_zeroKernel_of_finite`,
  `Papers.arxiv_2405_16319.exists_posSemidef_mul_zeroKernel_of_isCompletePickPair`.
* `Papers.arxiv_2405_16319.zero_restrictions_of_isCompletePickPair_of_diag_ne_zero`,
  `Papers.arxiv_2405_16319.zero_restrictions_of_isCompletePickPair`,
  `Papers.arxiv_2405_16319.ne_zero_of_isCompletePickPair_of_holomorphic`.
* `Papers.arxiv_2405_16319.posSemidef_div_of_isMultInvariant_of_posSemidef_quotients`,
  `Papers.arxiv_2405_16319.posSemidef_div_of_isMultInvariant_ofKernel_of_posSemidef_quotients`.

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* `\label{Shimnec}`: `exists_posSemidef_mul_of_isCompletePickPair'`.
* `\label{generalnec}`, `\eqref{generalnecpos}`:
  `exists_posSemidef_mul_zeroKernel_of_isCompletePickPair`.
* `\label{CPsplit}`: `zero_restrictions_of_isCompletePickPair`,
  `zero_restrictions_of_isCompletePickPair_of_diag_ne_zero`.
* Section 7.1 (lines 2433–2439): `ne_zero_of_isCompletePickPair_of_holomorphic`.
* `\label{Schurpreserves}`: `isCompletePickPair_schurKernel`,
  `isCompletePickPair_schurKernel_any`, `isCompletePickPair_zeroKernel_singleton`,
  `isCompletePickPair_zeroKernel_of_finite`.
* `\eqref{somewhatbetternec}` (lines 2477–2482):
  `posSemidef_div_of_isMultInvariant_of_posSemidef_quotients`,
  `posSemidef_div_of_isMultInvariant_ofKernel_of_posSemidef_quotients`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Private Matrix and Positivity Helpers -/

section PrivateHelpers

variable {X : Type*}

private lemma psd_re_diag_nonneg {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    0 ≤ (k x x).re := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).1

private lemma psd_im_diag_zero {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    (k x x).im = 0 := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).2

private lemma psd_diag_eq_ofReal_re {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    k x x = ((k x x).re : ℂ) := Complex.ext (by simp) (psd_im_diag_zero hk x)

private lemma psd_re_diag_pos {k : X → X → ℂ} (hk : Matrix.PosSemidef k) {x : X}
    (hx : k x x ≠ 0) : 0 < (k x x).re :=
  lt_of_le_of_ne (psd_re_diag_nonneg hk x) fun h0 ↦
    hx (Complex.ext h0.symm (psd_im_diag_zero hk x))

private lemma psd_conj_apply {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (z w : X) :
    conj (k z w) = k w z := by simpa [RCLike.star_def] using hk.isHermitian.apply w z

private lemma conj_one_matrix_apply {N : ℕ} (a b : Fin N) :
    conj ((1 : Matrix (Fin N) (Fin N) ℂ) b a) = (1 : Matrix (Fin N) (Fin N) ℂ) a b := by
  by_cases hab : a = b
  · subst hab; simp
  · simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne (Ne.symm hab)]

private lemma eq_zero_of_mul_conjTranspose_diag_nonpos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {c : ℂ} (hc_pos : 0 < c.re) (hc_im : c.im = 0)
    (h : ∀ a : Fin N, 0 ≤ (-(c * (A * Aᴴ) a a)).re) : A = 0 := by
  ext a b; have ha := h a
  have hre : ((A * Aᴴ) a a).re = ∑ r : Fin N, ‖A a r‖ ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.re_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have him : ((A * Aᴴ) a a).im = 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.im_sum]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [Complex.mul_conj, Complex.ofReal_im]
  rw [Complex.neg_re, Complex.mul_re, hc_im, him, mul_zero, sub_zero, hre] at ha
  have hsum : ∑ r : Fin N, ‖A a r‖ ^ 2 ≤ 0 := by
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N)))
      (f := fun r ↦ ‖A a r‖ ^ 2) (fun r _ ↦ sq_nonneg _)]
  have h0 : ‖A a b‖ ^ 2 = 0 :=
    le_antisymm ((Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖A a r‖)
      (Finset.mem_univ b)).trans hsum) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

private lemma zeroKernel_empty_eq {k : X → X → ℂ} (hk : Matrix.PosSemidef k) :
    zeroKernel k hk ∅ = k := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  let e : zeroSubmodule hk.KolmogorovSpace ∅ ≃ₗᵢ[ℂ] hk.KolmogorovSpace :=
    { toFun := fun f ↦ f.1
      invFun := fun f ↦ ⟨f, mem_zeroSubmodule_iff.mpr fun _ h ↦ h.elim⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  have hker : kernel (zeroSubmodule hk.KolmogorovSpace ∅) = kernel hk.KolmogorovSpace :=
    (exists_linearIsometryEquiv_coe_eq_iff_kernel_eq
      (H₁ := zeroSubmodule hk.KolmogorovSpace ∅) (H₂ := hk.KolmogorovSpace)).mp
      ⟨e, fun _ _ ↦ rfl⟩
  ext a b; rw [zeroKernel_def]
  have hev : (kernel (zeroSubmodule hk.KolmogorovSpace ∅) a b) 1 =
      (kernel hk.KolmogorovSpace a b) 1 :=
    congrArg (fun M : Matrix X X (ℂ →L[ℂ] ℂ) ↦ M a b 1) hker
  rw [hev, OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

end PrivateHelpers

/-! ### 2. Shimorin's Necessary Condition and Schur-Complement Preservation -/

section SchurPreservation

variable {X : Type*}

/-- For any complete Pick pair `(k, ℓ)` on `X`, the left kernel `k` never vanishes along the
diagonal. -/
theorem diag_ne_zero_of_isCompletePickPair {k ℓ : X → X → ℂ} (hcp : IsCompletePickPair k ℓ)
    (x : X) : k x x ≠ 0 := by
  rcases isCompletePickPair_iff.mp hcp with ⟨_, hℓ_psd, hcp_int⟩
  intro hkx
  let z : Fin 2 → X := ![x, x]
  let W : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := ![0, 1]
  have hP : (pickMatrix k ℓ z W).PosSemidef := by
    have heq : pickMatrix k ℓ z W =
        (Matrix.of ℓ).submatrix (fun _ : Fin 2 × Fin 1 ↦ x) (fun _ : Fin 2 × Fin 1 ↦ x) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases a; fin_cases b; fin_cases i <;> fin_cases j <;> simp [z, W, hkx]
    exact heq ▸ hℓ_psd.submatrix _
  obtain ⟨Φ, _, hΦ⟩ := hcp_int 2 1 z W hP
  have h0 : Φ x = 0 := by simpa [z, W] using hΦ 0
  have h1 : Φ x = 1 := by simpa [z, W] using hΦ 1
  have h01 : (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 :=
    congrFun₂ (h0.symm.trans h1) 0 0
  simp at h01

/-- Shimorin's necessary condition for complete Pick pairs: if `(k, ℓ)` is a complete Pick pair on
`X` with `∀ x, k x x ≠ 0`, then there exists a positive-semidefinite scalar kernel `g : X → X → ℂ`
such that `ℓ z w = k z w * g z w` for all `z, w : X`. -/
theorem exists_posSemidef_mul_of_isCompletePickPair' {k ℓ : X → X → ℂ}
    (hcp : IsCompletePickPair k ℓ) (hk_diag : ∀ x, k x x ≠ 0) :
    ∃ g : X → X → ℂ, Matrix.PosSemidef g ∧ ∀ z w : X, ℓ z w = k z w * g z w :=
  RKHS.exists_posSemidef_mul_of_isCompletePickPair hcp hk_diag

private lemma posSemidef_schur_block_of_pickMatrix {k ℓ : X → X → ℂ}
    (hℓ : Matrix.PosSemidef ℓ) {w : X} (hw : ℓ w w ≠ 0)
    {n N : ℕ} {z : Fin n → X} {W : Fin n → Matrix (Fin N) (Fin N) ℂ}
    (hP : (pickMatrix k (schurKernel ℓ w) z W).PosSemidef) :
    (pickMatrix k ℓ (Fin.cons w z) (Fin.cons 0 W)).PosSemidef := by
  have hℓ_pos := psd_re_diag_pos hℓ hw
  have hconj (a b : X) : conj (ℓ a b) = ℓ b a := psd_conj_apply hℓ a b
  let equiv : (Fin (n + 1) × Fin N) ≃ (Fin N ⊕ (Fin n × Fin N)) :=
    { toFun := fun p ↦ Fin.cases (Sum.inl p.2) (fun i ↦ Sum.inr (i, p.2)) p.1
      invFun := Sum.elim (fun a ↦ (0, a)) (fun q ↦ (q.1.succ, q.2))
      left_inv := fun ⟨i, a⟩ ↦ by cases i using Fin.cases <;> rfl
      right_inv := fun s ↦ by rcases s with a | ⟨i, a⟩ <;> rfl }
  let D₀ : Matrix (Fin N) (Fin N) ℂ := ℓ w w • (1 : Matrix (Fin N) (Fin N) ℂ)
  let B : Matrix (Fin n × Fin N) (Fin N) ℂ :=
    Matrix.of fun p b ↦ (ℓ (z p.1) w / ℓ w w) * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 b
  let S : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ := pickMatrix k (schurKernel ℓ w) z W
  let L : Matrix (Fin N ⊕ (Fin n × Fin N)) (Fin N ⊕ (Fin n × Fin N)) ℂ := Matrix.fromBlocks 1 0 B 1
  let M : Matrix (Fin N ⊕ (Fin n × Fin N)) (Fin N ⊕ (Fin n × Fin N)) ℂ :=
    Matrix.fromBlocks D₀ 0 0 S
  have hD₀_psd : D₀.PosSemidef := by
    have hnonneg : 0 ≤ ℓ w w := by
      rw [psd_diag_eq_ofReal_re hℓ w, RCLike.nonneg_iff]
      exact ⟨by simpa using hℓ_pos.le, by simp⟩
    have heq : D₀ = Matrix.diagonal (fun _ : Fin N ↦ ℓ w w) := by
      ext a b; by_cases h : a = b <;> simp [D₀, h]
    exact heq ▸ Matrix.PosSemidef.diagonal fun _ ↦ hnonneg
  have hM_psd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun x ↦ ?_⟩
    · ext (a | p) (b | q)
      · exact hD₀_psd.isHermitian.apply a b
      · simp [M]
      · simp [M]
      · exact hP.isHermitian.apply p q
    · have hsum : star x ⬝ᵥ M *ᵥ x =
          star (x ∘ Sum.inl) ⬝ᵥ D₀ *ᵥ (x ∘ Sum.inl) +
            star (x ∘ Sum.inr) ⬝ᵥ S *ᵥ (x ∘ Sum.inr) := by
        simp [dotProduct, Matrix.mulVec, M, Fintype.sum_sum_type]
      rw [hsum]
      exact add_nonneg (hD₀_psd.dotProduct_mulVec_nonneg _) (hP.dotProduct_mulVec_nonneg _)
  have hLML : (L * M * Lᴴ).submatrix equiv equiv =
      pickMatrix k ℓ (Fin.cons w z) (Fin.cons 0 W) := by
    have hmul : L * M * Lᴴ = Matrix.fromBlocks D₀ (D₀ * Bᴴ) (B * D₀) (B * D₀ * Bᴴ + S) := by
      simp only [L, M, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
        Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
    have hBD (p : Fin n × Fin N) (b : Fin N) :
        (B * D₀) p b = ℓ (z p.1) w * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 b := by
      rw [Matrix.mul_apply, Finset.sum_eq_single p.2]
      · simp only [B, D₀, Matrix.of_apply, Matrix.one_apply_eq, mul_one, Matrix.smul_apply,
          smul_eq_mul]; rw [← mul_assoc, div_mul_cancel₀ _ hw]
      · intro x _ hx; simp [B, Matrix.one_apply_ne (Ne.symm hx)]
      · intro hp; exact absurd (Finset.mem_univ p.2) hp
    have hDB (a : Fin N) (q : Fin n × Fin N) :
        (D₀ * Bᴴ) a q = ℓ w (z q.1) * (1 : Matrix (Fin N) (Fin N) ℂ) a q.2 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp only [D₀, B, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_mul, map_div₀, hconj,
          conj_one_matrix_apply]
        calc ℓ w w * (ℓ w (z q.1) / ℓ w w * (1 : Matrix (Fin N) (Fin N) ℂ) a q.2)
            = (ℓ w w * (ℓ w (z q.1) / ℓ w w)) * (1 : Matrix (Fin N) (Fin N) ℂ) a q.2 := by ring
          _ = ℓ w (z q.1) * (1 : Matrix (Fin N) (Fin N) ℂ) a q.2 := by
              rw [mul_div_cancel₀ _ hw]
      · intro x _ hx; simp [D₀, Matrix.one_apply_ne (Ne.symm hx)]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hBDB (p q : Fin n × Fin N) :
        (B * D₀ * Bᴴ) p q =
          ℓ (z p.1) w * ℓ w (z q.1) / ℓ w w * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2 := by
      rw [Matrix.mul_apply]; simp_rw [hBD]
      rw [Finset.sum_eq_single p.2]
      · simp only [Matrix.one_apply_eq, mul_one, Matrix.conjTranspose_apply, B, Matrix.of_apply,
          RCLike.star_def, map_mul, map_div₀, hconj, conj_one_matrix_apply]; ring
      · intro x _ hx; simp [Matrix.one_apply_ne (Ne.symm hx)]
      · intro hp; exact absurd (Finset.mem_univ p.2) hp
    rw [hmul]; ext ⟨i, a⟩ ⟨j, b⟩
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [equiv, D₀]
    · simp [equiv, hDB]
    · simp [equiv, hBD]
    · simp only [Matrix.submatrix_apply, equiv, Equiv.coe_fn_mk, Fin.cases_succ,
        Matrix.fromBlocks_apply₂₂, Matrix.add_apply, hBDB, S, pickMatrix_apply, schurKernel_apply,
        Fin.cons_succ]
      ring
  exact hLML ▸ (hM_psd.mul_mul_conjTranspose_same L).submatrix equiv

private lemma posSemidef_matrixMultiplierDefect_schurKernel {k ℓ : X → X → ℂ} {N : ℕ}
    (hℓ : Matrix.PosSemidef ℓ) {w : X} (hw : ℓ w w ≠ 0)
    {Φ : X → Matrix (Fin N) (Fin N) ℂ}
    (hΦ : (matrixMultiplierDefect k ℓ Φ).PosSemidef) (hΦw : Φ w = 0) :
    (matrixMultiplierDefect k (schurKernel ℓ w) Φ).PosSemidef := by
  classical
  have hconj (a b : X) : conj (ℓ a b) = ℓ b a := psd_conj_apply hℓ a b
  have hHerm : (matrixMultiplierDefect k (schurKernel ℓ w) Φ).IsHermitian := by
    ext ⟨z, a⟩ ⟨v, b⟩
    have h0 := hΦ.isHermitian.apply (z, a) (v, b)
    simp only [Matrix.conjTranspose_apply, matrixMultiplierDefect_apply, schurKernel_apply,
      RCLike.star_def] at h0 ⊢
    have hschur : conj (ℓ v w * ℓ w z / ℓ w w * (1 : Matrix (Fin N) (Fin N) ℂ) b a) =
        ℓ z w * ℓ w v / ℓ w w * (1 : Matrix (Fin N) (Fin N) ℂ) a b := by
      rw [map_mul, map_div₀, map_mul, hconj, hconj, hconj, conj_one_matrix_apply,
        mul_comm (ℓ w v) (ℓ z w)]
    rw [sub_mul, sub_right_comm, map_sub, h0, hschur, sub_mul, sub_right_comm]
  refine TauCeti.posSemidef_of_support_posSemidef _ hHerm fun c ↦ ?_
  let S : Finset X := c.support.image Prod.fst
  let n := Fintype.card S
  let e : Fin n ≃ S := (Fintype.equivFin S).symm
  let z : Fin n → X := fun i ↦ (e i).1
  let B : Matrix (Fin n × Fin N) (Fin N) ℂ :=
    Matrix.of fun p b ↦ ℓ (z p.1) w * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 b
  let D : Matrix (Fin N) (Fin N) ℂ := ℓ w w • (1 : Matrix (Fin N) (Fin N) ℂ)
  let A : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ :=
    Matrix.of fun p q ↦ matrixMultiplierDefect k ℓ Φ (z p.1, p.2) (z q.1, q.2)
  have hblock :
      Matrix.fromBlocks A B Bᴴ D =
        (matrixMultiplierDefect k ℓ Φ).submatrix
          (Sum.elim (fun p : Fin n × Fin N ↦ (z p.1, p.2)) (fun b : Fin N ↦ (w, b)))
          (Sum.elim (fun p : Fin n × Fin N ↦ (z p.1, p.2)) (fun b : Fin N ↦ (w, b))) := by
    ext (⟨i, a⟩ | a) (⟨j, b⟩ | b)
    · simp [A]
    · simp [B, hΦw]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, B, Matrix.of_apply,
        Matrix.submatrix_apply, Sum.elim_inr, Sum.elim_inl, matrixMultiplierDefect_apply, hΦw,
        Matrix.zero_mul, Matrix.zero_apply, mul_zero, sub_zero, RCLike.star_def, map_mul, hconj,
        conj_one_matrix_apply]
    · simp [D, hΦw]
  let P : Matrix (Fin N) (Fin N) ℂ := (ℓ w w)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hP_herm : P.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, P, Matrix.smul_apply, smul_eq_mul, RCLike.star_def,
      map_mul, map_inv₀, hconj, conj_one_matrix_apply]
  have hPDP : P * D * P = P := by
    ext a b
    simp only [P, D, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]
  have hschur_psd : (A - B * P * Bᴴ).PosSemidef :=
    (hblock ▸ hΦ.submatrix _).schur_complement₂₂ hP_herm hPDP
  have hschur_eq :
      A - B * P * Bᴴ =
        Matrix.of fun p q : Fin n × Fin N ↦
          matrixMultiplierDefect k (schurKernel ℓ w) Φ (z p.1, p.2) (z q.1, q.2) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hBPB : (B * P * Bᴴ) (i, a) (j, b) =
        ℓ (z i) w * ℓ w (z j) / ℓ w w * (1 : Matrix (Fin N) (Fin N) ℂ) a b := by
      have hBP (x : Fin N) : (B * P) (i, a) x =
          ℓ (z i) w * (ℓ w w)⁻¹ * (1 : Matrix (Fin N) (Fin N) ℂ) a x := by
        rw [Matrix.mul_apply, Finset.sum_eq_single a]
        · simp [B, P, mul_assoc]
        · intro y _ hya; simp [B, Matrix.one_apply_ne (Ne.symm hya)]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [Matrix.mul_apply]; simp_rw [hBP]
      rw [Finset.sum_eq_single a]
      · simp only [Matrix.one_apply_eq, mul_one, Matrix.conjTranspose_apply, B, Matrix.of_apply,
          RCLike.star_def, map_mul, hconj, conj_one_matrix_apply, div_eq_mul_inv]; ring
      · intro x _ hxa; simp [Matrix.one_apply_ne (Ne.symm hxa)]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [Matrix.sub_apply, hBPB]
    simp only [A, Matrix.of_apply, matrixMultiplierDefect_apply, schurKernel_apply]; ring
  rw [hschur_eq] at hschur_psd
  have hsub :
      (Matrix.of fun i j : c.support ↦
          matrixMultiplierDefect k (schurKernel ℓ w) Φ i.1 j.1) =
        (Matrix.of fun p q : Fin n × Fin N ↦
            matrixMultiplierDefect k (schurKernel ℓ w) Φ (z p.1, p.2) (z q.1, q.2)).submatrix
          (fun p : c.support ↦
            (e.symm ⟨p.1.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩, p.1.2))
          (fun p : c.support ↦
            (e.symm ⟨p.1.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩, p.1.2)) := by
    ext ⟨⟨x, a⟩, hx⟩ ⟨⟨y, b⟩, hy⟩; simp [z]
  exact hsub ▸ hschur_psd.submatrix _

/-- Schur-complement preservation at a nondegenerate point: if `(k, ℓ)` is a complete Pick pair on
`X` with `∀ x, k x x ≠ 0` and `ℓ w w ≠ 0`, then `(k, schurKernel ℓ w)` is a complete Pick pair. -/
theorem isCompletePickPair_schurKernel {k ℓ : X → X → ℂ} (hcp : IsCompletePickPair k ℓ)
    (hk_diag : ∀ x, k x x ≠ 0) {w : X} (hw : ℓ w w ≠ 0) :
    IsCompletePickPair k (schurKernel ℓ w) := by
  classical
  rcases isCompletePickPair_iff.mp hcp with ⟨hk_psd, hℓ_psd, hcp_int⟩
  refine isCompletePickPair_iff.mpr ⟨hk_psd, posSemidef_schurKernel hℓ_psd hw, fun n N z W hP ↦ ?_⟩
  have hWz_zero (i : Fin n) (hi : z i = w) : W i = 0 :=
    eq_zero_of_mul_conjTranspose_diag_nonpos (psd_re_diag_pos hk_psd (hk_diag w))
      (psd_im_diag_zero hk_psd w) fun a ↦ by
        have hdiag := psd_re_diag_nonneg hP (i, a)
        have hschur0 : schurKernel ℓ w w w = 0 := by simp [schurKernel_apply]
        simpa only [pickMatrix_apply, hi, hschur0, zero_mul, zero_sub] using hdiag
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ z i ≠ w
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let zI : Fin m → X := fun j ↦ z (e j).1
  let WI : Fin m → Matrix (Fin N) (Fin N) ℂ := fun j ↦ W (e j).1
  have hPI : (pickMatrix k (schurKernel ℓ w) zI WI).PosSemidef := by
    have heq :
        pickMatrix k (schurKernel ℓ w) zI WI =
          (pickMatrix k (schurKernel ℓ w) z W).submatrix
            (fun p : Fin m × Fin N ↦ ((e p.1).1, p.2))
            (fun p : Fin m × Fin N ↦ ((e p.1).1, p.2)) := by ext ⟨i, a⟩ ⟨j, b⟩; simp [zI, WI]
    exact heq ▸ hP.submatrix _
  obtain ⟨Φ, hΦ_psd, hΦ_int⟩ := hcp_int (m + 1) N (Fin.cons w zI) (Fin.cons 0 WI)
    (posSemidef_schur_block_of_pickMatrix hℓ_psd hw hPI)
  have hΦw : Φ w = 0 := by simpa using hΦ_int 0
  refine ⟨Φ, posSemidef_matrixMultiplierDefect_schurKernel hℓ_psd hw hΦ_psd hΦw, fun i ↦ ?_⟩
  by_cases hi : z i = w
  · rw [hi, hΦw, hWz_zero i hi]
  · have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    simpa [zI, WI] using hΦ_int (e.symm ⟨i, hiI⟩).succ

/-- Unconditional Schur-complement preservation: if `(k, ℓ)` is a complete Pick pair on `X` with
`∀ x, k x x ≠ 0`, then `(k, schurKernel ℓ w)` is a complete Pick pair for every `w : X`. -/
theorem isCompletePickPair_schurKernel_any {k ℓ : X → X → ℂ} (hcp : IsCompletePickPair k ℓ)
    (hk_diag : ∀ x, k x x ≠ 0) (w : X) :
    IsCompletePickPair k (schurKernel ℓ w) := by
  by_cases hw : ℓ w w = 0
  · have heq : schurKernel ℓ w = ℓ := by
      ext z v
      have hzw : ℓ z w = 0 := (posSemidef_eq_zero_of_diag_eq_zero hcp.posSemidef_right hw z).2
      simp [schurKernel_apply, hzw]
    rwa [heq]
  · exact isCompletePickPair_schurKernel hcp hk_diag hw

/-- Singleton zero-set preservation: if `(k, ℓ)` is a complete Pick pair on `X` with
`∀ x, k x x ≠ 0`, then `(k, zeroKernel ℓ hcp.posSemidef_right {w})` is a complete Pick pair for
every `w : X`. -/
theorem isCompletePickPair_zeroKernel_singleton {k ℓ : X → X → ℂ} (hcp : IsCompletePickPair k ℓ)
    (hk_diag : ∀ x, k x x ≠ 0) (w : X) :
    IsCompletePickPair k (zeroKernel ℓ hcp.posSemidef_right {w}) := by
  by_cases hw : ℓ w w = 0
  · have hins := zeroKernel_insert_of_eq_zero hcp.posSemidef_right ∅ (z := w)
      (by rw [zeroKernel_empty_eq]; exact hw)
    rw [zeroKernel_empty_eq, ← Set.singleton_def w] at hins
    exact hins.symm ▸ hcp
  · rw [zeroKernel_singleton hcp.posSemidef_right hw]
    exact isCompletePickPair_schurKernel hcp hk_diag hw

/-- Finite zero-set preservation: if `(k, ℓ)` is a complete Pick pair on `X` with `∀ x, k x x ≠ 0`,
then `(k, zeroKernel ℓ hcp.posSemidef_right Y)` is a complete Pick pair for every finite subset
`Y : Set X`. -/
theorem isCompletePickPair_zeroKernel_of_finite {k ℓ : X → X → ℂ} (hcp : IsCompletePickPair k ℓ)
    (hk_diag : ∀ x, k x x ≠ 0) {Y : Set X} (hY : Y.Finite) :
    IsCompletePickPair k (zeroKernel ℓ hcp.posSemidef_right Y) := by
  classical
  obtain ⟨S, rfl⟩ := hY.exists_finset_coe
  have hS : ∀ T : Finset X, IsCompletePickPair k (zeroKernel ℓ hcp.posSemidef_right (T : Set X)) :=
    fun T ↦ by
      induction T using Finset.induction_on with
      | empty => simpa [Finset.coe_empty, zeroKernel_empty_eq] using hcp
      | @insert w T _ ih =>
        rw [Finset.coe_insert, zeroKernel_insert]
        split_ifs with hw
        · exact ih
        · exact isCompletePickPair_schurKernel ih hk_diag hw
  exact hS S

/-- Combined Shimorin–Schur necessary condition: if `(k, ℓ)` is a complete Pick pair on `X` with
`∀ x, k x x ≠ 0`, then for every finite subset `Y : Set X` there exists a positive-semidefinite
scalar kernel `g : X → X → ℂ` such that `zeroKernel ℓ hcp.posSemidef_right Y z w = k z w * g z w`
for all `z, w : X`. -/
theorem exists_posSemidef_mul_zeroKernel_of_isCompletePickPair {k ℓ : X → X → ℂ}
    (hcp : IsCompletePickPair k ℓ) (hk_diag : ∀ x, k x x ≠ 0) {Y : Set X} (hY : Y.Finite) :
    ∃ g : X → X → ℂ, Matrix.PosSemidef g ∧
      ∀ z w : X, zeroKernel ℓ hcp.posSemidef_right Y z w = k z w * g z w :=
  exists_posSemidef_mul_of_isCompletePickPair'
    (isCompletePickPair_zeroKernel_of_finite hcp hk_diag hY) hk_diag

end SchurPreservation

/-! ### 3. Zero-Based Restrictions and Nonvanishing for Holomorphic Pairs -/

section ZeroRestrictions

variable {X : Type*}

/-- Pointwise zero-pattern restriction for complete Pick pairs: if `(k, ℓ)` is a complete Pick pair
with `∀ x, k x x ≠ 0`, `ℓ z z ≠ 0`, `ℓ w w ≠ 0`, and `k z w = 0`, then `ℓ z w = 0` and for every
`v : X`, either `ℓ z v = 0 ∧ ℓ w v = 0` or `k z v = 0 ∨ k w v = 0`. -/
theorem zero_restrictions_of_isCompletePickPair_of_diag_ne_zero {k ℓ : X → X → ℂ}
    (hcp : IsCompletePickPair k ℓ) (hk_diag : ∀ x, k x x ≠ 0)
    {z w v : X} (hℓz : ℓ z z ≠ 0) (hℓw : ℓ w w ≠ 0) (hkzw : k z w = 0) :
    ℓ z w = 0 ∧ ((ℓ z v = 0 ∧ ℓ w v = 0) ∨ (k z v = 0 ∨ k w v = 0)) := by
  obtain ⟨g, _, hg_eq⟩ := exists_posSemidef_mul_of_isCompletePickPair' hcp hk_diag
  rcases isCompletePickPair_iff.mp hcp with ⟨hk_psd, hℓ_psd, hcp_int⟩
  have hℓzw : ℓ z w = 0 := by rw [hg_eq z w, hkzw, zero_mul]
  refine ⟨hℓzw, ?_⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hℓ_ne, hkzv, hkwv⟩
  let α : ℂ := ((√((ℓ z z).re / (k z z).re) : ℝ) : ℂ)
  let β : ℂ := ((√((ℓ w w).re / (k w w).re) : ℝ) : ℂ)
  have hkz_pos := psd_re_diag_pos hk_psd (hk_diag z)
  have hkw_pos := psd_re_diag_pos hk_psd (hk_diag w)
  have hℓz_pos := psd_re_diag_pos hℓ_psd hℓz
  have hℓw_pos := psd_re_diag_pos hℓ_psd hℓw
  have hα_sq : k z z * (α * conj α) = ℓ z z := by
    rw [psd_diag_eq_ofReal_re hk_psd z, psd_diag_eq_ofReal_re hℓ_psd z]
    simp only [α, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← sq, Real.sq_sqrt (div_nonneg hℓz_pos.le hkz_pos.le), mul_div_cancel₀ _ hkz_pos.ne']
  have hβ_sq : k w w * ((-β) * conj (-β)) = ℓ w w := by
    rw [psd_diag_eq_ofReal_re hk_psd w, psd_diag_eq_ofReal_re hℓ_psd w]
    simp only [β, map_neg, neg_mul, mul_neg, neg_neg, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← sq, Real.sq_sqrt (div_nonneg hℓw_pos.le hkw_pos.le), mul_div_cancel₀ _ hkw_pos.ne']
  have hα_ne : α ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hℓz_pos hkz_pos)).ne'
  have hβ_ne : β ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hℓw_pos hkw_pos)).ne'
  have hsolve (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
      ∃ φ : X → ℂ, φ z = α ∧ φ w = ε * β ∧
        Matrix.PosSemidef fun x y ↦ ℓ x y - k x y * (φ x * conj (φ y)) := by
    let pts : Fin 2 → X := ![z, w]
    let W : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
      ![Matrix.of fun _ _ ↦ α, Matrix.of fun _ _ ↦ ε * β]
    have hP0 : pickMatrix k ℓ pts W = 0 := by
      have hε_sq : ε * conj ε = 1 := by rcases hε with rfl | rfl <;> simp
      have hℓwz : ℓ w z = 0 := by rw [← psd_conj_apply hℓ_psd, hℓzw, map_zero]
      have hkwz : k w z = 0 := by rw [← psd_conj_apply hk_psd, hkzw, map_zero]
      ext ⟨i, a⟩ ⟨j, b⟩; fin_cases a; fin_cases b; fin_cases i <;> fin_cases j
      · simp [pts, W, Matrix.mul_apply, hα_sq]
      · simp [pts, W, hℓzw, hkzw]
      · simp [pts, W, hℓwz, hkwz]
      · simp only [pickMatrix_apply, pts, W, Matrix.one_apply_eq, mul_one, Matrix.mul_apply,
          Fin.sum_univ_one, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.zero_apply]
        have hval : k w w * (ε * β * conj (ε * β)) = ℓ w w := by
          calc k w w * (ε * β * conj (ε * β))
              = (ε * conj ε) * (k w w * ((-β) * conj (-β))) := by simp; ring
            _ = ℓ w w := by rw [hε_sq, hβ_sq, one_mul]
        simpa using sub_eq_zero.mpr hval.symm
    obtain ⟨Φ, hΦ_psd, hΦ_int⟩ := hcp_int 2 1 pts W (hP0.symm ▸ Matrix.PosSemidef.zero)
    refine ⟨fun x ↦ Φ x 0 0, by simpa [pts, W] using congrFun₂ (hΦ_int 0) 0 0,
      by simpa [pts, W] using congrFun₂ (hΦ_int 1) 0 0, ?_⟩
    have heq :
        (fun x y ↦ ℓ x y - k x y * (Φ x 0 0 * conj (Φ y 0 0))) =
          (matrixMultiplierDefect k ℓ Φ).submatrix (fun x ↦ (x, (0 : Fin 1)))
            (fun x ↦ (x, (0 : Fin 1))) := by ext x y; simp [Matrix.mul_apply, RCLike.star_def]
    exact heq ▸ hΦ_psd.submatrix _
  obtain ⟨φ₁, hφ₁z, hφ₁w, hφ₁_psd⟩ := hsolve 1 (Or.inl rfl)
  obtain ⟨φ₂, hφ₂z, hφ₂w, hφ₂_psd⟩ := hsolve (-1) (Or.inr rfl)
  have h1z : ℓ z v = k z v * (α * conj (φ₁ v)) := sub_eq_zero.mp (by
    simpa [hφ₁z] using (posSemidef_eq_zero_of_diag_eq_zero hφ₁_psd
      (show ℓ z z - k z z * (φ₁ z * conj (φ₁ z)) = 0 by rw [hφ₁z, hα_sq, sub_self]) v).1)
  have h1w : ℓ w v = k w v * (β * conj (φ₁ v)) := sub_eq_zero.mp (by
    simpa [hφ₁w, one_mul] using (posSemidef_eq_zero_of_diag_eq_zero hφ₁_psd
      (show ℓ w w - k w w * (φ₁ w * conj (φ₁ w)) = 0 by
        rw [hφ₁w, one_mul]; exact sub_eq_zero.mpr (by simpa using hβ_sq.symm)) v).1)
  have h2z : ℓ z v = k z v * (α * conj (φ₂ v)) := sub_eq_zero.mp (by
    simpa [hφ₂z] using (posSemidef_eq_zero_of_diag_eq_zero hφ₂_psd
      (show ℓ z z - k z z * (φ₂ z * conj (φ₂ z)) = 0 by rw [hφ₂z, hα_sq, sub_self]) v).1)
  have h2w : ℓ w v = k w v * ((-β) * conj (φ₂ v)) := sub_eq_zero.mp (by
    simpa [hφ₂w, neg_one_mul] using (posSemidef_eq_zero_of_diag_eq_zero hφ₂_psd
      (show ℓ w w - k w w * (φ₂ w * conj (φ₂ w)) = 0 by
        rw [hφ₂w, neg_one_mul, hβ_sq, sub_self]) v).1)
  have hφ_eq : conj (φ₁ v) = conj (φ₂ v) := mul_left_cancel₀ (mul_ne_zero hkzv hα_ne) <| by
    calc (k z v * α) * conj (φ₁ v) = ℓ z v := by rw [mul_assoc, ← h1z]
      _ = (k z v * α) * conj (φ₂ v) := by rw [mul_assoc, ← h2z]
  have hφ_neg : conj (φ₁ v) = -conj (φ₂ v) := mul_left_cancel₀ (mul_ne_zero hkwv hβ_ne) <| by
    calc (k w v * β) * conj (φ₁ v) = ℓ w v := by rw [mul_assoc, ← h1w]
      _ = (k w v * β) * (-conj (φ₂ v)) := by rw [h2w]; ring
  have hφ0 : conj (φ₁ v) = 0 := by
    have h2 : (2 : ℂ) * conj (φ₁ v) = 0 := by linear_combination hφ_eq + hφ_neg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact hℓ_ne (by rw [h1z, hφ0, mul_zero, mul_zero]) (by rw [h1w, hφ0, mul_zero, mul_zero])

/-- Zero-pattern restriction for complete Pick pairs with nonvanishing diagonals: if `(k, ℓ)` is a
complete Pick pair with `∀ x, k x x ≠ 0` and `∀ x, ℓ x x ≠ 0` and `k z w = 0`, then `ℓ z w = 0` and
either `ℓ z v = 0 ∧ ℓ w v = 0` or `k z v = 0 ∨ k w v = 0`. -/
theorem zero_restrictions_of_isCompletePickPair {k ℓ : X → X → ℂ} (hcp : IsCompletePickPair k ℓ)
    (hk_diag : ∀ x, k x x ≠ 0) (hℓ_diag : ∀ x, ℓ x x ≠ 0) {z w v : X} (hkzw : k z w = 0) :
    ℓ z w = 0 ∧ ((ℓ z v = 0 ∧ ℓ w v = 0) ∨ (k z v = 0 ∨ k w v = 0)) :=
  zero_restrictions_of_isCompletePickPair_of_diag_ne_zero hcp hk_diag (hℓ_diag z) (hℓ_diag w) hkzw

private lemma tendstoLocallyUniformlyOn_kernel_left_nhdsWithin {g : ℕ} {Ω U : Set (Fin g → ℂ)}
    (hΩ_open : IsOpen Ω) {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    (hk : Complex.IsHolomorphicKernelOn Ω k) {w₀ : Fin g → ℂ} (hw₀ : w₀ ∈ Ω) :
    TendstoLocallyUniformlyOn (fun w z ↦ k z w) (fun z ↦ k z w₀) (𝓝[U] w₀) Ω := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ_open]
  intro K hKΩ hK
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open w₀ hw₀
  have hδ : 0 < r / 2 := half_pos hr
  have hcb_sub : closedBall w₀ (r / 2) ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have huc : UniformContinuousOn (fun p : (Fin g → ℂ) × (Fin g → ℂ) ↦ k p.1 p.2)
      (K ×ˢ closedBall w₀ (r / 2)) :=
    (hK.prod (isCompact_closedBall w₀ (r / 2))).uniformContinuousOn_of_continuous
      (hk.continuousOn.mono (Set.prod_mono hKΩ hcb_sub))
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hdist⟩ := huc ε hε
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (lt_min hδ hη)))] with
    w hw z hzK
  have hw_lt : dist w w₀ < min (r / 2) η := hw
  have hw_cb : w ∈ closedBall w₀ (r / 2) :=
    mem_closedBall.mpr (lt_of_lt_of_le hw_lt (min_le_left _ _)).le
  have hpair_dist : dist (z, w₀) (z, w) < η := by
    rw [Prod.dist_eq, dist_self, dist_comm w₀ w]
    exact max_lt hη (lt_of_lt_of_le hw_lt (min_le_right _ _))
  exact hdist (z, w₀) ⟨hzK, mem_closedBall_self hδ.le⟩ (z, w) ⟨hzK, hw_cb⟩ hpair_dist

/-- If `(k, ℓ)` is a complete Pick pair of holomorphic kernels on an open preconnected set
`Ω ⊆ Fin g → ℂ` and `ℓ` is not identically zero on `Ω × Ω`, then `k` never vanishes on `Ω × Ω`. -/
theorem ne_zero_of_isCompletePickPair_of_holomorphic {g : ℕ} {Ω : Set (Fin g → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    (hk : Complex.IsHolomorphicKernelOn Ω k)
    (hℓ : Complex.IsHolomorphicKernelOn Ω ℓ)
    (hℓ_ne : ∃ z ∈ Ω, ∃ w ∈ Ω, ℓ z w ≠ 0)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)) :
    ∀ z ∈ Ω, ∀ w ∈ Ω, k z w ≠ 0 := by
  have hk_diag : ∀ x : Ω, k x.1 x.1 ≠ 0 := diag_ne_zero_of_isCompletePickPair hcp
  obtain ⟨z₂, hz₂, w₂, hw₂, hℓz₂w₂⟩ := hℓ_ne
  have hℓz₂ : ℓ z₂ z₂ ≠ 0 := fun h0 ↦
    hℓz₂w₂ (posSemidef_eq_zero_of_diag_eq_zero hℓ.posSemidef (x := ⟨z₂, hz₂⟩) h0 ⟨w₂, hw₂⟩).1
  let U : Set (Fin g → ℂ) := {x ∈ Ω | ℓ x x ≠ 0}
  have hU_open : IsOpen U := by
    rw [show U = Ω ∩ (fun x ↦ ℓ x x) ⁻¹' ({0}ᶜ : Set ℂ) from by ext x; simp [U]]
    exact hℓ.continuousOn_diag.isOpen_inter_preimage hΩ_open isClosed_singleton.isOpen_compl
  have hU_neBot (x : Fin g → ℂ) (hx : x ∈ Ω) : (𝓝[U] x).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    by_contra hx_not
    have hV_open : IsOpen (Ω ∩ (closure U)ᶜ) := hΩ_open.inter isClosed_closure.isOpen_compl
    have hev : (fun y ↦ ℓ y z₂) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hV_open.mem_nhds ⟨hx, hx_not⟩] with y ⟨hyΩ, hy_not⟩
      have hy0 : ℓ y y = 0 := by
        by_contra hy_ne
        exact hy_not (subset_closure ⟨hyΩ, hy_ne⟩)
      exact (posSemidef_eq_zero_of_diag_eq_zero hℓ.posSemidef (x := ⟨y, hyΩ⟩) hy0 ⟨z₂, hz₂⟩).1
    exact hℓz₂ (Complex.forall_eq_of_eventuallyEq_nhds_of_differentiableOn
      hΩ_open hΩ_conn (hℓ.differentiableOn_left hz₂) hx hev z₂ hz₂)
  have hperturb (z₀ w₀ : Fin g → ℂ) (hz₀ : z₀ ∈ Ω) (hw₀ : w₀ ∈ Ω) (hkz₀w₀ : k z₀ w₀ = 0)
      (ε : ℝ) (hε : 0 < ε) : ∃ w' ∈ U, ∃ z' ∈ Ω ∩ ball z₀ ε, k z' w' = 0 := by
    have : (𝓝[U] w₀).NeBot := hU_neBot w₀ hw₀
    have hev := Complex.hurwitz_eventually_exists_eq_zero hΩ_open hΩ_conn
      (l := 𝓝[U] w₀) (F := fun w z ↦ k z w) (g := fun z ↦ k z w₀)
      (by filter_upwards [self_mem_nhdsWithin] with w hw using hk.differentiableOn_left hw.1)
      (tendstoLocallyUniformlyOn_kernel_left_nhdsWithin hΩ_open hk hw₀)
      hz₀ hkz₀w₀ (fun hall ↦ hk_diag ⟨w₀, hw₀⟩ (hall w₀ hw₀)) hε
    obtain ⟨w', ⟨hw'U, z', hz', hkz'w'⟩⟩ :=
      ((Filter.eventually_mem_set.mpr self_mem_nhdsWithin).and hev).exists
    exact ⟨w', hw'U, z', hz', hkz'w'⟩
  intro z₀ hz₀ w₀ hw₀ hkz₀w₀
  obtain ⟨w₁, hw₁U, z₁, ⟨hz₁Ω, _⟩, hkz₁w₁⟩ := hperturb z₀ w₀ hz₀ hw₀ hkz₀w₀ 1 zero_lt_one
  have hkw₁z₁ : k w₁ z₁ = 0 := by
    have h := psd_conj_apply hk.posSemidef ⟨z₁, hz₁Ω⟩ ⟨w₁, hw₁U.1⟩
    rw [hkz₁w₁, map_zero] at h; exact h.symm
  obtain ⟨δ, hδ, hballU⟩ := Metric.isOpen_iff.mp hU_open w₁ hw₁U
  obtain ⟨z', hz'U, w', ⟨hw'Ω, hw'ball⟩, hkw'z'⟩ := hperturb w₁ z₁ hw₁U.1 hz₁Ω hkw₁z₁ δ hδ
  have hw'U : w' ∈ U := hballU hw'ball
  let f : Fin 3 → (Fin g → ℂ) → ℂ := ![fun v ↦ k v w', fun v ↦ k v z', fun v ↦ ℓ v w']
  have hf_diff : ∀ i : Fin 3, DifferentiableOn ℂ (f i) Ω := by
    intro i; fin_cases i
    · exact hk.differentiableOn_left hw'Ω
    · exact hk.differentiableOn_left hz'U.1
    · exact hℓ.differentiableOn_left hw'Ω
  have hf_nz : ∀ i : Fin 3, ∃ v ∈ Ω, f i v ≠ 0 := by
    intro i; fin_cases i
    · exact ⟨w', hw'Ω, hk_diag ⟨w', hw'Ω⟩⟩
    · exact ⟨z', hz'U.1, hk_diag ⟨z', hz'U.1⟩⟩
    · exact ⟨w', hw'Ω, hw'U.2⟩
  obtain ⟨v, hvΩ, hv_ne⟩ := Complex.exists_mem_forall_ne_zero_of_differentiableOn
    hΩ_open hΩ_conn ⟨z₂, hz₂⟩ hf_diff hf_nz
  have hkw'v : k w' v ≠ 0 := fun h0 ↦ hv_ne 0 (by
    have h := psd_conj_apply hk.posSemidef ⟨w', hw'Ω⟩ ⟨v, hvΩ⟩
    rw [h0, map_zero] at h; exact h.symm)
  have hkz'v : k z' v ≠ 0 := fun h0 ↦ hv_ne 1 (by
    have h := psd_conj_apply hk.posSemidef ⟨z', hz'U.1⟩ ⟨v, hvΩ⟩
    rw [h0, map_zero] at h; exact h.symm)
  have hℓw'v : ℓ w' v ≠ 0 := fun h0 ↦ hv_ne 2 (by
    have h := psd_conj_apply hℓ.posSemidef ⟨w', hw'Ω⟩ ⟨v, hvΩ⟩
    rw [h0, map_zero] at h; exact h.symm)
  rcases (zero_restrictions_of_isCompletePickPair_of_diag_ne_zero hcp hk_diag
      (z := ⟨w', hw'Ω⟩) (w := ⟨z', hz'U.1⟩) (v := ⟨v, hvΩ⟩) hw'U.2 hz'U.2 hkw'z').2
    with ⟨hℓ0, _⟩ | (hk1 | hk2)
  · exact hℓw'v hℓ0
  · exact hkw'v hk1
  · exact hkz'v hk2

end ZeroRestrictions

/-! ### 4. Multiplier-Invariant Subspace Quotient Positivity -/

section MultiplierInvariantQuotient

/-- If `ℓ` is a positive-semidefinite kernel on `X`, `s` is a nonvanishing complete Pick kernel on
`X`, `k` is nonvanishing on `X × X`, and both `s / k` and `ℓ / s` are positive semidefinite, then
for every complete scalar reproducing kernel Hilbert space `H` with kernel `ℓ` and every closed
multiplier-invariant subspace `M` of `H`, the quotient kernel `(z, w) ↦ RKHS.kernel M z w 1 / k z w`
is positive semidefinite. -/
theorem posSemidef_div_of_isMultInvariant_of_posSemidef_quotients {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ]
    {k ℓ s : X → X → ℂ} (hℓ : Matrix.PosSemidef ℓ)
    (hk_ne : ∀ z w : X, k z w ≠ 0) (hs_ne : ∀ z w : X, s z w ≠ 0)
    (hs_cp : IsCompletePickKernel s)
    (hsk : Matrix.PosSemidef fun z w ↦ s z w / k z w)
    (hℓs : Matrix.PosSemidef fun z w ↦ ℓ z w / s z w)
    (hH : RKHS.kernel H = TauCeti.positiveDefiniteKernelOperator ℓ)
    (M : Submodule ℂ H) [CompleteSpace M]
    (hMinv : ∀ (φ : X → ℂ) (f : H), f ∈ M → ∀ T : H →L[ℂ] H,
      (∀ (h : H) (x : X), T h x = φ x * h x) → T f ∈ M) :
    Matrix.PosSemidef fun z w ↦ RKHS.kernel M z w 1 / k z w := by
  by_cases hX : Nonempty X
  · have hirr : IsIrreducibleKernel s := by
      refine isIrreducibleKernel_iff.mpr ⟨hX, ?_⟩
      rintro ⟨X₁, X₂, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩, _, _, hzero⟩
      exact hs_ne z₁ z₂ (hzero z₁ hz₁ z₂ hz₂)
    have hfac : ∀ z w : X, ℓ z w = s z w * (ℓ z w / s z w) :=
      fun z w ↦ (mul_div_cancel₀ _ (hs_ne z w)).symm
    have hMs : Matrix.PosSemidef fun z w ↦ RKHS.kernel M z w 1 / s z w :=
      RKHS.posSemidef_div_of_isMultInvariant_of_completePickFactor hℓ hℓs (fun x ↦ hs_ne x x)
        hirr hs_cp hfac hH M hMinv
    have hprod : Matrix.PosSemidef fun z w ↦
        (RKHS.kernel M z w 1 / s z w) * (s z w / k z w) :=
      posSemidef_mul' hMs hsk
    have heq : (fun z w ↦ (RKHS.kernel M z w 1 / s z w) * (s z w / k z w)) =
        fun z w ↦ RKHS.kernel M z w 1 / k z w := by
      ext z w
      refine (eq_div_iff (hk_ne z w)).mpr ?_
      rw [mul_assoc, div_mul_cancel₀ _ (hk_ne z w), div_mul_cancel₀ _ (hs_ne z w)]
    exact heq ▸ hprod
  · rw [not_nonempty_iff] at hX
    exact TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr
      ⟨fun z ↦ hX.elim z, fun {ι} _ v c ↦ by
        have h0 : (∑ i : ι, ∑ j : ι,
            star (c i) * (RKHS.kernel M (v i) (v j) 1 / k (v i) (v j)) * c j) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ hX.elim (v i)
        rw [h0]⟩

/-- Specialization of `posSemidef_div_of_isMultInvariant_of_posSemidef_quotients` to closed
multiplier-invariant subspaces of the canonical scalar reproducing kernel Hilbert space
`OfKernel (scalarOpKernel ℓ ℂ)`. -/
theorem posSemidef_div_of_isMultInvariant_ofKernel_of_posSemidef_quotients {X : Type*}
    {k ℓ s : X → X → ℂ} (hℓ : Matrix.PosSemidef ℓ) [Fact (scalarOpKernel ℓ ℂ).PosSemidef]
    (hk_ne : ∀ z w : X, k z w ≠ 0) (hs_ne : ∀ z w : X, s z w ≠ 0)
    (hs_cp : IsCompletePickKernel s)
    (hsk : Matrix.PosSemidef fun z w ↦ s z w / k z w)
    (hℓs : Matrix.PosSemidef fun z w ↦ ℓ z w / s z w)
    (M : Submodule ℂ (OfKernel (scalarOpKernel ℓ ℂ))) [CompleteSpace M]
    (hMinv : ∀ (φ : X → ℂ) (f : OfKernel (scalarOpKernel ℓ ℂ)), f ∈ M →
      ∀ T : OfKernel (scalarOpKernel ℓ ℂ) →L[ℂ] OfKernel (scalarOpKernel ℓ ℂ),
        (∀ (h : OfKernel (scalarOpKernel ℓ ℂ)) (x : X), T h x = φ x * h x) → T f ∈ M) :
    Matrix.PosSemidef fun z w ↦ RKHS.kernel M z w 1 / k z w :=
  posSemidef_div_of_isMultInvariant_of_posSemidef_quotients hℓ hk_ne hs_ne hs_cp hsk hℓs
    (OfKernel.kernel_ofKernel.trans (scalarOpKernel_self_eq_positiveDefiniteKernelOperator ℓ))
    M hMinv

end MultiplierInvariantQuotient

end Papers.arxiv_2405_16319
