module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owe Axelsson, Dovod Khojasteh Slakuyeh, "A
   modified version of the PRESB preconditioner for a class of non-Hermitian complex systems of
   linear equations", arXiv:2402.11184 (v1), https://arxiv.org/abs/2402.11184v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_11184/README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2402_11184.Defs

/-!
# Spectral Analysis and Conditioning of the MPRESB Preconditioner

Formalization of the spectral characterization, Cartesian Hermitian/skew-Hermitian splitting,
and Euclidean condition-number bound for the modified PRESB (MPRESB) preconditioner `R` from
Section 2 of Axelsson and Salkuyeh (`arXiv:2402.11184v1`).

## Main declarations

- Block-triangular inverse and similarity reduction:
  `mpresbFactorMatrix_inv`, `mpresbFactorMatrix_inv_mul_presbFactorMatrix`,
  `mpresb_inv_mul_presb_eq_conj`, `spectrum_mpresb_inv_mul_presb_eq_union`.
- Quadratic-form sign and reality identities:
  `star_dotProduct_add_half_add_conjTranspose_pos`,
  `re_star_dotProduct_conjTranspose_sub_eq_zero`.
- Eigenvalue characterization of `R⁻¹ * Q`:
  `mpresb_inv_mul_presb_eigenvalue_formula`.
- Hermitian/skew-Hermitian decomposition and Hermitian specialization:
  `hermitianPart`, `hermitianPart_def`, `skewHermitianPart`, `skewHermitianPart_def`,
  `hermitianPart_add_skewHermitianPart`, `isHermitian_hermitianPart`,
  `conjTranspose_skewHermitianPart`, `conjTranspose_sub_eq_neg_two_smul_skewHermitianPart`,
  `mpresb_inv_mul_presb_eigenvalue_eq_one_of_isHermitian`.
- Preconditioned system factorization and `ℓ₂` condition-number bound:
  `mpresb_inv_mul_system_eq_mul`, `l2CondNumber_mpresb_inv_mul_system_le`.
- Non-vacuity witness:
  `exists_mpresb_nonHermitian_spectral_witness`.

## Source correspondence

- `DKS-OA-Mod.tex`, `\label{Thm2}` (lines 233–287):
  `mpresbFactorMatrix_inv`, `mpresbFactorMatrix_inv_mul_presbFactorMatrix`,
  `mpresb_inv_mul_presb_eq_conj`, `spectrum_mpresb_inv_mul_presb_eq_union`,
  `star_dotProduct_add_half_add_conjTranspose_pos`,
  `re_star_dotProduct_conjTranspose_sub_eq_zero`, `mpresb_inv_mul_presb_eigenvalue_formula`.
- `DKS-OA-Mod.tex`, `\label{Sec2}` (lines 289–297):
  `hermitianPart`, `skewHermitianPart`, `hermitianPart_add_skewHermitianPart`,
  `isHermitian_hermitianPart`, `conjTranspose_skewHermitianPart`,
  `conjTranspose_sub_eq_neg_two_smul_skewHermitianPart`,
  `mpresb_inv_mul_presb_eigenvalue_eq_one_of_isHermitian`.
- `DKS-OA-Mod.tex`, `\label{Sec2}` (lines 302–312):
  `mpresb_inv_mul_system_eq_mul`, `l2CondNumber_mpresb_inv_mul_system_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2402_11184

/-! ### 1. Block-triangular inverse, similarity reduction, and spectrum decomposition -/

section SimilarityAndSpectrum

private lemma spectrum_conj_of_isUnit {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    {P : Matrix m m K} (hP : IsUnit P) (M : Matrix m m K) :
    spectrum K (P⁻¹ * M * P) = spectrum K M := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  ext lam
  simp only [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨fun ⟨v, hv, hMv⟩ ↦ ⟨P *ᵥ v, fun hPv ↦ hv ?_, ?_⟩,
    fun ⟨w, hw, hMw⟩ ↦ ⟨P⁻¹ *ᵥ w, fun hPw ↦ hw ?_, ?_⟩⟩
  · have h := congrArg (P⁻¹ *ᵥ ·) hPv
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, one_mulVec, mulVec_zero] at h
  · calc
      M *ᵥ (P *ᵥ v) = (P * (P⁻¹ * M * P)) *ᵥ v := by
        rw [mulVec_mulVec, ← Matrix.mul_assoc P (P⁻¹ * M) P, ← Matrix.mul_assoc P P⁻¹ M,
          Matrix.mul_nonsing_inv P hPdet, Matrix.one_mul]
      _ = P *ᵥ ((P⁻¹ * M * P) *ᵥ v) := by rw [mulVec_mulVec]
      _ = lam • (P *ᵥ v) := by rw [hMv, mulVec_smul]
  · have h := congrArg (P *ᵥ ·) hPw
    rwa [mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet, one_mulVec, mulVec_zero] at h
  · calc
      (P⁻¹ * M * P) *ᵥ (P⁻¹ *ᵥ w) = P⁻¹ *ᵥ (M *ᵥ w) := by
        rw [← mulVec_mulVec (M := P⁻¹ * M) (N := P), mulVec_mulVec (M := P) (N := P⁻¹),
          Matrix.mul_nonsing_inv P hPdet, one_mulVec, mulVec_mulVec]
      _ = lam • (P⁻¹ *ᵥ w) := by rw [hMw, mulVec_smul]

private lemma mem_spectrum_iff_det_sub_smul_eq_zero {k K : Type*} [Fintype k] [DecidableEq k]
    [Field K] (M : Matrix k k K) (lam : K) :
    lam ∈ spectrum K M ↔ (M - lam • 1).det = 0 := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

private lemma spectrum_fromBlocks_zero₁₂ {m n K : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Field K]
    (A : Matrix m m K) (C : Matrix n m K) (D : Matrix n n K) :
    spectrum K (fromBlocks A 0 C D) = spectrum K A ∪ spectrum K D := by
  ext lam
  rw [Set.mem_union, mem_spectrum_iff_det_sub_smul_eq_zero, mem_spectrum_iff_det_sub_smul_eq_zero,
    mem_spectrum_iff_det_sub_smul_eq_zero]
  have hsub : fromBlocks A 0 C D - lam • (1 : Matrix (m ⊕ n) (m ⊕ n) K) =
      fromBlocks (A - lam • 1) 0 C (D - lam • 1) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [hsub, Matrix.det_fromBlocks_zero₁₂, mul_eq_zero]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Explicit lower block-triangular inverse of `mpresbFactorMatrix F G` when `F` is HPD and `G` is
accretive. -/
theorem mpresbFactorMatrix_inv {F G : Matrix n n ℂ} (hF : F.PosDef) (hG : G.IsAccretive) :
    (mpresbFactorMatrix F G)⁻¹ =
      fromBlocks (F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ 0
        (-(F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ * ((1 / 2 : ℂ) • (G + Gᴴ)) *
          (F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹)
        (F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ := by
  have hH : IsUnit (F + (1 / 2 : ℂ) • (G + Gᴴ)) := isUnit_add_half_add_conjTranspose hF hG
  rw [mpresbFactorMatrix_def]
  exact (fromBlocks_lowerTriangular_inv hH hH).2

/-- Lower block-triangular product `(mpresbFactorMatrix F G)⁻¹ * presbFactorMatrix F G` with
diagonal blocks `(F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ * (F + G)` and
`(F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ * (F + Gᴴ)`. -/
theorem mpresbFactorMatrix_inv_mul_presbFactorMatrix {F G : Matrix n n ℂ} (hF : F.PosDef)
    (hG : G.IsAccretive) :
    (mpresbFactorMatrix F G)⁻¹ * presbFactorMatrix F G =
      fromBlocks ((F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ * (F + G)) 0
        ((-(F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ * ((1 / 2 : ℂ) • (G + Gᴴ)) *
            (F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹) * (F + G) +
          (F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ * G)
        ((F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ * (F + Gᴴ)) := by
  rw [mpresbFactorMatrix_inv hF hG, presbFactorMatrix_def, fromBlocks_multiply]
  simp

/-- Similarity identity relating `(mpresbMatrix F G)⁻¹ * presbMatrix F G` to the lower
block-triangular product `(mpresbFactorMatrix F G)⁻¹ * presbFactorMatrix F G`. -/
theorem mpresb_inv_mul_presb_eq_conj (F G : Matrix n n ℂ) :
    (mpresbMatrix F G)⁻¹ * presbMatrix F G =
      invUnitUpperBlock n * ((mpresbFactorMatrix F G)⁻¹ * presbFactorMatrix F G) *
        unitUpperBlock n := by
  rw [mpresbMatrix_eq_factorization, presbMatrix_eq_factorization, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, inv_unitUpperBlock, inv_invUnitUpperBlock]
  calc
    invUnitUpperBlock n * ((mpresbFactorMatrix F G)⁻¹ * unitUpperBlock n) *
        (invUnitUpperBlock n * presbFactorMatrix F G * unitUpperBlock n)
        = invUnitUpperBlock n * (mpresbFactorMatrix F G)⁻¹ *
            (unitUpperBlock n * invUnitUpperBlock n) * presbFactorMatrix F G *
            unitUpperBlock n := by
          simp only [Matrix.mul_assoc]
    _ = invUnitUpperBlock n * ((mpresbFactorMatrix F G)⁻¹ * presbFactorMatrix F G) *
          unitUpperBlock n := by
          rw [unitUpperBlock_mul_invUnitUpperBlock, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

/-- Decomposition of `spectrum ℂ ((mpresbMatrix F G)⁻¹ * presbMatrix F G)` as the union of the
spectra of `(F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ * (F + G)` and
`(F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ * (F + Gᴴ)`. -/
theorem spectrum_mpresb_inv_mul_presb_eq_union {F G : Matrix n n ℂ} (hF : F.PosDef)
    (hG : G.IsAccretive) :
    spectrum ℂ ((mpresbMatrix F G)⁻¹ * presbMatrix F G) =
      spectrum ℂ ((F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ * (F + G)) ∪
        spectrum ℂ ((F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ * (F + Gᴴ)) := by
  rw [mpresb_inv_mul_presb_eq_conj, ← inv_unitUpperBlock,
    spectrum_conj_of_isUnit isUnit_unitUpperBlock,
    mpresbFactorMatrix_inv_mul_presbFactorMatrix hF hG, spectrum_fromBlocks_zero₁₂]

end SimilarityAndSpectrum

/-! ### 2. Quadratic-form positivity, pure-imaginary skew-Hermitian forms, and eigenvalue formula -/

section EigenvalueFormula

variable {n : Type*} [Fintype n]

private lemma star_dotProduct_conjTranspose_mulVec (G : Matrix n n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ Gᴴ *ᵥ x = star (star x ⬝ᵥ G *ᵥ x) := by
  rw [dotProduct_mulVec, ← conjTranspose_conjTranspose G, ← star_mulVec,
    dotProduct_comm, star_dotProduct]
  simp [dotProduct_comm]

/-- The quadratic form `star x ⬝ᵥ (Gᴴ - G) *ᵥ x` has zero real part for every vector `x`. -/
theorem re_star_dotProduct_conjTranspose_sub_eq_zero (G : Matrix n n ℂ) (x : n → ℂ) :
    (star x ⬝ᵥ (Gᴴ - G) *ᵥ x).re = 0 := by
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, star_dotProduct_conjTranspose_mulVec,
    Complex.star_def, Complex.conj_re, sub_self]

variable [DecidableEq n]

/-- Strict positivity of the quadratic form of `F + (1 / 2 : ℂ) • (G + Gᴴ)` on nonzero vectors
when `F` is HPD and `G` is accretive. -/
theorem star_dotProduct_add_half_add_conjTranspose_pos {F G : Matrix n n ℂ} (hF : F.PosDef)
    (hG : G.IsAccretive) {x : n → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ (F + (1 / 2 : ℂ) • (G + Gᴴ)) *ᵥ x).re :=
  (posDef_add_half_add_conjTranspose hF hG).re_dotProduct_pos hx

private lemma isAccretive_conjTranspose {G : Matrix n n ℂ} (hG : G.IsAccretive) :
    Gᴴ.IsAccretive := by
  rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose, conjTranspose_conjTranspose, add_comm]
  exact Matrix.isAccretive_iff_posSemidef_add_conjTranspose.mp hG

private lemma eigenvalue_left_factor {F G : Matrix n n ℂ} (hF : F.PosDef) (hG : G.IsAccretive)
    {lam : ℂ} (hlam : lam ∈ spectrum ℂ ((F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ * (F + G))) :
    lam.re = 1 ∧
      ∃ x : n → ℂ, x ≠ 0 ∧
        (lam.im : ℂ) =
          -((1 / (2 * Complex.I)) *
            ((star x ⬝ᵥ (Gᴴ - G) *ᵥ x) / (star x ⬝ᵥ (F + (1 / 2 : ℂ) • (G + Gᴴ)) *ᵥ x))) ∧
        lam.im =
          -((1 / 2) * (star x ⬝ᵥ (Gᴴ - G) *ᵥ x).im /
            (star x ⬝ᵥ (F + (1 / 2 : ℂ) • (G + Gᴴ)) *ᵥ x).re) := by
  obtain ⟨x, hx, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
  let H : Matrix n n ℂ := F + (1 / 2 : ℂ) • (G + Gᴴ)
  have hHpd : H.PosDef := posDef_add_half_add_conjTranspose hF hG
  have hHdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hHpd.isUnit
  have hFGx : (F + G) *ᵥ x = lam • (H *ᵥ x) := by
    have hmul := congrArg (H *ᵥ ·) heig
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv H hHdet, Matrix.one_mul,
      mulVec_smul] at hmul
  have hsplit : F + G = H - (1 / 2 : ℂ) • (Gᴴ - G) := by
    ext i j
    simp only [H, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  set d : ℂ := star x ⬝ᵥ H *ᵥ x
  set c : ℂ := star x ⬝ᵥ (Gᴴ - G) *ᵥ x
  have hd_pos : 0 < d.re := star_dotProduct_add_half_add_conjTranspose_pos hF hG hx
  have hd_im : d.im = 0 := (Complex.pos_iff.mp (hHpd.dotProduct_mulVec_pos hx)).2.symm
  have hd_ne : d ≠ 0 := fun hd0 ↦ hd_pos.ne' (by simp [hd0])
  have hc_re : c.re = 0 := re_star_dotProduct_conjTranspose_sub_eq_zero G x
  have hquad : d - (1 / 2 : ℂ) * c = lam * d := by
    have hdot := congrArg (star x ⬝ᵥ ·) hFGx
    rw [hsplit, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at hdot
    exact hdot
  have hlam_eq : lam = 1 - (1 / 2 : ℂ) * (c / d) := by
    apply mul_right_cancel₀ hd_ne
    calc
      lam * d = d - (1 / 2 : ℂ) * c := hquad.symm
      _ = (1 - (1 / 2 : ℂ) * (c / d)) * d := by
        rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ c hd_ne]
  have hd_ofReal : d = (d.re : ℂ) := Complex.ext rfl hd_im
  have hc_ofReal : c = (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hc_re]
  have hratio : c / d = ((c.im / d.re : ℝ) : ℂ) * Complex.I := by
    calc
      c / d = ((c.im : ℂ) * Complex.I) / (d.re : ℂ) := by
        conv_lhs => rw [hc_ofReal, hd_ofReal]
      _ = ((c.im : ℂ) / (d.re : ℂ)) * Complex.I := by ring
      _ = ((c.im / d.re : ℝ) : ℂ) * Complex.I := by rw [Complex.ofReal_div]
  have hlam_im : lam.im = -((1 / 2) * c.im / d.re) := by
    rw [hlam_eq, hratio]
    simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, Complex.div_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      add_zero, neg_inj]
    norm_num
    ring
  have hlam_re : lam.re = 1 := by
    rw [hlam_eq, hratio]
    simp
  refine ⟨hlam_re, x, hx, ?_, hlam_im⟩
  rw [hlam_im, Complex.ofReal_neg, hratio]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  push_cast
  ring

/-- **Eigenvalue characterization for `R⁻¹ * Q`**: when `F` is Hermitian positive definite and `G`
is accretive, every eigenvalue `lam ∈ spectrum ℂ ((mpresbMatrix F G)⁻¹ * presbMatrix F G)` has real
part `lam.re = 1` and imaginary part given by
`± (1 / (2 * i)) * (x* (Gᴴ - G) x) / (x* (F + (1 / 2) (G + Gᴴ)) x)` for some nonzero vector `x`.
-/
theorem mpresb_inv_mul_presb_eigenvalue_formula {F G : Matrix n n ℂ} (hF : F.PosDef)
    (hG : G.IsAccretive) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ ((mpresbMatrix F G)⁻¹ * presbMatrix F G)) :
    lam.re = 1 ∧
      ∃ x : n → ℂ, x ≠ 0 ∧
        (((lam.im : ℂ) =
            (1 / (2 * Complex.I)) *
              ((star x ⬝ᵥ (Gᴴ - G) *ᵥ x) / (star x ⬝ᵥ (F + (1 / 2 : ℂ) • (G + Gᴴ)) *ᵥ x)) ∨
          (lam.im : ℂ) =
            -((1 / (2 * Complex.I)) *
              ((star x ⬝ᵥ (Gᴴ - G) *ᵥ x) / (star x ⬝ᵥ (F + (1 / 2 : ℂ) • (G + Gᴴ)) *ᵥ x)))) ∧
        (lam.im =
            (1 / 2) * (star x ⬝ᵥ (Gᴴ - G) *ᵥ x).im /
              (star x ⬝ᵥ (F + (1 / 2 : ℂ) • (G + Gᴴ)) *ᵥ x).re ∨
          lam.im =
            -((1 / 2) * (star x ⬝ᵥ (Gᴴ - G) *ᵥ x).im /
              (star x ⬝ᵥ (F + (1 / 2 : ℂ) • (G + Gᴴ)) *ᵥ x).re))) := by
  rw [spectrum_mpresb_inv_mul_presb_eq_union hF hG, Set.mem_union] at hlam
  rcases hlam with hW | hV
  · obtain ⟨hre, x, hx, hcim, hrim⟩ := eigenvalue_left_factor hF hG hW
    exact ⟨hre, x, hx, Or.inr hcim, Or.inr hrim⟩
  · have hV' :
        lam ∈ spectrum ℂ ((F + (1 / 2 : ℂ) • (Gᴴ + Gᴴᴴ))⁻¹ * (F + Gᴴ)) := by
      simpa only [conjTranspose_conjTranspose, add_comm (Gᴴ : Matrix n n ℂ) G] using hV
    obtain ⟨hre, x, hx, hcim, hrim⟩ := eigenvalue_left_factor hF (isAccretive_conjTranspose hG) hV'
    have hnum : star x ⬝ᵥ (Gᴴᴴ - Gᴴ) *ᵥ x = -(star x ⬝ᵥ (Gᴴ - G) *ᵥ x) := by
      rw [conjTranspose_conjTranspose, ← neg_sub Gᴴ G, neg_mulVec, dotProduct_neg]
    have hden :
        star x ⬝ᵥ (F + (1 / 2 : ℂ) • (Gᴴ + Gᴴᴴ)) *ᵥ x =
          star x ⬝ᵥ (F + (1 / 2 : ℂ) • (G + Gᴴ)) *ᵥ x := by
      rw [conjTranspose_conjTranspose, add_comm (Gᴴ : Matrix n n ℂ) G]
    refine ⟨hre, x, hx, Or.inl ?_, Or.inl ?_⟩
    · rw [hcim, hnum, hden, neg_div, mul_neg, neg_neg]
    · rw [hrim, hnum, hden, Complex.neg_im]
      ring

end EigenvalueFormula

/-! ### 3. Hermitian/skew-Hermitian decomposition and Hermitian specialization -/

section HermitianSkewHermitian

variable {n : Type*}

/-- The Hermitian part `(1 / 2 : ℂ) • (G + Gᴴ)` of a complex square matrix `G`. -/
def hermitianPart (G : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (G + Gᴴ)

/-- Definitional expansion of `hermitianPart`. -/
theorem hermitianPart_def (G : Matrix n n ℂ) :
    hermitianPart G = (1 / 2 : ℂ) • (G + Gᴴ) :=
  rfl

/-- The skew-Hermitian part `(1 / 2 : ℂ) • (G - Gᴴ)` of a complex square matrix `G`. -/
def skewHermitianPart (G : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (G - Gᴴ)

/-- Definitional expansion of `skewHermitianPart`. -/
theorem skewHermitianPart_def (G : Matrix n n ℂ) :
    skewHermitianPart G = (1 / 2 : ℂ) • (G - Gᴴ) :=
  rfl

/-- Cartesian decomposition `hermitianPart G + skewHermitianPart G = G`. -/
theorem hermitianPart_add_skewHermitianPart (G : Matrix n n ℂ) :
    hermitianPart G + skewHermitianPart G = G := by
  rw [hermitianPart_def, skewHermitianPart_def, ← smul_add, add_add_sub_cancel, ← two_smul ℂ G,
    smul_smul]
  norm_num

/-- The Hermitian part `hermitianPart G` is Hermitian. -/
theorem isHermitian_hermitianPart (G : Matrix n n ℂ) : (hermitianPart G).IsHermitian := by
  ext i j
  simp only [hermitianPart_def, conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, RCLike.star_def, map_mul, map_add, map_div₀, map_one, map_ofNat,
    starRingEnd_self_apply, add_comm (starRingEnd ℂ (G j i))]

/-- The skew-Hermitian part satisfies `(skewHermitianPart G)ᴴ = -skewHermitianPart G`. -/
theorem conjTranspose_skewHermitianPart (G : Matrix n n ℂ) :
    (skewHermitianPart G)ᴴ = -skewHermitianPart G := by
  ext i j
  simp only [skewHermitianPart_def, conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, RCLike.star_def, map_mul, map_sub, map_div₀, map_one,
    map_ofNat, starRingEnd_self_apply]
  ring

/-- Expression `Gᴴ - G = -(2 : ℂ) • skewHermitianPart G` in terms of `skewHermitianPart G`. -/
theorem conjTranspose_sub_eq_neg_two_smul_skewHermitianPart (G : Matrix n n ℂ) :
    Gᴴ - G = -(2 : ℂ) • skewHermitianPart G := by
  rw [skewHermitianPart_def, smul_smul]
  norm_num

/-- When `G` is Hermitian (`skewHermitianPart G = 0`), every eigenvalue of
`(mpresbMatrix F G)⁻¹ * presbMatrix F G` equals `1`. -/
theorem mpresb_inv_mul_presb_eigenvalue_eq_one_of_isHermitian [Fintype n] [DecidableEq n]
    {F G : Matrix n n ℂ} (hF : F.PosDef) (hG : G.IsAccretive) (hGherm : G.IsHermitian) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ ((mpresbMatrix F G)⁻¹ * presbMatrix F G)) :
    lam = 1 := by
  obtain ⟨hre, x, _, _, him_cases⟩ := mpresb_inv_mul_presb_eigenvalue_formula hF hG hlam
  have hzero : (star x ⬝ᵥ (Gᴴ - G) *ᵥ x).im = 0 := by
    rw [hGherm.eq, sub_self, zero_mulVec, dotProduct_zero, Complex.zero_im]
  have him : lam.im = 0 := by
    rcases him_cases with h | h <;> simp [h, hzero]
  exact Complex.ext hre him

end HermitianSkewHermitian

/-! ### 4. Preconditioned system factorization and Euclidean condition-number bound -/

section Conditioning

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Multiplicative splitting `(mpresbMatrix F G)⁻¹ * blockSystemMatrix F G =
((mpresbMatrix F G)⁻¹ * presbMatrix F G) * ((presbMatrix F G)⁻¹ * blockSystemMatrix F G)`
when `F` is HPD and `G` is accretive. -/
theorem mpresb_inv_mul_system_eq_mul {F G : Matrix n n ℂ} (hF : F.PosDef)
    (hG : G.IsAccretive) :
    (mpresbMatrix F G)⁻¹ * blockSystemMatrix F G =
      ((mpresbMatrix F G)⁻¹ * presbMatrix F G) *
        ((presbMatrix F G)⁻¹ * blockSystemMatrix F G) := by
  have hQ : IsUnit (presbMatrix F G) := isUnit_presbMatrix hF hG
  have hQdet : IsUnit (presbMatrix F G).det := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  calc
    (mpresbMatrix F G)⁻¹ * blockSystemMatrix F G
        = (mpresbMatrix F G)⁻¹ * (presbMatrix F G * (presbMatrix F G)⁻¹) *
            blockSystemMatrix F G := by
          rw [Matrix.mul_nonsing_inv _ hQdet, Matrix.mul_one]
    _ = ((mpresbMatrix F G)⁻¹ * presbMatrix F G) *
          ((presbMatrix F G)⁻¹ * blockSystemMatrix F G) := by
          simp only [Matrix.mul_assoc]

/-- Submultiplicative Euclidean `ℓ₂` condition-number bound
`((mpresbMatrix F G)⁻¹ * blockSystemMatrix F G).l2CondNumber ≤
((mpresbMatrix F G)⁻¹ * presbMatrix F G).l2CondNumber *
((presbMatrix F G)⁻¹ * blockSystemMatrix F G).l2CondNumber`. -/
theorem l2CondNumber_mpresb_inv_mul_system_le {F G : Matrix n n ℂ} (hF : F.PosDef)
    (hG : G.IsAccretive) :
    ((mpresbMatrix F G)⁻¹ * blockSystemMatrix F G).l2CondNumber ≤
      ((mpresbMatrix F G)⁻¹ * presbMatrix F G).l2CondNumber *
        ((presbMatrix F G)⁻¹ * blockSystemMatrix F G).l2CondNumber := by
  rw [mpresb_inv_mul_system_eq_mul hF hG]
  exact Matrix.l2CondNumber_mul_le _ _

end Conditioning

/-! ### 5. Non-vacuity witness on `Fin 2` -/

section Witness

/-- Non-vacuity witness on `Fin 2`: for `F = 1` (Hermitian positive definite) and
`G = Matrix.of ![![1, 1], ![-1, 1]]` (accretive and non-Hermitian, `Gᴴ ≠ G`),
`lam = 1 + (1 / 2 : ℂ) * Complex.I` is an eigenvalue of `(mpresbMatrix F G)⁻¹ * presbMatrix F G`
with `lam.re = 1` and `lam.im ≠ 0`. -/
theorem exists_mpresb_nonHermitian_spectral_witness :
    ∃ (F G : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ),
      F.PosDef ∧ G.IsAccretive ∧ Gᴴ ≠ G ∧
        lam ∈ spectrum ℂ ((mpresbMatrix F G)⁻¹ * presbMatrix F G) ∧
        lam.re = 1 ∧ lam.im ≠ 0 := by
  let F : Matrix (Fin 2) (Fin 2) ℂ := 1
  let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![-1, 1]]
  let lam : ℂ := 1 + (1 / 2 : ℂ) * Complex.I
  have hF : F.PosDef := Matrix.PosDef.one
  have hGG : G + Gᴴ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G] <;> ring
  have hG : G.IsAccretive := by
    rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose, hGG]
    convert (Matrix.PosDef.one (n := Fin 2) (R := ℂ)).posSemidef.smul
      (show (0 : ℝ) ≤ 2 by norm_num) using 1
  have hG_ne : Gᴴ ≠ G := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp [G] at h01
    norm_num at h01
  have hH : F + (1 / 2 : ℂ) • (G + Gᴴ) = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hGG]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F] <;> norm_num
  have hHinv : (F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hH]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  let x : Fin 2 → ℂ := ![1, Complex.I]
  have hx : x ≠ 0 := by
    intro hx0
    have h0 := congrFun hx0 0
    simp [x] at h0
  have heig : ((F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ * (F + G)) *ᵥ x = lam • x := by
    rw [hHinv]
    ext i
    fin_cases i
    · simp [F, G, x, lam, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [F, G, x, lam, mulVec, dotProduct, Fin.sum_univ_two]
      ring_nf
      simp [Complex.I_sq]
      ring
  have hlam_W : lam ∈ spectrum ℂ ((F + (1 / 2 : ℂ) • (G + Gᴴ))⁻¹ * (F + G)) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨x, hx, heig⟩
  have hlam : lam ∈ spectrum ℂ ((mpresbMatrix F G)⁻¹ * presbMatrix F G) := by
    rw [spectrum_mpresb_inv_mul_presb_eq_union hF hG]
    exact Or.inl hlam_W
  refine ⟨F, G, lam, hF, hG, hG_ne, hlam, ?_, ?_⟩
  · simp [lam]
  · simp [lam]

end Witness

end Papers.arxiv_2402_11184
