module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.Defs

import PaperLib.Analysis.ReproducingKernel.Leech

import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Shimorin Certificates: Basic Properties, Zero-Pattern Restrictions, and Single-Point Promotion

This module formalizes Section 3.1 of McCullough and Tsikalas, *"The complete Pick property for
pairs of kernels and Shimorin's factorization"* (`arXiv:2405.16319`), using the certificate
predicates `IsStrongShimorinCertificate`, `HasStrongShimorinCertificate`, `IsShimorinCertificate`,
and `HasShimorinCertificate` from `Papers.arxiv_2405_16319.Defs`:

1. **Diagonal-kernel Shimorin certificate and `3 × 3` separating counterexample**:
`isShimorinCertificate_diag_of_posSemidef` shows that `(k, δ)` always
   admits a Shimorin certificate for any positive-semidefinite kernel `k` with nonvanishing
   diagonal, and `exists_hasShimorinCertificate_not_hasStrongShimorinCertificate` exhibits a
   `3 × 3` positive-semidefinite matrix `k` on `Fin 3` for which `(k, I₃)` has a Shimorin
   certificate but no strong Shimorin certificate.
2. **Zero-pattern restrictions from Shimorin inequalities**:
   `posSemidef_schur_sub_mul_diag_le_one`, `eq_zero_of_posSemidef_schur_sub_mul_of_diag_eq_one`,
   `eq_zero_or_eq_one_of_posSemidef_schur_sub_mul`,
   `one_le_re_diag_of_posSemidef_mul_sub_schur_of_eq_zero`,
   `diag_eq_one_of_posSemidef_mul_sub_schur_of_eq_zero`,
   `eq_zero_or_eq_one_of_posSemidef_mul_sub_schur`,
   `eq_zero_right_of_shimorin_ineq_of_eq_zero_left`, and
   `zero_dichotomy_of_hasShimorinCertificate`.
3. **Single-point strict-contraction promotion**:
   `isStrongShimorinCertificate_of_single_point_lt_one` constructs an explicit strong Shimorin
   certificate `s(w, v) = (k w z₀ * k z₀ v / k z₀ z₀) * (1 - p w v)⁻¹` whenever a single point
   `z₀` admits `p ⪰ 0` with `(p x x).re < 1` satisfying the two Shimorin inequalities at `z₀`.

## Main declarations

* `Papers.arxiv_2405_16319.isShimorinCertificate_diag_of_posSemidef`,
  `Papers.arxiv_2405_16319.exists_hasShimorinCertificate_not_hasStrongShimorinCertificate`.
* `Papers.arxiv_2405_16319.posSemidef_schur_sub_mul_diag_le_one`,
  `Papers.arxiv_2405_16319.eq_zero_of_posSemidef_schur_sub_mul_of_diag_eq_one`,
  `Papers.arxiv_2405_16319.eq_zero_or_eq_one_of_posSemidef_schur_sub_mul`,
  `Papers.arxiv_2405_16319.one_le_re_diag_of_posSemidef_mul_sub_schur_of_eq_zero`,
  `Papers.arxiv_2405_16319.diag_eq_one_of_posSemidef_mul_sub_schur_of_eq_zero`,
  `Papers.arxiv_2405_16319.eq_zero_or_eq_one_of_posSemidef_mul_sub_schur`,
  `Papers.arxiv_2405_16319.eq_zero_right_of_shimorin_ineq_of_eq_zero_left`,
  `Papers.arxiv_2405_16319.zero_dichotomy_of_hasShimorinCertificate`.
* `Papers.arxiv_2405_16319.isStrongShimorinCertificate_of_single_point_lt_one`.

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Example 3.3 (anykernel): `isShimorinCertificate_diag_of_posSemidef`,
  `exists_hasShimorinCertificate_not_hasStrongShimorinCertificate`.
* Lemma 3.5 (l:zeroslemma): `posSemidef_schur_sub_mul_diag_le_one`,
  `eq_zero_of_posSemidef_schur_sub_mul_of_diag_eq_one`,
  `eq_zero_or_eq_one_of_posSemidef_schur_sub_mul`,
  `one_le_re_diag_of_posSemidef_mul_sub_schur_of_eq_zero`,
  `diag_eq_one_of_posSemidef_mul_sub_schur_of_eq_zero`,
  `eq_zero_or_eq_one_of_posSemidef_mul_sub_schur`,
  `eq_zero_right_of_shimorin_ineq_of_eq_zero_left`,
  `zero_dichotomy_of_hasShimorinCertificate`.
* Proposition 3.4 (shim=cert): `isStrongShimorinCertificate_of_single_point_lt_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Private Positivity Helpers -/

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
    conj (k z w) = k w z := by
  simpa [RCLike.star_def] using hk.isHermitian.apply w z

private lemma psd_norm_sq_le {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (z w : X) :
    ‖k z w‖ ^ 2 ≤ (k z z).re * (k w w).re := by
  simpa [RCLike.normSq_eq_def'] using hk.normSq_le z w

private lemma psd_rankOne_conj (f : X → ℂ) :
    Matrix.PosSemidef fun z w ↦ f z * conj (f w) := by
  have heq : (fun z w ↦ star (star (f z)) * star (f w)) = fun z w ↦ f z * conj (f w) := by
    ext z w; simp [RCLike.star_def]
  exact heq ▸ TauCeti.posSemidef_rankOne (fun z ↦ star (f z))

private lemma psd_rankOne_schur {k : X → X → ℂ} (hk : Matrix.PosSemidef k) {z₀ : X}
    (hz₀ : k z₀ z₀ ≠ 0) :
    Matrix.PosSemidef fun w v ↦ k w z₀ * k z₀ v / k z₀ z₀ := by
  have hpos : 0 < (k z₀ z₀).re := psd_re_diag_pos hk hz₀
  let r : ℂ := ((√(k z₀ z₀).re : ℝ) : ℂ)
  have hr_sq : r * r = k z₀ z₀ := by
    dsimp only [r]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, ← psd_diag_eq_ofReal_re hk z₀]
  have heq : (fun w v ↦ k w z₀ * k z₀ v / k z₀ z₀) =
      fun w v ↦ (k w z₀ / r) * conj (k v z₀ / r) := by
    ext w v
    rw [map_div₀, psd_conj_apply hk v z₀, show conj r = r from Complex.conj_ofReal _,
      div_mul_div_comm, hr_sq]
  exact heq ▸ psd_rankOne_conj (fun w ↦ k w z₀ / r)

private lemma psd_inv_one_sub_of_re_lt_one {p : X → X → ℂ} (hp : Matrix.PosSemidef p)
    (hp_lt : ∀ x, (p x x).re < 1) :
    (∀ z w, 1 - p z w ≠ 0) ∧ Matrix.PosSemidef fun z w ↦ (1 - p z w)⁻¹ := by
  let E := hp.KolmogorovSpace
  let b : X → E := hp.kolmogorovFeature
  have hb (x : X) : ‖b x‖ < 1 := by
    have hsq : ‖b x‖ ^ 2 < 1 := by
      rw [Matrix.PosSemidef.norm_kolmogorovFeature_sq hp]; exact hp_lt x
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hinner (z w : X) : ⟪b z, b w⟫_ℂ = p z w := Matrix.PosSemidef.inner_kolmogorovFeature hp z w
  have hne (z w : X) : 1 - p z w ≠ 0 := by
    rw [← hinner z w]
    exact TauCeti.one_sub_inner_ne_zero_of_mem_ball ℂ
      ⟨b z, mem_ball_zero_iff.mpr (hb z)⟩ ⟨b w, mem_ball_zero_iff.mpr (hb w)⟩
  refine ⟨hne, ?_⟩
  let f : X → Metric.ball (0 : E) 1 := fun x ↦ ⟨b x, mem_ball_zero_iff.mpr (hb x)⟩
  have heq : (fun z w ↦ (1 - p z w)⁻¹) =
      Matrix.submatrix (Matrix.of (TauCeti.druryArvesonKernel ℂ (E := E))) f f := by
    ext z w; simp [f, TauCeti.druryArvesonKernel_def, hinner]
  exact heq ▸ (TauCeti.posSemidef_druryArvesonKernel ℂ (E := E)).submatrix f

end PrivateHelpers

/-! ### 2. Diagonal-Kernel Construction and Separating Counterexample -/

section ExampleAnyKernel

/-- For any positive-semidefinite scalar kernel `k` with nonvanishing diagonal on `X`, taking
`ℓ(z, w) = δ_{z, w}` and `p(t)(z, w) = 0` when `z = t ∨ w = t` and `1` otherwise yields a
Shimorin certificate for `(k, ℓ)`. -/
theorem isShimorinCertificate_diag_of_posSemidef {X : Type*} [DecidableEq X] {k : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0) :
    IsShimorinCertificate k (fun z w ↦ if z = w then (1 : ℂ) else 0)
      (fun t z w ↦ if z = t ∨ w = t then (0 : ℂ) else 1) := by
  rw [isShimorinCertificate_iff]
  intro t
  let χ : X → ℂ := fun z ↦ if z = t then 0 else 1
  have hp_eq : (fun z w ↦ if z = t ∨ w = t then (0 : ℂ) else (1 : ℂ)) =
      fun z w ↦ χ z * conj (χ w) := by
    ext z w; by_cases hz : z = t <;> by_cases hw : w = t <;> simp [χ, hz, hw]
  have hp_psd : Matrix.PosSemidef fun z w ↦ if z = t ∨ w = t then (0 : ℂ) else (1 : ℂ) :=
    hp_eq ▸ psd_rankOne_conj χ
  have hℓ_zero : (fun w v ↦ schurKernel (fun z u ↦ if z = u then (1 : ℂ) else 0) t w v -
      (if w = t ∨ v = t then (0 : ℂ) else 1) * (if w = v then (1 : ℂ) else 0)) = 0 := by
    ext w v; simp only [schurKernel_apply, Pi.zero_apply]
    by_cases hwt : w = t <;> by_cases hvt : v = t <;> by_cases hwv : w = v <;>
      simp [hwt, hvt, hwv] at *
  have hk_rank : (fun w v ↦ (if w = t ∨ v = t then (0 : ℂ) else 1) * k w v -
      schurKernel k t w v) =
      fun w v ↦ (if w = t ∨ v = t then (0 : ℂ) else 1) * (k w t * k t v / k t t) := by
    ext w v; simp only [schurKernel_apply]
    by_cases hwt : w = t <;> by_cases hvt : v = t
    · rw [hwt, hvt]; simp
    · rw [hwt]; simp [mul_div_cancel_left₀ _ (hk_diag t)]
    · rw [hvt]; simp [mul_div_cancel_right₀ _ (hk_diag t)]
    · simp [hwt, hvt]
  refine ⟨hp_psd, hℓ_zero ▸ Matrix.PosSemidef.zero,
    hk_rank ▸ posSemidef_mul' hp_psd (psd_rankOne_schur hk (hk_diag t))⟩

/-- Explicit `3 × 3` separating example: for `k = [[1, 1, 0], [1, 2, 1], [0, 1, 2]]` and `ℓ = I₃`
on `Fin 3`, `k` is positive semidefinite with nonvanishing diagonal, `(k, ℓ)` has a Shimorin
certificate, yet `(k, ℓ)` does not have a strong Shimorin certificate. -/
theorem exists_hasShimorinCertificate_not_hasStrongShimorinCertificate :
    let k : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦
        if i = j then (if i = 0 then 1 else 2)
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
        else 0
    let ℓ : Matrix (Fin 3) (Fin 3) ℂ := (1 : Matrix (Fin 3) (Fin 3) ℂ)
    Matrix.PosSemidef k ∧ (∀ x, k x x ≠ 0) ∧
      HasShimorinCertificate k ℓ ∧ ¬ HasStrongShimorinCertificate k ℓ := by
  intro k ℓ
  let U : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦
      if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2)
      then 1 else 0
  have hk_eq : k = Uᴴ * U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [k, U, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hk_psd : Matrix.PosSemidef k := hk_eq ▸ Matrix.posSemidef_conjTranspose_mul_self U
  have hk_diag : ∀ x : Fin 3, k x x ≠ 0 := by
    intro x; fin_cases x <;> simp [k]
  have hℓ_eq : (ℓ : Fin 3 → Fin 3 → ℂ) = fun z w ↦ if z = w then (1 : ℂ) else 0 := by
    ext i j; simp [ℓ, Matrix.one_apply]
  have hshim : HasShimorinCertificate k ℓ :=
    hasShimorinCertificate_iff.mpr ⟨_, hℓ_eq ▸ isShimorinCertificate_diag_of_posSemidef hk_psd
      hk_diag⟩
  refine ⟨hk_psd, hk_diag, hshim, fun hstrong ↦ ?_⟩
  rcases hasStrongShimorinCertificate_iff.mp hstrong with ⟨s, hs⟩
  rcases isStrongShimorinCertificate_iff.mp hs with ⟨hs_cp, ⟨h, hh_psd, hk_fac⟩, -⟩
  have hs_psd : Matrix.PosSemidef s := hs_cp.posSemidef
  have hs_diag : ∀ x : Fin 3, s x x ≠ 0 := fun x hx ↦
    hk_diag x (by rw [hk_fac x x, hx, mul_zero])
  have hk02 : k 0 2 = 0 := by simp [k]
  have hk01 : k 0 1 ≠ 0 := by simp [k]
  have hk12 : k 1 2 ≠ 0 := by simp [k]
  have h02 : (1 - h 0 2) * s 0 2 = 0 := (hk_fac 0 2).symm.trans hk02
  rcases mul_eq_zero.mp h02 with hh02 | hs02
  · have h1 : h 0 2 = 1 := (sub_eq_zero.mp hh02).symm
    have hle (x : Fin 3) : (h x x).re ≤ 1 := by
      have hkx := psd_re_diag_pos hk_psd (hk_diag x)
      have hsx := psd_re_diag_pos hs_psd (hs_diag x)
      have hre := congrArg Complex.re (hk_fac x x)
      rw [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        psd_im_diag_zero hh_psd x, psd_im_diag_zero hs_psd x, sub_zero, mul_zero, sub_zero] at hre
      nlinarith
    have hcs : ‖h 0 2‖ ^ 2 ≤ (h 0 0).re * (h 2 2).re := psd_norm_sq_le hh_psd 0 2
    rw [h1, norm_one, one_pow] at hcs
    have h00_nonneg : 0 ≤ (h 0 0).re := psd_re_diag_nonneg hh_psd 0
    have h22_nonneg : 0 ≤ (h 2 2).re := psd_re_diag_nonneg hh_psd 2
    have h00_eq : (h 0 0).re = 1 := by nlinarith [hle 0, hle 2]
    have hh00 : h 0 0 = 1 := Complex.ext h00_eq (psd_im_diag_zero hh_psd 0)
    exact hk_diag 0 (by rw [hk_fac 0 0, hh00, sub_self, zero_mul])
  · have hs01 : s 0 1 ≠ 0 := fun h0 ↦ hk01 (by rw [hk_fac 0 1, h0, mul_zero])
    have hs12 : s 1 2 ≠ 0 := fun h0 ↦ hk12 (by rw [hk_fac 1 2, h0, mul_zero])
    exact ne_zero_trans_of_isCompletePickKernel hs_cp hs_diag hs01 hs12 hs02

end ExampleAnyKernel

/-! ### 3. Zero-Pattern Restrictions from Shimorin Inequalities -/

section ZerosLemma

variable {X : Type*}

/-- If `ℓ, p` are positive-semidefinite kernels on `X` with `∀ x, ℓ x x ≠ 0` and
`schurKernel ℓ z - p * ℓ ⪰ 0`, then `(p w w).re ≤ 1` for all `w` and `‖p w v‖ ≤ 1` for all
`w, v`. -/
theorem posSemidef_schur_sub_mul_diag_le_one {ℓ p : X → X → ℂ}
    (hℓ : Matrix.PosSemidef ℓ) (hℓ_diag : ∀ x, ℓ x x ≠ 0) (hp : Matrix.PosSemidef p) {z : X}
    (hℓ_ineq : Matrix.PosSemidef fun w v ↦ schurKernel ℓ z w v - p w v * ℓ w v) :
    (∀ w, (p w w).re ≤ 1) ∧ (∀ w v, ‖p w v‖ ≤ 1) := by
  have hdiag (w : X) : (p w w).re ≤ 1 := by
    have hnonneg : 0 ≤ (schurKernel ℓ z w w - p w w * ℓ w w).re :=
      psd_re_diag_nonneg hℓ_ineq w
    have hℓw_pos : 0 < (ℓ w w).re := psd_re_diag_pos hℓ (hℓ_diag w)
    have hℓz_pos : 0 < (ℓ z z).re := psd_re_diag_pos hℓ (hℓ_diag z)
    have hnum_eq : ℓ w z * ℓ z w = ((‖ℓ w z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← psd_conj_apply hℓ w z, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hfrac_re : (ℓ w z * ℓ z w / ℓ z z).re = ‖ℓ w z‖ ^ 2 / (ℓ z z).re := by
      conv_lhs => rw [hnum_eq, psd_diag_eq_ofReal_re hℓ z]
      rw [← Complex.ofReal_div, Complex.ofReal_re]
    have hmul_re : (p w w * ℓ w w).re = (p w w).re * (ℓ w w).re := by
      rw [Complex.mul_re, psd_im_diag_zero hp w, psd_im_diag_zero hℓ w, mul_zero, sub_zero]
    rw [schurKernel_apply, Complex.sub_re, Complex.sub_re, hfrac_re, hmul_re] at hnonneg
    have hfrac_nonneg : 0 ≤ ‖ℓ w z‖ ^ 2 / (ℓ z z).re :=
      div_nonneg (sq_nonneg _) hℓz_pos.le
    nlinarith
  refine ⟨hdiag, fun w v ↦ ?_⟩
  have hcs : ‖p w v‖ ^ 2 ≤ (p w w).re * (p v v).re := psd_norm_sq_le hp w v
  have h1 : ‖p w v‖ ^ 2 ≤ 1 := by
    nlinarith [hdiag w, hdiag v, psd_re_diag_nonneg hp w, psd_re_diag_nonneg hp v]
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h1)

/-- Under `schurKernel ℓ z - p * ℓ ⪰ 0` (with `ℓ` positive semidefinite and nonvanishing on the
diagonal), if `p w w = 1`, then `ℓ z w = 0`. -/
theorem eq_zero_of_posSemidef_schur_sub_mul_of_diag_eq_one {ℓ p : X → X → ℂ}
    (hℓ : Matrix.PosSemidef ℓ) (hℓ_diag : ∀ x, ℓ x x ≠ 0) {z w : X}
    (hℓ_ineq : Matrix.PosSemidef fun x y ↦ schurKernel ℓ z x y - p x y * ℓ x y)
    (hpw : p w w = 1) : ℓ z w = 0 := by
  have hnonneg : 0 ≤ (schurKernel ℓ z w w - p w w * ℓ w w).re := psd_re_diag_nonneg hℓ_ineq w
  have hℓz_pos : 0 < (ℓ z z).re := psd_re_diag_pos hℓ (hℓ_diag z)
  have hnum_eq : ℓ w z * ℓ z w = ((‖ℓ z w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← psd_conj_apply hℓ z w, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hval : (schurKernel ℓ z w w - p w w * ℓ w w).re = -(‖ℓ z w‖ ^ 2 / (ℓ z z).re) := by
    rw [schurKernel_apply, hpw, one_mul, sub_sub_cancel_left, Complex.neg_re]
    conv_lhs => rw [hnum_eq, psd_diag_eq_ofReal_re hℓ z]
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  rw [hval] at hnonneg
  have hdiv0 : ‖ℓ z w‖ ^ 2 / (ℓ z z).re = 0 :=
    le_antisymm (by linarith) (div_nonneg (sq_nonneg _) hℓz_pos.le)
  have hsq0 : ‖ℓ z w‖ ^ 2 = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hℓz_pos.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Under `schurKernel ℓ z - p * ℓ ⪰ 0` (with `ℓ, p` positive semidefinite and `ℓ` nonvanishing on
the diagonal) and `p w w = 1`, for every `v : X`, either `ℓ w v = 0` or `p v v = 1 ∧ p w v = 1`. -/
theorem eq_zero_or_eq_one_of_posSemidef_schur_sub_mul {ℓ p : X → X → ℂ}
    (hℓ : Matrix.PosSemidef ℓ) (hℓ_diag : ∀ x, ℓ x x ≠ 0) (hp : Matrix.PosSemidef p) {z w : X}
    (hℓ_ineq : Matrix.PosSemidef fun x y ↦ schurKernel ℓ z x y - p x y * ℓ x y)
    (hpw : p w w = 1) (v : X) :
    ℓ w v = 0 ∨ (p v v = 1 ∧ p w v = 1) := by
  have hℓzw : ℓ z w = 0 :=
    eq_zero_of_posSemidef_schur_sub_mul_of_diag_eq_one hℓ hℓ_diag hℓ_ineq hpw
  have hℓwz : ℓ w z = 0 := by rw [← psd_conj_apply hℓ z w, hℓzw, map_zero]
  have hdiag0 : schurKernel ℓ z w w - p w w * ℓ w w = 0 := by
    simp [schurKernel_apply, hℓwz, hpw]
  have hoff0 : schurKernel ℓ z w v - p w v * ℓ w v = 0 :=
    (posSemidef_eq_zero_of_diag_eq_zero hℓ_ineq hdiag0 v).1
  rw [schurKernel_apply, hℓwz, zero_mul, zero_div, sub_zero] at hoff0
  have hfac : (1 - p w v) * ℓ w v = 0 := by linear_combination hoff0
  rcases mul_eq_zero.mp hfac with h1p | hℓwv
  · right
    have hpwv : p w v = 1 := (sub_eq_zero.mp h1p).symm
    have hle : (p v v).re ≤ 1 :=
      (posSemidef_schur_sub_mul_diag_le_one hℓ hℓ_diag hp hℓ_ineq).1 v
    have hcs : ‖p w v‖ ^ 2 ≤ (p w w).re * (p v v).re := psd_norm_sq_le hp w v
    rw [hpwv, norm_one, one_pow, hpw, Complex.one_re, one_mul] at hcs
    exact ⟨Complex.ext (le_antisymm hle hcs) (psd_im_diag_zero hp v), hpwv⟩
  · exact Or.inl hℓwv

/-- If `k, p` are positive-semidefinite kernels with `∀ x, k x x ≠ 0`,
`p * k - schurKernel k z ⪰ 0`, and `k z w = 0`, then `1 ≤ (p w w).re`. -/
theorem one_le_re_diag_of_posSemidef_mul_sub_schur_of_eq_zero {k p : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0) (hp : Matrix.PosSemidef p) {z w : X}
    (hk_ineq : Matrix.PosSemidef fun x y ↦ p x y * k x y - schurKernel k z x y)
    (hkzw : k z w = 0) : 1 ≤ (p w w).re := by
  have hnonneg : 0 ≤ (p w w * k w w - schurKernel k z w w).re := psd_re_diag_nonneg hk_ineq w
  have hkw_pos : 0 < (k w w).re := psd_re_diag_pos hk (hk_diag w)
  have hval : (p w w * k w w - schurKernel k z w w).re = ((p w w).re - 1) * (k w w).re := by
    rw [schurKernel_apply, hkzw, mul_zero, zero_div, sub_zero, Complex.sub_re, Complex.mul_re,
      psd_im_diag_zero hp w, psd_im_diag_zero hk w, mul_zero, sub_zero]
    ring
  rw [hval] at hnonneg
  nlinarith

/-- If `k, ℓ, p` are positive-semidefinite kernels with nonvanishing diagonals,
`schurKernel ℓ z - p * ℓ ⪰ 0`, `p * k - schurKernel k z ⪰ 0`, and `k z w = 0`, then `p w w = 1`. -/
theorem diag_eq_one_of_posSemidef_mul_sub_schur_of_eq_zero {k ℓ p : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0)
    (hℓ : Matrix.PosSemidef ℓ) (hℓ_diag : ∀ x, ℓ x x ≠ 0) (hp : Matrix.PosSemidef p) {z w : X}
    (hℓ_ineq : Matrix.PosSemidef fun x y ↦ schurKernel ℓ z x y - p x y * ℓ x y)
    (hk_ineq : Matrix.PosSemidef fun x y ↦ p x y * k x y - schurKernel k z x y)
    (hkzw : k z w = 0) : p w w = 1 := by
  have hge : 1 ≤ (p w w).re :=
    one_le_re_diag_of_posSemidef_mul_sub_schur_of_eq_zero hk hk_diag hp hk_ineq hkzw
  have hle : (p w w).re ≤ 1 :=
    (posSemidef_schur_sub_mul_diag_le_one hℓ hℓ_diag hp hℓ_ineq).1 w
  exact Complex.ext (le_antisymm hle hge) (psd_im_diag_zero hp w)

/-- If `k, ℓ, p` are positive-semidefinite kernels with nonvanishing diagonals,
`schurKernel ℓ z - p * ℓ ⪰ 0`, `p * k - schurKernel k z ⪰ 0`, and `k z w = 0`, then for every
`v : X`, either `k w v = 0` or `p v v = 1 ∧ p w v = 1`. -/
theorem eq_zero_or_eq_one_of_posSemidef_mul_sub_schur {k ℓ p : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0)
    (hℓ : Matrix.PosSemidef ℓ) (hℓ_diag : ∀ x, ℓ x x ≠ 0) (hp : Matrix.PosSemidef p) {z w : X}
    (hℓ_ineq : Matrix.PosSemidef fun x y ↦ schurKernel ℓ z x y - p x y * ℓ x y)
    (hk_ineq : Matrix.PosSemidef fun x y ↦ p x y * k x y - schurKernel k z x y)
    (hkzw : k z w = 0) (v : X) :
    k w v = 0 ∨ (p v v = 1 ∧ p w v = 1) := by
  have hpw : p w w = 1 :=
    diag_eq_one_of_posSemidef_mul_sub_schur_of_eq_zero hk hk_diag hℓ hℓ_diag hp hℓ_ineq hk_ineq hkzw
  have hkwz : k w z = 0 := by rw [← psd_conj_apply hk z w, hkzw, map_zero]
  have hdiag0 : p w w * k w w - schurKernel k z w w = 0 := by
    simp [schurKernel_apply, hkwz, hpw]
  have hoff0 : p w v * k w v - schurKernel k z w v = 0 :=
    (posSemidef_eq_zero_of_diag_eq_zero hk_ineq hdiag0 v).1
  rw [schurKernel_apply, hkwz, zero_mul, zero_div, sub_zero] at hoff0
  have hfac : (p w v - 1) * k w v = 0 := by linear_combination hoff0
  rcases mul_eq_zero.mp hfac with hp1 | hkwv
  · right
    have hpwv : p w v = 1 := sub_eq_zero.mp hp1
    have hle : (p v v).re ≤ 1 :=
      (posSemidef_schur_sub_mul_diag_le_one hℓ hℓ_diag hp hℓ_ineq).1 v
    have hcs : ‖p w v‖ ^ 2 ≤ (p w w).re * (p v v).re := psd_norm_sq_le hp w v
    rw [hpwv, norm_one, one_pow, hpw, Complex.one_re, one_mul] at hcs
    exact ⟨Complex.ext (le_antisymm hle hcs) (psd_im_diag_zero hp v), hpwv⟩
  · exact Or.inl hkwv

/-- If `k, ℓ, p` are positive-semidefinite kernels with nonvanishing diagonals,
`schurKernel ℓ z - p * ℓ ⪰ 0`, `p * k - schurKernel k z ⪰ 0`, and `k z w = 0`, then `ℓ z w = 0`. -/
theorem eq_zero_right_of_shimorin_ineq_of_eq_zero_left {k ℓ p : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0)
    (hℓ : Matrix.PosSemidef ℓ) (hℓ_diag : ∀ x, ℓ x x ≠ 0) (hp : Matrix.PosSemidef p) {z w : X}
    (hℓ_ineq : Matrix.PosSemidef fun x y ↦ schurKernel ℓ z x y - p x y * ℓ x y)
    (hk_ineq : Matrix.PosSemidef fun x y ↦ p x y * k x y - schurKernel k z x y)
    (hkzw : k z w = 0) : ℓ z w = 0 :=
  eq_zero_of_posSemidef_schur_sub_mul_of_diag_eq_one hℓ hℓ_diag hℓ_ineq
    (diag_eq_one_of_posSemidef_mul_sub_schur_of_eq_zero hk hk_diag hℓ hℓ_diag hp hℓ_ineq hk_ineq
      hkzw)

/-- If `(k, ℓ)` has a Shimorin certificate (with positive-semidefinite kernels nonvanishing on the
diagonal) and `k z w = 0`, then for every `v : X`, either `ℓ z v = 0 ∧ ℓ w v = 0` or
`k z v = 0 ∨ k w v = 0`. -/
theorem zero_dichotomy_of_hasShimorinCertificate {k ℓ : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0)
    (hℓ : Matrix.PosSemidef ℓ) (hℓ_diag : ∀ x, ℓ x x ≠ 0)
    (hshim : HasShimorinCertificate k ℓ) {z w : X} (hkzw : k z w = 0) (v : X) :
    (ℓ z v = 0 ∧ ℓ w v = 0) ∨ (k z v = 0 ∨ k w v = 0) := by
  by_cases hk_or : k z v = 0 ∨ k w v = 0
  · exact Or.inr hk_or
  · push Not at hk_or
    rcases hk_or with ⟨hkzv, hkwv⟩
    obtain ⟨p, hp⟩ := hasShimorinCertificate_iff.mp hshim
    rcases isShimorinCertificate_iff.mp hp z with ⟨hpz_psd, hpz_ℓ, hpz_k⟩
    rcases isShimorinCertificate_iff.mp hp w with ⟨hpw_psd, hpw_ℓ, hpw_k⟩
    have hkwz : k w z = 0 := by rw [← psd_conj_apply hk z w, hkzw, map_zero]
    have hpzv : p z v v = 1 :=
      ((eq_zero_or_eq_one_of_posSemidef_mul_sub_schur hk hk_diag hℓ hℓ_diag hpz_psd hpz_ℓ hpz_k
        hkzw v).resolve_left hkwv).1
    have hpwv : p w v v = 1 :=
      ((eq_zero_or_eq_one_of_posSemidef_mul_sub_schur hk hk_diag hℓ hℓ_diag hpw_psd hpw_ℓ hpw_k
        hkwz v).resolve_left hkzv).1
    exact Or.inl
      ⟨eq_zero_of_posSemidef_schur_sub_mul_of_diag_eq_one hℓ hℓ_diag hpz_ℓ hpzv,
        eq_zero_of_posSemidef_schur_sub_mul_of_diag_eq_one hℓ hℓ_diag hpw_ℓ hpwv⟩

end ZerosLemma

/-! ### 4. Single-Point Strict Contraction Gives a Strong Shimorin Certificate -/

section SinglePointToStrong

/-- If `k, ℓ, p` are positive-semidefinite kernels on `X` with nonvanishing diagonals for `k` and
`ℓ`, `z₀ : X`, `schurKernel ℓ z₀ - p * ℓ ⪰ 0`, `p * k - schurKernel k z₀ ⪰ 0`, and
`(p x x).re < 1` for all `x : X`, then `s(w, v) = (k w z₀ * k z₀ v / k z₀ z₀) * (1 - p w v)⁻¹` is
a strong Shimorin certificate for `(k, ℓ)`. -/
theorem isStrongShimorinCertificate_of_single_point_lt_one {X : Type*} {k ℓ p : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0)
    (hℓ : Matrix.PosSemidef ℓ) (hℓ_diag : ∀ x, ℓ x x ≠ 0)
    (hp : Matrix.PosSemidef p) (z₀ : X)
    (hℓ_ineq : Matrix.PosSemidef fun w v ↦ schurKernel ℓ z₀ w v - p w v * ℓ w v)
    (hk_ineq : Matrix.PosSemidef fun w v ↦ p w v * k w v - schurKernel k z₀ w v)
    (hp_lt : ∀ x, (p x x).re < 1) :
    IsStrongShimorinCertificate k ℓ
      (fun w v ↦ (k w z₀ * k z₀ v / k z₀ z₀) * (1 - p w v)⁻¹) := by
  let s : X → X → ℂ := fun w v ↦ (k w z₀ * k z₀ v / k z₀ z₀) * (1 - p w v)⁻¹
  have hkz₀_ne (w : X) : k w z₀ ≠ 0 := by
    intro h0
    have hz₀w : k z₀ w = 0 := by rw [← psd_conj_apply hk w z₀, h0, map_zero]
    have hge : 1 ≤ (p w w).re :=
      one_le_re_diag_of_posSemidef_mul_sub_schur_of_eq_zero hk hk_diag hp hk_ineq hz₀w
    linarith [hp_lt w]
  have hkz₀_right_ne (v : X) : k z₀ v ≠ 0 := fun h0 ↦
    hkz₀_ne v (by rw [← psd_conj_apply hk z₀ v, h0, map_zero])
  obtain ⟨h1p_ne, hinv_psd⟩ := psd_inv_one_sub_of_re_lt_one hp hp_lt
  have hkz₀_pos : 0 < (k z₀ z₀).re := psd_re_diag_pos hk (hk_diag z₀)
  let r : ℂ := ((√(k z₀ z₀).re : ℝ) : ℂ)
  have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hkz₀_pos).ne'
  have hr_sq : r * r = k z₀ z₀ := by
    dsimp only [r]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hkz₀_pos.le, ← psd_diag_eq_ofReal_re hk z₀]
  have hr_conj : conj r = r := Complex.conj_ofReal _
  let δ : X → ℂ := fun w ↦ k w z₀ / r
  have hδ_ne (w : X) : δ w ≠ 0 := div_ne_zero (hkz₀_ne w) hr_ne
  have hδ_prod (w v : X) : δ w * conj (δ v) = k w z₀ * k z₀ v / k z₀ z₀ := by
    simp only [δ, map_div₀, hr_conj, psd_conj_apply hk v z₀, div_mul_div_comm, hr_sq]
  have hs_rep (w v : X) : s w v = δ w * conj (δ v) / (1 - ⟪hp.kolmogorovFeature w,
      hp.kolmogorovFeature v⟫_ℂ) := by
    rw [Matrix.PosSemidef.inner_kolmogorovFeature hp, hδ_prod, div_eq_mul_inv]
  have hs_psd : Matrix.PosSemidef s := by
    have heq : s = fun w v ↦ (δ w * conj (δ v)) * (1 - p w v)⁻¹ := by
      ext w v; simp [s, hδ_prod]
    exact heq ▸ posSemidef_mul' (psd_rankOne_conj δ) hinv_psd
  have hs_ne (w v : X) : s w v ≠ 0 := by
    dsimp only [s]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (hkz₀_ne w) (hkz₀_right_ne v)) (hk_diag z₀))
      (inv_ne_zero (h1p_ne w v))
  have hs_irr : IsIrreducibleKernel s := isIrreducibleKernel_iff.mpr ⟨⟨z₀⟩, by
    rintro ⟨X₁, X₂, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, -, -, hvan⟩
    exact hs_ne x₁ x₂ (hvan x₁ hx₁ x₂ hx₂)⟩
  have hb_lt (x : X) : ‖hp.kolmogorovFeature x‖ < 1 := by
    have hsq : ‖hp.kolmogorovFeature x‖ ^ 2 < 1 := by
      rw [Matrix.PosSemidef.norm_kolmogorovFeature_sq hp]; exact hp_lt x
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hs_cp : IsCompletePickKernel s := by
    refine ((isCompletePickKernel_irreducible_tfae hs_psd (fun x ↦ hs_ne x x) hs_irr).out 3 1).mp ?_
    exact ⟨hp.KolmogorovSpace, inferInstance, inferInstance, inferInstance, δ,
      hp.kolmogorovFeature, hδ_ne, hb_lt, hs_rep⟩
  let invδ : X → ℂ := fun w ↦ (δ w)⁻¹
  have hinvδ_prod (w v : X) : invδ w * conj (invδ v) = k z₀ z₀ / (k w z₀ * k z₀ v) := by
    simp only [invδ, δ, map_div₀, hr_conj, psd_conj_apply hk v z₀, inv_div]
    rw [div_mul_div_comm, hr_sq]
  let C : X → X → ℂ := fun w v ↦ p w v * k w v - schurKernel k z₀ w v
  let h : X → X → ℂ := fun w v ↦ (invδ w * conj (invδ v)) * C w v
  have hh_psd : Matrix.PosSemidef h := posSemidef_mul' (psd_rankOne_conj invδ) hk_ineq
  have hk_fac (w v : X) : k w v = (1 - h w v) * s w v := by
    have hne_p := h1p_ne w v
    have hne_kz := hk_diag z₀
    have hne_kw := hkz₀_ne w
    have hne_kv := hkz₀_right_ne v
    simp only [h, s, C, hinvδ_prod, schurKernel_apply]
    field_simp [hne_p, hne_kz, hne_kw, hne_kv]
    ring
  let D : X → X → ℂ := fun w v ↦ schurKernel ℓ z₀ w v - p w v * ℓ w v
  let Rℓ : X → X → ℂ := fun w v ↦ ℓ w z₀ * ℓ z₀ v / ℓ z₀ z₀
  let g : X → X → ℂ := fun w v ↦ (invδ w * conj (invδ v)) * (Rℓ w v + D w v)
  have hg_psd : Matrix.PosSemidef g :=
    posSemidef_mul' (psd_rankOne_conj invδ) ((psd_rankOne_schur hℓ (hℓ_diag z₀)).add hℓ_ineq)
  have hℓ_fac (w v : X) : ℓ w v = s w v * g w v := by
    have hne_p := h1p_ne w v
    have hne_kz := hk_diag z₀
    have hne_kw := hkz₀_ne w
    have hne_kv := hkz₀_right_ne v
    simp only [g, s, Rℓ, D, hinvδ_prod, schurKernel_apply]
    field_simp [hne_p, hne_kz, hne_kw, hne_kv]
    ring
  exact isStrongShimorinCertificate_iff.mpr ⟨hs_cp, ⟨h, hh_psd, hk_fac⟩, ⟨g, hg_psd, hℓ_fac⟩⟩

end SinglePointToStrong

end Papers.arxiv_2405_16319
