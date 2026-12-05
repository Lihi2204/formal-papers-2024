module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Wolfgang Erb, "The
   Fekete problem in segmental polynomial interpolation", arXiv:2403.09378,
   https://arxiv.org/abs/2403.09378, DOI: https://doi.org/10.1007/s10543-024-01047-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09378.FeketeConcatenated

/-!
# Explicit Normalized Concatenated Fekete Solution at Rank Six

Formalizes the exact normalized concatenated Fekete maximizer characterization for `r = 6`,
namely `(-1, -1, -(1 + 2\sqrt{2})/7, 0, (1 + 2\sqrt{2})/7, 1, 1)`, via a sum-of-squares algebraic
certificate on `(1 + 2\sqrt{2})/7`, from Ludovico Bruni Bruno and Wolfgang Erb, *The Fekete problem
in segmental polynomial interpolation* (`arXiv:2403.09378`).

## Main declarations

* `Papers.arxiv_2403_09378.concatFekete_r_six_iff`: unique normalized concatenated Fekete
  maximizer characterization among monotone `7`-tuples in `[-1, 1]` at `r = 6`.

## Source correspondence

`main.tex` (`arXiv:2403.09378`):
* Tabulated explicit normalized concatenated Fekete solution at `r = 6`
  (`\label{tab:averagedFekete}`, `main.tex:643-659`): `concatFekete_r_six_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial Topology

namespace Papers.arxiv_2403_09378

private lemma det_concat_r_six (ξ : Fin 7 → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1)
    (hmono : Monotone ξ)
    (h0 : ξ 0 = -1) (h1 : ξ 1 = -1) (h5 : ξ 5 = 1) (h6 : ξ 6 = 1) :
    (vandermondeSupport (monomialBasis (by decide : 1 ≤ 6))
      (concatSupports ξ hmem hmono)).det =
      (1 / 45 : ℝ) * (1 - ξ 3 ^ 2) ^ 2 *
        ((1 + ξ 2) * (1 - ξ 2) ^ 2 * (1 + ξ 4) ^ 2 * (1 - ξ 4) * (ξ 4 - ξ 2)) := by
  rw [det_vandermondeSupport_monomial_concatSupports (by decide : 1 ≤ 6) ξ hmem hmono]
  have hP : Finset.univ.filter (fun p : Fin 7 × Fin 7 ↦ p.1.1 + 1 < p.2.1) =
      {(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6),
        (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 6)} := by
    decide
  rw [hP, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  dsimp only
  rw [h0, h1, h5, h6]
  have hfac : ((Nat.factorial 6 : ℝ))⁻¹ = 1 / 720 := by norm_num
  rw [hfac]
  ring

private noncomputable def septRemPoly (s r2 : ℝ) : ℝ :=
  ((5632 + 47104 * r2) * (1 - s) ^ 5 + (91202 + 298296 * r2) * s * (1 - s) ^ 4 +
    (405704 + 716264 * r2) * s ^ 2 * (1 - s) ^ 3 +
    (722104 + 783408 * r2) * s ^ 3 * (1 - s) ^ 2 +
    (486912 + 356480 * r2) * s ^ 4 * (1 - s) +
    (51328 + 38144 * r2) * s ^ 5) / 16807

private lemma septRemPoly_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < septRemPoly s (Real.sqrt 2) := by
  have hr2 : 0 < Real.sqrt 2 := by positivity
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have h00 : 0 < (5632 + 47104 * Real.sqrt 2 : ℝ) := by positivity
  have h01 : 0 < (91202 + 298296 * Real.sqrt 2 : ℝ) := by positivity
  have h02 : 0 < (405704 + 716264 * Real.sqrt 2 : ℝ) := by positivity
  have h03 : 0 < (722104 + 783408 * Real.sqrt 2 : ℝ) := by positivity
  have h04 : 0 < (486912 + 356480 * Real.sqrt 2 : ℝ) := by positivity
  have h05 : 0 < (51328 + 38144 * Real.sqrt 2 : ℝ) := by positivity
  have hpow_pos : 0 < (1 - s) ^ 5 + s ^ 5 := by
    by_cases hs_half : s ≤ 1 / 2
    · have h1 : (1 / 2 : ℝ) ^ 5 ≤ (1 - s) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have h2 : 0 ≤ s ^ 5 := pow_nonneg hs0 5
      linarith
    · have h1 : (1 / 2 : ℝ) ^ 5 ≤ s ^ 5 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have h2 : 0 ≤ (1 - s) ^ 5 := pow_nonneg h1s 5
      linarith
  have ht0 : 0 ≤ (5632 + 47104 * Real.sqrt 2) * (1 - s) ^ 5 :=
    mul_nonneg h00.le (pow_nonneg h1s 5)
  have ht1 : 0 ≤ (91202 + 298296 * Real.sqrt 2) * s * (1 - s) ^ 4 :=
    mul_nonneg (mul_nonneg h01.le hs0) (pow_nonneg h1s 4)
  have ht2 : 0 ≤ (405704 + 716264 * Real.sqrt 2) * s ^ 2 * (1 - s) ^ 3 :=
    mul_nonneg (mul_nonneg h02.le (sq_nonneg s)) (pow_nonneg h1s 3)
  have ht3 : 0 ≤ (722104 + 783408 * Real.sqrt 2) * s ^ 3 * (1 - s) ^ 2 :=
    mul_nonneg (mul_nonneg h03.le (pow_nonneg hs0 3)) (sq_nonneg _)
  have ht4 : 0 ≤ (486912 + 356480 * Real.sqrt 2) * s ^ 4 * (1 - s) :=
    mul_nonneg (mul_nonneg h04.le (pow_nonneg hs0 4)) h1s
  have ht5 : 0 ≤ (51328 + 38144 * Real.sqrt 2) * s ^ 5 :=
    mul_nonneg h05.le (pow_nonneg hs0 5)
  have hsum_pos :
      0 < (5632 + 47104 * Real.sqrt 2) * (1 - s) ^ 5 +
        (51328 + 38144 * Real.sqrt 2) * s ^ 5 := by
    nlinarith [pow_nonneg h1s 5, pow_nonneg hs0 5]
  dsimp [septRemPoly]
  linarith

private lemma sept_diff_identity (s : ℝ) :
    2 * ((1 + 2 * Real.sqrt 2) / 7) * (1 - (1 + 2 * Real.sqrt 2) / 7) ^ 2 *
        (1 + (1 + 2 * Real.sqrt 2) / 7) ^ 4 - 2 * s * (1 - s) ^ 2 * (1 + s) ^ 4 =
      (s - (1 + 2 * Real.sqrt 2) / 7) ^ 2 * septRemPoly s (Real.sqrt 2) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let r2 := Real.sqrt 2
  have hpoly :
      (2 * ((1 + 2 * r2) / 7) * (1 - (1 + 2 * r2) / 7) ^ 2 * (1 + (1 + 2 * r2) / 7) ^ 4 -
        2 * s * (1 - s) ^ 2 * (1 + s) ^ 4) -
        (s - (1 + 2 * r2) / 7) ^ 2 * septRemPoly s r2 =
      (r2 ^ 2 - 2) *
        ((-144640 / 823543 + 116520 / 117649 * s + 28416 / 16807 * s ^ 2 +
            16 / 343 * s ^ 3 - 384 / 343 * s ^ 4 - 24 / 49 * s ^ 5) +
          r2 * (-309248 / 823543 - 35872 / 117649 * s + 480 / 16807 * s ^ 2 +
            544 / 2401 * s ^ 3 + 32 / 343 * s ^ 4) +
          r2 ^ 2 * (-5504 / 117649) + r2 ^ 3 * (4096 / 823543) +
          r2 ^ 4 * (384 / 117649) + r2 ^ 5 * (256 / 823543)) := by
    dsimp [septRemPoly]
    ring
  have hzero : r2 ^ 2 - 2 = 0 := by linarith [hsq]
  rw [hzero, zero_mul] at hpoly
  exact sub_eq_zero.mp hpoly

private lemma sept_symm_poly_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let t : ℝ := (1 + 2 * Real.sqrt 2) / 7
    2 * s * (1 - s) ^ 2 * (1 + s) ^ 4 ≤ 2 * t * (1 - t) ^ 2 * (1 + t) ^ 4 := by
  intro t
  have hid := sept_diff_identity s
  have hpos := septRemPoly_pos hs0 hs1
  have hnn : 0 ≤ (s - (1 + 2 * Real.sqrt 2) / 7) ^ 2 * septRemPoly s (Real.sqrt 2) :=
    mul_nonneg (sq_nonneg _) hpos.le
  dsimp only [t]
  linarith

private lemma sept_symm_poly_eq_iff {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let t : ℝ := (1 + 2 * Real.sqrt 2) / 7
    2 * s * (1 - s) ^ 2 * (1 + s) ^ 4 = 2 * t * (1 - t) ^ 2 * (1 + t) ^ 4 ↔ s = t := by
  intro t
  constructor
  · intro heq
    have hid := sept_diff_identity s
    have hpos := septRemPoly_pos hs0 hs1
    have hheq : 2 * s * (1 - s) ^ 2 * (1 + s) ^ 4 =
        2 * ((1 + 2 * Real.sqrt 2) / 7) * (1 - (1 + 2 * Real.sqrt 2) / 7) ^ 2 *
          (1 + (1 + 2 * Real.sqrt 2) / 7) ^ 4 := heq
    have hzero : (s - (1 + 2 * Real.sqrt 2) / 7) ^ 2 * septRemPoly s (Real.sqrt 2) = 0 := by
      linarith
    have hsq0 : (s - (1 + 2 * Real.sqrt 2) / 7) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_right hpos.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro rfl
    rfl

private lemma f_six_le {x y : ℝ} (hx : -1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    let t : ℝ := (1 + 2 * Real.sqrt 2) / 7
    (1 + x) * (1 - x) ^ 2 * (1 + y) ^ 2 * (1 - y) * (y - x) ≤
      2 * t * (1 - t) ^ 2 * (1 + t) ^ 4 := by
  intro t
  let s : ℝ := (y - x) / 2
  let m : ℝ := (x + y) / 2
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hx_eq : x = m - s := by dsimp [s, m]; ring
  have hy_eq : y = m + s := by dsimp [s, m]; ring
  have h1 : (1 + x) * (1 - y) ≤ (1 - s) ^ 2 := by
    have : (1 + x) * (1 - y) = (1 - s) ^ 2 - m ^ 2 := by rw [hx_eq, hy_eq]; ring
    linarith [sq_nonneg m]
  have h2 : (1 - x) * (1 + y) ≤ (1 + s) ^ 2 := by
    have : (1 - x) * (1 + y) = (1 + s) ^ 2 - m ^ 2 := by rw [hx_eq, hy_eq]; ring
    linarith [sq_nonneg m]
  have h1_nn : 0 ≤ (1 + x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
  have h2_nn : 0 ≤ (1 - x) * (1 + y) := mul_nonneg (by linarith) (by linarith)
  have hsq2 : ((1 - x) * (1 + y)) ^ 2 ≤ ((1 + s) ^ 2) ^ 2 :=
    pow_le_pow_left₀ h2_nn h2 2
  have hprod : ((1 + x) * (1 - y)) * ((1 - x) * (1 + y)) ^ 2 ≤
      (1 - s) ^ 2 * ((1 + s) ^ 2) ^ 2 :=
    mul_le_mul h1 hsq2 (sq_nonneg _) (sq_nonneg (1 - s))
  have hmul :
      ((1 + x) * (1 - y)) * ((1 - x) * (1 + y)) ^ 2 * (y - x) ≤
        (1 - s) ^ 2 * ((1 + s) ^ 2) ^ 2 * (2 * s) := by
    have hyx : y - x = 2 * s := by dsimp [s]; ring
    rw [hyx]
    exact mul_le_mul_of_nonneg_right hprod (by linarith)
  have hid1 : (1 + x) * (1 - x) ^ 2 * (1 + y) ^ 2 * (1 - y) * (y - x) =
      ((1 + x) * (1 - y)) * ((1 - x) * (1 + y)) ^ 2 * (y - x) := by ring
  have hid2 : (1 - s) ^ 2 * ((1 + s) ^ 2) ^ 2 * (2 * s) =
      2 * s * (1 - s) ^ 2 * (1 + s) ^ 4 := by ring
  rw [hid1]
  calc ((1 + x) * (1 - y)) * ((1 - x) * (1 + y)) ^ 2 * (y - x)
      ≤ (1 - s) ^ 2 * ((1 + s) ^ 2) ^ 2 * (2 * s) := hmul
    _ = 2 * s * (1 - s) ^ 2 * (1 + s) ^ 4 := hid2
    _ ≤ 2 * t * (1 - t) ^ 2 * (1 + t) ^ 4 := sept_symm_poly_le hs0 hs1

private lemma f_six_eq_iff {x y : ℝ} (hx : -1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    let t : ℝ := (1 + 2 * Real.sqrt 2) / 7
    (1 + x) * (1 - x) ^ 2 * (1 + y) ^ 2 * (1 - y) * (y - x) =
        2 * t * (1 - t) ^ 2 * (1 + t) ^ 4 ↔
      x = -t ∧ y = t := by
  intro t
  constructor
  · intro heq
    let s : ℝ := (y - x) / 2
    let m : ℝ := (x + y) / 2
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith
    have hx_eq : x = m - s := by dsimp [s, m]; ring
    have hy_eq : y = m + s := by dsimp [s, m]; ring
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_lt1 : t < 1 := by
      have : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      dsimp [t]
      linarith
    have hgt0 : 0 < 2 * t * (1 - t) ^ 2 * (1 + t) ^ 4 := by
      have : 0 < 1 - t := sub_pos.mpr ht_lt1
      have : 0 < 1 + t := by linarith
      positivity
    have h1 : (1 + x) * (1 - y) = (1 - s) ^ 2 - m ^ 2 := by rw [hx_eq, hy_eq]; ring
    have h2 : (1 - x) * (1 + y) = (1 + s) ^ 2 - m ^ 2 := by rw [hx_eq, hy_eq]; ring
    have h1_le : (1 + x) * (1 - y) ≤ (1 - s) ^ 2 := by linarith [sq_nonneg m]
    have h2_le : (1 - x) * (1 + y) ≤ (1 + s) ^ 2 := by linarith [sq_nonneg m]
    have h1_nn : 0 ≤ (1 + x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
    have h2_nn : 0 ≤ (1 - x) * (1 + y) := mul_nonneg (by linarith) (by linarith)
    have hsq2 : ((1 - x) * (1 + y)) ^ 2 ≤ ((1 + s) ^ 2) ^ 2 := pow_le_pow_left₀ h2_nn h2_le 2
    have hprod : ((1 + x) * (1 - y)) * ((1 - x) * (1 + y)) ^ 2 ≤
        (1 - s) ^ 2 * ((1 + s) ^ 2) ^ 2 :=
      mul_le_mul h1_le hsq2 (sq_nonneg _) (sq_nonneg (1 - s))
    have hyx : y - x = 2 * s := by dsimp [s]; ring
    have hid1 : (1 + x) * (1 - x) ^ 2 * (1 + y) ^ 2 * (1 - y) * (y - x) =
        ((1 + x) * (1 - y)) * ((1 - x) * (1 + y)) ^ 2 * (2 * s) := by
      rw [hyx]
      ring
    have hid2 : (1 - s) ^ 2 * ((1 + s) ^ 2) ^ 2 * (2 * s) =
        2 * s * (1 - s) ^ 2 * (1 + s) ^ 4 := by ring
    have hsym_ge : 2 * t * (1 - t) ^ 2 * (1 + t) ^ 4 ≤ 2 * s * (1 - s) ^ 2 * (1 + s) ^ 4 := by
      calc 2 * t * (1 - t) ^ 2 * (1 + t) ^ 4
          = (1 + x) * (1 - x) ^ 2 * (1 + y) ^ 2 * (1 - y) * (y - x) := heq.symm
        _ = ((1 + x) * (1 - y)) * ((1 - x) * (1 + y)) ^ 2 * (2 * s) := hid1
        _ ≤ (1 - s) ^ 2 * ((1 + s) ^ 2) ^ 2 * (2 * s) :=
            mul_le_mul_of_nonneg_right hprod (by linarith)
        _ = 2 * s * (1 - s) ^ 2 * (1 + s) ^ 4 := hid2
    have hsym_eq : 2 * s * (1 - s) ^ 2 * (1 + s) ^ 4 = 2 * t * (1 - t) ^ 2 * (1 + t) ^ 4 :=
      le_antisymm (sept_symm_poly_le hs0 hs1) hsym_ge
    have hs_eq : s = t := (sept_symm_poly_eq_iff hs0 hs1).mp hsym_eq
    have h2_pos : 0 < (1 - x) * (1 + y) := by
      by_contra hle
      have h0 : (1 - x) * (1 + y) = 0 := le_antisymm (not_lt.mp hle) h2_nn
      have hLHS0 : ((1 + x) * (1 - y)) * ((1 - x) * (1 + y)) ^ 2 * (2 * s) = 0 := by
        rw [h0]
        ring
      linarith
    have h1_pos : 0 < (1 + x) * (1 - y) := by
      by_contra hle
      have h0 : (1 + x) * (1 - y) = 0 := le_antisymm (not_lt.mp hle) h1_nn
      have hLHS0 : ((1 + x) * (1 - y)) * ((1 - x) * (1 + y)) ^ 2 * (2 * s) = 0 := by
        rw [h0]
        ring
      linarith
    have hm_zero : m = 0 := by
      by_contra hm_ne
      have hm2_pos : 0 < m ^ 2 := sq_pos_of_ne_zero hm_ne
      have h2_lt : (1 - x) * (1 + y) < (1 + s) ^ 2 := by linarith
      have h1_lt : (1 + x) * (1 - y) < (1 - s) ^ 2 := by linarith
      have hs_pos : 0 < 2 * s := by rw [hs_eq]; linarith
      have hlt_prod :
          ((1 + x) * (1 - y)) * ((1 - x) * (1 + y)) ^ 2 < (1 - s) ^ 2 * ((1 + s) ^ 2) ^ 2 :=
        mul_lt_mul' h1_lt.le (pow_lt_pow_left₀ h2_lt h2_nn (by decide)) (sq_nonneg _)
          (by linarith)
      have hlt_full :
          ((1 + x) * (1 - y)) * ((1 - x) * (1 + y)) ^ 2 * (2 * s) <
            2 * s * (1 - s) ^ 2 * (1 + s) ^ 4 := by
        rw [← hid2]
        exact mul_lt_mul_of_pos_right hlt_prod hs_pos
      linarith
    exact ⟨by rw [hx_eq, hm_zero, hs_eq]; ring, by rw [hy_eq, hm_zero, hs_eq]; ring⟩
  · rintro ⟨rfl, rfl⟩
    ring

private lemma det_concat_r_six_le (ξ : Fin 7 → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1)
    (hmono : Monotone ξ) :
    let t : ℝ := (1 + 2 * Real.sqrt 2) / 7
    |(vandermondeSupport (monomialBasis (by decide : 1 ≤ 6))
      (concatSupports ξ hmem hmono)).det| ≤
        (1 / 45 : ℝ) * (2 * t * (1 - t) ^ 2 * (1 + t) ^ 4) := by
  intro t
  refine abs_det_vandermondeSupport_clamp_le (by decide : 3 ≤ 6) ξ hmem hmono _
    fun η hm hmo h0 h1 h5 h6 ↦ ?_
  rw [det_concat_r_six η hm hmo h0 h1 h5 h6]
  have h3_nn : 0 ≤ (1 - η 3 ^ 2) ^ 2 := sq_nonneg _
  have h3_le : (1 - η 3 ^ 2) ^ 2 ≤ 1 := by
    have : 0 ≤ 1 - η 3 ^ 2 := by nlinarith [(hm 3).1, (hm 3).2]
    have : 1 - η 3 ^ 2 ≤ 1 := by linarith [sq_nonneg (η 3)]
    nlinarith
  have h24_nn :
      0 ≤ (1 + η 2) * (1 - η 2) ^ 2 * (1 + η 4) ^ 2 * (1 - η 4) * (η 4 - η 2) := by
    have h2m := hm 2
    have h4m := hm 4
    have h24 : η 2 ≤ η 4 := hmo (by decide : (2 : Fin 7) ≤ 4)
    have a1 : 0 ≤ 1 + η 2 := by linarith [h2m.1]
    have a2 : 0 ≤ 1 - η 4 := by linarith [h4m.2]
    have a3 : 0 ≤ η 4 - η 2 := sub_nonneg.mpr h24
    positivity
  have h24_le := f_six_le (hm 2).1 (hmo (by decide : (2 : Fin 7) ≤ 4)) (hm 4).2
  have hmul_le :
      (1 - η 3 ^ 2) ^ 2 *
          ((1 + η 2) * (1 - η 2) ^ 2 * (1 + η 4) ^ 2 * (1 - η 4) * (η 4 - η 2)) ≤
        1 * (2 * t * (1 - t) ^ 2 * (1 + t) ^ 4) :=
    mul_le_mul h3_le h24_le h24_nn (by norm_num)
  have hnn : 0 ≤ (1 / 45 : ℝ) * (1 - η 3 ^ 2) ^ 2 *
      ((1 + η 2) * (1 - η 2) ^ 2 * (1 + η 4) ^ 2 * (1 - η 4) * (η 4 - η 2)) := by
    have := mul_nonneg h3_nn h24_nn
    nlinarith
  rw [abs_of_nonneg hnn]
  linarith

/-- Unique global maximizer among monotone `7`-tuples in `[-1, 1]` for `r = 6` is
`(-1, -1, -(1 + 2\sqrt{2})/7, 0, (1 + 2\sqrt{2})/7, 1, 1)`. -/
theorem concatFekete_r_six_iff
    (B : Module.Basis (Fin 6) ℝ (Polynomial.degreeLE ℝ (6 - 1 : ℕ)))
    (ξ : Fin 7 → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) :
    let t : ℝ := (1 + 2 * Real.sqrt 2) / 7
    (∀ (ξ' : Fin 7 → ℝ) (hmem' : ∀ k, ξ' k ∈ Set.Icc (-1 : ℝ) 1) (hmono' : Monotone ξ'),
      |(vandermondeSupport B (concatSupports ξ' hmem' hmono')).det| ≤
        |(vandermondeSupport B (concatSupports ξ hmem hmono)).det|) ↔
      ξ = ![(-1 : ℝ), -1, -t, 0, t, 1, 1] := by
  intro t
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_lt1 : t < 1 := by
    have : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    dsimp [t]
    linarith
  let ξ₀ : Fin 7 → ℝ := ![(-1 : ℝ), -1, -t, 0, t, 1, 1]
  have hmem₀ : ∀ k, ξ₀ k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by
    fin_cases k <;> simp [ξ₀] <;> constructor <;> linarith
  have hmono₀ : Monotone ξ₀ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [ξ₀] <;> linarith
  have hdet₀ : (vandermondeSupport (monomialBasis (by decide : 1 ≤ 6))
      (concatSupports ξ₀ hmem₀ hmono₀)).det =
      (1 / 45 : ℝ) * (2 * t * (1 - t) ^ 2 * (1 + t) ^ 4) := by
    rw [det_concat_r_six ξ₀ hmem₀ hmono₀ rfl rfl rfl rfl]
    simp [ξ₀]
    ring
  have hgt0 : 0 < 2 * t * (1 - t) ^ 2 * (1 + t) ^ 4 := by
    have : 0 < 1 - t := sub_pos.mpr ht_lt1
    have : 0 < 1 + t := by linarith
    positivity
  constructor
  · intro hmax
    obtain ⟨h0, h1, h5, h6⟩ :=
      concatSupports_fekete_endpoints_collapse (by decide) B hmem hmono hmax
    have hle := hmax ξ₀ hmem₀ hmono₀
    rw [← abs_det_vandermondeSupport_le_iff_of_basis
      (monomialBasis (by decide : 1 ≤ 6)) B] at hle
    rw [hdet₀, det_concat_r_six ξ hmem hmono h0 h1 h5 h6,
      abs_of_nonneg (by positivity)] at hle
    have h3_nn : 0 ≤ (1 - ξ 3 ^ 2) ^ 2 := sq_nonneg _
    have h3_le : (1 - ξ 3 ^ 2) ^ 2 ≤ 1 := by
      have : 0 ≤ 1 - ξ 3 ^ 2 := by nlinarith [(hmem 3).1, (hmem 3).2]
      have : 1 - ξ 3 ^ 2 ≤ 1 := by linarith [sq_nonneg (ξ 3)]
      nlinarith
    have h24_nn :
        0 ≤ (1 + ξ 2) * (1 - ξ 2) ^ 2 * (1 + ξ 4) ^ 2 * (1 - ξ 4) * (ξ 4 - ξ 2) := by
      have h2m := hmem 2
      have h4m := hmem 4
      have h24 : ξ 2 ≤ ξ 4 := hmono (by decide : (2 : Fin 7) ≤ 4)
      have a1 : 0 ≤ 1 + ξ 2 := by linarith [h2m.1]
      have a2 : 0 ≤ 1 - ξ 4 := by linarith [h4m.2]
      have a3 : 0 ≤ ξ 4 - ξ 2 := sub_nonneg.mpr h24
      positivity
    have hdet_nn : 0 ≤ (1 / 45 : ℝ) * (1 - ξ 3 ^ 2) ^ 2 *
        ((1 + ξ 2) * (1 - ξ 2) ^ 2 * (1 + ξ 4) ^ 2 * (1 - ξ 4) * (ξ 4 - ξ 2)) := by
      have := mul_nonneg h3_nn h24_nn
      nlinarith
    rw [abs_of_nonneg hdet_nn] at hle
    have hprod_ge :
        2 * t * (1 - t) ^ 2 * (1 + t) ^ 4 ≤
          (1 - ξ 3 ^ 2) ^ 2 *
            ((1 + ξ 2) * (1 - ξ 2) ^ 2 * (1 + ξ 4) ^ 2 * (1 - ξ 4) * (ξ 4 - ξ 2)) := by
      linarith
    have h24_le := f_six_le (hmem 2).1 (hmono (by decide : (2 : Fin 7) ≤ 4)) (hmem 4).2
    have h24_pos : 0 < (1 + ξ 2) * (1 - ξ 2) ^ 2 * (1 + ξ 4) ^ 2 * (1 - ξ 4) * (ξ 4 - ξ 2) := by
      by_contra hle0
      have h0' : (1 + ξ 2) * (1 - ξ 2) ^ 2 * (1 + ξ 4) ^ 2 * (1 - ξ 4) * (ξ 4 - ξ 2) = 0 :=
        le_antisymm (not_lt.mp hle0) h24_nn
      rw [h0', mul_zero] at hprod_ge
      linarith
    have h3_eq : (1 - ξ 3 ^ 2) ^ 2 = 1 := by
      by_contra hne
      have h3_lt : (1 - ξ 3 ^ 2) ^ 2 < 1 := lt_of_le_of_ne h3_le hne
      have hlt :
          (1 - ξ 3 ^ 2) ^ 2 *
              ((1 + ξ 2) * (1 - ξ 2) ^ 2 * (1 + ξ 4) ^ 2 * (1 - ξ 4) * (ξ 4 - ξ 2)) <
            1 * (2 * t * (1 - t) ^ 2 * (1 + t) ^ 4) :=
        mul_lt_mul h3_lt h24_le h24_pos zero_le_one
      linarith
    have h3 : ξ 3 = 0 := by
      have h1_sub : 1 - ξ 3 ^ 2 = 1 := by
        have hpos_sum : 0 < 1 - ξ 3 ^ 2 + 1 := by nlinarith [(hmem 3).1, (hmem 3).2]
        have h_diff_zero : (1 - ξ 3 ^ 2 - 1) * (1 - ξ 3 ^ 2 + 1) = 0 := by
          have : (1 - ξ 3 ^ 2 - 1) * (1 - ξ 3 ^ 2 + 1) = (1 - ξ 3 ^ 2) ^ 2 - 1 := by ring
          rw [this, h3_eq, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp h_diff_zero).resolve_right hpos_sum.ne')
      exact sq_eq_zero_iff.mp (sub_eq_self.mp h1_sub)
    have h24_eq :
        (1 + ξ 2) * (1 - ξ 2) ^ 2 * (1 + ξ 4) ^ 2 * (1 - ξ 4) * (ξ 4 - ξ 2) =
          2 * t * (1 - t) ^ 2 * (1 + t) ^ 4 := by
      rw [h3_eq, one_mul] at hprod_ge
      exact le_antisymm h24_le hprod_ge
    obtain ⟨h2, h4⟩ := (f_six_eq_iff (hmem 2).1 (hmono (by decide : (2 : Fin 7) ≤ 4))
      (hmem 4).2).mp h24_eq
    ext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  · rintro rfl ξ' hmem' hmono'
    rw [← abs_det_vandermondeSupport_le_iff_of_basis (monomialBasis (by decide : 1 ≤ 6)) B]
    have hval : |(vandermondeSupport (monomialBasis (by decide : 1 ≤ 6))
        (concatSupports ξ₀ hmem₀ hmono₀)).det| =
        (1 / 45 : ℝ) * (2 * t * (1 - t) ^ 2 * (1 + t) ^ 4) := by
      rw [hdet₀, abs_of_nonneg (by positivity)]
    change |(vandermondeSupport (monomialBasis (by decide : 1 ≤ 6))
        (concatSupports ξ' hmem' hmono')).det| ≤
      |(vandermondeSupport (monomialBasis (by decide : 1 ≤ 6))
        (concatSupports ξ₀ hmem₀ hmono₀)).det|
    rw [hval]
    exact det_concat_r_six_le ξ' hmem' hmono'

end Papers.arxiv_2403_09378
