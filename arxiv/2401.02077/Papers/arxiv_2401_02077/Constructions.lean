module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Somphong Jitman, "Characterizations and Constructions of Linear Intersection Pairs of Cyclic
Codes over Finite Fields", arXiv:2401.02077 (v1, 2024), https://arxiv.org/abs/2401.02077v1.
Original paper copyright (c) 2024 Somphong Jitman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_02077.Existence

import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Separable

/-!
# Explicit Constructions of Linear Intersection Pairs of Cyclic Codes

Formalization of Section 3.1 (Theorem 3.6 and Corollaries 3.7–3.11) of Somphong Jitman,
*"Characterizations and Constructions of Linear Intersection Pairs of Cyclic Codes over Finite
Fields"* (`arXiv:2401.02077v1`).

## Main declarations

* `Papers.arxiv_2401_02077.counterexample_thm_L_proof_lcm`: explicit counterexample
  (`F = ZMod 2`, `n = 4`, `L = 1`, `g₁ = (X + 1) ^ 2`, `g₂ = X + 1`) showing that the intermediate
  equality `lcm(g₁, g₂ * R) = lcm(g₁, R)` fails when `gcd(g₁, R) ≠ 1`.
* `Papers.arxiv_2401_02077.exists_isLinearIntersectionPair_of_dvd_div`,
  `Papers.arxiv_2401_02077.isLinearIntersectionPair_of_dvd_div_of_isCoprime`: constructing linear
  `s`-intersection pairs (`ℓ ≤ s ≤ ℓ + deg g₁`) and exact linear `ℓ`-intersection pairs (when
  `IsCoprime g₁ ((X ^ n - 1) / (L * g₁))`) from divisors `g₂ ∣ g₁ ∣ (X ^ n - 1) / L`.
* `Papers.arxiv_2401_02077.isLinearIntersectionPair_of_dvd_div_of_coprime_card`: simple-root
  specialization when `Nat.Coprime n (Fintype.card F)`.
* `Papers.arxiv_2401_02077.isLinearIntersectionPair_pow_char_pow`: repeated-root construction
  yielding linear `(ℓ * s)`-intersection pairs of length `p ^ ν * n'` for all `0 ≤ s ≤ p ^ ν`.
* `Papers.arxiv_2401_02077.isLinearIntersectionPair_pow_char_pow_zero`,
  `Papers.arxiv_2401_02077.isLinearIntersectionPair_pow_char_pow_X_sub_one`,
  `Papers.arxiv_2401_02077.isLinearIntersectionPair_pow_char_pow_X_sq_sub_one`,
  `Papers.arxiv_2401_02077.exists_irred_quad_and_isLinearIntersectionPair`: specializations with
  `L ∈ {1, X - 1, X ^ 2 - 1, a}` for `a` irreducible quadratic dividing `X ^ n' - 1`.

## Source correspondence

* `main.tex` (`arXiv:2401.02077v1`), Section 3.1 (lines 317–383):
  * Theorem 3.6 (`\label{thm:L(x)}`, lines 317–325):
    `counterexample_thm_L_proof_lcm`,
    `exists_isLinearIntersectionPair_of_dvd_div`,
    `isLinearIntersectionPair_of_dvd_div_of_isCoprime`.
  * Corollary 3.7 (`\label{cor:L(x)}`, lines 336–341):
    `isLinearIntersectionPair_of_dvd_div_of_coprime_card`.
  * Corollary 3.8 (`\label{cor:Lex-main}`, lines 346–350):
    `isLinearIntersectionPair_pow_char_pow`.
  * Corollary 3.9 (lines 356–360): `isLinearIntersectionPair_pow_char_pow_zero`.
  * Corollary 3.10 (lines 365–367): `isLinearIntersectionPair_pow_char_pow_X_sub_one`.
  * Corollary 3.11 (lines 372–379):
    `isLinearIntersectionPair_pow_char_pow_X_sq_sub_one`,
    `exists_irred_quad_and_isLinearIntersectionPair`.

## Formalization Notes

* `main.tex` (`arXiv:2401.02077v1`), proof of Theorem 3.6
  (line 326): claims `lcm(g₁, g₂ * R) = lcm(g₁, R)` whenever `g₂ ∣ g₁` (where
  `R = (X ^ n - 1) / (L * g₁)`). This fails when `gcd(g₁, R) ≠ 1` (disproved by
  `counterexample_thm_L_proof_lcm`), while the statement of Theorem 3.6 itself holds via
  `R ∣ lcm(g₁, g₂ * R) ∣ g₁ * R`, as proved in `exists_isLinearIntersectionPair_of_dvd_div`.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2401_02077

section Constructions

private lemma monic_X_pow_sub_one'' {F : Type*} [Field F] (n : ℕ) [NeZero n] :
    (X ^ n - 1 : F[X]).Monic := by
  simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n)

private lemma ediv_eq_of_eq_mul {R : Type*} [EuclideanDomain R] {a b q : R}
    (hb : b ≠ 0) (h : a = b * q) : a / b = q :=
  mul_left_cancel₀ hb ((EuclideanDomain.mul_div_cancel' hb ⟨q, h⟩).trans h)

/-- Counterexample showing that `g₂ ∣ g₁ ∣ (X ^ 4 - 1) / L` does not imply
`polyLcm g₁ (g₂ * R) = polyLcm g₁ R` when `gcd(g₁, R) ≠ 1`: over `F = ZMod 2` with `n = 4`,
`L = 1`, `g₁ = (X + 1) ^ 2`, `g₂ = X + 1`, and `R = (X ^ 4 - 1) / (L * g₁)`, all divisibility
hypotheses hold, yet `polyLcm g₁ (g₂ * R) ≠ polyLcm g₁ R`. -/
theorem counterexample_thm_L_proof_lcm :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let L : (ZMod 2)[X] := 1
    let g₁ : (ZMod 2)[X] := (X + 1) ^ 2
    let g₂ : (ZMod 2)[X] := X + 1
    let R : (ZMod 2)[X] := (X ^ 4 - 1) / (L * g₁)
    L.Monic ∧ L ∣ X ^ 4 - 1 ∧ g₁.Monic ∧ g₂.Monic ∧
      g₂ ∣ g₁ ∧ g₁ ∣ (X ^ 4 - 1) / L ∧
      polyLcm g₁ (g₂ * R) ≠ polyLcm g₁ R := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) 2]
    have h2z : (2 : ZMod 2) = 0 := rfl
    rw [h2z, map_zero]
  have hX4 : (X ^ 4 - 1 : (ZMod 2)[X]) = (X + 1) ^ 4 := by
    have hexp : (X + 1 : (ZMod 2)[X]) ^ 4 - (X ^ 4 - 1) =
        2 * (2 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1) := by ring
    rw [h2, zero_mul, sub_eq_zero] at hexp
    exact hexp.symm
  have hL_mon : (1 : (ZMod 2)[X]).Monic := monic_one
  have hg₂_mon : (X + 1 : (ZMod 2)[X]).Monic := by
    simpa using monic_X_add_C (1 : ZMod 2)
  have hg₁_mon : ((X + 1 : (ZMod 2)[X]) ^ 2).Monic := hg₂_mon.pow 2
  have hg₂_dvd_g₁ : (X + 1 : (ZMod 2)[X]) ∣ (X + 1) ^ 2 := ⟨X + 1, by ring⟩
  have hg₁_dvd_div : (X + 1 : (ZMod 2)[X]) ^ 2 ∣ (X ^ 4 - 1) / 1 := by
    rw [EuclideanDomain.div_one, hX4]
    exact ⟨(X + 1) ^ 2, by ring⟩
  have hR_eq : (X ^ 4 - 1 : (ZMod 2)[X]) / (1 * (X + 1) ^ 2) = (X + 1) ^ 2 := by
    have hmul : (X ^ 4 - 1 : (ZMod 2)[X]) = (1 * (X + 1) ^ 2) * (X + 1) ^ 2 := by
      rw [hX4]; ring
    exact ediv_eq_of_eq_mul (hL_mon.mul hg₁_mon).ne_zero hmul
  refine ⟨hL_mon, one_dvd _, hg₁_mon, hg₂_mon, hg₂_dvd_g₁, hg₁_dvd_div, ?_⟩
  rw [hR_eq]
  intro heq
  have hdeg := congrArg natDegree heq
  have hlcm1 : Associated (polyLcm ((X + 1 : (ZMod 2)[X]) ^ 2) ((X + 1) * (X + 1) ^ 2))
      ((X + 1) ^ 3) := by
    refine associated_of_dvd_dvd
      (polyLcm_dvd_iff.mpr ⟨⟨X + 1, by ring⟩, ⟨1, by ring⟩⟩) ?_
    calc (X + 1 : (ZMod 2)[X]) ^ 3 = (X + 1) * (X + 1) ^ 2 := by ring
      _ ∣ polyLcm ((X + 1) ^ 2) ((X + 1) * (X + 1) ^ 2) := dvd_polyLcm_right _ _
  have hlcm2 : Associated (polyLcm ((X + 1 : (ZMod 2)[X]) ^ 2) ((X + 1) ^ 2))
      ((X + 1) ^ 2) :=
    associated_of_dvd_dvd (polyLcm_dvd_iff.mpr ⟨dvd_rfl, dvd_rfl⟩) (dvd_polyLcm_left _ _)
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hlcm1),
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hlcm2)] at hdeg
  have hdeg_base : (X + 1 : (ZMod 2)[X]).natDegree = 1 :=
    natDegree_X_add_C (1 : ZMod 2)
  rw [natDegree_pow, natDegree_pow, hdeg_base] at hdeg
  omega

private lemma thm_L_setup {F : Type*} [Field F] {n : ℕ} [NeZero n] {L g₁ g₂ : F[X]} {ℓ : ℕ}
    (hL_monic : L.Monic) (hL_dvd : L ∣ X ^ n - 1) (hL_deg : L.natDegree = ℓ)
    (hg₁_monic : g₁.Monic) (hg₂_monic : g₂.Monic)
    (hg₂_dvd : g₂ ∣ g₁) (hg₁_dvd : g₁ ∣ (X ^ n - 1) / L) :
    let R := (X ^ n - 1) / (L * g₁)
    let k := (g₂ * (X ^ n - 1)) / (L * g₁)
    (L * g₁) * R = X ^ n - 1 ∧
      R.Monic ∧
      k = g₂ * R ∧
      k.Monic ∧
      k ∣ X ^ n - 1 ∧
      g₁ * R ∣ X ^ n - 1 ∧
      ℓ + g₁.natDegree ≤ n ∧
      (g₁ * R).natDegree = n - ℓ ∧
      R.natDegree = n - (ℓ + g₁.natDegree) := by
  intro R k
  have hXn_monic := monic_X_pow_sub_one'' (F := F) n
  have hL_mul_div : L * ((X ^ n - 1) / L) = X ^ n - 1 :=
    EuclideanDomain.mul_div_cancel' hL_monic.ne_zero hL_dvd
  have hLg₁_dvd : L * g₁ ∣ X ^ n - 1 := by
    obtain ⟨q, hq⟩ := hg₁_dvd
    refine ⟨q, ?_⟩
    calc (X ^ n - 1 : F[X]) = L * ((X ^ n - 1) / L) := hL_mul_div.symm
      _ = L * (g₁ * q) := by rw [hq]
      _ = L * g₁ * q := by ring
  have hLg₁_monic : (L * g₁).Monic := hL_monic.mul hg₁_monic
  have hLg₁_mul_R : (L * g₁) * R = X ^ n - 1 :=
    EuclideanDomain.mul_div_cancel' hLg₁_monic.ne_zero hLg₁_dvd
  have hR_monic : R.Monic :=
    Polynomial.Monic.of_mul_monic_left hLg₁_monic (hLg₁_mul_R ▸ hXn_monic)
  have hk_eq : k = g₂ * R :=
    ediv_eq_of_eq_mul hLg₁_monic.ne_zero (by rw [← hLg₁_mul_R]; ring)
  have hk_monic : k.Monic := hk_eq ▸ hg₂_monic.mul hR_monic
  have hg₁R_dvd : g₁ * R ∣ X ^ n - 1 :=
    ⟨L, by calc (X ^ n - 1 : F[X]) = (L * g₁) * R := hLg₁_mul_R.symm
      _ = g₁ * R * L := by ring⟩
  have hk_dvd : k ∣ X ^ n - 1 :=
    dvd_trans (hk_eq ▸ mul_dvd_mul_right hg₂_dvd R) hg₁R_dvd
  have hdeg_total : ℓ + g₁.natDegree + R.natDegree = n := by
    have hd := congrArg natDegree hLg₁_mul_R
    rw [natDegree_mul hLg₁_monic.ne_zero hR_monic.ne_zero,
      natDegree_mul hL_monic.ne_zero hg₁_monic.ne_zero, ← C_1, natDegree_X_pow_sub_C, hL_deg] at hd
    exact hd
  have hg₁R_deg : (g₁ * R).natDegree = n - ℓ := by
    rw [natDegree_mul hg₁_monic.ne_zero hR_monic.ne_zero]
    omega
  refine ⟨hLg₁_mul_R, hR_monic, hk_eq, hk_monic, hk_dvd, hg₁R_dvd, by omega, hg₁R_deg, by omega⟩

/-- Let `L ∣ X ^ n - 1` (`n ≠ 0`) be monic of degree `ℓ`, and let `g₁, g₂` be monic with
`g₂ ∣ g₁` and `g₁ ∣ (X ^ n - 1) / L`. Then `k := (g₂ * (X ^ n - 1)) / (L * g₁)` is a monic
divisor of `X ^ n - 1` and the cyclic codes of length `n` generated by `g₁` and `k` form a linear
`s`-intersection pair for some `ℓ ≤ s ≤ ℓ + g₁.natDegree`. -/
theorem exists_isLinearIntersectionPair_of_dvd_div {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {L g₁ g₂ : F[X]} {ℓ : ℕ}
    (hL_monic : L.Monic) (hL_dvd : L ∣ X ^ n - 1) (hL_deg : L.natDegree = ℓ)
    (hg₁_monic : g₁.Monic) (hg₂_monic : g₂.Monic)
    (hg₂_dvd : g₂ ∣ g₁) (hg₁_dvd : g₁ ∣ (X ^ n - 1) / L) :
    let k := (g₂ * (X ^ n - 1)) / (L * g₁)
    k.Monic ∧ k ∣ X ^ n - 1 ∧
      ∃ s : ℕ, ℓ ≤ s ∧ s ≤ ℓ + g₁.natDegree ∧
        IsLinearIntersectionPair (TauCeti.cyclicCodeOfGenPoly n g₁)
          (TauCeti.cyclicCodeOfGenPoly n k) s := by
  intro k
  obtain ⟨hLg₁_mul_R, hR_monic, hk_eq, hk_monic, hk_dvd, hg₁R_dvd, hℓg₁_le, hg₁R_deg, hR_deg⟩ :=
    thm_L_setup hL_monic hL_dvd hL_deg hg₁_monic hg₂_monic hg₂_dvd hg₁_dvd
  set R := (X ^ n - 1) / (L * g₁)
  have hg₁_dvd_Xn : g₁ ∣ X ^ n - 1 :=
    ⟨L * R, by calc (X ^ n - 1 : F[X]) = (L * g₁) * R := hLg₁_mul_R.symm
      _ = g₁ * (L * R) := by ring⟩
  have hR_dvd_lcm : R ∣ polyLcm g₁ k := by
    dsimp [k]
    rw [hk_eq]
    exact dvd_trans (dvd_mul_left R g₂) (dvd_polyLcm_right g₁ (g₂ * R))
  have hlcm_dvd_g₁R : polyLcm g₁ k ∣ g₁ * R := by
    dsimp [k]
    rw [hk_eq]
    exact polyLcm_dvd_iff.mpr ⟨dvd_mul_right g₁ R, mul_dvd_mul_right hg₂_dvd R⟩
  have hg₁R_ne : g₁ * R ≠ 0 := (hg₁_monic.mul hR_monic).ne_zero
  have hlcm_ne : polyLcm g₁ k ≠ 0 := polyLcm_ne_zero hg₁_monic.ne_zero hk_monic.ne_zero
  have hdeg_lb : n - (ℓ + g₁.natDegree) ≤ (polyLcm g₁ k).natDegree := by
    rw [← hR_deg]
    exact Polynomial.natDegree_le_of_dvd hR_dvd_lcm hlcm_ne
  have hdeg_ub : (polyLcm g₁ k).natDegree ≤ n - ℓ := by
    rw [← hg₁R_deg]
    exact Polynomial.natDegree_le_of_dvd hlcm_dvd_g₁R hg₁R_ne
  let C₁ := TauCeti.cyclicCodeOfGenPoly n g₁
  let C₂ := TauCeti.cyclicCodeOfGenPoly n k
  let s := Module.finrank F ↥(C₁ ⊓ C₂)
  have hs_le_n : s ≤ n := isLinearIntersectionPair_le_length (C := C₁) (D := C₂) rfl
  have hlcm_deg : (polyLcm g₁ k).natDegree = n - s :=
    (isLinearIntersectionPair_cyclicCodeOfGenPoly_iff hg₁_dvd_Xn hk_dvd hs_le_n).mp rfl
  refine ⟨hk_monic, hk_dvd, s, ?_, ?_, rfl⟩ <;> omega

/-- Under the hypotheses of `exists_isLinearIntersectionPair_of_dvd_div`, if additionally
`IsCoprime g₁ ((X ^ n - 1) / (L * g₁))`, then the cyclic codes generated by `g₁` and
`k := (g₂ * (X ^ n - 1)) / (L * g₁)` form a linear `ℓ`-intersection pair. -/
theorem isLinearIntersectionPair_of_dvd_div_of_isCoprime {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {L g₁ g₂ : F[X]} {ℓ : ℕ}
    (hL_monic : L.Monic) (hL_dvd : L ∣ X ^ n - 1) (hL_deg : L.natDegree = ℓ)
    (hg₁_monic : g₁.Monic) (hg₂_monic : g₂.Monic)
    (hg₂_dvd : g₂ ∣ g₁) (hg₁_dvd : g₁ ∣ (X ^ n - 1) / L)
    (hcop : IsCoprime g₁ ((X ^ n - 1) / (L * g₁))) :
    IsLinearIntersectionPair (TauCeti.cyclicCodeOfGenPoly n g₁)
      (TauCeti.cyclicCodeOfGenPoly n ((g₂ * (X ^ n - 1)) / (L * g₁))) ℓ := by
  set R := (X ^ n - 1) / (L * g₁)
  set k := (g₂ * (X ^ n - 1)) / (L * g₁)
  obtain ⟨hLg₁_mul_R, _, hk_eq, hk_monic, hk_dvd, _, hℓg₁_le, hg₁R_deg, _⟩ :=
    thm_L_setup hL_monic hL_dvd hL_deg hg₁_monic hg₂_monic hg₂_dvd hg₁_dvd
  have hg₁_dvd_Xn : g₁ ∣ X ^ n - 1 :=
    ⟨L * R, by calc (X ^ n - 1 : F[X]) = (L * g₁) * R := hLg₁_mul_R.symm
      _ = g₁ * (L * R) := by ring⟩
  have hR_dvd_lcm : R ∣ polyLcm g₁ k := by
    dsimp [k]
    rw [hk_eq]
    exact dvd_trans (dvd_mul_left R g₂) (dvd_polyLcm_right g₁ (g₂ * R))
  have hg₁R_dvd_lcm : g₁ * R ∣ polyLcm g₁ k :=
    IsCoprime.mul_dvd hcop (dvd_polyLcm_left g₁ k) hR_dvd_lcm
  have hlcm_dvd_g₁R : polyLcm g₁ k ∣ g₁ * R := by
    dsimp [k]
    rw [hk_eq]
    exact polyLcm_dvd_iff.mpr ⟨dvd_mul_right g₁ R, mul_dvd_mul_right hg₂_dvd R⟩
  have hlcm_deg : (polyLcm g₁ k).natDegree = n - ℓ := by
    rw [← hg₁R_deg]
    exact natDegree_eq_of_degree_eq
      (degree_eq_degree_of_associated (associated_of_dvd_dvd hlcm_dvd_g₁R hg₁R_dvd_lcm))
  exact (isLinearIntersectionPair_cyclicCodeOfGenPoly_iff hg₁_dvd_Xn hk_dvd (by omega)).mpr hlcm_deg

private lemma isCoprime_of_mul_dvd_X_pow_sub_one {F : Type*} [Field F] {n : ℕ}
    (hn_ne : (n : F) ≠ 0) {A B : F[X]} (hdvd : A * B ∣ X ^ n - 1) : IsCoprime A B := by
  classical
  have hsep_Xn : Separable (X ^ n - 1 : F[X]) := by
    simpa only [C_1] using separable_X_pow_sub_C (1 : F) hn_ne one_ne_zero
  have hsq : Squarefree (A * B) := (hsep_Xn.of_dvd hdvd).squarefree
  let d := EuclideanDomain.gcd A B
  have hd_sq : d * d ∣ A * B :=
    mul_dvd_mul (EuclideanDomain.gcd_dvd_left A B) (EuclideanDomain.gcd_dvd_right A B)
  obtain ⟨u, hu⟩ := hsq d hd_sq
  refine ⟨EuclideanDomain.gcdA A B * (u⁻¹ : (F[X])ˣ),
    EuclideanDomain.gcdB A B * (u⁻¹ : (F[X])ˣ), ?_⟩
  calc EuclideanDomain.gcdA A B * (u⁻¹ : (F[X])ˣ) * A +
        EuclideanDomain.gcdB A B * (u⁻¹ : (F[X])ˣ) * B
      = (A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B) * (u⁻¹ : (F[X])ˣ) := by ring
    _ = d * (u⁻¹ : (F[X])ˣ) := by rw [← EuclideanDomain.gcd_eq_gcd_ab A B]
    _ = (u : F[X]) * (u⁻¹ : (F[X])ˣ) := by rw [hu]
    _ = 1 := Units.mul_inv u

private lemma natCast_ne_zero_of_coprime {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hcop : Nat.Coprime n (Fintype.card F)) : (n : F) ≠ 0 := by
  obtain ⟨p, _, ⟨s, hs⟩, hp, hcard⟩ := FiniteField.card' F
  have _ : Fact p.Prime := ⟨hp⟩
  have hps : p ∣ Fintype.card F := hcard ▸ dvd_pow_self p hs.ne'
  have hndvd : ¬ p ∣ n := fun hd ↦ hp.not_dvd_one (hcop.symm.gcd_eq_one ▸ Nat.dvd_gcd hps hd)
  exact fun h0 ↦ hndvd ((CharP.cast_eq_zero_iff F p n).mp h0)

/-- When `F` is a finite field and `Nat.Coprime n (Fintype.card F)` (`[NeZero n]`), `X ^ n - 1`
is separable, so any monic `L ∣ X ^ n - 1` of degree `ℓ` and monic `g₂ ∣ g₁ ∣ (X ^ n - 1) / L`
yield a linear `ℓ`-intersection pair of cyclic codes generated by `g₁` and
`(g₂ * (X ^ n - 1)) / (L * g₁)`. -/
theorem isLinearIntersectionPair_of_dvd_div_of_coprime_card {F : Type*} [Field F] [Fintype F]
    {n : ℕ} [NeZero n] (hcop : Nat.Coprime n (Fintype.card F))
    {L g₁ g₂ : F[X]} {ℓ : ℕ}
    (hL_monic : L.Monic) (hL_dvd : L ∣ X ^ n - 1) (hL_deg : L.natDegree = ℓ)
    (hg₁_monic : g₁.Monic) (hg₂_monic : g₂.Monic)
    (hg₂_dvd : g₂ ∣ g₁) (hg₁_dvd : g₁ ∣ (X ^ n - 1) / L) :
    IsLinearIntersectionPair (TauCeti.cyclicCodeOfGenPoly n g₁)
      (TauCeti.cyclicCodeOfGenPoly n ((g₂ * (X ^ n - 1)) / (L * g₁))) ℓ := by
  obtain ⟨_, _, _, _, _, hg₁R_dvd, _, _, _⟩ :=
    thm_L_setup hL_monic hL_dvd hL_deg hg₁_monic hg₂_monic hg₂_dvd hg₁_dvd
  have hcop_g₁R : IsCoprime g₁ ((X ^ n - 1) / (L * g₁)) :=
    isCoprime_of_mul_dvd_X_pow_sub_one (natCast_ne_zero_of_coprime hcop) hg₁R_dvd
  exact isLinearIntersectionPair_of_dvd_div_of_isCoprime
    hL_monic hL_dvd hL_deg hg₁_monic hg₂_monic hg₂_dvd hg₁_dvd hcop_g₁R

/-- Over a finite field `F` of characteristic `p`, let `n = p ^ ν * n'` with `[NeZero n']` and
`¬ p ∣ n'`. Let `L ∣ X ^ n' - 1` be monic of degree `ℓ`, and let `g₁, g₂` be monic with
`g₁ ∣ (X ^ n' - 1) / L` and `g₂ ∣ g₁ ^ (p ^ ν)`. Then for every `s ≤ p ^ ν`, the cyclic codes of
length `n` generated by `g₁ ^ (p ^ ν)` and `(g₂ * (X ^ n - 1)) / (L ^ s * g₁ ^ (p ^ ν))` form a
linear `(ℓ * s)`-intersection pair. -/
theorem isLinearIntersectionPair_pow_char_pow {F : Type*} [Field F] [Finite F]
    {p ν n' : ℕ} (hp : CharP F p) [NeZero n'] (hpn : ¬ p ∣ n')
    {L g₁ g₂ : F[X]} {ℓ : ℕ}
    (hL_monic : L.Monic) (hL_dvd : L ∣ X ^ n' - 1) (hL_deg : L.natDegree = ℓ)
    (hg₁_monic : g₁.Monic) (hg₂_monic : g₂.Monic)
    (hg₁_dvd : g₁ ∣ (X ^ n' - 1) / L) (hg₂_dvd : g₂ ∣ g₁ ^ (p ^ ν))
    {s : ℕ} (hs : s ≤ p ^ ν) :
    let n := p ^ ν * n'
    let _ : NeZero n :=
      ⟨mul_ne_zero (pow_ne_zero ν (CharP.char_is_prime F p).ne_zero) (NeZero.ne n')⟩
    IsLinearIntersectionPair (TauCeti.cyclicCodeOfGenPoly n (g₁ ^ (p ^ ν)))
      (TauCeti.cyclicCodeOfGenPoly n ((g₂ * (X ^ n - 1)) / (L ^ s * g₁ ^ (p ^ ν)))) (ℓ * s) := by
  intro n _
  have _ : Fintype F := Fintype.ofFinite F
  have hp_prime : p.Prime := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨_, _, _, _, _, hg₁Q_dvd, _, _, _⟩ :=
    thm_L_setup hL_monic hL_dvd hL_deg hg₁_monic hg₁_monic dvd_rfl hg₁_dvd
  set Q := (X ^ n' - 1) / (L * g₁)
  have hXn'_eq : (X ^ n' - 1 : F[X]) = L * g₁ * Q :=
    (EuclideanDomain.mul_div_cancel' (hL_monic.mul hg₁_monic).ne_zero
      (by obtain ⟨q, hq⟩ := hg₁_dvd; exact ⟨q, by
        calc (X ^ n' - 1 : F[X]) = L * ((X ^ n' - 1) / L) :=
            (EuclideanDomain.mul_div_cancel' hL_monic.ne_zero hL_dvd).symm
          _ = L * g₁ * q := by rw [hq]; ring⟩)).symm
  have hXn_eq : (X ^ n - 1 : F[X]) = L ^ (p ^ ν) * g₁ ^ (p ^ ν) * Q ^ (p ^ ν) := by
    have hpow : (X ^ n' - 1 : F[X]) ^ (p ^ ν) = X ^ n - 1 := by
      rw [sub_pow_char_pow, one_pow, ← pow_mul, mul_comm n' (p ^ ν)]
    rw [← hpow, hXn'_eq, mul_pow, mul_pow]
  have hLs_monic : (L ^ s).Monic := hL_monic.pow s
  have hLs_deg : (L ^ s).natDegree = ℓ * s := by rw [natDegree_pow, hL_deg, mul_comm]
  have hLs_dvd : L ^ s ∣ X ^ n - 1 := by
    obtain ⟨r, hr⟩ := exists_add_of_le hs
    refine ⟨L ^ r * g₁ ^ (p ^ ν) * Q ^ (p ^ ν), ?_⟩
    rw [hXn_eq, hr, pow_add]
    ring
  have hg₁pow_monic : (g₁ ^ (p ^ ν)).Monic := hg₁_monic.pow (p ^ ν)
  have hg₁pow_dvd : g₁ ^ (p ^ ν) ∣ (X ^ n - 1) / (L ^ s) := by
    obtain ⟨r, hr⟩ := exists_add_of_le hs
    have hdiv_Ls : (X ^ n - 1) / (L ^ s) = L ^ r * g₁ ^ (p ^ ν) * Q ^ (p ^ ν) :=
      ediv_eq_of_eq_mul hLs_monic.ne_zero (by rw [hXn_eq, hr, pow_add]; ring)
    rw [hdiv_Ls]
    exact ⟨L ^ r * Q ^ (p ^ ν), by ring⟩
  have hcop_n' : Nat.Coprime n' (Fintype.card F) := by
    obtain ⟨k, _, hcard⟩ := FiniteField.card F p
    rw [hcard]
    exact (hp_prime.coprime_iff_not_dvd.mpr hpn).symm.pow_right k
  have hn'_ne : (n' : F) ≠ 0 := natCast_ne_zero_of_coprime hcop_n'
  have hcop_g₁L : IsCoprime g₁ L :=
    IsCoprime.symm (isCoprime_of_mul_dvd_X_pow_sub_one hn'_ne ⟨Q, hXn'_eq⟩)
  have hcop_g₁Q : IsCoprime g₁ Q :=
    isCoprime_of_mul_dvd_X_pow_sub_one hn'_ne hg₁Q_dvd
  have hcop_pow : IsCoprime (g₁ ^ (p ^ ν)) ((X ^ n - 1) / (L ^ s * g₁ ^ (p ^ ν))) := by
    obtain ⟨r, hr⟩ := exists_add_of_le hs
    have hrem : (X ^ n - 1) / (L ^ s * g₁ ^ (p ^ ν)) = L ^ r * Q ^ (p ^ ν) :=
      ediv_eq_of_eq_mul (hLs_monic.mul hg₁pow_monic).ne_zero (by rw [hXn_eq, hr, pow_add]; ring)
    rw [hrem]
    exact IsCoprime.pow_left
      (IsCoprime.mul_right (IsCoprime.pow_right hcop_g₁L) (IsCoprime.pow_right hcop_g₁Q))
  exact isLinearIntersectionPair_of_dvd_div_of_isCoprime
    hLs_monic hLs_dvd hLs_deg hg₁pow_monic hg₂_monic hg₂_dvd hg₁pow_dvd hcop_pow

/-- Setting `L = 1` (`ℓ = 0`) and `s = 1` in the repeated-root construction produces a linear
`0`-intersection pair of cyclic codes of length `p ^ ν * n'` generated by `g₁ ^ (p ^ ν)` and
`(g₂ * (X ^ n - 1)) / (g₁ ^ (p ^ ν))`. -/
theorem isLinearIntersectionPair_pow_char_pow_zero {F : Type*} [Field F] [Finite F]
    {p ν n' : ℕ} (hp : CharP F p) [NeZero n'] (hpn : ¬ p ∣ n')
    {g₁ g₂ : F[X]} (hg₁_monic : g₁.Monic) (hg₂_monic : g₂.Monic)
    (hg₁_dvd : g₁ ∣ X ^ n' - 1) (hg₂_dvd : g₂ ∣ g₁ ^ (p ^ ν)) :
    let n := p ^ ν * n'
    let _ : NeZero n :=
      ⟨mul_ne_zero (pow_ne_zero ν (CharP.char_is_prime F p).ne_zero) (NeZero.ne n')⟩
    IsLinearIntersectionPair (TauCeti.cyclicCodeOfGenPoly n (g₁ ^ (p ^ ν)))
      (TauCeti.cyclicCodeOfGenPoly n ((g₂ * (X ^ n - 1)) / (g₁ ^ (p ^ ν)))) 0 := by
  have hp_prime : p.Prime := CharP.char_is_prime F p
  have h1_le : 1 ≤ p ^ ν := Nat.one_le_pow ν p hp_prime.pos
  have h := isLinearIntersectionPair_pow_char_pow hp hpn (L := (1 : F[X])) (ℓ := 0)
    monic_one (one_dvd _) natDegree_one hg₁_monic hg₂_monic
    (by simpa using hg₁_dvd) hg₂_dvd (s := 1) h1_le
  simpa using h

/-- Setting `L = X - 1` (`ℓ = 1`) in the repeated-root construction produces a linear
`s`-intersection pair of cyclic codes of length `n = p ^ ν * n'` for all `0 ≤ s ≤ p ^ ν`. -/
theorem isLinearIntersectionPair_pow_char_pow_X_sub_one {F : Type*} [Field F] [Finite F]
    {p ν n' : ℕ} (hp : CharP F p) [NeZero n'] (hpn : ¬ p ∣ n')
    {g₁ g₂ : F[X]} (hg₁_monic : g₁.Monic) (hg₂_monic : g₂.Monic)
    (hg₁_dvd : g₁ ∣ (X ^ n' - 1) / (X - 1)) (hg₂_dvd : g₂ ∣ g₁ ^ (p ^ ν))
    {s : ℕ} (hs : s ≤ p ^ ν) :
    let n := p ^ ν * n'
    let _ : NeZero n :=
      ⟨mul_ne_zero (pow_ne_zero ν (CharP.char_is_prime F p).ne_zero) (NeZero.ne n')⟩
    IsLinearIntersectionPair (TauCeti.cyclicCodeOfGenPoly n (g₁ ^ (p ^ ν)))
      (TauCeti.cyclicCodeOfGenPoly n ((g₂ * (X ^ n - 1)) / ((X - 1) ^ s * g₁ ^ (p ^ ν)))) s := by
  have hdvd : (X - 1 : F[X]) ∣ X ^ n' - 1 := by
    simpa only [one_pow] using sub_dvd_pow_sub_pow (X : F[X]) 1 n'
  have h := isLinearIntersectionPair_pow_char_pow hp hpn (L := X - 1) (ℓ := 1)
    (monic_X_sub_C 1) hdvd (by rw [← C_1, natDegree_X_sub_C])
    hg₁_monic hg₂_monic hg₁_dvd hg₂_dvd hs
  simpa using h

/-- If `Even n'`, then `X ^ 2 - 1 ∣ X ^ n' - 1` and setting `L = X ^ 2 - 1` (`ℓ = 2`) produces a
linear `(2 * s)`-intersection pair of cyclic codes of length `n = p ^ ν * n'` for all
`0 ≤ s ≤ p ^ ν`. -/
theorem isLinearIntersectionPair_pow_char_pow_X_sq_sub_one {F : Type*} [Field F] [Finite F]
    {p ν n' : ℕ} (hp : CharP F p) [NeZero n'] (hpn : ¬ p ∣ n') (heven : Even n')
    {g₁ g₂ : F[X]} (hg₁_monic : g₁.Monic) (hg₂_monic : g₂.Monic)
    (hg₁_dvd : g₁ ∣ (X ^ n' - 1) / (X ^ 2 - 1)) (hg₂_dvd : g₂ ∣ g₁ ^ (p ^ ν))
    {s : ℕ} (hs : s ≤ p ^ ν) :
    let n := p ^ ν * n'
    let _ : NeZero n :=
      ⟨mul_ne_zero (pow_ne_zero ν (CharP.char_is_prime F p).ne_zero) (NeZero.ne n')⟩
    (X ^ 2 - 1 : F[X]) ∣ X ^ n' - 1 ∧
      IsLinearIntersectionPair (TauCeti.cyclicCodeOfGenPoly n (g₁ ^ (p ^ ν)))
        (TauCeti.cyclicCodeOfGenPoly n ((g₂ * (X ^ n - 1)) / ((X ^ 2 - 1) ^ s * g₁ ^ (p ^ ν))))
        (2 * s) := by
  obtain ⟨m, hm⟩ := heven
  have hm_eq : n' = 2 * m := by omega
  have hL_monic : (X ^ 2 - 1 : F[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : F) (by decide)
  have hL_dvd : (X ^ 2 - 1 : F[X]) ∣ X ^ n' - 1 := by
    rw [hm_eq, pow_mul]
    simpa only [one_pow] using sub_dvd_pow_sub_pow (X ^ 2 : F[X]) 1 m
  have hL_deg : (X ^ 2 - 1 : F[X]).natDegree = 2 := by rw [← C_1, natDegree_X_pow_sub_C]
  exact ⟨hL_dvd, isLinearIntersectionPair_pow_char_pow hp hpn hL_monic hL_dvd hL_deg
    hg₁_monic hg₂_monic hg₁_dvd hg₂_dvd hs⟩

/-- If `orderOf (Fintype.card F : ZMod d) = 2` for some `d ∈ n'.divisors`, then `X ^ n' - 1` has
a monic irreducible factor `a : F[X]` of degree `2`, and for any monic `g₁, g₂` with
`g₁ ∣ (X ^ n' - 1) / a` and `g₂ ∣ g₁ ^ (p ^ ν)`, the cyclic codes of length `n = p ^ ν * n'`
generated by `g₁ ^ (p ^ ν)` and `(g₂ * (X ^ n - 1)) / (a ^ s * g₁ ^ (p ^ ν))` form a linear
`(2 * s)`-intersection pair for all `0 ≤ s ≤ p ^ ν`. -/
theorem exists_irred_quad_and_isLinearIntersectionPair {F : Type*} [Field F] [Fintype F]
    {p ν n' : ℕ} (hp : CharP F p) [NeZero n'] (hpn : ¬ p ∣ n')
    (hord : ∃ d ∈ n'.divisors, orderOf (Fintype.card F : ZMod d) = 2) :
    let n := p ^ ν * n'
    let _ : NeZero n :=
      ⟨mul_ne_zero (pow_ne_zero ν (CharP.char_is_prime F p).ne_zero) (NeZero.ne n')⟩
    ∃ a : F[X], a.Monic ∧ Irreducible a ∧ a ∣ X ^ n' - 1 ∧ a.natDegree = 2 ∧
      ∀ {g₁ g₂ : F[X]}, g₁.Monic → g₂.Monic →
        g₁ ∣ (X ^ n' - 1) / a → g₂ ∣ g₁ ^ (p ^ ν) →
        ∀ {s : ℕ}, s ≤ p ^ ν →
          IsLinearIntersectionPair (TauCeti.cyclicCodeOfGenPoly n (g₁ ^ (p ^ ν)))
            (TauCeti.cyclicCodeOfGenPoly n ((g₂ * (X ^ n - 1)) / (a ^ s * g₁ ^ (p ^ ν))))
            (2 * s) := by
  intro n _
  obtain ⟨d, hd, hord2⟩ := hord
  have hp_prime : p.Prime := CharP.char_is_prime F p
  have hcop : Nat.Coprime n' (Fintype.card F) := by
    obtain ⟨k, _, hcard⟩ := FiniteField.card F p
    rw [hcard]
    exact (hp_prime.coprime_iff_not_dvd.mpr hpn).symm.pow_right k
  obtain ⟨hdvd_tot, hcard_cos⟩ := card_cyclotomicCosetsOfOrder hcop hd
  obtain ⟨m, hm⟩ := hdvd_tot
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, mul_zero] at hm
    exact (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)).ne' hm
  have htot_ge2 : 2 ≤ Nat.totient d := by
    rw [hm, hord2]
    exact Nat.le_mul_of_pos_right 2 hm_pos
  have hcos_pos : 0 < #(cyclotomicCosetsOfOrder n' (Fintype.card F) d) := by
    rw [hcard_cos, hord2]
    exact Nat.div_pos htot_ge2 (by decide)
  obtain ⟨S, hS⟩ := Finset.card_pos.mp hcos_pos
  have hS_all : S ∈ allCyclotomicCosets n' (Fintype.card F) := by
    rw [allCyclotomicCosets_eq_biUnion]
    exact Finset.mem_biUnion.mpr ⟨d, hd, hS⟩
  obtain ⟨hmon, hirr, hdeg⟩ := cosetIrredPoly_spec hcop hS_all
  have hadvd : cosetIrredPoly F n' hcop S ∣ X ^ n' - 1 := by
    rw [X_pow_sub_one_eq_prod_cosetIrredPoly hcop]
    exact Finset.dvd_prod_of_mem _ hS_all
  have hadeg : (cosetIrredPoly F n' hcop S).natDegree = 2 := by
    rw [hdeg, card_mem_cyclotomicCosetsOfOrder hcop hS, hord2]
  exact ⟨cosetIrredPoly F n' hcop S, hmon, hirr, hadvd, hadeg,
    fun {g₁ g₂} hg₁ hg₂ hg₁_dvd hg₂_dvd {s} hs ↦
      isLinearIntersectionPair_pow_char_pow hp hpn hmon hadvd hadeg hg₁ hg₂ hg₁_dvd hg₂_dvd hs⟩

end Constructions

end Papers.arxiv_2401_02077
