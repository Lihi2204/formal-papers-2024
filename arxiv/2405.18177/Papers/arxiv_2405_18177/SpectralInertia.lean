module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A, "On the resistance
   regular graphs", arXiv:2405.18177, https://arxiv.org/abs/2405.18177. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18177.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2405_18177.LaplacianSpectrum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Resistance Inertia, Spectral Bounds & All-Ones Polynomial

Formalizes the inertia of `R(G)`, Propositions `kf`, Theorems `twobds` and `irr` from Section 2
(*Preliminaries*) of Haritha T and Chithra A, "On the resistance regular graphs"
(`arXiv:2405.18177`), together with the counterexample and repair for Theorem `irr`.

## Main declarations

- **Inertia & pseudo-regularity**: `dotProduct_resMatrix_mulVec_neg_of_sum_eq_zero`,
  `resSpectralRadius_pos`, `resEigenvalues_zero_pos`, `resEigenvalues_neg_of_ne_zero`,
  `isUnit_resMatrix`, `IsPseudoResRegularOf.isResRegularOf`, `IsPseudoResRegular.isResRegular`,
  `abs_resEigenvalues_lt_resSpectralRadius_of_three_le`.
- **Spectral radius bounds**: `two_mul_kirchhoffIndex_div_card_le_resSpectralRadius`,
  `two_mul_kirchhoffIndex_div_card_eq_resSpectralRadius_iff`,
  `sqrt_mean_sq_resDegree_le_resSpectralRadius`,
  `sqrt_mean_sq_resDegree_eq_resSpectralRadius_iff`, `resSpectralRadius_le_sup'_avgResDegree`,
  `resSpectralRadius_eq_sup'_avgResDegree_iff`, `resSpectralRadius_bounds`.
- **All-ones polynomial**: `aeval_mulVec_of_mulVec_eq_smul`, `lagrangeAllOnesPoly`,
  `aeval_lagrangeAllOnesPoly_eq_allOnes`, `exists_poly_aeval_eq_allOnes_of_isIrreducible`,
  `not_exists_poly_aeval_eq_allOnes_signed_symmetric`.

## Source correspondence

- `resreg.tex:205-208` (`\label{kf}`): `two_mul_kirchhoffIndex_div_card_le_resSpectralRadius`,
  `two_mul_kirchhoffIndex_div_card_eq_resSpectralRadius_iff`.
- `resreg.tex:209-213` (`\label{twobds}`): `resSpectralRadius_bounds`.
- `resreg.tex:214-217` (`\label{irr}`): `exists_poly_aeval_eq_allOnes_of_isIrreducible`,
  `not_exists_poly_aeval_eq_allOnes_signed_symmetric`.
- `resreg.tex:368`: `dotProduct_resMatrix_mulVec_neg_of_sum_eq_zero`,
  `resEigenvalues_neg_of_ne_zero`.
-/

public section

namespace Papers.arxiv_2405_18177

open ElectricalNetwork SimpleGraph
open scoped InnerProductSpace Matrix Polynomial

section ResistanceInertiaAndBounds

private lemma eigenvectorBasis_sq_sum {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hH : M.IsHermitian) (v : V) :
    ⇑(hH.eigenvectorBasis v) ⬝ᵥ ⇑(hH.eigenvectorBasis v) = 1 := by
  have h : ‖hH.eigenvectorBasis v‖ ^ 2 = 1 := by rw [hH.eigenvectorBasis.orthonormal.1 v, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h; simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using h

private lemma eigenvectorBasis_dotProduct_zero {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hH : M.IsHermitian) {u v : V} (huv : u ≠ v) :
    ⇑(hH.eigenvectorBasis u) ⬝ᵥ ⇑(hH.eigenvectorBasis v) = 0 := by
  have h : ⟪hH.eigenvectorBasis u, hH.eigenvectorBasis v⟫_ℝ = 0 :=
    hH.eigenvectorBasis.orthonormal.2 huv
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h

private lemma resMatrix_mulVec_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : Fin (Fintype.card V)) :
    resMatrix G *ᵥ
        ⇑((isHermitian_resMatrix G).eigenvectorBasis
          ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) k)) =
      resEigenvalues G k •
        ⇑((isHermitian_resMatrix G).eigenvectorBasis
          ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) k)) := by
  have h1 := resMatrix_eigenvalues_eq G
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) k)
  rw [Equiv.symm_apply_apply] at h1
  exact h1 ▸ (isHermitian_resMatrix G).mulVec_eigenvectorBasis _

/-- **R(G) negative definiteness on `1⊥` (`resreg.tex:368`)**: for a connected graph `G` and any
nonzero mean-zero vector `x` (`∑ i, x i = 0`), `x ⬝ᵥ (R(G) *ᵥ x) < 0`. -/
theorem dotProduct_resMatrix_mulVec_neg_of_sum_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {x : V → ℝ} (hx_sum : ∑ i : V, x i = 0)
    (hx0 : x ≠ 0) : x ⬝ᵥ (resMatrix G *ᵥ x) < 0 := by
  classical
  let X := shiftedLaplacianInv G
  have h1 : x ⬝ᵥ (resMatrix G *ᵥ x) =
      (∑ i, x i * X i i) * (∑ j, x j) + (∑ i, x i) * (∑ j, X j j * x j) -
        2 * (x ⬝ᵥ (X *ᵥ x)) := by
    trans ∑ i : V, ∑ j : V,
        (x i * X i i * x j + x i * (X j j * x j) - 2 * (x i * (X i j * x j)))
    · simp only [dotProduct, Matrix.mulVec, resMatrix_apply,
        resDist_eq_shiftedLaplacianInv_entry hG, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change x i * ((X i i + X j j - 2 * X i j) * x j) = _; ring
    · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum]
      congr 1; congr 1 <;> rw [Finset.sum_comm]
  rw [h1, hx_sum, mul_zero, zero_mul, add_zero, zero_sub]
  have hpos : 0 < x ⬝ᵥ (X *ᵥ x) := by
    simpa [star_trivial] using (posDef_shiftedLaplacianInv G hG).dotProduct_mulVec_pos hx0
  linarith

/-- On any nontrivial connected graph, `resSpectralRadius G > 0`. -/
theorem resSpectralRadius_pos {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : 0 < resSpectralRadius G := by
  let ones : V → ℝ := fun _ ↦ 1
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hdot_pos : 0 < ones ⬝ᵥ (resMatrix G *ᵥ ones) := by
    rw [show ones ⬝ᵥ (resMatrix G *ᵥ ones) = ∑ i : V, resDegree G i by
      simp [ones, dotProduct, resDegree_eq_mulVec_one]]
    exact lt_of_lt_of_le (resDegree_pos hG v₀)
      (Finset.single_le_sum (fun i _ ↦ resDegree_nonneg G i) (Finset.mem_univ v₀))
  have hle := (isSymm_resMatrix G).dotProduct_mulVec_le_maxEigenvalue_mul ones
  rw [← resSpectralRadius_eq_maxEigenvalue] at hle
  have hones_pos : 0 < ones ⬝ᵥ ones := by
    simp [ones, dotProduct, Nat.cast_pos.mpr Fintype.card_pos]
  nlinarith

/-- The largest resistance eigenvalue `ρ₁ = resEigenvalues G 0` is strictly positive. -/
theorem resEigenvalues_zero_pos {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    0 < resEigenvalues G ⟨0, Fintype.card_pos⟩ := by
  rw [← resSpectralRadius_eq_resEigenvalues_zero]; exact resSpectralRadius_pos hG

/-- **R(G) spectral inertia (`resreg.tex:368`)**: every non-leading resistance eigenvalue
`resEigenvalues G k` (`k ≠ 0`) of a connected graph on `≥ 2` vertices is strictly negative. -/
theorem resEigenvalues_neg_of_ne_zero {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {k : Fin (Fintype.card V)}
    (hk : k ≠ ⟨0, Fintype.card_pos⟩) : resEigenvalues G k < 0 := by
  set hH := isHermitian_resMatrix G
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  set k0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  set v0 := e k0; set v1 := e k
  set u0 : V → ℝ := ⇑(hH.eigenvectorBasis v0); set u1 : V → ℝ := ⇑(hH.eigenvectorBasis v1)
  have hu0_eig : resMatrix G *ᵥ u0 = resEigenvalues G k0 • u0 :=
    resMatrix_mulVec_eigenvector G k0
  have hu1_eig : resMatrix G *ᵥ u1 = resEigenvalues G k • u1 :=
    resMatrix_mulVec_eigenvector G k
  have hu00 : u0 ⬝ᵥ u0 = 1 := eigenvectorBasis_sq_sum hH v0
  have hu11 : u1 ⬝ᵥ u1 = 1 := eigenvectorBasis_sq_sum hH v1
  have hu01 : u0 ⬝ᵥ u1 = 0 := eigenvectorBasis_dotProduct_zero hH (fun h ↦ hk (e.injective h).symm)
  have hu10 : u1 ⬝ᵥ u0 = 0 := dotProduct_comm u1 u0 ▸ hu01
  let s0 := ∑ i : V, u0 i; let s1 := ∑ i : V, u1 i
  have hs0_ne : s0 ≠ 0 := fun hs0 ↦ by
    have hneg := dotProduct_resMatrix_mulVec_neg_of_sum_eq_zero hG hs0 fun h ↦ by
      rw [h, dotProduct_zero] at hu00; exact zero_ne_one hu00
    rw [hu0_eig, dotProduct_smul, smul_eq_mul, hu00, mul_one] at hneg
    exact absurd hneg (not_lt.mpr (resEigenvalues_zero_pos hG).le)
  by_contra hnonneg; push Not at hnonneg
  let x : V → ℝ := s1 • u0 - s0 • u1
  have hx_sum : ∑ i : V, x i = 0 := by
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]; change s1 * s0 - s0 * s1 = 0; ring
  have hx_dot : x ⬝ᵥ x = s1 ^ 2 + s0 ^ 2 := by
    simp only [x, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu00, hu11, hu01, hu10]; ring
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    rw [hx0, dotProduct_zero] at hx_dot; nlinarith [sq_pos_of_ne_zero hs0_ne, sq_nonneg s1]
  have hneg := dotProduct_resMatrix_mulVec_neg_of_sum_eq_zero hG hx_sum hx_ne
  have hquad : x ⬝ᵥ (resMatrix G *ᵥ x) =
      s1 ^ 2 * resEigenvalues G k0 + s0 ^ 2 * resEigenvalues G k := by
    simp only [x, Matrix.mulVec_sub, Matrix.mulVec_smul, hu0_eig, hu1_eig, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hu00, hu11, hu01, hu10]; ring
  rw [hquad] at hneg; nlinarith [sq_nonneg s1, sq_nonneg s0, (resEigenvalues_zero_pos hG).le]

/-- On any nontrivial connected graph, the resistance matrix `resMatrix G` is invertible. -/
theorem isUnit_resMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) : IsUnit (resMatrix G) := by
  rw [Matrix.isUnit_iff_isUnit_det]; refine IsUnit.mk0 _ ?_
  rw [(isHermitian_resMatrix G).det_eq_prod_eigenvalues, Finset.prod_ne_zero_iff]
  intro v _; rw [resMatrix_eigenvalues_eq G v]
  by_cases hv : (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm v =
      ⟨0, Fintype.card_pos⟩
  · rw [hv]; exact (resEigenvalues_zero_pos hG).ne'
  · exact (resEigenvalues_neg_of_ne_zero hG hv).ne

/-- Every connected pseudo `k`-resistance regular graph is `k`-resistance regular. -/
theorem IsPseudoResRegularOf.isResRegularOf {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℝ} (hk : IsPseudoResRegularOf G k) :
    IsResRegularOf G k := by
  classical
  have hR_deg : resMatrix G *ᵥ resDegree G = k • resDegree G := by
    ext i; rw [← secondResDegree_eq_mulVec, Pi.smul_apply, smul_eq_mul]
    have h := (isPseudoResRegularOf_iff G k).mp hk i
    rwa [avgResDegree_def, div_eq_iff (resDegree_pos hG i).ne'] at h
  have hzero : resMatrix G *ᵥ (resDegree G - k • (fun _ : V ↦ (1 : ℝ))) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hR_deg]; ext i; simp [resDegree_eq_mulVec_one]
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_resMatrix hG)
  have hinj : resDegree G - k • (fun _ : V ↦ (1 : ℝ)) = 0 := by
    have h := congrArg (fun v ↦ (resMatrix G)⁻¹ *ᵥ v) hzero
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
  rw [isResRegularOf_iff]; intro i; simpa using congrFun (sub_eq_zero.mp hinj) i

/-- Every connected pseudo resistance regular graph is resistance regular. -/
theorem IsPseudoResRegular.isResRegular {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (hk : IsPseudoResRegular G) : IsResRegular G :=
  let ⟨k, hk⟩ := (isPseudoResRegular_def G).mp hk
  (isResRegular_def G).mpr ⟨k, hk.isResRegularOf hG⟩

/-- **Proposition `kf` (`resreg.tex:205-208`, inequality)**: for any finite simple graph `G` on
`n ≥ 2` vertices, `2 * Kf(G) / n ≤ ρ₁(G)`. -/
theorem two_mul_kirchhoffIndex_div_card_le_resSpectralRadius {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} :
    2 * kirchhoffIndex G / (Fintype.card V : ℝ) ≤ resSpectralRadius G := by
  let ones : V → ℝ := fun _ ↦ 1
  have hle := (isSymm_resMatrix G).dotProduct_mulVec_le_maxEigenvalue_mul ones
  rw [← resSpectralRadius_eq_maxEigenvalue,
    show ones ⬝ᵥ (resMatrix G *ᵥ ones) = 2 * kirchhoffIndex G by
      rw [kirchhoffIndex_eq_half_sum_resDegree]; simp [ones, dotProduct, resDegree_eq_mulVec_one],
    show ones ⬝ᵥ ones = (Fintype.card V : ℝ) by simp [ones, dotProduct]] at hle
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hle

/-- **Proposition `kf` (`resreg.tex:205-208`, equality characterization)**: for any finite simple
graph `G` on `n ≥ 2` vertices, `2 * Kf(G) / n = ρ₁(G)` iff `G` is resistance regular. -/
theorem two_mul_kirchhoffIndex_div_card_eq_resSpectralRadius_iff {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} :
    2 * kirchhoffIndex G / (Fintype.card V : ℝ) = resSpectralRadius G ↔ IsResRegular G := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro heq; let ones : V → ℝ := fun _ ↦ 1
    have hdot : ones ⬝ᵥ (resMatrix G *ᵥ ones) =
        (isSymm_resMatrix G).maxEigenvalue * (ones ⬝ᵥ ones) := by
      rw [show ones ⬝ᵥ ones = (Fintype.card V : ℝ) by simp [ones, dotProduct],
        show ones ⬝ᵥ (resMatrix G *ᵥ ones) = 2 * kirchhoffIndex G by
          rw [kirchhoffIndex_eq_half_sum_resDegree]
          simp [ones, dotProduct, resDegree_eq_mulVec_one],
        ← resSpectralRadius_eq_maxEigenvalue, ← heq, div_mul_cancel₀ _ hn_pos.ne']
    have hmul := (isSymm_resMatrix G).mulVec_eq_maxEigenvalue_smul_of_dotProduct hdot
    rw [← resSpectralRadius_eq_maxEigenvalue] at hmul
    exact (isResRegular_def G).mpr
      ⟨resSpectralRadius G, (isResRegularOf_iff_mulVec_one G _).mpr hmul⟩
  · intro hrr; rcases (isResRegular_def G).mp hrr with ⟨k, hk⟩
    rw [hk.resSpectralRadius_eq, hk.kirchhoffIndex_eq]; field_simp [hn_pos.ne']

/-- For connected `G` on `n ≥ 3` vertices, every non-leading `R`-eigenvalue satisfies
`|ρ_k(G)| < ρ₁(G)`. -/
theorem abs_resEigenvalues_lt_resSpectralRadius_of_three_le {V : Type*} [Fintype V]
    [DecidableEq V] (hn3 : 3 ≤ Fintype.card V) {G : SimpleGraph V} (hG : G.Connected)
    {k : Fin (Fintype.card V)} (hk : k ≠ ⟨0, Nat.lt_of_lt_of_le (by omega) hn3⟩) :
    |resEigenvalues G k| < resSpectralRadius G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine lt_of_le_of_ne (abs_resEigenvalues_le_resSpectralRadius G k) fun heq ↦ ?_
  have hρ_pos := resSpectralRadius_pos hG
  have hval : resEigenvalues G k = -resSpectralRadius G := by
    rw [abs_of_neg (resEigenvalues_neg_of_ne_zero hG hk)] at heq; linarith
  let hH := isHermitian_resMatrix G
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let w : V → ℝ := ⇑(hH.eigenvectorBasis (e k))
  have hw_eig : resMatrix G *ᵥ w = (-resSpectralRadius G) • w :=
    hval ▸ resMatrix_mulVec_eigenvector G k
  have hw_ne : w ≠ 0 := fun h0 ↦ hH.eigenvectorBasis.orthonormal.ne_zero (e k)
    (PiLp.ext fun i ↦ by simpa [w] using congrFun h0 i)
  have hirr := isIrreducible_resMatrix hG
  obtain ⟨r, -, v, hv_pos, hRv⟩ := hirr.exists_mulVec_eq_smul
  obtain rfl : r = resSpectralRadius G := (resSpectralRadius_eq_of_mulVec_eq_smul hv_pos hRv).symm
  let aw : V → ℝ := fun i ↦ |w i|
  have hle_aw : resSpectralRadius G • aw ≤ resMatrix G *ᵥ aw := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, aw, Matrix.mulVec, dotProduct]
    calc resSpectralRadius G * |w i|
        = |(-resSpectralRadius G) * w i| := by rw [abs_mul, abs_neg, abs_of_pos hρ_pos]
      _ = |(resMatrix G *ᵥ w) i| := by rw [hw_eig, Pi.smul_apply, smul_eq_mul]
      _ ≤ ∑ j : V, |resMatrix G i j * w j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : V, resMatrix G i j * |w j| := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (resMatrix_nonneg G i j)]
  have hRaw := hirr.mulVec_eq_smul_of_smul_le_mulVec hv_pos hRv hle_aw
  have haw_pos : ∀ i : V, 0 < |w i| := hirr.pos_of_mulVec_eq_smul (fun i ↦ abs_nonneg (w i))
    (fun h0 ↦ hw_ne (funext fun i ↦ abs_eq_zero.mp (congrFun h0 i))) hRaw
  have hsame : ∀ b c : V, 0 < w b * w c := fun b c ↦ by
    by_cases hbc : b = c
    · subst hbc; exact mul_self_pos.mpr (abs_pos.mp (haw_pos b))
    · obtain ⟨a, ha⟩ : (Finset.univ \ {b, c} : Finset V).Nonempty := Finset.sdiff_nonempty.mpr
        fun h ↦ by have := (Finset.card_le_card h).trans Finset.card_le_two; simp at this; omega
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at ha
      have heq_a : |∑ j : V, resMatrix G a j * w j| = ∑ j : V, resMatrix G a j * |w j| := by
        have h1 := congrFun hRaw a; have h2 := congrFun hw_eig a
        rw [Pi.smul_apply, smul_eq_mul] at h1 h2
        rw [show ∑ j : V, resMatrix G a j * w j = (-resSpectralRadius G) * w a from h2,
          abs_mul, abs_neg, abs_of_pos hρ_pos]; exact h1.symm
      by_contra hopp; push Not at hopp
      have hRab := resMatrix_pos_of_ne hG ha.1; have hRac := resMatrix_pos_of_ne hG ha.2
      have h0 : w b * w c < 0 :=
        lt_of_le_of_ne hopp (mul_ne_zero (abs_pos.mp (haw_pos b)) (abs_pos.mp (haw_pos c)))
      have hbc_lt : |resMatrix G a b * w b + resMatrix G a c * w c| <
          resMatrix G a b * |w b| + resMatrix G a c * |w c| := by
        rcases lt_or_gt_of_ne (abs_pos.mp (haw_pos b)) with hb | hb <;>
          rcases lt_or_gt_of_ne (abs_pos.mp (haw_pos c)) with hc | hc <;> try nlinarith
        · rw [abs_of_neg hb, abs_of_pos hc]; exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
        · rw [abs_of_pos hb, abs_of_neg hc]; exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
      let S := (Finset.univ.erase c).erase b
      have hsplit : ∀ f : V → ℝ, ∑ j : V, f j = f b + f c + ∑ j ∈ S, f j := fun f ↦ by
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ c),
          ← Finset.add_sum_erase (Finset.univ.erase c) f
            (Finset.mem_erase.mpr ⟨hbc, Finset.mem_univ b⟩)]; ring
      have hS := (Finset.abs_sum_le_sum_abs (fun j ↦ resMatrix G a j * w j) S).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (resMatrix_nonneg G a j)])
      have hstrict : |∑ j : V, resMatrix G a j * w j| < ∑ j : V, resMatrix G a j * |w j| := by
        rw [hsplit (fun j ↦ resMatrix G a j * w j), hsplit (fun j ↦ resMatrix G a j * |w j|)]
        linarith [abs_add_le (resMatrix G a b * w b + resMatrix G a c * w c)
          (∑ j ∈ S, resMatrix G a j * w j)]
      linarith
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  rcases lt_or_gt_of_ne (abs_pos.mp (haw_pos v₀)) with hlt | hgt
  · have hw_neg : ∀ i, w i < 0 := fun i ↦ by nlinarith [hsame v₀ i]
    rw [show aw = -w from funext fun i ↦ abs_of_neg (hw_neg i), Matrix.mulVec_neg, smul_neg,
      neg_inj] at hRaw
    have h2 := congrFun (hRaw.symm.trans hw_eig) v₀
    simp only [Pi.smul_apply, smul_eq_mul] at h2; nlinarith [neg_pos.mpr (hw_neg v₀)]
  · have hw_pos : ∀ i, 0 < w i := fun i ↦ by nlinarith [hsame v₀ i]
    rw [show aw = w from funext fun i ↦ abs_of_pos (hw_pos i)] at hRaw
    have h2 := congrFun (hRaw.symm.trans hw_eig) v₀
    simp only [Pi.smul_apply, smul_eq_mul] at h2; nlinarith [hw_pos v₀]

private lemma sum_sq_resDegree_and_ones {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    let hH := isHermitian_resMatrix G; let q := hH.eigenvectorBasis
    let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    (∑ v : V, (q.repr ones v) ^ 2 = (Fintype.card V : ℝ)) ∧
      (∑ v : V, hH.eigenvalues v ^ 2 * (q.repr ones v) ^ 2 = ∑ i : V, (resDegree G i) ^ 2) := by
  intro hH q ones
  classical
  let Rones := Matrix.toEuclideanLin (resMatrix G) ones
  have hrepr : ∀ v : V, q.repr Rones v = hH.eigenvalues v * q.repr ones v := fun v ↦ by
    simp only [q.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hmul : Rones.ofLp ⬝ᵥ (q v).ofLp = ones.ofLp ⬝ᵥ (resMatrix G *ᵥ (q v).ofLp) := by
      change (resMatrix G *ᵥ ones.ofLp) ⬝ᵥ (q v).ofLp = ones.ofLp ⬝ᵥ (resMatrix G *ᵥ (q v).ofLp)
      conv_rhs => rw [Matrix.dotProduct_mulVec, ← (isSymm_resMatrix G).eq, Matrix.vecMul_transpose]
    change Rones.ofLp ⬝ᵥ (q v).ofLp = hH.eigenvalues v * (ones.ofLp ⬝ᵥ (q v).ofLp)
    rw [hmul, hH.mulVec_eigenvectorBasis v, dotProduct_smul, smul_eq_mul]
  constructor
  · have hnorm : ‖ones‖ ^ 2 = (Fintype.card V : ℝ) := by rw [EuclideanSpace.norm_sq_eq]; simp [ones]
    rw [← hnorm, ← LinearIsometryEquiv.norm_map q.repr ones, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  · have hnorm : ‖Rones‖ ^ 2 = ∑ i : V, (resDegree G i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show Rones i = resDegree G i by
        simp [Rones, Matrix.toLpLin_apply, ones, resDegree_eq_mulVec_one], Real.norm_eq_abs, sq_abs]
    rw [← hnorm, ← LinearIsometryEquiv.norm_map q.repr Rones, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, hrepr, mul_pow]

/-- **Theorem `twobds` (`resreg.tex:209-213`, lower bound)**: for connected `G` on `n ≥ 2`
vertices, `√((∑ i, R_i^2) / n) ≤ ρ₁(G)`. -/
theorem sqrt_mean_sq_resDegree_le_resSpectralRadius {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    Real.sqrt ((∑ i : V, (resDegree G i) ^ 2) / (Fintype.card V : ℝ)) ≤ resSpectralRadius G := by
  classical
  obtain ⟨h1, h2⟩ := sum_sq_resDegree_and_ones G
  have hsq : ∑ i : V, (resDegree G i) ^ 2 ≤ resSpectralRadius G ^ 2 * Fintype.card V := by
    rw [← h2, ← h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have habs : |(isHermitian_resMatrix G).eigenvalues v| ≤ resSpectralRadius G :=
      resSpectralRadius_def G ▸ (isSymm_resMatrix G).abs_eigenvalue_le_realSpectralRadius v
    rw [← sq_abs, ← sq_abs (resSpectralRadius G)]
    exact pow_le_pow_left₀ (abs_nonneg _) (habs.trans (le_abs_self _)) 2
  exact Real.sqrt_le_iff.mpr ⟨(resSpectralRadius_pos hG).le,
    (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hsq⟩

/-- **Theorem `twobds` (`resreg.tex:209-213`, lower bound equality)**:
`√((∑ i, R_i^2) / n) = ρ₁(G)` iff `G` is resistance regular. -/
theorem sqrt_mean_sq_resDegree_eq_resSpectralRadius_iff {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    Real.sqrt ((∑ i : V, (resDegree G i) ^ 2) / (Fintype.card V : ℝ)) = resSpectralRadius G ↔
      IsResRegular G := by
  classical
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro heq; by_cases hn2 : Fintype.card V = 2
    · rw [isResRegular_iff_all_eq]; intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · have hd : ∀ a b : V, a ≠ b → resDegree G a = resDist G a b := fun a b hab ↦ by
          have hp : ({a, b} : Finset V) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [Finset.card_pair hab, hn2])
          rw [resDegree_def, ← hp, Finset.sum_pair hab, resDist_self, zero_add]
        rw [hd i j hij, hd j i (Ne.symm hij), resDist_symm]
    · have hn3 : 3 ≤ Fintype.card V := by have := Fintype.one_lt_card (α := V); omega
      have hsq : ∑ i : V, (resDegree G i) ^ 2 = resSpectralRadius G ^ 2 * Fintype.card V := by
        have h1 := congrArg (· ^ 2) heq
        rw [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le)] at h1
        exact (div_eq_iff hn_pos.ne').mp h1
      obtain ⟨h1, h2⟩ := sum_sq_resDegree_and_ones G
      let hH := isHermitian_resMatrix G; let q := hH.eigenvectorBasis
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      let v0 := e ⟨0, Fintype.card_pos⟩
      let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      have hdiff0 : ∑ v : V, (resSpectralRadius G ^ 2 - hH.eigenvalues v ^ 2) *
          (q.repr ones v) ^ 2 = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [h1, h2, hsq, sub_self]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ by
        have habs : |hH.eigenvalues v| ≤ resSpectralRadius G :=
          resSpectralRadius_def G ▸ (isSymm_resMatrix G).abs_eigenvalue_le_realSpectralRadius v
        have hsqv : hH.eigenvalues v ^ 2 ≤ resSpectralRadius G ^ 2 := by
          rw [← sq_abs (hH.eigenvalues v), ← sq_abs (resSpectralRadius G)]
          exact pow_le_pow_left₀ (abs_nonneg _) (habs.trans (le_abs_self _)) 2
        exact mul_nonneg (sub_nonneg.mpr hsqv) (sq_nonneg _)).mp hdiff0
      have hcoeff0 : ∀ v : V, v ≠ v0 → q.repr ones v = 0 := fun v hv ↦ by
        have hne : e.symm v ≠ ⟨0, Nat.lt_of_lt_of_le (by omega) hn3⟩ := fun h ↦
          hv (e.symm.injective (h.trans (Equiv.symm_apply_apply e ⟨0, _⟩).symm))
        have hsq_lt : hH.eigenvalues v ^ 2 < resSpectralRadius G ^ 2 := by
          rw [resMatrix_eigenvalues_eq, ← sq_abs (resEigenvalues G (e.symm v)),
            ← sq_abs (resSpectralRadius G), abs_of_pos (resSpectralRadius_pos hG)]
          exact pow_lt_pow_left₀ (abs_resEigenvalues_lt_resSpectralRadius_of_three_le hn3 hG hne)
            (abs_nonneg _) (by omega)
        rcases mul_eq_zero.mp (hterm0 v (Finset.mem_univ v)) with h | h
        · linarith
        · exact eq_zero_of_pow_eq_zero h
      have hones_eq : ones = q.repr ones v0 • q v0 := by
        calc ones = ∑ v : V, q.repr ones v • q v := (q.sum_repr ones).symm
          _ = q.repr ones v0 • q v0 := Finset.sum_eq_single v0
              (fun v _ hv ↦ by simp [hcoeff0 v hv]) (fun h ↦ absurd (Finset.mem_univ v0) h)
      have hv0_eig : resMatrix G *ᵥ ⇑(q v0) = resSpectralRadius G • ⇑(q v0) := by
        rw [resSpectralRadius_eq_resEigenvalues_zero]
        exact resMatrix_mulVec_eigenvector G ⟨0, Fintype.card_pos⟩
      have hmul : resMatrix G *ᵥ (fun _ : V ↦ (1 : ℝ)) =
          resSpectralRadius G • (fun _ : V ↦ (1 : ℝ)) := by
        have h1' : (fun _ : V ↦ (1 : ℝ)) = q.repr ones v0 • ⇑(q v0) := congrArg WithLp.ofLp hones_eq
        rw [h1', Matrix.mulVec_smul, hv0_eig, smul_comm]
      exact (isResRegular_def G).mpr
        ⟨resSpectralRadius G, (isResRegularOf_iff_mulVec_one G _).mpr hmul⟩
  · intro hrr; rcases (isResRegular_def G).mp hrr with ⟨k, hk⟩
    have hρ := hk.resSpectralRadius_eq; simp_rw [(isResRegularOf_iff G k).mp hk _]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn_pos.ne',
      Real.sqrt_sq (hρ ▸ (resSpectralRadius_pos hG).le), hρ]

private lemma exists_max_res_ratio_diff {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    ∃ (v : V → ℝ) (i0 : V), (∀ i, 0 < v i) ∧
      resMatrix G *ᵥ v = resSpectralRadius G • v ∧
      (∀ j, v j / resDegree G j ≤ v i0 / resDegree G i0) ∧
      ∑ j : V, (resDist G i0 j * resDegree G j) *
          (v i0 / resDegree G i0 - v j / resDegree G j) =
        (avgResDegree G i0 - resSpectralRadius G) * v i0 := by
  obtain ⟨r, -, v, hv_pos, hRv⟩ := (isIrreducible_resMatrix hG).exists_mulVec_eq_smul
  obtain rfl : r = resSpectralRadius G := (resSpectralRadius_eq_of_mulVec_eq_smul hv_pos hRv).symm
  let y : V → ℝ := fun i ↦ v i / resDegree G i
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  refine ⟨v, i0, hv_pos, hRv, fun j ↦ hi0 j (Finset.mem_univ j), ?_⟩
  have h1 : ∑ j : V, (resDist G i0 j * resDegree G j) * y j = resSpectralRadius G * v i0 := by
    have hrow := congrFun hRv i0
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, resMatrix_apply] at hrow
    calc ∑ j : V, (resDist G i0 j * resDegree G j) * y j
        = ∑ j : V, resDist G i0 j * v j := Finset.sum_congr rfl fun j _ ↦ by
          dsimp [y]; rw [mul_assoc, mul_div_cancel₀ _ (resDegree_pos hG j).ne']
      _ = resSpectralRadius G * v i0 := hrow
  have h2 : ∑ j : V, (resDist G i0 j * resDegree G j) * y i0 = avgResDegree G i0 * v i0 := by
    rw [← Finset.sum_mul, ← secondResDegree_def]; dsimp [y]; rw [avgResDegree_def]; ring
  simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [h2, h1]; ring

/-- **Theorem `twobds` (`resreg.tex:209-213`, upper bound)**: for connected `G` on `n ≥ 2`
vertices, `ρ₁(G) ≤ max_i ∑_j r_{ij} R_j / R_i`. -/
theorem resSpectralRadius_le_sup'_avgResDegree {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    resSpectralRadius G ≤ Finset.univ.sup' Finset.univ_nonempty (avgResDegree G) := by
  obtain ⟨v, i0, hv_pos, -, hi0, hdiff⟩ := exists_max_res_ratio_diff hG
  have hnn : 0 ≤ (avgResDegree G i0 - resSpectralRadius G) * v i0 := by
    rw [← hdiff]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg (resDist_nonneg G i0 j) (resDegree_nonneg G j)) (sub_nonneg.mpr (hi0 j))
  have hle : resSpectralRadius G ≤ avgResDegree G i0 := by nlinarith [hv_pos i0]
  exact hle.trans (Finset.le_sup' (avgResDegree G) (Finset.mem_univ i0))

/-- **Theorem `twobds` (`resreg.tex:209-213`, upper bound equality)**:
`ρ₁(G) = max_i ∑_j r_{ij} R_j / R_i` iff `G` is resistance regular. -/
theorem resSpectralRadius_eq_sup'_avgResDegree_iff {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    resSpectralRadius G = Finset.univ.sup' Finset.univ_nonempty (avgResDegree G) ↔
      IsResRegular G := by
  constructor
  · intro heq
    obtain ⟨v, i0, hv_pos, hRv, hi0, hdiff⟩ := exists_max_res_ratio_diff hG
    have havg_le : avgResDegree G i0 ≤ resSpectralRadius G :=
      heq ▸ Finset.le_sup' (avgResDegree G) (Finset.mem_univ i0)
    have hsum0 : ∑ j : V, (resDist G i0 j * resDegree G j) *
        (v i0 / resDegree G i0 - v j / resDegree G j) = 0 := by
      have h1 : 0 ≤ (avgResDegree G i0 - resSpectralRadius G) * v i0 := by
        rw [← hdiff]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
          (mul_nonneg (resDist_nonneg G i0 j) (resDegree_nonneg G j)) (sub_nonneg.mpr (hi0 j))
      have h2 : (avgResDegree G i0 - resSpectralRadius G) * v i0 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr havg_le) (hv_pos i0).le
      rw [hdiff]; linarith
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg (resDist_nonneg G i0 j) (resDegree_nonneg G j))
      (sub_nonneg.mpr (hi0 j))).mp hsum0
    have hy_eq : ∀ j : V, v j / resDegree G j = v i0 / resDegree G i0 := fun j ↦ by
      by_cases hij : i0 = j
      · subst hij; rfl
      · have hpos := mul_pos (resDist_pos_of_ne hG hij) (resDegree_pos hG j)
        linarith [(mul_eq_zero.mp (hterm0 j (Finset.mem_univ j))).resolve_left hpos.ne']
    have hv_eq : v = (v i0 / resDegree G i0) • resDegree G := by
      ext j; rw [Pi.smul_apply, smul_eq_mul, ← hy_eq j, div_mul_cancel₀ _ (resDegree_pos hG j).ne']
    have hR_deg : resMatrix G *ᵥ resDegree G = resSpectralRadius G • resDegree G := by
      rw [hv_eq, Matrix.mulVec_smul, smul_comm] at hRv
      exact smul_right_injective (V → ℝ) (div_pos (hv_pos i0) (resDegree_pos hG i0)).ne' hRv
    have hpseudo : IsPseudoResRegularOf G (resSpectralRadius G) :=
      (isPseudoResRegularOf_iff G _).mpr fun j ↦ by
        rw [avgResDegree_def, secondResDegree_eq_mulVec, hR_deg, Pi.smul_apply, smul_eq_mul,
          mul_div_cancel_right₀ _ (resDegree_pos hG j).ne']
    exact (isResRegular_def G).mpr ⟨resSpectralRadius G, hpseudo.isResRegularOf hG⟩
  · intro hrr; rcases (isResRegular_def G).mp hrr with ⟨k, hk⟩
    have hp := (isPseudoResRegularOf_iff G k).mp (hk.isPseudoResRegularOf hG)
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hsup : Finset.univ.sup' Finset.univ_nonempty (avgResDegree G) = k := le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ (hp i).le)
      ((hp v₀).symm.trans_le (Finset.le_sup' (avgResDegree G) (Finset.mem_univ v₀)))
    rw [hk.resSpectralRadius_eq, hsup]

/-- **Theorem `twobds` (`resreg.tex:209-213`)**: combined lower and upper bounds on
`resSpectralRadius G` with equality characterizations. -/
theorem resSpectralRadius_bounds {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (Real.sqrt ((∑ i : V, (resDegree G i) ^ 2) / (Fintype.card V : ℝ)) ≤ resSpectralRadius G ∧
        resSpectralRadius G ≤ Finset.univ.sup' Finset.univ_nonempty (avgResDegree G)) ∧
      ((Real.sqrt ((∑ i : V, (resDegree G i) ^ 2) / (Fintype.card V : ℝ)) =
          resSpectralRadius G ↔ IsResRegular G) ∧
        (resSpectralRadius G = Finset.univ.sup' Finset.univ_nonempty (avgResDegree G) ↔
          IsResRegular G)) :=
  ⟨⟨sqrt_mean_sq_resDegree_le_resSpectralRadius hG, resSpectralRadius_le_sup'_avgResDegree hG⟩,
    ⟨sqrt_mean_sq_resDegree_eq_resSpectralRadius_iff hG,
      resSpectralRadius_eq_sup'_avgResDegree_iff hG⟩⟩

end ResistanceInertiaAndBounds

section AllOnesPolynomial

/-- Evaluating a polynomial at a matrix `A` on a `k`-eigenvector `v` scales `v` by `Q.eval k`. -/
theorem aeval_mulVec_of_mulVec_eq_smul {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {v : V → ℝ} {k : ℝ} (hAv : A *ᵥ v = k • v) (Q : ℝ[X]) :
    Polynomial.aeval A Q *ᵥ v = (Q.eval k) • v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
      have hpow : ∀ m : ℕ, (A ^ m) *ᵥ v = (k ^ m) • v := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv,
            smul_smul, ← pow_succ]
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, hpow,
        smul_smul]

/-- Explicit Lagrange-type polynomial `Q(x) = (|V| / P(k)) * ∏_{μ ∈ roots \ {k}} (x - μ)`
mapping an irreducible real symmetric constant-row-sum matrix `M` to `allOnesMatrix V`. -/
noncomputable def lagrangeAllOnesPoly {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (k : ℝ) : ℝ[X] :=
  let P : ℝ[X] := ∏ μ ∈ M.charpoly.roots.toFinset.erase k, (Polynomial.X - Polynomial.C μ)
  Polynomial.C ((Fintype.card V : ℝ) / P.eval k) * P

theorem lagrangeAllOnesPoly_def {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (k : ℝ) :
    lagrangeAllOnesPoly M k =
      let P : ℝ[X] := ∏ μ ∈ M.charpoly.roots.toFinset.erase k, (Polynomial.X - Polynomial.C μ)
      Polynomial.C ((Fintype.card V : ℝ) / P.eval k) * P := by
  rfl

/-- **Theorem `irr` (explicit repair, `resreg.tex:214-217`)**: evaluating
`lagrangeAllOnesPoly M k` at an entrywise nonnegative irreducible real symmetric matrix with
constant row sum `k` yields `allOnesMatrix V`. -/
theorem aeval_lagrangeAllOnesPoly_eq_allOnes {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (hirr : M.IsIrreducible) {k : ℝ}
    (hsum : ∀ i : V, ∑ j : V, M i j = k) :
    Polynomial.aeval M (lagrangeAllOnesPoly M k) = allOnesMatrix V := by
  let P : ℝ[X] := ∏ μ ∈ M.charpoly.roots.toFinset.erase k, (Polynomial.X - Polynomial.C μ)
  have hP_eval : P.eval k ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]; rintro μ hμ heq
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at heq
    subst heq; exact Finset.notMem_erase _ _ hμ
  let Q := lagrangeAllOnesPoly M k
  have hQ_eval_k : Q.eval k = Fintype.card V := by
    simp [Q, lagrangeAllOnesPoly_def, P, div_mul_cancel₀ _ hP_eval]
  have hQ_eval_root : ∀ μ ∈ M.charpoly.roots.toFinset.erase k, Q.eval μ = 0 := fun μ hμ ↦ by
    have hP0 : P.eval μ = 0 := by rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hμ (by simp)
    simp [Q, lagrangeAllOnesPoly_def, P, hP0]
  let ones : V → ℝ := fun _ ↦ 1
  have hM_ones : M *ᵥ ones = k • ones := by ext i; simp [ones, Matrix.mulVec, dotProduct, hsum i]
  have hH := Matrix.isHermitian_iff_isSymm.mpr hM
  suffices hmul : ∀ x : V → ℝ, Polynomial.aeval M Q *ᵥ x = allOnesMatrix V *ᵥ x by
    ext i j; simpa [Matrix.mulVec_single_one] using congrFun (hmul (Pi.single j 1)) i
  intro x; let c := (∑ i : V, x i) / Fintype.card V; let y := x - c • ones
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hy_sum : ∑ i : V, y i = 0 := by
    simp [y, c, ones, Finset.sum_sub_distrib, mul_div_cancel₀ _ hn_ne]
  have hQ_y : Polynomial.aeval M Q *ᵥ y = 0 := by
    rw [← zero_smul ℝ y]; refine mulVec_eq_smul_of_eigenvectorBasis hH fun v ↦ ?_
    have hqv := hH.mulVec_eigenvectorBasis v
    by_cases heq : hH.eigenvalues v = k
    · left; obtain ⟨α, hα⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul (fun _ ↦ one_pos) hM_ones
        (heq ▸ hqv)
      rw [hα, dotProduct_smul, show y ⬝ᵥ ones = 0 by simpa [ones, dotProduct] using hy_sum,
        smul_zero]
    · right; have hmem : hH.eigenvalues v ∈ M.charpoly.roots.toFinset.erase k := by
        rw [Finset.mem_erase, Multiset.mem_toFinset, hH.roots_charpoly_eq_eigenvalues,
          Multiset.mem_map]; exact ⟨heq, v, Finset.mem_univ v, rfl⟩
      rw [aeval_mulVec_of_mulVec_eq_smul hqv Q, hQ_eval_root _ hmem, zero_smul]
  have hQ_ones : Polynomial.aeval M Q *ᵥ ones = allOnesMatrix V *ᵥ ones := by
    rw [aeval_mulVec_of_mulVec_eq_smul hM_ones Q, hQ_eval_k]
    ext i; simp [ones, Matrix.mulVec, dotProduct, allOnesMatrix_apply]
  have hJ_y : allOnesMatrix V *ᵥ y = 0 := by
    ext i; simp [Matrix.mulVec, dotProduct, allOnesMatrix_apply, hy_sum]
  rw [show x = c • ones + y by simp [y], Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hQ_ones, hQ_y, hJ_y]

/-- **Theorem `irr` (`resreg.tex:214-217`, repaired existence statement)**: every entrywise
nonnegative irreducible real symmetric matrix with constant row sum `k` admits a polynomial `Q`
with `Q(M) = J`. -/
theorem exists_poly_aeval_eq_allOnes_of_isIrreducible {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsSymm) (hirr : M.IsIrreducible) {k : ℝ}
    (hsum : ∀ i : V, ∑ j : V, M i j = k) :
    ∃ Q : ℝ[X], Polynomial.aeval M Q = allOnesMatrix V :=
  ⟨lagrangeAllOnesPoly M k, aeval_lagrangeAllOnesPoly_eq_allOnes hM hirr hsum⟩

/-- **Counterexample to the literal nonnegativity-free reading of Theorem `irr`
(`resreg.tex:215-216`)**: the signed real symmetric `3 × 3` matrix with all entries nonzero and
constant row sum `1` has no polynomial `Q` with `Q(M) = J`. -/
theorem not_exists_poly_aeval_eq_allOnes_signed_symmetric :
    let M : Matrix (Fin 3) (Fin 3) ℝ := ![![2, 1, -2], ![1, 2, -2], ![-2, -2, 5]]
    M.IsSymm ∧ (∀ i j : Fin 3, M i j ≠ 0) ∧ (∀ i : Fin 3, ∑ j : Fin 3, M i j = 1) ∧
      ¬ ∃ Q : ℝ[X], Polynomial.aeval M Q = allOnesMatrix (Fin 3) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![![2, 1, -2], ![1, 2, -2], ![-2, -2, 5]]
  change M.IsSymm ∧ (∀ i j : Fin 3, M i j ≠ 0) ∧ (∀ i : Fin 3, ∑ j : Fin 3, M i j = 1) ∧
    ¬ ∃ Q : ℝ[X], Polynomial.aeval M Q = allOnesMatrix (Fin 3)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> norm_num [M]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [M]
  · intro i; fin_cases i <;> norm_num [M, Fin.sum_univ_three]
  · rintro ⟨Q, hQ⟩
    let v1 : Fin 3 → ℝ := ![1, 1, 1]; let v2 : Fin 3 → ℝ := ![1, -1, 0]
    have hv1 : M *ᵥ v1 = (1 : ℝ) • v1 := by
      ext i; fin_cases i <;> norm_num [M, v1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hv2 : M *ᵥ v2 = (1 : ℝ) • v2 := by
      ext i; fin_cases i <;> norm_num [M, v2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h1 := congrFun (congrArg (· *ᵥ v1) hQ) 0; have h2 := congrFun (congrArg (· *ᵥ v2) hQ) 0
    rw [aeval_mulVec_of_mulVec_eq_smul hv1 Q] at h1
    rw [aeval_mulVec_of_mulVec_eq_smul hv2 Q] at h2
    simp only [Pi.smul_apply, smul_eq_mul, v1, v2, Matrix.mulVec, dotProduct, allOnesMatrix_apply,
      Fin.sum_univ_three] at h1 h2
    norm_num at h1 h2; linarith

end AllOnesPolynomial

end Papers.arxiv_2405_18177
