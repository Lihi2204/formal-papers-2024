module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salah Eddargani, Carla Manni, Hendrik
   Speleers, "Quadrature rules for splines of high smoothness on uniformly refined triangles",
   arXiv:2412.06678, https://arxiv.org/abs/2412.06678, DOI: https://doi.org/10.1090/mcom/4058.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06678.Splits

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Median Syzygy Grading and Clough--Tocher Spline Space Dimension Formulas

This module proves the interior-vertex smoothing-cofactor syzygy grading and the Clough--Tocher
spline dimension formulas on $\Delta_{\mathrm{CT}}$ from Section 3 of Eddargani, Manni, and
Speleers (`arXiv:2412.06678`) directly from first
principles under standard Lean axioms:

1. **Univariate 3-term cofactor operator and exact kernel rank**:
   for each homogeneous degree $m$, the map
   $(c^{(0)}, c^{(1)}, c^{(2)}) \mapsto g_{c^{(0)}} X^{\rho+1} + g_{c^{(1)}} +
   g_{c^{(2)}} (X + 1)^{\rho+1}$ is injective when $2 m < \rho$ and surjective when $2 m \ge \rho$,
   giving exact kernel dimension $2(m + 1) - (\rho + 1)$.
2. **Homogeneous bivariate syzygy decomposition on the three medians of `T`**:
   via `medianAlgEquiv T` and homogeneous degree grading, the 3-median syzygy submodule
   `medianSyzygy T ρ M` has exact dimension $\sum_{m=0}^{M} \max(2(m + 1) - \rho - 1, 0)$.
3. **Clough--Tocher spline dimension (`finrank_ctSplineSpace`)**:
   `ctSplineSpace T ρ d` ($0 \le \rho < d$) is linearly isomorphic to
   `restrictTotalDegree (Fin 2) ℝ d × medianSyzygy T ρ (d - ρ - 1)`, yielding
   $$\dim \mathbb{S}^\rho_d(\Delta_{\mathrm{CT}}) =
     \binom{\rho+2}{2} + 3\binom{d-\rho+1}{2} + \sum_{j=1}^{d-\rho} \max(\rho + 1 - 2j, 0),$$
   polynomial collapse $\mathbb{S}^{2r}_{3r}(\Delta_{\mathrm{CT}}) = \mathbb{P}_{3r}(T)$, and
   $\dim \mathbb{S}^{2r-1}_{3r}(\Delta_{\mathrm{CT}}) = \dim \mathbb{P}_{3r}(T) + 2$.

## Main declarations

- `Papers.arxiv_2412_06678.medianSyzygy`, `Papers.arxiv_2412_06678.finrank_medianSyzygy`,
  `Papers.arxiv_2412_06678.piecePolyMap`.
- `Papers.arxiv_2412_06678.ctSplineEquiv`, `Papers.arxiv_2412_06678.finrank_ctSplineSpace`,
  `Papers.arxiv_2412_06678.finrank_ctSplineSpace_int`,
  `Papers.arxiv_2412_06678.ctSplineSpace_eq_polyOnTriangle`,
  `Papers.arxiv_2412_06678.finrank_ctSplineSpace_maxSmooth`,
  `Papers.arxiv_2412_06678.finrank_ctSplineSpace_examples`.

## Source correspondence

- `EMS_MCOM_final.tex`, Proposition 3.1 (`\label{eq:CT-dim-full}`,
  lines 483--491) and `\label{eq:CT-dim}` plus examples $r = 1, 2, 3$ (lines 494--503).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06678

open Finset Set
open scoped Polynomial

/-! ### 1. Univariate 3-Term Cofactor Operator and Exact Kernel Dimension -/

section UnivariateSyzygy

private noncomputable def vecToPoly (n : ℕ) (c : Fin n → ℝ) : ℝ[X] :=
  ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.val

private lemma coeff_vecToPoly {n : ℕ} (c : Fin n → ℝ) (k : ℕ) :
    (vecToPoly n c).coeff k = if hk : k < n then c ⟨k, hk⟩ else 0 := by
  dsimp only [vecToPoly]
  change Polynomial.lcoeff ℝ k (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.val) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero]
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]; intro hjk; exact absurd (Fin.ext hjk.symm) hj
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right_iff]; intro hjk; exact absurd (hjk ▸ j.2) hk

private lemma vecToPoly_eq_zero_iff {n : ℕ} {c : Fin n → ℝ} :
    vecToPoly n c = 0 ↔ c = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [vecToPoly, h]⟩
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff i.val) h
  simpa [coeff_vecToPoly, i.2] using hc

private lemma natDegree_vecToPoly_le {m : ℕ} (c : Fin (m + 1) → ℝ) :
    (vecToPoly (m + 1) c).natDegree ≤ m := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
  have hNm : ¬ N < m + 1 := by omega
  rw [coeff_vecToPoly]
  simp only [hNm, ↓reduceDIte]

private noncomputable def uniSyzygyMap (ρ m : ℕ) :
    ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →ₗ[ℝ]
      (Fin (m + ρ + 2) → ℝ) where
  toFun v s :=
    (vecToPoly (m + 1) v.1 * Polynomial.X ^ (ρ + 1) +
      vecToPoly (m + 1) v.2.1 +
      vecToPoly (m + 1) v.2.2 * (Polynomial.X + 1) ^ (ρ + 1)).coeff s.val
  map_add' u v := by
    ext s
    have hlin : ∀ n (a b : Fin n → ℝ), vecToPoly n (a + b) = vecToPoly n a + vecToPoly n b := by
      intro n a b; simp [vecToPoly, map_add, add_mul, Finset.sum_add_distrib]
    simp only [Prod.fst_add, Prod.snd_add, hlin, add_mul, Pi.add_apply]
    rw [← Polynomial.coeff_add]
    refine congrArg (fun p : ℝ[X] ↦ p.coeff s.val) ?_
    ring
  map_smul' r v := by
    ext s
    have hsm : ∀ n (a : Fin n → ℝ), vecToPoly n (r • a) = Polynomial.C r * vecToPoly n a := by
      intro n a
      simp only [vecToPoly, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
    simp only [Prod.smul_fst, Prod.smul_snd, hsm, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    have hpoly : Polynomial.C r * vecToPoly (m + 1) v.1 * Polynomial.X ^ (ρ + 1) +
        Polynomial.C r * vecToPoly (m + 1) v.2.1 +
        Polynomial.C r * vecToPoly (m + 1) v.2.2 * (Polynomial.X + 1) ^ (ρ + 1) =
        Polynomial.C r * (vecToPoly (m + 1) v.1 * Polynomial.X ^ (ρ + 1) +
          vecToPoly (m + 1) v.2.1 +
          vecToPoly (m + 1) v.2.2 * (Polynomial.X + 1) ^ (ρ + 1)) := by ring
    rw [hpoly, Polynomial.coeff_C_mul]

private lemma poly_eq_zero_of_uniSyzygyMap_eq_zero {ρ m : ℕ}
    {v : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}
    (hv : uniSyzygyMap ρ m v = 0) :
    vecToPoly (m + 1) v.1 * Polynomial.X ^ (ρ + 1) +
      vecToPoly (m + 1) v.2.1 +
      vecToPoly (m + 1) v.2.2 * (Polynomial.X + 1) ^ (ρ + 1) = 0 := by
  set P := vecToPoly (m + 1) v.1 * Polynomial.X ^ (ρ + 1) +
    vecToPoly (m + 1) v.2.1 +
    vecToPoly (m + 1) v.2.2 * (Polynomial.X + 1) ^ (ρ + 1)
  have hdeg1 : (vecToPoly (m + 1) v.1 * Polynomial.X ^ (ρ + 1)).natDegree ≤ m + (ρ + 1) :=
    Polynomial.natDegree_mul_le.trans <|
      Nat.add_le_add (natDegree_vecToPoly_le v.1) (by simp)
  have hdeg2 : (vecToPoly (m + 1) v.2.1).natDegree ≤ m + (ρ + 1) :=
    (natDegree_vecToPoly_le v.2.1).trans (by omega)
  have hdegX1 : ((Polynomial.X + 1 : ℝ[X]) ^ (ρ + 1)).natDegree ≤ ρ + 1 :=
    Polynomial.natDegree_pow_le.trans <| by
      rw [show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 by simp,
        Polynomial.natDegree_X_add_C, mul_one]
  have hdeg3 : (vecToPoly (m + 1) v.2.2 * (Polynomial.X + 1) ^ (ρ + 1)).natDegree ≤ m + (ρ + 1) :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add (natDegree_vecToPoly_le v.2.2) hdegX1)
  have hPdeg : P.natDegree ≤ m + ρ + 1 :=
    (Polynomial.natDegree_add_le _ _).trans <| max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le hdeg1 hdeg2)) hdeg3
  ext k
  rw [Polynomial.coeff_zero]
  by_cases hk : k < m + ρ + 2
  · exact congrFun hv ⟨k, hk⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma pow_dvd_iter_deriv {q f : ℝ[X]} {n k : ℕ} (h : q ^ n ∣ f) :
    q ^ (n - k) ∣ Polynomial.derivative^[k] f := by
  induction k generalizing f n with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']; obtain ⟨R, hR⟩ := ih h
    cases hnk : n - k with
    | zero => rw [Nat.sub_succ, hnk, Nat.pred_zero, pow_zero]; exact one_dvd _
    | succ j =>
      rw [Nat.sub_succ, hnk, Nat.pred_succ]; rw [hnk] at hR
      rw [hR, Polynomial.derivative_mul, Polynomial.derivative_pow]
      exact ⟨((j + 1 : ℕ) : ℝ[X]) * Polynomial.derivative q * R + q * Polynomial.derivative R, by
        simp only [Polynomial.C_eq_natCast, Nat.add_sub_cancel]; ring⟩

private lemma eq_zero_of_low_deg_middle_zero {ρ m : ℕ} (hm : m < ρ) {g : ℝ[X]}
    (hg : g.natDegree + 1 ≤ ρ - m)
    (hmid : ∀ j : ℕ, m < j → j ≤ ρ → (g * (Polynomial.X + 1) ^ (ρ + 1)).coeff j = 0) :
    g = 0 := by
  by_contra hg0
  set h : ℝ[X] := g * (Polynomial.X + 1) ^ (ρ + 1)
  set D : ℝ[X] := Polynomial.derivative^[m + 1] h
  have hX1e : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 := by simp
  have hX1 : ((Polynomial.X + 1 : ℝ[X]) ^ (ρ + 1)) ≠ 0 :=
    pow_ne_zero (ρ + 1) (hX1e ▸ Polynomial.X_add_C_ne_zero 1)
  have hh0 : h ≠ 0 := mul_ne_zero hg0 hX1
  have hdegX1 : ((Polynomial.X + 1 : ℝ[X]) ^ (ρ + 1)).natDegree = ρ + 1 := by
    rw [Polynomial.natDegree_pow, hX1e, Polynomial.natDegree_X_add_C, mul_one]
  have hhdeg : h.natDegree ≤ (ρ - m - 1) + (ρ + 1) := by
    rw [Polynomial.natDegree_mul hg0 hX1, hdegX1]; omega
  have hXdvd : Polynomial.X ^ (ρ - m) ∣ D := Polynomial.X_pow_dvd_iff.mpr fun k hk ↦ by
    rw [Polynomial.coeff_iterate_derivative, hmid (k + (m + 1)) (by omega) (by omega), smul_zero]
  have hX1dvd : (Polynomial.X + 1) ^ (ρ - m) ∣ D := by
    have hd := pow_dvd_iter_deriv (q := Polynomial.X + 1) (n := ρ + 1) (k := m + 1)
      (dvd_mul_left _ g)
    rwa [show (ρ + 1) - (m + 1) = ρ - m by omega] at hd
  have hcop : IsCoprime (Polynomial.X : ℝ[X]) (Polynomial.X + 1) := ⟨-1, 1, by ring⟩
  have hDdeg : D.natDegree ≤ 2 * (ρ - m) - 1 := by
    have hle : ∀ (k : ℕ) (f : ℝ[X]),
        (Polynomial.derivative^[k] f).natDegree ≤ f.natDegree - k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        intro f; rw [Function.iterate_succ_apply']
        have := Polynomial.natDegree_derivative_le (Polynomial.derivative^[k] f)
        have := ih f; omega
    exact (hle (m + 1) h).trans (by omega)
  have hD0 : D = 0 := by
    by_contra hDne
    have hle := Polynomial.natDegree_le_of_dvd (hcop.pow_left.pow_right.mul_dvd hXdvd hX1dvd) hDne
    have hpd : ((Polynomial.X : ℝ[X]) ^ (ρ - m) * (Polynomial.X + 1) ^ (ρ - m)).natDegree =
        2 * (ρ - m) := by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
          (pow_ne_zero _ (hX1e ▸ Polynomial.X_add_C_ne_zero 1)), Polynomial.natDegree_X_pow,
        Polynomial.natDegree_pow, hX1e, Polynomial.natDegree_X_add_C, mul_one]; omega
    omega
  have hdeg_le : h.natDegree ≤ m := by
    by_contra! hgt
    have hc : D.coeff (h.natDegree - (m + 1)) = 0 := by rw [hD0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel (by omega), nsmul_eq_mul] at hc
    exact (Polynomial.leadingCoeff_ne_zero.mpr hh0) ((mul_eq_zero.mp hc).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'))
  have := Polynomial.natDegree_le_of_dvd
    (show (Polynomial.X + 1) ^ (ρ + 1) ∣ h from dvd_mul_left _ g) hh0
  omega

private lemma uniSyzygyMap_ker_eq_bot {ρ m : ℕ} (h : 2 * m < ρ) :
    LinearMap.ker (uniSyzygyMap ρ m) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro ⟨c₀, c₁, c₂⟩ hv
  have hP := poly_eq_zero_of_uniSyzygyMap_eq_zero hv
  have hmid : ∀ j : ℕ, m < j → j ≤ ρ →
      (vecToPoly (m + 1) c₂ * (Polynomial.X + 1) ^ (ρ + 1)).coeff j = 0 := by
    intro j hjm hjρ
    have hj := congrArg (fun p : ℝ[X] ↦ p.coeff j) hP
    simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_mul_X_pow'] at hj
    have h0 : ¬ ρ + 1 ≤ j := by omega
    have hjm' : ¬ j < m + 1 := by omega
    have h1 : (vecToPoly (m + 1) c₁).coeff j = 0 := by
      rw [coeff_vecToPoly]; simp only [hjm', ↓reduceDIte]
    simp only [h0, ↓reduceIte, h1, add_zero, zero_add] at hj
    exact hj
  have hg2 : vecToPoly (m + 1) c₂ = 0 :=
    SimplexSpline.eq_zero_of_mul_add_one_pow_middle_zero (natDegree_vecToPoly_le c₂) h hmid
  have hc2 : c₂ = 0 := vecToPoly_eq_zero_iff.mp hg2
  rw [hg2, zero_mul, add_zero] at hP
  have hc1 : c₁ = 0 := funext fun i ↦ by
    have hi := congrArg (fun p : ℝ[X] ↦ p.coeff i.val) hP
    simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_mul_X_pow'] at hi
    have h0 : ¬ ρ + 1 ≤ i.val := by omega
    simp only [h0, ↓reduceIte, zero_add, coeff_vecToPoly, i.2, ↓reduceDIte] at hi
    exact hi
  have hg1 : vecToPoly (m + 1) c₁ = 0 := vecToPoly_eq_zero_iff.mpr hc1
  rw [hg1, add_zero] at hP
  have hg0 : vecToPoly (m + 1) c₀ = 0 :=
    (mul_eq_zero.mp hP).resolve_right (pow_ne_zero _ Polynomial.X_ne_zero)
  exact Prod.ext (vecToPoly_eq_zero_iff.mp hg0) (Prod.ext hc1 hc2)

private lemma uniSyzygyMap_surjective {ρ m : ℕ} (h : ρ ≤ 2 * m) :
    Function.Surjective (uniSyzygyMap ρ m) := by
  intro w
  by_cases hm : ρ ≤ m
  · let c₀ : Fin (m + 1) → ℝ := fun j ↦ w ⟨j.val + (ρ + 1), by omega⟩
    let c₁ : Fin (m + 1) → ℝ := fun i ↦ if hi : i.val ≤ ρ then w ⟨i.val, by omega⟩ else 0
    refine ⟨(c₀, c₁, 0), ?_⟩
    ext ⟨s, hs⟩
    change (vecToPoly (m + 1) c₀ * Polynomial.X ^ (ρ + 1) + vecToPoly (m + 1) c₁ +
      vecToPoly (m + 1) 0 * (Polynomial.X + 1) ^ (ρ + 1)).coeff s = w ⟨s, hs⟩
    have hz : vecToPoly (m + 1) 0 = 0 := vecToPoly_eq_zero_iff.mpr rfl
    rw [hz, zero_mul, add_zero, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']
    by_cases hsρ : ρ + 1 ≤ s
    · have hc10 : (vecToPoly (m + 1) c₁).coeff s = 0 := by
        rw [coeff_vecToPoly]
        by_cases hsm : s < m + 1
        · simp only [hsm, ↓reduceDIte, c₁, show ¬ s ≤ ρ by omega]
        · simp only [hsm, ↓reduceDIte]
      rw [hc10, add_zero]
      simp only [hsρ, ↓reduceIte, coeff_vecToPoly, show s - (ρ + 1) < m + 1 by omega, ↓reduceDIte,
        c₀]
      congr 1; ext; dsimp only; omega
    · simp only [hsρ, ↓reduceIte, zero_add, coeff_vecToPoly, show s < m + 1 by omega, ↓reduceDIte,
        c₁, show s ≤ ρ by omega]
  · push Not at hm
    let midMap : (Fin (ρ - m) → ℝ) →ₗ[ℝ] (Fin (ρ - m) → ℝ) :=
      { toFun := fun b k ↦
          (vecToPoly (ρ - m) b * (Polynomial.X + 1) ^ (ρ + 1)).coeff (m + 1 + k.val)
        map_add' := fun b₁ b₂ ↦ by
          ext k
          have hl : vecToPoly (ρ - m) (b₁ + b₂) =
              vecToPoly (ρ - m) b₁ + vecToPoly (ρ - m) b₂ := by
            simp [vecToPoly, map_add, add_mul, Finset.sum_add_distrib]
          rw [hl, add_mul, Polynomial.coeff_add]; rfl
        map_smul' := fun r b ↦ by
          ext k
          have hs : vecToPoly (ρ - m) (r • b) = Polynomial.C r * vecToPoly (ρ - m) b := by
            simp [vecToPoly, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
          rw [hs, mul_assoc, Polynomial.coeff_C_mul]
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] }
    have hmid_inj : Function.Injective midMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro b hb
      have hdeg_b : (vecToPoly (ρ - m) b).natDegree + 1 ≤ ρ - m := by
        by_cases hb0 : vecToPoly (ρ - m) b = 0
        · rw [hb0, Polynomial.natDegree_zero]; omega
        · have hlt : (vecToPoly (ρ - m) b).natDegree < ρ - m := by
            by_contra! hge
            have hc := Polynomial.leadingCoeff_ne_zero.mpr hb0
            have hnm : ¬ (vecToPoly (ρ - m) b).natDegree < ρ - m := by omega
            rw [Polynomial.leadingCoeff, coeff_vecToPoly] at hc
            simp only [hnm, ↓reduceDIte] at hc
            exact hc rfl
          omega
      have hg0 := eq_zero_of_low_deg_middle_zero hm hdeg_b fun j hjm hjρ ↦ by
        have hk := congrFun hb ⟨j - (m + 1), by omega⟩
        simpa [midMap, show m + 1 + (j - (m + 1)) = j by omega] using hk
      exact vecToPoly_eq_zero_iff.mp hg0
    obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.mp hmid_inj
      (fun k ↦ w ⟨m + 1 + k.val, by omega⟩)
    let c₂ : Fin (m + 1) → ℝ := fun i ↦ if hi : i.val < ρ - m then b ⟨i.val, hi⟩ else 0
    have hc₂_poly : vecToPoly (m + 1) c₂ = vecToPoly (ρ - m) b := by
      ext k
      rw [coeff_vecToPoly, coeff_vecToPoly]
      by_cases hk : k < ρ - m
      · have hkm : k < m + 1 := by omega
        simp [hk, hkm, c₂]
      · by_cases hkm : k < m + 1
        · simp [hk, hkm, c₂]
        · simp [hk, hkm]
    set R : ℝ[X] := vecToPoly (m + 1) c₂ * (Polynomial.X + 1) ^ (ρ + 1)
    let c₁ : Fin (m + 1) → ℝ := fun i ↦ w ⟨i.val, by omega⟩ - R.coeff i.val
    let c₀ : Fin (m + 1) → ℝ := fun j ↦
      w ⟨j.val + (ρ + 1), by omega⟩ - R.coeff (j.val + (ρ + 1))
    refine ⟨(c₀, c₁, c₂), ?_⟩
    ext ⟨s, hs⟩
    change (vecToPoly (m + 1) c₀ * Polynomial.X ^ (ρ + 1) + vecToPoly (m + 1) c₁ + R).coeff s =
      w ⟨s, hs⟩
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']
    by_cases hs1 : s ≤ m
    · have hnr : ¬ ρ + 1 ≤ s := by omega
      simp only [hnr, ↓reduceIte, zero_add, coeff_vecToPoly, show s < m + 1 by omega, ↓reduceDIte,
        c₁]
      ring
    · by_cases hs2 : s ≤ ρ
      · have hnr : ¬ ρ + 1 ≤ s := by omega
        have hnm : ¬ s < m + 1 := by omega
        simp only [hnr, ↓reduceIte, zero_add, coeff_vecToPoly, hnm, ↓reduceDIte]
        have hbk := congrFun hb ⟨s - (m + 1), by omega⟩
        dsimp only [midMap, LinearMap.coe_mk, AddHom.coe_mk] at hbk
        have hlhs : R.coeff s =
            (vecToPoly (ρ - m) b * (Polynomial.X + 1) ^ (ρ + 1)).coeff (m + 1 + (s - (m + 1))) := by
          dsimp only [R]
          rw [hc₂_poly, show m + 1 + (s - (m + 1)) = s by omega]
        rw [hlhs, hbk]
        congr 1; ext; dsimp only; omega
      · have hsr : ρ + 1 ≤ s := by omega
        have hnm : ¬ s < m + 1 := by omega
        simp only [hsr, ↓reduceIte, coeff_vecToPoly, show s - (ρ + 1) < m + 1 by omega,
          ↓reduceDIte, hnm, add_zero, c₀]
        have heq_idx : (⟨s - (ρ + 1) + (ρ + 1), by omega⟩ : Fin (m + ρ + 2)) = ⟨s, hs⟩ := by
          ext; dsimp only; omega
        rw [heq_idx, show s - (ρ + 1) + (ρ + 1) = s by omega]
        ring

private lemma finrank_ker_uniSyzygyMap (ρ m : ℕ) :
    Module.finrank ℝ (LinearMap.ker (uniSyzygyMap ρ m)) = 2 * (m + 1) - (ρ + 1) := by
  by_cases h : 2 * m < ρ
  · rw [uniSyzygyMap_ker_eq_bot h, finrank_bot]
    omega
  · push Not at h
    have hsurj : LinearMap.range (uniSyzygyMap ρ m) = ⊤ :=
      LinearMap.range_eq_top.mpr (uniSyzygyMap_surjective h)
    have hrn := LinearMap.finrank_range_add_finrank_ker (uniSyzygyMap ρ m)
    rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_fin_fun] at hrn
    omega

end UnivariateSyzygy

/-! ### 2. Homogeneous Bivariate Syzygy Decomposition on the Three Medians -/

section MedianSyzygy

private def isHomogDeg (N : ℕ) (P : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 ≠ N → P.coeff d = 0

private lemma fin2_finsupp_sum (d : Fin 2 →₀ ℕ) :
    (d.sum fun _ e ↦ e) = d 0 + d 1 := by
  have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hd]
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]

private lemma isHomogDeg_add {N : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : isHomogDeg N P) (hQ : isHomogDeg N Q) : isHomogDeg N (P + Q) := fun d hd ↦ by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hP d hd, hQ d hd, add_zero]

private lemma isHomogDeg_mul {N₁ N₂ : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : isHomogDeg N₁ P) (hQ : isHomogDeg N₂ Q) : isHomogDeg (N₁ + N₂) (P * Q) := by
  intro d hd
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hx
  have h0 : x.1 0 + x.2 0 = d 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hsum
  have h1 : x.1 1 + x.2 1 = d 1 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hsum
  by_cases hx1 : x.1 0 + x.1 1 = N₁
  · rw [hQ x.2 (by omega), mul_zero]
  · rw [hP x.1 hx1, zero_mul]

private lemma isHomogDeg_pow {P : MvPolynomial (Fin 2) ℝ} (hP : isHomogDeg 1 P) :
    ∀ n : ℕ, isHomogDeg n (P ^ n)
  | 0 => fun d hd ↦ by
      rw [pow_zero]
      change (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).coeff d = 0
      rw [MvPolynomial.coeff_C, ite_eq_right_iff]
      intro h0; subst h0; exact absurd rfl hd
  | n + 1 => by
      rw [pow_succ]
      exact isHomogDeg_mul (isHomogDeg_pow hP n) hP

private lemma isHomogDeg_X (i : Fin 2) : isHomogDeg 1 (MvPolynomial.X i) := by
  intro d hd
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_right_iff]
  intro h; subst h
  fin_cases i <;> simp at hd

private noncomputable def homogPoly (m : ℕ) (v : Fin (m + 1) → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ k : Fin (m + 1),
    MvPolynomial.monomial (Finsupp.single 0 k.val + Finsupp.single 1 (m - k.val)) (v k)

private lemma coeff_homogPoly {m : ℕ} (v : Fin (m + 1) → ℝ) (d : Fin 2 →₀ ℕ) :
    (homogPoly m v).coeff d = if hd : d 0 + d 1 = m then v ⟨d 0, by omega⟩ else 0 := by
  dsimp only [homogPoly]
  rw [MvPolynomial.coeff_sum]
  by_cases hd : d 0 + d 1 = m
  · simp only [hd, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨d 0, by omega⟩]
    · rw [MvPolynomial.coeff_monomial]
      have heq : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (m - d 0) = d := by
        ext i; fin_cases i <;> simp; omega
      simp only [heq, ↓reduceIte]
    · intro k _ hk
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      have hk0 : k.val = d 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
      exact absurd (Fin.ext hk0) hk
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hd, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    have hk0 : k.val = d 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
    have hk1 : m - k.val = d 1 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
    have := k.2; omega

private lemma isHomogDeg_homogPoly (m : ℕ) (v : Fin (m + 1) → ℝ) :
    isHomogDeg m (homogPoly m v) := fun d hd ↦ by
  rw [coeff_homogPoly]
  simp only [hd, ↓reduceDIte]

private lemma homogPoly_mem_restrictTotalDegree {M m : ℕ} (hm : m ≤ M) (v : Fin (m + 1) → ℝ) :
    homogPoly m v ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ M := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  refine Finset.sup_le fun d hd ↦ ?_
  rw [fin2_finsupp_sum]
  by_contra! hgt
  exact (MvPolynomial.mem_support_iff.mp hd) (isHomogDeg_homogPoly m v d (by omega))

private noncomputable def dehomog : MvPolynomial (Fin 2) ℝ →+* ℝ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1]

private lemma dehomog_homogPoly (m : ℕ) (v : Fin (m + 1) → ℝ) :
    dehomog (homogPoly m v) = vecToPoly (m + 1) v := by
  dsimp only [homogPoly, vecToPoly, dehomog]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  simp

private lemma coeff_dehomog_of_isHomogDeg {N : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : isHomogDeg N P) (s : Fin (N + 1)) :
    (dehomog P).coeff s.val =
      P.coeff (Finsupp.single 0 s.val + Finsupp.single 1 (N - s.val)) := by
  conv_lhs => rw [P.as_sum, map_sum]
  change Polynomial.lcoeff ℝ s.val
    (∑ d ∈ P.support, dehomog (MvPolynomial.monomial d (P.coeff d))) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 s.val + Finsupp.single 1 (N - s.val)
  have hterm : ∀ d ∈ P.support,
      ((dehomog (MvPolynomial.monomial d (P.coeff d))).coeff s.val) =
        if d = d₀ then P.coeff d else 0 := fun d hd ↦ by
    dsimp only [dehomog]
    rw [MvPolynomial.eval₂Hom_monomial]
    have hd_deg : d 0 + d 1 = N := by
      by_contra hneq; exact (MvPolynomial.mem_support_iff.mp hd) (hP d hneq)
    have hdeq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      ext i; fin_cases i <;> simp
    have hd_prod : (d.prod fun i e ↦ (![Polynomial.X, (1 : ℝ[X])] i) ^ e) =
        Polynomial.X ^ (d 0) := by
      conv_lhs => rw [hdeq]
      simp
    rw [hd_prod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases heq : d = d₀
    · subst heq; simp [d₀]
    · have hne0 : ¬ s.val = d 0 := fun hs0 ↦ heq (by (ext i; fin_cases i <;> simp [d₀]) <;> omega)
      simp [heq, hne0]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : d₀ ∈ P.support
  · rw [Finset.sum_eq_single d₀ (fun b _ hb ↦ by simp only [hb, ↓reduceIte])
        (fun h ↦ absurd hmem h)]
    simp only [↓reduceIte]; rfl
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hne : d ≠ d₀ := fun e ↦ hmem (e ▸ hd)
    simp only [hne, ↓reduceIte]

private lemma eq_zero_iff_dehomog_coeff_eq_zero {N : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : isHomogDeg N P) :
    P = 0 ↔ ∀ s : Fin (N + 1), (dehomog P).coeff s.val = 0 := by
  refine ⟨fun h s ↦ by simp [h], fun h ↦ ?_⟩
  ext d
  change P.coeff d = 0
  by_cases hd : d 0 + d 1 = N
  · have hdeq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (N - d 0) := by
      ext i; fin_cases i <;> simp; omega
    rw [hdeq, ← coeff_dehomog_of_isHomogDeg hP ⟨d 0, by omega⟩]
    exact h ⟨d 0, by omega⟩
  · exact hP d hd

/-- Linear equivalence identifying `MvPolynomial.restrictTotalDegree (Fin 2) ℝ M` with its
homogeneous coefficient table `∀ m : Fin (M + 1), Fin (m.val + 1) → ℝ`. -/
noncomputable def restrictTotalDegreeVecEquiv (M : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin 2) ℝ M ≃ₗ[ℝ]
      (∀ m : Fin (M + 1), Fin (m.val + 1) → ℝ) where
  toFun P m k := P.1.coeff (Finsupp.single 0 k.val + Finsupp.single 1 (m.val - k.val))
  map_add' P Q := by ext m k; simp
  map_smul' r P := by ext m k; simp
  invFun c := ⟨∑ m : Fin (M + 1), homogPoly m.val (c m),
    Submodule.sum_mem _ fun m _ ↦ homogPoly_mem_restrictTotalDegree (by omega) (c m)⟩
  left_inv P := by
    ext d
    rw [MvPolynomial.coeff_sum]
    by_cases hd : d 0 + d 1 ≤ M
    · rw [Finset.sum_eq_single ⟨d 0 + d 1, by omega⟩]
      · rw [coeff_homogPoly]
        simp only [↓reduceDIte]
        refine congrArg P.1.coeff ?_
        ext i; fin_cases i <;> simp
      · intro m _ hm
        have hne : ¬ d 0 + d 1 = m.val := fun heq ↦ hm (Fin.ext heq.symm)
        rw [coeff_homogPoly]
        simp only [hne, ↓reduceDIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · symm; by_contra hne
        have hle := (MvPolynomial.mem_restrictTotalDegree (Fin 2) M P.1).mp P.2
        have hsup := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e)
          (MvPolynomial.mem_support_iff.mpr hne)
        rw [fin2_finsupp_sum] at hsup
        have := hsup.trans hle; omega
      · intro m _
        have hne : ¬ d 0 + d 1 = m.val := by have := m.2; omega
        rw [coeff_homogPoly]
        simp only [hne, ↓reduceDIte]
  right_inv c := by
    ext m k
    dsimp only
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
    · let d_mk : Fin 2 →₀ ℕ := Finsupp.single 0 k.val + Finsupp.single 1 (m.val - k.val)
      have hdeg : d_mk 0 + d_mk 1 = m.val := by
        simp [d_mk]; have := k.2; omega
      change (homogPoly m.val (c m)).coeff d_mk = c m k
      rw [coeff_homogPoly]
      simp only [hdeg, ↓reduceDIte]
      congr 1; ext; simp [d_mk]
    · intro m' _ hm'
      let d_mk : Fin 2 →₀ ℕ := Finsupp.single 0 k.val + Finsupp.single 1 (m.val - k.val)
      have hne : ¬ d_mk 0 + d_mk 1 = m'.val := by
        intro hdeg; apply hm'; ext; rw [← hdeg]; simp [d_mk]; have := k.2; omega
      change (homogPoly m'.val (c m')).coeff d_mk = 0
      rw [coeff_homogPoly]
      simp only [hne, ↓reduceDIte]
    · intro h; exact absurd (Finset.mem_univ m) h

/-- Linear map sending a triple of bivariate polynomials of total degree `≤ M` to their median
smoothing-cofactor combination $\sum_{i=0}^2 Q_i \ell_i^{\rho+1}$. -/
noncomputable def medianSyzygyTotalMap (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ρ M : ℕ) :
    (Fin 3 → MvPolynomial.restrictTotalDegree (Fin 2) ℝ M) →ₗ[ℝ] MvPolynomial (Fin 2) ℝ where
  toFun Q := ∑ i : Fin 3, (Q i).1 * (SimplexSpline.affineToMvPoly (medianLine T i)) ^ (ρ + 1)
  map_add' Q₁ Q₂ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r Q := by
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply,
      MvPolynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc]

/-- The 3-median smoothing-cofactor syzygy submodule
$\{(Q_0, Q_1, Q_2) \in \mathbb{P}_M^3 : \sum_{i=0}^2 Q_i \ell_i^{\rho+1} = 0\}$. -/
noncomputable def medianSyzygy (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ M : ℕ) :
    Submodule ℝ (Fin 3 → MvPolynomial.restrictTotalDegree (Fin 2) ℝ M) :=
  LinearMap.ker (medianSyzygyTotalMap T ρ M)

theorem mem_medianSyzygy_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {ρ M : ℕ}
    {Q : Fin 3 → MvPolynomial.restrictTotalDegree (Fin 2) ℝ M} :
    Q ∈ medianSyzygy T ρ M ↔
      ∑ i : Fin 3, (Q i).1 * (SimplexSpline.affineToMvPoly (medianLine T i)) ^ (ρ + 1) = 0 :=
  LinearMap.mem_ker

/-- Linear equivalence decomposing `medianSyzygy T ρ M` into homogeneous univariate syzygy kernels
`∀ m : Fin (M + 1), LinearMap.ker (uniSyzygyMap ρ m.val)`. -/
private noncomputable def medianSyzygyEquiv (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ρ M : ℕ) :
    medianSyzygy T ρ M ≃ₗ[ℝ] ∀ m : Fin (M + 1), LinearMap.ker (uniSyzygyMap ρ m.val) := by
  let sgn : ℝ := (-1 : ℝ) ^ (ρ + 1)
  have hsgn2 : sgn * sgn = 1 := by
    dsimp only [sgn]; rw [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow]
  let ePoly : MvPolynomial.restrictTotalDegree (Fin 2) ℝ M ≃ₗ[ℝ]
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ M :=
    { toFun := fun P ↦ ⟨medianAlgEquiv T P.1, by
        rw [MvPolynomial.mem_restrictTotalDegree, totalDegree_medianAlgEquiv]
        exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) M P.1).mp P.2⟩
      map_add' := fun P Q ↦ by ext1; exact map_add (medianAlgEquiv T) P.1 Q.1
      map_smul' := fun r P ↦ by ext1; exact map_smul (medianAlgEquiv T) r P.1
      invFun := fun P ↦ ⟨(medianAlgEquiv T).symm P.1, by
        rw [MvPolynomial.mem_restrictTotalDegree, totalDegree_medianAlgEquiv_symm]
        exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) M P.1).mp P.2⟩
      left_inv := fun P ↦ by ext1; exact (medianAlgEquiv T).symm_apply_apply P.1
      right_inv := fun P ↦ by ext1; exact (medianAlgEquiv T).apply_symm_apply P.1 }
  let V := restrictTotalDegreeVecEquiv M
  let fwdTriple : (Fin 3 → MvPolynomial.restrictTotalDegree (Fin 2) ℝ M) ≃ₗ[ℝ]
      (∀ m : Fin (M + 1),
        (Fin (m.val + 1) → ℝ) × (Fin (m.val + 1) → ℝ) × (Fin (m.val + 1) → ℝ)) :=
    { toFun := fun Q m ↦ (V (ePoly (Q 0)) m, V (ePoly (Q 1)) m, sgn • V (ePoly (Q 2)) m)
      map_add' := fun Q₁ Q₂ ↦ by ext m <;> simp [mul_add]
      map_smul' := fun r Q ↦ by
        ext m <;> simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Prod.smul_fst,
          Prod.smul_snd, smul_comm sgn r]
      invFun := fun c i ↦ match i with
        | 0 => ePoly.symm (V.symm fun m ↦ (c m).1)
        | 1 => ePoly.symm (V.symm fun m ↦ (c m).2.1)
        | 2 => sgn • ePoly.symm (V.symm fun m ↦ (c m).2.2)
      left_inv := fun Q ↦ by
        ext i : 1; fin_cases i
        · change ePoly.symm (V.symm (V (ePoly (Q 0)))) = Q 0; simp
        · change ePoly.symm (V.symm (V (ePoly (Q 1)))) = Q 1; simp
        · change sgn • ePoly.symm (V.symm (sgn • V (ePoly (Q 2)))) = Q 2
          rw [map_smul, map_smul, smul_smul, hsgn2, one_smul]
          simp
      right_inv := fun c ↦ by
        ext m k
        · simp
        · simp
        · change (sgn • V (ePoly (sgn • ePoly.symm (V.symm fun m ↦ (c m).2.2))) m) k =
            (c m).2.2 k
          rw [map_smul, map_smul, ePoly.apply_symm_apply, V.apply_symm_apply]
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, hsgn2, one_mul] }
  have hker_iff : ∀ Q : Fin 3 → MvPolynomial.restrictTotalDegree (Fin 2) ℝ M,
      Q ∈ medianSyzygy T ρ M ↔
        ∀ m : Fin (M + 1), fwdTriple Q m ∈ LinearMap.ker (uniSyzygyMap ρ m.val) := by
    intro Q
    rw [mem_medianSyzygy_iff,
      ← map_eq_zero_iff (medianAlgEquiv T) (medianAlgEquiv T).injective, Fin.sum_univ_three]
    simp only [map_add, map_mul, map_pow, medianAlgEquiv_medianLine_zero,
      medianAlgEquiv_medianLine_one, medianAlgEquiv_medianLine_two]
    have hneg_pow : (-(MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1)) ^ (ρ + 1) =
        MvPolynomial.C sgn * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (ρ + 1) := by
      rw [show -(MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) =
          MvPolynomial.C (-1 : ℝ) * (MvPolynomial.X 0 + MvPolynomial.X 1) by simp,
        mul_pow, ← map_pow]
    rw [hneg_pow, ← mul_assoc, mul_comm (medianAlgEquiv T (Q 2).1) (MvPolynomial.C sgn),
      ← MvPolynomial.smul_eq_C_mul]
    set c := fwdTriple Q
    have hR0 : medianAlgEquiv T (Q 0).1 = ∑ m : Fin (M + 1), homogPoly m.val (c m).1 :=
      congrArg Subtype.val (V.left_inv (ePoly (Q 0))).symm
    have hR1 : medianAlgEquiv T (Q 1).1 = ∑ m : Fin (M + 1), homogPoly m.val (c m).2.1 :=
      congrArg Subtype.val (V.left_inv (ePoly (Q 1))).symm
    have hR2 : sgn • medianAlgEquiv T (Q 2).1 = ∑ m : Fin (M + 1), homogPoly m.val (c m).2.2 := by
      have hv := congrArg Subtype.val (V.symm_apply_apply (sgn • ePoly (Q 2))).symm
      rw [map_smul] at hv
      exact hv
    rw [hR0, hR1, hR2, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    let S : Fin (M + 1) → MvPolynomial (Fin 2) ℝ := fun m ↦
      homogPoly m.val (c m).1 * MvPolynomial.X 0 ^ (ρ + 1) +
        homogPoly m.val (c m).2.1 * MvPolynomial.X 1 ^ (ρ + 1) +
        homogPoly m.val (c m).2.2 * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (ρ + 1)
    have hShomog : ∀ m : Fin (M + 1), isHomogDeg (m.val + (ρ + 1)) (S m) := fun m ↦
      isHomogDeg_add
        (isHomogDeg_add
          (isHomogDeg_mul (isHomogDeg_homogPoly _ _) (isHomogDeg_pow (isHomogDeg_X 0) (ρ + 1)))
          (isHomogDeg_mul (isHomogDeg_homogPoly _ _) (isHomogDeg_pow (isHomogDeg_X 1) (ρ + 1))))
        (isHomogDeg_mul (isHomogDeg_homogPoly _ _)
          (isHomogDeg_pow (isHomogDeg_add (isHomogDeg_X 0) (isHomogDeg_X 1)) (ρ + 1)))
    have hsum_zero : (∑ m : Fin (M + 1), S m) = 0 ↔ ∀ m : Fin (M + 1), S m = 0 := by
      refine ⟨fun h m ↦ ?_, fun h ↦ Finset.sum_eq_zero fun m _ ↦ h m⟩
      ext d
      change (S m).coeff d = 0
      by_cases hd : d 0 + d 1 = m.val + (ρ + 1)
      · have htot := congrArg (fun P : MvPolynomial (Fin 2) ℝ ↦ P.coeff d) h
        change (∑ m' : Fin (M + 1), S m').coeff d = 0 at htot
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m] at htot
        · exact htot
        · intro m' _ hm'
          exact hShomog m' d (by intro heq; apply hm'; ext; omega)
        · intro hm; exact absurd (Finset.mem_univ m) hm
      · exact hShomog m d hd
    change (∑ m : Fin (M + 1), S m) = 0 ↔ _
    rw [hsum_zero]
    refine forall_congr' fun m ↦ ?_
    rw [eq_zero_iff_dehomog_coeff_eq_zero (hShomog m), LinearMap.mem_ker]
    have hdehom : dehomog (S m) =
        vecToPoly (m.val + 1) (c m).1 * Polynomial.X ^ (ρ + 1) +
          vecToPoly (m.val + 1) (c m).2.1 +
          vecToPoly (m.val + 1) (c m).2.2 * (Polynomial.X + 1) ^ (ρ + 1) := by
      dsimp only [S]
      simp only [map_add, map_mul, map_pow, dehomog_homogPoly]
      have hx0 : dehomog (MvPolynomial.X 0) = Polynomial.X := by simp [dehomog]
      have hx1 : dehomog (MvPolynomial.X 1) = 1 := by simp [dehomog]
      rw [hx0, hx1, one_pow, mul_one]
    rw [hdehom]
    exact ⟨fun hs ↦ funext fun s ↦ hs ⟨s.val, by omega⟩,
      fun hs s ↦ congrFun hs ⟨s.val, by omega⟩⟩
  exact
    { toFun := fun Q m ↦ ⟨fwdTriple Q.1 m, (hker_iff Q.1).mp Q.2 m⟩
      map_add' := fun Q₁ Q₂ ↦ by ext m : 2; exact congrFun (map_add fwdTriple Q₁.1 Q₂.1) m
      map_smul' := fun r Q ↦ by ext m : 2; exact congrFun (map_smul fwdTriple r Q.1) m
      invFun := fun v ↦ ⟨fwdTriple.symm fun m ↦ (v m).1,
        (hker_iff _).mpr fun m ↦ by rw [fwdTriple.apply_symm_apply]; exact (v m).2⟩
      left_inv := fun Q ↦ Subtype.ext (fwdTriple.left_inv Q.1)
      right_inv := fun v ↦ funext fun m ↦ Subtype.ext
        (congrFun (fwdTriple.right_inv fun m' ↦ (v m').1) m) }

/-- `medianSyzygy T ρ M` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteMedianSyzygy (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ρ M : ℕ) : Module.Finite ℝ (medianSyzygy T ρ M) :=
  Module.Finite.equiv (medianSyzygyEquiv T ρ M).symm

/-- Exact dimension of the 3-median smoothing-cofactor syzygy space:
`finrank (medianSyzygy T ρ M) = ∑ m ∈ range (M + 1), (2 * (m + 1) - (ρ + 1))`. -/
theorem finrank_medianSyzygy (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ M : ℕ) :
    Module.finrank ℝ (medianSyzygy T ρ M) =
      ∑ m ∈ Finset.range (M + 1), (2 * (m + 1) - (ρ + 1)) := by
  rw [(medianSyzygyEquiv T ρ M).finrank_eq, Module.finrank_pi_fintype]
  simp only [finrank_ker_uniSyzygyMap]
  exact Fin.sum_univ_eq_sum_range (fun m ↦ 2 * (m + 1) - (ρ + 1)) (M + 1)

end MedianSyzygy

/-! ### 3. Clough--Tocher Spline Space Isomorphism and Exact Dimension Formulas -/

section CloughTocherDimension

/-- The open simplex `S.openSimplex` of any planar triangle `S` is open in `ℝ²`. -/
theorem isOpen_openSimplex_triangle (S : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsOpen S.openSimplex := by
  have heq : S.openSimplex = ⋂ i : Fin 3, {x | 0 < baryCoord S i x} := by
    ext x; simp [mem_openSimplex_iff_baryCoord_pos]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage (SimplexSpline.contDiff_affineMap (baryCoord S i)).continuous

/-- The open simplex `S.openSimplex` of any planar triangle `S` is nonempty. -/
theorem openSimplex_nonempty_triangle (S : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    S.openSimplex.Nonempty :=
  ⟨Quadrature.type0Point S,
    (mem_openSimplex_iff_baryCoord_pos S).mpr fun i ↦ by rw [baryCoord_type0Point]; norm_num⟩

private lemma existsUnique_piecePoly (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {κ : Type*} (Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hsub : ∀ τ, (Δ τ).closedSimplex ⊆ T.closedSimplex) (ρ d : ℕ) (τ : κ)
    (s : splineSpace T Δ ρ d) :
    ∃! P : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
      ∀ x (hx : x ∈ (Δ τ).closedSimplex),
        s.1 ⟨x, hsub τ hx⟩ = SimplexSpline.polyEval2 P.1 x := by
  obtain ⟨F, hFs, _, hFp⟩ := (mem_splineSpace_iff T).mp s.2
  obtain ⟨p, hp, hpeq⟩ := hFp τ
  obtain ⟨P, hP, rfl⟩ := SimplexSpline.mem_polyFun2_iff.mp hp
  refine ⟨⟨P, hP⟩, fun x hx ↦ ?_, fun Q hQ ↦ ?_⟩
  · have hxT : x ∈ T.closedSimplex := hsub τ hx
    exact (hFs ⟨x, hxT⟩).symm.trans (hpeq x hx)
  · ext1
    refine sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      (isOpen_openSimplex_triangle (Δ τ)) (openSimplex_nonempty_triangle (Δ τ)) fun x hx ↦ ?_
    have hxc : x ∈ (Δ τ).closedSimplex := (Δ τ).openSimplex_subset_closedSimplex hx
    have hxT : x ∈ T.closedSimplex := hsub τ hxc
    have h1 : s.1 ⟨x, hxT⟩ = SimplexSpline.polyEval2 Q.1 x := hQ x hxc
    have h2 : s.1 ⟨x, hxT⟩ = SimplexSpline.polyEval2 P x :=
      (hFs ⟨x, hxT⟩).symm.trans (hpeq x hxc)
    rw [map_sub, Pi.sub_apply, ← h1, h2, sub_self]

/-- Canonical piece-polynomial extraction linear map on `splineSpace T Δ ρ d`. -/
noncomputable def piecePolyMap (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {κ : Type*}
    (Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hsub : ∀ τ, (Δ τ).closedSimplex ⊆ T.closedSimplex) (ρ d : ℕ) (τ : κ) :
    splineSpace T Δ ρ d →ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin 2) ℝ d where
  toFun s := (existsUnique_piecePoly T Δ hsub ρ d τ s).choose
  map_add' s₁ s₂ := by
    let hex := existsUnique_piecePoly T Δ hsub ρ d τ
    refine (hex (s₁ + s₂)).unique (hex (s₁ + s₂)).choose_spec.1 fun x hx ↦ ?_
    have hxT : x ∈ T.closedSimplex := hsub τ hx
    have h1 : s₁.1 ⟨x, hxT⟩ = SimplexSpline.polyEval2 (hex s₁).choose.1 x :=
      (hex s₁).choose_spec.1 x hx
    have h2 : s₂.1 ⟨x, hxT⟩ = SimplexSpline.polyEval2 (hex s₂).choose.1 x :=
      (hex s₂).choose_spec.1 x hx
    change (s₁ + s₂).1 ⟨x, hxT⟩ =
      SimplexSpline.polyEval2 ((hex s₁).choose + (hex s₂).choose).1 x
    rw [Submodule.coe_add, Pi.add_apply, h1, h2, Submodule.coe_add, map_add, Pi.add_apply]
  map_smul' r s := by
    dsimp only [RingHom.id_apply]
    let hex := existsUnique_piecePoly T Δ hsub ρ d τ
    refine (hex (r • s)).unique (hex (r • s)).choose_spec.1 fun x hx ↦ ?_
    have hxT : x ∈ T.closedSimplex := hsub τ hx
    have h1 : s.1 ⟨x, hxT⟩ = SimplexSpline.polyEval2 (hex s).choose.1 x :=
      (hex s).choose_spec.1 x hx
    change (r • s).1 ⟨x, hxT⟩ = SimplexSpline.polyEval2 (r • (hex s).choose).1 x
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, h1,
      Submodule.coe_smul_of_tower, map_smul, Pi.smul_apply, smul_eq_mul]

/-- Pointwise evaluation specification for `piecePolyMap` on `(Δ τ).closedSimplex`. -/
theorem piecePolyMap_eval (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {κ : Type*}
    (Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hsub : ∀ τ, (Δ τ).closedSimplex ⊆ T.closedSimplex) {ρ d : ℕ}
    (s : splineSpace T Δ ρ d) (τ : κ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Δ τ).closedSimplex) :
    s.1 ⟨x, hsub τ hx⟩ = SimplexSpline.polyEval2 (piecePolyMap T Δ hsub ρ d τ s).1 x :=
  (existsUnique_piecePoly T Δ hsub ρ d τ s).choose_spec.1 x hx

/-- A spline whose piece polynomials vanish on every triangle of a cover `Δ` of `T` is zero. -/
theorem eq_zero_of_piecePolyMap_eq_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {κ : Type*} (Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hdom : SimplexSpline.triDomain Δ = T.closedSimplex)
    (hsub : ∀ τ, (Δ τ).closedSimplex ⊆ T.closedSimplex) {ρ d : ℕ}
    {s : splineSpace T Δ ρ d}
    (h0 : ∀ τ, piecePolyMap T Δ hsub ρ d τ s = 0) : s = 0 := by
  ext ⟨x, hx⟩
  rw [← hdom, SimplexSpline.mem_triDomain_iff] at hx
  obtain ⟨τ, hτ⟩ := hx
  rw [show (⟨x, hsub τ hτ⟩ : T.closedSimplex) = ⟨x, _⟩ from rfl,
    piecePolyMap_eval T Δ hsub s τ hτ, h0 τ]
  simp

private noncomputable def ctVertOpen (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < baryCoord T (i + 1) x ∧ 0 < baryCoord T (i + 2) x ∧
    baryCoord T (i + 1) x < baryCoord T i x ∧ baryCoord T (i + 2) x < baryCoord T i x}

private lemma isOpen_ctVertOpen (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    IsOpen (ctVertOpen T i) :=
  (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous).inter <|
    (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous).inter <|
      (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
        (SimplexSpline.contDiff_affineMap _).continuous).inter
      (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
        (SimplexSpline.contDiff_affineMap _).continuous)

private lemma exists_mem_ctVertOpen_median_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : ∃ x₀ ∈ ctVertOpen T i, medianLine T i x₀ = 0 := by
  let w : Fin 3 → ℝ := fun k ↦ if k = i then (2 / 3 : ℝ) else 1 / 6
  have hw : ∑ k : Fin 3, w k = 1 := by fin_cases i <;> norm_num [w, Fin.sum_univ_three]
  refine ⟨Quadrature.triPoint T w, ?_, ?_⟩
  · change 0 < baryCoord T (i + 1) (Quadrature.triPoint T w) ∧
      0 < baryCoord T (i + 2) (Quadrature.triPoint T w) ∧
      baryCoord T (i + 1) (Quadrature.triPoint T w) <
        baryCoord T i (Quadrature.triPoint T w) ∧
      baryCoord T (i + 2) (Quadrature.triPoint T w) <
        baryCoord T i (Quadrature.triPoint T w)
    rw [baryCoord_triPoint T hw, baryCoord_triPoint T hw, baryCoord_triPoint T hw]
    fin_cases i <;> norm_num [w]
  · rw [medianLine_apply, baryCoord_triPoint T hw, baryCoord_triPoint T hw]
    fin_cases i <;> norm_num [w]

private lemma ctVertOpen_subset_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : ctVertOpen T i ⊆ T.closedSimplex := by
  intro x ⟨h1, h2, h3, _⟩
  rw [mem_closedSimplex_iff_baryCoord_nonneg]
  intro j
  fin_cases i <;> fin_cases j <;> dsimp only at h1 h2 h3 ⊢ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
      at h1 h2 h3 ⊢ <;> linarith

private lemma ctVertOpen_mem_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ctVertOpen T i) (hm : 0 ≤ medianLine T i x) :
    x ∈ (cloughTocherSplit T i).closedSimplex := by
  obtain ⟨_, h2, _, h4⟩ := hx
  rw [medianLine_apply] at hm
  exact (mem_cloughTocherSplit_closedSimplex_iff T i).mpr ⟨h2.le, h4.le, by linarith⟩

private lemma ctVertOpen_mem_neg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ctVertOpen T i) (hm : medianLine T i x < 0) :
    x ∈ (cloughTocherSplit T (i + 2)).closedSimplex := by
  obtain ⟨h1, _, h3, _⟩ := hx
  rw [medianLine_apply] at hm
  rw [mem_cloughTocherSplit_closedSimplex_iff]
  fin_cases i <;> dsimp only at h1 h3 hm ⊢ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
      at h1 h3 hm ⊢ <;>
    exact ⟨h1.le, by linarith, h3.le⟩

/-- When `d ≤ ρ`, `ctSplineSpace T ρ d` collapses to `polyOnTriangle T d`. -/
theorem ctSplineSpace_eq_polyOnTriangle_of_le (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {ρ d : ℕ} (hdr : d ≤ ρ) : ctSplineSpace T ρ d = polyOnTriangle T d := by
  rw [ctSplineSpace_def]
  refine le_antisymm (fun s hs ↦ ?_) (polyOnTriangle_le_splineSpace T (cloughTocherSplit T) ρ d)
  let s' : splineSpace T (cloughTocherSplit T) ρ d := ⟨s, hs⟩
  let P := piecePolyMap T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) ρ d
  obtain ⟨F, hFs, hFr, _⟩ := (mem_splineSpace_iff T).mp hs
  have heq : ∀ i : Fin 3, (P i s').1 = (P (i + 2) s').1 := fun i ↦ by
    refine sub_eq_zero.mp <| SimplexSpline.eq_zero_of_contDiffOn_piecewise_line_of_le hdr
      (medianLine_linear_ne_zero T i) (isOpen_ctVertOpen T i)
      (exists_mem_ctVertOpen_median_zero T i) (Submodule.sub_mem _ (P i s').2 (P (i + 2) s').2) ?_
    refine ((hFr.mono (ctVertOpen_subset_closedSimplex T i)).sub
      ((SimplexSpline.contDiff_polyEval2 (P (i + 2) s').1).of_le le_top).contDiffOn).congr
      fun x hx ↦ ?_
    have hxT := ctVertOpen_subset_closedSimplex T i hx
    by_cases hm : 0 ≤ medianLine T i x
    · have hp : s ⟨x, hxT⟩ = SimplexSpline.polyEval2 (P i s').1 x :=
        piecePolyMap_eval T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) s' i
          (ctVertOpen_mem_pos T i hx hm)
      simp only [hm, ↓reduceIte, hFs ⟨x, hxT⟩, hp, map_sub, Pi.sub_apply]
    · have hn : s ⟨x, hxT⟩ = SimplexSpline.polyEval2 (P (i + 2) s').1 x :=
        piecePolyMap_eval T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) s'
          (i + 2) (ctVertOpen_mem_neg T i hx (not_le.mp hm))
      simp only [hm, ↓reduceIte, hFs ⟨x, hxT⟩, hn, sub_self]
  have h10 : (P 1 s').1 = (P 0 s').1 := heq 1
  have h20 : (P 2 s').1 = (P 0 s').1 := (heq 0).symm
  refine (mem_polyOnTriangle_iff T).mpr ⟨SimplexSpline.polyEval2 (P 0 s').1,
    SimplexSpline.mem_polyFun2_iff.mpr ⟨(P 0 s').1, (P 0 s').2, rfl⟩, ?_⟩
  ext ⟨x, hx⟩
  have hx' := hx
  rw [← triDomain_cloughTocherSplit T, SimplexSpline.mem_triDomain_iff] at hx'
  obtain ⟨i, hi⟩ := hx'
  have hval : s ⟨x, hx⟩ = SimplexSpline.polyEval2 (P i s').1 x :=
    piecePolyMap_eval T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) s' i hi
  rw [restrictTriangle_apply, hval]
  fin_cases i
  · rfl
  · change _ = SimplexSpline.polyEval2 (P 1 s').1 x; rw [h10]
  · change _ = SimplexSpline.polyEval2 (P 2 s').1 x; rw [h20]

/-- Linear isomorphism `ctSplineSpace T ρ d ≃ₗ[ℝ] restrictTotalDegree (Fin 2) ℝ d ×
medianSyzygy T ρ (d - ρ - 1)` for `0 ≤ ρ < d`. -/
noncomputable def ctSplineEquiv (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {ρ d : ℕ}
    (hdr : ρ < d) :
    ctSplineSpace T ρ d ≃ₗ[ℝ]
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ d × medianSyzygy T ρ (d - ρ - 1) := by
  refine (LinearEquiv.ofEq (R := ℝ) (ctSplineSpace T ρ d)
    (splineSpace T (cloughTocherSplit T) ρ d) (ctSplineSpace_def T ρ d)).trans
    (?_ : splineSpace T (cloughTocherSplit T) ρ d ≃ₗ[ℝ] _)
  let P := piecePolyMap T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) ρ d
  have hcof : ∀ (s : splineSpace T (cloughTocherSplit T) ρ d) (i : Fin 3),
      ∃! Q : MvPolynomial (Fin 2) ℝ,
        Q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - ρ - 1) ∧
        (P i s).1 - (P (i + 2) s).1 = Q * (SimplexSpline.affineToMvPoly (medianLine T i)) ^ (ρ + 1)
      := by
    intro s i
    obtain ⟨F, hFs, hFr, _⟩ := (mem_splineSpace_iff T).mp s.2
    obtain ⟨Q, ⟨hQdeg, hQeq, _⟩, hQuniq⟩ :=
      SimplexSpline.existsUnique_cofactor_of_contDiffOn_piecewise_line hdr
        (medianLine_linear_ne_zero T i) (isOpen_ctVertOpen T i)
        (exists_mem_ctVertOpen_median_zero T i)
        (Submodule.sub_mem _ (P i s).2 (P (i + 2) s).2)
        (((hFr.mono (ctVertOpen_subset_closedSimplex T i)).sub
          ((SimplexSpline.contDiff_polyEval2 (P (i + 2) s).1).of_le le_top).contDiffOn).congr
          fun x hx ↦ by
            have hxT := ctVertOpen_subset_closedSimplex T i hx
            by_cases hm : 0 ≤ medianLine T i x
            · have hp : s.1 ⟨x, hxT⟩ = SimplexSpline.polyEval2 (P i s).1 x :=
                piecePolyMap_eval T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T)
                  s i (ctVertOpen_mem_pos T i hx hm)
              simp only [hm, ↓reduceIte, hFs ⟨x, hxT⟩, hp, map_sub, Pi.sub_apply]
            · have hn : s.1 ⟨x, hxT⟩ = SimplexSpline.polyEval2 (P (i + 2) s).1 x :=
                piecePolyMap_eval T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T)
                  s (i + 2) (ctVertOpen_mem_neg T i hx (not_le.mp hm))
              simp only [hm, ↓reduceIte, hFs ⟨x, hxT⟩, hn, sub_self])
    refine ⟨Q, ⟨hQdeg, hQeq⟩, fun Q' ⟨hQ'deg, hQ'eq⟩ ↦ hQuniq Q' ⟨hQ'deg, hQ'eq, fun x ↦ ?_⟩⟩
    by_cases hm : 0 ≤ medianLine T i x
    · simp only [hm, ↓reduceIte, hQ'eq, SimplexSpline.polyEval2_mul, SimplexSpline.polyEval2_pow,
        SimplexSpline.polyEval2_affineToMvPoly, SimplexSpline.posPow_of_nonneg hm]
    · simp only [hm, ↓reduceIte, SimplexSpline.posPow_of_neg (not_le.mp hm), mul_zero]
  let Qmap : splineSpace T (cloughTocherSplit T) ρ d → Fin 3 →
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - ρ - 1) :=
    fun s i ↦ ⟨(hcof s i).choose, (hcof s i).choose_spec.1.1⟩
  have hQeq : ∀ (s : splineSpace T (cloughTocherSplit T) ρ d) (i : Fin 3),
      (P i s).1 - (P (i + 2) s).1 =
        (Qmap s i).1 * (SimplexSpline.affineToMvPoly (medianLine T i)) ^ (ρ + 1) :=
    fun s i ↦ (hcof s i).choose_spec.1.2
  have hQsyz : ∀ s : splineSpace T (cloughTocherSplit T) ρ d,
      Qmap s ∈ medianSyzygy T ρ (d - ρ - 1) := fun s ↦ by
    rw [mem_medianSyzygy_iff, Fin.sum_univ_three, ← hQeq s 0, ← hQeq s 1, ← hQeq s 2]
    simp only [Fin.isValue, Fin.reduceAdd]
    ring
  have hQadd : ∀ s₁ s₂ i, Qmap (s₁ + s₂) i = Qmap s₁ i + Qmap s₂ i := fun s₁ s₂ i ↦ by
    ext1
    refine (hcof (s₁ + s₂) i).unique (hcof (s₁ + s₂) i).choose_spec.1 ⟨Submodule.add_mem _
      (Qmap s₁ i).2 (Qmap s₂ i).2, ?_⟩
    simp only [map_add, Submodule.coe_add, add_mul]
    linear_combination hQeq s₁ i + hQeq s₂ i
  have hQsmul : ∀ (r : ℝ) s i, Qmap (r • s) i = r • Qmap s i := fun r s i ↦ by
    ext1
    refine (hcof (r • s) i).unique (hcof (r • s) i).choose_spec.1 ⟨Submodule.smul_mem _ r
      (Qmap s i).2, ?_⟩
    simp only [map_smul, Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul]
    linear_combination MvPolynomial.C r * hQeq s i
  let buildPieces : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d ×
      medianSyzygy T ρ (d - ρ - 1) → Fin 3 → MvPolynomial (Fin 2) ℝ :=
    fun ⟨P₀, Q⟩ i ↦ match i with
      | 0 => P₀.1
      | 1 => P₀.1 + (Q.1 1).1 * (SimplexSpline.affineToMvPoly (medianLine T 1)) ^ (ρ + 1)
      | 2 => P₀.1 - (Q.1 0).1 * (SimplexSpline.affineToMvPoly (medianLine T 0)) ^ (ρ + 1)
  have hbuild_deg : ∀ v i, buildPieces v i ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d := by
    rintro ⟨P₀, Q⟩ i
    have hprod_deg : ∀ j : Fin 3,
        (Q.1 j).1 * (SimplexSpline.affineToMvPoly (medianLine T j)) ^ (ρ + 1) ∈
          MvPolynomial.restrictTotalDegree (Fin 2) ℝ d := fun j ↦ by
      rw [MvPolynomial.mem_restrictTotalDegree]
      have hQj := (MvPolynomial.mem_restrictTotalDegree (Fin 2) (d - ρ - 1) (Q.1 j).1).mp (Q.1 j).2
      have hℓj : ((SimplexSpline.affineToMvPoly (medianLine T j)) ^ (ρ + 1)).totalDegree ≤
          ρ + 1 := (MvPolynomial.totalDegree_pow _ _).trans <| by
        have h1 := SimplexSpline.totalDegree_affineToMvPoly_le (medianLine T j)
        exact (Nat.mul_le_mul_left (ρ + 1) h1).trans (by omega)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    fin_cases i
    · exact P₀.2
    · exact Submodule.add_mem _ P₀.2 (hprod_deg 1)
    · exact Submodule.sub_mem _ P₀.2 (hprod_deg 0)
  have hbuild_diff : ∀ v (i : Fin 3),
      buildPieces v i - buildPieces v (i + 2) =
        (v.2.1 i).1 * (SimplexSpline.affineToMvPoly (medianLine T i)) ^ (ρ + 1) := by
    rintro ⟨P₀, Q⟩ i
    have hsyz := (mem_medianSyzygy_iff T).mp Q.2
    rw [Fin.sum_univ_three] at hsyz
    fin_cases i <;> dsimp only [buildPieces, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceAdd]
    · ring
    · ring
    · linear_combination -hsyz
  have hbuild_spline : ∀ v,
      ∃ s : splineSpace T (cloughTocherSplit T) ρ d,
        ∀ i (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ (cloughTocherSplit T i).closedSimplex),
          s.1 ⟨x, cloughTocherSplit_subset_closedSimplex T i hx⟩ =
            SimplexSpline.polyEval2 (buildPieces v i) x := by
    intro v
    classical
    let A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
      (cloughTocherSplit T i).closedSimplex
    let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i ↦
      SimplexSpline.polyEval2 (buildPieces v i)
    have hseg_zero : ∀ (j : Fin 3) {x : EuclideanSpace ℝ (Fin 2)},
        x ∈ segment ℝ (T.points j) (Quadrature.type0Point T) → medianLine T j x = 0 := by
      rintro j x ⟨a, b, _, _, hab, rfl⟩
      rw [show a • T.points j + b • Quadrature.type0Point T =
          AffineMap.lineMap (Quadrature.type0Point T) (T.points j) a by
        rw [AffineMap.lineMap_apply_module, show 1 - a = b by linarith, add_comm]]
      rw [AffineMap.apply_lineMap, medianLine_type0Point, medianLine_point_self]
      simp
    have hinter : ∀ i j, ∀ k ≤ ρ, ∀ x ∈ A i ∩ A j,
        iteratedFDeriv ℝ k (g i) x = iteratedFDeriv ℝ k (g j) x := by
      intro i j k hk x hx
      by_cases hij : i = j
      · subst hij; rfl
      · have hcase : j = i + 2 ∨ i = j + 2 := by
          revert hij; fin_cases i <;> fin_cases j <;> decide
        rcases hcase with rfl | rfl
        · have hℓ0 := hseg_zero i (by
            dsimp only [A] at hx; rwa [cloughTocherSplit_inter_prev T i] at hx :
            x ∈ segment ℝ (T.points i) (Quadrature.type0Point T))
          have hdiff : g i = g (i + 2) +
              SimplexSpline.polyEval2 ((v.2.1 i).1 *
                (SimplexSpline.affineToMvPoly (medianLine T i)) ^ (ρ + 1)) := by
            dsimp only [g]; rw [← hbuild_diff v i, map_sub]; ext y; simp
          rw [hdiff, iteratedFDeriv_add_apply
              ((SimplexSpline.contDiff_polyEval2 _).contDiffAt.of_le le_top)
              ((SimplexSpline.contDiff_polyEval2 _).contDiffAt.of_le le_top),
            iteratedFDeriv_mul_affineToMvPoly_pow_eq_zero (medianLine_linear_ne_zero T i)
              (v.2.1 i).1 hk hℓ0, add_zero]
        · have hℓ0 := hseg_zero j (by
            dsimp only [A] at hx; rw [Set.inter_comm] at hx
            rwa [cloughTocherSplit_inter_prev T j] at hx :
            x ∈ segment ℝ (T.points j) (Quadrature.type0Point T))
          have hdiff : g (j + 2) = g j -
              SimplexSpline.polyEval2 ((v.2.1 j).1 *
                (SimplexSpline.affineToMvPoly (medianLine T j)) ^ (ρ + 1)) := by
            dsimp only [g]; rw [← hbuild_diff v j, map_sub]; ext y; simp
          rw [hdiff, iteratedFDeriv_sub_apply
              ((SimplexSpline.contDiff_polyEval2 _).contDiffAt.of_le le_top)
              ((SimplexSpline.contDiff_polyEval2 _).contDiffAt.of_le le_top),
            iteratedFDeriv_mul_affineToMvPoly_pow_eq_zero (medianLine_linear_ne_zero T j)
              (v.2.1 j).1 hk hℓ0, sub_zero]
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      if hx : ∃ i : Fin 3, x ∈ A i then g (Classical.choose hx) x else 0
    have hF_agree : ∀ i, ∀ x ∈ A i, F x = g i x := fun i x hx ↦ by
      have hex : ∃ j : Fin 3, x ∈ A j := ⟨i, hx⟩
      simp only [F, hex, ↓reduceDIte]
      have h0 := hinter (Classical.choose hex) i 0 (Nat.zero_le ρ) x ⟨Classical.choose_spec hex, hx⟩
      simpa [iteratedFDeriv_zero_eq_comp] using congrArg (fun m ↦ m Fin.elim0) h0
    have hF_cd : ContDiffOn ℝ ρ F T.closedSimplex := by
      rw [← triDomain_cloughTocherSplit T]
      exact contDiffOn_of_piecewise_closed A
        (fun i ↦ (cloughTocherSplit T i).isClosed_closedSimplex) ρ F g
        (fun i ↦ (SimplexSpline.contDiff_polyEval2 _).of_le le_top) hF_agree hinter
    refine ⟨⟨fun x ↦ F x.1, (mem_splineSpace_iff T).mpr ⟨F, fun _ ↦ rfl, hF_cd, fun i ↦
      ⟨g i, SimplexSpline.mem_polyFun2_iff.mpr ⟨buildPieces v i, hbuild_deg v i, rfl⟩,
        hF_agree i⟩⟩⟩, fun i x hx ↦ hF_agree i x hx⟩
  exact
    { toFun := fun s ↦ (P 0 s, ⟨Qmap s, hQsyz s⟩)
      map_add' := fun s₁ s₂ ↦ Prod.ext (map_add (P 0) s₁ s₂)
        (Subtype.ext (funext (hQadd s₁ s₂)))
      map_smul' := fun r s ↦ Prod.ext (map_smul (P 0) r s)
        (Subtype.ext (funext (hQsmul r s)))
      invFun := fun v ↦ (hbuild_spline v).choose
      left_inv := fun s ↦ by
        let s' := (hbuild_spline (P 0 s, ⟨Qmap s, hQsyz s⟩)).choose
        have hs' := (hbuild_spline (P 0 s, ⟨Qmap s, hQsyz s⟩)).choose_spec
        refine sub_eq_zero.mp (eq_zero_of_piecePolyMap_eq_zero T (cloughTocherSplit T)
          (triDomain_cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) fun i ↦ ?_)
        ext1
        refine SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
          (isOpen_openSimplex_triangle (cloughTocherSplit T i))
          (openSimplex_nonempty_triangle (cloughTocherSplit T i)) fun x hx ↦ ?_
        have hxc := (cloughTocherSplit T i).openSimplex_subset_closedSimplex hx
        have hev' : s'.1 ⟨x, cloughTocherSplit_subset_closedSimplex T i hxc⟩ =
            SimplexSpline.polyEval2 (P i s').1 x :=
          piecePolyMap_eval T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T)
            s' i hxc
        have hev : s.1 ⟨x, cloughTocherSplit_subset_closedSimplex T i hxc⟩ =
            SimplexSpline.polyEval2 (P i s).1 x :=
          piecePolyMap_eval T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T)
            s i hxc
        have hpi : buildPieces (P 0 s, ⟨Qmap s, hQsyz s⟩) i = (P i s).1 := by
          have hq1 := hQeq s 1
          have hq0 := hQeq s 0
          simp only [Fin.isValue, Fin.reduceAdd] at hq1 hq0
          fin_cases i
          · rfl
          · change (P 0 s).1 + (Qmap s 1).1 *
                SimplexSpline.affineToMvPoly (medianLine T 1) ^ (ρ + 1) = (P 1 s).1
            linear_combination -hq1
          · change (P 0 s).1 - (Qmap s 0).1 *
                SimplexSpline.affineToMvPoly (medianLine T 0) ^ (ρ + 1) = (P 2 s).1
            linear_combination hq0
        change SimplexSpline.polyEval2 (P i (s' - s)).1 x = 0
        rw [map_sub, Submodule.coe_sub, map_sub, Pi.sub_apply, ← hev', ← hev, hs' i x hxc, hpi,
          hev, sub_self]
      right_inv := fun v ↦ by
        let s := (hbuild_spline v).choose
        have hs := (hbuild_spline v).choose_spec
        have hPs : ∀ i : Fin 3, (P i s).1 = buildPieces v i := fun i ↦ by
          refine sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
            (isOpen_openSimplex_triangle (cloughTocherSplit T i))
            (openSimplex_nonempty_triangle (cloughTocherSplit T i)) fun x hx ↦ ?_
          have hxc := (cloughTocherSplit T i).openSimplex_subset_closedSimplex hx
          have hev : s.1 ⟨x, cloughTocherSplit_subset_closedSimplex T i hxc⟩ =
              SimplexSpline.polyEval2 (P i s).1 x :=
            piecePolyMap_eval T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T)
              s i hxc
          rw [map_sub, Pi.sub_apply, ← hev, hs i x hxc, sub_self]
        refine Prod.ext (Subtype.ext (hPs 0)) (Subtype.ext (funext fun i ↦ Subtype.ext ?_))
        refine (hcof s i).unique (hcof s i).choose_spec.1 ⟨(v.2.1 i).2, ?_⟩
        rw [hPs i, hPs (i + 2), hbuild_diff v i] }

/-- `ctSplineSpace T ρ d` is finite-dimensional over `ℝ` for all `ρ, d : ℕ`. -/
instance instModuleFiniteCtSplineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ρ d : ℕ) : Module.Finite ℝ (ctSplineSpace T ρ d) := by
  by_cases hdr : ρ < d
  · exact Module.Finite.equiv (ctSplineEquiv T hdr).symm
  · rw [ctSplineSpace_eq_polyOnTriangle_of_le T (not_lt.mp hdr)]
    infer_instance

private lemma ct_dim_combinatorial_identity (ρ K : ℕ) :
    (ρ + K + 2).choose 2 + ∑ m ∈ Finset.range K, (2 * (m + 1) - (ρ + 1)) =
      (ρ + 2).choose 2 + 3 * (K + 1).choose 2 +
        ∑ j ∈ Finset.Icc 1 K, ((ρ + 1) - 2 * j) := by
  have hchoose : ∀ n : ℕ, (n + 1).choose 2 = n.choose 2 + n := fun n ↦ by
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
  induction K with
  | zero => simp
  | succ k ih =>
    have hIcc_succ : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc_succ, Finset.sum_insert hnotmem, Finset.sum_range_succ,
      show ρ + (k + 1) + 2 = (ρ + k + 2) + 1 by omega,
      hchoose (ρ + k + 2), hchoose (k + 1)]
    omega

/-- Exact dimension of `ctSplineSpace T ρ d` for `0 ≤ ρ < d` in `ℕ`. -/
theorem finrank_ctSplineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {ρ d : ℕ}
    (hdr : ρ < d) :
    Module.finrank ℝ (ctSplineSpace T ρ d) =
      (ρ + 2).choose 2 + 3 * (d - ρ + 1).choose 2 +
        ∑ j ∈ Finset.Icc 1 (d - ρ), ((ρ + 1) - 2 * j) := by
  rw [(ctSplineEquiv T hdr).finrank_eq, Module.finrank_prod,
    TauCeti.finrank_restrictTotalDegree, Fintype.card_fin,
    finrank_medianSyzygy, show d - ρ - 1 + 1 = d - ρ by omega,
    show d + 2 = ρ + (d - ρ) + 2 by omega]
  exact ct_dim_combinatorial_identity ρ (d - ρ)

/-- Exact `ℤ`-valued dimension formula for `ctSplineSpace T ρ d` (`0 ≤ ρ < d`) using explicit
`max ((ρ : ℤ) + 1 - 2 * j) 0` without truncated natural subtraction. -/
theorem finrank_ctSplineSpace_int (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {ρ d : ℕ}
    (hdr : ρ < d) :
    (Module.finrank ℝ (ctSplineSpace T ρ d) : ℤ) =
      ((ρ + 2).choose 2 : ℤ) + 3 * ((d - ρ + 1).choose 2 : ℤ) +
        ∑ j ∈ Finset.Icc 1 (d - ρ), max ((ρ : ℤ) + 1 - 2 * (j : ℤ)) 0 := by
  rw [finrank_ctSplineSpace T hdr]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  omega

/-- Smoothness collapse $\mathbb{S}^{2r}_{3r}(\Delta_{\mathrm{CT}}) = \mathbb{P}_{3r}(T)$ for all
`r : ℕ`, together with $\dim \mathbb{S}^{2r}_{3r}(\Delta_{\mathrm{CT}}) = \dim \mathbb{P}_{3r}(T)$.
-/
theorem ctSplineSpace_eq_polyOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (r : ℕ) : ctSplineSpace T (2 * r) (3 * r) = polyOnTriangle T (3 * r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ctSplineSpace_eq_polyOnTriangle_of_le T le_rfl
  · have hle : polyOnTriangle T (3 * r) ≤ ctSplineSpace T (2 * r) (3 * r) := by
      rw [ctSplineSpace_def]
      exact polyOnTriangle_le_splineSpace T (cloughTocherSplit T) (2 * r) (3 * r)
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    rw [(ctSplineEquiv T (by omega : 2 * r < 3 * r)).finrank_eq, Module.finrank_prod,
      TauCeti.finrank_restrictTotalDegree, Fintype.card_fin,
      finrank_polyOnTriangle, finrank_medianSyzygy]
    have hz : ∑ m ∈ Finset.range (3 * r - 2 * r - 1 + 1), (2 * (m + 1) - (2 * r + 1)) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by rw [Finset.mem_range] at hm; omega
    rw [hz, add_zero]

/-- Maximal nontrivial smoothness dimension on $\Delta_{\mathrm{CT}}$: for every `r ≥ 1`,
$\dim \mathbb{S}^{2r-1}_{3r}(\Delta_{\mathrm{CT}}) = \dim \mathbb{P}_{3r}(T) + 2$. -/
theorem finrank_ctSplineSpace_maxSmooth (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank ℝ (ctSplineSpace T (2 * r - 1) (3 * r)) =
      Module.finrank ℝ (polyOnTriangle T (3 * r)) + 2 := by
  rw [(ctSplineEquiv T (by omega : 2 * r - 1 < 3 * r)).finrank_eq, Module.finrank_prod,
    TauCeti.finrank_restrictTotalDegree, Fintype.card_fin,
    finrank_polyOnTriangle, finrank_medianSyzygy,
    show 3 * r - (2 * r - 1) - 1 + 1 = r + 1 by omega, Finset.sum_range_succ]
  have hz : ∑ m ∈ Finset.range r, (2 * (m + 1) - (2 * r - 1 + 1)) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by rw [Finset.mem_range] at hm; omega
  rw [hz, zero_add, show 2 * (r + 1) - (2 * r - 1 + 1) = 2 by omega]

/-- Explicit dimensions of $\mathbb{S}^{2r-1}_{3r}(\Delta_{\mathrm{CT}})$ for $r = 1, 2, 3$:
$12, 30, 57$. -/
theorem finrank_ctSplineSpace_examples (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Module.finrank ℝ (ctSplineSpace T 1 3) = 12 ∧
    Module.finrank ℝ (ctSplineSpace T 3 6) = 30 ∧
    Module.finrank ℝ (ctSplineSpace T 5 9) = 57 := by
  have h1 := finrank_ctSplineSpace_maxSmooth T (le_refl 1)
  have h2 := finrank_ctSplineSpace_maxSmooth T (by norm_num : 1 ≤ 2)
  have h3 := finrank_ctSplineSpace_maxSmooth T (by norm_num : 1 ≤ 3)
  rw [finrank_polyOnTriangle] at h1 h2 h3
  exact ⟨by rw [h1]; decide, by rw [h2]; decide, by rw [h3]; decide⟩

end CloughTocherDimension


end Papers.arxiv_2412_06678
