module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Riley Casper, Milen Yakimov, "The
   restricted discrete Fourier transform", arXiv:2407.20379, https://arxiv.org/abs/2407.20379.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20379.SpectralDecomposition
public import Papers.arxiv_2407_20379.ExtremalBasis

import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Spectral Separation for the Restricted Discrete Fourier Transform

Formalizes Section 4 of W. Riley Casper and Milen Yakimov, *"The restricted discrete Fourier
transform"* (`arXiv:2407.20379`):

- **Lemma 4.1 (`jOp_extremalBasisVec`, `jRestrictedExtremalMatrix_repr`)**: Explicit tridiagonal
  matrix representation of `J|_{𝒞_a}` in the extremal basis `{ξ^{-k x} ψ_a(x)}_{k=0}^{r-1}`,
  with subdiagonal `\widetilde{A}(k)` and superdiagonal `\widetilde{C}(k)` (including an explicit
  counterexample `jRestrictedExtremalMatrix_erratum_counterexample` at `N = 6, a = 2` documenting
  the transpose orientation in the printed display of equation (4.1)).
- **Proposition 4.2 (`simple_eigenvalue_bounds`, `JOrthonormalEigenbasis.simpleEig_bounds`)**:
  Gershgorin circle bounds after diagonal symmetrization for the simple eigenvalues `μ_k` in the
  regime `(N - 1) / 4 ≤ a < (N - 1) / 2`.
- **Proposition 4.3 (`double_eigenvalue_bounds`, `JOrthonormalEigenbasis.doubleEig_bounds`)**:
  Gershgorin circle bounds for the double eigenvalues `ν_j`.
- **Spectral Theorem (e) (`spectral_separation`)**: Strict spectral separation
  `ν_j ≤ 2 cos(π / N) + 4 cos(π(2a+1) / N) ≤ μ_k` between double and simple eigenvalues.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2407_20379

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix ZMod

private lemma jCoeffA_eq (N a : ℕ) (x : ZMod N) :
    jCoeffA N a x =
      Real.cos (Real.pi * (2 * (x.val : ℝ) + 1) / (N : ℝ)) -
        Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) := rfl

private lemma jCoeffB_eq (N a : ℕ) (x : ZMod N) :
    jCoeffB N a x =
      -2 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) *
        Real.cos (2 * Real.pi * (x.val : ℝ) / (N : ℝ)) := rfl

private lemma jMatrix_eq (N a : ℕ) (x y : ZMod N) :
    jMatrix N a x y =
      (if y = x + 1 then jCoeffA N a x else 0) +
        (if y = x then jCoeffB N a x else 0) +
        (if y = x - 1 then jCoeffA N a (x - 1) else 0) := rfl

private lemma extremalBasisVec_eq (N a k : ℕ) [NeZero N] (x : ZMod N) :
    extremalBasisVec N a k x = ZMod.stdAddChar (-((k : ZMod N) * x)) * psiFunc N a x := rfl

private lemma complEmbed_eq (N a : ℕ) (i : Fin (N - (2 * a + 1))) :
    complEmbed N a i = Int.cast ((a : ℤ) + 1 + (i : ℤ)) := rfl

private lemma jIntervalComplMatrix_eq (N a : ℕ) (r c : Fin (N - (2 * a + 1))) :
    jIntervalComplMatrix N a r c = jMatrix N a (complEmbed N a r) (complEmbed N a c) := rfl

/-! ### Action of `J` on the Extremal Basis and Matrix Representation (Lemma 4.1) -/

section ExtremalMatrix

/-- Subdiagonal tridiagonal coefficient `\widetilde{A}(y)` of `J|_{𝒞_a}` in the extremal basis
(Lemma 4.1). -/
noncomputable def jExtremalCoeffA (N a y : ℕ) : ℝ :=
  -(Real.cos (Real.pi * (2 * (y : ℝ) - 2 * (a : ℝ) + 1 -
      ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ)) +
    Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)))

/-- Diagonal tridiagonal coefficient `\widetilde{B}(y)` of `J|_{𝒞_a}` in the extremal basis
(Lemma 4.1). -/
noncomputable def jExtremalCoeffB (N a y : ℕ) : ℝ :=
  2 * Real.cos (Real.pi * (2 * (y : ℝ) + 1 -
      ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ))

/-- Superdiagonal tridiagonal coefficient `\widetilde{C}(y)` of `J|_{𝒞_a}` in the extremal basis
(Lemma 4.1). -/
noncomputable def jExtremalCoeffC (N a y : ℕ) : ℝ :=
  -(Real.cos (Real.pi * (2 * (y : ℝ) + 2 * (a : ℝ) + 1 -
      ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ)) +
    Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)))

/-- Boundary vanishing `\widetilde{C}(0) = 0`. -/
theorem jExtremalCoeffC_zero (N a : ℕ) [NeZero N] :
    jExtremalCoeffC N a 0 = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [jExtremalCoeffC, Nat.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast]
  have harg :
      Real.pi * (2 * 0 + 2 * (a : ℝ) + 1 - (4 * (a : ℝ) + 2 - (N : ℝ))) / (N : ℝ) =
        Real.pi - Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ) := by
    field_simp; ring
  rw [harg, Real.cos_pi_sub, neg_add_cancel, neg_zero]

/-- Boundary vanishing `\widetilde{A}(r - 1) = 0` where `r = 4a + 2 - N > 0`. -/
theorem jExtremalCoeffA_top {N a : ℕ} [NeZero N] (hr : 0 < 4 * a + 2 - N) :
    jExtremalCoeffA N a (4 * a + 2 - N - 1) = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hrR : ((4 * a + 2 - N - 1 : ℕ) : ℝ) = 4 * (a : ℝ) + 2 - (N : ℝ) - 1 := by
    have h1 : (4 * a + 2 - N - 1 : ℕ) + 1 + N = 4 * a + 2 := by omega
    have h2 : (((4 * a + 2 - N - 1 : ℕ) : ℝ) + 1 + (N : ℝ)) = 4 * (a : ℝ) + 2 := by
      exact_mod_cast h1
    linarith
  simp only [jExtremalCoeffA, hrR, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast]
  have harg :
      Real.pi * (2 * (4 * (a : ℝ) + 2 - (N : ℝ) - 1) - 2 * (a : ℝ) + 1 -
          (4 * (a : ℝ) + 2 - (N : ℝ))) / (N : ℝ) =
        Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ) - Real.pi := by
    field_simp; ring
  rw [harg, Real.cos_sub_pi, neg_add_cancel, neg_zero]

private lemma jCoeffA_intCast_eq_two_mul_sin (N a : ℕ) [NeZero N] (j : ℤ) :
    jCoeffA N a (Int.cast j) =
      2 * Real.sin (Real.pi * ((j : ℝ) + (a : ℝ) + 1) / (N : ℝ)) *
        Real.sin (Real.pi * ((a : ℝ) - (j : ℝ)) / (N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [jCoeffA_eq]
  obtain ⟨q, hq⟩ := zmod_val_eq_add_mul N j
  have hqR : (((Int.cast j : ZMod N).val : ℕ) : ℝ) = (j : ℝ) + (N : ℝ) * (q : ℝ) := by
    exact_mod_cast hq
  rw [hqR]
  have harg :
      Real.pi * (2 * ((j : ℝ) + (N : ℝ) * (q : ℝ)) + 1) / (N : ℝ) =
        Real.pi * (2 * (j : ℝ) + 1) / (N : ℝ) + (q : ℤ) * (2 * Real.pi) := by
    field_simp; ring
  rw [harg, Real.cos_add_int_mul_two_pi]
  set α : ℝ := Real.pi * ((j : ℝ) + (a : ℝ) + 1) / (N : ℝ)
  set β : ℝ := Real.pi * ((a : ℝ) - (j : ℝ)) / (N : ℝ)
  have h1 : Real.pi * (2 * (j : ℝ) + 1) / (N : ℝ) = α - β := by
    simp only [α, β]; field_simp; ring
  have h2 : Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ) = α + β := by
    simp only [α, β]; field_simp; ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

private lemma jCoeffA_mul_psiFunc_succ {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    {j : ℤ} (hj_lo : -(a : ℤ) ≤ j) (hj_hi : j ≤ (a : ℤ)) :
    (jCoeffA N a (Int.cast j) : ℂ) * psiFunc N a (Int.cast (j + 1)) =
      2 * Complex.exp (Real.pi * Complex.I *
          ((4 * (a : ℤ) + 2 - (N : ℤ) - 1 : ℤ) : ℂ) / (N : ℂ)) *
        ((Real.sin (Real.pi * ((a : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ) ^ 2) *
        psiFunc N a (Int.cast j) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases eq_or_lt_of_le hj_hi with rfl | hlt
  · have hja : (Int.cast (a : ℤ) : ZMod N) = (a : ZMod N) := Int.cast_natCast a
    rw [hja, jCoeffA_at_a N a ha, Complex.ofReal_zero, zero_mul]
    simp
  · rw [jCoeffA_intCast_eq_two_mul_sin N a j,
      psiFunc_intCast ha (by omega : -(a : ℤ) ≤ j + 1) (by omega : j + 1 ≤ (a : ℤ)),
      psiFunc_intCast ha hj_lo hj_hi]
    set m : ℕ := N - 2 * a - 1
    have hprod_eq :
        (Real.sin (Real.pi * ((j : ℝ) + (a : ℝ) + 1) / (N : ℝ)) : ℂ) *
          (∏ k ∈ Finset.Icc 1 m,
            (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - ((j + 1 : ℤ) : ℝ)) / (N : ℝ)) : ℂ)) =
        (Real.sin (Real.pi * ((a : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ) *
          (∏ k ∈ Finset.Icc 1 m,
            (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ)) := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm1
      · simp only [hm0, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.prod_empty, mul_one]
        have hN2a : (N : ℝ) = 2 * (a : ℝ) + 1 := by
          have h1 : N = 2 * a + 1 := by omega
          exact_mod_cast h1
        have harg :
            Real.pi * ((j : ℝ) + (a : ℝ) + 1) / (N : ℝ) =
              Real.pi - Real.pi * ((a : ℝ) - (j : ℝ)) / (N : ℝ) := by
          rw [hN2a]; field_simp; ring
        congr 1
        exact_mod_cast (by rw [harg, Real.sin_pi_sub] :
          Real.sin (Real.pi * ((j : ℝ) + (a : ℝ) + 1) / (N : ℝ)) =
            Real.sin (Real.pi * ((a : ℝ) - (j : ℝ)) / (N : ℝ)))
      · have hprod_j :
            (∏ k ∈ Finset.Icc 1 m,
                (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ)) =
              (∏ k ∈ Finset.Icc 1 (m - 1),
                (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ)) *
              (Real.sin (Real.pi * ((j : ℝ) + (a : ℝ) + 1) / (N : ℝ)) : ℂ) := by
          have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]
          congr 1
          have hmR : ((m : ℕ) : ℝ) = (N : ℝ) - 2 * (a : ℝ) - 1 := by
            have h1 : m + (2 * a + 1) = N := by omega
            have h2 : (m : ℝ) + (2 * (a : ℝ) + 1) = (N : ℝ) := by exact_mod_cast h1
            linarith
          have harg :
              Real.pi * ((a : ℝ) + (m : ℝ) - (j : ℝ)) / (N : ℝ) =
                Real.pi - Real.pi * ((j : ℝ) + (a : ℝ) + 1) / (N : ℝ) := by
            rw [hmR]; field_simp; ring
          congr 1
          exact_mod_cast (by rw [harg, Real.sin_pi_sub] :
            Real.sin (Real.pi * ((a : ℝ) + (m : ℝ) - (j : ℝ)) / (N : ℝ)) =
              Real.sin (Real.pi * ((j : ℝ) + (a : ℝ) + 1) / (N : ℝ)))
        have hprod_j1 :
            (∏ k ∈ Finset.Icc 1 m,
                (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - ((j + 1 : ℤ) : ℝ)) / (N : ℝ)) : ℂ)) =
              (Real.sin (Real.pi * ((a : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ) *
              (∏ k ∈ Finset.Icc 1 (m - 1),
                (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ)) := by
          have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.prod_insert (by simp)]
          congr 1
          · congr 2; push_cast; ring_nf
          · refine Finset.prod_bij (fun k _ ↦ k - 1)
              (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
              (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
              (fun b hb ↦ ⟨b + 1, by simp only [Finset.mem_Icc] at hb ⊢; omega, by omega⟩)
              (fun k hk ↦ by
                simp only [Finset.mem_Icc] at hk
                have hkR : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                  have : (k - 1 : ℕ) + 1 = k := by omega
                  have h2 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
                  linarith
                congr 2; rw [hkR]; push_cast; ring_nf)
        rw [hprod_j, hprod_j1]
        ring
    set rC : ℂ := ((4 * (a : ℤ) + 2 - (N : ℤ) - 1 : ℤ) : ℂ)
    have hexp :
        Complex.exp (Real.pi * Complex.I * rC * ((j + 1 : ℤ) : ℂ) / (N : ℂ)) =
          Complex.exp (Real.pi * Complex.I * rC / (N : ℂ)) *
            Complex.exp (Real.pi * Complex.I * rC * (j : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [hexp]
    calc
      ((2 * Real.sin (Real.pi * ((j : ℝ) + (a : ℝ) + 1) / (N : ℝ)) *
          Real.sin (Real.pi * ((a : ℝ) - (j : ℝ)) / (N : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (Real.pi * Complex.I * rC / (N : ℂ)) *
            Complex.exp (Real.pi * Complex.I * rC * (j : ℂ) / (N : ℂ)) *
            ∏ k ∈ Finset.Icc 1 m,
              (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - ((j + 1 : ℤ) : ℝ)) / (N : ℝ)) : ℂ)) =
        2 * (Real.sin (Real.pi * ((a : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ) *
          Complex.exp (Real.pi * Complex.I * rC / (N : ℂ)) *
          Complex.exp (Real.pi * Complex.I * rC * (j : ℂ) / (N : ℂ)) *
          ((Real.sin (Real.pi * ((j : ℝ) + (a : ℝ) + 1) / (N : ℝ)) : ℂ) *
            ∏ k ∈ Finset.Icc 1 m,
              (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - ((j + 1 : ℤ) : ℝ)) / (N : ℝ)) : ℂ)) := by
        push_cast; ring
      _ = 2 * (Real.sin (Real.pi * ((a : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ) *
          Complex.exp (Real.pi * Complex.I * rC / (N : ℂ)) *
          Complex.exp (Real.pi * Complex.I * rC * (j : ℂ) / (N : ℂ)) *
          ((Real.sin (Real.pi * ((a : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ) *
            ∏ k ∈ Finset.Icc 1 m,
              (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ)) := by
        rw [hprod_eq]
      _ = _ := by ring

private lemma jCoeffA_mul_psiFunc_pred {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    {j : ℤ} (hj_lo : -(a : ℤ) ≤ j) (hj_hi : j ≤ (a : ℤ)) :
    (jCoeffA N a (Int.cast (j - 1)) : ℂ) * psiFunc N a (Int.cast (j - 1)) =
      2 * Complex.exp (-Real.pi * Complex.I *
          ((4 * (a : ℤ) + 2 - (N : ℤ) - 1 : ℤ) : ℂ) / (N : ℂ)) *
        ((Real.sin (Real.pi * ((a : ℝ) + (j : ℝ)) / (N : ℝ)) : ℂ) ^ 2) *
        psiFunc N a (Int.cast j) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases eq_or_lt_of_le hj_lo with rfl | hgt
  · have hja : (Int.cast (-(a : ℤ) - 1) : ZMod N) = -(a : ZMod N) - 1 := by push_cast; ring
    rw [hja, jCoeffA_at_neg_a_sub_one N a, Complex.ofReal_zero, zero_mul]
    simp
  · rw [jCoeffA_intCast_eq_two_mul_sin N a (j - 1),
      psiFunc_intCast ha (by omega : -(a : ℤ) ≤ j - 1) (by omega : j - 1 ≤ (a : ℤ)),
      psiFunc_intCast ha hj_lo hj_hi]
    set m : ℕ := N - 2 * a - 1
    have hprod_eq :
        (Real.sin (Real.pi * ((a : ℝ) - ((j - 1 : ℤ) : ℝ)) / (N : ℝ)) : ℂ) *
          (∏ k ∈ Finset.Icc 1 m,
            (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - ((j - 1 : ℤ) : ℝ)) / (N : ℝ)) : ℂ)) =
        (Real.sin (Real.pi * ((a : ℝ) + (j : ℝ)) / (N : ℝ)) : ℂ) *
          (∏ k ∈ Finset.Icc 1 m,
            (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ)) := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm1
      · simp only [hm0, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.prod_empty, mul_one]
        have hN2a : (N : ℝ) = 2 * (a : ℝ) + 1 := by
          have h1 : N = 2 * a + 1 := by omega
          exact_mod_cast h1
        have harg :
            Real.pi * ((a : ℝ) - ((j - 1 : ℤ) : ℝ)) / (N : ℝ) =
              Real.pi - Real.pi * ((a : ℝ) + (j : ℝ)) / (N : ℝ) := by
          rw [hN2a]; push_cast; field_simp; ring
        congr 1
        exact_mod_cast (by rw [harg, Real.sin_pi_sub] :
          Real.sin (Real.pi * ((a : ℝ) - ((j - 1 : ℤ) : ℝ)) / (N : ℝ)) =
            Real.sin (Real.pi * ((a : ℝ) + (j : ℝ)) / (N : ℝ)))
      · have hprod_j :
            (∏ k ∈ Finset.Icc 1 m,
                (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ)) =
              (Real.sin (Real.pi * ((a : ℝ) + 1 - (j : ℝ)) / (N : ℝ)) : ℂ) *
              (∏ k ∈ Finset.Icc 1 (m - 1),
                (Real.sin (Real.pi * ((a : ℝ) + ((k + 1 : ℕ) : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ)) := by
          have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.prod_insert (by simp)]
          congr 1
          · congr 2; push_cast; ring_nf
          · refine Finset.prod_bij (fun k _ ↦ k - 1)
              (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
              (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
              (fun b hb ↦ ⟨b + 1, by simp only [Finset.mem_Icc] at hb ⊢; omega, by omega⟩)
              (fun k hk ↦ by
                simp only [Finset.mem_Icc] at hk
                have hk1 : k - 1 + 1 = k := by omega
                rw [hk1])
        have hprod_j1 :
            (∏ k ∈ Finset.Icc 1 m,
                (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - ((j - 1 : ℤ) : ℝ)) / (N : ℝ)) : ℂ)) =
              (∏ k ∈ Finset.Icc 1 (m - 1),
                (Real.sin (Real.pi * ((a : ℝ) + ((k + 1 : ℕ) : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ)) *
              (Real.sin (Real.pi * ((a : ℝ) + (j : ℝ)) / (N : ℝ)) : ℂ) := by
          have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun k _ ↦ ?_
            congr 2; push_cast; ring
          · have hmR : ((m : ℕ) : ℝ) = (N : ℝ) - 2 * (a : ℝ) - 1 := by
              have h1 : m + (2 * a + 1) = N := by omega
              have h2 : (m : ℝ) + (2 * (a : ℝ) + 1) = (N : ℝ) := by exact_mod_cast h1
              linarith
            have harg :
                Real.pi * ((a : ℝ) + (m : ℝ) - ((j - 1 : ℤ) : ℝ)) / (N : ℝ) =
                  Real.pi - Real.pi * ((a : ℝ) + (j : ℝ)) / (N : ℝ) := by
              rw [hmR]; push_cast; field_simp; ring
            congr 1
            exact_mod_cast (by rw [harg, Real.sin_pi_sub] :
              Real.sin (Real.pi * ((a : ℝ) + (m : ℝ) - ((j - 1 : ℤ) : ℝ)) / (N : ℝ)) =
                Real.sin (Real.pi * ((a : ℝ) + (j : ℝ)) / (N : ℝ)))
        have hsin_step :
            Real.sin (Real.pi * ((a : ℝ) - ((j - 1 : ℤ) : ℝ)) / (N : ℝ)) =
              Real.sin (Real.pi * ((a : ℝ) + 1 - (j : ℝ)) / (N : ℝ)) := by
          congr 1; push_cast; ring
        rw [hprod_j, hprod_j1, hsin_step]
        ring
    set rC : ℂ := ((4 * (a : ℤ) + 2 - (N : ℤ) - 1 : ℤ) : ℂ)
    have hexp :
        Complex.exp (Real.pi * Complex.I * rC * ((j - 1 : ℤ) : ℂ) / (N : ℂ)) =
          Complex.exp (-Real.pi * Complex.I * rC / (N : ℂ)) *
            Complex.exp (Real.pi * Complex.I * rC * (j : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    have hsin1 :
        Real.pi * (((j - 1 : ℤ) : ℝ) + (a : ℝ) + 1) / (N : ℝ) =
          Real.pi * ((a : ℝ) + (j : ℝ)) / (N : ℝ) := by
      push_cast; ring_nf
    rw [hexp, hsin1]
    calc
      ((2 * Real.sin (Real.pi * ((a : ℝ) + (j : ℝ)) / (N : ℝ)) *
          Real.sin (Real.pi * ((a : ℝ) - ((j - 1 : ℤ) : ℝ)) / (N : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (-Real.pi * Complex.I * rC / (N : ℂ)) *
            Complex.exp (Real.pi * Complex.I * rC * (j : ℂ) / (N : ℂ)) *
            ∏ k ∈ Finset.Icc 1 m,
              (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - ((j - 1 : ℤ) : ℝ)) / (N : ℝ)) : ℂ)) =
        2 * (Real.sin (Real.pi * ((a : ℝ) + (j : ℝ)) / (N : ℝ)) : ℂ) *
          Complex.exp (-Real.pi * Complex.I * rC / (N : ℂ)) *
          Complex.exp (Real.pi * Complex.I * rC * (j : ℂ) / (N : ℂ)) *
          ((Real.sin (Real.pi * ((a : ℝ) - ((j - 1 : ℤ) : ℝ)) / (N : ℝ)) : ℂ) *
            ∏ k ∈ Finset.Icc 1 m,
              (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - ((j - 1 : ℤ) : ℝ)) / (N : ℝ)) : ℂ)) := by
        push_cast; ring
      _ = 2 * (Real.sin (Real.pi * ((a : ℝ) + (j : ℝ)) / (N : ℝ)) : ℂ) *
          Complex.exp (-Real.pi * Complex.I * rC / (N : ℂ)) *
          Complex.exp (Real.pi * Complex.I * rC * (j : ℂ) / (N : ℂ)) *
          ((Real.sin (Real.pi * ((a : ℝ) + (j : ℝ)) / (N : ℝ)) : ℂ) *
            ∏ k ∈ Finset.Icc 1 m,
              (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ)) := by
        rw [hprod_eq]
      _ = _ := by ring

private lemma trig_action_identity (θ α β γ : ℝ) :
    2 * Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sin ((α - β) / 2) : ℂ) ^ 2) -
      2 * (Real.cos γ : ℂ) * (Real.cos β : ℂ) +
      2 * Complex.exp (-(θ : ℂ) * Complex.I) * ((Real.sin ((α + β) / 2) : ℂ) ^ 2) =
    -((Real.cos (θ + α) : ℂ) + (Real.cos γ : ℂ)) * Complex.exp (-(β : ℂ) * Complex.I) +
      2 * (Real.cos θ : ℂ) -
      ((Real.cos (θ - α) : ℂ) + (Real.cos γ : ℂ)) * Complex.exp ((β : ℂ) * Complex.I) := by
  have hsin_m : (Real.sin ((α - β) / 2) : ℂ) ^ 2 = (1 - (Real.cos (α - β) : ℂ)) / 2 := by
    have hs : Real.sin ((α - β) / 2) ^ 2 = (1 - Real.cos (α - β)) / 2 := by
      rw [Real.sin_sq_eq_half_sub]; ring_nf
    exact_mod_cast hs
  have hsin_p : (Real.sin ((α + β) / 2) : ℂ) ^ 2 = (1 - (Real.cos (α + β) : ℂ)) / 2 := by
    have hs : Real.sin ((α + β) / 2) ^ 2 = (1 - Real.cos (α + β)) / 2 := by
      rw [Real.sin_sq_eq_half_sub]; ring_nf
    exact_mod_cast hs
  have hexp_pos (x : ℝ) : Complex.exp ((x : ℂ) * Complex.I) =
      Complex.cos x + Complex.sin x * Complex.I := by
    rw [Complex.exp_mul_I]
  have hexp_neg (x : ℝ) : Complex.exp (-(x : ℂ) * Complex.I) =
      Complex.cos x - Complex.sin x * Complex.I := by
    rw [Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg, neg_mul]
  rw [hsin_m, hsin_p, hexp_pos θ, hexp_neg θ, hexp_neg β, hexp_pos β]
  simp only [Complex.ofReal_cos]
  have hcm : Complex.cos ((α : ℂ) - (β : ℂ)) =
      Complex.cos α * Complex.cos β + Complex.sin α * Complex.sin β := Complex.cos_sub _ _
  have hcp : Complex.cos ((α : ℂ) + (β : ℂ)) =
      Complex.cos α * Complex.cos β - Complex.sin α * Complex.sin β := Complex.cos_add _ _
  have hta : Complex.cos ((θ : ℂ) + (α : ℂ)) =
      Complex.cos θ * Complex.cos α - Complex.sin θ * Complex.sin α := Complex.cos_add _ _
  have htm : Complex.cos ((θ : ℂ) - (α : ℂ)) =
      Complex.cos θ * Complex.cos α + Complex.sin θ * Complex.sin α := Complex.cos_sub _ _
  have hof1 : ((α - β : ℝ) : ℂ) = (α : ℂ) - (β : ℂ) := Complex.ofReal_sub _ _
  have hof2 : ((α + β : ℝ) : ℂ) = (α : ℂ) + (β : ℂ) := Complex.ofReal_add _ _
  have hof3 : ((θ + α : ℝ) : ℂ) = (θ : ℂ) + (α : ℂ) := Complex.ofReal_add _ _
  have hof4 : ((θ - α : ℝ) : ℂ) = (θ : ℂ) - (α : ℂ) := Complex.ofReal_sub _ _
  rw [hof1, hof2, hof3, hof4, hcm, hcp, hta, htm]
  ring

private lemma stdAddChar_intCast_eq (N : ℕ) [NeZero N] (z : ℤ) :
    ZMod.stdAddChar (Int.cast z : ZMod N) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (N : ℂ)) := by
  simpa using ZMod.stdAddChar_coe (N := N) z

/-- Lemma 4.1 (three-term action on extremal basis vectors): for `0 ≤ k < 4a + 2 - N`,
`J(ξ^{-k x} ψ_a(x)) = \widetilde{A}(k) ξ^{-(k+1)x} ψ_a(x) + \widetilde{B}(k) ξ^{-kx} ψ_a(x) +
\widetilde{C}(k) ξ^{-(k-1)x} ψ_a(x)`. -/
theorem jOp_extremalBasisVec {N a k : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    (hk : k < 4 * a + 2 - N) :
    jOp N a (extremalBasisVec N a k) =
      (jExtremalCoeffA N a k : ℂ) • extremalBasisVec N a (k + 1) +
        (jExtremalCoeffB N a k : ℂ) • extremalBasisVec N a k +
        (jExtremalCoeffC N a k : ℂ) • extremalBasisVec N a (k - 1) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext x
  by_cases hx : x ∈ discreteInterval N a
  · obtain ⟨j, hj_lo, hj_hi, rfl⟩ := hx
    rw [jOp_eq_difference]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, extremalBasisVec_eq]
    have hx_plus : (Int.cast j : ZMod N) + 1 = Int.cast (j + 1) := by push_cast; ring
    have hx_minus : (Int.cast j : ZMod N) - 1 = Int.cast (j - 1) := by push_cast; ring
    have hchar_p :
        ZMod.stdAddChar (-((k : ZMod N) * (Int.cast j + 1))) =
          ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
      have harg : -((k : ZMod N) * (Int.cast j + 1)) =
          -((k : ZMod N) * Int.cast j) + (Int.cast (-(k : ℤ)) : ZMod N) := by push_cast; ring
      rw [harg, AddChar.map_add_eq_mul, stdAddChar_intCast_eq]; congr 2; push_cast; ring
    have hchar_m :
        ZMod.stdAddChar (-((k : ZMod N) * (Int.cast j - 1))) =
          ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
      have harg : -((k : ZMod N) * (Int.cast j - 1)) =
          -((k : ZMod N) * Int.cast j) + (Int.cast (k : ℤ) : ZMod N) := by push_cast; ring
      rw [harg, AddChar.map_add_eq_mul, stdAddChar_intCast_eq]; congr 2
    have hchar_kp :
        ZMod.stdAddChar (-(((k + 1 : ℕ) : ZMod N) * Int.cast j)) =
          ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) *
            Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) := by
      have harg : -(((k + 1 : ℕ) : ZMod N) * Int.cast j) =
          -((k : ZMod N) * Int.cast j) + (Int.cast (-j) : ZMod N) := by push_cast; ring
      rw [harg, AddChar.map_add_eq_mul, stdAddChar_intCast_eq]; congr 2; push_cast; ring
    have hchar_km :
        (jExtremalCoeffC N a k : ℂ) *
            (ZMod.stdAddChar (-(((k - 1 : ℕ) : ZMod N) * Int.cast j)) *
              psiFunc N a (Int.cast j)) =
          (jExtremalCoeffC N a k : ℂ) *
            (ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) *
              Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) *
              psiFunc N a (Int.cast j)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [jExtremalCoeffC_zero N a]
      · have hk1 : ((k - 1 : ℕ) : ZMod N) = (k : ZMod N) - 1 := by
          have hsub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          calc ((k - 1 : ℕ) : ZMod N) = Int.cast ((k - 1 : ℕ) : ℤ) := (Int.cast_natCast _).symm
            _ = Int.cast ((k : ℤ) - 1) := by rw [hsub]
            _ = (k : ZMod N) - 1 := by push_cast; ring
        have harg : -(((k - 1 : ℕ) : ZMod N) * Int.cast j) =
            -((k : ZMod N) * Int.cast j) + (Int.cast j : ZMod N) := by rw [hk1]; ring
        rw [harg, AddChar.map_add_eq_mul, stdAddChar_intCast_eq]
    have hB_val :
        (jCoeffB N a (Int.cast j) : ℂ) =
          -2 * (Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) : ℂ) *
            (Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) : ℂ) := by
      simp only [jCoeffB_eq]
      obtain ⟨q, hq⟩ := zmod_val_eq_add_mul N j
      have hqR : (((Int.cast j : ZMod N).val : ℕ) : ℝ) = (j : ℝ) + (N : ℝ) * (q : ℝ) := by
        exact_mod_cast hq
      rw [hqR]
      have harg :
          2 * Real.pi * ((j : ℝ) + (N : ℝ) * (q : ℝ)) / (N : ℝ) =
            2 * Real.pi * (j : ℝ) / (N : ℝ) + (q : ℤ) * (2 * Real.pi) := by field_simp
      rw [harg, Real.cos_add_int_mul_two_pi]; push_cast; ring
    rw [hchar_p, hchar_m, hchar_kp, hchar_km, hx_plus, hx_minus]
    set θ : ℝ :=
      (Real.pi * ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ) - Real.pi - 2 * Real.pi * (k : ℝ)) / (N : ℝ)
    set α : ℝ := Real.pi * (2 * (a : ℝ)) / (N : ℝ)
    set β : ℝ := Real.pi * (2 * (j : ℝ)) / (N : ℝ)
    set γ : ℝ := Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)
    have hmul_p :
        (jCoeffA N a (Int.cast j) : ℂ) *
            (ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) *
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) *
              psiFunc N a (Int.cast (j + 1))) =
          (ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) * psiFunc N a (Int.cast j)) *
            (2 * Complex.exp ((θ : ℂ) * Complex.I) *
              ((Real.sin ((α - β) / 2) : ℂ) ^ 2)) := by
      calc
        _ = ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) *
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) *
              ((jCoeffA N a (Int.cast j) : ℂ) * psiFunc N a (Int.cast (j + 1))) := by ring
        _ = _ := by
          rw [jCoeffA_mul_psiFunc_succ ha hj_lo hj_hi]
          have hexp1 :
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) *
                Complex.exp (Real.pi * Complex.I *
                  ((4 * (a : ℤ) + 2 - (N : ℤ) - 1 : ℤ) : ℂ) / (N : ℂ)) =
              Complex.exp ((θ : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; simp only [θ]; push_cast; field_simp; ring
          have hsin1 : Real.pi * ((a : ℝ) - (j : ℝ)) / (N : ℝ) = (α - β) / 2 := by
            simp only [α, β]; field_simp
          rw [hsin1]
          linear_combination
            (ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) * psiFunc N a (Int.cast j)) *
              (2 * ((Real.sin ((α - β) / 2) : ℂ) ^ 2)) * hexp1
    have hmul_m :
        (jCoeffA N a (Int.cast (j - 1)) : ℂ) *
            (ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) *
              psiFunc N a (Int.cast (j - 1))) =
          (ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) * psiFunc N a (Int.cast j)) *
            (2 * Complex.exp (-(θ : ℂ) * Complex.I) *
              ((Real.sin ((α + β) / 2) : ℂ) ^ 2)) := by
      calc
        _ = ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) *
              ((jCoeffA N a (Int.cast (j - 1)) : ℂ) * psiFunc N a (Int.cast (j - 1))) := by ring
        _ = _ := by
          rw [jCoeffA_mul_psiFunc_pred ha hj_lo hj_hi]
          have hexp2 :
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) *
                Complex.exp (-Real.pi * Complex.I *
                  ((4 * (a : ℤ) + 2 - (N : ℤ) - 1 : ℤ) : ℂ) / (N : ℂ)) =
              Complex.exp (-(θ : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; simp only [θ]; push_cast; field_simp; ring
          have hsin2 : Real.pi * ((a : ℝ) + (j : ℝ)) / (N : ℝ) = (α + β) / 2 := by
            simp only [α, β]; field_simp
          rw [hsin2]
          linear_combination
            (ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) * psiFunc N a (Int.cast j)) *
              (2 * ((Real.sin ((α + β) / 2) : ℂ) ^ 2)) * hexp2
    rw [hmul_p, hmul_m, hB_val]
    have hcoeffA :
        jExtremalCoeffA N a k = -(Real.cos (θ + α) + Real.cos γ) := by
      simp only [jExtremalCoeffA, θ, α, γ]
      congr 1; rw [← Real.cos_neg]; congr 2; field_simp; ring
    have hcoeffB :
        jExtremalCoeffB N a k = 2 * Real.cos θ := by
      simp only [jExtremalCoeffB, θ]
      congr 1; rw [← Real.cos_neg]; congr 2; field_simp; ring
    have hcoeffC :
        jExtremalCoeffC N a k = -(Real.cos (θ - α) + Real.cos γ) := by
      simp only [jExtremalCoeffC, θ, α, γ]
      congr 1; rw [← Real.cos_neg]; congr 2; field_simp; ring
    have hβ_eq : 2 * Real.pi * (j : ℝ) / (N : ℝ) = β := by simp only [β]; ring
    have hexpβ_m :
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) =
          Complex.exp (-(β : ℂ) * Complex.I) := by
      congr 1; simp only [β]; push_cast; field_simp
    have hexpβ_p :
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) =
          Complex.exp ((β : ℂ) * Complex.I) := by
      congr 1; simp only [β]; push_cast; field_simp
    rw [hcoeffA, hcoeffB, hcoeffC, hβ_eq, hexpβ_m, hexpβ_p]
    have hid := trig_action_identity θ α β γ
    calc
      (ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) * psiFunc N a (Int.cast j)) *
          (2 * Complex.exp ((θ : ℂ) * Complex.I) *
            ((Real.sin ((α - β) / 2) : ℂ) ^ 2)) +
        (-2 * (Real.cos γ : ℂ) * (Real.cos β : ℂ)) *
          (ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) * psiFunc N a (Int.cast j)) +
        (ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) * psiFunc N a (Int.cast j)) *
          (2 * Complex.exp (-(θ : ℂ) * Complex.I) *
            ((Real.sin ((α + β) / 2) : ℂ) ^ 2)) =
      (ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) * psiFunc N a (Int.cast j)) *
        (2 * Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sin ((α - β) / 2) : ℂ) ^ 2) -
          2 * (Real.cos γ : ℂ) * (Real.cos β : ℂ) +
          2 * Complex.exp (-(θ : ℂ) * Complex.I) * ((Real.sin ((α + β) / 2) : ℂ) ^ 2)) := by
        ring
      _ = (ZMod.stdAddChar (-((k : ZMod N) * Int.cast j)) * psiFunc N a (Int.cast j)) *
        (-((Real.cos (θ + α) : ℂ) + (Real.cos γ : ℂ)) * Complex.exp (-(β : ℂ) * Complex.I) +
          2 * (Real.cos θ : ℂ) -
          ((Real.cos (θ - α) : ℂ) + (Real.cos γ : ℂ)) * Complex.exp ((β : ℂ) * Complex.I)) := by
        rw [hid]
      _ = _ := by push_cast; ring
  · have hsupp : extremalBasisVec N a k ∈ supportSubspace N (discreteInterval N a) := by
      intro y hy; simp [extremalBasisVec_eq, psiFunc_apply_of_notMem hy]
    have hJ0 : jOp N a (extremalBasisVec N a k) x = 0 := jOp_mapsTo_interval ha hsupp x hx
    rw [hJ0]
    simp [extremalBasisVec_eq, psiFunc_apply_of_notMem hx]

/-- The `(4a + 2 - N) × (4a + 2 - N)` real tridiagonal matrix representing `J|_{𝒞_a}` in the
extremal basis `{ξ^{-k x} ψ_a(x)}_{k=0}^{r-1}` (repaired Lemma 4.1 / equation (4.1)). -/
noncomputable def jRestrictedExtremalMatrix (N a : ℕ) :
    Matrix (Fin (4 * a + 2 - N)) (Fin (4 * a + 2 - N)) ℝ :=
  Matrix.of fun i k ↦
    if i.1 = k.1 + 1 then jExtremalCoeffA N a k.1
    else if i.1 = k.1 then jExtremalCoeffB N a k.1
    else if i.1 + 1 = k.1 then jExtremalCoeffC N a k.1
    else 0

/-- Repaired Lemma 4.1 (equation (4.1)): the matrix of `J|_{𝒞_a}` with respect to the extremal
basis `extremalBasis N a ha hr` is `jRestrictedExtremalMatrix N a` (with `\widetilde{A}(k)` on the
subdiagonal and `\widetilde{C}(k)` on the superdiagonal). -/
theorem jRestrictedExtremalMatrix_repr {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    (hr : 0 < 4 * a + 2 - N) :
    LinearMap.toMatrix (extremalBasis N a ha hr) (extremalBasis N a ha hr)
      (jRestrictedEnd N a ha) = (jRestrictedExtremalMatrix N a).map Complex.ofReal := by
  let b := extremalBasis N a ha hr
  let r := 4 * a + 2 - N
  ext i k
  rw [LinearMap.toMatrix_apply, Matrix.map_apply]
  have hvec :
      jRestrictedEnd N a ha (b k) =
        ∑ j : Fin r, ((jRestrictedExtremalMatrix N a j k : ℝ) : ℂ) • b j := by
    apply Subtype.ext
    ext x
    have hlhs : ((jRestrictedEnd N a ha (b k) : restrictedDFTSubspace N a) : ZMod N → ℂ) x =
        jOp N a (extremalBasisVec N a k.1) x := by
      calc ((jRestrictedEnd N a ha (b k) : restrictedDFTSubspace N a) : ZMod N → ℂ) x
        _ = jOp N a ((extremalBasis N a ha hr k : restrictedDFTSubspace N a) : ZMod N → ℂ) x := rfl
        _ = jOp N a (extremalBasisVec N a k.1) x := by rw [extremalBasis_apply]
    rw [hlhs, jOp_extremalBasisVec ha k.2]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, jRestrictedExtremalMatrix,
      Matrix.of_apply, apply_ite Complex.ofReal, Complex.ofReal_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hdiag_term :
        (if k.1 = k.1 + 1 then (jExtremalCoeffA N a k.1 : ℂ)
         else if k.1 = k.1 then (jExtremalCoeffB N a k.1 : ℂ)
         else if k.1 + 1 = k.1 then (jExtremalCoeffC N a k.1 : ℂ)
         else 0) * (b k : ZMod N → ℂ) x =
        (jExtremalCoeffB N a k.1 : ℂ) * extremalBasisVec N a k.1 x := by
      simp only [show ¬(k.1 = k.1 + 1) by omega, ↓reduceIte, b, extremalBasis_apply]
    rw [hdiag_term]
    have hsub_term :
        (∑ j ∈ Finset.univ.erase k,
          (if j.1 = k.1 + 1 then (jExtremalCoeffA N a k.1 : ℂ) else 0) * (b j : ZMod N → ℂ) x) =
        (jExtremalCoeffA N a k.1 : ℂ) * extremalBasisVec N a (k.1 + 1) x := by
      by_cases hk1 : k.1 + 1 < r
      · rw [Finset.sum_eq_single ⟨k.1 + 1, hk1⟩]
        · simp only [↓reduceIte, b, extremalBasis_apply]
        · intro j _ hj
          have hj' : j.1 ≠ k.1 + 1 := fun h ↦ hj (Fin.ext h)
          simp [hj']
        · intro h
          refine absurd (Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩) h
          have hval := congrArg Fin.val h0; dsimp at hval; omega
      · have hktop : k.1 = r - 1 := by omega
        rw [hktop, jExtremalCoeffA_top hr, Complex.ofReal_zero, zero_mul]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with h
        · omega
        · simp
    have hsup_term :
        (∑ j ∈ Finset.univ.erase k,
          (if j.1 + 1 = k.1 then (jExtremalCoeffC N a k.1 : ℂ) else 0) * (b j : ZMod N → ℂ) x) =
        (jExtremalCoeffC N a k.1 : ℂ) * extremalBasisVec N a (k.1 - 1) x := by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hk0
      · rw [hk0, jExtremalCoeffC_zero N a, Complex.ofReal_zero, zero_mul]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp
      · have hk0' : 0 < k.1 := hk0
        rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
        · simp only [show k.1 - 1 + 1 = k.1 by omega, ↓reduceIte, b, extremalBasis_apply]
        · intro j _ hj
          have hj' : j.1 + 1 ≠ k.1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
          simp [hj']
        · intro h
          refine absurd (Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩) h
          have hval := congrArg Fin.val h0; dsimp at hval; omega
    have herase_split :
        (∑ j ∈ Finset.univ.erase k,
          (if j.1 = k.1 + 1 then (jExtremalCoeffA N a k.1 : ℂ)
           else if j.1 = k.1 then (jExtremalCoeffB N a k.1 : ℂ)
           else if j.1 + 1 = k.1 then (jExtremalCoeffC N a k.1 : ℂ)
           else 0) * (b j : ZMod N → ℂ) x) =
        (∑ j ∈ Finset.univ.erase k,
          (if j.1 = k.1 + 1 then (jExtremalCoeffA N a k.1 : ℂ) else 0) * (b j : ZMod N → ℂ) x) +
        (∑ j ∈ Finset.univ.erase k,
          (if j.1 + 1 = k.1 then (jExtremalCoeffC N a k.1 : ℂ) else 0) * (b j : ZMod N → ℂ) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      have hjk' : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      by_cases h1 : j.1 = k.1 + 1
      · simp [h1, show ¬(k.1 + 1 + 1 = k.1) by omega]
      · by_cases h2 : j.1 + 1 = k.1
        · simp [h1, hjk', h2]
        · simp [h1, hjk', h2]
    rw [herase_split, hsub_term, hsup_term]
    ring
  have hb_repr (c : Fin r) : (extremalBasis N a ha hr).repr (b c) = Finsupp.single c 1 :=
    Module.Basis.repr_self (extremalBasis N a ha hr) c
  rw [hvec, map_sum]
  simp only [map_smul, hb_repr]
  simp [Finsupp.single_apply]

/-- Erratum counterexample for equation (4.1) in `arXiv:2407.20379`: for `N = 6, a = 2`, the
actual `(1, 0)`-entry of `J|_{𝒞_2}` in the extremal basis is `\widetilde{A}(0) = √3`, whereas
printed equation (4.1) displays `\widetilde{C}(1) = √3 / 2` in position `(1, 0)`. -/
theorem jRestrictedExtremalMatrix_erratum_counterexample :
    jRestrictedExtremalMatrix 6 2 ⟨1, by decide⟩ ⟨0, by decide⟩ = Real.sqrt 3 ∧
      jExtremalCoeffC 6 2 1 = Real.sqrt 3 / 2 ∧
      jRestrictedExtremalMatrix 6 2 ⟨1, by decide⟩ ⟨0, by decide⟩ ≠ jExtremalCoeffC 6 2 1 := by
  have hcos5 : Real.cos (Real.pi * (2 * (2 : ℝ) + 1) / 6) = -(Real.sqrt 3 / 2) := by
    have harg : Real.pi * (2 * (2 : ℝ) + 1) / 6 = Real.pi - Real.pi / 6 := by ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hA0 : jExtremalCoeffA 6 2 0 = Real.sqrt 3 := by
    simp only [jExtremalCoeffA, Nat.cast_zero, Nat.cast_ofNat, Int.reduceMul, Int.reduceAdd,
      Int.reduceSub, Int.cast_ofNat]
    have harg :
        Real.pi * (2 * 0 - 2 * 2 + 1 - 4) / 6 = -(Real.pi / 6 + Real.pi) := by ring
    rw [harg, Real.cos_neg, Real.cos_add_pi, Real.cos_pi_div_six, hcos5]
    ring
  have hC1 : jExtremalCoeffC 6 2 1 = Real.sqrt 3 / 2 := by
    simp only [jExtremalCoeffC, Nat.cast_one, Nat.cast_ofNat, Int.reduceMul, Int.reduceAdd,
      Int.reduceSub, Int.cast_ofNat]
    have harg :
        Real.pi * (2 * 1 + 2 * 2 + 1 - 4) / 6 = Real.pi / 2 := by ring
    rw [harg, Real.cos_pi_div_two, hcos5]
    ring
  have hmat : jRestrictedExtremalMatrix 6 2 ⟨1, by decide⟩ ⟨0, by decide⟩ = Real.sqrt 3 := by
    simpa [jRestrictedExtremalMatrix] using hA0
  refine ⟨hmat, hC1, ?_⟩
  rw [hmat, hC1]
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end ExtremalMatrix

/-! ### Gershgorin Bounds and Strict Spectral Separation (Propositions 4.2 & 4.3, Spectral (e)) -/

section SpectralSeparation

private lemma hasEigenvalue_toLin'_of_map_ofReal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {μ : ℝ} {w : Fin n → ℂ} (hw : w ≠ 0)
    (heig : (M.map Complex.ofReal).mulVec w = (μ : ℂ) • w) :
    Module.End.HasEigenvalue (Matrix.toLin' M) μ := by
  by_cases hre : (fun i ↦ (w i).re) = 0
  · let u : Fin n → ℝ := fun i ↦ (w i).im
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hw
      ext i
      simp only [Pi.zero_apply]
      exact Complex.ext (congrFun hre i) (congrFun hu0 i)
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hu_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    ext i
    have hi := congrArg Complex.im (congrFun heig i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Pi.smul_apply, smul_eq_mul] at hi
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, u] using hi
  · let u : Fin n → ℝ := fun i ↦ (w i).re
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hre⟩
    rw [Module.End.mem_eigenspace_iff]
    ext i
    have hi := congrArg Complex.re (congrFun heig i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Pi.smul_apply, smul_eq_mul] at hi
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, u] using hi

private noncomputable def jExtremalCoeffAInt (N a : ℕ) (y : ℤ) : ℝ :=
  -(Real.cos (Real.pi * (2 * (y : ℝ) - 2 * (a : ℝ) + 1 -
      ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ)) +
    Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)))

private noncomputable def jExtremalCoeffCInt (N a : ℕ) (y : ℤ) : ℝ :=
  -(Real.cos (Real.pi * (2 * (y : ℝ) + 2 * (a : ℝ) + 1 -
      ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ)) +
    Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)))

private lemma jExtremalCoeffAInt_natCast (N a k : ℕ) :
    jExtremalCoeffAInt N a (k : ℤ) = jExtremalCoeffA N a k := rfl

private lemma jExtremalCoeffCInt_natCast (N a k : ℕ) :
    jExtremalCoeffCInt N a (k : ℤ) = jExtremalCoeffC N a k := rfl

private lemma jExtremalCoeffAInt_mul_cInt (N a : ℕ) (y : ℤ) :
    jExtremalCoeffAInt N a y * jExtremalCoeffCInt N a (y + 1) =
      (1 + Real.cos (Real.pi * (2 * (y : ℝ) + 2 -
        ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ))) *
      (Real.cos (Real.pi * (2 * (y : ℝ) + 2 -
        ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ)) +
        2 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) ^ 2 - 1) := by
  set φ : ℝ := Real.pi * (2 * (y : ℝ) + 2 - ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ)
  set γ : ℝ := Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)
  have hA : jExtremalCoeffAInt N a y = -(Real.cos (φ - γ) + Real.cos γ) := by
    simp only [jExtremalCoeffAInt, φ, γ]; rw [← sub_div]; congr 2; ring_nf
  have hC : jExtremalCoeffCInt N a (y + 1) = -(Real.cos (φ + γ) + Real.cos γ) := by
    simp only [jExtremalCoeffCInt, φ, γ]; rw [← add_div]; congr 2; push_cast; ring_nf
  rw [hA, hC, Real.cos_sub, Real.cos_add]
  have hsin : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hsinγ : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
  nlinarith

private lemma jExtremalCoeffA_mul_c_pos {N a k : ℕ} [NeZero N]
    (ha : 2 * a + 1 < N) (hk : k + 1 < 4 * a + 2 - N) :
    0 < jExtremalCoeffA N a k * jExtremalCoeffC N a (k + 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  rw [← jExtremalCoeffAInt_natCast, ← jExtremalCoeffCInt_natCast,
    show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring,
    jExtremalCoeffAInt_mul_cInt]
  set r : ℕ := 4 * a + 2 - N
  have hrR : ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ) = (r : ℝ) := by
    have h1 : (r : ℤ) = 4 * (a : ℤ) + 2 - (N : ℤ) := by omega
    exact_mod_cast h1.symm
  rw [hrR]
  set φ : ℝ := Real.pi * (2 * (k : ℝ) + 2 - (r : ℝ)) / (N : ℝ)
  set γ : ℝ := Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)
  have hr_lt_N : r < N := by omega
  have hφ_abs_lt : |φ| < Real.pi * (r : ℝ) / (N : ℝ) := by
    rw [abs_div, abs_of_pos hNpos, abs_mul, abs_of_pos Real.pi_pos]
    apply div_lt_div_of_pos_right _ hNpos
    apply mul_lt_mul_of_pos_left _ Real.pi_pos
    have hk_le : (k : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hπr_lt_π : Real.pi * (r : ℝ) / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have : (r : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hr_lt_N
    nlinarith [Real.pi_pos]
  have hcos_gt : Real.cos (Real.pi * (r : ℝ) / (N : ℝ)) < Real.cos φ := by
    rw [← Real.cos_abs φ]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (le_of_lt hπr_lt_π) hφ_abs_lt
  have hcos_r : Real.cos (Real.pi * (r : ℝ) / (N : ℝ)) = 1 - 2 * Real.cos γ ^ 2 := by
    have harg : Real.pi * (r : ℝ) / (N : ℝ) = 2 * γ - Real.pi := by
      simp only [γ]
      have hrN : (r : ℝ) + (N : ℝ) = 4 * (a : ℝ) + 2 := by
        have : r + N = 4 * a + 2 := by omega
        exact_mod_cast this
      field_simp; linarith
    rw [harg, Real.cos_sub_pi, Real.cos_two_mul]
    ring
  have hfac1 : 0 < 1 + Real.cos φ := by
    have hsq : Real.cos γ ^ 2 ≤ 1 := Real.cos_sq_le_one γ
    linarith [hcos_gt, hcos_r]
  have hfac2 : 0 < Real.cos φ + 2 * Real.cos γ ^ 2 - 1 := by
    linarith [hcos_gt, hcos_r]
  exact mul_pos hfac1 hfac2

private lemma sqrt_jExtremalCoeffAInt_mul_cInt_le {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 < N) (ha4 : N ≤ 4 * a + 1) {y : ℤ}
    (hy_lo : -1 ≤ y) (hy_hi : y ≤ (4 * a + 2 - N : ℕ) - 1) :
    Real.sqrt (jExtremalCoeffAInt N a y * jExtremalCoeffCInt N a (y + 1)) ≤
      Real.cos (Real.pi * (2 * (y : ℝ) + 2 -
        ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ)) -
        1 - 2 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  rw [jExtremalCoeffAInt_mul_cInt]
  set r : ℕ := 4 * a + 2 - N
  have hrR : ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ) = (r : ℝ) := by
    have h1 : (r : ℤ) = 4 * (a : ℤ) + 2 - (N : ℤ) := by omega
    exact_mod_cast h1.symm
  rw [hrR]
  set φ : ℝ := Real.pi * (2 * (y : ℝ) + 2 - (r : ℝ)) / (N : ℝ)
  set γ : ℝ := Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)
  have hr_lt_N : r < N := by omega
  have hφ_abs_le : |φ| ≤ Real.pi * (r : ℝ) / (N : ℝ) := by
    rw [abs_div, abs_of_pos hNpos, abs_mul, abs_of_pos Real.pi_pos]
    apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
    apply mul_le_mul_of_nonneg_left _ (le_of_lt Real.pi_pos)
    have hy1 : (-1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_lo
    have hy2 : (y : ℝ) ≤ (r : ℝ) - 1 := by
      have : y ≤ (r : ℤ) - 1 := by omega
      exact_mod_cast this
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hπr_le_π : Real.pi * (r : ℝ) / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]
    have : (r : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_lt hr_lt_N)
    nlinarith [Real.pi_pos]
  have hcos_ge : Real.cos (Real.pi * (r : ℝ) / (N : ℝ)) ≤ Real.cos φ := by
    rw [← Real.cos_abs φ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπr_le_π hφ_abs_le
  have hcos_r : Real.cos (Real.pi * (r : ℝ) / (N : ℝ)) = 1 - 2 * Real.cos γ ^ 2 := by
    have harg : Real.pi * (r : ℝ) / (N : ℝ) = 2 * γ - Real.pi := by
      simp only [γ]
      have hrN : (r : ℝ) + (N : ℝ) = 4 * (a : ℝ) + 2 := by
        have : r + N = 4 * a + 2 := by omega
        exact_mod_cast this
      field_simp; linarith
    rw [harg, Real.cos_sub_pi, Real.cos_two_mul]
    ring
  have hγ_lo : Real.pi / 2 ≤ γ := by
    simp only [γ]
    rw [div_le_div_iff₀ (by norm_num) hNpos]
    have haN : (N : ℝ) ≤ 4 * (a : ℝ) + 1 := by exact_mod_cast ha4
    nlinarith [Real.pi_pos]
  have hγ_hi : γ ≤ Real.pi := by
    simp only [γ, div_le_iff₀ hNpos]
    have haN : 2 * (a : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (le_of_lt ha)
    nlinarith [Real.pi_pos]
  have hcosγ_nonpos : Real.cos γ ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hγ_lo (by linarith [Real.pi_pos])
  have hcosγ_ge_neg1 : -1 ≤ Real.cos γ := Real.neg_one_le_cos γ
  have hU_nn : 0 ≤ Real.cos φ - 1 - 2 * Real.cos γ := by
    have hquad : 0 ≤ -2 * Real.cos γ * (1 + Real.cos γ) := by nlinarith
    linarith
  have hsq_le :
      (1 + Real.cos φ) * (Real.cos φ + 2 * Real.cos γ ^ 2 - 1) ≤
        (Real.cos φ - 1 - 2 * Real.cos γ) ^ 2 := by
    have hdiff :
        (Real.cos φ - 1 - 2 * Real.cos γ) ^ 2 -
          (1 + Real.cos φ) * (Real.cos φ + 2 * Real.cos γ ^ 2 - 1) =
        2 * (1 + Real.cos γ) ^ 2 * (1 - Real.cos φ) := by ring
    have hcosφ_le1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
    have hrem : 0 ≤ 2 * (1 + Real.cos γ) ^ 2 * (1 - Real.cos φ) := by positivity
    linarith
  calc
    Real.sqrt ((1 + Real.cos φ) * (Real.cos φ + 2 * Real.cos γ ^ 2 - 1))
        ≤ Real.sqrt ((Real.cos φ - 1 - 2 * Real.cos γ) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.cos φ - 1 - 2 * Real.cos γ := Real.sqrt_sq hU_nn

private noncomputable def extremalSymmDiag (N a : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    extremalSymmDiag N a k *
      (Real.sqrt (jExtremalCoeffA N a k * jExtremalCoeffC N a (k + 1)) /
        jExtremalCoeffA N a k)

/-- Proposition 4.2 (simple eigenvalue bounds): for `(N - 1) / 4 ≤ a < (N - 1) / 2`, every
eigenvalue `μ` of `J|_{𝒞_a}` satisfies
`2 cos(π / N) + 4 cos(π(2a+1) / N) ≤ μ ≤ 2 cos(π / N) - 4 cos(π(2a+1) / N)`. -/
theorem simple_eigenvalue_bounds {N a : ℕ} [NeZero N] (ha : 2 * a + 1 < N) (ha4 : N ≤ 4 * a + 1)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (jRestrictedEnd N a (by omega)) (μ : ℂ)) :
    2 * Real.cos (Real.pi / (N : ℝ)) +
        4 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) ≤ μ ∧
      μ ≤ 2 * Real.cos (Real.pi / (N : ℝ)) -
        4 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hr : 0 < 4 * a + 2 - N := by omega
  set r : ℕ := 4 * a + 2 - N
  set b := extremalBasis N a (by omega) hr
  -- Symmetrized tridiagonal matrix `S` similar to `jRestrictedExtremalMatrix N a`.
  let S : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦
    if i.1 = j.1 then jExtremalCoeffB N a i.1
    else if i.1 + 1 = j.1 then Real.sqrt (jExtremalCoeffA N a i.1 * jExtremalCoeffC N a j.1)
    else if j.1 + 1 = i.1 then Real.sqrt (jExtremalCoeffA N a j.1 * jExtremalCoeffC N a i.1)
    else 0
  have hdiag_ne : ∀ k < r, extremalSymmDiag N a k ≠ 0 := by
    intro k
    induction k with
    | zero => intro _; simp [extremalSymmDiag]
    | succ k ih =>
      intro hk
      have hpos := jExtremalCoeffA_mul_c_pos (N := N) (a := a) ha hk
      have hA_ne : jExtremalCoeffA N a k ≠ 0 := left_ne_zero_of_mul (ne_of_gt hpos)
      have hsqrt_ne : Real.sqrt (jExtremalCoeffA N a k * jExtremalCoeffC N a (k + 1)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hpos)
      simp only [extremalSymmDiag]
      exact mul_ne_zero (ih (by omega)) (div_ne_zero hsqrt_ne hA_ne)
  have hsim : ∀ i j : Fin r,
      extremalSymmDiag N a i.1 * jRestrictedExtremalMatrix N a i j =
        S i j * extremalSymmDiag N a j.1 := by
    intro i j
    simp only [jRestrictedExtremalMatrix, S, Matrix.of_apply]
    by_cases hij : i.1 = j.1
    · simp [hij, mul_comm]
    · by_cases hi1 : i.1 = j.1 + 1
      · have hjr : j.1 + 1 < r := by omega
        have hpos := jExtremalCoeffA_mul_c_pos (N := N) (a := a) ha hjr
        have hA_ne : jExtremalCoeffA N a j.1 ≠ 0 := left_ne_zero_of_mul (ne_of_gt hpos)
        rw [hi1]
        simp only [↓reduceIte, show ¬(j.1 + 1 = j.1) by omega,
          show ¬(j.1 + 1 + 1 = j.1) by omega, extremalSymmDiag]
        field_simp [hA_ne]
      · by_cases hj1 : i.1 + 1 = j.1
        · have hir : i.1 + 1 < r := by omega
          have hpos := jExtremalCoeffA_mul_c_pos (N := N) (a := a) ha hir
          have hA_ne : jExtremalCoeffA N a i.1 ≠ 0 := left_ne_zero_of_mul (ne_of_gt hpos)
          have hsq : Real.sqrt (jExtremalCoeffA N a i.1 * jExtremalCoeffC N a (i.1 + 1)) ^ 2 =
              jExtremalCoeffA N a i.1 * jExtremalCoeffC N a (i.1 + 1) :=
            Real.sq_sqrt (le_of_lt hpos)
          rw [← hj1]
          simp only [show ¬(i.1 = i.1 + 1) by omega,
            show ¬(i.1 = i.1 + 1 + 1) by omega, ↓reduceIte, extremalSymmDiag]
          field_simp [hA_ne]
          rw [mul_comm (jExtremalCoeffC N a (i.1 + 1)), hsq]
          linarith
        · simp [hij, hi1, hj1, show ¬(j.1 + 1 = i.1) by omega]
  obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
  let w : Fin r → ℂ := fun i ↦ (extremalSymmDiag N a i.1 : ℂ) * b.repr v i
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv_ne
    apply b.repr.injective
    ext i
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    have hi := congrFun hw0 i
    simp only [w, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at hi
    exact hi.resolve_left (hdiag_ne i.1 i.2)
  have hw_eig : (S.map Complex.ofReal).mulVec w = (μ : ℂ) • w := by
    have hv_mat :
        ((jRestrictedExtremalMatrix N a).map Complex.ofReal).mulVec (fun i ↦ b.repr v i) =
          (μ : ℂ) • (fun i ↦ b.repr v i) := by
      dsimp only [b]
      rw [← jRestrictedExtremalMatrix_repr (by omega) hr]
      ext i
      have h0 := congrArg (fun u ↦ (extremalBasis N a (by omega) hr).repr u i)
        (Module.End.mem_eigenspace_iff.mp hv_eig)
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
      rw [← LinearMap.toMatrix_mulVec_repr (extremalBasis N a (by omega) hr)
        (extremalBasis N a (by omega) hr) (jRestrictedEnd N a (by omega)) v,
        Matrix.mulVec, dotProduct] at h0
      exact h0
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, w]
    have hrow :
        (∑ j : Fin r, (S i j : ℂ) * ((extremalSymmDiag N a j.1 : ℂ) * b.repr v j)) =
          (extremalSymmDiag N a i.1 : ℂ) *
            ∑ j : Fin r, (jRestrictedExtremalMatrix N a i j : ℂ) * b.repr v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs : (extremalSymmDiag N a i.1 : ℂ) * (jRestrictedExtremalMatrix N a i j : ℂ) =
          (S i j : ℂ) * (extremalSymmDiag N a j.1 : ℂ) := by exact_mod_cast hsim i j
      linear_combination (b.repr v j) * (-hs)
    rw [hrow]
    have hv_i : (∑ j : Fin r, (jRestrictedExtremalMatrix N a i j : ℂ) * b.repr v j) =
        (μ : ℂ) * b.repr v i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hv_mat i
    rw [hv_i]
    ring
  obtain ⟨k, hk_ball⟩ := eigenvalue_mem_ball (hasEigenvalue_toLin'_of_map_ofReal hw_ne hw_eig)
  rw [Metric.mem_closedBall, Real.dist_eq] at hk_ball
  -- Bound the Gershgorin row sum at `k`.
  have hrow_sum :
      (∑ j ∈ Finset.univ.erase k, ‖S k j‖) =
        Real.sqrt
            (jExtremalCoeffAInt N a ((k.1 : ℤ) - 1) * jExtremalCoeffCInt N a (k.1 : ℤ)) +
          Real.sqrt
            (jExtremalCoeffAInt N a (k.1 : ℤ) * jExtremalCoeffCInt N a ((k.1 : ℤ) + 1)) := by
    have hleft :
        (∑ j ∈ Finset.univ.erase k,
            if j.1 + 1 = k.1 then ‖S k j‖ else 0) =
          Real.sqrt
            (jExtremalCoeffAInt N a ((k.1 : ℤ) - 1) * jExtremalCoeffCInt N a (k.1 : ℤ)) := by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hk0
      · have hC0 : jExtremalCoeffCInt N a (k.1 : ℤ) = 0 := by
          rw [hk0, jExtremalCoeffCInt_natCast, jExtremalCoeffC_zero]
        rw [hC0, mul_zero, Real.sqrt_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with h
        · omega
        · rfl
      · rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
        · have hk1 : ((k.1 - 1 : ℕ) : ℤ) = (k.1 : ℤ) - 1 := by omega
          simp only [S, Matrix.of_apply, show k.1 - 1 + 1 = k.1 by omega, ↓reduceIte,
            show ¬(k.1 = k.1 - 1) by omega, show ¬(k.1 + 1 = k.1 - 1) by omega, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          rw [← jExtremalCoeffAInt_natCast, ← jExtremalCoeffCInt_natCast, hk1]
        · intro j _ hj
          have hj' : j.1 + 1 ≠ k.1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
          simp [hj']
        · intro h
          refine absurd (Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩) h
          have hval := congrArg Fin.val h0; dsimp at hval; omega
    have hright :
        (∑ j ∈ Finset.univ.erase k,
            if k.1 + 1 = j.1 then ‖S k j‖ else 0) =
          Real.sqrt
            (jExtremalCoeffAInt N a (k.1 : ℤ) * jExtremalCoeffCInt N a ((k.1 : ℤ) + 1)) := by
      by_cases hk1 : k.1 + 1 < r
      · rw [Finset.sum_eq_single ⟨k.1 + 1, hk1⟩]
        · have hk1Z : ((k.1 + 1 : ℕ) : ℤ) = (k.1 : ℤ) + 1 := by push_cast; ring
          simp only [S, Matrix.of_apply, ↓reduceIte, show ¬(k.1 = k.1 + 1) by omega,
            Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          rw [← jExtremalCoeffAInt_natCast, ← jExtremalCoeffCInt_natCast, hk1Z]
        · intro j _ hj
          have hj' : k.1 + 1 ≠ j.1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
          simp [hj']
        · intro h
          refine absurd (Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩) h
          have hval := congrArg Fin.val h0; dsimp at hval; omega
      · have hktop : k.1 = r - 1 := by omega
        have hA0 : jExtremalCoeffAInt N a (k.1 : ℤ) = 0 := by
          rw [hktop, jExtremalCoeffAInt_natCast, jExtremalCoeffA_top hr]
        rw [hA0, zero_mul, Real.sqrt_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with h
        · omega
        · rfl
    have hsplit :
        (∑ j ∈ Finset.univ.erase k, ‖S k j‖) =
          (∑ j ∈ Finset.univ.erase k, if j.1 + 1 = k.1 then ‖S k j‖ else 0) +
            (∑ j ∈ Finset.univ.erase k, if k.1 + 1 = j.1 then ‖S k j‖ else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      have hjk' : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      by_cases h1 : j.1 + 1 = k.1
      · simp [h1, show ¬(k.1 + 1 = j.1) by omega]
      · by_cases h2 : k.1 + 1 = j.1
        · simp [h1, h2]
        · simp [S, Matrix.of_apply, hjk'.symm, h1, h2]
    rw [hsplit, hleft, hright]
  have hSkk : S k k = jExtremalCoeffB N a k.1 := by simp [S]
  rw [hSkk, hrow_sum, abs_le] at hk_ball
  have hb_lo := sqrt_jExtremalCoeffAInt_mul_cInt_le (N := N) (a := a) ha ha4
    (y := (k.1 : ℤ) - 1) (by omega) (by omega)
  have hb_lo' :
      Real.sqrt (jExtremalCoeffAInt N a ((k.1 : ℤ) - 1) * jExtremalCoeffCInt N a (k.1 : ℤ)) ≤
        Real.cos (Real.pi * (2 * (((k.1 : ℤ) - 1 : ℤ) : ℝ) + 2 -
          ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ)) -
          1 - 2 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) := by
    have hsub : (k.1 : ℤ) - 1 + 1 = (k.1 : ℤ) := by ring
    rwa [hsub] at hb_lo
  have hb_hi := sqrt_jExtremalCoeffAInt_mul_cInt_le (N := N) (a := a) ha ha4
    (y := (k.1 : ℤ)) (by omega) (by omega)
  set ψ : ℝ :=
    Real.pi * (2 * (k.1 : ℝ) + 1 - ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ)
  set δ : ℝ := Real.pi / (N : ℝ)
  set γ : ℝ := Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)
  have hsum_cos :
      Real.cos (Real.pi * (2 * (((k.1 : ℤ) - 1 : ℤ) : ℝ) + 2 -
          ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ)) +
        Real.cos (Real.pi * (2 * ((k.1 : ℤ) : ℝ) + 2 -
          ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ)) =
      2 * Real.cos ψ * Real.cos δ := by
    have h1 :
        Real.pi * (2 * (((k.1 : ℤ) - 1 : ℤ) : ℝ) + 2 -
            ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ) = ψ - δ := by
      simp only [ψ, δ]; push_cast; field_simp; ring
    have h2 :
        Real.pi * (2 * ((k.1 : ℤ) : ℝ) + 2 -
            ((4 * (a : ℤ) + 2 - (N : ℤ) : ℤ) : ℝ)) / (N : ℝ) = ψ + δ := by
      simp only [ψ, δ]; push_cast; field_simp; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  have hB_eq : jExtremalCoeffB N a k.1 = 2 * Real.cos ψ := rfl
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hNpos
  have hδ_le_pi : δ ≤ Real.pi := by
    simp only [δ, div_le_iff₀ hNpos]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (NeZero.pos N)
    nlinarith [Real.pi_pos]
  have hcosδ_lo : -1 ≤ Real.cos δ := Real.neg_one_le_cos δ
  have hcosδ_hi : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hcosψ_lo : -1 ≤ Real.cos ψ := Real.neg_one_le_cos ψ
  have hcosψ_hi : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
  have h1_sub_nn : 0 ≤ 1 - Real.cos δ := by linarith
  have h1_add_nn : 0 ≤ 1 + Real.cos δ := by linarith
  change 2 * Real.cos δ + 4 * Real.cos γ ≤ μ ∧ μ ≤ 2 * Real.cos δ - 4 * Real.cos γ
  constructor
  · have hstep1 : -2 * (1 - Real.cos δ) ≤ 2 * Real.cos ψ * (1 - Real.cos δ) := by nlinarith
    linarith [hk_ball.1, hb_lo', hb_hi, hsum_cos, hB_eq]
  · have hstep2 : 2 * Real.cos ψ * (1 + Real.cos δ) ≤ 2 * (1 + Real.cos δ) := by nlinarith
    linarith [hk_ball.2, hb_lo', hb_hi, hsum_cos, hB_eq]

/-- Proposition 4.2 for the simple eigenvalues `B.simpleEig k` of a canonical eigenbasis
`B : JOrthonormalEigenbasis N a`. -/
theorem JOrthonormalEigenbasis.simpleEig_bounds {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 < N) (ha4 : N ≤ 4 * a + 1)
    (B : JOrthonormalEigenbasis N a) (k : Fin (4 * a + 2 - N)) :
    2 * Real.cos (Real.pi / (N : ℝ)) +
        4 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) ≤ B.simpleEig k ∧
      B.simpleEig k ≤ 2 * Real.cos (Real.pi / (N : ℝ)) -
        4 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) := by
  refine simple_eigenvalue_bounds ha ha4 ?_
  have hne : (⟨B.rho k, B.rho_mem_restrictedDFT k⟩ : restrictedDFTSubspace N a) ≠ 0 := by
    intro h0
    apply B.orthonormal_basis.ne_zero (Sum.inl k)
    ext x
    exact congrFun (congrArg Subtype.val h0) x
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hne⟩
  rw [Module.End.mem_eigenspace_iff]
  apply Subtype.ext
  exact B.jOp_rho k

/-- Proposition 4.3 (double eigenvalue bounds): for `(N - 1) / 4 ≤ a < (N - 1) / 2`, every
eigenvalue `ν` of `jIntervalComplMatrix N a` satisfies
`-2 cos(π / N) + 4 cos(π(2a+1) / N) ≤ ν ≤ 2 cos(π / N) + 4 cos(π(2a+1) / N)`. -/
theorem double_eigenvalue_bounds {N a : ℕ} [NeZero N] (ha : 2 * a + 1 < N) (ha4 : N ≤ 4 * a + 1)
    {ν : ℝ} (hν : Module.End.HasEigenvalue (Matrix.toLin' (jIntervalComplMatrix N a)) ν) :
    -2 * Real.cos (Real.pi / (N : ℝ)) +
        4 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) ≤ ν ∧
      ν ≤ 2 * Real.cos (Real.pi / (N : ℝ)) +
        4 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  set s : ℕ := N - (2 * a + 1)
  obtain ⟨k, hk_ball⟩ := eigenvalue_mem_ball hν
  rw [Metric.mem_closedBall, Real.dist_eq] at hk_ball
  set xk : ℕ := a + 1 + k.1
  have hxk_lo : a + 1 ≤ xk := by omega
  have hxk_hi : xk + a + 1 ≤ N := by omega
  have hxk_lt : xk < N := by omega
  have hcompl_k : complEmbed N a k = (xk : ZMod N) := by
    simp only [complEmbed_eq, xk]; push_cast; ring
  have hdiag : jIntervalComplMatrix N a k k = jCoeffB N a (xk : ZMod N) := by
    simp only [jIntervalComplMatrix_eq, jMatrix_eq, hcompl_k, ↓reduceIte]
    have hne1 : (xk : ZMod N) ≠ (xk : ZMod N) + 1 := by
      intro h
      have h1 : ((1 : ℕ) : ZMod N) = 0 := by
        simpa using (show (1 : ZMod N) = 0 by linear_combination h.symm)
      have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1 N).mp h1)
      omega
    have hne2 : (xk : ZMod N) ≠ (xk : ZMod N) - 1 := by
      intro h
      have h1 : ((1 : ℕ) : ZMod N) = 0 := by
        simpa using (show (1 : ZMod N) = 0 by linear_combination h)
      have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1 N).mp h1)
      omega
    simp [hne1, hne2]
  have hrow_sum :
      (∑ j ∈ Finset.univ.erase k, ‖jIntervalComplMatrix N a k j‖) =
        -jCoeffA N a ((xk - 1 : ℕ) : ZMod N) - jCoeffA N a (xk : ZMod N) := by
    have hleft :
        (∑ j ∈ Finset.univ.erase k, if j.1 + 1 = k.1 then ‖jIntervalComplMatrix N a k j‖ else 0) =
          -jCoeffA N a ((xk - 1 : ℕ) : ZMod N) := by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hk0
      · have hxk0 : xk - 1 = a := by omega
        have hcast_a : (((xk - 1 : ℕ) : ZMod N)) = (a : ZMod N) := by rw [hxk0]
        rw [hcast_a, jCoeffA_at_a N a (by omega), neg_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with h
        · omega
        · rfl
      · rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
        · have hk_lt : k.1 < s := k.2
          have hk0' : 0 < k.1 := hk0
          have hj_emb : complEmbed N a ⟨k.1 - 1, by omega⟩ = ((xk - 1 : ℕ) : ZMod N) := by
            have h1 : ((a + 1 + (k.1 - 1) : ℕ) : ℤ) = (a : ℤ) + 1 + ((k.1 - 1 : ℕ) : ℤ) := by
              push_cast; ring
            have h2 : a + 1 + (k.1 - 1) = a + 1 + k.1 - 1 := by omega
            simp only [complEmbed_eq, xk]
            rw [← h1, h2, Int.cast_natCast]
          have hsub : (xk : ZMod N) - 1 = ((xk - 1 : ℕ) : ZMod N) := by
            have h1 : ((xk - 1 : ℕ) : ℤ) = (xk : ℤ) - 1 := by omega
            calc (xk : ZMod N) - 1 = Int.cast ((xk : ℤ) - 1) := by push_cast; ring
              _ = ((xk - 1 : ℕ) : ZMod N) := by rw [← h1, Int.cast_natCast]
          have hneg : jCoeffA N a ((xk - 1 : ℕ) : ZMod N) < 0 :=
            jCoeffA_neg_of_mem_compl (by omega) (by omega)
          have hne1 : ((xk - 1 : ℕ) : ZMod N) ≠ (xk : ZMod N) + 1 := by
            rw [← hsub]
            intro h
            have h2 : ((2 : ℕ) : ZMod N) = 0 := by
              simpa using (show (2 : ZMod N) = 0 by linear_combination h.symm)
            have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 N).mp h2)
            omega
          have hne2 : ((xk - 1 : ℕ) : ZMod N) ≠ (xk : ZMod N) := by
            rw [← hsub]
            intro h
            have h1 : ((1 : ℕ) : ZMod N) = 0 := by
              simpa using (show (1 : ZMod N) = 0 by linear_combination h.symm)
            have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1 N).mp h1)
            omega
          simp only [show k.1 - 1 + 1 = k.1 by omega, ↓reduceIte, jIntervalComplMatrix_eq,
            jMatrix_eq, hcompl_k, hj_emb, hsub, hne1, hne2, zero_add,
            Real.norm_eq_abs, abs_of_neg hneg]
        · intro j _ hj
          have hj' : j.1 + 1 ≠ k.1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
          simp [hj']
        · intro h
          refine absurd (Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩) h
          have hval := congrArg Fin.val h0; dsimp at hval; omega
    have hright :
        (∑ j ∈ Finset.univ.erase k, if k.1 + 1 = j.1 then ‖jIntervalComplMatrix N a k j‖ else 0) =
          -jCoeffA N a (xk : ZMod N) := by
      by_cases hk1 : k.1 + 1 < s
      · rw [Finset.sum_eq_single ⟨k.1 + 1, hk1⟩]
        · have hj_emb : complEmbed N a ⟨k.1 + 1, hk1⟩ = (xk : ZMod N) + 1 := by
            simp only [complEmbed_eq, xk]; push_cast; ring
          have hneg : jCoeffA N a (xk : ZMod N) < 0 :=
            jCoeffA_neg_of_mem_compl hxk_lo (by omega)
          have hne1 : (xk : ZMod N) + 1 ≠ (xk : ZMod N) := by
            intro h
            have h1 : ((1 : ℕ) : ZMod N) = 0 := by
              simpa using (show (1 : ZMod N) = 0 by linear_combination h)
            have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1 N).mp h1)
            omega
          have hne2 : (xk : ZMod N) + 1 ≠ (xk : ZMod N) - 1 := by
            intro h
            have h2 : ((2 : ℕ) : ZMod N) = 0 := by
              simpa using (show (2 : ZMod N) = 0 by linear_combination h)
            have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 N).mp h2)
            omega
          simp only [↓reduceIte, jIntervalComplMatrix_eq, jMatrix_eq, hcompl_k,
            hj_emb, hne1, hne2, add_zero, Real.norm_eq_abs, abs_of_neg hneg]
        · intro j _ hj
          have hj' : k.1 + 1 ≠ j.1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
          simp [hj']
        · intro h
          refine absurd (Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩) h
          have hval := congrArg Fin.val h0; dsimp at hval; omega
      · have hxtop : (xk : ZMod N) = -(a : ZMod N) - 1 := by
          have h1 : xk + a + 1 = N := by omega
          have h2 : ((xk + a + 1 : ℕ) : ZMod N) = (N : ZMod N) := congrArg Nat.cast h1
          rw [ZMod.natCast_self] at h2; push_cast at h2; linear_combination h2
        rw [hxtop, jCoeffA_at_neg_a_sub_one N a, neg_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with h
        · omega
        · rfl
    have hsplit :
        (∑ j ∈ Finset.univ.erase k, ‖jIntervalComplMatrix N a k j‖) =
          (∑ j ∈ Finset.univ.erase k, if j.1 + 1 = k.1 then ‖jIntervalComplMatrix N a k j‖ else 0) +
            (∑ j ∈ Finset.univ.erase k,
              if k.1 + 1 = j.1 then ‖jIntervalComplMatrix N a k j‖ else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      have hjk' : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      by_cases h1 : j.1 + 1 = k.1
      · simp [h1, show ¬(k.1 + 1 = j.1) by omega]
      · by_cases h2 : k.1 + 1 = j.1
        · simp [h1, h2]
        · have hj0 : jIntervalComplMatrix N a k j = 0 := by
            simp only [jIntervalComplMatrix_eq, jMatrix_eq]
            have hc1 : complEmbed N a j ≠ complEmbed N a k + 1 := by
              intro h
              by_cases hk1 : k.1 + 1 < s
              · have heq : complEmbed N a k + 1 = complEmbed N a ⟨k.1 + 1, hk1⟩ := by
                  simp only [complEmbed_eq]; push_cast; ring
                rw [heq] at h
                have hfin := Fin.mk.inj (complEmbed_injective (by omega) h)
                omega
              · have hktop : complEmbed N a k = -(a : ZMod N) - 1 := by
                  have hsum : xk + a + 1 = N := by omega
                  have hcast : ((xk + a + 1 : ℕ) : ZMod N) = 0 := by rw [hsum, ZMod.natCast_self]
                  rw [hcompl_k]; push_cast at hcast; linear_combination hcast
                have h0 : complEmbed N a j = -(a : ZMod N) := by rw [h, hktop]; ring
                have hj_mem := complEmbed_mem_compl (N := N) (a := a) (by omega) j
                rw [h0] at hj_mem
                exact hj_mem ⟨-(a : ℤ), by omega, by omega, by push_cast; ring⟩
            have hc2 : complEmbed N a j ≠ complEmbed N a k :=
              fun h ↦ hjk' (Fin.mk.inj (complEmbed_injective (by omega) h))
            have hc3 : complEmbed N a j ≠ complEmbed N a k - 1 := by
              intro h
              by_cases hk0 : 0 < k.1
              · have heq : complEmbed N a k - 1 = complEmbed N a ⟨k.1 - 1, by omega⟩ := by
                  simp only [complEmbed_eq]
                  have hsub : ((k.1 - 1 : ℕ) : ℤ) = (k.1 : ℤ) - 1 := by omega
                  rw [hsub]; push_cast; ring
                rw [heq] at h
                have hfin := Fin.mk.inj (complEmbed_injective (by omega) h)
                omega
              · have hk0' : k.1 = 0 := by omega
                have h0 : complEmbed N a j = (a : ZMod N) := by
                  rw [h]; simp only [complEmbed_eq, hk0']; push_cast; ring
                have hj_mem := complEmbed_mem_compl (N := N) (a := a) (by omega) j
                rw [h0] at hj_mem
                exact hj_mem ⟨(a : ℤ), by omega, by omega, by push_cast; ring⟩
            simp [hc1, hc2, hc3]
          simp [h1, h2, hj0]
    rw [hsplit, hleft, hright]; ring
  rw [hdiag, hrow_sum, abs_le] at hk_ball
  set θ : ℝ := 2 * Real.pi * (xk : ℝ) / (N : ℝ)
  set δ : ℝ := Real.pi / (N : ℝ)
  set γ : ℝ := Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)
  have hB_eq : jCoeffB N a (xk : ZMod N) = -2 * Real.cos γ * Real.cos θ := by
    simp only [jCoeffB_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hxk_lt, γ, θ]
  have hA_sum :
      -jCoeffA N a ((xk - 1 : ℕ) : ZMod N) - jCoeffA N a (xk : ZMod N) =
        -2 * Real.cos θ * Real.cos δ + 2 * Real.cos γ := by
    have hxk1_lt : xk - 1 < N := by omega
    have hxk1R : ((xk - 1 : ℕ) : ℝ) = (xk : ℝ) - 1 := by
      have : xk - 1 + 1 = xk := by omega
      have h2 : ((xk - 1 : ℕ) : ℝ) + 1 = (xk : ℝ) := by exact_mod_cast this
      linarith
    simp only [jCoeffA_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hxk1_lt, Nat.mod_eq_of_lt hxk_lt,
      hxk1R]
    have h1 : Real.pi * (2 * ((xk : ℝ) - 1) + 1) / (N : ℝ) = θ - δ := by
      simp only [θ, δ]; field_simp; ring
    have h2 : Real.pi * (2 * (xk : ℝ) + 1) / (N : ℝ) = θ + δ := by
      simp only [θ, δ]; field_simp
    rw [h1, h2, Real.cos_sub, Real.cos_add]; simp only [γ]; ring
  rw [hB_eq, hA_sum] at hk_ball
  have hγ_lo : Real.pi / 2 ≤ γ := by
    simp only [γ]; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hNpos]
    have haN : (N : ℝ) ≤ 4 * (a : ℝ) + 1 := by exact_mod_cast ha4
    nlinarith [Real.pi_pos]
  have hγ_hi : γ ≤ Real.pi := by
    simp only [γ, div_le_iff₀ hNpos]
    have haN : 2 * (a : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (le_of_lt ha)
    nlinarith [Real.pi_pos]
  have hcosγ_nonpos : Real.cos γ ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hγ_lo (by linarith [hγ_hi, Real.pi_pos])
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hNpos
  have hδ_le_pi : δ ≤ Real.pi := by
    simp only [δ, div_le_iff₀ hNpos]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (NeZero.pos N)
    nlinarith [Real.pi_pos]
  have hcosδ_lo : -1 ≤ Real.cos δ := Real.neg_one_le_cos δ
  have hcosδ_hi : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hcosθ_lo : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  -- Compare `δ` with `π - γ` to establish `0 ≤ cos δ + cos γ`.
  have hδ_le_sub : δ ≤ Real.pi - γ := by
    rw [le_sub_iff_add_le]; simp only [δ, γ]; rw [← add_div, div_le_iff₀ hNpos]
    have haN : 2 * (a : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast ha
    nlinarith [Real.pi_pos]
  have hcos_sub_le : Real.cos (Real.pi - γ) ≤ Real.cos δ :=
    Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hδ_pos) (by linarith) hδ_le_sub
  rw [Real.cos_pi_sub] at hcos_sub_le
  have hc1_nn : 0 ≤ 2 * Real.cos δ - 2 * Real.cos γ := by linarith
  have hc2_np : -2 * Real.cos δ - 2 * Real.cos γ ≤ 0 := by linarith
  change -2 * Real.cos δ + 4 * Real.cos γ ≤ ν ∧ ν ≤ 2 * Real.cos δ + 4 * Real.cos γ
  constructor
  · have hstep1 :
        -(2 * Real.cos δ - 2 * Real.cos γ) ≤ Real.cos θ * (2 * Real.cos δ - 2 * Real.cos γ) := by
      nlinarith
    linarith [hk_ball.1]
  · have hstep2 :
        Real.cos θ * (-2 * Real.cos δ - 2 * Real.cos γ) ≤
          (-1) * (-2 * Real.cos δ - 2 * Real.cos γ) := by
      nlinarith
    linarith [hk_ball.2]

/-- Proposition 4.3 for the double eigenvalues `B.doubleEig j` of a canonical eigenbasis
`B : JOrthonormalEigenbasis N a`. -/
theorem JOrthonormalEigenbasis.doubleEig_bounds {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 < N) (ha4 : N ≤ 4 * a + 1)
    (B : JOrthonormalEigenbasis N a) (j : Fin (N - (2 * a + 1))) :
    -2 * Real.cos (Real.pi / (N : ℝ)) +
        4 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) ≤ B.doubleEig j ∧
      B.doubleEig j ≤ 2 * Real.cos (Real.pi / (N : ℝ)) +
        4 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) := by
  have ha_le : 2 * a + 1 ≤ N := by omega
  refine double_eigenvalue_bounds ha ha4 ?_
  let w : Fin (N - (2 * a + 1)) → ℂ := fun c ↦ B.phiTilde j (complEmbed N a c)
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply B.orthonormal_basis.ne_zero (Sum.inr (Sum.inr j))
    ext x
    by_cases hx : x ∈ discreteIntervalCompl N a
    · rw [← range_complEmbed ha_le] at hx; obtain ⟨c, rfl⟩ := hx; exact congrFun hw0 c
    · exact B.phiTilde_supp j x hx
  have hw_eig :
      ((jIntervalComplMatrix N a).map Complex.ofReal).mulVec w = (B.doubleEig j : ℂ) • w := by
    ext r
    have h0 := congrFun (B.jOp_phiTilde j) (complEmbed N a r)
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    rw [← jMatrix_mulVec_eq_jOp, Matrix.mulVec, dotProduct] at h0
    simp only [Matrix.map_apply] at h0
    have hsum := sum_zmod_eq_sum_fin_of_support_subset_range (complEmbed_injective ha_le)
      (fun y ↦ (jMatrix N a (complEmbed N a r) y : ℂ) * B.phiTilde j y)
      (fun y hy ↦ by rw [range_complEmbed ha_le] at hy; simp [B.phiTilde_supp j y hy])
    rw [hsum] at h0
    simpa [Matrix.mulVec, dotProduct, jIntervalComplMatrix_eq, w] using h0
  exact hasEigenvalue_toLin'_of_map_ofReal hw_ne hw_eig

/-- Spectral Theorem (e): for `(N - 1) / 4 ≤ a < (N - 1) / 2`, the double eigenvalues
`{ν_1, ..., ν_s}` and simple eigenvalues `{μ_1, ..., μ_r}` of `J` are strictly separated:
`ν_j ≤ 2 cos(π / N) + 4 cos(π(2a+1) / N) ≤ μ_k` for all `j, k`. -/
theorem spectral_separation {N a : ℕ} [NeZero N] (ha : 2 * a + 1 < N) (ha4 : N ≤ 4 * a + 1)
    (B : JOrthonormalEigenbasis N a) (j : Fin (N - (2 * a + 1))) (k : Fin (4 * a + 2 - N)) :
    B.doubleEig j ≤ 2 * Real.cos (Real.pi / (N : ℝ)) +
        4 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) ∧
      2 * Real.cos (Real.pi / (N : ℝ)) +
        4 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) ≤ B.simpleEig k :=
  ⟨(B.doubleEig_bounds ha ha4 j).2, (B.simpleEig_bounds ha ha4 k).1⟩

end SpectralSeparation

end Papers.arxiv_2407_20379
