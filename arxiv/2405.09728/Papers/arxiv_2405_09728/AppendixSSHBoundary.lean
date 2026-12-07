/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Monkman, J. Sirker, "Hidden zero modes
   and topology of multiband non-Hermitian systems", arXiv:2405.09728 (v3),
   https://arxiv.org/abs/2405.09728v3, DOI: https://doi.org/10.1103/PhysRevLett.134.056601.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09728.AppendixSSH
public import TauCeti.Analysis.Complex.Sqrt

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Non-Hermitian SSH Adiabatic Deformation and `h_PRX` (`arXiv:2405.09728v3`, App. A)

Formalizes the second half of Appendix A of Monkman and Sirker (`arXiv:2405.09728v3`,
`hidden_arxiv_v4.tex`, lines 244–291, Eqs. (249)–(273), (285), and Fig. 4):

1. **Adiabatic Hermitian deformation and open-boundary accidental eigenmodes (lines 244–278,
   Eqs. (249)–(273))**: gap-preserving deformation on `|t₁ ± γ / 2| < 1`, hidden zero mode
   sequences `sshTruncatedRightVec` and `sshTruncatedLeftVec` (plus exact zero eigenvectors at
   `t₁ ± γ / 2 = 0`), and diagonal similarity
   `D_m⁻¹ M_ssh(t₁, γ, m) D_m = M_ssh(√(t₁² - (γ/2)²), 0, m)` for `|γ / 2| < |t₁|`, explaining
   the two zero-converging OBC eigenvalues at `γ = 4 / 3` (`2 / 3 < |t₁| < √(13 / 9)`) and
   `γ = 3` (`3 / 2 < |t₁| < √(13 / 4)`).
2. **Effective open-boundary Bloch Hamiltonian `h_PRX(k)` and line-290 analysis
   (lines 279–291, Eq. (285))**: counterexample at `t₁ = 0, γ = 4 / 3` (and all `|t₁| < |γ / 2|`)
   refuting unconditional Hermiticity and chirality, sharp equivalence `|γ / 2| ≤ |t₁|`, complete
   winding classification restoring the omitted `|γ / 2| = 1` boundary case (`0 < |t₁| < √2`), and
   Hermitian topological equivalence `|γ / 2| ≤ |t₁| < √(1 + (γ/2)²)`.

## Source correspondence

Monkman and Sirker (`arXiv:2405.09728v3`, `hidden_arxiv_v4.tex`):
Appendix A.1–A.2 (lines 244–291), Eqs. (249)–(273), (285), and Fig. 4.
-/
public section

noncomputable section

open PaperLib PaperLib.BlockToeplitz Filter MeasureTheory Module TauCeti
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology unitInterval

namespace Papers.arxiv_2405_09728

section Helpers

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma norm_fourier_unit (k : ℤ) (t : UnitAddCircle) :
    ‖(fourier (T := 1) k t : ℂ)‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

private lemma conj_fourier_one (t : UnitAddCircle) :
    starRingEnd ℂ (fourier (T := 1) 1 t : ℂ) = fourier (T := 1) (-1) t := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [fourier_coe_apply, fourier_coe_apply]
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (r : ℂ) / ((1 : ℝ) : ℂ) =
      ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (r : ℂ) / ((1 : ℝ) : ℂ) =
      -(((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, h2, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

private lemma conj_fourier_neg_one (t : UnitAddCircle) :
    starRingEnd ℂ (fourier (T := 1) (-1) t : ℂ) = fourier (T := 1) 1 t := by
  have h := congrArg (starRingEnd ℂ) (conj_fourier_one t)
  simpa using h.symm

private lemma finiteRange_reflected {n : ℕ} {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0) :
    ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff (reflectedSymbol A) j = 0 := fun j hj ↦ by
  rw [blochFourierCoeff_reflectedSymbol]; exact hM (-j) (by simpa using hj)

private lemma blockFiniteSection_range_one_coord {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0)
    (m : ℕ) (x : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) (r : Fin (m + 1)) (a : Fin n) :
    blockFiniteSection A m x (r, a) =
      (if _ : 0 < (r : ℕ) then
        ∑ b : Fin n, blochFourierCoeff A (-1) a b * x (⟨(r : ℕ) - 1, by omega⟩, b) else 0) +
      (∑ b : Fin n, blochFourierCoeff A 0 a b * x (r, b)) +
      (if _ : (r : ℕ) < m then
        ∑ b : Fin n, blochFourierCoeff A 1 a b * x (⟨(r : ℕ) + 1, by omega⟩, b) else 0) := by
  let g (c : Fin (m + 1)) := ∑ b : Fin n, blochFourierCoeff A ((c : ℤ) - r) a b * x (c, b)
  have hdec (c : Fin (m + 1)) : g c = (if (c : ℕ) + 1 = (r : ℕ) then g c else 0) +
      (if c = r then g c else 0) + (if (c : ℕ) = (r : ℕ) + 1 then g c else 0) := by
    by_cases h1 : (c : ℕ) + 1 = (r : ℕ)
    · have h2 : c ≠ r := fun h ↦ by subst h; omega
      simp [h1, h2, show (c : ℕ) ≠ (r : ℕ) + 1 by omega]
    · by_cases h2 : c = r
      · subst h2; simp
      · by_cases h3 : (c : ℕ) = (r : ℕ) + 1
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; simp [h2, h3]
        · have hg0 : g c = 0 := Finset.sum_eq_zero fun b _ ↦ by
            have : (c : ℕ) ≠ (r : ℕ) := fun h ↦ h2 (Fin.ext h)
            rw [hM _ (by omega)]; simp
          simp only [h1, h2, h3, ↓reduceIte, add_zero, hg0]
  rw [blockFiniteSection_apply_coord, Finset.sum_congr rfl fun c _ ↦ hdec c,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hL : (∑ c : Fin (m + 1), if (c : ℕ) + 1 = (r : ℕ) then g c else 0) =
      if _ : 0 < (r : ℕ) then
        ∑ b : Fin n, blochFourierCoeff A (-1) a b * x (⟨(r : ℕ) - 1, by omega⟩, b) else 0 := by
    split_ifs with hr
    · have hc : ∀ c : Fin (m + 1),
          ((c : ℕ) + 1 = (r : ℕ)) ↔ c = ⟨(r : ℕ) - 1, by omega⟩ := fun c ↦ by
        simp [Fin.ext_iff]; omega
      simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, g]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [show (⟨(r : ℕ) - 1, by omega⟩ : Fin (m + 1)).val - (r : ℤ) = -1 by dsimp; omega]
    · exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hR : (∑ c : Fin (m + 1), if (c : ℕ) = (r : ℕ) + 1 then g c else 0) =
      if _ : (r : ℕ) < m then
        ∑ b : Fin n, blochFourierCoeff A 1 a b * x (⟨(r : ℕ) + 1, by omega⟩, b) else 0 := by
    split_ifs with hr
    · have hc : ∀ c : Fin (m + 1),
          ((c : ℕ) = (r : ℕ) + 1) ↔ c = ⟨(r : ℕ) + 1, by omega⟩ := fun c ↦ by rw [Fin.ext_iff]
      simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, g]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [show (⟨(r : ℕ) + 1, by omega⟩ : Fin (m + 1)).val - (r : ℤ) = 1 by dsimp; omega]
    · exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ by have := c.isLt; omega
  rw [hL, hR]; simp [g]

private lemma circleWindingNumber_add_pert {c : ℂ} (k : ℤ) (b : C(UnitAddCircle, ℂ))
    (hc : c ≠ 0) (hb : ∀ t : UnitAddCircle, ‖b t‖ < ‖c‖) :
    (∀ t : UnitAddCircle, (ContinuousMap.const UnitAddCircle c * fourier (T := 1) k + b) t ≠ 0) ∧
      circleWindingNumber (ContinuousMap.const UnitAddCircle c * fourier (T := 1) k + b) = k := by
  let a : C(UnitAddCircle, ℂ) := ContinuousMap.const UnitAddCircle c * fourier (T := 1) k
  have hlt : ∀ t : UnitAddCircle, ‖(a + b) t - a t‖ < ‖a t‖ := fun t ↦ by
    have hna : ‖a t‖ = ‖c‖ := by
      rw [ContinuousMap.mul_apply, ContinuousMap.const_apply, norm_mul,
        norm_fourier_unit, mul_one]
    simpa [hna] using hb t
  have hw := circleWindingNumber_eq_of_norm_sub_lt hlt
  refine ⟨hw.1, hw.2.trans ?_⟩
  rw [circleWindingNumber_mul (fun _ ↦ hc) (fourier_apply_ne_zero k),
    circleWindingNumber_const hc, circleWindingNumber_fourier, zero_add]

private lemma winding_const_add_fourier_of_norm_lt {c : ℂ} (hc : ‖c‖ < 1) (k : ℤ) :
    (∀ t : UnitAddCircle, c + fourier (T := 1) k t ≠ 0) ∧
      circleWindingNumber (ContinuousMap.const UnitAddCircle c + fourier (T := 1) k) = k := by
  have hfn : ContinuousMap.const UnitAddCircle c + fourier (T := 1) k =
      ContinuousMap.const UnitAddCircle (1 : ℂ) * fourier (T := 1) k +
        ContinuousMap.const UnitAddCircle c := by ext t; simp [add_comm]
  rw [hfn]
  have hw := circleWindingNumber_add_pert k (ContinuousMap.const UnitAddCircle c) one_ne_zero
    fun _ ↦ by simpa using hc
  exact ⟨fun t ↦ by simpa [add_comm] using hw.1 t, hw.2⟩

private lemma winding_const_add_fourier_of_one_lt {c : ℂ} (hc : 1 < ‖c‖) (k : ℤ) :
    (∀ t : UnitAddCircle, c + fourier (T := 1) k t ≠ 0) ∧
      circleWindingNumber (ContinuousMap.const UnitAddCircle c + fourier (T := 1) k) = 0 := by
  let a : C(UnitAddCircle, ℂ) := ContinuousMap.const UnitAddCircle c
  have hc0 : c ≠ 0 := fun h ↦ by rw [h, norm_zero] at hc; linarith
  have hlt : ∀ t : UnitAddCircle, ‖(a + fourier (T := 1) k) t - a t‖ < ‖a t‖ := fun t ↦ by
    simpa [a, norm_fourier_unit] using hc
  have hw := circleWindingNumber_eq_of_norm_sub_lt hlt
  exact ⟨hw.1, hw.2.trans (circleWindingNumber_const hc0)⟩

private lemma exists_zero_const_add_fourier_of_norm_eq_one {c : ℂ}
    (hnorm : ‖c‖ = 1) (hsq : (c ^ 2).im = 0) {k : ℤ} (hk : k = 1 ∨ k = -1) :
    ∃ t : UnitAddCircle, c + fourier (T := 1) k t = 0 := by
  have hnsq : c.re ^ 2 + c.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hnorm
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at this; linarith
  have him : c.re = 0 ∨ c.im = 0 := by
    have h1 : 2 * c.re * c.im = 0 := by have := hsq; rw [sq, Complex.mul_im] at this; linarith
    rcases mul_eq_zero.mp h1 with h2 | him0
    · exact Or.inl (by linarith)
    · exact Or.inr him0
  have hfour : ∀ r : ℝ, (fourier (T := 1) k ((r : ℝ) : UnitAddCircle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ)) := fun r ↦ by
    rw [fourier_coe_apply]; simp
  have hcase : c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I := by
    rcases him with hre | him0
    · have him2 : c.im ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp him2 with him1 | himm1
      · exact Or.inr (Or.inr (Or.inl (Complex.ext hre him1)))
      · exact Or.inr (Or.inr (Or.inr (Complex.ext (by simp [hre]) (by simp [himm1]))))
    · have hre2 : c.re ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp hre2 with hre1 | hrem1
      · exact Or.inl (Complex.ext hre1 him0)
      · exact Or.inr (Or.inl (Complex.ext (by simp [hrem1]) (by simp [him0])))
  have hpidiv2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast; exact Complex.exp_pi_div_two_mul_I
  have hinvI : (Complex.I : ℂ)⁻¹ = -Complex.I := by simp
  rcases hcase with rfl | rfl | rfl | rfl
  · refine ⟨((1 / 2 : ℝ) : UnitAddCircle), ?_⟩; rw [hfour]
    rcases hk with rfl | rfl
    · rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]; ring
    · rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) =
        -((Real.pi : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg,
        Complex.exp_pi_mul_I]; norm_num
  · refine ⟨(0 : UnitAddCircle), ?_⟩
    change (-1 : ℂ) + fourier (T := 1) k ((0 : ℝ) : UnitAddCircle) = 0; rw [hfour]; simp
  · rcases hk with rfl | rfl
    · refine ⟨((3 / 4 : ℝ) : UnitAddCircle), ?_⟩; rw [hfour]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((3 / 4 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, hpidiv2]; ring
    · refine ⟨((1 / 4 : ℝ) : UnitAddCircle), ?_⟩; rw [hfour]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ) =
        -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, hpidiv2, hinvI]; ring
  · rcases hk with rfl | rfl
    · refine ⟨((1 / 4 : ℝ) : UnitAddCircle), ?_⟩; rw [hfour]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, hpidiv2]; ring
    · refine ⟨((3 / 4 : ℝ) : UnitAddCircle), ?_⟩; rw [hfour]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * ((3 / 4 : ℝ) : ℂ) =
        -((Real.pi : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_add, Complex.exp_pi_mul_I, hpidiv2,
        show (-1 : ℂ) * Complex.I = -Complex.I by ring, inv_neg, hinvI]; ring

end Helpers

section SSHAdiabaticAndOpenBoundary

/-- Linear deformation path `s ↦ sshSymbol (t₁ - s * (γ / 2)) ((1 - s) * γ)` interpolating
upper-right hopping from `t₁ + γ / 2` to `t₁ - γ / 2` while fixing lower-left hopping at
`t₁ - γ / 2`. -/
def sshDeformSymbol (t₁ γ s : ℝ) : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ) :=
  sshSymbol (t₁ - s * (γ / 2)) ((1 - s) * γ)

theorem sshDeformSymbol_def (t₁ γ s : ℝ) :
    sshDeformSymbol t₁ γ s = sshSymbol (t₁ - s * (γ / 2)) ((1 - s) * γ) := by
  simp only [sshDeformSymbol]

@[simp]
theorem sshDeformSymbol_apply_00 (t₁ γ s : ℝ) (t : UnitAddCircle) :
    sshDeformSymbol t₁ γ s t 0 0 = 0 := by simp [sshDeformSymbol]

@[simp]
theorem sshDeformSymbol_apply_11 (t₁ γ s : ℝ) (t : UnitAddCircle) :
    sshDeformSymbol t₁ γ s t 1 1 = 0 := by simp [sshDeformSymbol]

@[simp]
theorem sshDeformSymbol_apply_01 (t₁ γ s : ℝ) (t : UnitAddCircle) :
    sshDeformSymbol t₁ γ s t 0 1 =
      (((1 - s) * (t₁ + γ / 2) + s * (t₁ - γ / 2) : ℝ) : ℂ) + fourier (T := 1) (-1) t := by
  simp only [sshDeformSymbol, sshSymbol_apply_01]; congr 2; ring

@[simp]
theorem sshDeformSymbol_apply_10 (t₁ γ s : ℝ) (t : UnitAddCircle) :
    sshDeformSymbol t₁ γ s t 1 0 = ((t₁ - γ / 2 : ℝ) : ℂ) + fourier (T := 1) 1 t := by
  simp only [sshDeformSymbol, sshSymbol_apply_10]; congr 2; ring

theorem sshDeformSymbol_zero (t₁ γ : ℝ) :
    sshDeformSymbol t₁ γ 0 = sshSymbol t₁ γ := by simp [sshDeformSymbol]

theorem sshDeformSymbol_one (t₁ γ : ℝ) :
    sshDeformSymbol t₁ γ 1 = sshSymbol (t₁ - γ / 2) 0 := by simp [sshDeformSymbol]

/-- Gap-preserving adiabatic deformation of the non-Hermitian SSH Hamiltonian on
`|t₁ ± γ / 2| < 1` to the chiral Hermitian SSH Hamiltonian `sshSymbol (t₁ - γ / 2) 0`. -/
theorem ssh_adiabatic_hermitian_deformation {t₁ γ : ℝ}
    (h1 : |t₁ + γ / 2| < 1) (h2 : |t₁ - γ / 2| < 1) :
    let path : I → C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ) := fun s ↦ sshDeformSymbol t₁ γ s.1
    Continuous (fun p : I × UnitAddCircle ↦ path p.1 p.2) ∧
    path 0 = sshSymbol t₁ γ ∧
    path 1 = sshSymbol (t₁ - γ / 2) 0 ∧
    (∀ t : UnitAddCircle,
      (path 1 t).IsHermitian ∧ pauliZ * path 1 t * pauliZ = -(path 1 t)ᴴ) ∧
    (∀ s : I, ∀ t : UnitAddCircle, (path s t).det ≠ 0) ∧
    (∀ s : I,
      circleWindingNumber (sshUpperEntry (t₁ - s.1 * (γ / 2)) ((1 - s.1) * γ)) = -1 ∧
      circleWindingNumber (sshLowerEntry (t₁ - s.1 * (γ / 2)) ((1 - s.1) * γ)) = 1 ∧
      circleWindingNumber (detContinuousMap (path s)) = 0 ∧
      splittingNullity (path s) = 2) := by
  intro path
  have hcont : Continuous (fun p : I × UnitAddCircle ↦ path p.1 p.2) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [path] using continuous_const
    · have hfn : (fun p : I × UnitAddCircle ↦ path p.1 p.2 0 1) = fun p ↦
          (((1 - p.1.1) * (t₁ + γ / 2) + p.1.1 * (t₁ - γ / 2) : ℝ) : ℂ) +
            (fourier (T := 1) (-1) p.2 : ℂ) := funext fun p ↦ by simp [path]
      change Continuous (fun p : I × UnitAddCircle ↦ path p.1 p.2 0 1)
      rw [hfn]
      have hf1 : Continuous (fun p : I × UnitAddCircle ↦ (fourier (T := 1) (-1) p.2 : ℂ)) :=
        Continuous.subtype_val (by fun_prop)
      refine Continuous.add (Complex.continuous_ofReal.comp ?_) hf1
      exact (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)).comp continuous_fst
    · have hfn : (fun p : I × UnitAddCircle ↦ path p.1 p.2 1 0) = fun p ↦
          ((t₁ - γ / 2 : ℝ) : ℂ) + (fourier (T := 1) 1 p.2 : ℂ) := funext fun p ↦ by simp [path]
      change Continuous (fun p : I × UnitAddCircle ↦ path p.1 p.2 1 0)
      rw [hfn]
      have hf1 : Continuous (fun p : I × UnitAddCircle ↦ (fourier (T := 1) 1 p.2 : ℂ)) :=
        Continuous.subtype_val (by fun_prop)
      exact continuous_const.add hf1
    · simpa [path] using continuous_const
  have hs_bounds : ∀ s : I,
      |(t₁ - s.1 * (γ / 2)) + (1 - s.1) * γ / 2| < 1 ∧
      |(t₁ - s.1 * (γ / 2)) - (1 - s.1) * γ / 2| < 1 := fun s ↦ by
    have hs0 : 0 ≤ s.1 := s.2.1; have hs1 : s.1 ≤ 1 := s.2.2
    have hu_eq : (t₁ - s.1 * (γ / 2)) + (1 - s.1) * γ / 2 =
        (1 - s.1) * (t₁ + γ / 2) + s.1 * (t₁ - γ / 2) := by ring
    have hl_eq : (t₁ - s.1 * (γ / 2)) - (1 - s.1) * γ / 2 = t₁ - γ / 2 := by ring
    rw [hu_eq, hl_eq]; refine ⟨?_, h2⟩
    have htri : |(1 - s.1) * (t₁ + γ / 2) + s.1 * (t₁ - γ / 2)| ≤
        (1 - s.1) * |t₁ + γ / 2| + s.1 * |t₁ - γ / 2| := by
      calc |(1 - s.1) * (t₁ + γ / 2) + s.1 * (t₁ - γ / 2)|
          ≤ |(1 - s.1) * (t₁ + γ / 2)| + |s.1 * (t₁ - γ / 2)| := abs_add_le _ _
        _ = |1 - s.1| * |t₁ + γ / 2| + |s.1| * |t₁ - γ / 2| := by rw [abs_mul, abs_mul]
        _ = (1 - s.1) * |t₁ + γ / 2| + s.1 * |t₁ - γ / 2| := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg hs0]
    have h1m : 0 ≤ 1 - s.1 := by linarith
    have hstrict : (1 - s.1) * |t₁ + γ / 2| + s.1 * |t₁ - γ / 2| < 1 := by
      have ha : (1 - s.1) * |t₁ + γ / 2| ≤ (1 - s.1) * 1 := mul_le_mul_of_nonneg_left h1.le h1m
      rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
      · rw [← hs_zero]; simpa using h1
      · have hb' : s.1 * |t₁ - γ / 2| < s.1 * 1 := mul_lt_mul_of_pos_left h2 hs_pos
        linarith
    exact lt_of_le_of_lt htri hstrict
  refine ⟨hcont, sshDeformSymbol_zero t₁ γ, sshDeformSymbol_one t₁ γ, fun t ↦ ?_,
    fun s ↦ (sshSymbol_det_ne_zero_iff _ _).mpr
      ⟨(hs_bounds s).1.ne, (hs_bounds s).2.ne⟩, fun s ↦ ?_⟩
  · change (sshDeformSymbol t₁ γ 1 t).IsHermitian ∧
      pauliZ * sshDeformSymbol t₁ γ 1 t * pauliZ = -(sshDeformSymbol t₁ γ 1 t)ᴴ
    rw [sshDeformSymbol_one]
    exact ⟨(sshSymbol_isHermitian_iff (t₁ - γ / 2) 0).mpr rfl t,
      (sshSymbol_chiral_iff (t₁ - γ / 2) 0).mpr rfl t⟩
  · obtain ⟨hu, hl⟩ := hs_bounds s
    have hgap : ∀ t : UnitAddCircle, (path s t).det ≠ 0 :=
      (sshSymbol_det_ne_zero_iff _ _).mpr ⟨hu.ne, hl.ne⟩
    have hw1 := (ssh_winding1_eq (t₁ - s.1 * (γ / 2)) ((1 - s.1) * γ)).1 hu
    have hw2 := (ssh_winding2_eq (t₁ - s.1 * (γ / 2)) ((1 - s.1) * γ)).1 hl
    refine ⟨hw1, hw2, ?_, ?_⟩
    · change circleWindingNumber (detContinuousMap (sshDeformSymbol t₁ γ s.1)) = 0
      rw [sshDeformSymbol_def, ssh_total_winding_eq hgap, hw1, hw2]; norm_num
    · change splittingNullity (sshDeformSymbol t₁ γ s.1) = 2
      rw [sshDeformSymbol_def, ssh_splittingNullity_eq hgap, hw1, hw2]; rfl

/-- Finite truncated left zero mode `w` of the reflected non-Hermitian SSH chain. -/
def sshTruncatedLeftVec (t₁ γ : ℝ) (m : ℕ) : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) :=
  WithLp.toLp 2 fun p : Fin (m + 1) × Fin 2 ↦
    if p.2 = 0 then
      ((Real.sqrt (1 - (t₁ - γ / 2) ^ 2) * (-(t₁ - γ / 2)) ^ (p.1 : ℕ) : ℝ) : ℂ)
    else 0

theorem sshTruncatedLeftVec_def (t₁ γ : ℝ) (m : ℕ) :
    sshTruncatedLeftVec t₁ γ m = WithLp.toLp 2 fun p : Fin (m + 1) × Fin 2 ↦
      if p.2 = 0 then
        ((Real.sqrt (1 - (t₁ - γ / 2) ^ 2) * (-(t₁ - γ / 2)) ^ (p.1 : ℕ) : ℝ) : ℂ)
      else 0 := by simp only [sshTruncatedLeftVec]

@[simp]
theorem sshTruncatedLeftVec_apply (t₁ γ : ℝ) (m : ℕ) (p : Fin (m + 1) × Fin 2) :
    sshTruncatedLeftVec t₁ γ m p =
      if p.2 = 0 then
        ((Real.sqrt (1 - (t₁ - γ / 2) ^ 2) * (-(t₁ - γ / 2)) ^ (p.1 : ℕ) : ℝ) : ℂ)
      else 0 := by simp only [sshTruncatedLeftVec, WithLp.ofLp_toLp]

private lemma norm_sq_geom_finite_vec
    (v : ∀ m : ℕ, EuclideanSpace ℂ (Fin (m + 1) × Fin 2))
    (a₀ : Fin 2) (u : ℝ) (hu : |u| < 1)
    (hv : ∀ (m : ℕ) (p : Fin (m + 1) × Fin 2),
      v m p = if p.2 = a₀ then ((Real.sqrt (1 - u ^ 2) * (-u) ^ (p.1 : ℕ) : ℝ) : ℂ) else 0)
    (m : ℕ) :
    ‖v m‖ ^ 2 = 1 - (u ^ 2) ^ (m + 1) := by
  have hu2 : u ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  have hterm : ∀ r : Fin (m + 1),
      ∑ b : Fin 2, ‖v m (r, b)‖ ^ 2 = (1 - u ^ 2) * (u ^ 2) ^ (r : ℕ) := fun r ↦ by
    have hsq1 : ‖((Real.sqrt (1 - u ^ 2) * (-u) ^ (r : ℕ) : ℝ) : ℂ)‖ ^ 2 =
        (1 - u ^ 2) * (u ^ 2) ^ (r : ℕ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (by linarith), ← pow_mul, mul_comm (r : ℕ) 2, pow_mul, neg_sq]
    rcases fin2_cases a₀ with rfl | rfl
    · simp only [Fin.sum_univ_two, hv, ↓reduceIte, Fin.reduceEq, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, hsq1]
    · simp only [Fin.sum_univ_two, hv, Fin.reduceEq, ↓reduceIte, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, hsq1]
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hgeom := geom_sum_mul (u ^ 2) (m + 1); linarith

private lemma tendsto_norm_geom_finite_vec
    (v : ∀ m : ℕ, EuclideanSpace ℂ (Fin (m + 1) × Fin 2))
    (a₀ : Fin 2) (u : ℝ) (hu : |u| < 1)
    (hv : ∀ (m : ℕ) (p : Fin (m + 1) × Fin 2),
      v m p = if p.2 = a₀ then ((Real.sqrt (1 - u ^ 2) * (-u) ^ (p.1 : ℕ) : ℝ) : ℂ) else 0) :
    Tendsto (fun m : ℕ ↦ ‖v m‖) atTop (𝓝 1) := by
  have hu2 : u ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have hlim : Tendsto (fun m : ℕ ↦ Real.sqrt (1 - (u ^ 2) ^ (m + 1))) atTop (𝓝 1) := by
    have hpow : Tendsto (fun m : ℕ ↦ (u ^ 2) ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg u) hu2).comp (tendsto_add_atTop_nat 1)
    have hcomp := (Real.continuous_sqrt.tendsto (1 - 0)).comp (tendsto_const_nhds.sub hpow)
    simpa only [sub_zero, Real.sqrt_one, Function.comp_def] using hcomp
  refine hlim.congr fun m ↦ ?_
  rw [← norm_sq_geom_finite_vec v a₀ u hu hv m, Real.sqrt_sq (norm_nonneg _)]

/-- Exact boundary-leakage vector `H_m v_m` for the truncated right SSH zero mode. -/
theorem blockFiniteSection_sshTruncatedRightVec (t₁ γ : ℝ) (m : ℕ) :
    blockFiniteSection (sshSymbol t₁ γ) m (sshTruncatedRightVec t₁ γ m) =
      -((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (m + 1) : ℝ) : ℂ) •
        PiLp.single 2 (⟨m, Nat.lt_succ_self m⟩, (0 : Fin 2)) (1 : ℂ) := by
  ext ⟨r, a⟩
  rw [blockFiniteSection_range_one_coord (blochFourierCoeff_sshSymbol_of_one_lt t₁ γ)]
  simp only [blochFourierCoeff_sshSymbol_neg_one, blochFourierCoeff_sshSymbol_zero,
    blochFourierCoeff_sshSymbol_one, sshTruncatedRightVec_apply]
  rcases fin2_cases a with rfl | rfl
  · simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, dite_eq_ite,
      ite_self, zero_add, one_mul, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Prod.mk.injEq,
      and_true]
    by_cases hrm : (r : ℕ) < m
    · have hne : r ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h ↦ by subst h; simp at hrm
      simp only [hrm, ↓reduceIte, hne, mul_zero]; push_cast; rw [pow_succ']; ring
    · have hrm_eq : (r : ℕ) = m := by have := r.isLt; omega
      have heq : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hrm_eq
      subst heq
      simp only [lt_self_iff_false, ↓reduceIte, mul_one]
      push_cast; rw [pow_succ']; ring
  · simp [Fin.sum_univ_two]

/-- Exact norm `‖H_m v_m‖ = |t₁ + γ / 2|^{m+1} √(1 - (t₁ + γ / 2)²)` for `|t₁ + γ / 2| < 1`. -/
theorem norm_blockFiniteSection_sshTruncatedRightVec
    {t₁ γ : ℝ} (_h : |t₁ + γ / 2| < 1) (m : ℕ) :
    ‖blockFiniteSection (sshSymbol t₁ γ) m (sshTruncatedRightVec t₁ γ m)‖ =
      |t₁ + γ / 2| ^ (m + 1) * Real.sqrt (1 - (t₁ + γ / 2) ^ 2) := by
  rw [blockFiniteSection_sshTruncatedRightVec, norm_smul, PiLp.norm_single, norm_one, mul_one,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]

/-- `sshTruncatedRightVec t₁ γ` is a hidden zero mode sequence of
`blockFiniteSection (sshSymbol t₁ γ)` whenever `0 < |t₁ + γ / 2| < 1`. -/
theorem sshTruncatedRightVec_isHiddenZeroModeSeq {t₁ γ : ℝ}
    (hpos : 0 < |t₁ + γ / 2|) (hlt : |t₁ + γ / 2| < 1) :
    IsHiddenZeroModeSeq (fun m ↦ blockFiniteSection (sshSymbol t₁ γ) m)
      (sshTruncatedRightVec t₁ γ) := by
  rw [isHiddenZeroModeSeq_iff]
  have hspos : 0 < Real.sqrt (1 - (t₁ + γ / 2) ^ 2) :=
    Real.sqrt_pos.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg (t₁ + γ / 2)])
  have hune : (t₁ + γ / 2 : ℝ) ≠ 0 := abs_pos.mp hpos
  refine ⟨Eventually.of_forall fun m E₀ heig ↦ ?_,
    tendsto_norm_geom_finite_vec (sshTruncatedRightVec t₁ γ) 1 (t₁ + γ / 2) hlt
      (fun m p ↦ by
        rw [sshTruncatedRightVec_apply]
        rcases fin2_cases p.2 with h | h <;> simp [h]),
    ?_⟩
  · have hc1 := congrArg (fun x : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) ↦
      x ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), (1 : Fin 2))) heig
    rw [PiLp.smul_apply, smul_eq_mul, sshTruncatedRightVec_apply,
      blockFiniteSection_sshTruncatedRightVec, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply] at hc1
    have hneq : ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), (1 : Fin 2)) ≠
        ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), (0 : Fin 2)) := by simp
    simp only [hneq, ↓reduceIte, mul_zero, Fin.reduceEq] at hc1
    have hv1 : ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ m : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero hspos.ne' (pow_ne_zero m (neg_ne_zero.mpr hune)))
    have hE0 : E₀ = 0 := (mul_eq_zero.mp hc1.symm).resolve_right hv1
    have hc0 := congrArg (fun x : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) ↦
      x ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), (0 : Fin 2))) heig
    rw [blockFiniteSection_sshTruncatedRightVec, hE0, zero_smul, PiLp.zero_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply] at hc0
    simp only [↓reduceIte, mul_one, neg_eq_zero, Complex.ofReal_eq_zero, mul_eq_zero] at hc0
    rcases hc0 with h0 | h0
    · exact hspos.ne' h0
    · exact hune (neg_eq_zero.mp (eq_zero_of_pow_eq_zero h0))
  · simp_rw [norm_blockFiniteSection_sshTruncatedRightVec hlt]
    have hpow : Tendsto (fun m : ℕ ↦ |t₁ + γ / 2| ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hlt).comp (tendsto_add_atTop_nat 1)
    simpa using hpow.mul_const (Real.sqrt (1 - (t₁ + γ / 2) ^ 2))

/-- When `t₁ + γ / 2 = 0`, the truncated right SSH vector is nonzero and an exact zero
eigenvector of `blockFiniteSection (sshSymbol t₁ γ) m`. -/
theorem sshTruncatedRightVec_exact_zero_of_add_eq_zero {t₁ γ : ℝ}
    (h : t₁ + γ / 2 = 0) (m : ℕ) :
    sshTruncatedRightVec t₁ γ m ≠ 0 ∧
      blockFiniteSection (sshSymbol t₁ γ) m (sshTruncatedRightVec t₁ γ m) = 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hp := congrArg (fun x : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) ↦
      x ((⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)), (1 : Fin 2))) h0
    simp [sshTruncatedRightVec_apply, h] at hp
  · rw [blockFiniteSection_sshTruncatedRightVec, h]
    simp

/-- Exact boundary-leakage vector `H̃_m w_m` for the truncated left SSH zero mode. -/
theorem blockFiniteSection_reflected_sshTruncatedLeftVec (t₁ γ : ℝ) (m : ℕ) :
    blockFiniteSection (reflectedSymbol (sshSymbol t₁ γ)) m (sshTruncatedLeftVec t₁ γ m) =
      -((Real.sqrt (1 - (t₁ - γ / 2) ^ 2) * (-(t₁ - γ / 2)) ^ (m + 1) : ℝ) : ℂ) •
        PiLp.single 2 (⟨m, Nat.lt_succ_self m⟩, (1 : Fin 2)) (1 : ℂ) := by
  ext ⟨r, a⟩
  rw [blockFiniteSection_range_one_coord
    (finiteRange_reflected (blochFourierCoeff_sshSymbol_of_one_lt t₁ γ))]
  simp only [blochFourierCoeff_reflectedSymbol, neg_neg, neg_zero,
    blochFourierCoeff_sshSymbol_one, blochFourierCoeff_sshSymbol_zero,
    blochFourierCoeff_sshSymbol_neg_one, sshTruncatedLeftVec_apply]
  rcases fin2_cases a with rfl | rfl
  · simp
  · simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, dite_eq_ite,
      ite_self, zero_add, one_mul, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Prod.mk.injEq,
      and_true]
    by_cases hrm : (r : ℕ) < m
    · have hne : r ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h ↦ by subst h; simp at hrm
      simp only [hrm, ↓reduceIte, hne, mul_zero]; push_cast; rw [pow_succ']; ring
    · have hrm_eq : (r : ℕ) = m := by have := r.isLt; omega
      have heq : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hrm_eq
      subst heq
      simp only [lt_self_iff_false, ↓reduceIte, mul_one]
      push_cast; rw [pow_succ']; ring

/-- Exact norm `‖H̃_m w_m‖ = |t₁ - γ / 2|^{m+1} √(1 - (t₁ - γ / 2)²)` for `|t₁ - γ / 2| < 1`. -/
theorem norm_blockFiniteSection_reflected_sshTruncatedLeftVec {t₁ γ : ℝ}
    (_h : |t₁ - γ / 2| < 1) (m : ℕ) :
    ‖blockFiniteSection (reflectedSymbol (sshSymbol t₁ γ)) m (sshTruncatedLeftVec t₁ γ m)‖ =
      |t₁ - γ / 2| ^ (m + 1) * Real.sqrt (1 - (t₁ - γ / 2) ^ 2) := by
  rw [blockFiniteSection_reflected_sshTruncatedLeftVec, norm_smul, PiLp.norm_single, norm_one,
    mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]

/-- `sshTruncatedLeftVec t₁ γ` is a hidden zero mode sequence of
`blockFiniteSection (reflectedSymbol (sshSymbol t₁ γ))` whenever `0 < |t₁ - γ / 2| < 1`. -/
theorem sshTruncatedLeftVec_isHiddenZeroModeSeq {t₁ γ : ℝ}
    (hpos : 0 < |t₁ - γ / 2|) (hlt : |t₁ - γ / 2| < 1) :
    IsHiddenZeroModeSeq (fun m ↦ blockFiniteSection (reflectedSymbol (sshSymbol t₁ γ)) m)
      (sshTruncatedLeftVec t₁ γ) := by
  rw [isHiddenZeroModeSeq_iff]
  have hspos : 0 < Real.sqrt (1 - (t₁ - γ / 2) ^ 2) :=
    Real.sqrt_pos.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg (t₁ - γ / 2)])
  have hwne : (t₁ - γ / 2 : ℝ) ≠ 0 := abs_pos.mp hpos
  refine ⟨Eventually.of_forall fun m E₀ heig ↦ ?_,
    tendsto_norm_geom_finite_vec (sshTruncatedLeftVec t₁ γ) 0 (t₁ - γ / 2) hlt
      (sshTruncatedLeftVec_apply t₁ γ),
    ?_⟩
  · have hc0 := congrArg (fun x : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) ↦
      x ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), (0 : Fin 2))) heig
    rw [PiLp.smul_apply, smul_eq_mul, sshTruncatedLeftVec_apply,
      blockFiniteSection_reflected_sshTruncatedLeftVec, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply] at hc0
    have hneq : ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), (0 : Fin 2)) ≠
        ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), (1 : Fin 2)) := by simp
    simp only [hneq, ↓reduceIte, mul_zero] at hc0
    have hv0 : ((Real.sqrt (1 - (t₁ - γ / 2) ^ 2) * (-(t₁ - γ / 2)) ^ m : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero hspos.ne' (pow_ne_zero m (neg_ne_zero.mpr hwne)))
    have hE0 : E₀ = 0 := (mul_eq_zero.mp hc0.symm).resolve_right hv0
    have hc1 := congrArg (fun x : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) ↦
      x ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), (1 : Fin 2))) heig
    rw [blockFiniteSection_reflected_sshTruncatedLeftVec, hE0, zero_smul, PiLp.zero_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply] at hc1
    simp only [↓reduceIte, mul_one, neg_eq_zero, Complex.ofReal_eq_zero, mul_eq_zero] at hc1
    rcases hc1 with h0 | h0
    · exact hspos.ne' h0
    · exact hwne (neg_eq_zero.mp (eq_zero_of_pow_eq_zero h0))
  · simp_rw [norm_blockFiniteSection_reflected_sshTruncatedLeftVec hlt]
    have hpow : Tendsto (fun m : ℕ ↦ |t₁ - γ / 2| ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hlt).comp (tendsto_add_atTop_nat 1)
    simpa using hpow.mul_const (Real.sqrt (1 - (t₁ - γ / 2) ^ 2))

/-- When `t₁ - γ / 2 = 0`, the truncated left SSH vector is nonzero and an exact zero
eigenvector of `blockFiniteSection (reflectedSymbol (sshSymbol t₁ γ)) m`. -/
theorem sshTruncatedLeftVec_exact_zero_of_sub_eq_zero {t₁ γ : ℝ}
    (h : t₁ - γ / 2 = 0) (m : ℕ) :
    sshTruncatedLeftVec t₁ γ m ≠ 0 ∧
      blockFiniteSection (reflectedSymbol (sshSymbol t₁ γ)) m
        (sshTruncatedLeftVec t₁ γ m) = 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hp := congrArg (fun x : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) ↦
      x ((⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)), (0 : Fin 2))) h0
    simp [sshTruncatedLeftVec_apply, h] at hp
  · rw [blockFiniteSection_reflected_sshTruncatedLeftVec, h]
    simp

/-- Open-boundary finite-chain matrix `M_ssh(t₁, γ, m)` of
`blockFiniteSection (sshSymbol t₁ γ) m`. -/
def sshFiniteMatrix (t₁ γ : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) ℂ :=
  Matrix.of fun p q ↦ blochFourierCoeff (sshSymbol t₁ γ) ((q.1 : ℤ) - p.1) p.2 q.2

theorem sshFiniteMatrix_def (t₁ γ : ℝ) (m : ℕ) :
    sshFiniteMatrix t₁ γ m = Matrix.of fun p q : Fin (m + 1) × Fin 2 ↦
      blochFourierCoeff (sshSymbol t₁ γ) ((q.1 : ℤ) - p.1) p.2 q.2 := by simp only [sshFiniteMatrix]

@[simp]
theorem sshFiniteMatrix_apply (t₁ γ : ℝ) (m : ℕ) (p q : Fin (m + 1) × Fin 2) :
    sshFiniteMatrix t₁ γ m p q =
      blochFourierCoeff (sshSymbol t₁ γ) ((q.1 : ℤ) - p.1) p.2 q.2 := by
  simp only [sshFiniteMatrix, Matrix.of_apply]

theorem toEuclideanLin_sshFiniteMatrix (t₁ γ : ℝ) (m : ℕ) :
    Matrix.toEuclideanLin (sshFiniteMatrix t₁ γ m) =
      (blockFiniteSection (sshSymbol t₁ γ) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) := by
  ext v ⟨r, a⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    ContinuousLinearMap.coe_coe, blockFiniteSection_apply_coord, sshFiniteMatrix_apply]

private lemma ssh_hermitian_finite_isSymmetric (t_eff : ℝ) (m : ℕ) :
    (blockFiniteSection (sshSymbol t_eff 0) m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 2)).IsSymmetric := by
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [ContinuousLinearMap.coe_coe, blockFiniteSection_apply_coord, Fintype.sum_prod_type]
  have hconj : ∀ (r c : Fin (m + 1)) (a b : Fin 2),
      star (blochFourierCoeff (sshSymbol t_eff 0) ((c : ℤ) - r) a b) =
        blochFourierCoeff (sshSymbol t_eff 0) ((r : ℤ) - c) b a := fun r c a b ↦ by
    obtain ⟨j, hj⟩ : ∃ j : ℤ, (c : ℤ) - r = j := ⟨_, rfl⟩
    have hneg : (r : ℤ) - c = -j := by omega
    rw [hj, hneg]
    rcases eq_or_ne j 0 with rfl | hj0
    · rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp
    · rcases eq_or_ne j 1 with rfl | hj1
      · rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp
      · rcases eq_or_ne j (-1) with rfl | hjm1
        · rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp
        · have h1 : 1 < j.natAbs := by omega
          have h2 : 1 < (-j).natAbs := by omega
          rw [blochFourierCoeff_sshSymbol_of_one_lt t_eff 0 j h1,
            blochFourierCoeff_sshSymbol_of_one_lt t_eff 0 (-j) h2]
          simp
  simp only [RCLike.inner_apply, map_sum, map_mul, starRingEnd_apply, Finset.mul_sum,
    Finset.sum_mul]
  conv_lhs =>
    arg 2; ext r
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  conv_lhs =>
    arg 2; ext r
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hconj r c a b]
  ring

private lemma ssh_finite_diag_sim_aux {t₁ γ q t_eff : ℝ} (hq_ne : q ≠ 0)
    (hq1 : (t₁ + γ / 2) * q = t_eff) (hq2 : (t₁ - γ / 2) * q⁻¹ = t_eff)
    (m : ℕ) (r c : Fin (m + 1)) (a b : Fin 2) :
    let d : Fin (m + 1) × Fin 2 → ℂ := fun p ↦
      if p.2 = 0 then ((q⁻¹ ^ (p.1 : ℕ) : ℝ) : ℂ) else ((q * q⁻¹ ^ (p.1 : ℕ) : ℝ) : ℂ)
    (d (r, a))⁻¹ * blochFourierCoeff (sshSymbol t₁ γ) ((c : ℤ) - r) a b * d (c, b) =
      blochFourierCoeff (sshSymbol t_eff 0) ((c : ℤ) - r) a b := by
  intro d
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · by_cases h0 : (c : ℤ) - r = 0
    · simp [blochFourierCoeff_sshSymbol, h0]
    · by_cases h1 : (c : ℤ) - r = 1
      · simp [blochFourierCoeff_sshSymbol, h1]
      · by_cases hm1 : (c : ℤ) - r = -1 <;> simp [blochFourierCoeff_sshSymbol, h0, h1, hm1]
  · by_cases h0 : (c : ℤ) - r = 0
    · have hcr : c = r := Fin.ext (by omega)
      subst hcr
      have ht0 : t_eff + (0 : ℝ) / 2 = t_eff := by ring
      simp only [h0, blochFourierCoeff_sshSymbol_zero, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, d, ↓reduceIte, Fin.reduceEq,
        ht0]
      have hr : (q⁻¹ ^ (c : ℕ))⁻¹ * (t₁ + γ / 2) * (q * q⁻¹ ^ (c : ℕ)) = t_eff := by
        rw [← hq1]; field_simp [hq_ne]
      exact_mod_cast hr
    · by_cases h1 : (c : ℤ) - r = 1
      · have hc_eq : (c : ℕ) = (r : ℕ) + 1 := by omega
        simp only [h1, blochFourierCoeff_sshSymbol_one, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, d, ↓reduceIte, Fin.reduceEq]
        rw [hc_eq]
        have hr : (q⁻¹ ^ (r : ℕ))⁻¹ * 1 * (q * q⁻¹ ^ ((r : ℕ) + 1)) = 1 := by
          field_simp [hq_ne]
          rw [pow_succ', ← mul_assoc, mul_one_div_cancel hq_ne, one_mul]
        exact_mod_cast hr
      · by_cases hm1 : (c : ℤ) - r = -1 <;> simp [blochFourierCoeff_sshSymbol, h0, h1, hm1]
  · by_cases h0 : (c : ℤ) - r = 0
    · have hcr : c = r := Fin.ext (by omega)
      subst hcr
      have ht0 : t_eff - (0 : ℝ) / 2 = t_eff := by ring
      simp only [h0, blochFourierCoeff_sshSymbol_zero, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, d, Fin.reduceEq, ↓reduceIte,
        ht0]
      have hr : (q * q⁻¹ ^ (c : ℕ))⁻¹ * (t₁ - γ / 2) * q⁻¹ ^ (c : ℕ) = t_eff := by
        rw [← hq2]; field_simp [hq_ne]
      exact_mod_cast hr
    · by_cases hm1 : (c : ℤ) - r = -1
      · have hr_eq : (r : ℕ) = (c : ℕ) + 1 := by omega
        simp only [hm1, blochFourierCoeff_sshSymbol_neg_one, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_one, Matrix.cons_val_zero, d, Fin.reduceEq, ↓reduceIte]
        rw [hr_eq]
        have hr : (q * q⁻¹ ^ ((c : ℕ) + 1))⁻¹ * 1 * q⁻¹ ^ (c : ℕ) = 1 := by
          field_simp [hq_ne]
          rw [pow_succ', ← mul_assoc, mul_one_div_cancel hq_ne, one_mul]
        exact_mod_cast hr
      · by_cases h1 : (c : ℤ) - r = 1 <;> simp [blochFourierCoeff_sshSymbol, h0, h1, hm1]
  · by_cases h0 : (c : ℤ) - r = 0
    · simp [blochFourierCoeff_sshSymbol, h0]
    · by_cases h1 : (c : ℤ) - r = 1
      · simp [blochFourierCoeff_sshSymbol, h1]
      · by_cases hm1 : (c : ℤ) - r = -1 <;> simp [blochFourierCoeff_sshSymbol, h0, h1, hm1]

/-- Diagonal similarity `D_m⁻¹ M_ssh(t₁, γ, m) D_m = M_ssh(√(t₁² - (γ/2)²), 0, m)` for
`|γ / 2| < |t₁|`, showing exact open-boundary isospectrality with the Hermitian SSH chain. -/
theorem ssh_finite_similar_to_hermitian {t₁ γ : ℝ} (h : |γ / 2| < |t₁|) (m : ℕ) :
    let t_eff := Real.sqrt (t₁ ^ 2 - (γ / 2) ^ 2)
    0 < t_eff ∧
    (∃ D : Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) ℂ,
      IsUnit D ∧
      D⁻¹ * sshFiniteMatrix t₁ γ m * D = sshFiniteMatrix t_eff 0 m) ∧
    (sshFiniteMatrix t₁ γ m).charpoly = (sshFiniteMatrix t_eff 0 m).charpoly ∧
    (∀ lam : ℂ,
      Module.End.HasEigenvalue (blockFiniteSection (sshSymbol t₁ γ) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) lam ↔
      Module.End.HasEigenvalue (blockFiniteSection (sshSymbol t_eff 0) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) lam) ∧
    (blockFiniteSection (sshSymbol t_eff 0) m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 2)).IsSymmetric := by
  intro t_eff
  have hsq : (γ / 2) ^ 2 < t₁ ^ 2 := sq_lt_sq.mpr h
  have hteff_pos : 0 < t_eff := Real.sqrt_pos.mpr (sub_pos.mpr hsq)
  have hu_ne : t₁ + γ / 2 ≠ 0 := fun h0 ↦ by
    have : t₁ = -(γ / 2) := by linarith
    rw [this, abs_neg] at h; exact lt_irrefl _ h
  have hteff_sq : t_eff ^ 2 = (t₁ + γ / 2) * (t₁ - γ / 2) := by
    rw [Real.sq_sqrt (sub_pos.mpr hsq).le]; ring
  let q : ℝ := t_eff / (t₁ + γ / 2)
  have hq_ne : q ≠ 0 := div_ne_zero hteff_pos.ne' hu_ne
  have hq_mul1 : (t₁ + γ / 2) * q = t_eff := mul_div_cancel₀ t_eff hu_ne
  have hq_mul2 : (t₁ - γ / 2) * q⁻¹ = t_eff := by
    rw [inv_div, mul_div_assoc', mul_comm (t₁ - γ / 2) (t₁ + γ / 2), ← hteff_sq, sq,
      mul_div_cancel_right₀ t_eff hteff_pos.ne']
  let d : Fin (m + 1) × Fin 2 → ℂ := fun p ↦
    if p.2 = 0 then ((q⁻¹ ^ (p.1 : ℕ) : ℝ) : ℂ) else ((q * q⁻¹ ^ (p.1 : ℕ) : ℝ) : ℂ)
  have hd_ne : ∀ p, d p ≠ 0 := fun p ↦ by
    dsimp [d]; split_ifs <;> exact Complex.ofReal_ne_zero.mpr (by positivity [hq_ne] : _)
  let D : Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) ℂ := Matrix.diagonal d
  let Dinv : Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) ℂ :=
    Matrix.diagonal (fun p ↦ (d p)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    ext p r
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hpr
    · subst hpr; exact mul_inv_cancel₀ (hd_ne p)
    · rfl
  have hDinvD : Dinv * D = 1 := by
    ext p r
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hpr
    · subst hpr; exact inv_mul_cancel₀ (hd_ne p)
    · rfl
  have hDunit : IsUnit D := ⟨⟨D, Dinv, hDDinv, hDinvD⟩, rfl⟩
  have hDinv_eq : D⁻¹ = Dinv := Matrix.inv_eq_right_inv hDDinv
  have hsim : D⁻¹ * sshFiniteMatrix t₁ γ m * D = sshFiniteMatrix t_eff 0 m := by
    rw [hDinv_eq]
    ext ⟨r, a⟩ ⟨c, b⟩
    simp only [Dinv, D, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sshFiniteMatrix_apply]
    exact ssh_finite_diag_sim_aux hq_ne hq_mul1 hq_mul2 m r c a b
  have hchar : (sshFiniteMatrix t₁ γ m).charpoly = (sshFiniteMatrix t_eff 0 m).charpoly := by
    rw [← hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hDinv_eq, hDDinv, Matrix.one_mul]
  have heig : ∀ lam : ℂ,
      Module.End.HasEigenvalue (blockFiniteSection (sshSymbol t₁ γ) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) lam ↔
      Module.End.HasEigenvalue (blockFiniteSection (sshSymbol t_eff 0) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) lam := fun lam ↦ by
    rw [← toEuclideanLin_sshFiniteMatrix, ← toEuclideanLin_sshFiniteMatrix,
      Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly]
    change (Matrix.toLin (EuclideanSpace.basisFun (Fin (m + 1) × Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin (m + 1) × Fin 2) ℂ).toBasis
        (sshFiniteMatrix t₁ γ m)).charpoly.IsRoot lam ↔
      (Matrix.toLin (EuclideanSpace.basisFun (Fin (m + 1) × Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin (m + 1) × Fin 2) ℂ).toBasis
        (sshFiniteMatrix t_eff 0 m)).charpoly.IsRoot lam
    rw [Matrix.charpoly_toLin, Matrix.charpoly_toLin, hchar]
  exact ⟨hteff_pos, ⟨D, hDunit, hsim⟩, hchar, heig, ssh_hermitian_finite_isSymmetric t_eff m⟩

private lemma ker_hermitian_ssh_finite_eq_bot {t_eff : ℝ} (hteff_pos : 0 < t_eff) (m : ℕ) :
    LinearMap.ker (blockFiniteSection (sshSymbol t_eff 0) m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
  have hc (r : Fin (m + 1)) (a : Fin 2) :
      blockFiniteSection (sshSymbol t_eff 0) m v (r, a) = 0 :=
    congrFun (congrArg WithLp.ofLp hv) (r, a)
  have hzero0 : ((t_eff - (0 : ℝ) / 2 : ℝ) : ℂ) = (t_eff : ℂ) := by norm_num
  have hzero1 : ((t_eff + (0 : ℝ) / 2 : ℝ) : ℂ) = (t_eff : ℂ) := by norm_num
  have hv0 : ∀ k : ℕ, ∀ hk : k < m + 1, v (⟨k, hk⟩, 0) = 0 := fun k hk ↦ by
    induction k with
    | zero =>
      have hrec := hc ⟨0, hk⟩ 1
      rw [blockFiniteSection_range_one_coord (blochFourierCoeff_sshSymbol_of_one_lt t_eff 0)]
        at hrec
      simp only [lt_self_iff_false, ↓reduceDIte, zero_add, add_zero, dite_eq_ite, ite_self,
        blochFourierCoeff_sshSymbol_zero, blochFourierCoeff_sshSymbol_one, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul]
        at hrec
      rw [hzero0] at hrec
      have hrec' : (t_eff : ℂ) * v (⟨0, hk⟩, 0) = 0 := by linear_combination hrec
      exact (mul_eq_zero.mp hrec').resolve_left (Complex.ofReal_ne_zero.mpr hteff_pos.ne')
    | succ s ih =>
      have hrec := hc ⟨s + 1, hk⟩ 1
      rw [blockFiniteSection_range_one_coord (blochFourierCoeff_sshSymbol_of_one_lt t_eff 0)]
        at hrec
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, add_zero, dite_eq_ite, ite_self,
        blochFourierCoeff_sshSymbol_neg_one, blochFourierCoeff_sshSymbol_zero,
        blochFourierCoeff_sshSymbol_one, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, ih (by omega)] at hrec
      rw [hzero0] at hrec
      have hrec' : (t_eff : ℂ) * v (⟨s + 1, hk⟩, 0) = 0 := by linear_combination hrec
      exact (mul_eq_zero.mp hrec').resolve_left (Complex.ofReal_ne_zero.mpr hteff_pos.ne')
  have hv1 : ∀ d : ℕ, ∀ hd : d ≤ m, v (⟨m - d, by omega⟩, 1) = 0 := fun d hd ↦ by
    induction d with
    | zero =>
      have hrec := hc ⟨m - 0, by omega⟩ 0
      rw [blockFiniteSection_range_one_coord (blochFourierCoeff_sshSymbol_of_one_lt t_eff 0)]
        at hrec
      simp only [Nat.sub_zero, lt_self_iff_false, ↓reduceDIte, add_zero, dite_eq_ite, ite_self,
        blochFourierCoeff_sshSymbol_neg_one, blochFourierCoeff_sshSymbol_zero, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul]
        at hrec
      rw [hzero1] at hrec
      have hrec' : (t_eff : ℂ) * v (⟨m - 0, by omega⟩, 1) = 0 := by linear_combination hrec
      exact (mul_eq_zero.mp hrec').resolve_left (Complex.ofReal_ne_zero.mpr hteff_pos.ne')
    | succ d ih =>
      have hrec := hc ⟨m - (d + 1), by omega⟩ 0
      rw [blockFiniteSection_range_one_coord (blochFourierCoeff_sshSymbol_of_one_lt t_eff 0)]
        at hrec
      have hlt : (⟨m - (d + 1), by omega⟩ : Fin (m + 1)).1 < m := by dsimp; omega
      simp only [hlt, ↓reduceDIte, dite_eq_ite, ite_self, blochFourierCoeff_sshSymbol_neg_one,
        blochFourierCoeff_sshSymbol_zero, blochFourierCoeff_sshSymbol_one, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
        zero_add, add_zero, one_mul] at hrec
      have heq_idx : (⟨m - (d + 1) + 1, by omega⟩ : Fin (m + 1)) = ⟨m - d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq_idx, ih (by omega), add_zero, hzero1] at hrec
      have hrec' : (t_eff : ℂ) * v (⟨m - (d + 1), by omega⟩, 1) = 0 := by
        linear_combination hrec
      exact (mul_eq_zero.mp hrec').resolve_left (Complex.ofReal_ne_zero.mpr hteff_pos.ne')
  ext ⟨r, a⟩; rcases fin2_cases a with rfl | rfl
  · exact hv0 r.1 r.isLt
  · simpa [show m - (m - r.1) = r.1 by omega] using hv1 (m - r.1) (by omega)

private lemma ssh_hermitian_neg_eigenvalue (t_eff : ℝ) (m : ℕ) (μ : ℝ)
    (hμ : Module.End.HasEigenvalue (blockFiniteSection (sshSymbol t_eff 0) m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) ((μ : ℝ) : ℂ)) :
    Module.End.HasEigenvalue (blockFiniteSection (sshSymbol t_eff 0) m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) ((-(μ : ℝ) : ℝ) : ℂ) := by
  let H_eff : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin (m + 1) × Fin 2) :=
    blockFiniteSection (sshSymbol t_eff 0) m
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hμ
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  let w : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) :=
    WithLp.toLp 2 fun p : Fin (m + 1) × Fin 2 ↦ (if p.2 = 0 then (1 : ℂ) else -1) * v p
  have hw_ne : w ≠ 0 := fun h0 ↦ hv_ne <| by
    ext p; have hp := congrArg (fun z : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) ↦ z p) h0
    simp only [w, PiLp.zero_apply] at hp
    rcases fin2_cases p.2 with ha | ha <;> simp_all
  have hzero0 : ((t_eff - (0 : ℝ) / 2 : ℝ) : ℂ) = (t_eff : ℂ) := by norm_num
  have hzero1 : ((t_eff + (0 : ℝ) / 2 : ℝ) : ℂ) = (t_eff : ℂ) := by norm_num
  have hw_mem : w ∈ Module.End.eigenspace H_eff ((-(μ : ℝ) : ℝ) : ℂ) := by
    rw [Module.End.mem_eigenspace_iff]; ext ⟨r, a⟩
    have hvr := congrArg (fun z : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) ↦ z (r, a)) hv_mem
    change (blockFiniteSection (sshSymbol t_eff 0) m w :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) (r, a) = ((-(μ : ℝ) : ℝ) : ℂ) * w (r, a)
    change (blockFiniteSection (sshSymbol t_eff 0) m v :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) (r, a) = ((μ : ℝ) : ℂ) * v (r, a) at hvr
    rw [blockFiniteSection_range_one_coord (blochFourierCoeff_sshSymbol_of_one_lt t_eff 0)]
      at hvr ⊢
    rcases fin2_cases a with rfl | rfl
    · simp only [blochFourierCoeff_sshSymbol_neg_one, blochFourierCoeff_sshSymbol_zero,
        blochFourierCoeff_sshSymbol_one, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, dite_eq_ite, ite_self,
        zero_add, one_mul, w, Fin.reduceEq, ↓reduceIte] at hvr ⊢
      rw [hzero1] at hvr ⊢
      push_cast
      by_cases hrm : (r : ℕ) < m <;>
        simp only [hrm, ↓reduceDIte, add_zero, neg_mul, one_mul] at hvr ⊢ <;>
        linear_combination -hvr
    · simp only [blochFourierCoeff_sshSymbol_neg_one, blochFourierCoeff_sshSymbol_zero,
        blochFourierCoeff_sshSymbol_one, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, add_zero, dite_eq_ite, ite_self,
        one_mul, w, ↓reduceIte, Fin.reduceEq] at hvr ⊢
      rw [hzero0] at hvr ⊢
      push_cast
      by_cases hr0 : 0 < (r : ℕ) <;>
        simp only [hr0, ↓reduceDIte, zero_add] at hvr ⊢ <;>
        linear_combination hvr
  exact Module.End.hasEigenvalue_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨w, hw_mem, hw_ne⟩)

private lemma ssh_accidental_zero_eigenvalues_of_band {t₁ γ : ℝ}
    (h1 : |γ / 2| < |t₁|) (h2 : t₁ ^ 2 - (γ / 2) ^ 2 < 1)
    (hK1 : splittingNullity (sshSymbol t₁ γ) = 1) :
    let t_eff := Real.sqrt (t₁ ^ 2 - (γ / 2) ^ 2)
    0 < t_eff ∧ t_eff < 1 ∧
    splittingNullity (sshSymbol t₁ γ) = 1 ∧
    splittingNullity (sshSymbol t_eff 0) = 2 ∧
    ∃ lam₀ lam₁ : ℕ → ℂ,
      (∀ m : ℕ, lam₀ m ≠ lam₁ m ∧
        Module.End.HasEigenvalue (blockFiniteSection (sshSymbol t₁ γ) m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) (lam₀ m) ∧
        Module.End.HasEigenvalue (blockFiniteSection (sshSymbol t₁ γ) m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) (lam₁ m)) ∧
      Tendsto lam₀ atTop (𝓝 0) ∧
      Tendsto lam₁ atTop (𝓝 0) := by
  intro t_eff
  have hteff_pos : 0 < t_eff := (ssh_finite_similar_to_hermitian h1 0).1
  have hteff_lt : t_eff < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (sub_nonneg.mpr (sq_le_sq.mpr h1.le)) h2
  have hgap_eff : ∀ t : UnitAddCircle, (sshSymbol t_eff 0 t).det ≠ 0 := by
    have hu : |t_eff + (0 : ℝ) / 2| < 1 := by simpa [abs_of_pos hteff_pos] using hteff_lt
    have hl : |t_eff - (0 : ℝ) / 2| < 1 := by simpa [abs_of_pos hteff_pos] using hteff_lt
    exact (sshSymbol_det_ne_zero_iff t_eff 0).mpr ⟨hu.ne, hl.ne⟩
  have hK2 : splittingNullity (sshSymbol t_eff 0) = 2 := by
    have hu : |t_eff + (0 : ℝ) / 2| < 1 := by simpa [abs_of_pos hteff_pos] using hteff_lt
    have hl : |t_eff - (0 : ℝ) / 2| < 1 := by simpa [abs_of_pos hteff_pos] using hteff_lt
    rw [ssh_splittingNullity_eq hgap_eff, (ssh_winding1_eq t_eff 0).1 hu,
      (ssh_winding2_eq t_eff 0).1 hl]
    rfl
  let H_eff : ∀ m : ℕ, EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin (m + 1) × Fin 2) := fun m ↦ blockFiniteSection (sshSymbol t_eff 0) m
  have hSym : ∀ m : ℕ, (H_eff m).IsSymmetric :=
    fun m ↦ (ssh_finite_similar_to_hermitian h1 m).2.2.2.2
  have hdim : ∀ m : ℕ,
      Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) = (m + 1) * 2 := fun m ↦ by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let idx0 : ∀ m : ℕ, Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin 2))) :=
    fun m ↦ ⟨Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) - 1,
      Nat.sub_lt (by rw [hdim m]; positivity) Nat.zero_lt_one⟩
  let π : ∀ m : ℕ, Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin 2))) ≃
      Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin 2))) :=
    fun m ↦ (singularValues_hermitian_eq_abs_eigenvalues (hSym m)).2.choose
  have hπ : ∀ m (k : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin 2)))),
      (H_eff m).singularValues k = |(hSym m).eigenvalues rfl (π m k)| :=
    fun m ↦ (singularValues_hermitian_eq_abs_eigenvalues (hSym m)).2.choose_spec.2
  let μ : ℕ → ℝ := fun m ↦ (hSym m).eigenvalues rfl (π m (idx0 m))
  have hμ_eig : ∀ m : ℕ, Module.End.HasEigenvalue (H_eff m) ((μ m : ℝ) : ℂ) :=
    fun m ↦ (hSym m).hasEigenvalue_eigenvalues rfl (π m (idx0 m))
  have hμ_ne : ∀ m : ℕ, μ m ≠ 0 := fun m h0 ↦ by
    have he := hμ_eig m
    rw [h0, Complex.ofReal_zero, Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero,
      ker_hermitian_ssh_finite_eq_bot hteff_pos m] at he
    exact he rfl
  have hks := (k_splitting_theorem hgap_eff).2.1 0 (by rw [hK2]; norm_num)
  refine ⟨hteff_pos, hteff_lt, hK1, hK2, fun m ↦ ((μ m : ℝ) : ℂ), fun m ↦ ((-(μ m : ℝ) : ℝ) : ℂ),
    fun m ↦ ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro heq; have h1 : μ m = -μ m := Complex.ofReal_injective heq; exact hμ_ne m (by linarith)
  · exact ((ssh_finite_similar_to_hermitian h1 m).2.2.2.1 _).mpr (hμ_eig m)
  · exact ((ssh_finite_similar_to_hermitian h1 m).2.2.2.1 _).mpr
      (ssh_hermitian_neg_eigenvalue t_eff m (μ m) (hμ_eig m))
  · rw [tendsto_zero_iff_norm_tendsto_zero]; refine hks.congr fun m ↦ ?_
    have hspec : (H_eff m).singularValues (idx0 m) = |μ m| := hπ m (idx0 m)
    rw [Complex.norm_real, Real.norm_eq_abs, ← hspec]
    rfl
  · rw [tendsto_zero_iff_norm_tendsto_zero]; refine hks.congr fun m ↦ ?_
    have hspec : (H_eff m).singularValues (idx0 m) = |μ m| := hπ m (idx0 m)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, ← hspec]
    rfl

/-- Explanation of Fig. 4 bottom-left vs. bottom-right at `γ = 4 / 3`: for
`2 / 3 < |t₁| < √(13 / 9)`, `splittingNullity = 1` (a single protected hidden zero mode), yet
`blockFiniteSection (sshSymbol t₁ (4 / 3)) m` is isospectral to the topological Hermitian SSH
chain `sshSymbol t_eff 0` (`0 < t_eff < 1`) and therefore exhibits two distinct open-boundary
eigenvalue sequences `lam₀ m ≠ lam₁ m` converging to `0` as `m → ∞`. -/
theorem ssh_four_thirds_accidental_zero_eigenvalues {t₁ : ℝ}
    (h1 : 2 / 3 < |t₁|) (h2 : |t₁| < Real.sqrt (13 / 9)) :
    let t_eff := Real.sqrt (t₁ ^ 2 - ((4 / 3 : ℝ) / 2) ^ 2)
    0 < t_eff ∧ t_eff < 1 ∧
    splittingNullity (sshSymbol t₁ (4 / 3)) = 1 ∧
    splittingNullity (sshSymbol t_eff 0) = 2 ∧
    ∃ lam₀ lam₁ : ℕ → ℂ,
      (∀ m : ℕ, lam₀ m ≠ lam₁ m ∧
        Module.End.HasEigenvalue (blockFiniteSection (sshSymbol t₁ (4 / 3)) m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) (lam₀ m) ∧
        Module.End.HasEigenvalue (blockFiniteSection (sshSymbol t₁ (4 / 3)) m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) (lam₁ m)) ∧
      Tendsto lam₀ atTop (𝓝 0) ∧
      Tendsto lam₁ atTop (𝓝 0) := by
  have h1' : |(4 / 3 : ℝ) / 2| < |t₁| := by
    simpa [show |(4 / 3 : ℝ) / 2| = 2 / 3 by norm_num] using h1
  have hsq_upper : t₁ ^ 2 < 13 / 9 := by
    have := (sq_lt_sq₀ (abs_nonneg t₁) (Real.sqrt_nonneg (13 / 9))).mpr h2
    rwa [sq_abs, Real.sq_sqrt (by norm_num)] at this
  have hK1 : splittingNullity (sshSymbol t₁ (4 / 3)) = 1 := by
    have hlt53 : |t₁| < 5 / 3 := by
      have : Real.sqrt (13 / 9) < 5 / 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact lt_trans h2 this
    exact (ssh_four_thirds_phase_diagram t₁).2.1 ⟨by linarith, hlt53⟩ |>.2
  exact ssh_accidental_zero_eigenvalues_of_band h1' (by linarith) hK1

/-- Explanation of App. A.1 (line 275) at `γ = 3`: for `3 / 2 < |t₁| < √(13 / 4)`,
`splittingNullity = 1` (a single protected hidden zero mode), yet
`blockFiniteSection (sshSymbol t₁ 3) m` is isospectral to the topological Hermitian SSH chain
`sshSymbol t_eff 0` (`0 < t_eff < 1`) and therefore exhibits two distinct open-boundary
eigenvalue sequences `lam₀ m ≠ lam₁ m` converging to `0` as `m → ∞`. -/
theorem ssh_gamma_three_accidental_zero_eigenvalues {t₁ : ℝ}
    (h1 : 3 / 2 < |t₁|) (h2 : |t₁| < Real.sqrt (13 / 4)) :
    let t_eff := Real.sqrt (t₁ ^ 2 - ((3 : ℝ) / 2) ^ 2)
    0 < t_eff ∧ t_eff < 1 ∧
    splittingNullity (sshSymbol t₁ 3) = 1 ∧
    splittingNullity (sshSymbol t_eff 0) = 2 ∧
    ∃ lam₀ lam₁ : ℕ → ℂ,
      (∀ m : ℕ, lam₀ m ≠ lam₁ m ∧
        Module.End.HasEigenvalue (blockFiniteSection (sshSymbol t₁ 3) m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) (lam₀ m) ∧
        Module.End.HasEigenvalue (blockFiniteSection (sshSymbol t₁ 3) m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin 2) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin 2)) (lam₁ m)) ∧
      Tendsto lam₀ atTop (𝓝 0) ∧
      Tendsto lam₁ atTop (𝓝 0) := by
  have h1' : |(3 : ℝ) / 2| < |t₁| := by
    simpa [show |(3 : ℝ) / 2| = 3 / 2 by norm_num] using h1
  have hsq_upper : t₁ ^ 2 < 13 / 4 := by
    have := (sq_lt_sq₀ (abs_nonneg t₁) (Real.sqrt_nonneg (13 / 4))).mpr h2
    rwa [sq_abs, Real.sq_sqrt (by norm_num)] at this
  have hK1 : splittingNullity (sshSymbol t₁ 3) = 1 := by
    have hlt52 : |t₁| < 5 / 2 := by
      have : Real.sqrt (13 / 4) < 5 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact lt_trans h2 this
    exact (ssh_gamma_three_phase_diagram t₁).2.1 ⟨by linarith, hlt52⟩ |>.2
  exact ssh_accidental_zero_eigenvalues_of_band h1' (by linarith) hK1

end SSHAdiabaticAndOpenBoundary

section PRXBlochHamiltonianAnalysis

/-- Upper-right entry `√(t₁² - (γ/2)²) + e^{-i k}` of the effective open-boundary Bloch
Hamiltonian `h_PRX(k)`. -/
def prxUpperEntry (t₁ γ : ℝ) : C(UnitAddCircle, ℂ) :=
  ContinuousMap.const UnitAddCircle
    (Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ)) + fourier (T := 1) (-1)

theorem prxUpperEntry_def (t₁ γ : ℝ) :
    prxUpperEntry t₁ γ =
      ContinuousMap.const UnitAddCircle
        (Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ)) + fourier (T := 1) (-1) := by
  simp only [prxUpperEntry]

@[simp]
theorem prxUpperEntry_apply (t₁ γ : ℝ) (t : UnitAddCircle) :
    prxUpperEntry t₁ γ t =
      Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ) + fourier (T := 1) (-1) t := by
  simp [prxUpperEntry]

/-- Lower-left entry `√(t₁² - (γ/2)²) + e^{i k}` of the effective open-boundary Bloch
Hamiltonian `h_PRX(k)`. -/
def prxLowerEntry (t₁ γ : ℝ) : C(UnitAddCircle, ℂ) :=
  ContinuousMap.const UnitAddCircle
    (Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ)) + fourier (T := 1) 1

theorem prxLowerEntry_def (t₁ γ : ℝ) :
    prxLowerEntry t₁ γ =
      ContinuousMap.const UnitAddCircle
        (Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ)) + fourier (T := 1) 1 := by
  simp only [prxLowerEntry]

@[simp]
theorem prxLowerEntry_apply (t₁ γ : ℝ) (t : UnitAddCircle) :
    prxLowerEntry t₁ γ t =
      Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ) + fourier (T := 1) 1 t := by
  simp [prxLowerEntry]

/-- Effective open-boundary Bloch Hamiltonian `h_PRX(k)` of Appendix A.2. -/
def prxBlochSymbol (t₁ γ : ℝ) : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ) :=
  ofMatrixContinuousMap <| Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then
      ContinuousMap.const UnitAddCircle
        (Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ)) + fourier (T := 1) (-1)
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then
      ContinuousMap.const UnitAddCircle
        (Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ)) + fourier (T := 1) 1
    else 0

theorem prxBlochSymbol_def (t₁ γ : ℝ) :
    prxBlochSymbol t₁ γ = ofMatrixContinuousMap (Matrix.of fun i j : Fin 2 ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then
        ContinuousMap.const UnitAddCircle
          (Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ)) + fourier (T := 1) (-1)
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then
        ContinuousMap.const UnitAddCircle
          (Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ)) + fourier (T := 1) 1
      else 0) := by simp only [prxBlochSymbol]

@[simp]
theorem prxBlochSymbol_apply_00 (t₁ γ : ℝ) (t : UnitAddCircle) :
    prxBlochSymbol t₁ γ t 0 0 = 0 := by simp [prxBlochSymbol]

@[simp]
theorem prxBlochSymbol_apply_11 (t₁ γ : ℝ) (t : UnitAddCircle) :
    prxBlochSymbol t₁ γ t 1 1 = 0 := by simp [prxBlochSymbol]

@[simp]
theorem prxBlochSymbol_apply_01 (t₁ γ : ℝ) (t : UnitAddCircle) :
    prxBlochSymbol t₁ γ t 0 1 =
      Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ) + fourier (T := 1) (-1) t := by
  simp [prxBlochSymbol]

@[simp]
theorem prxBlochSymbol_apply_10 (t₁ γ : ℝ) (t : UnitAddCircle) :
    prxBlochSymbol t₁ γ t 1 0 =
      Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ) + fourier (T := 1) 1 t := by
  simp [prxBlochSymbol]

private lemma complex_sqrt_ofReal_im_eq_zero_iff (x : ℝ) :
    (Complex.sqrt (x : ℂ)).im = 0 ↔ 0 ≤ x := by
  set w := Complex.sqrt (x : ℂ)
  have hw2 : w ^ 2 = (x : ℂ) := Complex.sq_sqrt (x : ℂ)
  have hre : w.re ^ 2 - w.im ^ 2 = x := by
    have := congrArg Complex.re hw2; simpa [sq, Complex.mul_re] using this
  have him : w.re = 0 ∨ w.im = 0 := by
    have h1 : 2 * w.re * w.im = 0 := by
      have := congrArg Complex.im hw2; rw [sq, Complex.mul_im] at this
      simp only [Complex.ofReal_im] at this; linarith
    rcases mul_eq_zero.mp h1 with h2 | him0
    · exact Or.inl (by linarith)
    · exact Or.inr him0
  constructor
  · intro hwim; rw [hwim] at hre; nlinarith [sq_nonneg w.re]
  · intro hx; by_contra hwim
    have hwre : w.re = 0 := him.resolve_right hwim
    rw [hwre] at hre
    have him_pos : 0 < w.im ^ 2 := sq_pos_of_ne_zero hwim
    linarith

/-- Sublattice symmetry `σ_z h_PRX(k) σ_z = -h_PRX(k)` holds unconditionally. -/
theorem prxBlochSymbol_sublatticeSymmetry (t₁ γ : ℝ) (t : UnitAddCircle) :
    pauliZ * prxBlochSymbol t₁ γ t * pauliZ = -prxBlochSymbol t₁ γ t :=
  (pauliZ_conj_neg_iff (prxBlochSymbol t₁ γ t)).mpr
    ⟨prxBlochSymbol_apply_00 t₁ γ t, prxBlochSymbol_apply_11 t₁ γ t⟩

/-- Pointwise Hermiticity of `h_PRX(k)` holds if and only if `|γ / 2| ≤ |t₁|`. -/
theorem prxBlochSymbol_isHermitian_iff (t₁ γ : ℝ) :
    (∀ t : UnitAddCircle, (prxBlochSymbol t₁ γ t).IsHermitian) ↔ |γ / 2| ≤ |t₁| := by
  set z : ℂ := Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ)
  have hpt : ∀ t : UnitAddCircle, (prxBlochSymbol t₁ γ t).IsHermitian ↔ z.im = 0 := fun t ↦ by
    constructor
    · intro hH
      have h01 := congrFun (congrFun hH.eq 0) 1
      simp only [Matrix.conjTranspose_apply, prxBlochSymbol_apply_10, prxBlochSymbol_apply_01,
        map_add, RCLike.star_def] at h01
      change starRingEnd ℂ z + starRingEnd ℂ (fourier (T := 1) 1 t : ℂ) =
        z + (fourier (T := 1) (-1) t : ℂ) at h01
      rw [conj_fourier_one] at h01
      exact Complex.conj_eq_iff_im.mp (add_right_cancel h01)
    · intro hzim; ext i j
      have hstar : starRingEnd ℂ z = z := Complex.conj_eq_iff_im.mpr hzim
      fin_cases i <;> fin_cases j
      · change star (prxBlochSymbol t₁ γ t 0 0) = prxBlochSymbol t₁ γ t 0 0
        rw [prxBlochSymbol_apply_00, star_zero]
      · change star (prxBlochSymbol t₁ γ t 1 0) = prxBlochSymbol t₁ γ t 0 1
        rw [prxBlochSymbol_apply_10, prxBlochSymbol_apply_01, star_add, RCLike.star_def]
        change starRingEnd ℂ z + starRingEnd ℂ (fourier (T := 1) 1 t : ℂ) =
          z + (fourier (T := 1) (-1) t : ℂ)
        rw [hstar, conj_fourier_one]
      · change star (prxBlochSymbol t₁ γ t 0 1) = prxBlochSymbol t₁ γ t 1 0
        rw [prxBlochSymbol_apply_01, prxBlochSymbol_apply_10, star_add, RCLike.star_def]
        change starRingEnd ℂ z + starRingEnd ℂ (fourier (T := 1) (-1) t : ℂ) =
          z + (fourier (T := 1) 1 t : ℂ)
        rw [hstar, conj_fourier_neg_one]
      · change star (prxBlochSymbol t₁ γ t 1 1) = prxBlochSymbol t₁ γ t 1 1
        rw [prxBlochSymbol_apply_11, star_zero]
  simp_rw [hpt]
  dsimp only [z]
  simp_rw [complex_sqrt_ofReal_im_eq_zero_iff, sub_nonneg, sq_le_sq]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- Pointwise chiral symmetry `σ_z h_PRX(k) σ_z = -h_PRX(k)†` holds if and only if
`|γ / 2| ≤ |t₁|`. -/
theorem prxBlochSymbol_chiral_iff (t₁ γ : ℝ) :
    (∀ t : UnitAddCircle,
      pauliZ * prxBlochSymbol t₁ γ t * pauliZ = -(prxBlochSymbol t₁ γ t)ᴴ) ↔
      |γ / 2| ≤ |t₁| := by
  have hiff : (∀ t : UnitAddCircle,
      pauliZ * prxBlochSymbol t₁ γ t * pauliZ = -(prxBlochSymbol t₁ γ t)ᴴ) ↔
      (∀ t : UnitAddCircle, (prxBlochSymbol t₁ γ t).IsHermitian) := by
    refine forall_congr' fun t ↦ ?_
    rw [prxBlochSymbol_sublatticeSymmetry t₁ γ t, neg_inj, Matrix.IsHermitian, eq_comm]
  exact hiff.trans (prxBlochSymbol_isHermitian_iff t₁ γ)

/-- Whenever `|t₁| < |γ / 2|`, `h_PRX(k)` is neither Hermitian nor chiral at any momentum `k`. -/
theorem prxBlochSymbol_not_hermitian_or_chiral_of_abs_lt {t₁ γ : ℝ} (h : |t₁| < |γ / 2|)
    (t : UnitAddCircle) :
    ¬(prxBlochSymbol t₁ γ t).IsHermitian ∧
      pauliZ * prxBlochSymbol t₁ γ t * pauliZ ≠ -(prxBlochSymbol t₁ γ t)ᴴ := by
  have hsq : t₁ ^ 2 < (γ / 2) ^ 2 := sq_lt_sq.mpr h
  have him : (Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ)).im ≠ 0 := by
    rw [ne_eq, complex_sqrt_ofReal_im_eq_zero_iff]; linarith
  have nh : ¬(prxBlochSymbol t₁ γ t).IsHermitian := fun hH ↦ by
    have h01 := congrFun (congrFun hH.eq 0) 1
    simp only [Matrix.conjTranspose_apply, prxBlochSymbol_apply_10, prxBlochSymbol_apply_01,
      map_add, RCLike.star_def] at h01
    change starRingEnd ℂ (Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ)) +
        starRingEnd ℂ (fourier (T := 1) 1 t : ℂ) =
      Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ) + (fourier (T := 1) (-1) t : ℂ) at h01
    rw [conj_fourier_one] at h01
    exact him (Complex.conj_eq_iff_im.mp (add_right_cancel h01))
  refine ⟨nh, fun hch ↦ nh ?_⟩
  rw [prxBlochSymbol_sublatticeSymmetry t₁ γ t, neg_inj] at hch
  exact hch.symm

/-- **Line 290 Counterexample (`hidden_arxiv_v4.tex:290`)**:
At `t₁ = 0, γ = 4 / 3` (and in general whenever `|t₁| < |γ / 2|`), `h_PRX(k)` is neither
Hermitian nor chiral for any `k`, refuting the unconditional claim at line 290. -/
theorem prx_not_hermitian_or_chiral_counterexample :
    (∀ t : UnitAddCircle, ¬(prxBlochSymbol 0 (4 / 3) t).IsHermitian ∧
      pauliZ * prxBlochSymbol 0 (4 / 3) t * pauliZ ≠ -(prxBlochSymbol 0 (4 / 3) t)ᴴ) ∧
    ¬(∀ t₁ γ : ℝ, ∀ t : UnitAddCircle, (prxBlochSymbol t₁ γ t).IsHermitian ∧
      pauliZ * prxBlochSymbol t₁ γ t * pauliZ = -(prxBlochSymbol t₁ γ t)ᴴ) := by
  have h0 : |(0 : ℝ)| < |(4 / 3 : ℝ) / 2| := by norm_num
  refine ⟨fun t ↦ prxBlochSymbol_not_hermitian_or_chiral_of_abs_lt h0 t, fun hall ↦ ?_⟩
  exact (prxBlochSymbol_not_hermitian_or_chiral_of_abs_lt h0 0).1 (hall 0 (4 / 3) 0).1

/-- Determinant factorization of `h_PRX(k)`. -/
theorem prxBlochSymbol_det (t₁ γ : ℝ) (t : UnitAddCircle) :
    (prxBlochSymbol t₁ γ t).det = -(prxUpperEntry t₁ γ t * prxLowerEntry t₁ γ t) := by
  rw [Matrix.det_fin_two]; simp

private lemma norm_complex_sqrt_ofReal_lt_one_iff (x : ℝ) :
    ‖Complex.sqrt (x : ℂ)‖ < 1 ↔ |x| < 1 := by
  have hsq : ‖Complex.sqrt (x : ℂ)‖ ^ 2 = |x| := by
    rw [← norm_pow, Complex.sq_sqrt (x : ℂ), Complex.norm_real, Real.norm_eq_abs]
  constructor
  · intro h; rw [← hsq]; nlinarith [norm_nonneg (Complex.sqrt (x : ℂ))]
  · intro h; nlinarith [norm_nonneg (Complex.sqrt (x : ℂ))]

/-- Complete topological winding classification for `h_PRX(k)`, restoring the omitted
`|γ / 2| = 1` boundary case (`0 < |t₁| < √2`) alongside `|γ / 2| < 1` and `1 < |γ / 2|`. -/
theorem prxBlochSymbol_winding_classification (t₁ γ : ℝ) :
    (‖Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ)‖ < 1 ↔
      (|γ / 2| < 1 ∧ |t₁| < Real.sqrt (1 + (γ / 2) ^ 2)) ∨
      (|γ / 2| = 1 ∧ 0 < |t₁| ∧ |t₁| < Real.sqrt 2) ∨
      (1 < |γ / 2| ∧ Real.sqrt ((γ / 2) ^ 2 - 1) < |t₁| ∧
        |t₁| < Real.sqrt (1 + (γ / 2) ^ 2))) ∧
    (((∀ t : UnitAddCircle, (prxBlochSymbol t₁ γ t).det ≠ 0) ∧
      circleWindingNumber (prxUpperEntry t₁ γ) = -1 ∧
      circleWindingNumber (prxLowerEntry t₁ γ) = 1) ↔
      ‖Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ)‖ < 1) := by
  set z : ℂ := Complex.sqrt ((t₁ ^ 2 - (γ / 2) ^ 2 : ℝ) : ℂ)
  have hpart1 : ‖z‖ < 1 ↔
      (|γ / 2| < 1 ∧ |t₁| < Real.sqrt (1 + (γ / 2) ^ 2)) ∨
      (|γ / 2| = 1 ∧ 0 < |t₁| ∧ |t₁| < Real.sqrt 2) ∨
      (1 < |γ / 2| ∧ Real.sqrt ((γ / 2) ^ 2 - 1) < |t₁| ∧
        |t₁| < Real.sqrt (1 + (γ / 2) ^ 2)) := by
    rw [norm_complex_sqrt_ofReal_lt_one_iff, abs_sub_lt_iff]
    have hub : t₁ ^ 2 < 1 + (γ / 2) ^ 2 ↔ |t₁| < Real.sqrt (1 + (γ / 2) ^ 2) := by
      constructor
      · intro h; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg t₁) h
      · intro h; have := (sq_lt_sq₀ (abs_nonneg t₁) (Real.sqrt_nonneg _)).mpr h
        rwa [sq_abs, Real.sq_sqrt (by positivity)] at this
    rcases lt_trichotomy |γ / 2| 1 with hlt | heq | hgt
    · have hg : (γ / 2) ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (γ / 2)]
      have hlb : -1 < t₁ ^ 2 - (γ / 2) ^ 2 := by linarith [sq_nonneg t₁]
      have hsub : t₁ ^ 2 - (γ / 2) ^ 2 < 1 ↔ |t₁| < Real.sqrt (1 + (γ / 2) ^ 2) := by
        rw [← hub]; constructor <;> intro <;> linarith
      have hbd : (γ / 2) ^ 2 - t₁ ^ 2 < 1 := by linarith
      have hne1 : |γ / 2| ≠ 1 := hlt.ne
      have hng : ¬ 1 < |γ / 2| := hlt.not_gt
      simp only [hlt, true_and, hne1, false_and, hng, or_false, hsub, hbd, and_true]
    · have hg : (γ / 2) ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
      have hlb : (γ / 2) ^ 2 - t₁ ^ 2 < 1 ↔ 0 < |t₁| := by
        rw [hg]; constructor
        · intro h; exact abs_pos.mpr fun h0 ↦ by rw [h0] at h; linarith
        · intro h; have := sq_pos_of_ne_zero (abs_pos.mp h); linarith
      have hsub : t₁ ^ 2 - (γ / 2) ^ 2 < 1 ↔ |t₁| < Real.sqrt 2 := by
        have h2 : (1 + (γ / 2) ^ 2 : ℝ) = 2 := by rw [hg]; norm_num
        have hub2 : t₁ ^ 2 < 2 ↔ |t₁| < Real.sqrt 2 := by simpa [h2] using hub
        rw [← hub2]; constructor <;> intro <;> linarith
      simp only [heq, lt_self_iff_false, false_and, true_and, false_or, or_false, hlb, hsub,
        and_comm]
    · have hg : 1 < (γ / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (γ / 2)]
      have hlb : (γ / 2) ^ 2 - t₁ ^ 2 < 1 ↔ Real.sqrt ((γ / 2) ^ 2 - 1) < |t₁| := by
        constructor
        · intro h; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
        · intro h; have := (sq_lt_sq₀ (Real.sqrt_nonneg _) (abs_nonneg t₁)).mpr h
          rw [Real.sq_sqrt (by linarith), sq_abs] at this; linarith
      have hsub : t₁ ^ 2 - (γ / 2) ^ 2 < 1 ↔ |t₁| < Real.sqrt (1 + (γ / 2) ^ 2) := by
        rw [← hub]; constructor <;> intro <;> linarith
      simp only [hgt.not_gt, false_and, hgt.ne', hgt, true_and, false_or, hlb, hsub, and_comm]
  refine ⟨hpart1, ?_⟩
  constructor
  · rintro ⟨hgap, hw1, -⟩; by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with heq1 | hgt1
    · have hsq : (z ^ 2).im = 0 := by
        dsimp [z]; rw [Complex.sq_sqrt, Complex.ofReal_im]
      obtain ⟨t, ht⟩ := exists_zero_const_add_fourier_of_norm_eq_one heq1.symm hsq (Or.inr rfl)
      have hdt := hgap t
      rw [prxBlochSymbol_det, prxUpperEntry_apply] at hdt
      change -( (z + fourier (T := 1) (-1) t) * prxLowerEntry t₁ γ t ) ≠ 0 at hdt
      rw [ht, zero_mul, neg_zero] at hdt
      exact hdt rfl
    · have hw0 := (winding_const_add_fourier_of_one_lt hgt1 (-1)).2
      rw [← prxUpperEntry_def] at hw0; omega
  · intro hlt
    have hw1 := winding_const_add_fourier_of_norm_lt hlt (-1)
    have hw2 := winding_const_add_fourier_of_norm_lt hlt 1
    rw [← prxUpperEntry_def] at hw1; rw [← prxLowerEntry_def] at hw2
    refine ⟨fun t ↦ ?_, hw1.2, hw2.2⟩
    rw [prxBlochSymbol_det, neg_ne_zero]; exact mul_ne_zero (hw1.1 t) (hw2.1 t)

/-- Combined Hermiticity and topological winding criterion for `h_PRX(k)`:
`h_PRX(k)` is simultaneously Hermitian and point-gapped with `(ℐ₁, ℐ₂) = (-1, 1)` if and only if
`|γ / 2| ≤ |t₁| < √(1 + (γ / 2)²)`. -/
theorem prxBlochSymbol_hermitian_topological_iff (t₁ γ : ℝ) :
    ((∀ t : UnitAddCircle, (prxBlochSymbol t₁ γ t).IsHermitian) ∧
      (∀ t : UnitAddCircle, (prxBlochSymbol t₁ γ t).det ≠ 0) ∧
      circleWindingNumber (prxUpperEntry t₁ γ) = -1 ∧
      circleWindingNumber (prxLowerEntry t₁ γ) = 1) ↔
      |γ / 2| ≤ |t₁| ∧ |t₁| < Real.sqrt (1 + (γ / 2) ^ 2) := by
  rw [prxBlochSymbol_isHermitian_iff, (prxBlochSymbol_winding_classification t₁ γ).2,
    (prxBlochSymbol_winding_classification t₁ γ).1]
  constructor
  · rintro ⟨hle, hdisj⟩; refine ⟨hle, ?_⟩
    rcases hdisj with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact h
    · simpa [show (1 : ℝ) + (γ / 2) ^ 2 = 2 by rw [← sq_abs, ‹|γ / 2| = 1›]; norm_num] using h
    · exact h
  · rintro ⟨hle, hlt⟩; refine ⟨hle, ?_⟩
    rcases lt_trichotomy |γ / 2| 1 with h1 | h1 | h1
    · exact Or.inl ⟨h1, hlt⟩
    · have hg : (γ / 2) ^ 2 = 1 := by rw [← sq_abs, h1, one_pow]
      have ht1_pos : 0 < |t₁| := by linarith
      have ht1_lt : |t₁| < Real.sqrt 2 := by
        rwa [show (1 : ℝ) + (γ / 2) ^ 2 = 2 by rw [hg]; norm_num] at hlt
      exact Or.inr (Or.inl ⟨h1, ht1_pos, ht1_lt⟩)
    · refine Or.inr (Or.inr ⟨h1, ?_, hlt⟩)
      have hsq1 : 1 < (γ / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (γ / 2)]
      have hsq2 : (γ / 2) ^ 2 ≤ t₁ ^ 2 := sq_le_sq.mpr hle
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

end PRXBlochHamiltonianAnalysis

end Papers.arxiv_2405_09728

end
end
