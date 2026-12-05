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

public import Papers.arxiv_2405_09728.BulkBoundary

import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Non-Hermitian SSH Symmetries, Windings, and Phase Diagrams (`arXiv:2405.09728v4`, App. A.1)

Formalizes the first half of Appendix A.1 of Monkman and Sirker (`arXiv:2405.09728v4`,
`hidden_arxiv_v4.tex`, lines 205–242, Eqs. (213), (221), and Fig. 4):

1. **Non-Hermitian SSH symmetries and Fourier coefficients (lines 209–233, Eqs. (213), (221))**:
   sublattice symmetry `σ_z h(k) σ_z = -h(k)`, failure of chiral symmetry and Hermiticity
   when `γ ≠ 0`, and exact hopping matrices `h_0`, `h_1`, `h_{-1}`, `h_j = 0`.
2. **Block winding numbers, semi-infinite kernels, and phase diagrams (lines 234–242, Fig. 4)**:
   point-gap equivalence `|t₁ ± γ / 2| ≠ 1`, block windings `ℐ₁`, `ℐ₂`, total winding `ℐ`,
   normalized zero modes `sshRightZeroMode` and `sshLeftZeroMode`, exact semi-infinite kernels,
   `K = |ℐ₁| + |ℐ₂|`, and the `γ = 4 / 3` and `γ = 3` phase diagrams.

Adiabatic Hermitian deformation, finite hidden zero modes, diagonal similarity to the Hermitian
SSH chain, and the `h_PRX` Case-1 boundary/Hermiticity analysis are formalized in
`Papers.arxiv_2405_09728.AppendixSSHBoundary`.

## Source correspondence

Monkman and Sirker (`arXiv:2405.09728v4`, `hidden_arxiv_v4.tex`):
Appendix A.1 (lines 205–242), Eqs. (213) and (221), and Fig. 4.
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

private lemma star_fourier_one (t : UnitAddCircle) :
    star (fourier (T := 1) 1 t : ℂ) = fourier (T := 1) (-1) t := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [fourier_coe_apply, fourier_coe_apply]
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (r : ℂ) / ((1 : ℝ) : ℂ) =
      ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (r : ℂ) / ((1 : ℝ) : ℂ) =
      -(((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, h2, RCLike.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

private lemma fourierCoeff_const_fn (c : ℂ) (m : ℤ) :
    fourierCoeff (fun _ : UnitAddCircle ↦ c) m = if m = 0 then c else 0 := by
  rw [show (fun _ : UnitAddCircle ↦ c) = c • (fourier (T := 1) 0 : UnitAddCircle → ℂ) from
    funext fun _ ↦ by simp, fourierCoeff.const_smul, fourierCoeff_fourier_eq_ite]
  split_ifs <;> simp

private lemma fourier_sub_neg_eq (k j : ℤ) :
    fourierCoeff (fourier (T := 1) k : UnitAddCircle → ℂ) (-j) =
      if j = -k then 1 else 0 := by
  rw [fourierCoeff_fourier_eq_ite]; split_ifs <;> first | rfl | omega

private lemma hardyCoeff_tendsto_zero {n : ℕ}
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (a : Fin n) :
    Tendsto (fun r : ℕ ↦ ‖⟪siteBasisVec n r a, f⟫_ℂ‖) atTop (𝓝 0) := by
  have hs := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
    (hardyBasis.repr (vecHardyFinEquiv n f a)).2
  simp only [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.rpow_two] at hs
  have hsum : Summable fun r : ℕ ↦ ‖⟪siteBasisVec n r a, f⟫_ℂ‖ ^ 2 := by
    simpa only [inner_siteBasisVec] using hs
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero

private lemma finiteRange_reflected {n : ℕ} {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0) :
    ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff (reflectedSymbol A) j = 0 := fun j hj ↦ by
  rw [blochFourierCoeff_reflectedSymbol]; exact hM (-j) (by simpa using hj)

private lemma continuousBlockToeplitz_range_one_eq_zero_iff {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    continuousBlockToeplitz A f = 0 ↔ ∀ (r : ℕ) (a : Fin n),
      (if r = 0 then 0 else
        ∑ b : Fin n, blochFourierCoeff A (-1) a b * ⟪siteBasisVec n (r - 1) b, f⟫_ℂ) +
      (∑ b : Fin n, blochFourierCoeff A 0 a b * ⟪siteBasisVec n r b, f⟫_ℂ) +
      (∑ b : Fin n, blochFourierCoeff A 1 a b * ⟪siteBasisVec n (r + 1) b, f⟫_ℂ) = 0 := by
  rw [eq_zero_iff_forall_inner_siteBasisVec_eq_zero]
  refine forall₂_congr fun r a ↦ ?_
  rw [inner_siteBasisVec_continuousBlockToeplitz_of_finiteRange A 1 hM f r a]
  rcases r with _ | s
  · simp [Finset.sum_range_succ]
  · have hrest : ∑ c ∈ Finset.range s, ∑ b : Fin n,
        blochFourierCoeff A ((c : ℤ) - ((s + 1 : ℕ) : ℤ)) a b * ⟪siteBasisVec n c b, f⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun b _ ↦ by
        have := Finset.mem_range.mp hc; rw [hM _ (by omega)]; simp
    rw [show s + 1 + 1 + 1 = s + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, hrest, zero_add, show (s : ℤ) - ((s + 1 : ℕ) : ℤ) = -1 by omega,
      show ((s + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = 0 by omega,
      show ((s + 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = 1 by omega]
    simp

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
  have hinvI : (Complex.I : ℂ)⁻¹ = -Complex.I := Complex.inv_I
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

theorem geom_site_summable (a₀ : Fin 2) (u : ℝ) (hu : |u| < 1) (a : Fin 2) :
    Summable fun r : ℕ ↦
      ‖(if a = a₀ then ((Real.sqrt (1 - u ^ 2) * (-u) ^ r : ℝ) : ℂ) else 0)‖ ^ 2 := by
  have hu2 : u ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have hbase : Summable fun r : ℕ ↦ (u ^ 2) ^ r := summable_geometric_of_lt_one (sq_nonneg u) hu2
  by_cases ha : a = a₀
  · subst ha
    have hterm : (fun r : ℕ ↦ ‖((Real.sqrt (1 - u ^ 2) * (-u) ^ r : ℝ) : ℂ)‖ ^ 2) =
        fun r : ℕ ↦ (1 - u ^ 2) * (u ^ 2) ^ r := funext fun r ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (by linarith), ← pow_mul, mul_comm r 2, pow_mul, neg_sq]
    simp only [↓reduceIte, hterm]; exact hbase.mul_left (1 - u ^ 2)
  · simp [ha, summable_zero]

private lemma norm_vecHardyOfSeq_geom (a₀ : Fin 2) (u : ℝ) (hu : |u| < 1) :
    ‖vecHardyOfSeq
      (fun r a ↦ if a = a₀ then ((Real.sqrt (1 - u ^ 2) * (-u) ^ r : ℝ) : ℂ) else 0)
      (geom_site_summable a₀ u hu)‖ = 1 := by
  have hu2 : u ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have hsq : ‖vecHardyOfSeq
      (fun r a ↦ if a = a₀ then ((Real.sqrt (1 - u ^ 2) * (-u) ^ r : ℝ) : ℂ) else 0)
      (geom_site_summable a₀ u hu)‖ ^ 2 = 1 := by
    rw [norm_sq_vecHardyOfSeq, Fin.sum_univ_two]
    have hterm : ∀ r : ℕ, ‖((Real.sqrt (1 - u ^ 2) * (-u) ^ r : ℝ) : ℂ)‖ ^ 2 =
        (1 - u ^ 2) * (u ^ 2) ^ r := fun r ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (by linarith), ← pow_mul, mul_comm r 2, pow_mul, neg_sq]
    rcases fin2_cases a₀ with rfl | rfl
    · simp only [↓reduceIte, Fin.reduceEq, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, tsum_zero, add_zero, hterm, tsum_mul_left,
        tsum_geometric_of_lt_one (sq_nonneg u) hu2]
      exact mul_inv_cancel₀ (by linarith)
    · simp only [Fin.reduceEq, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, tsum_zero, zero_add, hterm, tsum_mul_left,
        tsum_geometric_of_lt_one (sq_nonneg u) hu2]
      exact mul_inv_cancel₀ (by linarith)
  nlinarith [norm_nonneg (vecHardyOfSeq
    (fun r a ↦ if a = a₀ then ((Real.sqrt (1 - u ^ 2) * (-u) ^ r : ℝ) : ℂ) else 0)
    (geom_site_summable a₀ u hu))]

end Helpers

section SSHSymmetriesAndFourier

/-- Sublattice symmetry `σ_z h(k) σ_z = -h(k)` of the non-Hermitian SSH Bloch Hamiltonian. -/
theorem sshSymbol_sublatticeSymmetry (t₁ γ : ℝ) (t : UnitAddCircle) :
    pauliZ * sshSymbol t₁ γ t * pauliZ = -sshSymbol t₁ γ t :=
  (pauliZ_conj_neg_iff (sshSymbol t₁ γ t)).mpr
    ⟨sshSymbol_apply_00 t₁ γ t, sshSymbol_apply_11 t₁ γ t⟩

/-- Pointwise Hermiticity of the non-Hermitian SSH Hamiltonian holds if and only if `γ = 0`. -/
theorem sshSymbol_isHermitian_iff (t₁ γ : ℝ) :
    (∀ t : UnitAddCircle, (sshSymbol t₁ γ t).IsHermitian) ↔ γ = 0 := by
  constructor
  · intro hHerm
    have h01 := congrFun (congrFun (hHerm 0).eq 0) 1
    simp only [Matrix.conjTranspose_apply, sshSymbol_apply_10, sshSymbol_apply_01, map_add,
      RCLike.star_def, Complex.conj_ofReal] at h01
    change ((t₁ - γ / 2 : ℝ) : ℂ) + star (fourier (T := 1) 1 (0 : UnitAddCircle) : ℂ) =
      ((t₁ + γ / 2 : ℝ) : ℂ) + (fourier (T := 1) (-1) (0 : UnitAddCircle) : ℂ) at h01
    rw [star_fourier_one] at h01
    have h1 : ((t₁ - γ / 2 : ℝ) : ℂ) = ((t₁ + γ / 2 : ℝ) : ℂ) := add_right_cancel h01
    push_cast at h1
    exact Complex.ofReal_eq_zero.mp (by linear_combination -h1)
  · rintro rfl t; ext i j
    have h1 : star (fourier (T := 1) 1 t : ℂ) = fourier (T := 1) (-1) t :=
      star_fourier_one t
    have hm1 : star (fourier (T := 1) (-1) t : ℂ) = fourier (T := 1) 1 t := by
      simpa using (congrArg star (star_fourier_one t)).symm
    fin_cases i <;> fin_cases j
    · change star (sshSymbol t₁ 0 t 0 0) = sshSymbol t₁ 0 t 0 0
      rw [sshSymbol_apply_00, star_zero]
    · change star (sshSymbol t₁ 0 t 1 0) = sshSymbol t₁ 0 t 0 1
      rw [sshSymbol_apply_10, sshSymbol_apply_01, star_add, h1, RCLike.star_def,
        Complex.conj_ofReal]; simp
    · change star (sshSymbol t₁ 0 t 0 1) = sshSymbol t₁ 0 t 1 0
      rw [sshSymbol_apply_01, sshSymbol_apply_10, star_add, hm1, RCLike.star_def,
        Complex.conj_ofReal]; simp
    · change star (sshSymbol t₁ 0 t 1 1) = sshSymbol t₁ 0 t 1 1
      rw [sshSymbol_apply_11, star_zero]

/-- Chiral symmetry `σ_z h(k) σ_z = -h(k)†` of the non-Hermitian SSH Hamiltonian holds if and
only if `γ = 0`. -/
theorem sshSymbol_chiral_iff (t₁ γ : ℝ) :
    (∀ t : UnitAddCircle,
      pauliZ * sshSymbol t₁ γ t * pauliZ = -(sshSymbol t₁ γ t)ᴴ) ↔ γ = 0 := by
  have hiff : (∀ t : UnitAddCircle, pauliZ * sshSymbol t₁ γ t * pauliZ = -(sshSymbol t₁ γ t)ᴴ) ↔
      (∀ t : UnitAddCircle, (sshSymbol t₁ γ t).IsHermitian) := by
    refine forall_congr' fun t ↦ ?_
    rw [sshSymbol_sublatticeSymmetry t₁ γ t, neg_inj, Matrix.IsHermitian, eq_comm]
  exact hiff.trans (sshSymbol_isHermitian_iff t₁ γ)

/-- Failure of chiral symmetry in the non-Hermitian SSH model whenever `γ ≠ 0`. -/
theorem sshSymbol_not_chiral_of_ne_zero (t₁ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (t : UnitAddCircle) :
    pauliZ * sshSymbol t₁ γ t * pauliZ ≠ -(sshSymbol t₁ γ t)ᴴ := by
  intro h
  rw [sshSymbol_sublatticeSymmetry t₁ γ t, neg_inj] at h
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.conjTranspose_apply, sshSymbol_apply_01, sshSymbol_apply_10, map_add,
    RCLike.star_def, Complex.conj_ofReal] at h01
  change ((t₁ + γ / 2 : ℝ) : ℂ) + (fourier (T := 1) (-1) t : ℂ) =
    ((t₁ - γ / 2 : ℝ) : ℂ) + star (fourier (T := 1) 1 t : ℂ) at h01
  rw [star_fourier_one] at h01
  have h1 : ((t₁ + γ / 2 : ℝ) : ℂ) = ((t₁ - γ / 2 : ℝ) : ℂ) := add_right_cancel h01
  push_cast at h1
  exact hγ (Complex.ofReal_eq_zero.mp (by linear_combination h1))

/-- Exact real-space Fourier hopping matrices `h_0`, `h_1`, `h_{-1}`, and `h_j = 0` (`|j| > 1`)
of `sshSymbol t₁ γ`. -/
theorem blochFourierCoeff_sshSymbol (t₁ γ : ℝ) (j : ℤ) :
    blochFourierCoeff (sshSymbol t₁ γ) j =
      if j = 0 then !![0, ((t₁ + γ / 2 : ℝ) : ℂ); ((t₁ - γ / 2 : ℝ) : ℂ), 0]
      else if j = 1 then !![0, (1 : ℂ); 0, 0]
      else if j = -1 then !![0, 0; (1 : ℂ), 0]
      else 0 := by
  ext a b; rw [blochFourierCoeff_entry]
  have hint : ∀ c : C(UnitAddCircle, ℂ),
      Integrable (c : UnitAddCircle → ℂ) AddCircle.haarAddCircle := fun c ↦
    c.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : ∀ (c : ℂ) (k m : ℤ),
      fourierCoeff (c • (fourier (T := 1) k : UnitAddCircle → ℂ)) m =
        if m = k then c else 0 := fun c k m ↦ by
    rw [fourierCoeff.const_smul, fourierCoeff_fourier_eq_ite, smul_eq_mul]; split_ifs <;> simp
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · have h00 : (continuousMatrixEntry (sshSymbol t₁ γ) 0 0 : UnitAddCircle → ℂ) = fun _ ↦ 0 :=
      funext fun t ↦ by simp
    rw [h00, fourierCoeff_const_fn]; split_ifs <;> simp
  · let f0 : C(UnitAddCircle, ℂ) := ((t₁ + γ / 2 : ℝ) : ℂ) • fourier (T := 1) 0
    let f1 : C(UnitAddCircle, ℂ) := (1 : ℂ) • fourier (T := 1) (-1)
    have h01 : (continuousMatrixEntry (sshSymbol t₁ γ) 0 1 : UnitAddCircle → ℂ) =
        (f0 : UnitAddCircle → ℂ) + (f1 : UnitAddCircle → ℂ) := funext fun t ↦ by simp [f0, f1]
    rw [h01, congrFun (fourierCoeff.add (hint f0) (hint f1)) (-j), Pi.add_apply]
    change fourierCoeff (((t₁ + γ / 2 : ℝ) : ℂ) • (fourier (T := 1) 0 : UnitAddCircle → ℂ)) (-j) +
      fourierCoeff ((1 : ℂ) • (fourier (T := 1) (-1) : UnitAddCircle → ℂ)) (-j) = _
    rw [hf, hf]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rcases eq_or_ne j 1 with rfl | hj1
      · simp
      · rcases eq_or_ne j (-1) with rfl | hjm1
        · simp
        · simp [hj0, hj1, hjm1, show -j ≠ 0 by omega, show -j ≠ -1 by omega]
  · let f0 : C(UnitAddCircle, ℂ) := ((t₁ - γ / 2 : ℝ) : ℂ) • fourier (T := 1) 0
    let f1 : C(UnitAddCircle, ℂ) := (1 : ℂ) • fourier (T := 1) 1
    have h10 : (continuousMatrixEntry (sshSymbol t₁ γ) 1 0 : UnitAddCircle → ℂ) =
        (f0 : UnitAddCircle → ℂ) + (f1 : UnitAddCircle → ℂ) := funext fun t ↦ by simp [f0, f1]
    rw [h10, congrFun (fourierCoeff.add (hint f0) (hint f1)) (-j), Pi.add_apply]
    change fourierCoeff (((t₁ - γ / 2 : ℝ) : ℂ) • (fourier (T := 1) 0 : UnitAddCircle → ℂ)) (-j) +
      fourierCoeff ((1 : ℂ) • (fourier (T := 1) 1 : UnitAddCircle → ℂ)) (-j) = _
    rw [hf, hf]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rcases eq_or_ne j 1 with rfl | hj1
      · simp
      · rcases eq_or_ne j (-1) with rfl | hjm1
        · simp
        · simp [hj0, hj1, hjm1, show -j ≠ 0 by omega, show -j ≠ 1 by omega]
  · have h11 : (continuousMatrixEntry (sshSymbol t₁ γ) 1 1 : UnitAddCircle → ℂ) = fun _ ↦ 0 :=
      funext fun t ↦ by simp
    rw [h11, fourierCoeff_const_fn]; split_ifs <;> simp

@[simp]
theorem blochFourierCoeff_sshSymbol_zero (t₁ γ : ℝ) :
    blochFourierCoeff (sshSymbol t₁ γ) 0 =
      !![0, ((t₁ + γ / 2 : ℝ) : ℂ); ((t₁ - γ / 2 : ℝ) : ℂ), 0] := by
  simp [blochFourierCoeff_sshSymbol]

@[simp]
theorem blochFourierCoeff_sshSymbol_one (t₁ γ : ℝ) :
    blochFourierCoeff (sshSymbol t₁ γ) 1 = !![0, (1 : ℂ); 0, 0] := by
  simp [blochFourierCoeff_sshSymbol]

@[simp]
theorem blochFourierCoeff_sshSymbol_neg_one (t₁ γ : ℝ) :
    blochFourierCoeff (sshSymbol t₁ γ) (-1) = !![0, 0; (1 : ℂ), 0] := by
  simp [blochFourierCoeff_sshSymbol]

theorem blochFourierCoeff_sshSymbol_of_one_lt (t₁ γ : ℝ) :
    ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff (sshSymbol t₁ γ) j = 0 := by
  intro j hj
  have hj0 : j ≠ 0 := by omega
  have hj1 : j ≠ 1 := by omega
  have hjm1 : j ≠ -1 := by omega
  simp [blochFourierCoeff_sshSymbol, hj0, hj1, hjm1]

end SSHSymmetriesAndFourier

section SSHWindingAndPhaseDiagram

/-- Upper-right Bloch matrix entry `(t₁ + γ / 2) + e^{-i k}` of the non-Hermitian SSH symbol. -/
def sshUpperEntry (t₁ γ : ℝ) : C(UnitAddCircle, ℂ) :=
  ContinuousMap.const UnitAddCircle ((t₁ + γ / 2 : ℝ) : ℂ) + fourier (T := 1) (-1)

theorem sshUpperEntry_def (t₁ γ : ℝ) :
    sshUpperEntry t₁ γ =
      ContinuousMap.const UnitAddCircle ((t₁ + γ / 2 : ℝ) : ℂ) + fourier (T := 1) (-1) := by
  simp only [sshUpperEntry]

@[simp]
theorem sshUpperEntry_apply (t₁ γ : ℝ) (t : UnitAddCircle) :
    sshUpperEntry t₁ γ t = ((t₁ + γ / 2 : ℝ) : ℂ) + fourier (T := 1) (-1) t := by
  simp [sshUpperEntry]

/-- Lower-left Bloch matrix entry `(t₁ - γ / 2) + e^{i k}` of the non-Hermitian SSH symbol. -/
def sshLowerEntry (t₁ γ : ℝ) : C(UnitAddCircle, ℂ) :=
  ContinuousMap.const UnitAddCircle ((t₁ - γ / 2 : ℝ) : ℂ) + fourier (T := 1) 1

theorem sshLowerEntry_def (t₁ γ : ℝ) :
    sshLowerEntry t₁ γ =
      ContinuousMap.const UnitAddCircle ((t₁ - γ / 2 : ℝ) : ℂ) + fourier (T := 1) 1 := by
  simp only [sshLowerEntry]

@[simp]
theorem sshLowerEntry_apply (t₁ γ : ℝ) (t : UnitAddCircle) :
    sshLowerEntry t₁ γ t = ((t₁ - γ / 2 : ℝ) : ℂ) + fourier (T := 1) 1 t := by
  simp [sshLowerEntry]

/-- Determinant factorization of the non-Hermitian SSH Bloch Hamiltonian. -/
theorem sshSymbol_det (t₁ γ : ℝ) (t : UnitAddCircle) :
    (sshSymbol t₁ γ t).det = -(sshUpperEntry t₁ γ t * sshLowerEntry t₁ γ t) := by
  rw [Matrix.det_fin_two]; simp

private lemma forall_real_add_fourier_ne_zero_iff (c : ℝ) {k : ℤ} (hk : k = 1 ∨ k = -1) :
    (∀ t : UnitAddCircle, ((c : ℂ) + fourier (T := 1) k t) ≠ 0) ↔ |c| ≠ 1 := by
  constructor
  · intro h heq
    have hnorm : ‖((c : ℂ))‖ = 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using heq
    have hsq : (((c : ℂ)) ^ 2).im = 0 := by norm_cast
    obtain ⟨t, ht⟩ := exists_zero_const_add_fourier_of_norm_eq_one hnorm hsq hk
    exact h t ht
  · intro hne t
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (winding_const_add_fourier_of_norm_lt
        (by simpa [Complex.norm_real, Real.norm_eq_abs] using hlt) k).1 t
    · exact (winding_const_add_fourier_of_one_lt
        (by simpa [Complex.norm_real, Real.norm_eq_abs] using hgt) k).1 t

/-- Point-gap characterization for the non-Hermitian SSH model: `det h(k) ≠ 0` everywhere if and
only if `|t₁ + γ / 2| ≠ 1` and `|t₁ - γ / 2| ≠ 1`. -/
theorem sshSymbol_det_ne_zero_iff (t₁ γ : ℝ) :
    (∀ t : UnitAddCircle, (sshSymbol t₁ γ t).det ≠ 0) ↔
      |t₁ + γ / 2| ≠ 1 ∧ |t₁ - γ / 2| ≠ 1 := by
  simp_rw [sshSymbol_det, neg_ne_zero, mul_ne_zero_iff, forall_and, sshUpperEntry_apply,
    sshLowerEntry_apply]
  rw [forall_real_add_fourier_ne_zero_iff (t₁ + γ / 2) (Or.inr rfl),
    forall_real_add_fourier_ne_zero_iff (t₁ - γ / 2) (Or.inl rfl)]

/-- Block winding number `ℐ₁` of the upper-right entry of the non-Hermitian SSH model. -/
theorem ssh_winding1_eq (t₁ γ : ℝ) :
    (|t₁ + γ / 2| < 1 → circleWindingNumber (sshUpperEntry t₁ γ) = -1) ∧
    (1 < |t₁ + γ / 2| → circleWindingNumber (sshUpperEntry t₁ γ) = 0) := by
  constructor
  · intro h
    have hn : ‖((t₁ + γ / 2 : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact h
    rw [sshUpperEntry_def]
    exact (winding_const_add_fourier_of_norm_lt hn (-1)).2
  · intro h
    have hn : 1 < ‖((t₁ + γ / 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact h
    rw [sshUpperEntry_def]
    exact (winding_const_add_fourier_of_one_lt hn (-1)).2

/-- Block winding number `ℐ₂` of the lower-left entry of the non-Hermitian SSH model. -/
theorem ssh_winding2_eq (t₁ γ : ℝ) :
    (|t₁ - γ / 2| < 1 → circleWindingNumber (sshLowerEntry t₁ γ) = 1) ∧
    (1 < |t₁ - γ / 2| → circleWindingNumber (sshLowerEntry t₁ γ) = 0) := by
  constructor
  · intro h
    have hn : ‖((t₁ - γ / 2 : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact h
    rw [sshLowerEntry_def]
    exact (winding_const_add_fourier_of_norm_lt hn 1).2
  · intro h
    have hn : 1 < ‖((t₁ - γ / 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact h
    rw [sshLowerEntry_def]
    exact (winding_const_add_fourier_of_one_lt hn 1).2

/-- Total Bloch winding number `ℐ = ℐ₁ + ℐ₂` of the point-gapped non-Hermitian SSH symbol. -/
theorem ssh_total_winding_eq {t₁ γ : ℝ}
    (hgap : ∀ t : UnitAddCircle, (sshSymbol t₁ γ t).det ≠ 0) :
    circleWindingNumber (detContinuousMap (sshSymbol t₁ γ)) =
      circleWindingNumber (sshUpperEntry t₁ γ) + circleWindingNumber (sshLowerEntry t₁ γ) := by
  have hdet : detContinuousMap (sshSymbol t₁ γ) =
      ContinuousMap.const UnitAddCircle (-1 : ℂ) * (sshUpperEntry t₁ γ * sshLowerEntry t₁ γ) := by
    ext t; simp [detContinuousMap_apply, sshSymbol_det]
  have hu : ∀ t : UnitAddCircle, sshUpperEntry t₁ γ t ≠ 0 := fun t ↦ by
    have ht := hgap t; rw [sshSymbol_det, neg_ne_zero, mul_ne_zero_iff] at ht; exact ht.1
  have hl : ∀ t : UnitAddCircle, sshLowerEntry t₁ γ t ≠ 0 := fun t ↦ by
    have ht := hgap t; rw [sshSymbol_det, neg_ne_zero, mul_ne_zero_iff] at ht; exact ht.2
  rw [hdet, circleWindingNumber_mul (fun _ ↦ neg_ne_zero.mpr one_ne_zero)
      (fun t ↦ mul_ne_zero (hu t) (hl t)),
    circleWindingNumber_const (neg_ne_zero.mpr one_ne_zero), zero_add,
    circleWindingNumber_mul hu hl]

/-- Normalized semi-infinite right zero mode of `T_{sshSymbol}` for `|t₁ + γ / 2| < 1`. -/
def sshRightZeroMode (t₁ γ : ℝ) (h : |t₁ + γ / 2| < 1) :
    VecHardySpace (EuclideanSpace ℂ (Fin 2)) :=
  vecHardyOfSeq
    (fun r a ↦ if a = (1 : Fin 2) then
      ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ r : ℝ) : ℂ) else 0)
    (geom_site_summable 1 (t₁ + γ / 2) h)

theorem sshRightZeroMode_def (t₁ γ : ℝ) (h : |t₁ + γ / 2| < 1) :
    sshRightZeroMode t₁ γ h = vecHardyOfSeq
      (fun r a ↦ if a = (1 : Fin 2) then
        ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ r : ℝ) : ℂ) else 0)
      (geom_site_summable 1 (t₁ + γ / 2) h) := by
  simp only [sshRightZeroMode]

theorem inner_siteBasisVec_sshRightZeroMode (t₁ γ : ℝ) (h : |t₁ + γ / 2| < 1)
    (r : ℕ) (a : Fin 2) :
    ⟪siteBasisVec 2 r a, sshRightZeroMode t₁ γ h⟫_ℂ =
      if a = (1 : Fin 2) then
        ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ r : ℝ) : ℂ)
      else 0 := by
  rw [sshRightZeroMode_def, inner_siteBasisVec_vecHardyOfSeq]

theorem norm_sshRightZeroMode (t₁ γ : ℝ) (h : |t₁ + γ / 2| < 1) :
    ‖sshRightZeroMode t₁ γ h‖ = 1 :=
  norm_vecHardyOfSeq_geom 1 (t₁ + γ / 2) h

theorem sshRightZeroMode_ne_zero (t₁ γ : ℝ) (h : |t₁ + γ / 2| < 1) :
    sshRightZeroMode t₁ γ h ≠ 0 := fun h0 ↦ by
  have := norm_sshRightZeroMode t₁ γ h; rw [h0, norm_zero] at this; norm_num at this

/-- Normalized semi-infinite left zero mode of `T_{\widetilde{sshSymbol}}` for
`|t₁ - γ / 2| < 1`. -/
def sshLeftZeroMode (t₁ γ : ℝ) (h : |t₁ - γ / 2| < 1) :
    VecHardySpace (EuclideanSpace ℂ (Fin 2)) :=
  vecHardyOfSeq
    (fun r a ↦ if a = (0 : Fin 2) then
      ((Real.sqrt (1 - (t₁ - γ / 2) ^ 2) * (-(t₁ - γ / 2)) ^ r : ℝ) : ℂ) else 0)
    (geom_site_summable 0 (t₁ - γ / 2) h)

theorem sshLeftZeroMode_def (t₁ γ : ℝ) (h : |t₁ - γ / 2| < 1) :
    sshLeftZeroMode t₁ γ h = vecHardyOfSeq
      (fun r a ↦ if a = (0 : Fin 2) then
        ((Real.sqrt (1 - (t₁ - γ / 2) ^ 2) * (-(t₁ - γ / 2)) ^ r : ℝ) : ℂ) else 0)
      (geom_site_summable 0 (t₁ - γ / 2) h) := by
  simp only [sshLeftZeroMode]

theorem inner_siteBasisVec_sshLeftZeroMode (t₁ γ : ℝ) (h : |t₁ - γ / 2| < 1)
    (r : ℕ) (a : Fin 2) :
    ⟪siteBasisVec 2 r a, sshLeftZeroMode t₁ γ h⟫_ℂ =
      if a = (0 : Fin 2) then
        ((Real.sqrt (1 - (t₁ - γ / 2) ^ 2) * (-(t₁ - γ / 2)) ^ r : ℝ) : ℂ)
      else 0 := by
  rw [sshLeftZeroMode_def, inner_siteBasisVec_vecHardyOfSeq]

theorem norm_sshLeftZeroMode (t₁ γ : ℝ) (h : |t₁ - γ / 2| < 1) :
    ‖sshLeftZeroMode t₁ γ h‖ = 1 :=
  norm_vecHardyOfSeq_geom 0 (t₁ - γ / 2) h

theorem sshLeftZeroMode_ne_zero (t₁ γ : ℝ) (h : |t₁ - γ / 2| < 1) :
    sshLeftZeroMode t₁ γ h ≠ 0 := fun h0 ↦ by
  have := norm_sshLeftZeroMode t₁ γ h; rw [h0, norm_zero] at this; norm_num at this

private lemma ker_sshSymbol_recurrence (t₁ γ : ℝ)
    {f : VecHardySpace (EuclideanSpace ℂ (Fin 2))}
    (hf : continuousBlockToeplitz (sshSymbol t₁ γ) f = 0) (r : ℕ) :
    ⟪siteBasisVec 2 r 0, f⟫_ℂ = 0 ∧
    ⟪siteBasisVec 2 r 1, f⟫_ℂ = (-((t₁ + γ / 2 : ℝ) : ℂ)) ^ r * ⟪siteBasisVec 2 0 1, f⟫_ℂ := by
  rw [continuousBlockToeplitz_range_one_eq_zero_iff (blochFourierCoeff_sshSymbol_of_one_lt t₁ γ)]
    at hf
  have h0 : ∀ k : ℕ, ⟪siteBasisVec 2 k 0, f⟫_ℂ = 0 := by
    have hrec : ∀ k : ℕ, (if k = 0 then (0 : ℂ) else ⟪siteBasisVec 2 (k - 1) 0, f⟫_ℂ) +
        ((t₁ - γ / 2 : ℝ) : ℂ) * ⟪siteBasisVec 2 k 0, f⟫_ℂ = 0 := fun k ↦ by
      have hz := hf k 1
      simp only [blochFourierCoeff_sshSymbol_neg_one, blochFourierCoeff_sshSymbol_zero,
        blochFourierCoeff_sshSymbol_one, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, add_zero, one_mul] at hz
      exact hz
    by_cases hw : ((t₁ - γ / 2 : ℝ) : ℂ) = 0
    · intro k; have hk1 := hrec (k + 1); simpa [hw] using hk1
    · intro k; induction k with
      | zero =>
        have hk0 := hrec 0; simp only [↓reduceIte, zero_add] at hk0
        exact (mul_eq_zero.mp hk0).resolve_left hw
      | succ s ih =>
        have hks := hrec (s + 1)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, ih, zero_add] at hks
        exact (mul_eq_zero.mp hks).resolve_left hw
  refine ⟨h0 r, ?_⟩
  induction r with
  | zero => simp
  | succ s ih =>
    have hz := hf s 0
    simp only [blochFourierCoeff_sshSymbol_neg_one, blochFourierCoeff_sshSymbol_zero,
      blochFourierCoeff_sshSymbol_one, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, ite_self, zero_add,
      one_mul] at hz
    have hstep : ⟪siteBasisVec 2 (s + 1) 1, f⟫_ℂ =
        -((t₁ + γ / 2 : ℝ) : ℂ) * ⟪siteBasisVec 2 s 1, f⟫_ℂ := by linear_combination hz
    rw [hstep, ih, pow_succ', mul_assoc]

/-- Exact kernel of `T_{sshSymbol}` when `|t₁ + γ / 2| < 1`: spanned by `sshRightZeroMode`. -/
theorem ker_continuousBlockToeplitz_sshSymbol_eq_span {t₁ γ : ℝ} (h : |t₁ + γ / 2| < 1) :
    LinearMap.ker (continuousBlockToeplitz (sshSymbol t₁ γ) :
      VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2))) =
      Submodule.span ℂ {sshRightZeroMode t₁ γ h} := by
  have hzero : continuousBlockToeplitz (sshSymbol t₁ γ) (sshRightZeroMode t₁ γ h) = 0 := by
    rw [continuousBlockToeplitz_range_one_eq_zero_iff (blochFourierCoeff_sshSymbol_of_one_lt t₁ γ)]
    intro r a
    simp only [blochFourierCoeff_sshSymbol_neg_one, blochFourierCoeff_sshSymbol_zero,
      blochFourierCoeff_sshSymbol_one, inner_siteBasisVec_sshRightZeroMode]
    rcases fin2_cases a with rfl | rfl
    · simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, ite_self,
        zero_add, one_mul]
      push_cast; rw [pow_succ']; ring
    · simp
  have hspos : (0 : ℝ) < Real.sqrt (1 - (t₁ + γ / 2) ^ 2) :=
    Real.sqrt_pos.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg (t₁ + γ / 2)])
  have hsne : ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hspos.ne'
  ext f
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
  refine ⟨fun hf ↦ ⟨⟪siteBasisVec 2 0 1, f⟫_ℂ / ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) : ℝ) : ℂ),
      ?_⟩, fun ⟨d, hd⟩ ↦ by rw [← hd, map_smul, hzero, smul_zero]⟩
  rw [← sub_eq_zero, eq_zero_iff_forall_inner_siteBasisVec_eq_zero]
  intro r a
  obtain ⟨hr0, hr1⟩ := ker_sshSymbol_recurrence t₁ γ hf r
  rw [inner_sub_right, inner_smul_right, inner_siteBasisVec_sshRightZeroMode]
  rcases fin2_cases a with rfl | rfl
  · simp [hr0]
  · simp only [↓reduceIte, hr1]
    set s : ℂ := ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) : ℝ) : ℂ)
    have hmul : ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ r : ℝ) : ℂ) =
        s * (-((t₁ + γ / 2 : ℝ) : ℂ)) ^ r := by
      dsimp [s]; push_cast; rfl
    rw [hmul]
    have hs0 : s ≠ 0 := hsne
    field_simp [hs0]; ring

/-- Trivial kernel of `T_{sshSymbol}` when `1 ≤ |t₁ + γ / 2|`. -/
theorem ker_continuousBlockToeplitz_sshSymbol_eq_bot {t₁ γ : ℝ} (h : 1 ≤ |t₁ + γ / 2|) :
    LinearMap.ker (continuousBlockToeplitz (sshSymbol t₁ γ) :
      VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2))) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
  rw [eq_zero_iff_forall_inner_siteBasisVec_eq_zero]
  have hnorm : ∀ r : ℕ, ‖⟪siteBasisVec 2 0 1, f⟫_ℂ‖ ≤ ‖⟪siteBasisVec 2 r 1, f⟫_ℂ‖ := fun r ↦ by
    rw [(ker_sshSymbol_recurrence t₁ γ hf r).2, norm_mul, norm_pow, norm_neg,
      Complex.norm_real, Real.norm_eq_abs]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h)
  have h01 : ⟪siteBasisVec 2 0 1, f⟫_ℂ = 0 := norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (hardyCoeff_tendsto_zero f 1) hnorm)
    (norm_nonneg _))
  intro r a; obtain ⟨hr0, hr1⟩ := ker_sshSymbol_recurrence t₁ γ hf r
  rcases fin2_cases a with rfl | rfl <;> simp [hr0, hr1, h01]

private lemma ker_reflected_sshSymbol_recurrence (t₁ γ : ℝ)
    {f : VecHardySpace (EuclideanSpace ℂ (Fin 2))}
    (hf : continuousBlockToeplitz (reflectedSymbol (sshSymbol t₁ γ)) f = 0) (r : ℕ) :
    ⟪siteBasisVec 2 r 1, f⟫_ℂ = 0 ∧
    ⟪siteBasisVec 2 r 0, f⟫_ℂ = (-((t₁ - γ / 2 : ℝ) : ℂ)) ^ r * ⟪siteBasisVec 2 0 0, f⟫_ℂ := by
  rw [continuousBlockToeplitz_range_one_eq_zero_iff
    (finiteRange_reflected (blochFourierCoeff_sshSymbol_of_one_lt t₁ γ))] at hf
  have h1 : ∀ k : ℕ, ⟪siteBasisVec 2 k 1, f⟫_ℂ = 0 := by
    have hrec : ∀ k : ℕ, (if k = 0 then (0 : ℂ) else ⟪siteBasisVec 2 (k - 1) 1, f⟫_ℂ) +
        ((t₁ + γ / 2 : ℝ) : ℂ) * ⟪siteBasisVec 2 k 1, f⟫_ℂ = 0 := fun k ↦ by
      have hz := hf k 0
      simp only [blochFourierCoeff_reflectedSymbol, neg_neg, neg_zero,
        blochFourierCoeff_sshSymbol_one,
        blochFourierCoeff_sshSymbol_zero, blochFourierCoeff_sshSymbol_neg_one, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
        add_zero, one_mul] at hz
      simpa using hz
    by_cases hu : ((t₁ + γ / 2 : ℝ) : ℂ) = 0
    · intro k; have hk1 := hrec (k + 1); simpa [hu] using hk1
    · intro k; induction k with
      | zero =>
        have hk0 := hrec 0; simp only [↓reduceIte, zero_add] at hk0
        exact (mul_eq_zero.mp hk0).resolve_left hu
      | succ s ih =>
        have hks := hrec (s + 1)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, ih, zero_add] at hks
        exact (mul_eq_zero.mp hks).resolve_left hu
  refine ⟨h1 r, ?_⟩
  induction r with
  | zero => simp
  | succ s ih =>
    have hz := hf s 1
    simp only [blochFourierCoeff_reflectedSymbol, neg_neg, neg_zero,
      blochFourierCoeff_sshSymbol_one,
      blochFourierCoeff_sshSymbol_zero, blochFourierCoeff_sshSymbol_neg_one, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul,
      add_zero, ite_self, zero_add, one_mul] at hz
    have hstep : ⟪siteBasisVec 2 (s + 1) 0, f⟫_ℂ =
        -((t₁ - γ / 2 : ℝ) : ℂ) * ⟪siteBasisVec 2 s 0, f⟫_ℂ := by linear_combination hz
    rw [hstep, ih, pow_succ', mul_assoc]

/-- Exact kernel of `T_{\widetilde{sshSymbol}}` when `|t₁ - γ / 2| < 1`: spanned by
`sshLeftZeroMode`. -/
theorem ker_continuousBlockToeplitz_reflected_sshSymbol_eq_span {t₁ γ : ℝ} (h : |t₁ - γ / 2| < 1) :
    LinearMap.ker (continuousBlockToeplitz (reflectedSymbol (sshSymbol t₁ γ)) :
      VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2))) =
      Submodule.span ℂ {sshLeftZeroMode t₁ γ h} := by
  have hzero : continuousBlockToeplitz (reflectedSymbol (sshSymbol t₁ γ))
      (sshLeftZeroMode t₁ γ h) = 0 := by
    rw [continuousBlockToeplitz_range_one_eq_zero_iff
      (finiteRange_reflected (blochFourierCoeff_sshSymbol_of_one_lt t₁ γ))]
    intro r a
    simp only [blochFourierCoeff_reflectedSymbol, neg_neg, neg_zero,
      blochFourierCoeff_sshSymbol_one,
      blochFourierCoeff_sshSymbol_zero, blochFourierCoeff_sshSymbol_neg_one,
      inner_siteBasisVec_sshLeftZeroMode]
    rcases fin2_cases a with rfl | rfl
    · simp
    · simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_zero, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, ite_self,
        zero_add, one_mul]
      push_cast; rw [pow_succ']; ring
  have hspos : (0 : ℝ) < Real.sqrt (1 - (t₁ - γ / 2) ^ 2) :=
    Real.sqrt_pos.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg (t₁ - γ / 2)])
  have hsne : ((Real.sqrt (1 - (t₁ - γ / 2) ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hspos.ne'
  ext f
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
  refine ⟨fun hf ↦ ⟨⟪siteBasisVec 2 0 0, f⟫_ℂ / ((Real.sqrt (1 - (t₁ - γ / 2) ^ 2) : ℝ) : ℂ),
      ?_⟩, fun ⟨d, hd⟩ ↦ by rw [← hd, map_smul, hzero, smul_zero]⟩
  rw [← sub_eq_zero, eq_zero_iff_forall_inner_siteBasisVec_eq_zero]
  intro r a; obtain ⟨hr1, hr0⟩ := ker_reflected_sshSymbol_recurrence t₁ γ hf r
  rw [inner_sub_right, inner_smul_right, inner_siteBasisVec_sshLeftZeroMode]
  rcases fin2_cases a with rfl | rfl
  · simp only [↓reduceIte, hr0]
    set s : ℂ := ((Real.sqrt (1 - (t₁ - γ / 2) ^ 2) : ℝ) : ℂ)
    have hmul : ((Real.sqrt (1 - (t₁ - γ / 2) ^ 2) * (-(t₁ - γ / 2)) ^ r : ℝ) : ℂ) =
        s * (-((t₁ - γ / 2 : ℝ) : ℂ)) ^ r := by
      dsimp [s]; push_cast; rfl
    rw [hmul]
    have hs0 : s ≠ 0 := hsne
    field_simp [hs0]; ring
  · simp [hr1]

/-- Trivial kernel of `T_{\widetilde{sshSymbol}}` when `1 ≤ |t₁ - γ / 2|`. -/
theorem ker_continuousBlockToeplitz_reflected_sshSymbol_eq_bot {t₁ γ : ℝ} (h : 1 ≤ |t₁ - γ / 2|) :
    LinearMap.ker (continuousBlockToeplitz (reflectedSymbol (sshSymbol t₁ γ)) :
      VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2))) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
  rw [eq_zero_iff_forall_inner_siteBasisVec_eq_zero]
  have hnorm : ∀ r : ℕ, ‖⟪siteBasisVec 2 0 0, f⟫_ℂ‖ ≤ ‖⟪siteBasisVec 2 r 0, f⟫_ℂ‖ := fun r ↦ by
    rw [(ker_reflected_sshSymbol_recurrence t₁ γ hf r).2, norm_mul, norm_pow, norm_neg,
      Complex.norm_real, Real.norm_eq_abs]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h)
  have h00 : ⟪siteBasisVec 2 0 0, f⟫_ℂ = 0 := norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (hardyCoeff_tendsto_zero f 0) hnorm)
    (norm_nonneg _))
  intro r a; obtain ⟨hr1, hr0⟩ := ker_reflected_sshSymbol_recurrence t₁ γ hf r
  rcases fin2_cases a with rfl | rfl <;> simp [hr1, hr0, h00]

/-- Exact boundary nullity splitting `K = |ℐ₁| + |ℐ₂|` for the point-gapped non-Hermitian SSH
chain. -/
theorem ssh_splittingNullity_eq {t₁ γ : ℝ}
    (hgap : ∀ t : UnitAddCircle, (sshSymbol t₁ γ t).det ≠ 0) :
    splittingNullity (sshSymbol t₁ γ) =
      (circleWindingNumber (sshUpperEntry t₁ γ)).natAbs +
      (circleWindingNumber (sshLowerEntry t₁ γ)).natAbs := by
  obtain ⟨h1, h2⟩ := (sshSymbol_det_ne_zero_iff t₁ γ).mp hgap
  rw [splittingNullity_def]; congr 1
  · rcases lt_or_gt_of_ne h1 with hlt | hgt
    · rw [ker_continuousBlockToeplitz_sshSymbol_eq_span hlt,
        finrank_span_singleton (sshRightZeroMode_ne_zero t₁ γ hlt), (ssh_winding1_eq t₁ γ).1 hlt]
      rfl
    · rw [ker_continuousBlockToeplitz_sshSymbol_eq_bot hgt.le, finrank_bot,
        (ssh_winding1_eq t₁ γ).2 hgt]
      rfl
  · rcases lt_or_gt_of_ne h2 with hlt | hgt
    · rw [ker_continuousBlockToeplitz_reflected_sshSymbol_eq_span hlt,
        finrank_span_singleton (sshLeftZeroMode_ne_zero t₁ γ hlt), (ssh_winding2_eq t₁ γ).1 hlt]
      rfl
    · rw [ker_continuousBlockToeplitz_reflected_sshSymbol_eq_bot hgt.le, finrank_bot,
        (ssh_winding2_eq t₁ γ).2 hgt]
      rfl

private lemma ssh_phase_helper {t₁ γ : ℝ} (hu : 1 < |t₁ + γ / 2|) (hl : 1 < |t₁ - γ / 2|) :
    circleWindingNumber (sshUpperEntry t₁ γ) = 0 ∧
    circleWindingNumber (sshLowerEntry t₁ γ) = 0 ∧
    splittingNullity (sshSymbol t₁ γ) = 0 := by
  have hgap := (sshSymbol_det_ne_zero_iff t₁ γ).mpr ⟨hu.ne', hl.ne'⟩
  have hw1 := (ssh_winding1_eq t₁ γ).2 hu
  have hw2 := (ssh_winding2_eq t₁ γ).2 hl
  refine ⟨hw1, hw2, ?_⟩; rw [ssh_splittingNullity_eq hgap, hw1, hw2]; rfl

private lemma ssh_phase_one_helper {t₁ γ : ℝ}
    (h : (1 < |t₁ + γ / 2| ∧ |t₁ - γ / 2| < 1) ∨ (|t₁ + γ / 2| < 1 ∧ 1 < |t₁ - γ / 2|)) :
    (circleWindingNumber (sshUpperEntry t₁ γ)).natAbs +
      (circleWindingNumber (sshLowerEntry t₁ γ)).natAbs = 1 ∧
    splittingNullity (sshSymbol t₁ γ) = 1 := by
  rcases h with ⟨hu, hl⟩ | ⟨hu, hl⟩
  · have hgap := (sshSymbol_det_ne_zero_iff t₁ γ).mpr ⟨hu.ne', hl.ne⟩
    have hsum : (circleWindingNumber (sshUpperEntry t₁ γ)).natAbs +
        (circleWindingNumber (sshLowerEntry t₁ γ)).natAbs = 1 := by
      rw [(ssh_winding1_eq t₁ γ).2 hu, (ssh_winding2_eq t₁ γ).1 hl]; rfl
    exact ⟨hsum, (ssh_splittingNullity_eq hgap).trans hsum⟩
  · have hgap := (sshSymbol_det_ne_zero_iff t₁ γ).mpr ⟨hu.ne, hl.ne'⟩
    have hsum : (circleWindingNumber (sshUpperEntry t₁ γ)).natAbs +
        (circleWindingNumber (sshLowerEntry t₁ γ)).natAbs = 1 := by
      rw [(ssh_winding1_eq t₁ γ).1 hu, (ssh_winding2_eq t₁ γ).2 hl]; rfl
    exact ⟨hsum, (ssh_splittingNullity_eq hgap).trans hsum⟩

/-- Complete phase diagram at `γ = 4 / 3` (`K = 2` for `|t₁| < 1 / 3`, `K = 1` for
`1 / 3 < |t₁| < 5 / 3`, and `K = 0` for `5 / 3 < |t₁|`). -/
theorem ssh_four_thirds_phase_diagram (t₁ : ℝ) :
    (-1 / 3 < t₁ ∧ t₁ < 1 / 3 →
      circleWindingNumber (sshUpperEntry t₁ (4 / 3)) = -1 ∧
      circleWindingNumber (sshLowerEntry t₁ (4 / 3)) = 1 ∧
      splittingNullity (sshSymbol t₁ (4 / 3)) = 2) ∧
    (1 / 3 < |t₁| ∧ |t₁| < 5 / 3 →
      (circleWindingNumber (sshUpperEntry t₁ (4 / 3))).natAbs +
        (circleWindingNumber (sshLowerEntry t₁ (4 / 3))).natAbs = 1 ∧
      splittingNullity (sshSymbol t₁ (4 / 3)) = 1) ∧
    (5 / 3 < |t₁| →
      circleWindingNumber (sshUpperEntry t₁ (4 / 3)) = 0 ∧
      circleWindingNumber (sshLowerEntry t₁ (4 / 3)) = 0 ∧
      splittingNullity (sshSymbol t₁ (4 / 3)) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ha, hb⟩
    have hu : |t₁ + (4 / 3 : ℝ) / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hl : |t₁ - (4 / 3 : ℝ) / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hgap := (sshSymbol_det_ne_zero_iff t₁ (4 / 3)).mpr ⟨hu.ne, hl.ne⟩
    have hw1 := (ssh_winding1_eq t₁ (4 / 3)).1 hu
    have hw2 := (ssh_winding2_eq t₁ (4 / 3)).1 hl
    refine ⟨hw1, hw2, ?_⟩; rw [ssh_splittingNullity_eq hgap, hw1, hw2]; rfl
  · rintro ⟨ha, hb⟩; refine ssh_phase_one_helper ?_
    rcases le_total 0 t₁ with hnn | hnp
    · rw [abs_of_nonneg hnn] at ha hb
      exact Or.inl ⟨lt_abs.mpr (Or.inl (by linarith)), abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · rw [abs_of_nonpos hnp] at ha hb
      exact Or.inr ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, lt_abs.mpr (Or.inr (by linarith))⟩
  · intro ha; rcases le_total 0 t₁ with hnn | hnp
    · rw [abs_of_nonneg hnn] at ha
      exact ssh_phase_helper (lt_abs.mpr (Or.inl (by linarith)))
        (lt_abs.mpr (Or.inl (by linarith)))
    · rw [abs_of_nonpos hnp] at ha
      exact ssh_phase_helper (lt_abs.mpr (Or.inr (by linarith)))
        (lt_abs.mpr (Or.inr (by linarith)))

/-- Complete phase diagram at `γ = 3` (`K = 0` for `|t₁| < 1 / 2`, `K = 1` for
`1 / 2 < |t₁| < 5 / 2`, and `K = 0` for `5 / 2 < |t₁|`). -/
theorem ssh_gamma_three_phase_diagram (t₁ : ℝ) :
    (|t₁| < 1 / 2 →
      circleWindingNumber (sshUpperEntry t₁ 3) = 0 ∧
      circleWindingNumber (sshLowerEntry t₁ 3) = 0 ∧
      splittingNullity (sshSymbol t₁ 3) = 0) ∧
    (1 / 2 < |t₁| ∧ |t₁| < 5 / 2 →
      (circleWindingNumber (sshUpperEntry t₁ 3)).natAbs +
        (circleWindingNumber (sshLowerEntry t₁ 3)).natAbs = 1 ∧
      splittingNullity (sshSymbol t₁ 3) = 1) ∧
    (5 / 2 < |t₁| →
      circleWindingNumber (sshUpperEntry t₁ 3) = 0 ∧
      circleWindingNumber (sshLowerEntry t₁ 3) = 0 ∧
      splittingNullity (sshSymbol t₁ 3) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; obtain ⟨ha, hb⟩ := abs_lt.mp h
    exact ssh_phase_helper (lt_abs.mpr (Or.inl (by linarith)))
      (lt_abs.mpr (Or.inr (by linarith)))
  · rintro ⟨ha, hb⟩; refine ssh_phase_one_helper ?_
    rcases le_total 0 t₁ with hnn | hnp
    · rw [abs_of_nonneg hnn] at ha hb
      exact Or.inl ⟨lt_abs.mpr (Or.inl (by linarith)), abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · rw [abs_of_nonpos hnp] at ha hb
      exact Or.inr ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, lt_abs.mpr (Or.inr (by linarith))⟩
  · intro ha; rcases le_total 0 t₁ with hnn | hnp
    · rw [abs_of_nonneg hnn] at ha
      exact ssh_phase_helper (lt_abs.mpr (Or.inl (by linarith)))
        (lt_abs.mpr (Or.inl (by linarith)))
    · rw [abs_of_nonpos hnp] at ha
      exact ssh_phase_helper (lt_abs.mpr (Or.inr (by linarith)))
        (lt_abs.mpr (Or.inr (by linarith)))

end SSHWindingAndPhaseDiagram

end Papers.arxiv_2405_09728

end
end
