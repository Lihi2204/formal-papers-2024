module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Agustin, Xavier Mestre, "Exploiting
   Multiple Polarizations in Extra Large Holographic MIMO", arXiv:2410.08839 (v1),
   https://arxiv.org/abs/2410.08839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08839.Defs
public import Papers.arxiv_2410_08839.RiemannConvergence
public import Papers.arxiv_2410_08839.WaterfillingDoF

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Holographic ULA Asymptotic Gramians, Integrals, and Capacity Limits

Formalizes Section IV-A (`\label{sec:ULA}`, Proposition 1 `\label{prop:ULA3x3}`, Proposition 2
`\label{prop:ULA2x3}`, high-SNR expansion, and `(ϱ, θ)` scaling invariance) and Appendix B from
Adrian Agustin and Xavier Mestre, *"Exploiting Multiple Polarizations in Extra Large Holographic
MIMO"* (`arXiv:2410.08839v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_08839

open Filter InformationTheory MeasureTheory Set
open scoped BigOperators Matrix ComplexOrder Topology

/-! ### 1. Finite ULA Normalized Gramian Identities (`sec:proofsPropsULA`) -/

section FiniteGramian

/-- Center distance `centerDist 0 (D * sin θ) (D * cos θ)` equals `D` for `0 ≤ D`. -/
theorem centerDist_ula {D : ℝ} (hD : 0 ≤ D) (θ : ℝ) :
    centerDist 0 (D * Real.sin θ) (D * Real.cos θ) = D := by
  rw [centerDist_def, show (0 : ℝ) ^ 2 + (D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 =
      D ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) by ring,
    Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq hD]

/-- Selecting `rPol ≤ 3` receive polarizations commutes with `normGramian`. -/
theorem normGramian_eq_polSubmatrix (K M tPol rPol : ℕ) (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ : ℝ) :
    normGramian K M tPol rPol ht hr Δ_T x₀ y₀ z₀ =
      polSubmatrix hr hr (normGramian K M tPol 3 ht (le_refl 3) Δ_T x₀ y₀ z₀) := by
  ext i₁ i₂
  simp only [normGramian_def, polSubmatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rfl

private lemma ulaElem_perpProj3_mul_self (u dc : ℝ) (hr : 0 < u ^ 2 + dc ^ 2) :
    polSubmatrix (le_refl 3) (le_refl 3) (perpProj ![0, u, -dc]) *
      (polSubmatrix (le_refl 3) (le_refl 3) (perpProj ![0, u, -dc]))ᴴ =
      Matrix.of
        ![![(1 : ℂ), 0, 0],
          ![0, ((dc ^ 2 / (u ^ 2 + dc ^ 2) : ℝ) : ℂ), ((u * dc / (u ^ 2 + dc ^ 2) : ℝ) : ℂ)],
          ![0, ((u * dc / (u ^ 2 + dc ^ 2) : ℝ) : ℂ),
            ((1 - dc ^ 2 / (u ^ 2 + dc ^ 2) : ℝ) : ℂ)]] := by
  have hr0 : u ^ 2 + dc ^ 2 ≠ 0 := hr.ne'
  have hnorm : (∑ a : Fin 3, (![0, u, -dc] a) ^ 2) = u ^ 2 + dc ^ 2 := by
    rw [Fin.sum_univ_three]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, polSubmatrix_apply,
      perpProj_apply, unitOuter_apply, hnorm, Fin.sum_univ_three] <;>
    norm_cast <;> field_simp <;> ring

private lemma ulaElem_perpProj2_mul_self (u dc : ℝ) (hr : 0 < u ^ 2 + dc ^ 2) :
    polSubmatrix (by omega : 2 ≤ 3) (le_refl 3) (perpProj ![0, u, -dc]) *
      (polSubmatrix (by omega : 2 ≤ 3) (le_refl 3) (perpProj ![0, u, -dc]))ᴴ =
      Matrix.of
        ![![(1 : ℂ), 0, 0],
          ![0, ((dc ^ 4 / (u ^ 2 + dc ^ 2) ^ 2 : ℝ) : ℂ),
            ((u * dc ^ 3 / (u ^ 2 + dc ^ 2) ^ 2 : ℝ) : ℂ)],
          ![0, ((u * dc ^ 3 / (u ^ 2 + dc ^ 2) ^ 2 : ℝ) : ℂ),
            ((dc ^ 2 / (u ^ 2 + dc ^ 2) - dc ^ 4 / (u ^ 2 + dc ^ 2) ^ 2 : ℝ) : ℂ)]] := by
  have hr0 : u ^ 2 + dc ^ 2 ≠ 0 := hr.ne'
  have hnorm : (∑ a : Fin 3, (![0, u, -dc] a) ^ 2) = u ^ 2 + dc ^ 2 := by
    rw [Fin.sum_univ_three]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, polSubmatrix_apply,
      perpProj_apply, unitOuter_apply, hnorm, Fin.sum_univ_two] <;>
    norm_cast <;> field_simp <;> ring

private lemma distSq_ula_eq (Δ_T D θ : ℝ) (m : ℤ) :
    distSq Δ_T 0 (D * Real.sin θ) (D * Real.cos θ) 0 m =
      ((m : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 := by
  rw [distSq_def]; ring

private lemma propVec_ula_eq (Δ_T D θ : ℝ) (m : ℤ) :
    propVec Δ_T 0 (D * Real.sin θ) (D * Real.cos θ) 0 m =
      ![0, (m : ℝ) * Δ_T - D * Real.sin θ, -(D * Real.cos θ)] := by
  ext a; fin_cases a <;> simp

private lemma sum_ula_entry (M : ℕ) (D : ℝ) (r2 g : UlaIdx M → ℝ) {b : ℝ}
    (hb : (((2 * M + 1 : ℕ) : ℝ)⁻¹) * ∑ m : UlaIdx M, g m / r2 m = b) :
    (∑ m : UlaIdx M, (((D ^ 2 / (((2 * M + 1 : ℕ) : ℝ) * r2 m) : ℝ)) : ℂ) * ((g m : ℝ) : ℂ)) =
      ((D ^ 2 : ℝ) : ℂ) * (b : ℂ) := by
  simp_rw [← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum]; congr 1
  rw [← hb, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; ring

private lemma sum_ula_even_eq (M : ℕ) (Δ_T y₀ dc : ℝ) (k : ℕ) :
    (((2 * M + 1 : ℕ) : ℝ)⁻¹) *
        ∑ m : UlaIdx M, ((((m.1 : ℝ) * Δ_T - y₀) ^ 2 + dc ^ 2) ^ k)⁻¹ =
      ulaFiniteSumEven M Δ_T y₀ dc (2 * k) := by
  rw [ulaFiniteSumEven_def]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hr : 0 ≤ ((m.1 : ℝ) * Δ_T - y₀) ^ 2 + dc ^ 2 := by positivity
  have hd : distSq Δ_T 0 y₀ dc 0 m.1 = ((m.1 : ℝ) * Δ_T - y₀) ^ 2 + dc ^ 2 := by
    rw [distSq_def]; ring
  rw [hd, show -(((2 * k : ℕ) : ℝ) / 2) = -((k : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hr, Real.rpow_natCast]

private lemma sum_ula_odd_eq (M : ℕ) (Δ_T y₀ dc : ℝ) (k : ℕ) :
    (((2 * M + 1 : ℕ) : ℝ)⁻¹) *
        ∑ m : UlaIdx M, ((m.1 : ℝ) * Δ_T - y₀) *
          ((((m.1 : ℝ) * Δ_T - y₀) ^ 2 + dc ^ 2) ^ (k + 1))⁻¹ =
      ulaFiniteSumOdd M Δ_T y₀ dc (2 * k + 1) := by
  rw [ulaFiniteSumOdd_def]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hr : 0 ≤ ((m.1 : ℝ) * Δ_T - y₀) ^ 2 + dc ^ 2 := by positivity
  have hd : distSq Δ_T 0 y₀ dc 0 m.1 = ((m.1 : ℝ) * Δ_T - y₀) ^ 2 + dc ^ 2 := by
    rw [distSq_def]; ring
  rw [hd, show (2 * k + 1 + 1 : ℕ) = 2 * (k + 1) by omega,
    show -(((2 * (k + 1) : ℕ) : ℝ) / 2) = -(((k + 1 : ℕ) : ℝ)) by push_cast; ring,
    Real.rpow_neg hr, Real.rpow_natCast]

private lemma sum_ula_block_mat (M : ℕ) (D : ℝ) (r2 a00 a11 a12 a22 : UlaIdx M → ℝ)
    {b00 b11 b12 b22 : ℝ}
    (h00 : (((2 * M + 1 : ℕ) : ℝ)⁻¹) * ∑ m, a00 m / r2 m = b00)
    (h11 : (((2 * M + 1 : ℕ) : ℝ)⁻¹) * ∑ m, a11 m / r2 m = b11)
    (h12 : (((2 * M + 1 : ℕ) : ℝ)⁻¹) * ∑ m, a12 m / r2 m = b12)
    (h22 : (((2 * M + 1 : ℕ) : ℝ)⁻¹) * ∑ m, a22 m / r2 m = b22) :
    (∑ m : UlaIdx M, (((D ^ 2 / (((2 * M + 1 : ℕ) : ℝ) * r2 m) : ℝ)) : ℂ) •
      Matrix.of ![![(a00 m : ℂ), 0, 0], ![0, (a11 m : ℂ), (a12 m : ℂ)],
        ![0, (a12 m : ℂ), (a22 m : ℂ)]]) =
    ((D ^ 2 : ℝ) : ℂ) • Matrix.of ![![(b00 : ℂ), 0, 0], ![0, (b11 : ℂ), (b12 : ℂ)],
      ![0, (b12 : ℂ), (b22 : ℂ)]] := by
  ext i j
  rw [Matrix.sum_apply]
  fin_cases i <;> fin_cases j <;> dsimp
  · exact sum_ula_entry M D r2 a00 h00
  · simp
  · simp
  · simp
  · exact sum_ula_entry M D r2 a11 h11
  · exact sum_ula_entry M D r2 a12 h12
  · simp
  · exact sum_ula_entry M D r2 a12 h12
  · exact sum_ula_entry M D r2 a22 h22

private lemma normGramian_ula_eq_sum (M tPol : ℕ) (ht : tPol ≤ 3) (Δ_T D θ : ℝ) :
    normGramian 0 M tPol 3 ht (le_refl 3) Δ_T 0 (D * Real.sin θ) (D * Real.cos θ) =
      ∑ m : UlaIdx M,
        (((D ^ 2 / (((2 * M + 1 : ℕ) : ℝ) *
          (((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2)) : ℝ)) : ℂ) •
          (polSubmatrix ht (le_refl 3)
            (perpProj ![0, (m.1 : ℝ) * Δ_T - D * Real.sin θ, -(D * Real.cos θ)]) *
            (polSubmatrix ht (le_refl 3)
              (perpProj ![0, (m.1 : ℝ) * Δ_T - D * Real.sin θ, -(D * Real.cos θ)]))ᴴ) := by
  have hDsq : (0 : ℝ) ^ 2 + (D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 = D ^ 2 := by
    calc (0 : ℝ) ^ 2 + (D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2
        = D ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = D ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hN : (((2 * 0 + 1 : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ)) = ((2 * M + 1 : ℕ) : ℝ) := by
    norm_num
  have hk0 : ∀ k : UlaIdx 0, k = ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ := by
    rintro ⟨k, hk⟩; rw [Finset.mem_Icc] at hk; ext; dsimp; omega
  rw [normGramian_def]; dsimp only
  rw [hDsq, hN, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨0, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ : UlaIdx 0)
    (fun k _ hk ↦ False.elim (hk (hk0 k)))
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [distSq_ula_eq, propVec_ula_eq]

/-- Finite ULA `3 × 3` normalized Gramian identity (`sec:proofsPropsULA`, L2424–2436). -/
theorem normGramian_ula_three_three (M : ℕ) (Δ_T : ℝ) {D θ : ℝ}
    (hD : 0 < D) (hcos : 0 < Real.cos θ) :
    normGramian 0 M 3 3 (le_refl 3) (le_refl 3) Δ_T 0 (D * Real.sin θ) (D * Real.cos θ) =
      let dc := D * Real.cos θ
      let p2 := ulaFiniteSumEven M Δ_T (D * Real.sin θ) (D * Real.cos θ) 2
      let p3 := ulaFiniteSumOdd M Δ_T (D * Real.sin θ) (D * Real.cos θ) 3
      let p4 := ulaFiniteSumEven M Δ_T (D * Real.sin θ) (D * Real.cos θ) 4
      ((D ^ 2 : ℝ) : ℂ) • Matrix.of
        ![![(p2 : ℂ), 0, 0],
          ![0, ((dc ^ 2 * p4 : ℝ) : ℂ), ((dc * p3 : ℝ) : ℂ)],
          ![0, ((dc * p3 : ℝ) : ℂ), ((p2 - dc ^ 2 * p4 : ℝ) : ℂ)]] := by
  have hdc : 0 < D * Real.cos θ := mul_pos hD hcos
  rw [normGramian_ula_eq_sum]
  have hP : ∀ m : UlaIdx M,
      polSubmatrix (le_refl 3) (le_refl 3)
        (perpProj ![0, (m.1 : ℝ) * Δ_T - D * Real.sin θ, -(D * Real.cos θ)]) *
      (polSubmatrix (le_refl 3) (le_refl 3)
        (perpProj ![0, (m.1 : ℝ) * Δ_T - D * Real.sin θ, -(D * Real.cos θ)]))ᴴ =
      Matrix.of ![![(1 : ℂ), 0, 0],
        ![0, (((D * Real.cos θ) ^ 2 /
          (((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) : ℝ) : ℂ),
          ((((m.1 : ℝ) * Δ_T - D * Real.sin θ) * (D * Real.cos θ) /
            (((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) : ℝ) : ℂ)],
        ![0, ((((m.1 : ℝ) * Δ_T - D * Real.sin θ) * (D * Real.cos θ) /
            (((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) : ℝ) : ℂ),
          ((1 - (D * Real.cos θ) ^ 2 /
            (((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) : ℝ) : ℂ)]] :=
    fun m ↦ ulaElem_perpProj3_mul_self _ (D * Real.cos θ) (by positivity)
  simp_rw [hP]
  refine sum_ula_block_mat M D _ _ _ _ _ ?_ ?_ ?_ ?_
  · rw [← sum_ula_even_eq M Δ_T (D * Real.sin θ) (D * Real.cos θ) 1]
    simp only [pow_one, one_div]
  · rw [← sum_ula_even_eq M Δ_T (D * Real.sin θ) (D * Real.cos θ) 2,
      mul_left_comm ((D * Real.cos θ) ^ 2) (↑(2 * M + 1) : ℝ)⁻¹,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hne : ((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by
      positivity
    field_simp [hne]
  · rw [← sum_ula_odd_eq M Δ_T (D * Real.sin θ) (D * Real.cos θ) 1,
      mul_left_comm (D * Real.cos θ) (↑(2 * M + 1) : ℝ)⁻¹,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hne : ((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by
      positivity
    field_simp [hne]
  · rw [← sum_ula_even_eq M Δ_T (D * Real.sin θ) (D * Real.cos θ) 1,
      ← sum_ula_even_eq M Δ_T (D * Real.sin θ) (D * Real.cos θ) 2,
      mul_left_comm ((D * Real.cos θ) ^ 2) (↑(2 * M + 1) : ℝ)⁻¹,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hne : ((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by
      positivity
    field_simp [hne]

/-- Finite ULA `2 × 3` normalized Gramian identity (`sec:proofsPropsULA`, L2424–2436). -/
theorem normGramian_ula_two_three (M : ℕ) (Δ_T : ℝ) {D θ : ℝ}
    (hD : 0 < D) (hcos : 0 < Real.cos θ) :
    normGramian 0 M 2 3 (by omega) (le_refl 3) Δ_T 0 (D * Real.sin θ) (D * Real.cos θ) =
      let dc := D * Real.cos θ
      let p2 := ulaFiniteSumEven M Δ_T (D * Real.sin θ) (D * Real.cos θ) 2
      let p4 := ulaFiniteSumEven M Δ_T (D * Real.sin θ) (D * Real.cos θ) 4
      let p5 := ulaFiniteSumOdd M Δ_T (D * Real.sin θ) (D * Real.cos θ) 5
      let p6 := ulaFiniteSumEven M Δ_T (D * Real.sin θ) (D * Real.cos θ) 6
      ((D ^ 2 : ℝ) : ℂ) • Matrix.of
        ![![(p2 : ℂ), 0, 0],
          ![0, ((dc ^ 4 * p6 : ℝ) : ℂ), ((dc ^ 3 * p5 : ℝ) : ℂ)],
          ![0, ((dc ^ 3 * p5 : ℝ) : ℂ), ((dc ^ 2 * p4 - dc ^ 4 * p6 : ℝ) : ℂ)]] := by
  have hdc : 0 < D * Real.cos θ := mul_pos hD hcos
  rw [normGramian_ula_eq_sum]
  have hP : ∀ m : UlaIdx M,
      polSubmatrix (by omega : 2 ≤ 3) (le_refl 3)
        (perpProj ![0, (m.1 : ℝ) * Δ_T - D * Real.sin θ, -(D * Real.cos θ)]) *
      (polSubmatrix (by omega : 2 ≤ 3) (le_refl 3)
        (perpProj ![0, (m.1 : ℝ) * Δ_T - D * Real.sin θ, -(D * Real.cos θ)]))ᴴ =
      Matrix.of ![![(1 : ℂ), 0, 0],
        ![0, (((D * Real.cos θ) ^ 4 /
          (((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) ^ 2 : ℝ) : ℂ),
          ((((m.1 : ℝ) * Δ_T - D * Real.sin θ) * (D * Real.cos θ) ^ 3 /
            (((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) ^ 2 : ℝ) : ℂ)],
        ![0, ((((m.1 : ℝ) * Δ_T - D * Real.sin θ) * (D * Real.cos θ) ^ 3 /
            (((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) ^ 2 : ℝ) : ℂ),
          (((D * Real.cos θ) ^ 2 /
            (((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) -
            (D * Real.cos θ) ^ 4 /
            (((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) ^ 2 : ℝ) : ℂ)]] :=
    fun m ↦ ulaElem_perpProj2_mul_self _ (D * Real.cos θ) (by positivity)
  simp_rw [hP]
  refine sum_ula_block_mat M D _ _ _ _ _ ?_ ?_ ?_ ?_
  · rw [← sum_ula_even_eq M Δ_T (D * Real.sin θ) (D * Real.cos θ) 1]
    simp only [pow_one, one_div]
  · rw [← sum_ula_even_eq M Δ_T (D * Real.sin θ) (D * Real.cos θ) 3,
      mul_left_comm ((D * Real.cos θ) ^ 4) (↑(2 * M + 1) : ℝ)⁻¹,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hne : ((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by
      positivity
    field_simp [hne]
  · rw [← sum_ula_odd_eq M Δ_T (D * Real.sin θ) (D * Real.cos θ) 2,
      mul_left_comm ((D * Real.cos θ) ^ 3) (↑(2 * M + 1) : ℝ)⁻¹,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hne : ((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by
      positivity
    field_simp [hne]
  · rw [← sum_ula_even_eq M Δ_T (D * Real.sin θ) (D * Real.cos θ) 2,
      ← sum_ula_even_eq M Δ_T (D * Real.sin θ) (D * Real.cos θ) 3,
      mul_left_comm ((D * Real.cos θ) ^ 2) (↑(2 * M + 1) : ℝ)⁻¹,
      mul_left_comm ((D * Real.cos θ) ^ 4) (↑(2 * M + 1) : ℝ)⁻¹,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hne : ((m.1 : ℝ) * Δ_T - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by
      positivity
    field_simp [hne]

end FiniteGramian

/-! ### 2. Appendix B Rational / Arctan Integrals (`sec:proofsPropsULA`) -/

section Integrals

private lemma hasDerivAt_prim3 (y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -(2 * (1 + y ^ 2))⁻¹) (y * ((1 + y ^ 2) ^ 2)⁻¹) y := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * (1 + y ^ 2)) (2 * (2 * y)) y := by
    simpa using ((hasDerivAt_id' y).pow 2 |>.const_add 1).const_mul 2
  convert (h1.inv (by positivity)).neg using 1; field_simp

private lemma hasDerivAt_prim4 (y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y * (1 + y ^ 2)⁻¹ + Real.arctan y) / 2)
      (((1 + y ^ 2) ^ 2)⁻¹) y := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_id' y).pow 2 |>.const_add 1
  have hq : HasDerivAt (fun y : ℝ ↦ y * (1 + y ^ 2)⁻¹)
      (1 * (1 + y ^ 2)⁻¹ + y * (-(2 * y) / (1 + y ^ 2) ^ 2)) y :=
    (hasDerivAt_id' y).mul (h1.inv (by positivity))
  convert (hq.add (Real.hasDerivAt_arctan y)).div_const 2 using 1; field_simp; ring

private lemma hasDerivAt_prim5 (y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -(4 * (1 + y ^ 2) ^ 2)⁻¹) (y * ((1 + y ^ 2) ^ 3)⁻¹) y := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_id' y).pow 2 |>.const_add 1
  have h2 : HasDerivAt (fun y : ℝ ↦ 4 * (1 + y ^ 2) ^ 2)
      (4 * (2 * (1 + y ^ 2) ^ 1 * (2 * y))) y := (h1.pow 2).const_mul 4
  convert (h2.inv (by positivity)).neg using 1; field_simp; ring

private lemma hasDerivAt_prim6 (y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y * (4 * (1 + y ^ 2) ^ 2)⁻¹ +
        3 / 4 * ((y * (1 + y ^ 2)⁻¹ + Real.arctan y) / 2))
      (((1 + y ^ 2) ^ 3)⁻¹) y := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_id' y).pow 2 |>.const_add 1
  have h2 : HasDerivAt (fun y : ℝ ↦ 4 * (1 + y ^ 2) ^ 2)
      (4 * (2 * (1 + y ^ 2) ^ 1 * (2 * y))) y := (h1.pow 2).const_mul 4
  have hq : HasDerivAt (fun y : ℝ ↦ y * (4 * (1 + y ^ 2) ^ 2)⁻¹)
      (1 * (4 * (1 + y ^ 2) ^ 2)⁻¹ +
        y * (-(4 * (2 * (1 + y ^ 2) ^ 1 * (2 * y))) / (4 * (1 + y ^ 2) ^ 2) ^ 2)) y :=
    (hasDerivAt_id' y).mul (h2.inv (by positivity))
  convert hq.add ((hasDerivAt_prim4 y).const_mul (3 / 4)) using 1; field_simp; ring

private lemma integral_ula_subst {D L θ : ℝ} (hD : 0 < D) (hcos : 0 < Real.cos θ)
    {F f : ℝ → ℝ} (hF : ∀ y, HasDerivAt F (f y) y) (hf : Continuous f) :
    ∫ x in (-L)..L, f ((x - D * Real.sin θ) / (D * Real.cos θ)) =
      (D * Real.cos θ) * (F ((L / D - Real.sin θ) / Real.cos θ) -
        F (-((L / D + Real.sin θ) / Real.cos θ))) := by
  set y₀ := D * Real.sin θ; set a := D * Real.cos θ
  have ha : 0 < a := mul_pos hD hcos
  have hcont : Continuous (fun x : ℝ ↦ f ((x - y₀) / a)) :=
    hf.comp ((continuous_id.sub continuous_const).div_const a)
  have hderiv : ∀ x ∈ Set.uIcc (-L) L,
      HasDerivAt (fun x : ℝ ↦ a * F ((x - y₀) / a)) (f ((x - y₀) / a)) x := by
    intro x _
    have hlin : HasDerivAt (fun x : ℝ ↦ (x - y₀) / a) a⁻¹ x := by
      simpa using ((hasDerivAt_id' x).sub_const y₀).div_const a
    have hcomp : HasDerivAt (fun x : ℝ ↦ F ((x - y₀) / a)) (f ((x - y₀) / a) * a⁻¹) x :=
      (hF ((x - y₀) / a)).comp x hlin
    convert hcomp.const_mul a using 1; field_simp [ha.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (-L) L)
  have hyP : (L - y₀) / a = (L / D - Real.sin θ) / Real.cos θ := by
    simp only [y₀, a]; field_simp [hD.ne', hcos.ne']
  have hyM : (-L - y₀) / a = -((L / D + Real.sin θ) / Real.cos θ) := by
    simp only [y₀, a]; field_simp [hD.ne', hcos.ne']; ring
  rw [hftc, mul_sub, hyP, hyM]

private lemma one_add_yPlus_sq_sos {D : ℝ} (hD : D ≠ 0) (L : ℝ) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) :
    1 + ((L / D - Real.sin θ) / Real.cos θ) ^ 2 =
      ((L - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) / (D * Real.cos θ) ^ 2 := by
  field_simp
  rw [eq_sub_iff_add_eq'.mpr (Real.sin_sq_add_cos_sq θ)]
  ring

private lemma one_add_yMinus_sq_sos {D : ℝ} (hD : D ≠ 0) (L : ℝ) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) :
    1 + ((L / D + Real.sin θ) / Real.cos θ) ^ 2 =
      ((L + D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) / (D * Real.cos θ) ^ 2 := by
  field_simp
  rw [eq_sub_iff_add_eq'.mpr (Real.sin_sq_add_cos_sq θ)]
  ring

private lemma ula_denom_sos {D : ℝ} (hD : D ≠ 0) (L θ : ℝ) :
    (1 + (L / D) ^ 2) ^ 2 - (2 * (L / D) * Real.sin θ) ^ 2 =
      ((L - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) *
        ((L + D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) / D ^ 4 := by
  field_simp
  rw [eq_sub_iff_add_eq'.mpr (Real.sin_sq_add_cos_sq θ)]
  ring

/-- Closed-form interval integral for `ψ₂` (`sec:proofsPropsULA`, L2439–2445). -/
theorem integral_ulaPsi2 {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ) :
    (2 * L)⁻¹ * ∫ x in (-L)..L, ((x - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2)⁻¹ =
      ulaPsi2 D L θ := by
  set a := D * Real.cos θ
  have ha : 0 < a := mul_pos hD hcos
  have hint : ∫ x in (-L)..L, ((x - D * Real.sin θ) ^ 2 + a ^ 2)⁻¹ =
      a⁻¹ ^ 2 * ∫ x in (-L)..L, 1 / (1 + ((x - D * Real.sin θ) / a) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_; field_simp [ha.ne']; ring
  have hcont : Continuous (fun y : ℝ ↦ 1 / (1 + y ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun _ ↦ by positivity
  rw [hint, integral_ula_subst hD hcos Real.hasDerivAt_arctan hcont, ulaPsi2_def]
  dsimp only [a]
  rw [Real.arctan_neg, sub_neg_eq_add]
  field_simp [hD.ne', hL.ne', hcos.ne']

/-- Closed-form interval integral for `ψ₃` (`sec:proofsPropsULA`, L2467–2471). -/
theorem integral_ulaPsi3 {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ) :
    (2 * L)⁻¹ * ∫ x in (-L)..L,
        (x - D * Real.sin θ) * ((x - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) ^ (-2 : ℝ) =
      ulaPsi3 D L θ := by
  set a := D * Real.cos θ
  have ha : 0 < a := mul_pos hD hcos
  have hint : ∫ x in (-L)..L, (x - D * Real.sin θ) * ((x - D * Real.sin θ) ^ 2 + a ^ 2) ^ (-2 : ℝ) =
      a⁻¹ ^ 3 * ∫ x in (-L)..L,
        ((x - D * Real.sin θ) / a) * ((1 + ((x - D * Real.sin θ) / a) ^ 2) ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_two]; field_simp [ha.ne']; ring
  have hcont : Continuous (fun y : ℝ ↦ y * ((1 + y ^ 2) ^ 2)⁻¹) :=
    continuous_id.mul (Continuous.inv₀ (by fun_prop) fun y : ℝ ↦ by dsimp; positivity)
  rw [hint, integral_ula_subst hD hcos hasDerivAt_prim3 hcont, ulaPsi3_def]
  dsimp only [a]
  rw [neg_sq, one_add_yPlus_sq_sos hD.ne' L hcos.ne', one_add_yMinus_sq_sos hD.ne' L hcos.ne',
    ula_denom_sos hD.ne' L θ]
  have hd1 : (L - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by positivity
  have hd2 : (L + D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by positivity
  field_simp [hD.ne', hL.ne', hcos.ne', hd1, hd2]; ring

/-- Closed-form interval integral for `ψ₄` (`sec:proofsPropsULA`, L2467–2471). -/
theorem integral_ulaPsi4 {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ) :
    (2 * L)⁻¹ * ∫ x in (-L)..L,
        ((x - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) ^ (-2 : ℝ) =
      ulaPsi4 D L θ := by
  set a := D * Real.cos θ
  have ha : 0 < a := mul_pos hD hcos
  have hint : ∫ x in (-L)..L, ((x - D * Real.sin θ) ^ 2 + a ^ 2) ^ (-2 : ℝ) =
      a⁻¹ ^ 4 * ∫ x in (-L)..L, ((1 + ((x - D * Real.sin θ) / a) ^ 2) ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_two]; field_simp [ha.ne']; ring
  have hcont : Continuous (fun y : ℝ ↦ ((1 + y ^ 2) ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun y : ℝ ↦ by dsimp; positivity
  rw [hint, integral_ula_subst hD hcos hasDerivAt_prim4 hcont, ulaPsi4_def, ulaPsi2_def]
  dsimp only [a]
  rw [neg_sq, Real.arctan_neg, one_add_yPlus_sq_sos hD.ne' L hcos.ne',
    one_add_yMinus_sq_sos hD.ne' L hcos.ne', ula_denom_sos hD.ne' L θ]
  have hd1 : (L - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by positivity
  have hd2 : (L + D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by positivity
  field_simp [hD.ne', hL.ne', hcos.ne', hd1, hd2]
  rw [eq_sub_iff_add_eq'.mpr (Real.sin_sq_add_cos_sq θ)]; ring

/-- Closed-form interval integral for `ψ₅` (`sec:proofsPropsULA`, L2500–2514). -/
theorem integral_ulaPsi5 {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ) :
    (2 * L)⁻¹ * ∫ x in (-L)..L,
        (x - D * Real.sin θ) * ((x - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) ^ (-3 : ℝ) =
      ulaPsi5 D L θ := by
  set a := D * Real.cos θ
  have ha : 0 < a := mul_pos hD hcos
  have hint : ∫ x in (-L)..L, (x - D * Real.sin θ) * ((x - D * Real.sin θ) ^ 2 + a ^ 2) ^ (-3 : ℝ) =
      a⁻¹ ^ 5 * ∫ x in (-L)..L,
        ((x - D * Real.sin θ) / a) * ((1 + ((x - D * Real.sin θ) / a) ^ 2) ^ 3)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    field_simp [ha.ne']; ring
  have hcont : Continuous (fun y : ℝ ↦ y * ((1 + y ^ 2) ^ 3)⁻¹) :=
    continuous_id.mul (Continuous.inv₀ (by fun_prop) fun y : ℝ ↦ by dsimp; positivity)
  rw [hint, integral_ula_subst hD hcos hasDerivAt_prim5 hcont, ulaPsi5_def]
  dsimp only [a]
  rw [neg_sq, one_add_yPlus_sq_sos hD.ne' L hcos.ne', one_add_yMinus_sq_sos hD.ne' L hcos.ne',
    ula_denom_sos hD.ne' L θ]
  have hd1 : (L - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by positivity
  have hd2 : (L + D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by positivity
  field_simp [hD.ne', hL.ne', hcos.ne', hd1, hd2]
  rw [eq_sub_iff_add_eq'.mpr (Real.sin_sq_add_cos_sq θ)]; ring

/-- Closed-form interval integral for `ψ₆` (`sec:proofsPropsULA`, L2515–2529). -/
theorem integral_ulaPsi6 {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ) :
    (2 * L)⁻¹ * ∫ x in (-L)..L,
        ((x - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) ^ (-3 : ℝ) =
      ulaPsi6 D L θ := by
  set a := D * Real.cos θ
  have ha : 0 < a := mul_pos hD hcos
  have hint : ∫ x in (-L)..L, ((x - D * Real.sin θ) ^ 2 + a ^ 2) ^ (-3 : ℝ) =
      a⁻¹ ^ 6 * ∫ x in (-L)..L, ((1 + ((x - D * Real.sin θ) / a) ^ 2) ^ 3)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    field_simp [ha.ne']; ring
  have hcont : Continuous (fun y : ℝ ↦ ((1 + y ^ 2) ^ 3)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun y : ℝ ↦ by dsimp; positivity
  rw [hint, integral_ula_subst hD hcos hasDerivAt_prim6 hcont, ulaPsi6_def, ulaPsi2_def]
  dsimp only [a]
  rw [neg_sq, Real.arctan_neg, one_add_yPlus_sq_sos hD.ne' L hcos.ne',
    one_add_yMinus_sq_sos hD.ne' L hcos.ne', ula_denom_sos hD.ne' L θ]
  have hd1 : (L - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by positivity
  have hd2 : (L + D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by positivity
  have h2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 :=
    eq_sub_iff_add_eq'.mpr (Real.sin_sq_add_cos_sq θ)
  have h3 : Real.cos θ ^ 3 = Real.cos θ * (1 - Real.sin θ ^ 2) := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, h2]
  field_simp [hD.ne', hL.ne', hcos.ne', hd1, hd2]
  rw [h3, h2]; ring

end Integrals

/-! ### 3. Convergence of Finite ULA Sums `s_M^{(k)} → ψ_k` (`k = 2..6`) -/

section SumConvergence

private lemma tendsto_ulaFiniteSumEven_of_integral {α : Type*} {l : Filter α}
    {M : α → ℕ} {Δ : α → ℝ} {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) (k : ℕ) {target : ℝ}
    (hint : (2 * L)⁻¹ * ∫ x in (-L)..L,
      ((x - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) ^ (-(k : ℝ)) = target) :
    Tendsto (fun a ↦ ulaFiniteSumEven (M a) (Δ a) (D * Real.sin θ) (D * Real.cos θ) (2 * k))
      l (𝓝 target) := by
  have hdc : 0 < D * Real.cos θ := mul_pos hD hcos
  have hr2 : ∀ x : ℝ, (x - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by
    intro x; positivity
  have hcont : Continuous (fun x : ℝ ↦
      ((x - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) ^ (-(k : ℝ))) :=
    ((continuous_id.sub continuous_const).pow 2 |>.add continuous_const).rpow_const
      fun x ↦ Or.inl (hr2 x)
  have havg := tendsto_ulaAverage_of_continuous hL hM hΔ hML hcont
  rw [hint] at havg
  refine havg.congr fun a ↦ ?_
  rw [ulaFiniteSumEven_def]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [distSq_ula_eq, show -(((2 * k : ℕ) : ℝ) / 2) = -(k : ℝ) by push_cast; ring]

private lemma tendsto_ulaFiniteSumOdd_of_integral {α : Type*} {l : Filter α}
    {M : α → ℕ} {Δ : α → ℝ} {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) (k : ℕ) {target : ℝ}
    (hint : (2 * L)⁻¹ * ∫ x in (-L)..L, (x - D * Real.sin θ) *
      ((x - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) ^ (-((k + 1 : ℕ) : ℝ)) = target) :
    Tendsto (fun a ↦
      ulaFiniteSumOdd (M a) (Δ a) (D * Real.sin θ) (D * Real.cos θ) (2 * k + 1))
      l (𝓝 target) := by
  have hdc : 0 < D * Real.cos θ := mul_pos hD hcos
  have hr2 : ∀ x : ℝ, (x - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 ≠ 0 := by
    intro x; positivity
  have hcont : Continuous (fun x : ℝ ↦ (x - D * Real.sin θ) *
      ((x - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2) ^ (-((k + 1 : ℕ) : ℝ))) :=
    (continuous_id.sub continuous_const).mul
      (((continuous_id.sub continuous_const).pow 2 |>.add continuous_const).rpow_const
        fun x ↦ Or.inl (hr2 x))
  have havg := tendsto_ulaAverage_of_continuous hL hM hΔ hML hcont
  rw [hint] at havg
  refine havg.congr fun a ↦ ?_
  rw [ulaFiniteSumOdd_def]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [distSq_ula_eq, show -(((2 * k + 1 + 1 : ℕ) : ℝ) / 2) = -((k + 1 : ℕ) : ℝ) by
    push_cast; ring]

/-- Convergence `s_M^(2) → ψ₂` as `M → ∞`, `Δ_T → 0`, `M Δ_T → L`. -/
theorem tendsto_ulaFiniteSumEven_2 {α : Type*} {l : Filter α} {M : α → ℕ} {Δ : α → ℝ}
    {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) :
    Tendsto (fun a ↦ ulaFiniteSumEven (M a) (Δ a) (D * Real.sin θ) (D * Real.cos θ) 2) l
      (𝓝 (ulaPsi2 D L θ)) := by
  refine tendsto_ulaFiniteSumEven_of_integral hD hL hcos hM hΔ hML 1 ?_
  simp_rw [Nat.cast_one, Real.rpow_neg_one]
  exact integral_ulaPsi2 hD hL hcos

/-- Convergence `s_M^(3) → ψ₃` as `M → ∞`, `Δ_T → 0`, `M Δ_T → L`. -/
theorem tendsto_ulaFiniteSumOdd_3 {α : Type*} {l : Filter α} {M : α → ℕ} {Δ : α → ℝ}
    {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) :
    Tendsto (fun a ↦ ulaFiniteSumOdd (M a) (Δ a) (D * Real.sin θ) (D * Real.cos θ) 3) l
      (𝓝 (ulaPsi3 D L θ)) := by
  refine tendsto_ulaFiniteSumOdd_of_integral hD hL hcos hM hΔ hML 1 ?_
  rw [show -((1 + 1 : ℕ) : ℝ) = (-2 : ℝ) by norm_num]
  exact integral_ulaPsi3 hD hL hcos

/-- Convergence `s_M^(4) → ψ₄` as `M → ∞`, `Δ_T → 0`, `M Δ_T → L`. -/
theorem tendsto_ulaFiniteSumEven_4 {α : Type*} {l : Filter α} {M : α → ℕ} {Δ : α → ℝ}
    {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) :
    Tendsto (fun a ↦ ulaFiniteSumEven (M a) (Δ a) (D * Real.sin θ) (D * Real.cos θ) 4) l
      (𝓝 (ulaPsi4 D L θ)) := by
  refine tendsto_ulaFiniteSumEven_of_integral hD hL hcos hM hΔ hML 2 ?_
  rw [show -((2 : ℕ) : ℝ) = (-2 : ℝ) by norm_num]
  exact integral_ulaPsi4 hD hL hcos

/-- Convergence `s_M^(5) → ψ₅` as `M → ∞`, `Δ_T → 0`, `M Δ_T → L`. -/
theorem tendsto_ulaFiniteSumOdd_5 {α : Type*} {l : Filter α} {M : α → ℕ} {Δ : α → ℝ}
    {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) :
    Tendsto (fun a ↦ ulaFiniteSumOdd (M a) (Δ a) (D * Real.sin θ) (D * Real.cos θ) 5) l
      (𝓝 (ulaPsi5 D L θ)) := by
  refine tendsto_ulaFiniteSumOdd_of_integral hD hL hcos hM hΔ hML 2 ?_
  rw [show -((2 + 1 : ℕ) : ℝ) = (-3 : ℝ) by norm_num]
  exact integral_ulaPsi5 hD hL hcos

/-- Convergence `s_M^(6) → ψ₆` as `M → ∞`, `Δ_T → 0`, `M Δ_T → L`. -/
theorem tendsto_ulaFiniteSumEven_6 {α : Type*} {l : Filter α} {M : α → ℕ} {Δ : α → ℝ}
    {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) :
    Tendsto (fun a ↦ ulaFiniteSumEven (M a) (Δ a) (D * Real.sin θ) (D * Real.cos θ) 6) l
      (𝓝 (ulaPsi6 D L θ)) := by
  refine tendsto_ulaFiniteSumEven_of_integral hD hL hcos hM hΔ hML 3 ?_
  rw [show -((3 : ℕ) : ℝ) = (-3 : ℝ) by norm_num]
  exact integral_ulaPsi6 hD hL hcos

end SumConvergence

/-! ### 4. Propositions 1 and 2: Asymptotic ULA Gramians (`prop:ULA3x3`, `prop:ULA2x3`) -/

section GramianConvergence

private lemma tendsto_ula_block_mat {α : Type*} {l : Filter α} (D : ℝ)
    {a00 a11 a12 a22 : α → ℝ} {b00 b11 b12 b22 : ℝ}
    (h00 : Tendsto a00 l (𝓝 b00)) (h11 : Tendsto a11 l (𝓝 b11))
    (h12 : Tendsto a12 l (𝓝 b12)) (h22 : Tendsto a22 l (𝓝 b22)) :
    Tendsto (fun a ↦ ((D ^ 2 : ℝ) : ℂ) • Matrix.of
      ![![(a00 a : ℂ), 0, 0], ![0, (a11 a : ℂ), (a12 a : ℂ)],
        ![0, (a12 a : ℂ), (a22 a : ℂ)]]) l
      (𝓝 (((D ^ 2 : ℝ) : ℂ) • Matrix.of
        ![![(b00 : ℂ), 0, 0], ![0, (b11 : ℂ), (b12 : ℂ)],
          ![0, (b12 : ℂ), (b22 : ℂ)]])) := by
  refine tendsto_matrix_of_entrywise fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp
  · exact tendsto_const_nhds.mul (tendsto_complex_of_real h00)
  · simp [tendsto_const_nhds]
  · simp [tendsto_const_nhds]
  · simp [tendsto_const_nhds]
  · exact tendsto_const_nhds.mul (tendsto_complex_of_real h11)
  · exact tendsto_const_nhds.mul (tendsto_complex_of_real h12)
  · simp [tendsto_const_nhds]
  · exact tendsto_const_nhds.mul (tendsto_complex_of_real h12)
  · exact tendsto_const_nhds.mul (tendsto_complex_of_real h22)

private lemma tendsto_polSubmatrix_normGramian {α : Type*} {l : Filter α}
    {M : α → ℕ} {Δ : α → ℝ} (tPol rPol : ℕ) (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    {D θ : ℝ} {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hW : Tendsto (fun a ↦ normGramian 0 (M a) tPol 3 ht (le_refl 3) (Δ a) 0
      (D * Real.sin θ) (D * Real.cos θ)) l (𝓝 W)) :
    Tendsto (fun a ↦ normGramian 0 (M a) tPol rPol ht hr (Δ a) 0
        (D * Real.sin θ) (D * Real.cos θ)) l (𝓝 (polSubmatrix hr hr W)) := by
  refine tendsto_matrix_of_entrywise fun i j ↦ ?_
  simp_rw [normGramian_eq_polSubmatrix 0 _ tPol rPol ht hr, polSubmatrix_apply]
  exact (continuous_apply (Fin.castLE hr j)).continuousAt.tendsto.comp
    ((continuous_apply (Fin.castLE hr i)).continuousAt.tendsto.comp hW)

/-- Proposition 1 (`prop:ULA3x3`): convergence of `W^{3×3}` to `\overline{W}^{3×3}`. -/
theorem tendsto_normGramian_ulaAsymGram3x3 {α : Type*} {l : Filter α} {M : α → ℕ}
    {Δ : α → ℝ} {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) :
    Tendsto (fun a ↦ normGramian 0 (M a) 3 3 (le_refl 3) (le_refl 3) (Δ a) 0
        (D * Real.sin θ) (D * Real.cos θ)) l (𝓝 (ulaAsymGram3x3 D L θ)) := by
  have hp2 := tendsto_ulaFiniteSumEven_2 hD hL hcos hM hΔ hML
  have hp3 := tendsto_ulaFiniteSumOdd_3 hD hL hcos hM hΔ hML
  have hp4 := tendsto_ulaFiniteSumEven_4 hD hL hcos hM hΔ hML
  simp_rw [normGramian_ula_three_three _ _ hD hcos]
  rw [ulaAsymGram3x3_def]
  exact tendsto_ula_block_mat D hp2 (tendsto_const_nhds.mul hp4)
    (tendsto_const_nhds.mul hp3) (hp2.sub (tendsto_const_nhds.mul hp4))

/-- Proposition 1 (`prop:ULA3x3`) for `rPol ≤ 3` receive polarizations (`polSubmatrix`). -/
theorem tendsto_polSubmatrix_normGramian_ulaAsymGram3x3 {α : Type*} {l : Filter α}
    {M : α → ℕ} {Δ : α → ℝ} (rPol : ℕ) (hr : rPol ≤ 3) {D L θ : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) :
    Tendsto (fun a ↦ normGramian 0 (M a) 3 rPol (le_refl 3) hr (Δ a) 0
        (D * Real.sin θ) (D * Real.cos θ)) l
      (𝓝 (polSubmatrix hr hr (ulaAsymGram3x3 D L θ))) :=
  tendsto_polSubmatrix_normGramian 3 rPol (le_refl 3) hr
    (tendsto_normGramian_ulaAsymGram3x3 hD hL hcos hM hΔ hML)

/-- Proposition 2 (`prop:ULA2x3`): convergence of `W^{2×3}` to `\overline{W}^{2×3}`. -/
theorem tendsto_normGramian_ulaAsymGram2x3 {α : Type*} {l : Filter α} {M : α → ℕ}
    {Δ : α → ℝ} {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) :
    Tendsto (fun a ↦ normGramian 0 (M a) 2 3 (by omega) (le_refl 3) (Δ a) 0
        (D * Real.sin θ) (D * Real.cos θ)) l (𝓝 (ulaAsymGram2x3 D L θ)) := by
  have hp2 := tendsto_ulaFiniteSumEven_2 hD hL hcos hM hΔ hML
  have hp4 := tendsto_ulaFiniteSumEven_4 hD hL hcos hM hΔ hML
  have hp5 := tendsto_ulaFiniteSumOdd_5 hD hL hcos hM hΔ hML
  have hp6 := tendsto_ulaFiniteSumEven_6 hD hL hcos hM hΔ hML
  simp_rw [normGramian_ula_two_three _ _ hD hcos]
  rw [ulaAsymGram2x3_def]
  exact tendsto_ula_block_mat D hp2 (tendsto_const_nhds.mul hp6)
    (tendsto_const_nhds.mul hp5) ((tendsto_const_nhds.mul hp4).sub (tendsto_const_nhds.mul hp6))

/-- Proposition 2 (`prop:ULA2x3`) for `rPol ≤ 3` receive polarizations (`polSubmatrix`). -/
theorem tendsto_polSubmatrix_normGramian_ulaAsymGram2x3 {α : Type*} {l : Filter α}
    {M : α → ℕ} {Δ : α → ℝ} (rPol : ℕ) (hr : rPol ≤ 3) {D L θ : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) :
    Tendsto (fun a ↦ normGramian 0 (M a) 2 rPol (by omega) hr (Δ a) 0
        (D * Real.sin θ) (D * Real.cos θ)) l
      (𝓝 (polSubmatrix hr hr (ulaAsymGram2x3 D L θ))) :=
  tendsto_polSubmatrix_normGramian 2 rPol (by omega) hr
    (tendsto_normGramian_ulaAsymGram2x3 hD hL hcos hM hΔ hML)

end GramianConvergence

/-! ### 5. Hermitian, Positive Definiteness, Spectral/Rate Convergence, High SNR & Scaling -/

section SpectralAndScaling

/-- Upper-left `rPol × rPol` corner of a `3 × 3` Hermitian matrix is Hermitian. -/
theorem polSubmatrix_isHermitian {rPol : ℕ} (hr : rPol ≤ 3)
    {W : Matrix (Fin 3) (Fin 3) ℂ} (hW : W.IsHermitian) :
    (polSubmatrix hr hr W).IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply, polSubmatrix_apply] using
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M (Fin.castLE hr i) (Fin.castLE hr j)) hW

private lemma ula_block_mat_isHermitian (D a00 a11 a12 a22 : ℝ) :
    (((D ^ 2 : ℝ) : ℂ) • Matrix.of
      ![![(a00 : ℂ), 0, 0], ![0, (a11 : ℂ), (a12 : ℂ)],
        ![0, (a12 : ℂ), (a22 : ℂ)]]).IsHermitian := by
  ext i j
  dsimp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `\overline{W}^{3×3}` is Hermitian for all `(D, L, θ)`. -/
theorem ulaAsymGram3x3_isHermitian (D L θ : ℝ) : (ulaAsymGram3x3 D L θ).IsHermitian :=
  ulaAsymGram3x3_def D L θ ▸ ula_block_mat_isHermitian D _ _ _ _

/-- `\overline{W}^{2×3}` is Hermitian for all `(D, L, θ)`. -/
theorem ulaAsymGram2x3_isHermitian (D L θ : ℝ) : (ulaAsymGram2x3 D L θ).IsHermitian :=
  ulaAsymGram2x3_def D L θ ▸ ula_block_mat_isHermitian D _ _ _ _

private lemma normSq_linear_combo_re (a u : ℝ) (z₁ z₂ : ℂ) :
    ‖(a : ℂ) * z₁ + (u : ℂ) * z₂‖ ^ 2 =
      a ^ 2 * ‖z₁‖ ^ 2 + 2 * a * u * (star z₁ * z₂).re + u ^ 2 * ‖z₂‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  have hre : ((a : ℂ) * z₁ * (starRingEnd ℂ) ((u : ℂ) * z₂)).re =
      a * u * (star z₁ * z₂).re := by
    have hconj : (starRingEnd ℂ) (z₁ * (starRingEnd ℂ) z₂) = star z₁ * z₂ := by
      simp [mul_comm]
    rw [map_mul, Complex.conj_ofReal,
      show (a : ℂ) * z₁ * ((u : ℂ) * (starRingEnd ℂ) z₂) =
        ((a * u : ℝ) : ℂ) * (z₁ * (starRingEnd ℂ) z₂) by push_cast; ring,
      Complex.re_ofReal_mul, ← Complex.conj_re (z₁ * (starRingEnd ℂ) z₂), hconj]
  rw [hre]; ring

private lemma quadForm_block_diag (D q00 q11 q12 q22 : ℝ) (v : Fin 3 → ℂ) :
    star v ⬝ᵥ (((D ^ 2 : ℝ) : ℂ) • Matrix.of
      ![![(q00 : ℂ), 0, 0],
        ![0, ((q11 : ℝ) : ℂ), ((q12 : ℝ) : ℂ)],
        ![0, ((q12 : ℝ) : ℂ), ((q22 : ℝ) : ℂ)]]).mulVec v =
      ((D ^ 2 * (q00 * ‖v 0‖ ^ 2 + q11 * ‖v 1‖ ^ 2 +
        q12 * (2 * (star (v 1) * v 2).re) + q22 * ‖v 2‖ ^ 2) : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue, Pi.star_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero]
  have hsq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h12 : star (v 1) * v 2 + star (v 2) * v 1 = ((2 * (star (v 1) * v 2).re : ℝ) : ℂ) := by
    have hconj : star (v 2) * v 1 = star (star (v 1) * v 2) := by simp [mul_comm]
    apply Complex.ext
    · rw [Complex.add_re, hconj, Complex.star_def, Complex.conj_re, Complex.ofReal_re]; ring
    · rw [Complex.add_im, hconj, Complex.star_def, Complex.conj_im, Complex.ofReal_im]; ring
  trans ((D ^ 2 : ℝ) : ℂ) * (q00 : ℂ) * (star (v 0) * v 0) +
      ((D ^ 2 : ℝ) : ℂ) * (q11 : ℂ) * (star (v 1) * v 1) +
      ((D ^ 2 : ℝ) : ℂ) * (q12 : ℂ) * (star (v 1) * v 2 + star (v 2) * v 1) +
      ((D ^ 2 : ℝ) : ℂ) * (q22 : ℂ) * (star (v 2) * v 2)
  · ring
  · rw [hsq, hsq, hsq, h12]; simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]; congr 1; ring

private lemma integral_ula_quad_rpow {y₀ a L : ℝ} (ha : 0 < a) (k c₁ c₂ c₃ : ℝ) :
    ∫ x in (-L)..L,
      (c₁ + c₂ * (x - y₀) + c₃ * (x - y₀) ^ 2) * ((x - y₀) ^ 2 + a ^ 2) ^ k =
      c₁ * (∫ x in (-L)..L, ((x - y₀) ^ 2 + a ^ 2) ^ k) +
      c₂ * (∫ x in (-L)..L, (x - y₀) * ((x - y₀) ^ 2 + a ^ 2) ^ k) +
      c₃ * ((∫ x in (-L)..L, ((x - y₀) ^ 2 + a ^ 2) ^ (k + 1)) -
        a ^ 2 * (∫ x in (-L)..L, ((x - y₀) ^ 2 + a ^ 2) ^ k)) := by
  let r2 : ℝ → ℝ := fun x ↦ (x - y₀) ^ 2 + a ^ 2
  have hr2 : ∀ x, 0 < r2 x := fun x ↦ by positivity
  have hrk : Continuous (fun x ↦ (r2 x) ^ k) :=
    ((continuous_id.sub continuous_const).pow 2 |>.add continuous_const).rpow_const
      fun x ↦ Or.inl (hr2 x).ne'
  have hrk1 : Continuous (fun x ↦ (r2 x) ^ (k + 1)) :=
    ((continuous_id.sub continuous_const).pow 2 |>.add continuous_const).rpow_const
      fun x ↦ Or.inl (hr2 x).ne'
  have hexp : ∀ x : ℝ,
      (c₁ + c₂ * (x - y₀) + c₃ * (x - y₀) ^ 2) * (r2 x) ^ k =
        c₁ * (r2 x) ^ k + c₂ * ((x - y₀) * (r2 x) ^ k) +
          c₃ * ((r2 x) ^ (k + 1) - a ^ 2 * (r2 x) ^ k) := by
    intro x
    have hsub : (x - y₀) ^ 2 * (r2 x) ^ k = (r2 x) ^ (k + 1) - a ^ 2 * (r2 x) ^ k := by
      rw [Real.rpow_add (hr2 x), Real.rpow_one]; dsimp only [r2]; ring
    calc (c₁ + c₂ * (x - y₀) + c₃ * (x - y₀) ^ 2) * (r2 x) ^ k
        = c₁ * (r2 x) ^ k + c₂ * ((x - y₀) * (r2 x) ^ k) +
            c₃ * ((x - y₀) ^ 2 * (r2 x) ^ k) := by ring
      _ = _ := by rw [hsub]
  rw [intervalIntegral.integral_congr fun x _ ↦ hexp x]
  have h1 : IntervalIntegrable (fun x ↦ c₁ * (r2 x) ^ k) volume (-L) L :=
    (continuous_const.mul hrk).intervalIntegrable (-L) L
  have h2 : IntervalIntegrable (fun x ↦ c₂ * ((x - y₀) * (r2 x) ^ k)) volume (-L) L :=
    (continuous_const.mul ((continuous_id.sub continuous_const).mul hrk)).intervalIntegrable (-L) L
  have h3 : IntervalIntegrable (fun x ↦ c₃ * ((r2 x) ^ (k + 1) - a ^ 2 * (r2 x) ^ k))
      volume (-L) L :=
    (continuous_const.mul (hrk1.sub (continuous_const.mul hrk))).intervalIntegrable (-L) L
  have h4 : (∫ x in (-L)..L, ((r2 x) ^ (k + 1) - a ^ 2 * (r2 x) ^ k)) =
      (∫ x in (-L)..L, (r2 x) ^ (k + 1)) - a ^ 2 * ∫ x in (-L)..L, (r2 x) ^ k := by
    calc (∫ x in (-L)..L, ((r2 x) ^ (k + 1) - a ^ 2 * (r2 x) ^ k))
        = (∫ x in (-L)..L, (r2 x) ^ (k + 1)) - ∫ x in (-L)..L, a ^ 2 * (r2 x) ^ k :=
          intervalIntegral.integral_sub (hrk1.intervalIntegrable (-L) L)
            ((continuous_const.mul hrk).intervalIntegrable (-L) L)
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h4]

private lemma integral_ulaQuad_pos {y₀ a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    0 < ∫ x in (-L)..L,
      (‖v 0‖ ^ 2 * ((x - y₀) ^ 2 + a ^ 2)⁻¹ +
        w x * ‖(a : ℂ) * v 1 + ((x - y₀ : ℝ) : ℂ) * v 2‖ ^ 2) := by
  let r2 : ℝ → ℝ := fun x ↦ (x - y₀) ^ 2 + a ^ 2
  have hr2_pos : ∀ x, 0 < r2 x := fun x ↦ by positivity
  let f : ℝ → ℝ := fun x ↦
    ‖v 0‖ ^ 2 * (r2 x)⁻¹ + w x * ‖(a : ℂ) * v 1 + ((x - y₀ : ℝ) : ℂ) * v 2‖ ^ 2
  have hf_cont : Continuous f :=
    (continuous_const.mul (((continuous_id.sub continuous_const).pow 2 |>.add
      continuous_const).inv₀ fun x ↦ (hr2_pos x).ne')).add
      (hw_cont.mul ((continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_id.sub continuous_const)).mul continuous_const)).norm.pow 2))
  refine intervalIntegral.integral_pos (by linarith) hf_cont.continuousOn
    (fun x _ ↦ add_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hr2_pos x).le))
      (mul_nonneg (hw_pos x).le (sq_nonneg _))) ?_
  by_cases hf0 : 0 < f 0
  · exact ⟨0, ⟨by linarith, by linarith⟩, hf0⟩
  · have hf0_eq : f 0 = 0 := le_antisymm (not_lt.mp hf0)
      (add_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hr2_pos 0).le))
        (mul_nonneg (hw_pos 0).le (sq_nonneg _)))
    have hv0 : v 0 = 0 := by
      have hle : ‖v 0‖ ^ 2 * (r2 0)⁻¹ ≤ f 0 :=
        le_add_of_nonneg_right (mul_nonneg (hw_pos 0).le (sq_nonneg _))
      rw [hf0_eq] at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (nonpos_of_mul_nonpos_left hle (inv_pos.mpr (hr2_pos 0))) (sq_nonneg _)))
    have hlin0 : (a : ℂ) * v 1 + ((-y₀ : ℝ) : ℂ) * v 2 = 0 := by
      have hle : w 0 * ‖(a : ℂ) * v 1 + ((0 - y₀ : ℝ) : ℂ) * v 2‖ ^ 2 ≤ f 0 :=
        le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hr2_pos 0).le))
      rw [hf0_eq] at hle
      simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (nonpos_of_mul_nonpos_right hle (hw_pos 0)) (sq_nonneg _)))
    have hv2 : v 2 ≠ 0 := by
      intro hv20
      have hv1 : v 1 = 0 := by
        rw [hv20, mul_zero, add_zero, mul_eq_zero, Complex.ofReal_eq_zero] at hlin0
        exact hlin0.resolve_left ha.ne'
      exact hv (funext fun i ↦ by fin_cases i <;> simp [hv0, hv1, hv20])
    have hlinL : (a : ℂ) * v 1 + ((L / 2 - y₀ : ℝ) : ℂ) * v 2 ≠ 0 := by
      intro h0
      have hsub : ((L / 2 : ℝ) : ℂ) * v 2 = 0 := by
        calc ((L / 2 : ℝ) : ℂ) * v 2
            = ((a : ℂ) * v 1 + ((L / 2 - y₀ : ℝ) : ℂ) * v 2) -
                ((a : ℂ) * v 1 + ((-y₀ : ℝ) : ℂ) * v 2) := by push_cast; ring
          _ = 0 := by rw [h0, hlin0, sub_zero]
      rw [mul_eq_zero, Complex.ofReal_eq_zero] at hsub
      exact hv2 (hsub.resolve_left (by positivity))
    refine ⟨L / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hr2_pos _).le))
      (mul_pos (hw_pos _) (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hlinL)))

private lemma integral_ula_quad_split {y₀ a L : ℝ} (ha : 0 < a) (c k : ℝ) (v : Fin 3 → ℂ) :
    ∫ x in (-L)..L,
      (‖v 0‖ ^ 2 * ((x - y₀) ^ 2 + a ^ 2)⁻¹ +
        (c * ((x - y₀) ^ 2 + a ^ 2) ^ k) *
          ‖(a : ℂ) * v 1 + ((x - y₀ : ℝ) : ℂ) * v 2‖ ^ 2) =
    ‖v 0‖ ^ 2 * (∫ x in (-L)..L, ((x - y₀) ^ 2 + a ^ 2)⁻¹) +
    (c * a ^ 2 * (∫ x in (-L)..L, ((x - y₀) ^ 2 + a ^ 2) ^ k)) * ‖v 1‖ ^ 2 +
    (c * a * (∫ x in (-L)..L, (x - y₀) * ((x - y₀) ^ 2 + a ^ 2) ^ k)) *
      (2 * (star (v 1) * v 2).re) +
    (c * ((∫ x in (-L)..L, ((x - y₀) ^ 2 + a ^ 2) ^ (k + 1)) -
      a ^ 2 * ∫ x in (-L)..L, ((x - y₀) ^ 2 + a ^ 2) ^ k)) * ‖v 2‖ ^ 2 := by
  let r2 : ℝ → ℝ := fun x ↦ (x - y₀) ^ 2 + a ^ 2
  have hr2 : ∀ x, 0 < r2 x := fun x ↦ by positivity
  have hrk : Continuous (fun x ↦ (r2 x) ^ k) :=
    ((continuous_id.sub continuous_const).pow 2 |>.add continuous_const).rpow_const
      fun x ↦ Or.inl (hr2 x).ne'
  have h1 : IntervalIntegrable (fun x ↦ ‖v 0‖ ^ 2 * (r2 x)⁻¹) volume (-L) L :=
    (continuous_const.mul (((continuous_id.sub continuous_const).pow 2 |>.add
      continuous_const).inv₀ fun x ↦ (hr2 x).ne')).intervalIntegrable (-L) L
  have h2 : IntervalIntegrable (fun x ↦
      (c * (r2 x) ^ k) * ‖(a : ℂ) * v 1 + ((x - y₀ : ℝ) : ℂ) * v 2‖ ^ 2) volume (-L) L :=
    ((continuous_const.mul hrk).mul ((continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_id.sub continuous_const)).mul continuous_const)).norm.pow 2)).intervalIntegrable
      (-L) L
  have hrew : (fun x ↦ (c * (r2 x) ^ k) * ‖(a : ℂ) * v 1 + ((x - y₀ : ℝ) : ℂ) * v 2‖ ^ 2) =
      fun x ↦ ((c * a ^ 2 * ‖v 1‖ ^ 2) + (c * (2 * a * (star (v 1) * v 2).re)) * (x - y₀) +
        (c * ‖v 2‖ ^ 2) * (x - y₀) ^ 2) * (r2 x) ^ k := by
    ext x; rw [normSq_linear_combo_re]; ring
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    hrew, integral_ula_quad_rpow ha k]
  ring

/-- `\overline{W}^{3×3}` is positive definite when `0 < D`, `0 < L`, `0 < cos θ`. -/
theorem ulaAsymGram3x3_posDef {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ) :
    (ulaAsymGram3x3 D L θ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (ulaAsymGram3x3_isHermitian D L θ) fun v hv ↦ ?_
  set y₀ := D * Real.sin θ; set a := D * Real.cos θ
  have ha : 0 < a := mul_pos hD hcos
  have hq : ulaPsi2 D L θ * ‖v 0‖ ^ 2 + (a ^ 2 * ulaPsi4 D L θ) * ‖v 1‖ ^ 2 +
      (a * ulaPsi3 D L θ) * (2 * (star (v 1) * v 2).re) +
      (ulaPsi2 D L θ - a ^ 2 * ulaPsi4 D L θ) * ‖v 2‖ ^ 2 =
      (2 * L)⁻¹ * ∫ x in (-L)..L,
        (‖v 0‖ ^ 2 * ((x - y₀) ^ 2 + a ^ 2)⁻¹ +
          (1 * ((x - y₀) ^ 2 + a ^ 2) ^ (-2 : ℝ)) *
            ‖(a : ℂ) * v 1 + ((x - y₀ : ℝ) : ℂ) * v 2‖ ^ 2) := by
    rw [integral_ula_quad_split ha 1 (-2 : ℝ) v]
    have hm1 : ∫ x in (-L)..L, ((x - y₀) ^ 2 + a ^ 2) ^ (-2 + 1 : ℝ) =
        ∫ x in (-L)..L, ((x - y₀) ^ 2 + a ^ 2)⁻¹ :=
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [show (-2 + 1 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    rw [hm1, ← integral_ulaPsi2 hD hL hcos, ← integral_ulaPsi3 hD hL hcos,
      ← integral_ulaPsi4 hD hL hcos]
    ring
  rw [ulaAsymGram3x3_def, quadForm_block_diag, hq, Complex.zero_lt_real]
  have hw_cont : Continuous (fun x : ℝ ↦ 1 * ((x - y₀) ^ 2 + a ^ 2) ^ (-2 : ℝ)) :=
    continuous_const.mul (((continuous_id.sub continuous_const).pow 2 |>.add
      continuous_const).rpow_const fun x ↦ Or.inl (by positivity : (x - y₀) ^ 2 + a ^ 2 ≠ 0))
  exact mul_pos (by positivity) (mul_pos (by positivity)
    (integral_ulaQuad_pos ha hL hw_cont (fun x ↦
      mul_pos one_pos (Real.rpow_pos_of_pos (by positivity) _)) hv))

/-- `\overline{W}^{2×3}` is positive definite when `0 < D`, `0 < L`, `0 < cos θ`. -/
theorem ulaAsymGram2x3_posDef {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ) :
    (ulaAsymGram2x3 D L θ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (ulaAsymGram2x3_isHermitian D L θ) fun v hv ↦ ?_
  set y₀ := D * Real.sin θ; set a := D * Real.cos θ
  have ha : 0 < a := mul_pos hD hcos
  have hq : ulaPsi2 D L θ * ‖v 0‖ ^ 2 + (a ^ 4 * ulaPsi6 D L θ) * ‖v 1‖ ^ 2 +
      (a ^ 3 * ulaPsi5 D L θ) * (2 * (star (v 1) * v 2).re) +
      (a ^ 2 * ulaPsi4 D L θ - a ^ 4 * ulaPsi6 D L θ) * ‖v 2‖ ^ 2 =
      (2 * L)⁻¹ * ∫ x in (-L)..L,
        (‖v 0‖ ^ 2 * ((x - y₀) ^ 2 + a ^ 2)⁻¹ +
          (a ^ 2 * ((x - y₀) ^ 2 + a ^ 2) ^ (-3 : ℝ)) *
            ‖(a : ℂ) * v 1 + ((x - y₀ : ℝ) : ℂ) * v 2‖ ^ 2) := by
    rw [integral_ula_quad_split ha (a ^ 2) (-3 : ℝ) v]
    have hm2 : ∫ x in (-L)..L, ((x - y₀) ^ 2 + a ^ 2) ^ (-3 + 1 : ℝ) =
        ∫ x in (-L)..L, ((x - y₀) ^ 2 + a ^ 2) ^ (-2 : ℝ) :=
      intervalIntegral.integral_congr fun x _ ↦ by norm_num
    rw [hm2, ← integral_ulaPsi2 hD hL hcos, ← integral_ulaPsi4 hD hL hcos,
      ← integral_ulaPsi5 hD hL hcos, ← integral_ulaPsi6 hD hL hcos]
    ring
  rw [ulaAsymGram2x3_def, quadForm_block_diag, hq, Complex.zero_lt_real]
  have hw_cont : Continuous (fun x : ℝ ↦ a ^ 2 * ((x - y₀) ^ 2 + a ^ 2) ^ (-3 : ℝ)) :=
    continuous_const.mul (((continuous_id.sub continuous_const).pow 2 |>.add
      continuous_const).rpow_const fun x ↦ Or.inl (by positivity : (x - y₀) ^ 2 + a ^ 2 ≠ 0))
  exact mul_pos (by positivity) (mul_pos (by positivity)
    (integral_ulaQuad_pos ha hL hw_cont (fun x ↦
      mul_pos (sq_pos_of_pos ha) (Real.rpow_pos_of_pos (by positivity) _)) hv))

/-- Upper-left `rPol × rPol` corner of `\overline{W}^{3×3}` is positive definite. -/
theorem polSubmatrix_ulaAsymGram3x3_posDef (rPol : ℕ) (hr : rPol ≤ 3) {D L θ : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ) :
    (polSubmatrix hr hr (ulaAsymGram3x3 D L θ)).PosDef := by
  rw [polSubmatrix_def]
  exact (ulaAsymGram3x3_posDef hD hL hcos).submatrix (Fin.castLE_injective hr)

/-- Upper-left `rPol × rPol` corner of `\overline{W}^{2×3}` is positive definite. -/
theorem polSubmatrix_ulaAsymGram2x3_posDef (rPol : ℕ) (hr : rPol ≤ 3) {D L θ : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ) :
    (polSubmatrix hr hr (ulaAsymGram2x3 D L θ)).PosDef := by
  rw [polSubmatrix_def]
  exact (ulaAsymGram2x3_posDef hD hL hcos).submatrix (Fin.castLE_injective hr)

/-- Eigenvalue convergence for ULA `3 × 3` normalized Gramian (`prop:ULA3x3`). -/
theorem tendsto_eigenvalues₀_normGramian_ula3x3 {α : Type*} {l : Filter α} {M : α → ℕ}
    {Δ : α → ℝ} {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) :
    Tendsto (fun a ↦ (normGramian_posSemidef 0 (M a) 3 3 (le_refl 3) (le_refl 3) (Δ a) 0
        (D * Real.sin θ) (D * Real.cos θ)).isHermitian.eigenvalues₀) l
      (𝓝 (ulaAsymGram3x3_isHermitian D L θ).eigenvalues₀) :=
  tendsto_eigenvalues₀_of_tendsto_matrix
    (fun a ↦ (normGramian_posSemidef 0 (M a) 3 3 (le_refl 3) (le_refl 3) (Δ a) 0
      (D * Real.sin θ) (D * Real.cos θ)).isHermitian)
    (ulaAsymGram3x3_isHermitian D L θ)
    (tendsto_normGramian_ulaAsymGram3x3 hD hL hcos hM hΔ hML)

/-- Eigenvalue convergence for ULA `2 × 3` normalized Gramian (`prop:ULA2x3`). -/
theorem tendsto_eigenvalues₀_normGramian_ula2x3 {α : Type*} {l : Filter α} {M : α → ℕ}
    {Δ : α → ℝ} {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) :
    Tendsto (fun a ↦ (normGramian_posSemidef 0 (M a) 2 3 (by omega) (le_refl 3) (Δ a) 0
        (D * Real.sin θ) (D * Real.cos θ)).isHermitian.eigenvalues₀) l
      (𝓝 (ulaAsymGram2x3_isHermitian D L θ).eigenvalues₀) :=
  tendsto_eigenvalues₀_of_tendsto_matrix
    (fun a ↦ (normGramian_posSemidef 0 (M a) 2 3 (by omega) (le_refl 3) (Δ a) 0
      (D * Real.sin θ) (D * Real.cos θ)).isHermitian)
    (ulaAsymGram2x3_isHermitian D L θ)
    (tendsto_normGramian_ulaAsymGram2x3 hD hL hcos hM hΔ hML)

/-- Waterfilling capacity convergence for ULA `3 × 3` (`sec:ULA`, L1139–1140). -/
theorem tendsto_waterfillCapacity_normGramian_ula3x3 {α : Type*} {l : Filter α} {M : α → ℕ}
    {Δ : α → ℝ} {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) (snr : ℝ) :
    Tendsto (fun a ↦ waterfillCapacity (normGramian_posSemidef 0 (M a) 3 3 (le_refl 3)
        (le_refl 3) (Δ a) 0 (D * Real.sin θ) (D * Real.cos θ)).isHermitian.eigenvalues₀ snr) l
      (𝓝 (waterfillCapacity (ulaAsymGram3x3_isHermitian D L θ).eigenvalues₀ snr)) :=
  tendsto_waterfillCapacity_of_tendsto_matrix
    (fun a ↦ (normGramian_posSemidef 0 (M a) 3 3 (le_refl 3) (le_refl 3) (Δ a) 0
      (D * Real.sin θ) (D * Real.cos θ)).isHermitian)
    (ulaAsymGram3x3_isHermitian D L θ)
    (tendsto_normGramian_ulaAsymGram3x3 hD hL hcos hM hΔ hML) snr

/-- Waterfilling capacity convergence for ULA `2 × 3` (`sec:ULA`, L1139–1140, L1218). -/
theorem tendsto_waterfillCapacity_normGramian_ula2x3 {α : Type*} {l : Filter α} {M : α → ℕ}
    {Δ : α → ℝ} {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) (snr : ℝ) :
    Tendsto (fun a ↦ waterfillCapacity (normGramian_posSemidef 0 (M a) 2 3 (by omega)
        (le_refl 3) (Δ a) 0 (D * Real.sin θ) (D * Real.cos θ)).isHermitian.eigenvalues₀ snr) l
      (𝓝 (waterfillCapacity (ulaAsymGram2x3_isHermitian D L θ).eigenvalues₀ snr)) :=
  tendsto_waterfillCapacity_of_tendsto_matrix
    (fun a ↦ (normGramian_posSemidef 0 (M a) 2 3 (by omega) (le_refl 3) (Δ a) 0
      (D * Real.sin θ) (D * Real.cos θ)).isHermitian)
    (ulaAsymGram2x3_isHermitian D L θ)
    (tendsto_normGramian_ulaAsymGram2x3 hD hL hcos hM hΔ hML) snr

/-- Waterfilling capacity convergence for `rPol ≤ 3` ULA `3 × 3` (`sec:ULA`, L1119–1121). -/
theorem tendsto_waterfillCapacity_polSubmatrix_normGramian_ula3x3 {α : Type*} {l : Filter α}
    {M : α → ℕ} {Δ : α → ℝ} (rPol : ℕ) (hr : rPol ≤ 3) {D L θ : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) (snr : ℝ) :
    Tendsto (fun a ↦ waterfillCapacity (normGramian_posSemidef 0 (M a) 3 rPol (le_refl 3)
        hr (Δ a) 0 (D * Real.sin θ) (D * Real.cos θ)).isHermitian.eigenvalues₀ snr) l
      (𝓝 (waterfillCapacity (polSubmatrix_isHermitian hr
        (ulaAsymGram3x3_isHermitian D L θ)).eigenvalues₀ snr)) :=
  tendsto_waterfillCapacity_of_tendsto_matrix
    (fun a ↦ (normGramian_posSemidef 0 (M a) 3 rPol (le_refl 3) hr (Δ a) 0
      (D * Real.sin θ) (D * Real.cos θ)).isHermitian)
    (polSubmatrix_isHermitian hr (ulaAsymGram3x3_isHermitian D L θ))
    (tendsto_polSubmatrix_normGramian_ulaAsymGram3x3 rPol hr hD hL hcos hM hΔ hML) snr

/-- Waterfilling capacity convergence for `rPol ≤ 3` ULA `2 × 3` (`sec:ULA`, L1146). -/
theorem tendsto_waterfillCapacity_polSubmatrix_normGramian_ula2x3 {α : Type*} {l : Filter α}
    {M : α → ℕ} {Δ : α → ℝ} (rPol : ℕ) (hr : rPol ≤ 3) {D L θ : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ)
    (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hML : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) (snr : ℝ) :
    Tendsto (fun a ↦ waterfillCapacity (normGramian_posSemidef 0 (M a) 2 rPol (by omega)
        hr (Δ a) 0 (D * Real.sin θ) (D * Real.cos θ)).isHermitian.eigenvalues₀ snr) l
      (𝓝 (waterfillCapacity (polSubmatrix_isHermitian hr
        (ulaAsymGram2x3_isHermitian D L θ)).eigenvalues₀ snr)) :=
  tendsto_waterfillCapacity_of_tendsto_matrix
    (fun a ↦ (normGramian_posSemidef 0 (M a) 2 rPol (by omega) hr (Δ a) 0
      (D * Real.sin θ) (D * Real.cos θ)).isHermitian)
    (polSubmatrix_isHermitian hr (ulaAsymGram2x3_isHermitian D L θ))
    (tendsto_polSubmatrix_normGramian_ulaAsymGram2x3 rPol hr hD hL hcos hM hΔ hML) snr

/-- High-SNR capacity expansion for ULA `3 × 3` (`sec:ULA`, L1140–1142). -/
theorem tendsto_ula3x3_highSNR {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ) :
    Tendsto (fun snr ↦ (waterfillCapacity
        (ulaAsymGram3x3_posDef hD hL hcos).isHermitian.eigenvalues₀ snr -
        Real.logb 2 (Complex.re ((snr : ℂ) • ulaAsymGram3x3 D L θ).det)) / Real.log snr)
      atTop (𝓝 0) :=
  tendsto_waterfillCapacity_sub_logb_det_smul_div_log (by omega : 1 ≤ 3)
    (ulaAsymGram3x3_posDef hD hL hcos)

/-- High-SNR capacity expansion for ULA `2 × 3` (`sec:ULA`, L1140–1142, L1218). -/
theorem tendsto_ula2x3_highSNR {D L θ : ℝ} (hD : 0 < D) (hL : 0 < L) (hcos : 0 < Real.cos θ) :
    Tendsto (fun snr ↦ (waterfillCapacity
        (ulaAsymGram2x3_posDef hD hL hcos).isHermitian.eigenvalues₀ snr -
        Real.logb 2 (Complex.re ((snr : ℂ) • ulaAsymGram2x3 D L θ).det)) / Real.log snr)
      atTop (𝓝 0) :=
  tendsto_waterfillCapacity_sub_logb_det_smul_div_log (by omega : 1 ≤ 3)
    (ulaAsymGram2x3_posDef hD hL hcos)

private lemma ulaPsi_smul {s : ℝ} (hs : 0 < s) (D L θ : ℝ) :
    ulaPsi2 (s * D) (s * L) θ = s⁻¹ ^ 2 * ulaPsi2 D L θ ∧
    ulaPsi3 (s * D) (s * L) θ = s⁻¹ ^ 3 * ulaPsi3 D L θ ∧
    ulaPsi4 (s * D) (s * L) θ = s⁻¹ ^ 4 * ulaPsi4 D L θ ∧
    ulaPsi5 (s * D) (s * L) θ = s⁻¹ ^ 5 * ulaPsi5 D L θ ∧
    ulaPsi6 (s * D) (s * L) θ = s⁻¹ ^ 6 * ulaPsi6 D L θ := by
  have hs0 : s ≠ 0 := hs.ne'
  have hratio : (s * L) / (s * D) = L / D := mul_div_mul_left L D hs0
  have hp2 : ulaPsi2 (s * D) (s * L) θ = s⁻¹ ^ 2 * ulaPsi2 D L θ := by
    rw [ulaPsi2_def, ulaPsi2_def, hratio]
    simp only [mul_pow, mul_inv, inv_pow]; ring
  have hp3 : ulaPsi3 (s * D) (s * L) θ = s⁻¹ ^ 3 * ulaPsi3 D L θ := by
    rw [ulaPsi3_def, ulaPsi3_def, hratio]
    simp only [mul_pow, mul_inv, inv_pow]; ring
  have hp4 : ulaPsi4 (s * D) (s * L) θ = s⁻¹ ^ 4 * ulaPsi4 D L θ := by
    rw [ulaPsi4_def, ulaPsi4_def, hratio, hp2]
    have hs2 : (s * D) ^ 2 * (s⁻¹ ^ 2 * ulaPsi2 D L θ) = D ^ 2 * ulaPsi2 D L θ := by
      calc (s * D) ^ 2 * (s⁻¹ ^ 2 * ulaPsi2 D L θ)
          = (s * s⁻¹) ^ 2 * (D ^ 2 * ulaPsi2 D L θ) := by ring
        _ = D ^ 2 * ulaPsi2 D L θ := by rw [mul_inv_cancel₀ hs0, one_pow, one_mul]
    rw [hs2]; simp only [mul_pow, mul_inv, inv_pow]; ring
  have hp5 : ulaPsi5 (s * D) (s * L) θ = s⁻¹ ^ 5 * ulaPsi5 D L θ := by
    rw [ulaPsi5_def, ulaPsi5_def, hratio]
    simp only [mul_pow, mul_inv, inv_pow]; ring
  have hp6 : ulaPsi6 (s * D) (s * L) θ = s⁻¹ ^ 6 * ulaPsi6 D L θ := by
    rw [ulaPsi6_def, ulaPsi6_def, hratio, hp2]
    have hs2 : (s * D) ^ 2 * (s⁻¹ ^ 2 * ulaPsi2 D L θ) = D ^ 2 * ulaPsi2 D L θ := by
      calc (s * D) ^ 2 * (s⁻¹ ^ 2 * ulaPsi2 D L θ)
          = (s * s⁻¹) ^ 2 * (D ^ 2 * ulaPsi2 D L θ) := by ring
        _ = D ^ 2 * ulaPsi2 D L θ := by rw [mul_inv_cancel₀ hs0, one_pow, one_mul]
    rw [hs2]; simp only [mul_pow, mul_inv, inv_pow]; ring
  exact ⟨hp2, hp3, hp4, hp5, hp6⟩

private lemma ula_block_mat_smul {s : ℝ} (hs : s ≠ 0) (D a00 a11 a12 a22 : ℝ) :
    (((s * D) ^ 2 : ℝ) : ℂ) • Matrix.of
      ![![((s⁻¹ ^ 2 * a00 : ℝ) : ℂ), 0, 0],
        ![0, ((s⁻¹ ^ 2 * a11 : ℝ) : ℂ), ((s⁻¹ ^ 2 * a12 : ℝ) : ℂ)],
        ![0, ((s⁻¹ ^ 2 * a12 : ℝ) : ℂ), ((s⁻¹ ^ 2 * a22 : ℝ) : ℂ)]] =
      ((D ^ 2 : ℝ) : ℂ) • Matrix.of
        ![![(a00 : ℂ), 0, 0], ![0, (a11 : ℂ), (a12 : ℂ)],
          ![0, (a12 : ℂ), (a22 : ℂ)]] := by
  ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_cast <;> field_simp [hs]

/-- `(ϱ, θ)` scaling invariance of `\overline{W}^{3×3}` (`sec:ULA`, L1079–1081, L1140). -/
theorem ulaAsymGram3x3_smul_invariant {s : ℝ} (hs : 0 < s) (D L θ : ℝ) :
    ulaAsymGram3x3 (s * D) (s * L) θ = ulaAsymGram3x3 D L θ := by
  obtain ⟨hp2, hp3, hp4, _, _⟩ := ulaPsi_smul hs D L θ
  rw [ulaAsymGram3x3_def, ulaAsymGram3x3_def]
  dsimp only
  rw [hp2, hp3, hp4]
  have h22 : s⁻¹ ^ 2 * ulaPsi2 D L θ - (s * D * Real.cos θ) ^ 2 * (s⁻¹ ^ 4 * ulaPsi4 D L θ) =
      s⁻¹ ^ 2 * (ulaPsi2 D L θ - (D * Real.cos θ) ^ 2 * ulaPsi4 D L θ) := by
    field_simp [hs.ne']
  have h11 : (s * D * Real.cos θ) ^ 2 * (s⁻¹ ^ 4 * ulaPsi4 D L θ) =
      s⁻¹ ^ 2 * ((D * Real.cos θ) ^ 2 * ulaPsi4 D L θ) := by field_simp [hs.ne']
  have h12 : s * D * Real.cos θ * (s⁻¹ ^ 3 * ulaPsi3 D L θ) =
      s⁻¹ ^ 2 * (D * Real.cos θ * ulaPsi3 D L θ) := by field_simp [hs.ne']
  rw [h22, h11, h12]
  exact ula_block_mat_smul hs.ne' D _ _ _ _

/-- `(ϱ, θ)` scaling invariance of `\overline{W}^{2×3}` (`sec:ULA`, L1218–1219). -/
theorem ulaAsymGram2x3_smul_invariant {s : ℝ} (hs : 0 < s) (D L θ : ℝ) :
    ulaAsymGram2x3 (s * D) (s * L) θ = ulaAsymGram2x3 D L θ := by
  obtain ⟨hp2, _, hp4, hp5, hp6⟩ := ulaPsi_smul hs D L θ
  rw [ulaAsymGram2x3_def, ulaAsymGram2x3_def]
  dsimp only
  rw [hp2, hp4, hp5, hp6]
  have h22 : (s * D * Real.cos θ) ^ 2 * (s⁻¹ ^ 4 * ulaPsi4 D L θ) -
      (s * D * Real.cos θ) ^ 4 * (s⁻¹ ^ 6 * ulaPsi6 D L θ) =
      s⁻¹ ^ 2 * ((D * Real.cos θ) ^ 2 * ulaPsi4 D L θ -
        (D * Real.cos θ) ^ 4 * ulaPsi6 D L θ) := by field_simp [hs.ne']
  have h11 : (s * D * Real.cos θ) ^ 4 * (s⁻¹ ^ 6 * ulaPsi6 D L θ) =
      s⁻¹ ^ 2 * ((D * Real.cos θ) ^ 4 * ulaPsi6 D L θ) := by field_simp [hs.ne']
  have h12 : (s * D * Real.cos θ) ^ 3 * (s⁻¹ ^ 5 * ulaPsi5 D L θ) =
      s⁻¹ ^ 2 * ((D * Real.cos θ) ^ 3 * ulaPsi5 D L θ) := by field_simp [hs.ne']
  rw [h22, h11, h12]
  exact ula_block_mat_smul hs.ne' D _ _ _ _

end SpectralAndScaling

end Papers.arxiv_2410_08839
end
