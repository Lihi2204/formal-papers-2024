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
public import Papers.arxiv_2410_08839.ULA
public import Papers.arxiv_2410_08839.UPAIntegrals
public import Papers.arxiv_2410_08839.UPA

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Holographic UPA Limits, Positivity, Spectral Capacity, Scaling, and Specialization

Formalizes the asymptotic UPA theorems from Section IV-B (`\label{sec:UPA}`, Propositions 3–4
`\label{prop:UPA3x3}` and `\label{prop:UPA2x3}`):

- 2D symmetric-grid Riemann sum convergence of `normGramian` (`3 × 3`, `2 × 3`, and `rPol ≤ 3`
  receive polarization submatrices) to `upaAsymGram3x3`, `upaAsymGram2x3Smooth`, and
  `upaAsymGram2x3`, plus convergence of `upaPhi2`.
- Hermitianity and strict positive definiteness (`Matrix.PosDef`) of `upaAsymGram3x3`,
  `upaAsymGram2x3Smooth`, `upaAsymGram2x3`, and their `rPol ≤ 3` receive submatrices.
- Eigenvalue convergence, waterfilling capacity convergence, and high-SNR `log₂ det(SNR₀ Wbar)`
  asymptotic expansion.
- Positive homothety invariance under `(L_x, L_y, x₀, y₀, z₀) ↦ s • (L_x, L_y, x₀, y₀, z₀)`.
- Diagonalization at center `(x₀, y₀) = (0, 0)`, strict disproof of the `bare_jrnl_Oct24.tex:1369`
  `γ_y^-` display typo (`upaGammaYMinusText`), ULA slice specialization (`x₀ = x = 0`,
  `y₀ = D sin θ`, `z₀ = D cos θ`), and a non-vacuity witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_08839

open Filter InformationTheory MeasureTheory Set
open scoped BigOperators Matrix ComplexOrder Topology

/-! ### 1. 2D Symmetric-Grid Convergence for UPA (`prop:UPA3x3`, `prop:UPA2x3`) -/

section UPAConvergence

private lemma cont_upaR2 (x₀ y₀ z₀ : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ (p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 + z₀ ^ 2 :=
  (((continuous_fst.sub continuous_const).pow 2).add
    ((continuous_snd.sub continuous_const).pow 2)).add continuous_const

private lemma upaR2_pos {z₀ : ℝ} (hz : 0 < z₀) (x₀ y₀ x y : ℝ) :
    0 < (x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2 := by positivity

private lemma tendsto_upaRiemann_scalar {α : Type*} {l : Filter α} {K M : α → ℕ} {Δ : α → ℝ}
    {L_x L_y x₀ y₀ z₀ : ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y)
    (hK : Tendsto K l atTop) (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y))
    {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun a ↦
        ∑ km : TxIdx (K a) (M a),
          ((x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) /
            (((2 * K a + 1 : ℕ) : ℝ) * ((2 * M a + 1 : ℕ) : ℝ))) *
          F ((km.1.1 : ℝ) * Δ a, (km.2.1 : ℝ) * Δ a)) l
      (𝓝 ((x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) / (4 * L_x * L_y) *
        ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, F (x, y))) := by
  have havg := tendsto_upaAverage_mul_of_continuous hLx_pos hLy_pos hK hM hΔ hLx hLy hF
  have hmul := (tendsto_const_nhds (x := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2)).mul havg
  have hlim : (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) *
      ((4 * L_x * L_y)⁻¹ * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, F (x, y)) =
      (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) / (4 * L_x * L_y) *
        ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, F (x, y) := by ring
  rw [hlim] at hmul
  refine hmul.congr fun a ↦ ?_
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Convergence of the discrete sum `((2K+1)(2M+1))⁻¹ ∑ r_{k,m}^{-2}` to `upaPhi2`
(App. C, L2577–2580). -/
theorem tendsto_upaPhi2 {α : Type*} {l : Filter α} {K M : α → ℕ} {Δ : α → ℝ}
    {L_x L_y x₀ y₀ z₀ : ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y) (hz : 0 < z₀)
    (hK : Tendsto K l atTop) (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) :
    Tendsto (fun a ↦
        (((2 * K a + 1 : ℕ) : ℝ) * ((2 * M a + 1 : ℕ) : ℝ))⁻¹ *
          ∑ km : TxIdx (K a) (M a),
            (distSq (Δ a) x₀ y₀ z₀ km.1.1 km.2.1)⁻¹) l
      (𝓝 (upaPhi2 L_x L_y x₀ y₀ z₀)) := by
  have hF : Continuous fun p : ℝ × ℝ ↦ ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 + z₀ ^ 2)⁻¹ :=
    (cont_upaR2 x₀ y₀ z₀).inv₀ fun p ↦ (upaR2_pos hz x₀ y₀ p.1 p.2).ne'
  have havg := tendsto_upaAverage_mul_of_continuous hLx_pos hLy_pos hK hM hΔ hLx hLy hF
  rw [← upaPhi2_def] at havg
  refine havg.congr fun a ↦ ?_
  rw [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [distSq_def]

private def upa3x3Num (x₀ y₀ z₀ : ℝ) (i j : Fin 3) (x y : ℝ) : ℝ :=
  match i.1, j.1 with
  | 0, 0 => (y - y₀) ^ 2 + z₀ ^ 2
  | 0, 1 => -((x - x₀) * (y - y₀))
  | 0, 2 => z₀ * (x - x₀)
  | 1, 0 => -((x - x₀) * (y - y₀))
  | 1, 1 => (x - x₀) ^ 2 + z₀ ^ 2
  | 1, 2 => z₀ * (y - y₀)
  | 2, 0 => z₀ * (x - x₀)
  | 2, 1 => z₀ * (y - y₀)
  | _, _ => (x - x₀) ^ 2 + (y - y₀) ^ 2

private def upa3x3Ker (x₀ y₀ z₀ : ℝ) (i j : Fin 3) (x y : ℝ) : ℝ :=
  upa3x3Num x₀ y₀ z₀ i j x y / ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2) ^ 2

private lemma continuous_upa3x3Ker {z₀ : ℝ} (hz : 0 < z₀) (x₀ y₀ : ℝ) (i j : Fin 3) :
    Continuous (fun p : ℝ × ℝ ↦ upa3x3Ker x₀ y₀ z₀ i j p.1 p.2) := by
  have hden : Continuous fun p : ℝ × ℝ ↦ ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 + z₀ ^ 2) ^ 2 :=
    (cont_upaR2 x₀ y₀ z₀).pow 2
  have hne : ∀ p : ℝ × ℝ, ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 + z₀ ^ 2) ^ 2 ≠ 0 :=
    fun p ↦ pow_ne_zero 2 (upaR2_pos hz x₀ y₀ p.1 p.2).ne'
  fin_cases i <;> fin_cases j <;> simp only [upa3x3Ker, upa3x3Num] <;>
    exact Continuous.div (by fun_prop) hden hne

private lemma upa3x3_doubleInt_entry (L_x L_y x₀ y₀ z₀ : ℝ) (i j : Fin 3) :
    upaDoubleInt3x3 L_x L_y x₀ y₀ z₀ i j =
      ((x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) / (4 * L_x * L_y)) *
        ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, upa3x3Ker x₀ y₀ z₀ i j x y := by
  fin_cases i <;> fin_cases j <;>
    simp [upaDoubleInt3x3_def, upa3x3Ker, upa3x3Num]

private lemma upa3x3_entry_sum_eq {z₀ : ℝ} (hz : 0 < z₀) (K M : ℕ) (Δ_T x₀ y₀ : ℝ)
    (i j : Fin 3) :
    normGramian K M 3 3 (le_refl 3) (le_refl 3) Δ_T x₀ y₀ z₀ i j =
      ((∑ km : TxIdx K M,
          ((x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) /
            (((2 * K + 1 : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ))) *
          upa3x3Ker x₀ y₀ z₀ i j ((km.1.1 : ℝ) * Δ_T) ((km.2.1 : ℝ) * Δ_T) : ℝ) : ℂ) := by
  rw [normGramian_def, Matrix.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun km _ ↦ ?_
  have hsum : ∑ a : Fin 3, (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1 a) ^ 2 =
      ((km.1.1 : ℝ) * Δ_T - x₀) ^ 2 + ((km.2.1 : ℝ) * Δ_T - y₀) ^ 2 + z₀ ^ 2 := by
    rw [Fin.sum_univ_three]; simp [propVec_zero, propVec_one, propVec_two]
  have hr0 : ((km.1.1 : ℝ) * Δ_T - x₀) ^ 2 + ((km.2.1 : ℝ) * Δ_T - y₀) ^ 2 + z₀ ^ 2 ≠ 0 :=
    (upaR2_pos hz x₀ y₀ _ _).ne'
  rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have hc1 : ((((x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) /
      (((2 * K + 1 : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ) *
        distSq Δ_T x₀ y₀ z₀ km.1.1 km.2.1) : ℝ)) : ℂ) =
      (((x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) /
        (((2 * K + 1 : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        ((((((km.1.1 : ℝ) * Δ_T - x₀) ^ 2 +
          ((km.2.1 : ℝ) * Δ_T - y₀) ^ 2 + z₀ ^ 2)⁻¹ : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul, distSq_def]
    congr 1
    have hden1 : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hden2 : ((2 * M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hr0, hden1, hden2]
  rw [hc1, mul_assoc]
  set dx : ℝ := (km.1.1 : ℝ) * Δ_T - x₀
  set dy : ℝ := (km.2.1 : ℝ) * Δ_T - y₀
  have hdx : (km.1.1 : ℝ) * Δ_T - x₀ = dx := rfl
  have hdy : (km.2.1 : ℝ) * Δ_T - y₀ = dy := rfl
  have hsum' : ∑ a : Fin 3, propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1 a ^ 2 =
      dx ^ 2 + dy ^ 2 + z₀ ^ 2 := hsum
  have hr0' : dx ^ 2 + dy ^ 2 + z₀ ^ 2 ≠ 0 := hr0
  let p : Fin 3 → Fin 3 → ℝ := fun a b ↦
    (if a = b then 1 else 0) -
      (dx ^ 2 + dy ^ 2 + z₀ ^ 2)⁻¹ *
        (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1 a * propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1 b)
  have hp : ∀ a b : Fin 3,
      perpProj (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1) a b = (p a b : ℂ) := by
    intro a b
    simp only [p, perpProj_apply, unitOuter_apply, hsum']
    split_ifs <;> push_cast <;> ring
  have hmul : (polSubmatrix (le_refl 3) (le_refl 3)
        (perpProj (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1)) *
      (polSubmatrix (le_refl 3) (le_refl 3)
        (perpProj (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1)))ᴴ) i j =
      ((p i 0 * p j 0 + p i 1 * p j 1 + p i 2 * p j 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.conjTranspose_apply, polSubmatrix_apply, Fin.castLE_rfl, id_eq, hp,
      Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [hmul]
  simp only [← Complex.ofReal_mul, Complex.ofReal_inj, upa3x3Ker, upa3x3Num, hdx, hdy]
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp only [p, propVec_zero, propVec_one, propVec_two, hdx, hdy] <;>
    norm_num <;>
    field_simp [hr0'] <;> ring

private def upa2x3Num (x₀ y₀ z₀ : ℝ) (i j : Fin 3) (x y : ℝ) : ℝ :=
  match i.1, j.1 with
  | 0, 0 => ((y - y₀) ^ 2 + z₀ ^ 2) ^ 2 + (x - x₀) ^ 2 * (y - y₀) ^ 2
  | 0, 1 => -((x - x₀) * (y - y₀) * (((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2) + z₀ ^ 2))
  | 0, 2 => z₀ ^ 3 * (x - x₀)
  | 1, 0 => -((x - x₀) * (y - y₀) * (((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2) + z₀ ^ 2))
  | 1, 1 => ((x - x₀) ^ 2 + z₀ ^ 2) ^ 2 + (x - x₀) ^ 2 * (y - y₀) ^ 2
  | 1, 2 => z₀ ^ 3 * (y - y₀)
  | 2, 0 => z₀ ^ 3 * (x - x₀)
  | 2, 1 => z₀ ^ 3 * (y - y₀)
  | _, _ => z₀ ^ 2 * (((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2) - z₀ ^ 2)

private def upa2x3Ker (x₀ y₀ z₀ : ℝ) (i j : Fin 3) (x y : ℝ) : ℝ :=
  upa2x3Num x₀ y₀ z₀ i j x y / ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2) ^ 3

private lemma continuous_upa2x3Ker {z₀ : ℝ} (hz : 0 < z₀) (x₀ y₀ : ℝ) (i j : Fin 3) :
    Continuous (fun p : ℝ × ℝ ↦ upa2x3Ker x₀ y₀ z₀ i j p.1 p.2) := by
  have hden : Continuous fun p : ℝ × ℝ ↦ ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 + z₀ ^ 2) ^ 3 :=
    (cont_upaR2 x₀ y₀ z₀).pow 3
  have hne : ∀ p : ℝ × ℝ, ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 + z₀ ^ 2) ^ 3 ≠ 0 :=
    fun p ↦ pow_ne_zero 3 (upaR2_pos hz x₀ y₀ p.1 p.2).ne'
  fin_cases i <;> fin_cases j <;> simp only [upa2x3Ker, upa2x3Num] <;>
    exact Continuous.div (by fun_prop) hden hne

private lemma upa2x3_doubleInt_entry (L_x L_y x₀ y₀ z₀ : ℝ) (i j : Fin 3) :
    upaDoubleInt2x3 L_x L_y x₀ y₀ z₀ i j =
      ((x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) / (4 * L_x * L_y)) *
        ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, upa2x3Ker x₀ y₀ z₀ i j x y := by
  fin_cases i <;> fin_cases j <;>
    simp [upaDoubleInt2x3_def, upa2x3Ker, upa2x3Num]

private lemma upa2x3_entry_sum_eq {z₀ : ℝ} (hz : 0 < z₀) (K M : ℕ) (Δ_T x₀ y₀ : ℝ)
    (i j : Fin 3) :
    normGramian K M 2 3 (by omega) (le_refl 3) Δ_T x₀ y₀ z₀ i j =
      ((∑ km : TxIdx K M,
          ((x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) /
            (((2 * K + 1 : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ))) *
          upa2x3Ker x₀ y₀ z₀ i j ((km.1.1 : ℝ) * Δ_T) ((km.2.1 : ℝ) * Δ_T) : ℝ) : ℂ) := by
  rw [normGramian_def, Matrix.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun km _ ↦ ?_
  have hsum : ∑ a : Fin 3, (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1 a) ^ 2 =
      ((km.1.1 : ℝ) * Δ_T - x₀) ^ 2 + ((km.2.1 : ℝ) * Δ_T - y₀) ^ 2 + z₀ ^ 2 := by
    rw [Fin.sum_univ_three]; simp [propVec_zero, propVec_one, propVec_two]
  have hr0 : ((km.1.1 : ℝ) * Δ_T - x₀) ^ 2 + ((km.2.1 : ℝ) * Δ_T - y₀) ^ 2 + z₀ ^ 2 ≠ 0 :=
    (upaR2_pos hz x₀ y₀ _ _).ne'
  rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have hc1 : ((((x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) /
      (((2 * K + 1 : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ) *
        distSq Δ_T x₀ y₀ z₀ km.1.1 km.2.1) : ℝ)) : ℂ) =
      (((x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) /
        (((2 * K + 1 : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        ((((((km.1.1 : ℝ) * Δ_T - x₀) ^ 2 +
          ((km.2.1 : ℝ) * Δ_T - y₀) ^ 2 + z₀ ^ 2)⁻¹ : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul, distSq_def]
    congr 1
    have hden1 : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hden2 : ((2 * M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hr0, hden1, hden2]
  rw [hc1, mul_assoc]
  set dx : ℝ := (km.1.1 : ℝ) * Δ_T - x₀
  set dy : ℝ := (km.2.1 : ℝ) * Δ_T - y₀
  have hdx : (km.1.1 : ℝ) * Δ_T - x₀ = dx := rfl
  have hdy : (km.2.1 : ℝ) * Δ_T - y₀ = dy := rfl
  have hsum' : ∑ a : Fin 3, propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1 a ^ 2 =
      dx ^ 2 + dy ^ 2 + z₀ ^ 2 := hsum
  have hr0' : dx ^ 2 + dy ^ 2 + z₀ ^ 2 ≠ 0 := hr0
  let p : Fin 3 → Fin 3 → ℝ := fun a b ↦
    (if a = b then 1 else 0) -
      (dx ^ 2 + dy ^ 2 + z₀ ^ 2)⁻¹ *
        (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1 a * propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1 b)
  have hp : ∀ a b : Fin 3,
      perpProj (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1) a b = (p a b : ℂ) := by
    intro a b
    simp only [p, perpProj_apply, unitOuter_apply, hsum']
    split_ifs <;> push_cast <;> ring
  have hmul : (polSubmatrix (by omega : 2 ≤ 3) (le_refl 3)
        (perpProj (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1)) *
      (polSubmatrix (by omega : 2 ≤ 3) (le_refl 3)
        (perpProj (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1)))ᴴ) i j =
      ((p i 0 * p j 0 + p i 1 * p j 1 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hc0 : Fin.castLE (by omega : 2 ≤ 3) 0 = 0 := rfl
    have hc1' : Fin.castLE (by omega : 2 ≤ 3) 1 = 1 := rfl
    simp only [Matrix.conjTranspose_apply, polSubmatrix_apply, Fin.castLE_rfl, id_eq,
      hc0, hc1', hp, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [hmul]
  simp only [← Complex.ofReal_mul, Complex.ofReal_inj, upa2x3Ker, upa2x3Num, hdx, hdy]
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp [p, hdx, hdy] <;>
    field_simp [hr0'] <;> ring

/-- Proposition 3 (`prop:UPA3x3`): convergence of the `3 × 3` normalized UPA Gramian to
`\overline{W}^{3×3}`. -/
theorem tendsto_normGramian_upaAsymGram3x3 {α : Type*} {l : Filter α} {K M : α → ℕ}
    {Δ : α → ℝ} {L_x L_y x₀ y₀ z₀ : ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y)
    (hz : 0 < z₀) (hK : Tendsto K l atTop) (hM : Tendsto M l atTop)
    (hΔ : Tendsto Δ l (𝓝 0)) (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) :
    Tendsto (fun a ↦ normGramian (K a) (M a) 3 3 (le_refl 3) (le_refl 3)
        (Δ a) x₀ y₀ z₀) l (𝓝 (upaAsymGram3x3 L_x L_y x₀ y₀ z₀)) := by
  refine tendsto_matrix_of_entrywise fun i j ↦ ?_
  rw [← upaDoubleInt3x3_eq_upaAsymGram3x3 hLx_pos hLy_pos hz x₀ y₀,
    Matrix.map_apply, upa3x3_doubleInt_entry]
  simp_rw [upa3x3_entry_sum_eq hz]
  exact tendsto_complex_of_real
    (tendsto_upaRiemann_scalar hLx_pos hLy_pos hK hM hΔ hLx hLy (continuous_upa3x3Ker hz x₀ y₀ i j))

/-- Convergence of the `rPol ≤ 3` receive submatrix of the `3 × 3` UPA Gramian. -/
theorem tendsto_polSubmatrix_normGramian_upaAsymGram3x3 {α : Type*} {l : Filter α}
    {K M : α → ℕ} {Δ : α → ℝ} (rPol : ℕ) (hr : rPol ≤ 3) {L_x L_y x₀ y₀ z₀ : ℝ}
    (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y) (hz : 0 < z₀)
    (hK : Tendsto K l atTop) (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) :
    Tendsto (fun a ↦ normGramian (K a) (M a) 3 rPol (le_refl 3) hr (Δ a) x₀ y₀ z₀) l
      (𝓝 (polSubmatrix hr hr (upaAsymGram3x3 L_x L_y x₀ y₀ z₀))) := by
  refine tendsto_matrix_of_entrywise fun i j ↦ ?_
  have hrew : ∀ a, normGramian (K a) (M a) 3 rPol (le_refl 3) hr (Δ a) x₀ y₀ z₀ =
      polSubmatrix hr hr (normGramian (K a) (M a) 3 3 (le_refl 3) (le_refl 3)
        (Δ a) x₀ y₀ z₀) := fun a ↦
    normGramian_eq_polSubmatrix (K a) (M a) 3 rPol (le_refl 3) hr (Δ a) x₀ y₀ z₀
  simp only [hrew, polSubmatrix_apply]
  exact (continuous_apply (Fin.castLE hr j)).continuousAt.tendsto.comp
    ((continuous_apply (Fin.castLE hr i)).continuousAt.tendsto.comp
      (tendsto_normGramian_upaAsymGram3x3 hLx_pos hLy_pos hz hK hM hΔ hLx hLy))

/-- Proposition 4 (`prop:UPA2x3`, singularity-free form): convergence of the `2 × 3` normalized
UPA Gramian to `upaAsymGram2x3Smooth` for all `(x₀, y₀) ∈ ℝ²`, `z₀ > 0`. -/
theorem tendsto_normGramian_upaAsymGram2x3Smooth {α : Type*} {l : Filter α} {K M : α → ℕ}
    {Δ : α → ℝ} {L_x L_y x₀ y₀ z₀ : ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y)
    (hz : 0 < z₀) (hK : Tendsto K l atTop) (hM : Tendsto M l atTop)
    (hΔ : Tendsto Δ l (𝓝 0)) (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) :
    Tendsto (fun a ↦ normGramian (K a) (M a) 2 3 (by omega) (le_refl 3)
        (Δ a) x₀ y₀ z₀) l (𝓝 (upaAsymGram2x3Smooth L_x L_y x₀ y₀ z₀)) := by
  refine tendsto_matrix_of_entrywise fun i j ↦ ?_
  rw [← upaDoubleInt2x3_eq_upaAsymGram2x3Smooth hLx_pos hLy_pos hz x₀ y₀,
    Matrix.map_apply, upa2x3_doubleInt_entry]
  simp_rw [upa2x3_entry_sum_eq hz]
  exact tendsto_complex_of_real
    (tendsto_upaRiemann_scalar hLx_pos hLy_pos hK hM hΔ hLx hLy (continuous_upa2x3Ker hz x₀ y₀ i j))

/-- Convergence of the `rPol ≤ 3` receive submatrix of the `2 × 3` UPA Gramian to
`polSubmatrix hr hr (upaAsymGram2x3Smooth ...)`. -/
theorem tendsto_polSubmatrix_normGramian_upaAsymGram2x3Smooth {α : Type*} {l : Filter α}
    {K M : α → ℕ} {Δ : α → ℝ} (rPol : ℕ) (hr : rPol ≤ 3) {L_x L_y x₀ y₀ z₀ : ℝ}
    (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y) (hz : 0 < z₀)
    (hK : Tendsto K l atTop) (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) :
    Tendsto (fun a ↦ normGramian (K a) (M a) 2 rPol (by omega) hr (Δ a) x₀ y₀ z₀) l
      (𝓝 (polSubmatrix hr hr (upaAsymGram2x3Smooth L_x L_y x₀ y₀ z₀))) := by
  refine tendsto_matrix_of_entrywise fun i j ↦ ?_
  have hrew : ∀ a, normGramian (K a) (M a) 2 rPol (by omega) hr (Δ a) x₀ y₀ z₀ =
      polSubmatrix hr hr (normGramian (K a) (M a) 2 3 (by omega) (le_refl 3)
        (Δ a) x₀ y₀ z₀) := fun a ↦
    normGramian_eq_polSubmatrix (K a) (M a) 2 rPol (by omega) hr (Δ a) x₀ y₀ z₀
  simp only [hrew, polSubmatrix_apply]
  exact (continuous_apply (Fin.castLE hr j)).continuousAt.tendsto.comp
    ((continuous_apply (Fin.castLE hr i)).continuousAt.tendsto.comp
      (tendsto_normGramian_upaAsymGram2x3Smooth hLx_pos hLy_pos hz hK hM hΔ hLx hLy))

/-- Proposition 4 (`prop:UPA2x3`, literal form): convergence of `normGramian` to `upaAsymGram2x3`
off the edge planes `x₀ = ±L_x`, `y₀ = ±L_y`. -/
theorem tendsto_normGramian_upaAsymGram2x3 {α : Type*} {l : Filter α} {K M : α → ℕ}
    {Δ : α → ℝ} {L_x L_y x₀ y₀ z₀ : ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y)
    (hz : 0 < z₀) (hxP : x₀ ≠ L_x) (hxM : x₀ ≠ -L_x) (hyP : y₀ ≠ L_y) (hyM : y₀ ≠ -L_y)
    (hK : Tendsto K l atTop) (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) :
    Tendsto (fun a ↦ normGramian (K a) (M a) 2 3 (by omega) (le_refl 3)
        (Δ a) x₀ y₀ z₀) l (𝓝 (upaAsymGram2x3 L_x L_y x₀ y₀ z₀)) := by
  rw [← upaAsymGram2x3Smooth_eq_upaAsymGram2x3 hz hxP hxM hyP hyM]
  exact tendsto_normGramian_upaAsymGram2x3Smooth hLx_pos hLy_pos hz hK hM hΔ hLx hLy

end UPAConvergence

/-! ### 2. Hermitianity and Positive Definiteness of UPA Asymptotic Gramians -/

section UPAPosDef

private lemma real_symm_mat3_isHermitian (a00 a01 a02 a11 a12 a22 : ℝ) :
    (Matrix.of ![![(a00 : ℂ), (a01 : ℂ), (a02 : ℂ)],
      ![(a01 : ℂ), (a11 : ℂ), (a12 : ℂ)],
      ![(a02 : ℂ), (a12 : ℂ), (a22 : ℂ)]]).IsHermitian := by
  ext i j
  dsimp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `\overline{W}^{3×3}` is Hermitian for all `(L_x, L_y, x₀, y₀, z₀)`. -/
theorem upaAsymGram3x3_isHermitian (L_x L_y x₀ y₀ z₀ : ℝ) :
    (upaAsymGram3x3 L_x L_y x₀ y₀ z₀).IsHermitian :=
  upaAsymGram3x3_def L_x L_y x₀ y₀ z₀ ▸ real_symm_mat3_isHermitian _ _ _ _ _ _

/-- Singularity-free `\overline{W}^{2×3}` is Hermitian for all `(L_x, L_y, x₀, y₀, z₀)`. -/
theorem upaAsymGram2x3Smooth_isHermitian (L_x L_y x₀ y₀ z₀ : ℝ) :
    (upaAsymGram2x3Smooth L_x L_y x₀ y₀ z₀).IsHermitian :=
  upaAsymGram2x3Smooth_def L_x L_y x₀ y₀ z₀ ▸ real_symm_mat3_isHermitian _ _ _ _ _ _

/-- Literal `\overline{W}^{2×3}` is Hermitian for all `(L_x, L_y, x₀, y₀, z₀)`. -/
theorem upaAsymGram2x3_isHermitian (L_x L_y x₀ y₀ z₀ : ℝ) :
    (upaAsymGram2x3 L_x L_y x₀ y₀ z₀).IsHermitian :=
  upaAsymGram2x3_def L_x L_y x₀ y₀ z₀ ▸ real_symm_mat3_isHermitian _ _ _ _ _ _

private lemma integral_fin3_sum (a b : ℝ) (f : Fin 3 → ℝ → ℝ)
    (hf : ∀ i, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i : Fin 3, f i x = ∑ i : Fin 3, ∫ x in a..b, f i x := by
  simp only [Fin.sum_univ_three]
  rw [intervalIntegral.integral_add ((hf 0).add (hf 1)) (hf 2),
    intervalIntegral.integral_add (hf 0) (hf 1)]

private lemma quadForm_of_realSymm_doubleInt {L_x L_y c : ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : M.IsHermitian)
    (K : Fin 3 → Fin 3 → ℝ → ℝ → ℝ)
    (hK_cont : ∀ i j, Continuous (fun p : ℝ × ℝ ↦ K i j p.1 p.2))
    (hM_eq : ∀ i j, M i j = ((c * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, K i j x y : ℝ) : ℂ))
    (v : Fin 3 → ℂ) :
    star v ⬝ᵥ M.mulVec v =
      ((c * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y,
        ∑ i : Fin 3, ∑ j : Fin 3, (star (v i) * v j).re * K i j x y : ℝ) : ℂ) := by
  have hI_y : ∀ x (i j : Fin 3), IntervalIntegrable (fun y ↦ K i j x y) volume (-L_y) L_y :=
    fun x i j ↦ ((hK_cont i j).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hI_x : ∀ i j : Fin 3,
      IntervalIntegrable (fun x ↦ ∫ y in (-L_y)..L_y, K i j x y) volume (-L_x) L_x :=
    fun i j ↦ (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hK_cont i j) (-L_y) L_y).intervalIntegrable _ _
  have hre_quad : (star v ⬝ᵥ M.mulVec v).re =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (star (v i) * v j).re * (c * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, K i j x y) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM_eq i j]
    have hcomm : star (v i) * (((c * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, K i j x y : ℝ) : ℂ) *
        v j) =
        ((c * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, K i j x y : ℝ) : ℂ) * (star (v i) * v j) := by
      ring
    change (star (v i) * (((c * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, K i j x y : ℝ) : ℂ) *
      v j)).re = _
    rw [hcomm, Complex.re_ofReal_mul, mul_comm]
  have him_quad : (star v ⬝ᵥ M.mulVec v).im = 0 := by
    have hconj : star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_sum, star_mul,
        Pi.star_apply, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : star (M j i) = M i j :=
        congrArg (fun N : Matrix (Fin 3) (Fin 3) ℂ ↦ N i j) hH.eq
      rw [hij, mul_assoc]
    exact Complex.conj_eq_iff_im.mp hconj
  have hsum_x : ∑ i : Fin 3, ∑ j : Fin 3,
        (star (v i) * v j).re * (c * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, K i j x y) =
      c * ∫ x in (-L_x)..L_x, ∑ i : Fin 3, ∑ j : Fin 3,
        (star (v i) * v j).re * ∫ y in (-L_y)..L_y, K i j x y := by
    simp_rw [show ∀ (i j : Fin 3),
        (star (v i) * v j).re * (c * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, K i j x y) =
          c * ∫ x in (-L_x)..L_x,
            (star (v i) * v j).re * ∫ y in (-L_y)..L_y, K i j x y from fun i j ↦ by
      rw [intervalIntegral.integral_const_mul]; ring, ← Finset.mul_sum]
    congr 1
    have hinner : ∀ i : Fin 3,
        ∑ j : Fin 3, ∫ x in (-L_x)..L_x,
          (star (v i) * v j).re * ∫ y in (-L_y)..L_y, K i j x y =
          ∫ x in (-L_x)..L_x, ∑ j : Fin 3,
            (star (v i) * v j).re * ∫ y in (-L_y)..L_y, K i j x y := fun i ↦
      (integral_fin3_sum (-L_x) L_x _ fun j ↦ (hI_x i j).const_mul _).symm
    simp_rw [hinner]
    exact (integral_fin3_sum (-L_x) L_x _ fun i ↦ by
      simp only [Fin.sum_univ_three]
      exact (((hI_x i 0).const_mul _).add ((hI_x i 1).const_mul _)).add
        ((hI_x i 2).const_mul _)).symm
  have hsum_y : ∀ x, ∑ i : Fin 3, ∑ j : Fin 3,
        (star (v i) * v j).re * ∫ y in (-L_y)..L_y, K i j x y =
      ∫ y in (-L_y)..L_y, ∑ i : Fin 3, ∑ j : Fin 3, (star (v i) * v j).re * K i j x y := by
    intro x
    have hinner : ∀ i : Fin 3,
        ∑ j : Fin 3, (star (v i) * v j).re * ∫ y in (-L_y)..L_y, K i j x y =
          ∫ y in (-L_y)..L_y, ∑ j : Fin 3, (star (v i) * v j).re * K i j x y := by
      intro i
      simp_rw [← intervalIntegral.integral_const_mul]
      exact (integral_fin3_sum (-L_y) L_y _ fun j ↦ (hI_y x i j).const_mul _).symm
    simp_rw [hinner]
    exact (integral_fin3_sum (-L_y) L_y _ fun i ↦ by
      simp only [Fin.sum_univ_three]
      exact (((hI_y x i 0).const_mul _).add ((hI_y x i 1).const_mul _)).add
        ((hI_y x i 2).const_mul _)).symm
  apply Complex.ext
  · rw [hre_quad, Complex.ofReal_re, hsum_x]
    congr 1
    exact intervalIntegral.integral_congr fun x _ ↦ hsum_y x
  · rw [him_quad, Complex.ofReal_im]

private lemma normSq_triple_expand (c0 c1 c2 : ℝ) (v : Fin 3 → ℂ) :
    ‖(c0 : ℂ) * v 0 + (c1 : ℂ) * v 1 + (c2 : ℂ) * v 2‖ ^ 2 =
      c0 ^ 2 * (star (v 0) * v 0).re + c1 ^ 2 * (star (v 1) * v 1).re +
      c2 ^ 2 * (star (v 2) * v 2).re +
      (c0 * c1) * (star (v 0) * v 1).re + (c0 * c1) * (star (v 1) * v 0).re +
      (c0 * c2) * (star (v 0) * v 2).re + (c0 * c2) * (star (v 2) * v 0).re +
      (c1 * c2) * (star (v 1) * v 2).re + (c1 * c2) * (star (v 2) * v 1).re := by
  have h10 : (star (v 1) * v 0).re = (star (v 0) * v 1).re := by
    have : star (v 1) * v 0 = star (star (v 0) * v 1) := by simp [mul_comm]
    rw [this, Complex.star_def, Complex.conj_re]
  have h20 : (star (v 2) * v 0).re = (star (v 0) * v 2).re := by
    have : star (v 2) * v 0 = star (star (v 0) * v 2) := by simp [mul_comm]
    rw [this, Complex.star_def, Complex.conj_re]
  have h21 : (star (v 2) * v 1).re = (star (v 1) * v 2).re := by
    have : star (v 2) * v 1 = star (star (v 1) * v 2) := by simp [mul_comm]
    rw [this, Complex.star_def, Complex.conj_re]
  have hsq : ∀ z : ℂ, (star z * z).re = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    simp; ring
  have hre : ∀ z w : ℂ, (star z * w).re = z.re * w.re + z.im * w.im := fun z w ↦ by
    simp
  rw [Complex.sq_norm, Complex.normSq_apply, h10, h20, h21, hsq (v 0), hsq (v 1), hsq (v 2),
    hre (v 0) (v 1), hre (v 0) (v 2), hre (v 1) (v 2)]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im]
  ring

private def upaCol0 (x₀ y₀ z₀ x y : ℝ) (v : Fin 3 → ℂ) : ℂ :=
  (((y - y₀) ^ 2 + z₀ ^ 2 : ℝ) : ℂ) * v 0 +
    (((-((x - x₀) * (y - y₀)) : ℝ) : ℂ) * v 1) +
    (((z₀ * (x - x₀) : ℝ) : ℂ) * v 2)

private def upaCol1 (x₀ y₀ z₀ x y : ℝ) (v : Fin 3 → ℂ) : ℂ :=
  (((-((x - x₀) * (y - y₀)) : ℝ) : ℂ) * v 0) +
    ((((x - x₀) ^ 2 + z₀ ^ 2 : ℝ) : ℂ) * v 1) +
    (((z₀ * (y - y₀) : ℝ) : ℂ) * v 2)

private def upaCol2 (x₀ y₀ z₀ x y : ℝ) (v : Fin 3 → ℂ) : ℂ :=
  (((z₀ * (x - x₀) : ℝ) : ℂ) * v 0) +
    (((z₀ * (y - y₀) : ℝ) : ℂ) * v 1) +
    ((((x - x₀) ^ 2 + (y - y₀) ^ 2 : ℝ) : ℂ) * v 2)

private lemma upa2x3_integrand_eq_sum_normSq {z₀ : ℝ} (x₀ y₀ x y : ℝ) (v : Fin 3 → ℂ) :
    (∑ i : Fin 3, ∑ j : Fin 3, (star (v i) * v j).re * upa2x3Ker x₀ y₀ z₀ i j x y) =
      (‖upaCol0 x₀ y₀ z₀ x y v‖ ^ 2 + ‖upaCol1 x₀ y₀ z₀ x y v‖ ^ 2) /
        ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2) ^ 3 := by
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    upa2x3Ker, upa2x3Num, upaCol0, upaCol1]
  rw [normSq_triple_expand, normSq_triple_expand]
  ring

private lemma upa3x3_integrand_eq_sum_normSq {z₀ : ℝ} (hz : 0 < z₀) (x₀ y₀ x y : ℝ)
    (v : Fin 3 → ℂ) :
    (∑ i : Fin 3, ∑ j : Fin 3, (star (v i) * v j).re * upa3x3Ker x₀ y₀ z₀ i j x y) =
      (‖upaCol0 x₀ y₀ z₀ x y v‖ ^ 2 + ‖upaCol1 x₀ y₀ z₀ x y v‖ ^ 2 +
          ‖upaCol2 x₀ y₀ z₀ x y v‖ ^ 2) /
        ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2) ^ 3 := by
  have hr2 : (x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := (upaR2_pos hz x₀ y₀ x y).ne'
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    upa3x3Ker, upa3x3Num, upaCol0, upaCol1, upaCol2]
  rw [normSq_triple_expand, normSq_triple_expand, normSq_triple_expand]
  field_simp [hr2]; ring

private lemma upaCols_ne_zero_of_ne {L_x z₀ : ℝ} (hLx : 0 < L_x) (hz : 0 < z₀)
    (x₀ y₀ : ℝ) {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    ∃ x ∈ Icc (-L_x) L_x, 0 < ‖upaCol0 x₀ y₀ z₀ x 0 v‖ ^ 2 + ‖upaCol1 x₀ y₀ z₀ x 0 v‖ ^ 2 := by
  by_contra h
  push Not at h
  have h00 : upaCol0 x₀ y₀ z₀ 0 0 v = 0 := by
    have hp := h 0 ⟨by linarith, by linarith⟩
    have hle : ‖upaCol0 x₀ y₀ z₀ 0 0 v‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖upaCol1 x₀ y₀ z₀ 0 0 v‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have h10 : upaCol1 x₀ y₀ z₀ 0 0 v = 0 := by
    have hp := h 0 ⟨by linarith, by linarith⟩
    have hle : ‖upaCol1 x₀ y₀ z₀ 0 0 v‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖upaCol0 x₀ y₀ z₀ 0 0 v‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have h0L : upaCol0 x₀ y₀ z₀ (L_x / 2) 0 v = 0 := by
    have hp := h (L_x / 2) ⟨by linarith, by linarith⟩
    have hle : ‖upaCol0 x₀ y₀ z₀ (L_x / 2) 0 v‖ ^ 2 ≤ 0 := by
      linarith [sq_nonneg ‖upaCol1 x₀ y₀ z₀ (L_x / 2) 0 v‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have h1L : upaCol1 x₀ y₀ z₀ (L_x / 2) 0 v = 0 := by
    have hp := h (L_x / 2) ⟨by linarith, by linarith⟩
    have hle : ‖upaCol1 x₀ y₀ z₀ (L_x / 2) 0 v‖ ^ 2 ≤ 0 := by
      linarith [sq_nonneg ‖upaCol0 x₀ y₀ z₀ (L_x / 2) 0 v‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have hcomb : ∀ x : ℝ, upaCol0 x₀ y₀ z₀ x 0 v = 0 → upaCol1 x₀ y₀ z₀ x 0 v = 0 →
      (z₀ : ℂ) * v 0 + ((x - x₀ : ℝ) : ℂ) * v 2 = 0 ∧
        (z₀ : ℂ) * v 1 + ((-y₀ : ℝ) : ℂ) * v 2 = 0 := by
    intro x hc0 hc1
    dsimp only [upaCol0, upaCol1] at hc0 hc1
    set u : ℝ := x - x₀
    set w : ℝ := 0 - y₀
    set r2 : ℝ := u ^ 2 + w ^ 2 + z₀ ^ 2
    have hr2 : r2 ≠ 0 := by positivity
    have hcoeff : ((z₀ * r2 : ℝ) : ℂ) * ((z₀ : ℂ) * v 0 + (u : ℂ) * v 2) =
        (((z₀ ^ 2 + u ^ 2 : ℝ) : ℂ) *
          ((((w ^ 2 + z₀ ^ 2 : ℝ) : ℂ) * v 0 + ((-(u * w) : ℝ) : ℂ) * v 1 +
            ((z₀ * u : ℝ) : ℂ) * v 2)) +
          ((u * w : ℝ) : ℂ) *
          ((((-(u * w) : ℝ) : ℂ) * v 0 + ((u ^ 2 + z₀ ^ 2 : ℝ) : ℂ) * v 1 +
            ((z₀ * w : ℝ) : ℂ) * v 2))) := by
      dsimp only [r2]; push_cast; ring
    have hcoeff1 : ((z₀ * r2 : ℝ) : ℂ) * ((z₀ : ℂ) * v 1 + (w : ℂ) * v 2) =
        ((u * w : ℝ) : ℂ) *
          ((((w ^ 2 + z₀ ^ 2 : ℝ) : ℂ) * v 0 + ((-(u * w) : ℝ) : ℂ) * v 1 +
            ((z₀ * u : ℝ) : ℂ) * v 2)) +
          (((z₀ ^ 2 + w ^ 2 : ℝ) : ℂ) *
          ((((-(u * w) : ℝ) : ℂ) * v 0 + ((u ^ 2 + z₀ ^ 2 : ℝ) : ℂ) * v 1 +
            ((z₀ * w : ℝ) : ℂ) * v 2))) := by
      dsimp only [r2]; push_cast; ring
    have hc0' : (((w ^ 2 + z₀ ^ 2 : ℝ) : ℂ) * v 0 + ((-(u * w) : ℝ) : ℂ) * v 1 +
        ((z₀ * u : ℝ) : ℂ) * v 2) = 0 := by
      simpa only [u, w] using hc0
    have hc1' : (((-(u * w) : ℝ) : ℂ) * v 0 + ((u ^ 2 + z₀ ^ 2 : ℝ) : ℂ) * v 1 +
        ((z₀ * w : ℝ) : ℂ) * v 2) = 0 := by
      simpa only [u, w] using hc1
    rw [hc0', hc1', mul_zero, mul_zero, add_zero] at hcoeff hcoeff1
    have hzr2 : ((z₀ * r2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hz.ne' hr2)
    have e0 := (mul_eq_zero.mp hcoeff).resolve_left hzr2
    have e1 := (mul_eq_zero.mp hcoeff1).resolve_left hzr2
    exact ⟨by simpa only [u] using e0, by simpa only [w, zero_sub] using e1⟩
  obtain ⟨e00, e10⟩ := hcomb 0 h00 h10
  obtain ⟨e0L, _⟩ := hcomb (L_x / 2) h0L h1L
  have hv2 : v 2 = 0 := by
    have hsub : ((L_x / 2 : ℝ) : ℂ) * v 2 = 0 := by
      calc ((L_x / 2 : ℝ) : ℂ) * v 2
          = ((z₀ : ℂ) * v 0 + ((L_x / 2 - x₀ : ℝ) : ℂ) * v 2) -
              ((z₀ : ℂ) * v 0 + ((0 - x₀ : ℝ) : ℂ) * v 2) := by push_cast; ring
        _ = 0 := by rw [e0L, e00, sub_zero]
    exact (mul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))
  have hv0 : v 0 = 0 := by
    rw [hv2, mul_zero, add_zero] at e00
    exact (mul_eq_zero.mp e00).resolve_left (Complex.ofReal_ne_zero.mpr hz.ne')
  have hv1 : v 1 = 0 := by
    rw [hv2, mul_zero, add_zero] at e10
    exact (mul_eq_zero.mp e10).resolve_left (Complex.ofReal_ne_zero.mpr hz.ne')
  exact hv (funext fun i ↦ by fin_cases i <;> simp [hv0, hv1, hv2])

private lemma double_integral_pos_of_nonneg_continuous {L_x L_y : ℝ} (hLx : 0 < L_x)
    (hLy : 0 < L_y) {f : ℝ → ℝ → ℝ} (hf_cont : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2))
    (hf_nonneg : ∀ x y, 0 ≤ f x y)
    (hpos : ∃ x ∈ Icc (-L_x) L_x, 0 < f x 0) :
    0 < ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, f x y := by
  obtain ⟨x₁, hx₁, hfx₁⟩ := hpos
  let g : ℝ → ℝ := fun x ↦ ∫ y in (-L_y)..L_y, f x y
  have hg_cont : Continuous g :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_cont (-L_y) L_y
  have hg_nonneg : ∀ x ∈ Ioc (-L_x) L_x, 0 ≤ g x := fun x _ ↦
    intervalIntegral.integral_nonneg (by linarith) fun y _ ↦ hf_nonneg x y
  have hg_pos : 0 < g x₁ :=
    intervalIntegral.integral_pos (by linarith)
      ((hf_cont.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (fun y _ ↦ hf_nonneg x₁ y) ⟨0, ⟨by linarith, by linarith⟩, hfx₁⟩
  exact intervalIntegral.integral_pos (by linarith) hg_cont.continuousOn hg_nonneg ⟨x₁, hx₁, hg_pos⟩

/-- `\overline{W}^{2×3}` (singularity-free form `upaAsymGram2x3Smooth`) is positive definite
whenever `0 < L_x`, `0 < L_y`, `0 < z₀`. -/
theorem upaAsymGram2x3Smooth_posDef {L_x L_y z₀ : ℝ} (hLx : 0 < L_x) (hLy : 0 < L_y)
    (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    (upaAsymGram2x3Smooth L_x L_y x₀ y₀ z₀).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (upaAsymGram2x3Smooth_isHermitian L_x L_y x₀ y₀ z₀) fun v hv ↦ ?_
  have hM : ∀ i j, upaAsymGram2x3Smooth L_x L_y x₀ y₀ z₀ i j =
      (((x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) / (4 * L_x * L_y) *
        ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, upa2x3Ker x₀ y₀ z₀ i j x y : ℝ) : ℂ) := by
    intro i j
    rw [← upaDoubleInt2x3_eq_upaAsymGram2x3Smooth hLx hLy hz x₀ y₀, Matrix.map_apply,
      upa2x3_doubleInt_entry]
  rw [quadForm_of_realSymm_doubleInt (upaAsymGram2x3Smooth_isHermitian L_x L_y x₀ y₀ z₀)
    (upa2x3Ker x₀ y₀ z₀) (continuous_upa2x3Ker hz x₀ y₀) hM v, Complex.zero_lt_real]
  simp_rw [upa2x3_integrand_eq_sum_normSq]
  have hcont : Continuous fun p : ℝ × ℝ ↦
      (‖upaCol0 x₀ y₀ z₀ p.1 p.2 v‖ ^ 2 + ‖upaCol1 x₀ y₀ z₀ p.1 p.2 v‖ ^ 2) /
        ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 + z₀ ^ 2) ^ 3 := by
    refine Continuous.div ?_ ((cont_upaR2 x₀ y₀ z₀).pow 3)
      fun p ↦ pow_ne_zero 3 (upaR2_pos hz x₀ y₀ p.1 p.2).ne'
    have hc0 : Continuous fun p : ℝ × ℝ ↦ upaCol0 x₀ y₀ z₀ p.1 p.2 v := by
      dsimp only [upaCol0]; fun_prop
    have hc1 : Continuous fun p : ℝ × ℝ ↦ upaCol1 x₀ y₀ z₀ p.1 p.2 v := by
      dsimp only [upaCol1]; fun_prop
    exact (hc0.norm.pow 2).add (hc1.norm.pow 2)
  refine mul_pos (by positivity) (double_integral_pos_of_nonneg_continuous hLx hLy hcont
    (fun x y ↦ div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg (by positivity) 3))
    ?_)
  obtain ⟨x₁, hx₁, hx₁_pos⟩ := upaCols_ne_zero_of_ne hLx hz x₀ y₀ hv
  exact ⟨x₁, hx₁, div_pos hx₁_pos (pow_pos (upaR2_pos hz x₀ y₀ x₁ 0) 3)⟩

/-- Literal `\overline{W}^{2×3}` (`upaAsymGram2x3`) is positive definite off `x₀ = ±L_x`,
`y₀ = ±L_y` whenever `0 < L_x`, `0 < L_y`, `0 < z₀`. -/
theorem upaAsymGram2x3_posDef {L_x L_y z₀ : ℝ} (hLx : 0 < L_x) (hLy : 0 < L_y) (hz : 0 < z₀)
    {x₀ y₀ : ℝ} (hxP : x₀ ≠ L_x) (hxM : x₀ ≠ -L_x) (hyP : y₀ ≠ L_y) (hyM : y₀ ≠ -L_y) :
    (upaAsymGram2x3 L_x L_y x₀ y₀ z₀).PosDef := by
  rw [← upaAsymGram2x3Smooth_eq_upaAsymGram2x3 hz hxP hxM hyP hyM]
  exact upaAsymGram2x3Smooth_posDef hLx hLy hz x₀ y₀

/-- `\overline{W}^{3×3}` (`upaAsymGram3x3`) is positive definite whenever `0 < L_x`, `0 < L_y`,
`0 < z₀`. -/
theorem upaAsymGram3x3_posDef {L_x L_y z₀ : ℝ} (hLx : 0 < L_x) (hLy : 0 < L_y) (hz : 0 < z₀)
    (x₀ y₀ : ℝ) :
    (upaAsymGram3x3 L_x L_y x₀ y₀ z₀).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (upaAsymGram3x3_isHermitian L_x L_y x₀ y₀ z₀) fun v hv ↦ ?_
  have hM : ∀ i j, upaAsymGram3x3 L_x L_y x₀ y₀ z₀ i j =
      (((x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) / (4 * L_x * L_y) *
        ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, upa3x3Ker x₀ y₀ z₀ i j x y : ℝ) : ℂ) := by
    intro i j
    rw [← upaDoubleInt3x3_eq_upaAsymGram3x3 hLx hLy hz x₀ y₀, Matrix.map_apply,
      upa3x3_doubleInt_entry]
  rw [quadForm_of_realSymm_doubleInt (upaAsymGram3x3_isHermitian L_x L_y x₀ y₀ z₀)
    (upa3x3Ker x₀ y₀ z₀) (continuous_upa3x3Ker hz x₀ y₀) hM v, Complex.zero_lt_real]
  simp_rw [upa3x3_integrand_eq_sum_normSq hz]
  have hcont : Continuous fun p : ℝ × ℝ ↦
      (‖upaCol0 x₀ y₀ z₀ p.1 p.2 v‖ ^ 2 + ‖upaCol1 x₀ y₀ z₀ p.1 p.2 v‖ ^ 2 +
          ‖upaCol2 x₀ y₀ z₀ p.1 p.2 v‖ ^ 2) /
        ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 + z₀ ^ 2) ^ 3 := by
    refine Continuous.div ?_ ((cont_upaR2 x₀ y₀ z₀).pow 3)
      fun p ↦ pow_ne_zero 3 (upaR2_pos hz x₀ y₀ p.1 p.2).ne'
    have hc0 : Continuous fun p : ℝ × ℝ ↦ upaCol0 x₀ y₀ z₀ p.1 p.2 v := by
      dsimp only [upaCol0]; fun_prop
    have hc1 : Continuous fun p : ℝ × ℝ ↦ upaCol1 x₀ y₀ z₀ p.1 p.2 v := by
      dsimp only [upaCol1]; fun_prop
    have hc2 : Continuous fun p : ℝ × ℝ ↦ upaCol2 x₀ y₀ z₀ p.1 p.2 v := by
      dsimp only [upaCol2]; fun_prop
    exact ((hc0.norm.pow 2).add (hc1.norm.pow 2)).add (hc2.norm.pow 2)
  refine mul_pos (by positivity) (double_integral_pos_of_nonneg_continuous hLx hLy hcont
    (fun x y ↦ div_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (pow_nonneg (by positivity) 3)) ?_)
  obtain ⟨x₁, hx₁, hx₁_pos⟩ := upaCols_ne_zero_of_ne hLx hz x₀ y₀ hv
  refine ⟨x₁, hx₁, div_pos ?_ (pow_pos (upaR2_pos hz x₀ y₀ x₁ 0) 3)⟩
  linarith [sq_nonneg ‖upaCol2 x₀ y₀ z₀ x₁ 0 v‖]

/-- Upper-left `rPol × rPol` corner of `upaAsymGram3x3` is positive definite. -/
theorem polSubmatrix_upaAsymGram3x3_posDef (rPol : ℕ) (hr : rPol ≤ 3) {L_x L_y z₀ : ℝ}
    (hLx : 0 < L_x) (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    (polSubmatrix hr hr (upaAsymGram3x3 L_x L_y x₀ y₀ z₀)).PosDef := by
  rw [polSubmatrix_def]
  exact (upaAsymGram3x3_posDef hLx hLy hz x₀ y₀).submatrix (Fin.castLE_injective hr)

/-- Upper-left `rPol × rPol` corner of `upaAsymGram2x3Smooth` is positive definite. -/
theorem polSubmatrix_upaAsymGram2x3Smooth_posDef (rPol : ℕ) (hr : rPol ≤ 3) {L_x L_y z₀ : ℝ}
    (hLx : 0 < L_x) (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    (polSubmatrix hr hr (upaAsymGram2x3Smooth L_x L_y x₀ y₀ z₀)).PosDef := by
  rw [polSubmatrix_def]
  exact (upaAsymGram2x3Smooth_posDef hLx hLy hz x₀ y₀).submatrix (Fin.castLE_injective hr)

/-- Upper-left `rPol × rPol` corner of literal `upaAsymGram2x3` is positive definite off
`x₀ = ±L_x`, `y₀ = ±L_y`. -/
theorem polSubmatrix_upaAsymGram2x3_posDef (rPol : ℕ) (hr : rPol ≤ 3) {L_x L_y z₀ : ℝ}
    (hLx : 0 < L_x) (hLy : 0 < L_y) (hz : 0 < z₀) {x₀ y₀ : ℝ}
    (hxP : x₀ ≠ L_x) (hxM : x₀ ≠ -L_x) (hyP : y₀ ≠ L_y) (hyM : y₀ ≠ -L_y) :
    (polSubmatrix hr hr (upaAsymGram2x3 L_x L_y x₀ y₀ z₀)).PosDef := by
  rw [polSubmatrix_def]
  exact (upaAsymGram2x3_posDef hLx hLy hz hxP hxM hyP hyM).submatrix (Fin.castLE_injective hr)

end UPAPosDef

/-! ### 3. Spectral, Waterfilling Capacity, High-SNR, and Scaling Results -/

section SpectralAndScaling

/-- Eigenvalue convergence for UPA `3 × 3` normalized Gramian (`prop:UPA3x3`). -/
theorem tendsto_eigenvalues₀_normGramian_upa3x3 {α : Type*} {l : Filter α} {K M : α → ℕ}
    {Δ : α → ℝ} {L_x L_y x₀ y₀ z₀ : ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y)
    (hz : 0 < z₀) (hK : Tendsto K l atTop) (hM : Tendsto M l atTop)
    (hΔ : Tendsto Δ l (𝓝 0)) (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) :
    Tendsto (fun a ↦ (normGramian_posSemidef (K a) (M a) 3 3 (le_refl 3) (le_refl 3)
        (Δ a) x₀ y₀ z₀).isHermitian.eigenvalues₀) l
      (𝓝 (upaAsymGram3x3_isHermitian L_x L_y x₀ y₀ z₀).eigenvalues₀) :=
  tendsto_eigenvalues₀_of_tendsto_matrix
    (fun a ↦ (normGramian_posSemidef (K a) (M a) 3 3 (le_refl 3) (le_refl 3)
      (Δ a) x₀ y₀ z₀).isHermitian)
    (upaAsymGram3x3_isHermitian L_x L_y x₀ y₀ z₀)
    (tendsto_normGramian_upaAsymGram3x3 hLx_pos hLy_pos hz hK hM hΔ hLx hLy)

/-- Eigenvalue convergence for UPA `2 × 3` normalized Gramian (smooth form, `prop:UPA2x3`). -/
theorem tendsto_eigenvalues₀_normGramian_upa2x3Smooth {α : Type*} {l : Filter α} {K M : α → ℕ}
    {Δ : α → ℝ} {L_x L_y x₀ y₀ z₀ : ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y)
    (hz : 0 < z₀) (hK : Tendsto K l atTop) (hM : Tendsto M l atTop)
    (hΔ : Tendsto Δ l (𝓝 0)) (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) :
    Tendsto (fun a ↦ (normGramian_posSemidef (K a) (M a) 2 3 (by omega) (le_refl 3)
        (Δ a) x₀ y₀ z₀).isHermitian.eigenvalues₀) l
      (𝓝 (upaAsymGram2x3Smooth_isHermitian L_x L_y x₀ y₀ z₀).eigenvalues₀) :=
  tendsto_eigenvalues₀_of_tendsto_matrix
    (fun a ↦ (normGramian_posSemidef (K a) (M a) 2 3 (by omega) (le_refl 3)
      (Δ a) x₀ y₀ z₀).isHermitian)
    (upaAsymGram2x3Smooth_isHermitian L_x L_y x₀ y₀ z₀)
    (tendsto_normGramian_upaAsymGram2x3Smooth hLx_pos hLy_pos hz hK hM hΔ hLx hLy)

/-- Eigenvalue convergence for UPA `2 × 3` normalized Gramian (literal form, `prop:UPA2x3`). -/
theorem tendsto_eigenvalues₀_normGramian_upa2x3 {α : Type*} {l : Filter α} {K M : α → ℕ}
    {Δ : α → ℝ} {L_x L_y x₀ y₀ z₀ : ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y)
    (hz : 0 < z₀) (hxP : x₀ ≠ L_x) (hxM : x₀ ≠ -L_x) (hyP : y₀ ≠ L_y) (hyM : y₀ ≠ -L_y)
    (hK : Tendsto K l atTop) (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) :
    Tendsto (fun a ↦ (normGramian_posSemidef (K a) (M a) 2 3 (by omega) (le_refl 3)
        (Δ a) x₀ y₀ z₀).isHermitian.eigenvalues₀) l
      (𝓝 (upaAsymGram2x3_isHermitian L_x L_y x₀ y₀ z₀).eigenvalues₀) :=
  tendsto_eigenvalues₀_of_tendsto_matrix
    (fun a ↦ (normGramian_posSemidef (K a) (M a) 2 3 (by omega) (le_refl 3)
      (Δ a) x₀ y₀ z₀).isHermitian)
    (upaAsymGram2x3_isHermitian L_x L_y x₀ y₀ z₀)
    (tendsto_normGramian_upaAsymGram2x3 hLx_pos hLy_pos hz hxP hxM hyP hyM hK hM hΔ hLx hLy)

/-- Waterfilling capacity convergence for UPA `3 × 3` (`prop:UPA3x3`). -/
theorem tendsto_waterfillCapacity_normGramian_upa3x3 {α : Type*} {l : Filter α} {K M : α → ℕ}
    {Δ : α → ℝ} {L_x L_y x₀ y₀ z₀ : ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y)
    (hz : 0 < z₀) (hK : Tendsto K l atTop) (hM : Tendsto M l atTop)
    (hΔ : Tendsto Δ l (𝓝 0)) (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) (snr : ℝ) :
    Tendsto (fun a ↦ waterfillCapacity (normGramian_posSemidef (K a) (M a) 3 3 (le_refl 3)
        (le_refl 3) (Δ a) x₀ y₀ z₀).isHermitian.eigenvalues₀ snr) l
      (𝓝 (waterfillCapacity (upaAsymGram3x3_isHermitian L_x L_y x₀ y₀ z₀).eigenvalues₀ snr)) :=
  tendsto_waterfillCapacity_of_tendsto_matrix
    (fun a ↦ (normGramian_posSemidef (K a) (M a) 3 3 (le_refl 3) (le_refl 3)
      (Δ a) x₀ y₀ z₀).isHermitian)
    (upaAsymGram3x3_isHermitian L_x L_y x₀ y₀ z₀)
    (tendsto_normGramian_upaAsymGram3x3 hLx_pos hLy_pos hz hK hM hΔ hLx hLy) snr

/-- Waterfilling capacity convergence for `rPol ≤ 3` UPA `3 × 3`. -/
theorem tendsto_waterfillCapacity_polSubmatrix_normGramian_upa3x3 {α : Type*} {l : Filter α}
    {K M : α → ℕ} {Δ : α → ℝ} (rPol : ℕ) (hr : rPol ≤ 3) {L_x L_y x₀ y₀ z₀ : ℝ}
    (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y) (hz : 0 < z₀)
    (hK : Tendsto K l atTop) (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) (snr : ℝ) :
    Tendsto (fun a ↦ waterfillCapacity (normGramian_posSemidef (K a) (M a) 3 rPol (le_refl 3)
        hr (Δ a) x₀ y₀ z₀).isHermitian.eigenvalues₀ snr) l
      (𝓝 (waterfillCapacity (polSubmatrix_isHermitian hr
        (upaAsymGram3x3_isHermitian L_x L_y x₀ y₀ z₀)).eigenvalues₀ snr)) :=
  tendsto_waterfillCapacity_of_tendsto_matrix
    (fun a ↦ (normGramian_posSemidef (K a) (M a) 3 rPol (le_refl 3) hr (Δ a) x₀ y₀ z₀).isHermitian)
    (polSubmatrix_isHermitian hr (upaAsymGram3x3_isHermitian L_x L_y x₀ y₀ z₀))
    (tendsto_polSubmatrix_normGramian_upaAsymGram3x3 rPol hr hLx_pos hLy_pos hz
      hK hM hΔ hLx hLy) snr

/-- Waterfilling capacity convergence for UPA `2 × 3` (smooth form, `prop:UPA2x3`). -/
theorem tendsto_waterfillCapacity_normGramian_upa2x3Smooth {α : Type*} {l : Filter α}
    {K M : α → ℕ} {Δ : α → ℝ} {L_x L_y x₀ y₀ z₀ : ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y)
    (hz : 0 < z₀) (hK : Tendsto K l atTop) (hM : Tendsto M l atTop)
    (hΔ : Tendsto Δ l (𝓝 0)) (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) (snr : ℝ) :
    Tendsto (fun a ↦ waterfillCapacity (normGramian_posSemidef (K a) (M a) 2 3 (by omega)
        (le_refl 3) (Δ a) x₀ y₀ z₀).isHermitian.eigenvalues₀ snr) l
      (𝓝 (waterfillCapacity
        (upaAsymGram2x3Smooth_isHermitian L_x L_y x₀ y₀ z₀).eigenvalues₀ snr)) :=
  tendsto_waterfillCapacity_of_tendsto_matrix
    (fun a ↦ (normGramian_posSemidef (K a) (M a) 2 3 (by omega) (le_refl 3)
      (Δ a) x₀ y₀ z₀).isHermitian)
    (upaAsymGram2x3Smooth_isHermitian L_x L_y x₀ y₀ z₀)
    (tendsto_normGramian_upaAsymGram2x3Smooth hLx_pos hLy_pos hz hK hM hΔ hLx hLy) snr

/-- Waterfilling capacity convergence for UPA `2 × 3` (literal form off edges). -/
theorem tendsto_waterfillCapacity_normGramian_upa2x3 {α : Type*} {l : Filter α} {K M : α → ℕ}
    {Δ : α → ℝ} {L_x L_y x₀ y₀ z₀ : ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y)
    (hz : 0 < z₀) (hxP : x₀ ≠ L_x) (hxM : x₀ ≠ -L_x) (hyP : y₀ ≠ L_y) (hyM : y₀ ≠ -L_y)
    (hK : Tendsto K l atTop) (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) (snr : ℝ) :
    Tendsto (fun a ↦ waterfillCapacity (normGramian_posSemidef (K a) (M a) 2 3 (by omega)
        (le_refl 3) (Δ a) x₀ y₀ z₀).isHermitian.eigenvalues₀ snr) l
      (𝓝 (waterfillCapacity (upaAsymGram2x3_isHermitian L_x L_y x₀ y₀ z₀).eigenvalues₀ snr)) :=
  tendsto_waterfillCapacity_of_tendsto_matrix
    (fun a ↦ (normGramian_posSemidef (K a) (M a) 2 3 (by omega) (le_refl 3)
      (Δ a) x₀ y₀ z₀).isHermitian)
    (upaAsymGram2x3_isHermitian L_x L_y x₀ y₀ z₀)
    (tendsto_normGramian_upaAsymGram2x3 hLx_pos hLy_pos hz hxP hxM hyP hyM hK hM hΔ hLx hLy) snr

/-- Waterfilling capacity convergence for `rPol ≤ 3` UPA `2 × 3` (smooth form). -/
theorem tendsto_waterfillCapacity_polSubmatrix_normGramian_upa2x3Smooth {α : Type*} {l : Filter α}
    {K M : α → ℕ} {Δ : α → ℝ} (rPol : ℕ) (hr : rPol ≤ 3) {L_x L_y x₀ y₀ z₀ : ℝ}
    (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y) (hz : 0 < z₀)
    (hK : Tendsto K l atTop) (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) (snr : ℝ) :
    Tendsto (fun a ↦ waterfillCapacity (normGramian_posSemidef (K a) (M a) 2 rPol (by omega)
        hr (Δ a) x₀ y₀ z₀).isHermitian.eigenvalues₀ snr) l
      (𝓝 (waterfillCapacity (polSubmatrix_isHermitian hr
        (upaAsymGram2x3Smooth_isHermitian L_x L_y x₀ y₀ z₀)).eigenvalues₀ snr)) :=
  tendsto_waterfillCapacity_of_tendsto_matrix
    (fun a ↦ (normGramian_posSemidef (K a) (M a) 2 rPol (by omega) hr (Δ a) x₀ y₀ z₀).isHermitian)
    (polSubmatrix_isHermitian hr (upaAsymGram2x3Smooth_isHermitian L_x L_y x₀ y₀ z₀))
    (tendsto_polSubmatrix_normGramian_upaAsymGram2x3Smooth rPol hr hLx_pos hLy_pos hz
      hK hM hΔ hLx hLy) snr

/-- High-SNR capacity expansion for UPA `3 × 3` (`prop:UPA3x3`). -/
theorem tendsto_upa3x3_highSNR {L_x L_y z₀ : ℝ} (hLx : 0 < L_x) (hLy : 0 < L_y)
    (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    Tendsto (fun snr ↦ (waterfillCapacity
        (upaAsymGram3x3_posDef hLx hLy hz x₀ y₀).isHermitian.eigenvalues₀ snr -
        Real.logb 2 (Complex.re ((snr : ℂ) • upaAsymGram3x3 L_x L_y x₀ y₀ z₀).det)) /
          Real.log snr) atTop (𝓝 0) :=
  tendsto_waterfillCapacity_sub_logb_det_smul_div_log (by omega : 1 ≤ 3)
    (upaAsymGram3x3_posDef hLx hLy hz x₀ y₀)

/-- High-SNR capacity expansion for UPA `2 × 3` (smooth form, `prop:UPA2x3`). -/
theorem tendsto_upa2x3Smooth_highSNR {L_x L_y z₀ : ℝ} (hLx : 0 < L_x) (hLy : 0 < L_y)
    (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    Tendsto (fun snr ↦ (waterfillCapacity
        (upaAsymGram2x3Smooth_posDef hLx hLy hz x₀ y₀).isHermitian.eigenvalues₀ snr -
        Real.logb 2 (Complex.re ((snr : ℂ) • upaAsymGram2x3Smooth L_x L_y x₀ y₀ z₀).det)) /
          Real.log snr) atTop (𝓝 0) :=
  tendsto_waterfillCapacity_sub_logb_det_smul_div_log (by omega : 1 ≤ 3)
    (upaAsymGram2x3Smooth_posDef hLx hLy hz x₀ y₀)

/-- High-SNR capacity expansion for UPA `2 × 3` (literal form off edge planes). -/
theorem tendsto_upa2x3_highSNR {L_x L_y z₀ : ℝ} (hLx : 0 < L_x) (hLy : 0 < L_y) (hz : 0 < z₀)
    {x₀ y₀ : ℝ} (hxP : x₀ ≠ L_x) (hxM : x₀ ≠ -L_x) (hyP : y₀ ≠ L_y) (hyM : y₀ ≠ -L_y) :
    Tendsto (fun snr ↦ (waterfillCapacity
        (upaAsymGram2x3_posDef hLx hLy hz hxP hxM hyP hyM).isHermitian.eigenvalues₀ snr -
        Real.logb 2 (Complex.re ((snr : ℂ) • upaAsymGram2x3 L_x L_y x₀ y₀ z₀).det)) /
          Real.log snr) atTop (𝓝 0) :=
  tendsto_waterfillCapacity_sub_logb_det_smul_div_log (by omega : 1 ≤ 3)
    (upaAsymGram2x3_posDef hLx hLy hz hxP hxM hyP hyM)

/-- High-SNR capacity expansion for `1 ≤ rPol ≤ 3` receive submatrix of UPA `3 × 3`. -/
theorem tendsto_polSubmatrix_upa3x3_highSNR {rPol : ℕ} (hr1 : 1 ≤ rPol) (hr3 : rPol ≤ 3)
    {L_x L_y z₀ : ℝ} (hLx : 0 < L_x) (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    Tendsto (fun snr ↦ (waterfillCapacity
        (polSubmatrix_upaAsymGram3x3_posDef rPol hr3
          hLx hLy hz x₀ y₀).isHermitian.eigenvalues₀ snr -
        Real.logb 2 (Complex.re ((snr : ℂ) •
          polSubmatrix hr3 hr3 (upaAsymGram3x3 L_x L_y x₀ y₀ z₀)).det)) /
          Real.log snr) atTop (𝓝 0) :=
  tendsto_waterfillCapacity_sub_logb_det_smul_div_log hr1
    (polSubmatrix_upaAsymGram3x3_posDef rPol hr3 hLx hLy hz x₀ y₀)

/-- High-SNR capacity expansion for `1 ≤ rPol ≤ 3` receive submatrix of UPA `2 × 3` (smooth). -/
theorem tendsto_polSubmatrix_upa2x3Smooth_highSNR {rPol : ℕ} (hr1 : 1 ≤ rPol) (hr3 : rPol ≤ 3)
    {L_x L_y z₀ : ℝ} (hLx : 0 < L_x) (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    Tendsto (fun snr ↦ (waterfillCapacity
        (polSubmatrix_upaAsymGram2x3Smooth_posDef rPol hr3
          hLx hLy hz x₀ y₀).isHermitian.eigenvalues₀ snr -
        Real.logb 2 (Complex.re ((snr : ℂ) •
          polSubmatrix hr3 hr3 (upaAsymGram2x3Smooth L_x L_y x₀ y₀ z₀)).det)) /
          Real.log snr) atTop (𝓝 0) :=
  tendsto_waterfillCapacity_sub_logb_det_smul_div_log hr1
    (polSubmatrix_upaAsymGram2x3Smooth_posDef rPol hr3 hLx hLy hz x₀ y₀)

private lemma sqrt_sq_smul {s : ℝ} (hs : 0 < s) (u : ℝ) :
    Real.sqrt (s ^ 2 * u) = s * Real.sqrt u := by
  rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]

private lemma smul_div_sqrt_eq {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    (s * a) / Real.sqrt ((s * a) ^ 2 + (s * b) ^ 2) = a / Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [show (s * a) ^ 2 + (s * b) ^ 2 = s ^ 2 * (a ^ 2 + b ^ 2) by ring, sqrt_sq_smul hs,
    mul_div_mul_left _ _ hs.ne']

private lemma smul_div_sqrt_eq_left {s : ℝ} (hs : 0 < s) (a b c : ℝ) :
    (s * a) / Real.sqrt ((s * b) ^ 2 + (s * c) ^ 2) = a / Real.sqrt (b ^ 2 + c ^ 2) := by
  rw [show (s * b) ^ 2 + (s * c) ^ 2 = s ^ 2 * (b ^ 2 + c ^ 2) by ring, sqrt_sq_smul hs,
    mul_div_mul_left _ _ hs.ne']

private lemma upaGeom_smul {s : ℝ} (hs : 0 < s) (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaVertexDistPP (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
        s * upaVertexDistPP L_x L_y x₀ y₀ z₀ ∧
    upaVertexDistPM (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
        s * upaVertexDistPM L_x L_y x₀ y₀ z₀ ∧
    upaVertexDistMP (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
        s * upaVertexDistMP L_x L_y x₀ y₀ z₀ ∧
    upaVertexDistMM (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
        s * upaVertexDistMM L_x L_y x₀ y₀ z₀ ∧
    upaGammaXPlus (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
        upaGammaXPlus L_x L_y x₀ y₀ z₀ ∧
    upaGammaXMinus (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
        upaGammaXMinus L_x L_y x₀ y₀ z₀ ∧
    upaGammaYPlus (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
        upaGammaYPlus L_x L_y x₀ y₀ z₀ ∧
    upaGammaYMinus (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
        upaGammaYMinus L_x L_y x₀ y₀ z₀ ∧
    upaCosXPlus (s * L_x) (s * x₀) (s * z₀) = upaCosXPlus L_x x₀ z₀ ∧
    upaCosXMinus (s * L_x) (s * x₀) (s * z₀) = upaCosXMinus L_x x₀ z₀ ∧
    upaCosYPlus (s * L_y) (s * y₀) (s * z₀) = upaCosYPlus L_y y₀ z₀ ∧
    upaCosYMinus (s * L_y) (s * y₀) (s * z₀) = upaCosYMinus L_y y₀ z₀ ∧
    upaSinXPlus (s * L_x) (s * x₀) (s * z₀) = upaSinXPlus L_x x₀ z₀ ∧
    upaSinXMinus (s * L_x) (s * x₀) (s * z₀) = upaSinXMinus L_x x₀ z₀ ∧
    upaSinYPlus (s * L_y) (s * y₀) (s * z₀) = upaSinYPlus L_y y₀ z₀ ∧
    upaSinYMinus (s * L_y) (s * y₀) (s * z₀) = upaSinYMinus L_y y₀ z₀ ∧
    upaSigmaPP (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
        upaSigmaPP L_x L_y x₀ y₀ z₀ ∧
    upaSigmaPM (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
        upaSigmaPM L_x L_y x₀ y₀ z₀ ∧
    upaSigmaMP (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
        upaSigmaMP L_x L_y x₀ y₀ z₀ ∧
    upaSigmaMM (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
        upaSigmaMM L_x L_y x₀ y₀ z₀ ∧
    upaLogRatio (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
        upaLogRatio L_x L_y x₀ y₀ z₀ := by
  have hs0 := hs.ne'
  have hdpp : upaVertexDistPP (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
      s * upaVertexDistPP L_x L_y x₀ y₀ z₀ := by
    rw [upaVertexDistPP_def, upaVertexDistPP_def, show (s * L_x - s * x₀) ^ 2 +
      (s * L_y - s * y₀) ^ 2 + (s * z₀) ^ 2 = s ^ 2 * ((L_x - x₀) ^ 2 +
      (L_y - y₀) ^ 2 + z₀ ^ 2) by ring, sqrt_sq_smul hs]
  have hdpm : upaVertexDistPM (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
      s * upaVertexDistPM L_x L_y x₀ y₀ z₀ := by
    rw [upaVertexDistPM_def, upaVertexDistPM_def, show (s * L_x - s * x₀) ^ 2 +
      (s * L_y + s * y₀) ^ 2 + (s * z₀) ^ 2 = s ^ 2 * ((L_x - x₀) ^ 2 +
      (L_y + y₀) ^ 2 + z₀ ^ 2) by ring, sqrt_sq_smul hs]
  have hdmp : upaVertexDistMP (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
      s * upaVertexDistMP L_x L_y x₀ y₀ z₀ := by
    rw [upaVertexDistMP_def, upaVertexDistMP_def, show (s * L_x + s * x₀) ^ 2 +
      (s * L_y - s * y₀) ^ 2 + (s * z₀) ^ 2 = s ^ 2 * ((L_x + x₀) ^ 2 +
      (L_y - y₀) ^ 2 + z₀ ^ 2) by ring, sqrt_sq_smul hs]
  have hdmm : upaVertexDistMM (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
      s * upaVertexDistMM L_x L_y x₀ y₀ z₀ := by
    rw [upaVertexDistMM_def, upaVertexDistMM_def, show (s * L_x + s * x₀) ^ 2 +
      (s * L_y + s * y₀) ^ 2 + (s * z₀) ^ 2 = s ^ 2 * ((L_x + x₀) ^ 2 +
      (L_y + y₀) ^ 2 + z₀ ^ 2) by ring, sqrt_sq_smul hs]
  refine ⟨hdpp, hdpm, hdmp, hdmm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [upaGammaXPlus_def, upaGammaXPlus_def, ← mul_sub, ← mul_sub, ← mul_add,
      smul_div_sqrt_eq_left hs, smul_div_sqrt_eq_left hs]
  · rw [upaGammaXMinus_def, upaGammaXMinus_def, ← mul_sub, ← mul_add, ← mul_add,
      smul_div_sqrt_eq_left hs, smul_div_sqrt_eq_left hs]
  · rw [upaGammaYPlus_def, upaGammaYPlus_def, ← mul_sub, ← mul_sub, ← mul_add,
      smul_div_sqrt_eq_left hs, smul_div_sqrt_eq_left hs]
  · rw [upaGammaYMinus_def, upaGammaYMinus_def, ← mul_sub, ← mul_add, ← mul_add,
      smul_div_sqrt_eq_left hs, smul_div_sqrt_eq_left hs]
  · rw [upaCosXPlus_def, upaCosXPlus_def, ← mul_sub, smul_div_sqrt_eq hs]
  · rw [upaCosXMinus_def, upaCosXMinus_def, ← mul_add, smul_div_sqrt_eq hs]
  · rw [upaCosYPlus_def, upaCosYPlus_def, ← mul_sub, smul_div_sqrt_eq hs]
  · rw [upaCosYMinus_def, upaCosYMinus_def, ← mul_add, smul_div_sqrt_eq hs]
  · rw [upaSinXPlus_def, upaSinXPlus_def, ← mul_sub, smul_div_sqrt_eq_left hs]
  · rw [upaSinXMinus_def, upaSinXMinus_def, ← mul_add, smul_div_sqrt_eq_left hs]
  · rw [upaSinYPlus_def, upaSinYPlus_def, ← mul_sub, smul_div_sqrt_eq_left hs]
  · rw [upaSinYMinus_def, upaSinYMinus_def, ← mul_add, smul_div_sqrt_eq_left hs]
  · rw [upaSigmaPP_def, upaSigmaPP_def, hdpp, mul_pow, ← mul_sub, ← mul_sub,
      show s * (L_x - x₀) * (s * (L_y - y₀)) = s ^ 2 * ((L_x - x₀) * (L_y - y₀)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hs0)]
  · rw [upaSigmaPM_def, upaSigmaPM_def, hdpm, mul_pow, ← mul_sub, ← mul_add,
      show s * (L_x - x₀) * (s * (L_y + y₀)) = s ^ 2 * ((L_x - x₀) * (L_y + y₀)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hs0)]
  · rw [upaSigmaMP_def, upaSigmaMP_def, hdmp, mul_pow, ← mul_add, ← mul_sub,
      show s * (L_x + x₀) * (s * (L_y - y₀)) = s ^ 2 * ((L_x + x₀) * (L_y - y₀)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hs0)]
  · rw [upaSigmaMM_def, upaSigmaMM_def, hdmm, mul_pow, ← mul_add, ← mul_add,
      show s * (L_x + x₀) * (s * (L_y + y₀)) = s ^ 2 * ((L_x + x₀) * (L_y + y₀)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hs0)]
  · rw [upaLogRatio_def, upaLogRatio_def, hdpp, hdpm, hdmp, hdmm]
    congr 1; field_simp [hs0]

private lemma upaPhi2_smul {s : ℝ} (hs : 0 < s) (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaPhi2 (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
      s⁻¹ ^ 2 * upaPhi2 L_x L_y x₀ y₀ z₀ := by
  have hs0 := hs.ne'
  rw [upaPhi2_def, upaPhi2_def]
  have hy : ∀ x, ∫ y in (-(s * L_y))..(s * L_y),
      ((s * x - s * x₀) ^ 2 + (y - s * y₀) ^ 2 + (s * z₀) ^ 2)⁻¹ =
      s⁻¹ * ∫ y in (-L_y)..L_y, ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2)⁻¹ := by
    intro x
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun y ↦ ((s * x - s * x₀) ^ 2 + (y - s * y₀) ^ 2 + (s * z₀) ^ 2)⁻¹)
      hs0 (a := -L_y) (b := L_y)
    simp only [smul_eq_mul, show s * (-L_y) = -(s * L_y) by ring] at hcomp
    have hscaled : ∫ y in (-L_y)..L_y,
        ((s * x - s * x₀) ^ 2 + (s * y - s * y₀) ^ 2 + (s * z₀) ^ 2)⁻¹ =
        s⁻¹ ^ 2 * ∫ y in (-L_y)..L_y, ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [show (s * x - s * x₀) ^ 2 + (s * y - s * y₀) ^ 2 + (s * z₀) ^ 2 =
        s ^ 2 * ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2) by ring, mul_inv, inv_pow]
    rw [hscaled] at hcomp
    calc ∫ y in (-(s * L_y))..(s * L_y),
          ((s * x - s * x₀) ^ 2 + (y - s * y₀) ^ 2 + (s * z₀) ^ 2)⁻¹
        = s * (s⁻¹ * ∫ y in (-(s * L_y))..(s * L_y),
            ((s * x - s * x₀) ^ 2 + (y - s * y₀) ^ 2 + (s * z₀) ^ 2)⁻¹) := by
          rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
      _ = s * (s⁻¹ ^ 2 * ∫ y in (-L_y)..L_y, ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2)⁻¹) := by
          rw [← hcomp]
      _ = s⁻¹ * ∫ y in (-L_y)..L_y, ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2)⁻¹ := by
          field_simp [hs0]
  have hx : ∫ x in (-(s * L_x))..(s * L_x), ∫ y in (-(s * L_y))..(s * L_y),
      ((x - s * x₀) ^ 2 + (y - s * y₀) ^ 2 + (s * z₀) ^ 2)⁻¹ =
      ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y,
        ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2)⁻¹ := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun x ↦ ∫ y in (-(s * L_y))..(s * L_y),
        ((x - s * x₀) ^ 2 + (y - s * y₀) ^ 2 + (s * z₀) ^ 2)⁻¹) hs0 (a := -L_x) (b := L_x)
    simp only [smul_eq_mul, show s * (-L_x) = -(s * L_x) by ring, hy,
      intervalIntegral.integral_const_mul] at hcomp
    calc ∫ x in (-(s * L_x))..(s * L_x), ∫ y in (-(s * L_y))..(s * L_y),
          ((x - s * x₀) ^ 2 + (y - s * y₀) ^ 2 + (s * z₀) ^ 2)⁻¹
        = s * (s⁻¹ * ∫ x in (-(s * L_x))..(s * L_x), ∫ y in (-(s * L_y))..(s * L_y),
            ((x - s * x₀) ^ 2 + (y - s * y₀) ^ 2 + (s * z₀) ^ 2)⁻¹) := by
          rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
      _ = s * (s⁻¹ * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y,
            ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2)⁻¹) := by rw [← hcomp]
      _ = ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y,
            ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2)⁻¹ := by
          rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  rw [hx]; field_simp [hs0]

/-- Positive homothety invariance of `\overline{W}^{3×3}` (`prop:UPA3x3`). -/
theorem upaAsymGram3x3_smul_invariant {s : ℝ} (hs : 0 < s) (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaAsymGram3x3 (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
      upaAsymGram3x3 L_x L_y x₀ y₀ z₀ := by
  have hs0 := hs.ne'
  obtain ⟨_, _, _, _, hgxp, hgxm, hgyp, hgym, hcxp, hcxm, hcyp, hcym,
    hsxp, hsxm, hsyp, hsym, _, _, _, _, hlog⟩ := upaGeom_smul hs L_x L_y x₀ y₀ z₀
  have hp2 := upaPhi2_smul hs L_x L_y x₀ y₀ z₀
  rw [upaAsymGram3x3_def, upaAsymGram3x3_def]; dsimp only
  rw [hp2, hgxp, hgxm, hgyp, hgym, hcxp, hcxm, hcyp, hcym, hsxp, hsxm, hsyp, hsym, hlog]
  have hD : (s * x₀) ^ 2 + (s * y₀) ^ 2 + (s * z₀) ^ 2 = s ^ 2 * (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) := by
    ring
  have hp2D : s⁻¹ ^ 2 * upaPhi2 L_x L_y x₀ y₀ z₀ * ((s * x₀) ^ 2 + (s * y₀) ^ 2 + (s * z₀) ^ 2) =
      upaPhi2 L_x L_y x₀ y₀ z₀ * (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) := by
    rw [hD]; field_simp [hs0]
  have hrho : ((s * x₀) ^ 2 + (s * y₀) ^ 2 + (s * z₀) ^ 2) / (8 * (s * L_x) * (s * L_y)) =
      (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) / (8 * L_x * L_y) := by
    rw [hD]; field_simp [hs0]
  rw [hp2D, hrho]

/-- Positive homothety invariance of smooth `\overline{W}^{2×3}` (`prop:UPA2x3`). -/
theorem upaAsymGram2x3Smooth_smul_invariant {s : ℝ} (hs : 0 < s) (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaAsymGram2x3Smooth (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
      upaAsymGram2x3Smooth L_x L_y x₀ y₀ z₀ := by
  have hs0 := hs.ne'
  obtain ⟨hdpp, hdpm, hdmp, hdmm, hgxp, hgxm, hgyp, hgym, hcxp, hcxm, hcyp, hcym,
    hsxp, hsxm, hsyp, hsym, hspp, hspm, hsmp, hsmm, hlog⟩ := upaGeom_smul hs L_x L_y x₀ y₀ z₀
  have hp2 := upaPhi2_smul hs L_x L_y x₀ y₀ z₀
  have hD : (s * x₀) ^ 2 + (s * y₀) ^ 2 + (s * z₀) ^ 2 = s ^ 2 * (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) := by
    ring
  have hrho : ((s * x₀) ^ 2 + (s * y₀) ^ 2 + (s * z₀) ^ 2) / (32 * (s * L_x) * (s * L_y)) =
      (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) / (32 * L_x * L_y) := by
    rw [hD]; field_simp [hs0]
  have hp2D : s⁻¹ ^ 2 * upaPhi2 L_x L_y x₀ y₀ z₀ * ((s * x₀) ^ 2 + (s * y₀) ^ 2 + (s * z₀) ^ 2) =
      upaPhi2 L_x L_y x₀ y₀ z₀ * (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) := by
    rw [hD]; field_simp [hs0]
  have h11 : upaW2x3Entry11 (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
      upaW2x3Entry11 L_x L_y x₀ y₀ z₀ := by
    rw [upaW2x3Entry11_def, upaW2x3Entry11_def]; dsimp only
    rw [hp2, hp2D, hrho, hgxp, hgxm, hgyp, hgym, hcxp, hcxm, hcyp, hcym, hsxp, hsxm,
      hspp, hspm, hsmp, hsmm]
  have h22 : upaW2x3Entry22 (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
      upaW2x3Entry22 L_x L_y x₀ y₀ z₀ := by
    rw [upaW2x3Entry22_def, upaW2x3Entry22_def]; dsimp only
    rw [hp2, hp2D, hrho, hgxp, hgxm, hgyp, hgym, hcxp, hcxm, hcyp, hcym, hsyp, hsym,
      hspp, hspm, hsmp, hsmm]
  have h33 : upaW2x3Entry33 (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
      upaW2x3Entry33 L_x L_y x₀ y₀ z₀ := by
    rw [upaW2x3Entry33_def, upaW2x3Entry33_def]; dsimp only
    rw [hrho, hgxp, hgxm, hgyp, hgym, hcxp, hcxm, hcyp, hcym, hsxp, hsxm, hsyp, hsym,
      hspp, hspm, hsmp, hsmm]
  have h12 : upaW2x3Entry12 (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
      upaW2x3Entry12 L_x L_y x₀ y₀ z₀ := by
    rw [upaW2x3Entry12_def, upaW2x3Entry12_def]; dsimp only
    rw [hrho, hlog, hdpp, hdpm, hdmp, hdmm]
    have hpow : ∀ d : ℝ, 0 ≤ d → (s * d) ^ (-2 : ℝ) = s⁻¹ ^ 2 * d ^ (-2 : ℝ) := by
      intro d hd
      rw [Real.mul_rpow hs.le hd, Real.rpow_neg hs.le, Real.rpow_two, inv_pow]
    rw [hpow _ (by rw [upaVertexDistPP_def]; positivity),
      hpow _ (by rw [upaVertexDistMM_def]; positivity),
      hpow _ (by rw [upaVertexDistPM_def]; positivity),
      hpow _ (by rw [upaVertexDistMP_def]; positivity)]
    field_simp [hs0]
  have h13 : upaW2x3SmoothEntry13 (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
      upaW2x3SmoothEntry13 L_x L_y x₀ y₀ z₀ := by
    rw [upaW2x3SmoothEntry13_def, upaW2x3SmoothEntry13_def]; dsimp only
    rw [hrho, hgyp, hgym, hsxp, hsxm, hdpp, hdpm, hdmp, hdmm]
    field_simp [hs0]
  have h23 : upaW2x3SmoothEntry23 (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
      upaW2x3SmoothEntry23 L_x L_y x₀ y₀ z₀ := by
    rw [upaW2x3SmoothEntry23_def, upaW2x3SmoothEntry23_def]; dsimp only
    rw [hrho, hgxp, hgxm, hsyp, hsym, hdpp, hdpm, hdmp, hdmm]
    field_simp [hs0]
  rw [upaAsymGram2x3Smooth_def, upaAsymGram2x3Smooth_def, h11, h12, h13, h22, h23, h33]

/-- Positive homothety invariance of literal `\overline{W}^{2×3}` (`prop:UPA2x3`). -/
theorem upaAsymGram2x3_smul_invariant {s : ℝ} (hs : 0 < s) {L_x L_y x₀ y₀ z₀ : ℝ}
    (hz : 0 < z₀) (hxP : x₀ ≠ L_x) (hxM : x₀ ≠ -L_x) (hyP : y₀ ≠ L_y) (hyM : y₀ ≠ -L_y) :
    upaAsymGram2x3 (s * L_x) (s * L_y) (s * x₀) (s * y₀) (s * z₀) =
      upaAsymGram2x3 L_x L_y x₀ y₀ z₀ := by
  have hs0 := hs.ne'
  rw [← upaAsymGram2x3Smooth_eq_upaAsymGram2x3 (mul_pos hs hz)
      (fun h ↦ hxP (mul_left_cancel₀ hs0 h))
      (fun h ↦ hxM (mul_left_cancel₀ hs0 (by linarith)))
      (fun h ↦ hyP (mul_left_cancel₀ hs0 h))
      (fun h ↦ hyM (mul_left_cancel₀ hs0 (by linarith))),
    upaAsymGram2x3Smooth_smul_invariant hs,
    upaAsymGram2x3Smooth_eq_upaAsymGram2x3 hz hxP hxM hyP hyM]

end SpectralAndScaling

/-! ### 4. Center Diagonalization, `\gamma_y^-` Display Typo, and ULA Slice Match -/

section CenterTypoAndULASlice

private lemma upa_center_symm (L_x L_y z₀ : ℝ) :
    upaVertexDistPP L_x L_y 0 0 z₀ = upaVertexDistMM L_x L_y 0 0 z₀ ∧
    upaVertexDistPM L_x L_y 0 0 z₀ = upaVertexDistPP L_x L_y 0 0 z₀ ∧
    upaVertexDistMP L_x L_y 0 0 z₀ = upaVertexDistPP L_x L_y 0 0 z₀ ∧
    upaCosXMinus L_x 0 z₀ = upaCosXPlus L_x 0 z₀ ∧
    upaCosYMinus L_y 0 z₀ = upaCosYPlus L_y 0 z₀ ∧
    upaSinXMinus L_x 0 z₀ = upaSinXPlus L_x 0 z₀ ∧
    upaSinYMinus L_y 0 z₀ = upaSinYPlus L_y 0 z₀ ∧
    upaGammaXMinus L_x L_y 0 0 z₀ = upaGammaXPlus L_x L_y 0 0 z₀ ∧
    upaGammaYMinus L_x L_y 0 0 z₀ = upaGammaYPlus L_x L_y 0 0 z₀ ∧
    upaLogRatio L_x L_y 0 0 z₀ = 0 := by
  have hdpp : upaVertexDistPP L_x L_y 0 0 z₀ = Real.sqrt (L_x ^ 2 + L_y ^ 2 + z₀ ^ 2) := by
    simp [upaVertexDistPP_def]
  have hdpm : upaVertexDistPM L_x L_y 0 0 z₀ = upaVertexDistPP L_x L_y 0 0 z₀ := by
    simp [upaVertexDistPM_def, hdpp]
  have hdmp : upaVertexDistMP L_x L_y 0 0 z₀ = upaVertexDistPP L_x L_y 0 0 z₀ := by
    simp [upaVertexDistMP_def, hdpp]
  have hdmm : upaVertexDistMM L_x L_y 0 0 z₀ = upaVertexDistPP L_x L_y 0 0 z₀ := by
    simp [upaVertexDistMM_def, hdpp]
  refine ⟨hdmm.symm, hdpm, hdmp, by simp [upaCosXMinus_def, upaCosXPlus_def],
    by simp [upaCosYMinus_def, upaCosYPlus_def], by simp [upaSinXMinus_def, upaSinXPlus_def],
    by simp [upaSinYMinus_def, upaSinYPlus_def], by simp [upaGammaXMinus_def, upaGammaXPlus_def],
    by simp [upaGammaYMinus_def, upaGammaYPlus_def], ?_⟩
  rw [upaLogRatio_def, hdpm, hdmp, hdmm]
  by_cases h0 : upaVertexDistPP L_x L_y 0 0 z₀ = 0
  · simp [h0]
  · rw [div_self (mul_ne_zero h0 h0), Real.log_one]

/-- Center diagonalization (`x₀ = y₀ = 0`, `L1966–1968`): `\overline{W}^{3×3}` is diagonal. -/
theorem upaAsymGram3x3_diagonal_of_center (L_x L_y z₀ : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    upaAsymGram3x3 L_x L_y 0 0 z₀ i j = 0 := by
  obtain ⟨_, _, _, _, _, hsx, hsy, hgx, hgy, hlog⟩ := upa_center_symm L_x L_y z₀
  rw [upaAsymGram3x3_def]; dsimp only
  rw [hlog, hsx, hsy, hgx, hgy]
  fin_cases i <;> fin_cases j <;> simp_all

/-- Center diagonalization (`x₀ = y₀ = 0`, `L1966–1968`): smooth `\overline{W}^{2×3}` is
diagonal. -/
theorem upaAsymGram2x3Smooth_diagonal_of_center (L_x L_y z₀ : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    upaAsymGram2x3Smooth L_x L_y 0 0 z₀ i j = 0 := by
  obtain ⟨hdmm, hdpm, hdmp, _, _, hsx, hsy, hgx, hgy, hlog⟩ := upa_center_symm L_x L_y z₀
  rw [upaAsymGram2x3Smooth_def]
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij)
  · simp [upaW2x3Entry12_def, hlog, hdmm, hdpm, hdmp]
  · simp [upaW2x3SmoothEntry13_def, hsx, hgy, hdmm, hdpm, hdmp]
  · simp [upaW2x3Entry12_def, hlog, hdmm, hdpm, hdmp]
  · simp [upaW2x3SmoothEntry23_def, hsy, hgx, hdmm, hdpm, hdmp]
  · simp [upaW2x3SmoothEntry13_def, hsx, hgy, hdmm, hdpm, hdmp]
  · simp [upaW2x3SmoothEntry23_def, hsy, hgx, hdmm, hdpm, hdmp]

/-- Center diagonalization (`x₀ = y₀ = 0`, `L1966–1968`): literal `\overline{W}^{2×3}` is
diagonal. -/
theorem upaAsymGram2x3_diagonal_of_center (L_x L_y z₀ : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    upaAsymGram2x3 L_x L_y 0 0 z₀ i j = 0 := by
  obtain ⟨hdmm, hdpm, hdmp, hcx, hcy, hsx, hsy, hgx, hgy, hlog⟩ := upa_center_symm L_x L_y z₀
  rw [upaAsymGram2x3_def]
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij)
  · simp [upaW2x3Entry12_def, hlog, hdmm, hdpm, hdmp]
  · simp [upaW2x3Entry13_def, hsx, hcx, hgy, upaSigmaPP_def, upaSigmaPM_def,
      upaSigmaMP_def, upaSigmaMM_def, hdmm, hdpm, hdmp]
  · simp [upaW2x3Entry12_def, hlog, hdmm, hdpm, hdmp]
  · simp [upaW2x3Entry23_def, hsy, hcy, hgx, upaSigmaPP_def, upaSigmaPM_def,
      upaSigmaMP_def, upaSigmaMM_def, hdmm, hdpm, hdmp]
  · simp [upaW2x3Entry13_def, hsx, hcx, hgy, upaSigmaPP_def, upaSigmaPM_def,
      upaSigmaMP_def, upaSigmaMM_def, hdmm, hdpm, hdmp]
  · simp [upaW2x3Entry23_def, hsy, hcy, hgx, upaSigmaPP_def, upaSigmaPM_def,
      upaSigmaMP_def, upaSigmaMM_def, hdmm, hdpm, hdmp]

/-- Strict disproof of the literal `γ_y^-` display typo at `bare_jrnl_Oct24.tex:1369–1372`:
whenever `0 < L_x`, `0 < L_y`, `0 < z₀`, `x₀ ≠ 0`, and `|y₀| < L_y`, the geometric
`upaGammaYMinus` (`fig:Angles`, Appendices A–C) strictly differs from `upaGammaYMinusText`. -/
theorem upaGammaYMinus_ne_upaGammaYMinusText {L_x L_y x₀ y₀ z₀ : ℝ}
    (hLx : 0 < L_x) (_hLy : 0 < L_y) (hz : 0 < z₀) (hx : x₀ ≠ 0) (hy : |y₀| < L_y) :
    upaGammaYMinus L_x L_y x₀ y₀ z₀ ≠ upaGammaYMinusText L_x L_y x₀ y₀ z₀ := by
  have hy1 : 0 < L_y - y₀ := sub_pos.mpr (abs_lt.mp hy).2
  have hy2 : 0 < L_y + y₀ := by linarith [(abs_lt.mp hy).1]
  set dp := Real.sqrt ((L_x + x₀) ^ 2 + z₀ ^ 2)
  set dm := Real.sqrt ((L_x - x₀) ^ 2 + z₀ ^ 2)
  have hdp : 0 < dp := Real.sqrt_pos.mpr (by positivity)
  have hdm : 0 < dm := Real.sqrt_pos.mpr (by positivity)
  have hd_ne : dp ≠ dm := by
    intro heq
    have hsq : (L_x + x₀) ^ 2 + z₀ ^ 2 = (L_x - x₀) ^ 2 + z₀ ^ 2 := by
      have := congrArg (· ^ 2) heq
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at this
    have : 4 * L_x * x₀ = 0 := by linarith
    exact hx ((mul_eq_zero.mp this).resolve_left (by positivity))
  rw [upaGammaYMinus_def, upaGammaYMinusText_def]
  rcases lt_or_gt_of_ne hd_ne with hlt | hlt
  · exact ne_of_gt (add_lt_add
      (Real.arctan_strictMono (div_lt_div_of_pos_left hy1 hdp hlt))
      (Real.arctan_strictMono (div_lt_div_of_pos_left hy2 hdp hlt)))
  · exact ne_of_lt (add_lt_add
      (Real.arctan_strictMono (div_lt_div_of_pos_left hy1 hdm hlt))
      (Real.arctan_strictMono (div_lt_div_of_pos_left hy2 hdm hlt)))

/-- Special case `y₀ = 0` of `upaGammaYMinus_ne_upaGammaYMinusText`. -/
theorem upaGammaYMinus_ne_upaGammaYMinusText_y0_zero {L_x L_y x₀ z₀ : ℝ}
    (hLx : 0 < L_x) (hLy : 0 < L_y) (hz : 0 < z₀) (hx : x₀ ≠ 0) :
    upaGammaYMinus L_x L_y x₀ 0 z₀ ≠ upaGammaYMinusText L_x L_y x₀ 0 z₀ :=
  upaGammaYMinus_ne_upaGammaYMinusText hLx hLy hz hx (by simpa)

/-- Quantified refutation of `∀ L_x L_y x₀ y₀ z₀, upaGammaYMinus ... = upaGammaYMinusText ...`. -/
theorem not_forall_upaGammaYMinus_eq_Text :
    ¬ ∀ L_x L_y x₀ y₀ z₀ : ℝ, 0 < L_x → 0 < L_y → 0 < z₀ →
      upaGammaYMinus L_x L_y x₀ y₀ z₀ = upaGammaYMinusText L_x L_y x₀ y₀ z₀ :=
  fun h ↦ upaGammaYMinus_ne_upaGammaYMinusText_y0_zero one_pos one_pos one_pos one_ne_zero
    (h 1 1 1 0 1 one_pos one_pos one_pos)

/-- ULA slice specialization (`L2589–2622`): at `x = x₀ = 0`, `y₀ = D sin θ`, `z₀ = D cos θ`
(`D > 0`, `L_y > 0`, `cos θ > 0`), `upaPsi2..6` equal `ulaPsi2..6`. -/
theorem upaPsi_eq_ulaPsi_of_center {D L_y θ : ℝ} (hD : 0 < D) (hLy : 0 < L_y)
    (hcos : 0 < Real.cos θ) :
    upaPsi2 L_y 0 (D * Real.sin θ) (D * Real.cos θ) 0 = ulaPsi2 D L_y θ ∧
    upaPsi3 L_y 0 (D * Real.sin θ) (D * Real.cos θ) 0 = ulaPsi3 D L_y θ ∧
    upaPsi4 L_y 0 (D * Real.sin θ) (D * Real.cos θ) 0 = ulaPsi4 D L_y θ ∧
    upaPsi5 L_y 0 (D * Real.sin θ) (D * Real.cos θ) 0 = ulaPsi5 D L_y θ ∧
    upaPsi6 L_y 0 (D * Real.sin θ) (D * Real.cos θ) 0 = ulaPsi6 D L_y θ := by
  have hDc := mul_pos hD hcos
  have h_inv1 : (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y,
      ((0 - 0 : ℝ) ^ 2 + (y - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2)⁻¹ =
      (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, ((y - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2)⁻¹ := by
    congr 1; refine intervalIntegral.integral_congr fun y _ ↦ by ring_nf
  have hp2 : upaPsi2 L_y 0 (D * Real.sin θ) (D * Real.cos θ) 0 = ulaPsi2 D L_y θ := by
    rw [← integral_inv_upaR2_eq_upaPsi2 hLy hDc, h_inv1, integral_ulaPsi2 hD hLy hcos]
  have hp3 : upaPsi3 L_y 0 (D * Real.sin θ) (D * Real.cos θ) 0 = ulaPsi3 D L_y θ := by
    rw [← integral_dy_div_upaR2_sq_eq_upaPsi3 hLy hDc, ← integral_ulaPsi3 hD hLy hcos]
    congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hd : (0 - 0 : ℝ) ^ 2 + (y - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 =
        (y - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 := by ring
    rw [hd, Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_eq_mul_inv]
  have hp4 : upaPsi4 L_y 0 (D * Real.sin θ) (D * Real.cos θ) 0 = ulaPsi4 D L_y θ := by
    rw [← integral_inv_upaR2_sq_eq_upaPsi4 hLy hDc, ← integral_ulaPsi4 hD hLy hcos]
    congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hd : (0 - 0 : ℝ) ^ 2 + (y - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 =
        (y - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 := by ring
    rw [hd, Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hp5 : upaPsi5 L_y 0 (D * Real.sin θ) (D * Real.cos θ) 0 = ulaPsi5 D L_y θ := by
    rw [← integral_dy_div_upaR2_cube_eq_upaPsi5 hLy hDc, ← integral_ulaPsi5 hD hLy hcos]
    congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hd : (0 - 0 : ℝ) ^ 2 + (y - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 =
        (y - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 := by ring
    rw [hd, Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_eq_mul_inv]
  have hp6 : upaPsi6 L_y 0 (D * Real.sin θ) (D * Real.cos θ) 0 = ulaPsi6 D L_y θ := by
    rw [← integral_inv_upaR2_cube_eq_upaPsi6 hLy hDc, ← integral_ulaPsi6 hD hLy hcos]
    congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hd : (0 - 0 : ℝ) ^ 2 + (y - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 =
        (y - D * Real.sin θ) ^ 2 + (D * Real.cos θ) ^ 2 := by ring
    rw [hd, Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  exact ⟨hp2, hp3, hp4, hp5, hp6⟩

/-- UPA integrand matrix slice match (`L2589–2622`): at `x = x₀ = 0`, `y₀ = D sin θ`,
`z₀ = D cos θ`, the `x = 0` integrand of `upaSingleInt3x3` (resp. `2x3`) scaled by `D²`
recovers `ulaAsymGram3x3` (resp. `ulaAsymGram2x3`). -/
theorem upaSingleInt_slice_at_zero_eq_ula {D L_y θ : ℝ} (hD : 0 < D) (hLy : 0 < L_y)
    (hcos : 0 < Real.cos θ) :
    let y₀ := D * Real.sin θ
    let z₀ := D * Real.cos θ
    let p2 := upaPsi2 L_y 0 y₀ z₀ 0
    let p3 := upaPsi3 L_y 0 y₀ z₀ 0
    let p4 := upaPsi4 L_y 0 y₀ z₀ 0
    let p5 := upaPsi5 L_y 0 y₀ z₀ 0
    let p6 := upaPsi6 L_y 0 y₀ z₀ 0
    (((D ^ 2 : ℝ)) : ℂ) • Matrix.of
        ![![(p2 : ℂ), 0, 0],
          ![0, ((z₀ ^ 2 * p4 : ℝ) : ℂ), ((z₀ * p3 : ℝ) : ℂ)],
          ![0, ((z₀ * p3 : ℝ) : ℂ), ((p2 - z₀ ^ 2 * p4 : ℝ) : ℂ)]] = ulaAsymGram3x3 D L_y θ ∧
    (((D ^ 2 : ℝ)) : ℂ) • Matrix.of
        ![![(p2 : ℂ), 0, 0],
          ![0, ((z₀ ^ 4 * p6 : ℝ) : ℂ), ((z₀ ^ 3 * p5 : ℝ) : ℂ)],
          ![0, ((z₀ ^ 3 * p5 : ℝ) : ℂ), ((z₀ ^ 2 * p4 - z₀ ^ 4 * p6 : ℝ) : ℂ)]] =
        ulaAsymGram2x3 D L_y θ := by
  obtain ⟨hp2, hp3, hp4, hp5, hp6⟩ := upaPsi_eq_ulaPsi_of_center hD hLy hcos
  exact ⟨by rw [ulaAsymGram3x3_def]; dsimp only; rw [hp2, hp3, hp4],
    by rw [ulaAsymGram2x3_def]; dsimp only; rw [hp2, hp4, hp5, hp6]⟩

/-- Non-vacuity witness confirming the joint hypotheses of Propositions 3 and 4
(`0 < L_x, L_y, z₀`, off-edge `x₀ ≠ ±L_x`, `y₀ ≠ ±L_y`, and `K Δ → L_x`, `M Δ → L_y`,
`Δ → 0`, `K, M → atTop`) are jointly satisfiable on concrete non-degenerate parameters. -/
theorem upa_limits_nonvacuous :
    ∃ (L_x L_y x₀ y₀ z₀ : ℝ) (K M : ℕ → ℕ) (Δ : ℕ → ℝ),
      0 < L_x ∧ 0 < L_y ∧ 0 < z₀ ∧ x₀ ≠ L_x ∧ x₀ ≠ -L_x ∧ y₀ ≠ L_y ∧ y₀ ≠ -L_y ∧
      Tendsto K atTop atTop ∧ Tendsto M atTop atTop ∧ Tendsto Δ atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (K n : ℝ) * Δ n) atTop (𝓝 L_x) ∧
      Tendsto (fun n ↦ (M n : ℝ) * Δ n) atTop (𝓝 L_y) := by
  refine ⟨2, 3, 1, (1 / 2 : ℝ), 4, (fun n ↦ 2 * (n + 1)), (fun n ↦ 3 * (n + 1)),
    (fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_atTop_atTop_of_monotone (fun a b h ↦ by omega)
      fun b ↦ ⟨b, by omega⟩
  · exact tendsto_atTop_atTop_of_monotone (fun a b h ↦ by omega)
      fun b ↦ ⟨b, by omega⟩
  · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    have h0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [h0]
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    have h0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [h0]

end CenterTypoAndULASlice

end Papers.arxiv_2410_08839
end
