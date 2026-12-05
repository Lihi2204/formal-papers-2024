module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alphonse Finel, "A fast and robust discrete
   FFT-based solver for computational homogenization", arXiv:2405.11168,
   https://arxiv.org/abs/2405.11168v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11168.RotatedSingularity
public import Papers.arxiv_2405_11168.StrainAlgorithms

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples, Section 3 Constitutive Models, and Non-Vacuity Witnesses

Formal counterexamples, Section 3 material parameter witnesses, and joint non-vacuity witnesses
for Finel (`arXiv:2405.11168`):

1. **Half-grid conjugation erratum (`main.tex:405` fn. 2)**:
   - `conjSign_axis_counterexample` and `conjSign_axis_counterexample_vec`: on `N4 = ![4, 4, 4]`,
     at `h₁ = ![1, 0, 0]` and `h₂ = -h₁`, $\underline{q}_1 + \underline{q}_2 = 2(\pi,0,0)^*$, yet
     half-grid conjugation introduces `conjSign N4 h₁ = -1`.
   - `qVec_add_neg_eq` and `qVec_conjugate_sum_not_axis`: for `h₁ = ![1, 1, 1]`, no `h₂` satisfies
     $\underline{q}_1 + \underline{q}_2 \in \{2(\pi,0,0)^*, 2(0,\pi,0)^*, 2(0,0,\pi)^*\}$.
2. **Continuous integral scaling erratum (`main.tex:1481`, Eq. `eq:G_ij_r_continuous`)**:
   - `g24ContinuousIntegral_literal_counterexample`: exhibits a 2-homogeneous integrand `cInt`
     showing the missing `- 1` in $\exp(i\pi\lambda(l_2 + l_3))$ at $\lambda \in \{1, 2\}$.
3. **Section 3 & Appendix B constitutive models (`main.tex:1150–1265, 1492`)**:
   - `isotropicShearPoisson`, `isotropicYoungPoisson`, Hooke symmetry, Voigt positive
     definiteness, determinant nonvanishing, strong ellipticity, and concrete parameter witnesses
     for Sections 3.1–3.4 and Appendix B (`sec31MatrixTensor`, `sec32RefTensor`,
     `sec33GlassTensor`, `sec33PolyamideTensor`, `sec33RefTensor`, `sec34RefBulk`,
     `sec34RefTensor`, `cubicVoidStiffness`).
4. **Joint non-vacuity witnesses**:
   - `joint_nonvacuity_equilibrium_witness`: simultaneous witness for all hypotheses and
     conclusions of `collapsed_lippmannSchwinger_direct_iff`,
     `depSchemeStep_appliedStress_fixed_iff`, and `strainSchemeStep_appliedStress_fixed_iff_eq`.
   - `nonzero_disp_residual_witness`: nontrivial displacement field with `fluctStrainT1 ≠ 0` and
     strictly positive `residualL2Norm`.
   - Instantiations of `strainStressStepT2_literal_counterexample`,
     `not_exists_tendsto_rotStrainGreen_24_l100`, `not_exists_tendsto_rotStrainGreen_14_pi`,
     and `not_exists_tendsto_rotStrainGreen_pi_of_mem_voigtUpperPairs` on `sec31MatrixTensor`.
5. **Born-stable auxetic cubic counterexample (`main.tex:1384, 1414–1450`)**:
   - `auxeticCubicTensor` (`(C₁₁, C₁₂, C₄₄) = (3, -1, 1)`): Hooke symmetry, Born stability,
     strong ellipticity, and `auxeticCubicTensor_rotStrainGreen_counterexample` refuting
     unconditional non-analyticity on `disjointVoigtPairs` (`12, 13, 23, 14, 25, 36`) along
     $L_{100}, L_{010}, L_{001}$ and at $(\pi, \pi, \pi)$.

## Source correspondence

* `main.tex` (`arXiv:2405.11168`):
  - Section `\ref{subsec:FT}` (line 405, fn. 2).
  - Section `\ref{sec:numerical_exp}` (lines 1150–1265).
  - Section `\ref{sec:appendixB}` (lines 1384, 1414–1450, 1481, 1492).

## Formalization Notes

* `main.tex:405` fn. 2: half-voxel conjugation carries `conjSign`, and conjugate pairs satisfy
  componentwise $\underline{q}(h) + \underline{q}(-h) \in \{0, 2\pi\}^3$.
* `main.tex:1384, 1414–1450`: when $C_{12} + C_{44} = 0$ under Born stability (e.g., `(3, -1, 1)`),
  `rotStrainGreen` vanishes identically on `disjointVoigtPairs` (`12, 13, 23, 14, 25, 36`).
* `main.tex:1481`: the continuous scaling exponent lacks `- 1` (`(s - 1)` vs `s`).
* `main.tex:1074` (`\eqref{eq:Lippmann_Schwinger_strain_2}`): instantiated on `sec31MatrixTensor`.
-/

public section

namespace Papers.arxiv_2405_11168

open Matrix
open scoped BigOperators ComplexConjugate

/-! ### 1. Half-Grid Conjugation Counterexamples -/

/-- Even periodic `4 × 4 × 4` unit cell grid used in finite-cell counterexamples and witnesses. -/
def N4 : Fin 3 → ℕ := ![4, 4, 4]

theorem N4_def : N4 = ![4, 4, 4] := by rfl

@[simp, grind =] theorem N4_apply (i : Fin 3) : N4 i = ![4, 4, 4] i := by rfl

local instance instNeZeroN4 : ∀ i : Fin 3, NeZero (N4 i) := fun i ↦ by
  fin_cases i <;> exact ⟨by decide⟩

theorem even_N4 : ∀ i : Fin 3, Even (N4 i) := fun i ↦ by fin_cases i <;> exact ⟨2, rfl⟩

section ConjugationErrata

private lemma halfShiftPhase_star_ne_zero (h : Cell N4) : star (halfShiftPhase N4 h) ≠ 0 := by
  intro hz
  have hmul := halfShiftPhase_mul_star N4 h
  rw [hz, mul_zero] at hmul
  exact one_ne_zero hmul.symm

private lemma dispChar_zero_ne_zero (h : Cell N4) : star (dispChar N4 h 0) ≠ 0 := by
  have h0 : (0 : Cell N4) + (fun i ↦ (((0 : Fin 3 → ℤ) i) : ZMod (N4 i))) = 0 := by
    ext i; simp
  have hdc := dispChar_eq_exp_shift N4 h 0 0
  rw [h0, AddChar.map_zero_eq_one, one_mul] at hdc
  rw [hdc, star_ne_zero]
  exact Complex.exp_ne_zero _

private lemma cellCard_N4_eq : (cellCard N4 : ℂ) = 64 := by
  rw [cellCard_apply]; norm_num [N4_apply]

private lemma dispSubgridDFT_delta_one (h : Cell N4) :
    dispSubgridDFT even_N4 .one
        (fun r ↦ if r = (0 : Cell N4) then (1 : ℂ) else 0) h =
      (64 : ℂ)⁻¹ * star (dispChar N4 h 0) := by
  rw [dispSubgridDFT_apply_sum, cellCard_N4_eq]
  have hmem : (0 : Cell N4) ∈ Finset.univ.filter (inDispSubgrid N4 even_N4 .one) := by
    simp [inDispSubgrid_iff]
  rw [Finset.sum_eq_single (0 : Cell N4)
    (fun r _ hr0 ↦ by simp [hr0]) (fun hn ↦ absurd hmem hn)]
  simp

private lemma dispSubgridDFT_delta_one_ne_zero (h : Cell N4) :
    dispSubgridDFT even_N4 .one
      (fun r ↦ if r = (0 : Cell N4) then (1 : ℂ) else 0) h ≠ 0 := by
  rw [dispSubgridDFT_delta_one]
  exact mul_ne_zero (inv_ne_zero (by norm_num)) (dispChar_zero_ne_zero h)

private lemma zmod4_val_one : (1 : ZMod 4).val = 1 := by decide
private lemma zmod4_val_neg_one : (- (1 : ZMod 4)).val = 3 := by decide
private lemma zmod4_one_ne_zero : (1 : ZMod 4) ≠ 0 := by decide

/-- Counterexample to the literal displacement-subgrid conjugation relation in the footnote on
`(pi, 0, 0)`-type pairs: on the `4 × 4 × 4` cell at `h₁ = ![1, 0, 0]` and `h₂ = -h₁`, the
wavevectors satisfy `q₁ + q₂ = ![2 * π, 0, 0]`, yet `star u^(1)(q₁) = -u^(1)(q₂) ≠ u^(1)(q₂)`. -/
theorem conjSign_axis_counterexample :
    let h₁ : Cell N4 := fun i ↦ ((![1, 0, 0] : Fin 3 → ℕ) i : ZMod (N4 i))
    let h₂ : Cell N4 := -h₁
    let u : Cell N4 → ℝ := fun r ↦ if r = 0 then 1 else 0
    qVec N4 h₁ = ![Real.pi / 2, 0, 0] ∧
      qVec N4 h₂ = ![3 * Real.pi / 2, 0, 0] ∧
      qVec N4 h₁ + qVec N4 h₂ = ![2 * Real.pi, 0, 0] ∧
      star (dispSubgridDFT even_N4 .one (fun r ↦ (u r : ℂ)) h₁) =
        -dispSubgridDFT even_N4 .one (fun r ↦ (u r : ℂ)) h₂ ∧
      star (dispSubgridDFT even_N4 .one (fun r ↦ (u r : ℂ)) h₁) ≠
        dispSubgridDFT even_N4 .one (fun r ↦ (u r : ℂ)) h₂ := by
  intro h₁ h₂ u
  have h10 : h₁ 0 = (1 : ZMod 4) := rfl
  have h11 : h₁ 1 = 0 := rfl
  have h12 : h₁ 2 = 0 := rfl
  have hq1 : qVec N4 h₁ = ![Real.pi / 2, 0, 0] := by
    ext i
    fin_cases i
    · change qVec N4 h₁ 0 = Real.pi / 2
      have h0v : (h₁ 0).val = 1 := by change (1 : ZMod 4).val = 1; exact zmod4_val_one
      have hv : ((h₁ 0).val : ℝ) = 1 := by exact_mod_cast h0v
      have hN0 : (N4 0 : ℝ) = 4 := by norm_num [N4_apply]
      rw [congrFun (qVec_def N4 h₁) 0, hv, hN0]
      ring
    · change qVec N4 h₁ 1 = 0
      have h1v : (h₁ 1).val = 0 := by rw [h11, ZMod.val_zero]
      rw [congrFun (qVec_def N4 h₁) 1, h1v]
      simp
    · change qVec N4 h₁ 2 = 0
      have h2v : (h₁ 2).val = 0 := by rw [h12, ZMod.val_zero]
      rw [congrFun (qVec_def N4 h₁) 2, h2v]
      simp
  have hq2 : qVec N4 h₂ = ![3 * Real.pi / 2, 0, 0] := by
    ext i
    fin_cases i
    · change qVec N4 h₂ 0 = 3 * Real.pi / 2
      have h0v : (h₂ 0).val = 3 := by change (- (1 : ZMod 4)).val = 3; exact zmod4_val_neg_one
      have hv : ((h₂ 0).val : ℝ) = 3 := by exact_mod_cast h0v
      have hN0 : (N4 0 : ℝ) = 4 := by norm_num [N4_apply]
      rw [congrFun (qVec_def N4 h₂) 0, hv, hN0]
      ring
    · change qVec N4 h₂ 1 = 0
      have h21 : h₂ 1 = 0 := by change -h₁ 1 = 0; rw [h11, neg_zero]
      rw [congrFun (qVec_def N4 h₂) 1, h21, ZMod.val_zero]
      simp
    · change qVec N4 h₂ 2 = 0
      have h22 : h₂ 2 = 0 := by change -h₁ 2 = 0; rw [h12, neg_zero]
      rw [congrFun (qVec_def N4 h₂) 2, h22, ZMod.val_zero]
      simp
  have hsum : qVec N4 h₁ + qVec N4 h₂ = ![2 * Real.pi, 0, 0] := by
    rw [hq1, hq2]
    ext i
    fin_cases i <;> simp; ring
  have h0ne : h₁ 0 ≠ 0 := by change (1 : ZMod 4) ≠ 0; exact zmod4_one_ne_zero
  have hcs : conjSign N4 h₁ = -1 := by
    have c0 : (if h₁ 0 = 0 then (1 : ℂ) else -1) = -1 :=
      ite_eq_right_iff.mpr fun hz ↦ absurd hz h0ne
    have c1 : (if h₁ 1 = 0 then (1 : ℂ) else -1) = 1 :=
      ite_eq_left_iff.mpr fun hne ↦ absurd h11 hne
    have c2 : (if h₁ 2 = 0 then (1 : ℂ) else -1) = 1 :=
      ite_eq_left_iff.mpr fun hne ↦ absurd h12 hne
    rw [conjSign_apply, Fin.prod_univ_three, c0, c1, c2]
    norm_num
  have hstar : star (dispSubgridDFT even_N4 .one (fun r ↦ (u r : ℂ)) h₁) =
      -dispSubgridDFT even_N4 .one (fun r ↦ (u r : ℂ)) h₂ := by
    rw [star_dispSubgridDFT_ofReal even_N4 .one u h₁, hcs, neg_one_mul]
  have hfun : (fun r ↦ (u r : ℂ)) = fun r ↦ if r = (0 : Cell N4) then (1 : ℂ) else 0 := by
    ext r; simp only [u]; split_ifs <;> simp
  have hne_lhs : dispSubgridDFT even_N4 .one (fun r ↦ (u r : ℂ)) h₁ ≠ 0 := by
    rw [hfun]
    exact dispSubgridDFT_delta_one_ne_zero h₁
  have hne_rhs : dispSubgridDFT even_N4 .one (fun r ↦ (u r : ℂ)) h₂ ≠ 0 := by
    intro hz
    have hs := hstar
    rw [hz, neg_zero, star_eq_zero] at hs
    exact hne_lhs hs
  have hne : star (dispSubgridDFT even_N4 .one (fun r ↦ (u r : ℂ)) h₁) ≠
      dispSubgridDFT even_N4 .one (fun r ↦ (u r : ℂ)) h₂ := by
    rw [hstar]
    intro heq
    have h2 : (2 : ℂ) * dispSubgridDFT even_N4 .one (fun r ↦ (u r : ℂ)) h₂ = 0 := by
      linear_combination -heq
    exact hne_rhs ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  exact ⟨hq1, hq2, hsum, hstar, hne⟩

/-- Vector-valued companion counterexample to `conjSign_axis_counterexample` for a real
displacement vector field `uVec` via `star_dispSubgridDFT_ofReal_vec`. -/
theorem conjSign_axis_counterexample_vec :
    let h₁ : Cell N4 := fun i ↦ ((![1, 0, 0] : Fin 3 → ℕ) i : ZMod (N4 i))
    let h₂ : Cell N4 := -h₁
    let uVec : Cell N4 → Fin 3 → ℝ := fun r i ↦ if r = 0 ∧ i = 0 then 1 else 0
    star (dispSubgridDFT even_N4 .one (fun r i ↦ (uVec r i : ℂ)) h₁) =
        -dispSubgridDFT even_N4 .one (fun r i ↦ (uVec r i : ℂ)) h₂ ∧
      star (dispSubgridDFT even_N4 .one (fun r i ↦ (uVec r i : ℂ)) h₁) ≠
        dispSubgridDFT even_N4 .one (fun r i ↦ (uVec r i : ℂ)) h₂ := by
  intro h₁ h₂ uVec
  have h0' : h₁ 0 ≠ 0 := by change (1 : ZMod 4) ≠ 0; exact zmod4_one_ne_zero
  have h1' : h₁ 1 = 0 := rfl
  have h2' : h₁ 2 = 0 := rfl
  have hcs : conjSign N4 h₁ = -1 := by
    have c0 : (if h₁ 0 = 0 then (1 : ℂ) else -1) = -1 :=
      ite_eq_right_iff.mpr fun hz ↦ absurd hz h0'
    have c1 : (if h₁ 1 = 0 then (1 : ℂ) else -1) = 1 :=
      ite_eq_left_iff.mpr fun hne ↦ absurd h1' hne
    have c2 : (if h₁ 2 = 0 then (1 : ℂ) else -1) = 1 :=
      ite_eq_left_iff.mpr fun hne ↦ absurd h2' hne
    rw [conjSign_apply, Fin.prod_univ_three, c0, c1, c2]
    norm_num
  have hstar : star (dispSubgridDFT even_N4 .one (fun r i ↦ (uVec r i : ℂ)) h₁) =
      -dispSubgridDFT even_N4 .one (fun r i ↦ (uVec r i : ℂ)) h₂ := by
    ext i
    rw [Pi.neg_apply, Pi.star_apply, star_dispSubgridDFT_ofReal_vec even_N4 .one uVec h₁ i, hcs,
      neg_one_mul]
  have h0 : dispSubgridDFT even_N4 .one (fun r i ↦ (uVec r i : ℂ)) h₂ 0 ≠ 0 := by
    rw [dispSubgridDFT_pi_apply]
    have hfun : (fun r ↦ (uVec r 0 : ℂ)) =
        fun r ↦ if r = (0 : Cell N4) then (1 : ℂ) else 0 := by
      ext r; by_cases hr : r = 0 <;> simp [uVec, hr]
    rw [hfun]
    exact dispSubgridDFT_delta_one_ne_zero h₂
  have hne : star (dispSubgridDFT even_N4 .one (fun r i ↦ (uVec r i : ℂ)) h₁) ≠
      dispSubgridDFT even_N4 .one (fun r i ↦ (uVec r i : ℂ)) h₂ := by
    rw [hstar]
    intro heq
    have hcomp := congrFun heq 0
    rw [Pi.neg_apply] at hcomp
    have h2 : (2 : ℂ) * dispSubgridDFT even_N4 .one (fun r i ↦ (uVec r i : ℂ)) h₂ 0 = 0 := by
      linear_combination -hcomp
    exact h0 ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  exact ⟨hstar, hne⟩

/-- Exact wavevector sum identity for conjugate indices `h` and `-h` on any periodic cell `N`. -/
theorem qVec_add_neg_eq {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (h : Cell N) :
    qVec N h + qVec N (-h) = fun i ↦ if h i = 0 then 0 else 2 * Real.pi := by
  ext i
  rw [Pi.add_apply, qVec_neg N h i]
  split_ifs with hi
  · simp [qVec_def, hi]
  · ring

/-- For an interior diagonal wavevector `h₁ = ![1, 1, 1]` on `N4`, no discrete wavevector `h₂`
has `q₁ + q₂` equal to any of the three axial vectors `2(π,0,0)*`, `2(0,π,0)*`, `2(0,0,π)*`. -/
theorem qVec_conjugate_sum_not_axis :
    let h₁ : Cell N4 := fun i ↦ ((![1, 1, 1] : Fin 3 → ℕ) i : ZMod (N4 i))
    ∀ h₂ : Cell N4,
      ¬ (qVec N4 h₁ + qVec N4 h₂ = ![2 * Real.pi, 0, 0] ∨
         qVec N4 h₁ + qVec N4 h₂ = ![0, 2 * Real.pi, 0] ∨
         qVec N4 h₁ + qVec N4 h₂ = ![0, 0, 2 * Real.pi]) := by
  intro h₁ h₂ hdisj
  have hpos : ∀ i : Fin 3, 0 < (qVec N4 h₁ + qVec N4 h₂) i := by
    intro i
    have hq1 : qVec N4 h₁ i = Real.pi / 2 := by
      have hv_nat : (h₁ i).val = 1 := by
        fin_cases i <;> exact zmod4_val_one
      have hv : ((h₁ i).val : ℝ) = 1 := by exact_mod_cast hv_nat
      have hN4 : (N4 i : ℝ) = 4 := by fin_cases i <;> norm_num [N4_apply]
      rw [congrFun (qVec_def N4 h₁) i, hv, hN4]
      ring
    rw [Pi.add_apply, hq1]
    linarith [Real.pi_pos, qVec_nonneg N4 h₂ i]
  rcases hdisj with heq | heq | heq
  · have h1 := hpos 1; rw [heq] at h1; simp at h1
  · have h0 := hpos 0; rw [heq] at h0; simp at h0
  · have h0 := hpos 0; rw [heq] at h0; simp at h0

end ConjugationErrata

/-! ### 2. Continuous Integral Scaling Counterexample -/

section ContinuousScalingErratum

/-- Literal counterexample to the continuous scaling formula missing the `- 1` shift in the
complex exponential: exhibits a `2`-homogeneous kernel `cInt` failing the literal scaling
equation at both `λ = 2` and `λ = 1` on `(l₂, l₃) = (1, 0)`. -/
theorem g24ContinuousIntegral_literal_counterexample :
    let cInt : ℝ → ℝ → ℂ := fun l₂ l₃ ↦ ((l₂ ^ 2 + l₃ ^ 2 : ℝ) : ℂ)⁻¹
    (∀ {s : ℝ}, 0 < s → ∀ l₂ l₃, cInt (s * l₂) (s * l₃) = (s : ℂ)⁻¹ ^ 2 * cInt l₂ l₃) ∧
      cInt 1 0 ≠ 0 ∧
      g24ContinuousIntegral cInt (2 * 1) (2 * 0) ≠
        (2 : ℂ)⁻¹ ^ 2 * Complex.exp (Complex.I * (Real.pi : ℂ) * 2 * ((1 : ℂ) + 0)) *
          g24ContinuousIntegral cInt 1 0 ∧
      g24ContinuousIntegral cInt (1 * 1) (1 * 0) ≠
        (1 : ℂ)⁻¹ ^ 2 * Complex.exp (Complex.I * (Real.pi : ℂ) * 1 * ((1 : ℂ) + 0)) *
          g24ContinuousIntegral cInt 1 0 := by
  intro cInt
  have hscale : ∀ {s : ℝ}, 0 < s → ∀ l₂ l₃,
      cInt (s * l₂) (s * l₃) = (s : ℂ)⁻¹ ^ 2 * cInt l₂ l₃ := by
    intro s hs l₂ l₃
    dsimp only [cInt]
    have hpow : (((s * l₂) ^ 2 + (s * l₃) ^ 2 : ℝ) : ℂ) =
        (s : ℂ) ^ 2 * ((l₂ ^ 2 + l₃ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hpow, mul_inv, inv_pow]
  have h10 : cInt 1 0 = 1 := by simp [cInt]
  have hne10 : cInt 1 0 ≠ 0 := by rw [h10]; norm_num
  have hexp1 : Complex.exp (Complex.I * (Real.pi : ℂ) * ((1 : ℂ) + 0)) = -1 := by
    rw [show Complex.I * (Real.pi : ℂ) * ((1 : ℂ) + 0) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hexp2 : Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 : ℂ) + 0)) = 1 := by
    rw [show Complex.I * (Real.pi : ℂ) * ((2 : ℂ) + 0) =
      2 * (Real.pi : ℂ) * Complex.I by ring, Complex.exp_two_pi_mul_I]
  have hlam2 : g24ContinuousIntegral cInt (2 * 1) (2 * 0) ≠
      (2 : ℂ)⁻¹ ^ 2 * Complex.exp (Complex.I * (Real.pi : ℂ) * 2 * ((1 : ℂ) + 0)) *
        g24ContinuousIntegral cInt 1 0 := by
    rw [g24ContinuousIntegral_apply, g24ContinuousIntegral_apply, hscale (by norm_num) 1 0, h10]
    push_cast
    rw [hexp1, show Complex.I * (Real.pi : ℂ) * (2 * 1 + 2 * 0) =
        2 * (Real.pi : ℂ) * Complex.I by ring,
      show Complex.I * (Real.pi : ℂ) * 2 * ((1 : ℂ) + 0) = 2 * (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
    norm_num
  have hlam1 : g24ContinuousIntegral cInt (1 * 1) (1 * 0) ≠
      (1 : ℂ)⁻¹ ^ 2 * Complex.exp (Complex.I * (Real.pi : ℂ) * 1 * ((1 : ℂ) + 0)) *
        g24ContinuousIntegral cInt 1 0 := by
    rw [g24ContinuousIntegral_apply, g24ContinuousIntegral_apply]
    simp only [one_mul, mul_zero, h10]
    push_cast
    rw [hexp1, show Complex.I * (Real.pi : ℂ) * 1 * ((1 : ℂ) + 0) =
      (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
    norm_num
  exact ⟨hscale, hne10, hlam2, hlam1⟩

end ContinuousScalingErratum

/-! ### 3. Section 3 Constitutive Models and Ellipticity Witnesses -/

section Section3ConstitutiveModels

/-- Three-dimensional isotropic elasticity tensor parameterized by shear modulus `μ` and
Poisson's ratio `ν`. -/
noncomputable def isotropicShearPoisson (μ ν : ℝ) : Elasticity.FourthOrderTensor (Fin 3) :=
  Elasticity.isotropicElasticity (2 * μ * (1 + ν) / (3 * (1 - 2 * ν))) μ

theorem isotropicShearPoisson_def (μ ν : ℝ) :
    isotropicShearPoisson μ ν =
      Elasticity.isotropicElasticity (2 * μ * (1 + ν) / (3 * (1 - 2 * ν))) μ := by rfl

@[simp, grind =] theorem isotropicShearPoisson_apply (μ ν : ℝ) (i j k l : Fin 3) :
    isotropicShearPoisson μ ν i j k l =
      Elasticity.isotropicElasticity (2 * μ * (1 + ν) / (3 * (1 - 2 * ν))) μ i j k l := by rfl

/-- Three-dimensional isotropic elasticity tensor parameterized by Young's modulus `E` and
Poisson's ratio `ν`. -/
noncomputable def isotropicYoungPoisson (E ν : ℝ) : Elasticity.FourthOrderTensor (Fin 3) :=
  Elasticity.isotropicElasticity (Elasticity.bulkModulus E ν) (E / (2 * (1 + ν)))

theorem isotropicYoungPoisson_def (E ν : ℝ) :
    isotropicYoungPoisson E ν =
      Elasticity.isotropicElasticity (Elasticity.bulkModulus E ν) (E / (2 * (1 + ν))) := by rfl

@[simp, grind =] theorem isotropicYoungPoisson_apply (E ν : ℝ) (i j k l : Fin 3) :
    isotropicYoungPoisson E ν i j k l =
      Elasticity.isotropicElasticity (Elasticity.bulkModulus E ν)
        (E / (2 * (1 + ν))) i j k l := by rfl

/-- Every isotropic linear elasticity tensor has both minor and major symmetries. -/
theorem isHookeTensor_isotropicElasticity {ι : Type*} [Fintype ι] [DecidableEq ι] (K G : ℝ) :
    Elasticity.IsHookeTensor
      (Elasticity.isotropicElasticity K G : Elasticity.FourthOrderTensor ι) := by
  rw [Elasticity.isHookeTensor_iff, Elasticity.isotropicElasticity_def]
  exact ⟨Elasticity.hasMinorSymm_isotropicTensor _ _, Elasticity.hasMajorSymm_isotropicTensor _ _⟩

/-- Positive definiteness of the `6 × 6` Voigt matrix of 3D isotropic elasticity for
`K, G > 0`. -/
theorem posDef_voigtMatrixOfTensor_isotropicElasticity {K G : ℝ} (hK : 0 < K) (hG : 0 < G) :
    (Elasticity.voigtMatrixOfTensor (Elasticity.isotropicElasticity K G)).PosDef :=
  posDef_voigtMatrixOfTensor (isHookeTensor_isotropicElasticity K G) fun _ hE hne ↦
    Elasticity.frobenius_inner_isotropicElasticity_pos hK hG hE hne

/-- Nonvanishing determinant of the `6 × 6` Voigt matrix of 3D isotropic elasticity for
`K, G > 0`. -/
theorem det_voigtMatrixOfTensor_isotropicElasticity_ne_zero {K G : ℝ} (hK : 0 < K) (hG : 0 < G) :
    (Elasticity.voigtMatrixOfTensor (Elasticity.isotropicElasticity K G)).det ≠ 0 :=
  (posDef_voigtMatrixOfTensor_isotropicElasticity hK hG).det_pos.ne'

/-- Strong ellipticity of 3D isotropic elasticity for `K, G > 0`. -/
theorem posDef_acousticTensor_isotropicElasticity_fin_three {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    {n : Fin 3 → ℝ} (hn : n ≠ 0) :
    (Elasticity.acousticTensor (Elasticity.isotropicElasticity K G) n).PosDef :=
  Elasticity.posDef_acousticTensor_isotropicElasticity hG
    (by simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith) hn

theorem isHookeTensor_isotropicShearPoisson (μ ν : ℝ) :
    Elasticity.IsHookeTensor (isotropicShearPoisson μ ν) := by
  rw [isotropicShearPoisson_def]
  exact isHookeTensor_isotropicElasticity _ _

theorem posDef_voigtMatrixOfTensor_isotropicShearPoisson {μ ν : ℝ} (hμ : 0 < μ) (hν1 : -1 < ν)
    (hν2 : ν < 1 / 2) :
    (Elasticity.voigtMatrixOfTensor (isotropicShearPoisson μ ν)).PosDef := by
  rw [isotropicShearPoisson_def]
  exact posDef_voigtMatrixOfTensor_isotropicElasticity
    (div_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hμ

theorem det_voigtMatrixOfTensor_isotropicShearPoisson_ne_zero {μ ν : ℝ} (hμ : 0 < μ)
    (hν1 : -1 < ν) (hν2 : ν < 1 / 2) :
    (Elasticity.voigtMatrixOfTensor (isotropicShearPoisson μ ν)).det ≠ 0 :=
  (posDef_voigtMatrixOfTensor_isotropicShearPoisson hμ hν1 hν2).det_pos.ne'

theorem posDef_acousticTensor_isotropicShearPoisson {μ ν : ℝ} (hμ : 0 < μ) (hν1 : -1 < ν)
    (hν2 : ν < 1 / 2) {n : Fin 3 → ℝ} (hn : n ≠ 0) :
    (Elasticity.acousticTensor (isotropicShearPoisson μ ν) n).PosDef := by
  rw [isotropicShearPoisson_def]
  exact posDef_acousticTensor_isotropicElasticity_fin_three
    (div_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hμ hn

/-- Expresses `isotropicShearPoisson μ ν` as a `cubicTensor` with Lamé-Poisson Voigt moduli. -/
theorem cubicTensor_isotropicShearPoisson {μ ν : ℝ} (hν : 1 - 2 * ν ≠ 0) :
    isotropicShearPoisson μ ν =
      cubicTensor (2 * μ * (1 - ν) / (1 - 2 * ν)) (2 * μ * ν / (1 - 2 * ν)) μ := by
  rw [isotropicShearPoisson_def, ← cubicTensor_isotropic]
  refine congrArg₂ (fun a b ↦ cubicTensor a b μ) ?_ ?_ <;> (field_simp [hν]; ring)

theorem isHookeTensor_isotropicYoungPoisson (E ν : ℝ) :
    Elasticity.IsHookeTensor (isotropicYoungPoisson E ν) := by
  rw [isotropicYoungPoisson_def]
  exact isHookeTensor_isotropicElasticity _ _

theorem posDef_voigtMatrixOfTensor_isotropicYoungPoisson {E ν : ℝ} (hE : 0 < E) (hν1 : -1 < ν)
    (hν2 : ν < 1 / 2) :
    (Elasticity.voigtMatrixOfTensor (isotropicYoungPoisson E ν)).PosDef := by
  rw [isotropicYoungPoisson_def]
  exact posDef_voigtMatrixOfTensor_isotropicElasticity
    (Elasticity.bulkModulus_pos hE hν2) (div_pos hE (by linarith))

theorem det_voigtMatrixOfTensor_isotropicYoungPoisson_ne_zero {E ν : ℝ} (hE : 0 < E)
    (hν1 : -1 < ν) (hν2 : ν < 1 / 2) :
    (Elasticity.voigtMatrixOfTensor (isotropicYoungPoisson E ν)).det ≠ 0 :=
  (posDef_voigtMatrixOfTensor_isotropicYoungPoisson hE hν1 hν2).det_pos.ne'

theorem posDef_acousticTensor_isotropicYoungPoisson {E ν : ℝ} (hE : 0 < E) (hν1 : -1 < ν)
    (hν2 : ν < 1 / 2) {n : Fin 3 → ℝ} (hn : n ≠ 0) :
    (Elasticity.acousticTensor (isotropicYoungPoisson E ν) n).PosDef := by
  rw [isotropicYoungPoisson_def]
  exact posDef_acousticTensor_isotropicElasticity_fin_three
    (Elasticity.bulkModulus_pos hE hν2) (div_pos hE (by linarith)) hn

theorem isHookeTensor_smul {ι : Type*} (c : ℝ) {W : Elasticity.FourthOrderTensor ι}
    (hW : Elasticity.IsHookeTensor W) : Elasticity.IsHookeTensor (c • W) := by
  rw [Elasticity.isHookeTensor_iff] at hW ⊢
  exact ⟨Elasticity.hasMinorSymm_smul c hW.1, Elasticity.hasMajorSymm_smul c hW.2⟩

theorem posDef_voigtMatrixOfTensor_smul {c : ℝ} (hc : 0 < c)
    {W : Elasticity.FourthOrderTensor (Fin 3)}
    (hW : (Elasticity.voigtMatrixOfTensor W).PosDef) :
    (Elasticity.voigtMatrixOfTensor (c • W)).PosDef := by
  have hmat : Elasticity.voigtMatrixOfTensor (c • W) = c • Elasticity.voigtMatrixOfTensor W := by
    ext a b; simp [Elasticity.voigtMatrixOfTensor_apply]
  rw [hmat]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (Matrix.isHermitian_iff_isSymm.mp hW.isHermitian).smul c
  · rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hc (by simpa only [star_trivial] using hW.dotProduct_mulVec_pos hx)

theorem posDef_acousticTensor_smul {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    {W : Elasticity.FourthOrderTensor ι} {n : ι → ℝ}
    (hW : (Elasticity.acousticTensor W n).PosDef) :
    (Elasticity.acousticTensor (c • W) n).PosDef := by
  rw [Elasticity.acousticTensor_smul_left]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (Matrix.isHermitian_iff_isSymm.mp hW.isHermitian).smul c
  · rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hc (by simpa only [star_trivial] using hW.dotProduct_mulVec_pos hx)

theorem isHookeTensor_add {ι : Type*} {W₁ W₂ : Elasticity.FourthOrderTensor ι}
    (h₁ : Elasticity.IsHookeTensor W₁) (h₂ : Elasticity.IsHookeTensor W₂) :
    Elasticity.IsHookeTensor (W₁ + W₂) := by
  rw [Elasticity.isHookeTensor_iff] at h₁ h₂ ⊢
  exact ⟨Elasticity.hasMinorSymm_add h₁.1 h₂.1, Elasticity.hasMajorSymm_add h₁.2 h₂.2⟩

theorem posDef_voigtMatrixOfTensor_add {W₁ W₂ : Elasticity.FourthOrderTensor (Fin 3)}
    (h₁ : (Elasticity.voigtMatrixOfTensor W₁).PosDef)
    (h₂ : (Elasticity.voigtMatrixOfTensor W₂).PosDef) :
    (Elasticity.voigtMatrixOfTensor (W₁ + W₂)).PosDef := by
  have hmat : Elasticity.voigtMatrixOfTensor (W₁ + W₂) =
      Elasticity.voigtMatrixOfTensor W₁ + Elasticity.voigtMatrixOfTensor W₂ := by
    ext a b; simp [Elasticity.voigtMatrixOfTensor_apply]
  rw [hmat]
  exact h₁.add h₂

theorem posDef_acousticTensor_add {ι : Type*} [Fintype ι]
    {W₁ W₂ : Elasticity.FourthOrderTensor ι} {n : ι → ℝ}
    (h₁ : (Elasticity.acousticTensor W₁ n).PosDef)
    (h₂ : (Elasticity.acousticTensor W₂ n).PosDef) :
    (Elasticity.acousticTensor (W₁ + W₂) n).PosDef := by
  rw [Elasticity.acousticTensor_add_left]
  exact h₁.add h₂

/-- Homogeneous isotropic matrix stiffness tensor in GPa (`μ = 132.30 GPa`, `ν = 0.26`). -/
noncomputable def sec31MatrixTensor : Elasticity.FourthOrderTensor (Fin 3) :=
  isotropicShearPoisson 132.30 0.26

theorem sec31MatrixTensor_def : sec31MatrixTensor = isotropicShearPoisson 132.30 0.26 := by rfl

@[simp, grind =] theorem sec31MatrixTensor_apply (i j k l : Fin 3) :
    sec31MatrixTensor i j k l = Elasticity.isotropicElasticity
      (2 * (132.30 : ℝ) * (1 + 0.26) / (3 * (1 - 2 * 0.26))) 132.30 i j k l := by rfl

/-- Reference medium stiffness tensor `0.8 • sec31MatrixTensor` for the cubic-void benchmark. -/
noncomputable def sec32RefTensor : Elasticity.FourthOrderTensor (Fin 3) :=
  (0.8 : ℝ) • sec31MatrixTensor

theorem sec32RefTensor_def : sec32RefTensor = (0.8 : ℝ) • sec31MatrixTensor := by rfl

@[simp, grind =] theorem sec32RefTensor_apply (i j k l : Fin 3) :
    sec32RefTensor i j k l = (0.8 : ℝ) * Elasticity.isotropicElasticity
      (2 * (132.30 : ℝ) * (1 + 0.26) / (3 * (1 - 2 * 0.26))) 132.30 i j k l := by rfl

/-- Hard spherical glass inclusion stiffness tensor (`E = 72 GPa`, `ν = 0.22`). -/
noncomputable def sec33GlassTensor : Elasticity.FourthOrderTensor (Fin 3) :=
  isotropicYoungPoisson 72 0.22

theorem sec33GlassTensor_def : sec33GlassTensor = isotropicYoungPoisson 72 0.22 := by rfl

@[simp, grind =] theorem sec33GlassTensor_apply (i j k l : Fin 3) :
    sec33GlassTensor i j k l = Elasticity.isotropicElasticity
      (Elasticity.bulkModulus 72 0.22) (72 / (2 * (1 + 0.22))) i j k l := by rfl

/-- Soft polyamide matrix stiffness tensor (`E = 2.1 GPa`, `ν = 0.3`). -/
noncomputable def sec33PolyamideTensor : Elasticity.FourthOrderTensor (Fin 3) :=
  isotropicYoungPoisson 2.1 0.3

theorem sec33PolyamideTensor_def :
    sec33PolyamideTensor = isotropicYoungPoisson 2.1 0.3 := by rfl

@[simp, grind =] theorem sec33PolyamideTensor_apply (i j k l : Fin 3) :
    sec33PolyamideTensor i j k l = Elasticity.isotropicElasticity
      (Elasticity.bulkModulus 2.1 0.3) (2.1 / (2 * (1 + 0.3))) i j k l := by rfl

/-- Arithmetic-mean reference medium stiffness
`0.5 • (sec33PolyamideTensor + sec33GlassTensor)`. -/
noncomputable def sec33RefTensor : Elasticity.FourthOrderTensor (Fin 3) :=
  (0.5 : ℝ) • (sec33PolyamideTensor + sec33GlassTensor)

theorem sec33RefTensor_def :
    sec33RefTensor = (0.5 : ℝ) • (sec33PolyamideTensor + sec33GlassTensor) := by rfl

@[simp, grind =] theorem sec33RefTensor_apply (i j k l : Fin 3) :
    sec33RefTensor i j k l = (0.5 : ℝ) *
      (Elasticity.isotropicElasticity (Elasticity.bulkModulus 2.1 0.3)
          (2.1 / (2 * (1 + 0.3))) i j k l +
        Elasticity.isotropicElasticity (Elasticity.bulkModulus 72 0.22)
          (72 / (2 * (1 + 0.22))) i j k l) := by rfl

/-- Reference bulk modulus `k₀ = α * k_m + (1 - α) * (C * k_m)` with `α = 0.55` for `C < 1`
and `α = 0.45` for `C ≥ 1` in the elastic-contrast benchmark. -/
noncomputable def sec34RefBulk (k_m C : ℝ) : ℝ :=
  (if C < 1 then 0.55 else 0.45) * k_m + (1 - (if C < 1 then 0.55 else 0.45)) * (C * k_m)

theorem sec34RefBulk_def : sec34RefBulk = fun k_m C ↦
    (if C < 1 then 0.55 else 0.45) * k_m +
      (1 - (if C < 1 then 0.55 else 0.45)) * (C * k_m) := by rfl

@[simp, grind =] theorem sec34RefBulk_apply (k_m C : ℝ) : sec34RefBulk k_m C =
    (if C < 1 then 0.55 else 0.45) * k_m +
      (1 - (if C < 1 then 0.55 else 0.45)) * (C * k_m) := by rfl

/-- Reference isotropic stiffness tensor with bulk modulus `sec34RefBulk k_m C` and fixed Poisson
ratio `ν = 0.125`. -/
noncomputable def sec34RefTensor (k_m C : ℝ) : Elasticity.FourthOrderTensor (Fin 3) :=
  Elasticity.isotropicElasticity (sec34RefBulk k_m C)
    (3 * (1 - 2 * (0.125 : ℝ)) * sec34RefBulk k_m C / (2 * (1 + (0.125 : ℝ))))

theorem sec34RefTensor_def : sec34RefTensor = fun k_m C ↦
    Elasticity.isotropicElasticity (sec34RefBulk k_m C)
      (3 * (1 - 2 * (0.125 : ℝ)) * sec34RefBulk k_m C / (2 * (1 + (0.125 : ℝ)))) := by rfl

@[simp, grind =] theorem sec34RefTensor_apply (k_m C : ℝ) (i j k l : Fin 3) :
    sec34RefTensor k_m C i j k l = Elasticity.isotropicElasticity (sec34RefBulk k_m C)
      (3 * (1 - 2 * (0.125 : ℝ)) * sec34RefBulk k_m C / (2 * (1 + (0.125 : ℝ))))
      i j k l := by rfl

/-- Piecewise-constant stiffness field vanishing inside a void region `inVoid` and equal to
`lam_m` in the surrounding matrix. -/
def cubicVoidStiffness (N : Fin 3 → ℕ) (inVoid : Cell N → Prop) [DecidablePred inVoid]
    (lam_m : Elasticity.FourthOrderTensor (Fin 3)) (r : Cell N) :
    Elasticity.FourthOrderTensor (Fin 3) :=
  if inVoid r then 0 else lam_m

theorem cubicVoidStiffness_def (N : Fin 3 → ℕ) (inVoid : Cell N → Prop) [DecidablePred inVoid]
    (lam_m : Elasticity.FourthOrderTensor (Fin 3)) :
    cubicVoidStiffness N inVoid lam_m = fun r ↦ if inVoid r then 0 else lam_m := by rfl

@[simp, grind =] theorem cubicVoidStiffness_apply (N : Fin 3 → ℕ) (inVoid : Cell N → Prop)
    [DecidablePred inVoid] (lam_m : Elasticity.FourthOrderTensor (Fin 3)) (r : Cell N)
    (i j k l : Fin 3) :
    cubicVoidStiffness N inVoid lam_m r i j k l = if inVoid r then 0 else lam_m i j k l := by
  simp only [cubicVoidStiffness_def]; split_ifs <;> rfl

theorem isHookeTensor_cubicVoidStiffness (N : Fin 3 → ℕ) (inVoid : Cell N → Prop)
    [DecidablePred inVoid] {lam_m : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam : Elasticity.IsHookeTensor lam_m) (r : Cell N) :
    Elasticity.IsHookeTensor (cubicVoidStiffness N inVoid lam_m r) := by
  rw [cubicVoidStiffness_def]
  dsimp only
  split_ifs
  · rw [Elasticity.isHookeTensor_iff, Elasticity.hasMinorSymm_iff, Elasticity.hasMajorSymm_iff]
    exact ⟨fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ ↦ rfl⟩
  · exact hlam

theorem isHookeTensor_sec31MatrixTensor : Elasticity.IsHookeTensor sec31MatrixTensor :=
  isHookeTensor_isotropicShearPoisson 132.30 0.26

theorem posDef_voigtMatrixOfTensor_sec31MatrixTensor :
    (Elasticity.voigtMatrixOfTensor sec31MatrixTensor).PosDef :=
  posDef_voigtMatrixOfTensor_isotropicShearPoisson (by norm_num) (by norm_num) (by norm_num)

theorem det_voigtMatrixOfTensor_sec31MatrixTensor_ne_zero :
    (Elasticity.voigtMatrixOfTensor sec31MatrixTensor).det ≠ 0 :=
  posDef_voigtMatrixOfTensor_sec31MatrixTensor.det_pos.ne'

theorem posDef_acousticTensor_sec31MatrixTensor {n : Fin 3 → ℝ} (hn : n ≠ 0) :
    (Elasticity.acousticTensor sec31MatrixTensor n).PosDef :=
  posDef_acousticTensor_isotropicShearPoisson (by norm_num) (by norm_num) (by norm_num) hn

theorem isHookeTensor_sec32RefTensor : Elasticity.IsHookeTensor sec32RefTensor :=
  isHookeTensor_smul 0.8 isHookeTensor_sec31MatrixTensor

theorem posDef_voigtMatrixOfTensor_sec32RefTensor :
    (Elasticity.voigtMatrixOfTensor sec32RefTensor).PosDef :=
  posDef_voigtMatrixOfTensor_smul (by norm_num) posDef_voigtMatrixOfTensor_sec31MatrixTensor

theorem det_voigtMatrixOfTensor_sec32RefTensor_ne_zero :
    (Elasticity.voigtMatrixOfTensor sec32RefTensor).det ≠ 0 :=
  posDef_voigtMatrixOfTensor_sec32RefTensor.det_pos.ne'

theorem posDef_acousticTensor_sec32RefTensor {n : Fin 3 → ℝ} (hn : n ≠ 0) :
    (Elasticity.acousticTensor sec32RefTensor n).PosDef :=
  posDef_acousticTensor_smul (by norm_num) (posDef_acousticTensor_sec31MatrixTensor hn)

theorem isHookeTensor_sec33GlassTensor : Elasticity.IsHookeTensor sec33GlassTensor :=
  isHookeTensor_isotropicYoungPoisson 72 0.22

theorem posDef_voigtMatrixOfTensor_sec33GlassTensor :
    (Elasticity.voigtMatrixOfTensor sec33GlassTensor).PosDef :=
  posDef_voigtMatrixOfTensor_isotropicYoungPoisson (by norm_num) (by norm_num) (by norm_num)

theorem det_voigtMatrixOfTensor_sec33GlassTensor_ne_zero :
    (Elasticity.voigtMatrixOfTensor sec33GlassTensor).det ≠ 0 :=
  posDef_voigtMatrixOfTensor_sec33GlassTensor.det_pos.ne'

theorem posDef_acousticTensor_sec33GlassTensor {n : Fin 3 → ℝ} (hn : n ≠ 0) :
    (Elasticity.acousticTensor sec33GlassTensor n).PosDef :=
  posDef_acousticTensor_isotropicYoungPoisson (by norm_num) (by norm_num) (by norm_num) hn

theorem isHookeTensor_sec33PolyamideTensor : Elasticity.IsHookeTensor sec33PolyamideTensor :=
  isHookeTensor_isotropicYoungPoisson 2.1 0.3

theorem posDef_voigtMatrixOfTensor_sec33PolyamideTensor :
    (Elasticity.voigtMatrixOfTensor sec33PolyamideTensor).PosDef :=
  posDef_voigtMatrixOfTensor_isotropicYoungPoisson (by norm_num) (by norm_num) (by norm_num)

theorem det_voigtMatrixOfTensor_sec33PolyamideTensor_ne_zero :
    (Elasticity.voigtMatrixOfTensor sec33PolyamideTensor).det ≠ 0 :=
  posDef_voigtMatrixOfTensor_sec33PolyamideTensor.det_pos.ne'

theorem posDef_acousticTensor_sec33PolyamideTensor {n : Fin 3 → ℝ} (hn : n ≠ 0) :
    (Elasticity.acousticTensor sec33PolyamideTensor n).PosDef :=
  posDef_acousticTensor_isotropicYoungPoisson (by norm_num) (by norm_num) (by norm_num) hn

theorem isHookeTensor_sec33RefTensor : Elasticity.IsHookeTensor sec33RefTensor :=
  isHookeTensor_smul 0.5
    (isHookeTensor_add isHookeTensor_sec33PolyamideTensor isHookeTensor_sec33GlassTensor)

theorem posDef_voigtMatrixOfTensor_sec33RefTensor :
    (Elasticity.voigtMatrixOfTensor sec33RefTensor).PosDef :=
  posDef_voigtMatrixOfTensor_smul (by norm_num)
    (posDef_voigtMatrixOfTensor_add posDef_voigtMatrixOfTensor_sec33PolyamideTensor
      posDef_voigtMatrixOfTensor_sec33GlassTensor)

theorem det_voigtMatrixOfTensor_sec33RefTensor_ne_zero :
    (Elasticity.voigtMatrixOfTensor sec33RefTensor).det ≠ 0 :=
  posDef_voigtMatrixOfTensor_sec33RefTensor.det_pos.ne'

theorem posDef_acousticTensor_sec33RefTensor {n : Fin 3 → ℝ} (hn : n ≠ 0) :
    (Elasticity.acousticTensor sec33RefTensor n).PosDef :=
  posDef_acousticTensor_smul (by norm_num)
    (posDef_acousticTensor_add (posDef_acousticTensor_sec33PolyamideTensor hn)
      (posDef_acousticTensor_sec33GlassTensor hn))

theorem sec34RefBulk_pos {k_m C : ℝ} (hk : 0 < k_m) (hC : 0 < C) : 0 < sec34RefBulk k_m C := by
  rw [sec34RefBulk_apply]
  split_ifs
  · positivity
  · positivity

theorem isHookeTensor_sec34RefTensor (k_m C : ℝ) :
    Elasticity.IsHookeTensor (sec34RefTensor k_m C) := by
  rw [sec34RefTensor_def]
  exact isHookeTensor_isotropicElasticity _ _

theorem posDef_voigtMatrixOfTensor_sec34RefTensor {k_m C : ℝ} (hk : 0 < k_m) (hC : 0 < C) :
    (Elasticity.voigtMatrixOfTensor (sec34RefTensor k_m C)).PosDef := by
  rw [sec34RefTensor_def]
  have hK := sec34RefBulk_pos hk hC
  exact posDef_voigtMatrixOfTensor_isotropicElasticity hK (by positivity)

theorem det_voigtMatrixOfTensor_sec34RefTensor_ne_zero {k_m C : ℝ} (hk : 0 < k_m) (hC : 0 < C) :
    (Elasticity.voigtMatrixOfTensor (sec34RefTensor k_m C)).det ≠ 0 :=
  (posDef_voigtMatrixOfTensor_sec34RefTensor hk hC).det_pos.ne'

theorem posDef_acousticTensor_sec34RefTensor {k_m C : ℝ} (hk : 0 < k_m) (hC : 0 < C)
    {n : Fin 3 → ℝ} (hn : n ≠ 0) :
    (Elasticity.acousticTensor (sec34RefTensor k_m C) n).PosDef := by
  rw [sec34RefTensor_def]
  have hK := sec34RefBulk_pos hk hC
  exact posDef_acousticTensor_isotropicElasticity_fin_three hK (by positivity) hn

end Section3ConstitutiveModels

/-! ### 4. Joint Non-Vacuity Witnesses and Concrete Instantiations -/

section JointNonVacuity

/-- Joint non-vacuity witness showing that all hypotheses and conclusions of
`collapsed_lippmannSchwinger_direct_iff`, `depSchemeStep_appliedStress_fixed_iff`, and
`strainSchemeStep_appliedStress_fixed_iff_eq` hold simultaneously under nonzero applied
hydrostatic pressure `sigmaA = (-300 : ℝ) • 1` on `N4 = ![4, 4, 4]` with
`lam0 = sec32RefTensor`. -/
theorem joint_nonvacuity_equilibrium_witness :
    let lam0 := sec32RefTensor
    let sigmaA : Matrix (Fin 3) (Fin 3) ℝ := (-300 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let epsBar := applySymmInv lam0 sigmaA
    let lam : Cell N4 → Elasticity.FourthOrderTensor (Fin 3) := fun _ ↦ lam0
    let eps0 : Cell N4 → Matrix (Fin 3) (Fin 3) ℝ := 0
    let u : Cell N4 → Fin 3 → ℝ := 0
    let s : DepState N4 := (0, epsBar)
    Elasticity.HasMinorSymm lam0 ∧
      (Elasticity.voigtMatrixOfTensor lam0).det ≠ 0 ∧
      (∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef) ∧
      sigmaA.IsSymm ∧
      sigmaA ≠ 0 ∧
      (∀ r, Elasticity.HasMinorSymm (lam r)) ∧
      IsRealDispFourier N4 s.1 ∧
      s.2.IsSymm ∧
      dispDFT (fun r i ↦ (u r i : ℂ)) 0 = 0 ∧
      dispDFT (fun r i ↦ (u r i : ℂ)) (piMode N4) = 0 ∧
      (∀ r, totalForce even_N4 epsBar lam eps0 u r = 0) ∧
      (∀ h : Cell N4, dispDFT (fun r i ↦ (u r i : ℂ)) h =
        -(tetGreen lam0 (qVec N4 h)).map Complex.ofReal *ᵥ
          (polT1Hat epsBar lam lam0 eps0 u h *ᵥ star (tetSymbol (qVec N4 h)) -
            polT2Hat epsBar lam lam0 eps0 u h *ᵥ tetSymbol (qVec N4 h))) ∧
      avgField (finalStress epsBar lam eps0 u) = sigmaA ∧
      depSchemeStep_appliedStress lam0 sigmaA lam eps0 s = s ∧
      strainSchemeStep_appliedStress lam0 sigmaA lam eps0 (depToStrainState s) =
        depToStrainState s := by
  intro lam0 sigmaA epsBar lam eps0 u s
  have hlam0 : Elasticity.HasMinorSymm lam0 :=
    (Elasticity.isHookeTensor_iff.mp isHookeTensor_sec32RefTensor).1
  have hdet : (Elasticity.voigtMatrixOfTensor lam0).det ≠ 0 :=
    det_voigtMatrixOfTensor_sec32RefTensor_ne_zero
  have hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef :=
    fun _ hn ↦ posDef_acousticTensor_sec32RefTensor hn
  have hsigmaA : sigmaA.IsSymm := (Matrix.isSymm_one).smul (-300 : ℝ)
  have hsigmaA_ne : sigmaA ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    simp [sigmaA] at h00
  have hlam : ∀ r, Elasticity.HasMinorSymm (lam r) := fun _ ↦ hlam0
  have hu_dft : dispDFT (fun r i ↦ (u r i : ℂ)) = 0 := by
    ext h i
    simp [u, dispDFT_apply, scDFT_apply]
  have hu0 : dispDFT (fun r i ↦ (u r i : ℂ)) 0 = 0 := by rw [hu_dft]; rfl
  have hupi : dispDFT (fun r i ↦ (u r i : ℂ)) (piMode N4) = 0 := by rw [hu_dft]; rfl
  have hs1 : IsRealDispFourier N4 s.1 := by
    rw [isRealDispFourier_iff]; intro h i; simp [s]
  have hs2 : s.2.IsSymm := isSymm_applySymmInv lam0 sigmaA
  have hconst_stress : ∀ K k r, stressField lam eps0 (totalStrain epsBar K k u) r = sigmaA := by
    intro K k r
    have hfl : fluctStrain K k u r = 0 := by
      ext i j
      cases K <;> cases k <;> simp [fluctStrain_apply, tetOpA1_def, centralSymmTetOp_def, u]
    rw [stressField_apply, totalStrain_apply, hfl, add_zero]
    change Elasticity.applyMatrix lam0 (epsBar - 0) = sigmaA
    rw [sub_zero]
    exact applyMatrix_applySymmInv hlam0 hdet hsigmaA
  have hforce : ∀ r, totalForce even_N4 epsBar lam eps0 u r = 0 := by
    intro r; ext i
    have hsub : ∀ k, subgridForce even_N4 epsBar lam eps0 k u r i = 0 := by
      intro k
      rw [subgridForce_apply]
      split_ifs
      · refine Finset.sum_eq_zero fun K _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hzero_sum (s : Fin 4 → Cell N4) :
            (∑ a : Fin 4, tetSign j a *
              stressField lam eps0 (totalStrain epsBar K k u) (r - s a) i j) = 0 := by
          have hcon : ∀ a : Fin 4,
              tetSign j a * stressField lam eps0 (totalStrain epsBar K k u) (r - s a) i j =
                tetSign j a * sigmaA i j := fun a ↦ by rw [hconst_stress]
          simp_rw [hcon, ← Finset.sum_mul, tetSign_sum_eq_zero, zero_mul]
        rw [hzero_sum, mul_zero, mul_zero]
      · rfl
    rw [totalForce_apply, hsub .one, hsub .two, Pi.zero_apply]
    norm_num
  have hls : ∀ h : Cell N4, dispDFT (fun r i ↦ (u r i : ℂ)) h =
      -(tetGreen lam0 (qVec N4 h)).map Complex.ofReal *ᵥ
        (polT1Hat epsBar lam lam0 eps0 u h *ᵥ star (tetSymbol (qVec N4 h)) -
          polT2Hat epsBar lam lam0 eps0 u h *ᵥ tetSymbol (qVec N4 h)) :=
    (collapsed_lippmannSchwinger_direct_iff even_N4 epsBar lam eps0 hlam0 hellip hu0 hupi).mp
      hforce
  have havg : avgField (finalStress epsBar lam eps0 u) = sigmaA := by
    have hfl1 : ∀ r, fluctStrainT1 u r = 0 := fun r ↦ by
      ext i j; simp [fluctStrainT1_apply, tetOpA1_def, u]
    have hfl2 : ∀ r, fluctStrainT2 u r = 0 := fun r ↦ by
      ext i j; simp [fluctStrainT2_apply, centralSymmTetOp_def, u]
    have hpt : finalStress epsBar lam eps0 u = fun _ ↦ sigmaA := funext fun r ↦ by
      rw [finalStress_apply, stressT1_apply, stressT2_apply, stressField_apply, stressField_apply,
        totalStrainT1_apply, totalStrainT2_apply, hfl1 r, hfl2 r, add_zero]
      change (1 / 2 : ℝ) • (Elasticity.applyMatrix lam0 (epsBar - 0) +
        Elasticity.applyMatrix lam0 (epsBar - 0)) = sigmaA
      rw [sub_zero, applyMatrix_applySymmInv hlam0 hdet hsigmaA, ← two_smul ℝ sigmaA, smul_smul]
      norm_num
    rw [hpt, avgField_const]
  have hs_real : (fun r i ↦ (dispIFT s.1 r i).re) = u := by
    ext r i; simp [s, u]
  have hdep_fix : depSchemeStep_appliedStress lam0 sigmaA lam eps0 s = s := by
    rw [depSchemeStep_appliedStress_fixed_iff even_N4 hlam0 hdet hellip sigmaA hsigmaA lam hlam
      eps0 hs1 hs2, hs_real]
    exact ⟨hforce, havg⟩
  have hstr_fix : strainSchemeStep_appliedStress lam0 sigmaA lam eps0 (depToStrainState s) =
      depToStrainState s := by
    rw [strainSchemeStep_appliedStress_fixed_iff_eq even_N4 hlam0 hdet hellip sigmaA hsigmaA lam
      hlam eps0 hs1 hs2, hs_real]
    exact ⟨hforce, havg⟩
  exact ⟨hlam0, hdet, hellip, hsigmaA, hsigmaA_ne, hlam, hs1, hs2, hu0, hupi, hforce, hls, havg,
    hdep_fix, hstr_fix⟩

/-- Nonzero displacement state witness on `N4 = ![4, 4, 4]` with homogeneous matrix stiffness
`sec31MatrixTensor`, exhibiting real Fourier symmetry, nonzero `fluctStrainT1`, and strictly
positive `residualL2Norm`. -/
theorem nonzero_disp_residual_witness :
    let uNZ : Cell N4 → Fin 3 → ℝ := fun r ↦ if r = 0 then ![1, 0, 0] else 0
    let lam0 := sec31MatrixTensor
    let lam : Cell N4 → Elasticity.FourthOrderTensor (Fin 3) := fun _ ↦ lam0
    let epsBar : Matrix (Fin 3) (Fin 3) ℝ := 0
    let eps0 : Cell N4 → Matrix (Fin 3) (Fin 3) ℝ := 0
    IsRealDispFourier N4 (dispDFT (fun r i ↦ (uNZ r i : ℂ))) ∧
      fluctStrainT1 uNZ 0 ≠ 0 ∧
      0 < residualL2Norm even_N4 epsBar lam eps0 uNZ := by
  intro uNZ lam0 lam epsBar eps0
  have hreal : IsRealDispFourier N4 (dispDFT (fun r i ↦ (uNZ r i : ℂ))) :=
    isRealDispFourier_dispDFT uNZ
  have hfl_ne : fluctStrainT1 uNZ 0 ≠ 0 := by
    intro hz
    have h00 := congrFun (congrFun hz 0) 0
    rw [fluctStrainT1_apply, Matrix.zero_apply, tetOpA1_def, Fin.sum_univ_four] at h00
    have hc1 : cornerShift N4 1 ≠ 0 := fun h ↦ by
      have h1 := congrFun h 1
      change (-1 : ZMod 4) = 0 at h1
      exact absurd h1 (by decide)
    have hc2 : cornerShift N4 2 ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0
      change (-1 : ZMod 4) = 0 at h0
      exact absurd h0 (by decide)
    have hc3 : cornerShift N4 3 ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0
      change (-1 : ZMod 4) = 0 at h0
      exact absurd h0 (by decide)
    have hc0 : (0 : Cell N4) + cornerShift N4 0 = 0 := by
      ext i; fin_cases i <;> rfl
    have hu1 : uNZ (0 + cornerShift N4 1) = 0 := by
      rw [zero_add]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hc1
    have hu2 : uNZ (0 + cornerShift N4 2) = 0 := by
      rw [zero_add]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hc2
    have hu3 : uNZ (0 + cornerShift N4 3) = 0 := by
      rw [zero_add]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hc3
    rw [hc0, tetSign_zero, hu1, hu2, hu3] at h00
    simp only [uNZ, ↓reduceIte, Matrix.cons_val_zero, Pi.zero_apply, mul_zero, add_zero,
      mul_one] at h00
    norm_num at h00
  have hres_pos : 0 < residualL2Norm even_N4 epsBar lam eps0 uNZ := by
    refine lt_of_le_of_ne (residualL2Norm_nonneg even_N4 epsBar lam eps0 uNZ) fun h0 ↦ ?_
    have hfor := (residualL2Norm_eq_zero_iff even_N4 epsBar lam eps0 uNZ).mp h0.symm
    have hlam0 : Elasticity.HasMinorSymm lam0 :=
      (Elasticity.isHookeTensor_iff.mp isHookeTensor_sec31MatrixTensor).1
    have hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef :=
      fun _ hn ↦ posDef_acousticTensor_sec31MatrixTensor hn
    have hpol1 : ∀ h : Cell N4, polT1Hat epsBar lam lam0 eps0 uNZ h = 0 := fun h ↦ by
      rw [polT1Hat_apply]
      have hpt : (fun r ↦ (polT1 epsBar lam lam0 eps0 uNZ r).map Complex.ofReal) = 0 := by
        ext r i j
        simp [polT1_apply, stressT1_apply, stressField_apply, lam, eps0]
      rw [hpt, scDFT_zero, Pi.zero_apply]
    have hpol2 : ∀ h : Cell N4, polT2Hat epsBar lam lam0 eps0 uNZ h = 0 := fun h ↦ by
      rw [polT2Hat_apply]
      have hpt : (fun r ↦ (polT2 epsBar lam lam0 eps0 uNZ r).map Complex.ofReal) = 0 := by
        ext r i j
        simp [polT2_apply, stressT2_apply, stressField_apply, lam, eps0]
      rw [hpt, scDFT_zero, Pi.zero_apply]
    let h₁ : Cell N4 := fun i ↦ ((![1, 0, 0] : Fin 3 → ℕ) i : ZMod (N4 i))
    have hinv := collapsed_lippmannSchwinger_inv even_N4 epsBar lam eps0 hlam0 hfor h₁
    rw [hpol1 h₁, hpol2 h₁] at hinv
    simp only [Matrix.zero_mulVec, sub_self, neg_zero] at hinv
    have hne0 : h₁ ≠ 0 := fun hz ↦ zmod4_one_ne_zero (congrFun hz 0)
    have hnepi : h₁ ≠ piMode N4 := fun hz ↦ by
      have hv := congrArg ZMod.val (congrFun hz 0)
      rw [piMode_val N4 0] at hv
      have h1v : (h₁ 0).val = 1 := by change (1 : ZMod 4).val = 1; exact zmod4_val_one
      have hN40 : N4 0 / 2 = 2 := by norm_num [N4_apply]
      rw [h1v, hN40] at hv
      exact absurd hv (by decide)
    have hq : tetSymbol (qVec N4 h₁) ≠ 0 := fun hz ↦
      ((tetSymbol_qVec_eq_zero_iff N4 even_N4 h₁).mp hz).elim hne0 hnepi
    have hmul : (tetGreen lam0 (qVec N4 h₁)).map Complex.ofReal *
        (tetInvGreen lam0 (qVec N4 h₁)).map Complex.ofReal = 1 := by
      have hreal_mul : tetGreen lam0 (qVec N4 h₁) * tetInvGreen lam0 (qVec N4 h₁) = 1 :=
        tetGreen_mul_tetInvGreen lam0 hq (det_tetInvGreen_ne_zero hellip hq)
      ext i j
      simpa only [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
        Matrix.one_apply, apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using
        congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (M i j : ℂ)) hreal_mul
    have hu_zero : dispDFT (fun r i ↦ (uNZ r i : ℂ)) h₁ = 0 := by
      have hm := congrArg (fun v ↦ (tetGreen lam0 (qVec N4 h₁)).map Complex.ofReal *ᵥ v) hinv
      rwa [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at hm
    have hu_val : dispDFT (fun r i ↦ (uNZ r i : ℂ)) h₁ 0 =
        star (halfShiftPhase N4 h₁) * (64 : ℂ)⁻¹ := by
      rw [dispDFT_pi_apply]
      have hfun : (fun r ↦ (uNZ r 0 : ℂ)) =
          fun r ↦ ((if r = (0 : Cell N4) then (1 : ℝ) else 0) : ℂ) := by
        ext r; simp only [uNZ]; split_ifs <;> simp
      rw [hfun, dispDFT_apply, scDFT_apply, cellCard_N4_eq, Finset.sum_eq_single (0 : Cell N4)
        (fun r _ hr0 ↦ by simp [hr0]) (fun hn ↦ absurd (Finset.mem_univ 0) hn)]
      simp [AddChar.map_zero_eq_one, smul_eq_mul]
    have hcomp := congrFun hu_zero 0
    rw [hu_val, Pi.zero_apply] at hcomp
    exact mul_ne_zero (halfShiftPhase_star_ne_zero h₁) (inv_ne_zero (by norm_num)) hcomp
  exact ⟨hreal, hfl_ne, hres_pos⟩

/-- Instantiation of the literal `\eqref{eq:Lippmann_Schwinger_strain_2}` counterexample on the
Section 3 isotropic matrix tensor `sec31MatrixTensor`. -/
theorem sec31MatrixTensor_strainStressStepT2_literal_counterexample :
    let q : Fin 3 → ℝ := ![Real.pi, Real.pi, 0]
    let uHat : Fin 3 → ℂ := ![0, 0, 1]
    let deps1Hat := symmProd (tetSymbol q) uHat
    let deps2Hat := symmProd (fun i ↦ -star (tetSymbol q i)) uHat
    let sig1Hat := Elasticity.applyMatrixComplex sec31MatrixTensor deps1Hat
    let sig2Hat := Elasticity.applyMatrixComplex sec31MatrixTensor deps2Hat
    deps1Hat - applyComplexTensor
          (conjComplexTensor (tetStrainGreenND sec31MatrixTensor q)) sig1Hat -
        applyComplexTensor (conjComplexTensor (tetStrainGreenD sec31MatrixTensor q)) sig2Hat ≠
      strainGammaStepT2 sec31MatrixTensor q deps2Hat sig1Hat sig2Hat :=
  strainStressStepT2_literal_counterexample
    (Elasticity.isHookeTensor_iff.mp isHookeTensor_sec31MatrixTensor).1
    fun _ hn ↦ posDef_acousticTensor_sec31MatrixTensor hn

private lemma sin_neg_pi_div_two_ne_zero : Real.sin ((0 - Real.pi) / 2) ≠ 0 := by
  rw [show (0 - Real.pi) / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

private lemma cubic_sec31_eq :
    sec31MatrixTensor = cubicTensor (2 * (132.30 : ℝ) * (1 - 0.26) / (1 - 2 * 0.26))
      (2 * (132.30 : ℝ) * 0.26 / (1 - 2 * 0.26)) 132.30 :=
  cubicTensor_isotropicShearPoisson (by norm_num)

/-- Non-existence of a continuous continuation of `G_{24}` at `(0, π, π)` along `L_{100}` for
the Section 3.1 / Appendix B isotropic medium `sec31MatrixTensor` (`μ = 132.30`, `ν = 0.26`). -/
theorem sec31MatrixTensor_not_exists_tendsto_rotStrainGreen_24_l100 :
    ¬ ∃ L : ℂ, Filter.Tendsto (fun q : Fin 3 → ℝ ↦ rotStrainGreen sec31MatrixTensor q 1 1 1 2)
      (nhdsWithin ![0, Real.pi, Real.pi] {![0, Real.pi, Real.pi]}ᶜ) (nhds L) := by
  rw [cubic_sec31_eq]
  exact not_exists_tendsto_rotStrainGreen_24_l100 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) sin_neg_pi_div_two_ne_zero

/-- Discontinuity of `G_{14}` at `(π, π, π)` for the Section 3.1 / Appendix B isotropic medium
`sec31MatrixTensor` (`μ = 132.30`, `ν = 0.26`). -/
theorem sec31MatrixTensor_not_exists_tendsto_rotStrainGreen_14_pi :
    ¬ ∃ L : ℂ, Filter.Tendsto (fun q : Fin 3 → ℝ ↦ rotStrainGreen sec31MatrixTensor q 0 0 1 2)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L) := by
  rw [cubic_sec31_eq]
  exact not_exists_tendsto_rotStrainGreen_14_pi (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Discontinuity of **every** symmetric Voigt component `p ∈ voigtUpperPairs` (all 21
components) at `(π, π, π)` for `sec31MatrixTensor` (`μ = 132.30`, `ν = 0.26`). -/
theorem sec31MatrixTensor_not_exists_tendsto_rotStrainGreen_pi_of_mem_voigtUpperPairs
    {p : Fin 6 × Fin 6} (hp : p ∈ voigtUpperPairs) :
    ¬ ∃ L : ℂ, Filter.Tendsto (fun q : Fin 3 → ℝ ↦
        rotStrainGreen sec31MatrixTensor q (Elasticity.voigtIdx p.1).1
          (Elasticity.voigtIdx p.1).2 (Elasticity.voigtIdx p.2).1
          (Elasticity.voigtIdx p.2).2)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L) := by
  rw [cubic_sec31_eq]
  exact not_exists_tendsto_rotStrainGreen_pi_of_mem_voigtUpperPairs (by norm_num) (by norm_num)
    (by norm_num) hp fun _ ↦ by norm_num

/-- Born-stable auxetic cubic stiffness tensor with Voigt moduli `(C₁₁, C₁₂, C₄₄) = (3, -1, 1)`
satisfying `C₁₂ + C₄₄ = 0`. -/
def auxeticCubicTensor : Elasticity.FourthOrderTensor (Fin 3) := cubicTensor 3 (-1) 1

theorem auxeticCubicTensor_def : auxeticCubicTensor = cubicTensor 3 (-1) 1 := by rfl

@[simp, grind =]
theorem auxeticCubicTensor_apply (i j k l : Fin 3) :
    auxeticCubicTensor i j k l = cubicTensor 3 (-1) 1 i j k l := by rfl

theorem isHookeTensor_auxeticCubicTensor : Elasticity.IsHookeTensor auxeticCubicTensor :=
  isHookeTensor_cubicTensor 3 (-1) 1

theorem posDef_voigtMatrixOfTensor_auxeticCubicTensor :
    (Elasticity.voigtMatrixOfTensor auxeticCubicTensor).PosDef :=
  (posDef_voigtMatrixOfTensor_cubicTensor_iff 3 (-1) 1).mpr
    ⟨by norm_num, by norm_num, by norm_num⟩

theorem posDef_acousticTensor_auxeticCubicTensor {r : Fin 3 → ℝ} (hr : r ≠ 0) :
    (Elasticity.acousticTensor auxeticCubicTensor r).PosDef :=
  posDef_acousticTensor_cubicTensor (by norm_num) (by norm_num) (by norm_num) hr

/-- Born-stable cubic counterexample refuting unconditional non-analyticity on
`disjointVoigtPairs` (`main.tex:1384, 1414–1450`): `auxeticCubicTensor = cubicTensor 3 (-1) 1`
is a Hooke tensor with positive-definite Voigt matrix (Born stability) and positive-definite
acoustic tensor everywhere off `0` (strong ellipticity), yet `rotStrainGreen` vanishes identically
on `disjointVoigtPairs` and admits continuous limits (`0`) for `23 ∈ S100` along `L_{100}`,
`13 ∈ S010` along `L_{010}`, `12 ∈ S001` along `L_{001}`, and all 6 pairs in
`disjointVoigtPairs` (`12, 13, 23, 14, 25, 36`) at `(π, π, π)`. -/
theorem auxeticCubicTensor_rotStrainGreen_counterexample (q₁ q₂ q₃ : ℝ) :
    Elasticity.IsHookeTensor auxeticCubicTensor ∧
      (Elasticity.voigtMatrixOfTensor auxeticCubicTensor).PosDef ∧
      (∀ r : Fin 3 → ℝ, r ≠ 0 → (Elasticity.acousticTensor auxeticCubicTensor r).PosDef) ∧
      (∃ L : ℂ, Filter.Tendsto
        (fun q : Fin 3 → ℝ ↦ rotStrainGreen auxeticCubicTensor q 1 1 2 2)
        (nhdsWithin ![q₁, Real.pi, Real.pi] {![q₁, Real.pi, Real.pi]}ᶜ) (nhds L)) ∧
      (∃ L : ℂ, Filter.Tendsto
        (fun q : Fin 3 → ℝ ↦ rotStrainGreen auxeticCubicTensor q 0 0 2 2)
        (nhdsWithin ![Real.pi, q₂, Real.pi] {![Real.pi, q₂, Real.pi]}ᶜ) (nhds L)) ∧
      (∃ L : ℂ, Filter.Tendsto
        (fun q : Fin 3 → ℝ ↦ rotStrainGreen auxeticCubicTensor q 0 0 1 1)
        (nhdsWithin ![Real.pi, Real.pi, q₃] {![Real.pi, Real.pi, q₃]}ᶜ) (nhds L)) ∧
      (∀ p ∈ disjointVoigtPairs, ∃ L : ℂ, Filter.Tendsto (fun q : Fin 3 → ℝ ↦
          rotStrainGreen auxeticCubicTensor q (Elasticity.voigtIdx p.1).1
            (Elasticity.voigtIdx p.1).2 (Elasticity.voigtIdx p.2).1
            (Elasticity.voigtIdx p.2).2)
        (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L)) := by
  have hdiag : (-1 : ℝ) + 1 = 0 := by norm_num
  exact ⟨isHookeTensor_auxeticCubicTensor, posDef_voigtMatrixOfTensor_auxeticCubicTensor,
    fun _ hr ↦ posDef_acousticTensor_auxeticCubicTensor hr,
    exists_tendsto_rotStrainGreen_l100_23_of_add_eq_zero hdiag q₁,
    exists_tendsto_rotStrainGreen_l010_13_of_add_eq_zero hdiag q₂,
    exists_tendsto_rotStrainGreen_l001_12_of_add_eq_zero hdiag q₃,
    fun _ hp ↦ exists_tendsto_rotStrainGreen_pi_of_add_eq_zero hdiag hp⟩

end JointNonVacuity

end Papers.arxiv_2405_11168
