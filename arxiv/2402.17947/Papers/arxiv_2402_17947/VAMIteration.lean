module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Firmino, Laurentiu Leustean,
   "Quantitative asymptotic regularity of the VAM iteration with error terms for m-accretive
   operators in Banach spaces", arXiv:2402.17947, https://arxiv.org/abs/2402.17947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17947.VAMeBounds

/-!
# Quantitative and Qualitative Asymptotic Regularity of the VAM and Exact HPPA Iterations

This module formalizes under standard Lean axioms the error-free specializations of the main
asymptotic regularity results for the viscosity approximation method (VAM) and the exact
Halpern-type proximal point algorithm (HPPA) in Paulo Firmino and Lauren\c{t}iu Leu\c{s}tean,
*Quantitative asymptotic regularity of the VAM iteration with error terms for $m$-accretive
operators in Banach spaces* (`arXiv:2402.17947`, Subsections 5.1 and 5.2).

Because the error sequence vanishes identically ($e_n = 0$), the series Cauchy modulus and resolvent
rate combinators carry the sharper factor $4 K_z^*$ in place of $6 K_z$, and the uniform bound
$K_z^* \ge \max\{\|x - z\|, \|f(z) - z\| / (1 - \alpha)\}$ holds without any summability
assumption on errors. All theorems are established in arbitrary real normed vector spaces without
requiring completeness, and both the global $m$-accretive VAM iteration and the subset-$C$
accretive VAM iteration are derived from a shared ambient-sequence rate engine.

## Main declarations

- **VAM rate combinators**: `vamChiStar`, `vamChiStar_def`, `vamChiStar_apply`, `vamPhiStar`,
  `vamPhiStar_def`, `vamPhiStar_apply`, `vamPhiStar_zero`, `vamPsiStar`, `vamPsiStar_def`,
  `vamPsiStar_apply`, `vamThetaStar`, `vamThetaStar_def`, `vamThetaStar_apply`.
- **Quantitative rates for global $m$-accretive VAM**: `isRateOfAsymptoticRegularity_vamIter`,
  `isRateOfAsymptoticRegularity_vamIter_star`,
  `isRateOfAsymptoticRegularity_vamIter_of_isH2Lambda_isH3Lambda`,
  `isRateOfFamilyAsymptoticRegularity_vamIter`, `isRateOfMapAsymptoticRegularity_vamIter`.
- **Qualitative corollaries for global $m$-accretive VAM**: `tendsto_norm_vamIter_sub_succ_zero`,
  `tendsto_norm_vamIter_sub_resolvent_zero`, `tendsto_norm_vamIter_sub_resolvent_const_zero`.
- **Quantitative rates for subset-$C$ accretive VAM**: `vamMapsTo_resolvent_of_subset`,
  `isRateOfAsymptoticRegularity_vamSubsetIter`, `isRateOfAsymptoticRegularity_vamSubsetIter_coe`,
  `isRateOfAsymptoticRegularity_vamSubsetIter_star`,
  `isRateOfAsymptoticRegularity_vamSubsetIter_star_coe`,
  `isRateOfAsymptoticRegularity_vamSubsetIter_of_isH2Lambda_isH3Lambda`,
  `isRateOfAsymptoticRegularity_vamSubsetIter_of_isH2Lambda_isH3Lambda_coe`,
  `isRateOfFamilyAsymptoticRegularity_vamSubsetIter`,
  `isRateOfFamilyAsymptoticRegularity_vamSubsetIter_coe`,
  `isRateOfMapAsymptoticRegularity_vamSubsetIter`,
  `isRateOfMapAsymptoticRegularity_vamSubsetIter_coe`.
- **Exact HPPA specializations ($\alpha = 0$, $f(x) = u$)**:
  `isRateOfAsymptoticRegularity_exactHppaIter`, `isRateOfAsymptoticRegularity_exactHppaIter_star`,
  `isRateOfAsymptoticRegularity_exactHppaIter_of_isH2Lambda_isH3Lambda`,
  `isRateOfFamilyAsymptoticRegularity_exactHppaIter`,
  `isRateOfMapAsymptoticRegularity_exactHppaIter`, `tendsto_norm_exactHppaIter_sub_succ_zero`,
  `tendsto_norm_exactHppaIter_sub_resolvent_zero`,
  `tendsto_norm_exactHppaIter_sub_resolvent_const_zero`.
- **Non-vacuity witnesses**: `vam_infiniteDimensional_banach_witness`,
  `vam_subset_nonMAccretive_witness`.

## Source correspondence

- Subsection 5.1, rate combinators $\chi^*, \Phi^*, \Psi^*, \Theta^*_m$ (`main.tex`,
  lines 685--707): `vamChiStar`, `vamPhiStar`, `vamPsiStar`, `vamThetaStar`.
- Subsection 5.1, Proposition 5.7 (`\label{rate-as-reg-VAM-1}`, `main.tex`, lines 683--691):
  `isRateOfAsymptoticRegularity_vamIter`.
- Subsection 5.1, VAM counterparts of Remarks 5.2 and 5.3 (`\label{main-theorem-remark-1}`,
  `\label{main-theorem-remark-2}`, `main.tex`, line 693):
  `isRateOfAsymptoticRegularity_vamIter_star`,
  `isRateOfAsymptoticRegularity_vamIter_of_isH2Lambda_isH3Lambda`.
- Subsection 5.1, Proposition 5.8 (`\label{rate-as-reg-VAM-2}`, `main.tex`, lines 696--711):
  `isRateOfFamilyAsymptoticRegularity_vamIter`, `isRateOfMapAsymptoticRegularity_vamIter`.
- Subsection 5.1, VAM qualitative corollaries specializing Corollaries 5.5 and 5.6
  (`\label{cor-as-reg-qualitative-1}`, `\label{cor-as-reg-qualitative-2}`, `main.tex`,
  lines 713--715): `tendsto_norm_vamIter_sub_succ_zero`, `tendsto_norm_vamIter_sub_resolvent_zero`,
  `tendsto_norm_vamIter_sub_resolvent_const_zero`.
- Subsection 5.1, subset-$C$ accretive VAM generalization (`main.tex`, lines 717--723):
  `vamMapsTo_resolvent_of_subset`, `isRateOfAsymptoticRegularity_vamSubsetIter`,
  `isRateOfAsymptoticRegularity_vamSubsetIter_star`,
  `isRateOfAsymptoticRegularity_vamSubsetIter_of_isH2Lambda_isH3Lambda`,
  `isRateOfFamilyAsymptoticRegularity_vamSubsetIter`,
  `isRateOfMapAsymptoticRegularity_vamSubsetIter` (together with ambient-norm `_coe` forms).
- Subsection 5.2, exact HPPA specializations (`main.tex`, lines 742--745):
  `isRateOfAsymptoticRegularity_exactHppaIter`, `isRateOfAsymptoticRegularity_exactHppaIter_star`,
  `isRateOfAsymptoticRegularity_exactHppaIter_of_isH2Lambda_isH3Lambda`,
  `isRateOfFamilyAsymptoticRegularity_exactHppaIter`,
  `isRateOfMapAsymptoticRegularity_exactHppaIter`, `tendsto_norm_exactHppaIter_sub_succ_zero`,
  `tendsto_norm_exactHppaIter_sub_resolvent_zero`,
  `tendsto_norm_exactHppaIter_sub_resolvent_const_zero`.
-/

@[expose] public section

open Filter Finset MonotoneOperator Set
open scoped Topology

namespace Papers.arxiv_2402_17947

/-! ### 1. Rate Combinators for the VAM Iteration -/

section Combinators

/-- Series Cauchy modulus combinator $\chi^*(k) = \max\{\sigma_2(4 K_z^*(k + 1) - 1),
\gamma_1(4 K_z^*(k + 1) - 1)\}$ for the error-free VAM step perturbation series. -/
def vamChiStar (KzStar : ℕ) (σ₂ γ₁ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (σ₂ (4 * KzStar * (k + 1) - 1)) (γ₁ (4 * KzStar * (k + 1) - 1))

/-- Definitional unfolding of `vamChiStar`. -/
theorem vamChiStar_def (KzStar : ℕ) (σ₂ γ₁ : ℕ → ℕ) (k : ℕ) :
    vamChiStar KzStar σ₂ γ₁ k =
      max (σ₂ (4 * KzStar * (k + 1) - 1)) (γ₁ (4 * KzStar * (k + 1) - 1)) :=
  rfl

@[simp, grind =]
theorem vamChiStar_apply (KzStar : ℕ) (σ₂ γ₁ : ℕ → ℕ) (k : ℕ) :
    vamChiStar KzStar σ₂ γ₁ k =
      max (σ₂ (4 * KzStar * (k + 1) - 1)) (γ₁ (4 * KzStar * (k + 1) - 1)) :=
  rfl

/-- Quantitative rate of asymptotic regularity
$\Phi^*(k) = \sigma_1(\lceil (\chi^*(2k + 1) + 1 + \lceil \ln(4 K_z^*(k + 1)) \rceil) /
(1 - \alpha) \rceil + 1)$ for the error-free VAM iteration. -/
noncomputable def vamPhiStar (α : ℝ) (KzStar : ℕ) (σ₁ χStar : ℕ → ℕ) (k : ℕ) : ℕ :=
  σ₁ (Nat.ceil (((χStar (2 * k + 1) + 1 +
    Nat.ceil (Real.log (4 * (KzStar : ℝ) * ((k : ℝ) + 1))) : ℕ) : ℝ) / (1 - α)) + 1)

/-- Definitional unfolding of `vamPhiStar`. -/
theorem vamPhiStar_def (α : ℝ) (KzStar : ℕ) (σ₁ χStar : ℕ → ℕ) (k : ℕ) :
    vamPhiStar α KzStar σ₁ χStar k =
      σ₁ (Nat.ceil (((χStar (2 * k + 1) + 1 +
        Nat.ceil (Real.log (4 * (KzStar : ℝ) * ((k : ℝ) + 1))) : ℕ) : ℝ) / (1 - α)) + 1) :=
  rfl

@[simp, grind =]
theorem vamPhiStar_apply (α : ℝ) (KzStar : ℕ) (σ₁ χStar : ℕ → ℕ) (k : ℕ) :
    vamPhiStar α KzStar σ₁ χStar k =
      σ₁ (Nat.ceil (((χStar (2 * k + 1) + 1 +
        Nat.ceil (Real.log (4 * (KzStar : ℝ) * ((k : ℝ) + 1))) : ℕ) : ℝ) / (1 - α)) + 1) :=
  rfl

/-- At $\alpha = 0$ (the exact HPPA case), the ceiling division in `vamPhiStar` simplifies to an
exact natural-number sum. -/
theorem vamPhiStar_zero (KzStar : ℕ) (σ₁ χStar : ℕ → ℕ) (k : ℕ) :
    vamPhiStar 0 KzStar σ₁ χStar k =
      σ₁ (χStar (2 * k + 1) + 1 +
        Nat.ceil (Real.log (4 * (KzStar : ℝ) * ((k : ℝ) + 1))) + 1) := by
  simp only [vamPhiStar, sub_zero, div_one, Nat.ceil_natCast]

/-- Rate combinator $\Psi^*(k) = \max\{\sigma_3(4 K_z^*(k + 1) - 1), \Phi^*(2k + 1)\}$ for
$(J^A_{\lambda_n})$-asymptotic regularity of the VAM iteration. -/
def vamPsiStar (KzStar : ℕ) (σ₃ ΦStar : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (σ₃ (4 * KzStar * (k + 1) - 1)) (ΦStar (2 * k + 1))

/-- Definitional unfolding of `vamPsiStar`. -/
theorem vamPsiStar_def (KzStar : ℕ) (σ₃ ΦStar : ℕ → ℕ) (k : ℕ) :
    vamPsiStar KzStar σ₃ ΦStar k = max (σ₃ (4 * KzStar * (k + 1) - 1)) (ΦStar (2 * k + 1)) :=
  rfl

@[simp, grind =]
theorem vamPsiStar_apply (KzStar : ℕ) (σ₃ ΦStar : ℕ → ℕ) (k : ℕ) :
    vamPsiStar KzStar σ₃ ΦStar k = max (σ₃ (4 * KzStar * (k + 1) - 1)) (ΦStar (2 * k + 1)) :=
  rfl

/-- Rate combinator $\Theta^*_m(k) = \max\{N_\Lambda, \Psi^*(\tilde{\Lambda}_m \Lambda (k + 1) - 1),
\Psi^*(2k + 1)\}$ for $J^A_{\lambda_m}$-asymptotic regularity of the VAM iteration. -/
def vamThetaStar (NΛ Λ Λm : ℕ) (ΨStar : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (max NΛ (ΨStar (Λm * Λ * (k + 1) - 1))) (ΨStar (2 * k + 1))

/-- Definitional unfolding of `vamThetaStar`. -/
theorem vamThetaStar_def (NΛ Λ Λm : ℕ) (ΨStar : ℕ → ℕ) (k : ℕ) :
    vamThetaStar NΛ Λ Λm ΨStar k =
      max (max NΛ (ΨStar (Λm * Λ * (k + 1) - 1))) (ΨStar (2 * k + 1)) :=
  rfl

@[simp, grind =]
theorem vamThetaStar_apply (NΛ Λ Λm : ℕ) (ΨStar : ℕ → ℕ) (k : ℕ) :
    vamThetaStar NΛ Λ Λm ΨStar k =
      max (max NΛ (ΨStar (Λm * Λ * (k + 1) - 1))) (ΨStar (2 * k + 1)) :=
  rfl

end Combinators

/-! ### 2. Shared Ambient-Sequence Quantitative Rate Engine -/

section CoreRateEngine

private lemma isRateOfDivergence_scaled_shift_alpha {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {αSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) {σ₁ : ℕ → ℕ}
    (h1α : IsH1Alpha αSeq σ₁) :
    IsRateOfDivergence (fun n ↦ (1 - α) * αSeq (n + 1))
      (fun m ↦ σ₁ (Nat.ceil ((m : ℝ) / (1 - α)) + 1) - 1) := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  rw [isRateOfDivergence_iff]
  intro m
  set M : ℕ := Nat.ceil ((m : ℝ) / (1 - α)) + 1
  set θm : ℕ := σ₁ M - 1
  have hsub_range : Finset.range (σ₁ M + 1) ⊆ Finset.range (θm + 2) :=
    Finset.range_mono (by omega)
  have hsum_ge : (M : ℝ) ≤ ∑ j ∈ Finset.range (θm + 2), αSeq j :=
    (isH1Alpha_iff.mp h1α M).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun j _ _ ↦ (hαSeq j).1)
  have hsplit : ∑ j ∈ Finset.range (θm + 2), αSeq j =
      (∑ i ∈ Finset.range (θm + 1), αSeq (i + 1)) + αSeq 0 :=
    Finset.sum_range_succ' αSeq (θm + 1)
  have hM_cast : (M : ℝ) = (Nat.ceil ((m : ℝ) / (1 - α)) : ℝ) + 1 := by
    dsimp [M]; push_cast; ring
  have hdiv_le : (m : ℝ) / (1 - α) ≤ ∑ i ∈ Finset.range (θm + 1), αSeq (i + 1) := by
    linarith [Nat.le_ceil ((m : ℝ) / (1 - α)), (hαSeq 0).2]
  calc (m : ℝ)
      = (1 - α) * ((m : ℝ) / (1 - α)) := (mul_div_cancel₀ (m : ℝ) h1α_pos.ne').symm
    _ ≤ (1 - α) * ∑ i ∈ Finset.range (θm + 1), αSeq (i + 1) :=
        mul_le_mul_of_nonneg_left hdiv_le h1α_pos.le
    _ = ∑ i ∈ Finset.range (θm + 1), (1 - α) * αSeq (i + 1) := Finset.mul_sum _ _ _

variable {X : Type*} [NormedAddCommGroup X]

private lemma isRateOfAsymptoticRegularity_of_vam_bounds {y : ℕ → X} {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) {αSeq dLam : ℕ → ℝ}
    (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hdLam₀ : ∀ n, 0 ≤ dLam n)
    {σ₁ σ₂ γ₁ : ℕ → ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (hdLam : IsSeriesCauchyModulus dLam γ₁) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hs_le : ∀ n, ‖y (n + 1) - y n‖ ≤ 2 * (KzStar : ℝ))
    (hrec : ∀ n,
      ‖y (n + 2) - y (n + 1)‖ ≤
        (1 - (1 - α) * αSeq (n + 1)) * ‖y (n + 1) - y n‖ +
          2 * (KzStar : ℝ) * (|αSeq (n + 1) - αSeq n| + dLam n)) :
    IsRateOfAsymptoticRegularity y
      (vamPhiStar α KzStar σ₁ (vamChiStar KzStar σ₂ γ₁)) := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have h1α_le : 1 - α ≤ 1 := by linarith [hα.1]
  set s : ℕ → ℝ := fun n ↦ ‖y (n + 1) - y n‖
  set a : ℕ → ℝ := fun n ↦ (1 - α) * αSeq (n + 1)
  set c : ℕ → ℝ := fun n ↦ 2 * (KzStar : ℝ) * (|αSeq (n + 1) - αSeq n| + dLam n)
  set θ : ℕ → ℕ := fun m ↦ σ₁ (Nat.ceil ((m : ℝ) / (1 - α)) + 1) - 1
  have hL_pos : 1 ≤ 2 * KzStar := by omega
  have ha_mem : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨mul_nonneg h1α_pos.le (hαSeq (n + 1)).1,
      (mul_le_mul h1α_le (hαSeq (n + 1)).2 (hαSeq (n + 1)).1 zero_le_one).trans_eq (one_mul 1)⟩
  have hc₀ : ∀ n, 0 ≤ c n := fun n ↦
    mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (hdLam₀ n))
  have hsL : ∀ n, s n ≤ ((2 * KzStar : ℕ) : ℝ) := fun n ↦ by push_cast; exact hs_le n
  have hθ : IsRateOfDivergence a θ := isRateOfDivergence_scaled_shift_alpha hα hαSeq h1α
  have hχ : IsSeriesCauchyModulus c (vamChiStar KzStar σ₂ γ₁) := by
    have hlin := isSeriesCauchyModulus_nat_linearComb (2 * KzStar) (2 * KzStar)
      (isH2Alpha_def αSeq σ₂ ▸ h2α) hdLam
    have hc_eq : (fun n ↦ ((2 * KzStar : ℕ) : ℝ) * |αSeq n - αSeq (n + 1)| +
        ((2 * KzStar : ℕ) : ℝ) * dLam n) = c := by
      ext n; dsimp [c]; rw [abs_sub_comm (αSeq (n + 1)) (αSeq n)]; push_cast; ring
    have hχ_eq : (fun k ↦ max (σ₂ (2 * (2 * KzStar) * (k + 1) - 1))
        (γ₁ (2 * (2 * KzStar) * (k + 1) - 1))) = vamChiStar KzStar σ₂ γ₁ := by
      ext k; simp only [vamChiStar_apply]; ring_nf
    rwa [hc_eq, hχ_eq] at hlin
  have hxu := isRateOfConvergence_xu_additive hL_pos ha_mem hc₀ (fun _ ↦ norm_nonneg _) hsL hθ hχ
    hrec
  have hrate_eq :
      (fun k ↦ θ (vamChiStar KzStar σ₂ γ₁ (2 * k + 1) + 1 +
        Nat.ceil (Real.log (2 * ((2 * KzStar : ℕ) : ℝ) * ((k : ℝ) + 1)))) + 1) =
      vamPhiStar α KzStar σ₁ (vamChiStar KzStar σ₂ γ₁) := by
    ext k
    have h4 : 2 * ((2 * KzStar : ℕ) : ℝ) * ((k : ℝ) + 1) =
        4 * (KzStar : ℝ) * ((k : ℝ) + 1) := by push_cast; ring
    rw [h4]
    set P : ℕ := vamChiStar KzStar σ₂ γ₁ (2 * k + 1) + 1 +
      Nat.ceil (Real.log (4 * (KzStar : ℝ) * ((k : ℝ) + 1)))
    set Q : ℕ := Nat.ceil ((P : ℝ) / (1 - α)) + 1
    have h4_gt_one : (1 : ℝ) < 4 * (KzStar : ℝ) * ((k : ℝ) + 1) := by
      have hK1 : (1 : ℝ) ≤ (KzStar : ℝ) := by exact_mod_cast hKz_pos
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hceil_log_pos : 1 ≤ Nat.ceil (Real.log (4 * (KzStar : ℝ) * ((k : ℝ) + 1))) :=
      Nat.one_le_ceil_iff.mpr (Real.log_pos h4_gt_one)
    have hP_ge : 2 ≤ P := by omega
    have hP_div : (2 : ℝ) ≤ (P : ℝ) / (1 - α) := by
      have hP2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_ge
      have hP_le_div : (P : ℝ) ≤ (P : ℝ) / (1 - α) :=
        (le_div_iff₀ h1α_pos).mpr (mul_le_of_le_one_right (Nat.cast_nonneg P) h1α_le)
      exact hP2.trans hP_le_div
    have hceil_ge : 2 ≤ Nat.ceil ((P : ℝ) / (1 - α)) := by
      have hlt : (1 : ℝ) < (Nat.ceil ((P : ℝ) / (1 - α)) : ℝ) := by
        linarith [Nat.le_ceil ((P : ℝ) / (1 - α))]
      exact_mod_cast hlt
    have hQ_ge : 3 ≤ Q := by omega
    have hσ_ge : Q - 2 ≤ σ₁ Q :=
      sub_two_le_of_isRateOfDivergence hαSeq (isH1Alpha_def αSeq σ₁ ▸ h1α) Q
    have hσ_pos : 1 ≤ σ₁ Q := by omega
    change (σ₁ Q - 1) + 1 = σ₁ Q
    exact Nat.sub_add_cancel hσ_pos
  rw [hrate_eq] at hxu
  rw [isRateOfAsymptoticRegularity_def]
  have hdist_eq : (fun n ↦ dist (y n) (y (n + 1))) = s := by
    ext n; dsimp [s]; rw [dist_eq_norm, norm_sub_rev]
  rwa [hdist_eq]

variable [NormedSpace ℝ X]

private lemma isRateOfFamilyAsymptoticRegularity_of_vam_bounds {A : X → Set X} {y : ℕ → X}
    {αSeq lamSeq : ℕ → ℝ} (hαSeq₀ : ∀ n, 0 ≤ αSeq n) {σ₃ ΦStar : ℕ → ℕ}
    (h3α : IsH3Alpha αSeq σ₃) (hΦ : IsRateOfAsymptoticRegularity y ΦStar)
    {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hJ_succ : ∀ n, ‖resolvent A (lamSeq n) (y n) - y (n + 1)‖ ≤ 2 * (KzStar : ℝ) * αSeq n) :
    IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (lamSeq n)) y
      (vamPsiStar KzStar σ₃ ΦStar) := by
  rw [isRateOfFamilyAsymptoticRegularity_norm_iff]
  intro k n hn
  have hn_α : σ₃ (4 * KzStar * (k + 1) - 1) ≤ n := (le_max_left _ _).trans hn
  have hn_Φ : ΦStar (2 * k + 1) ≤ n := (le_max_right _ _).trans hn
  have hidx_pos : 1 ≤ 4 * KzStar * (k + 1) := by
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    nlinarith
  have hden : (((4 * KzStar * (k + 1) - 1 : ℕ) : ℝ) + 1) =
      4 * (KzStar : ℝ) * ((k : ℝ) + 1) := by
    have hnat : (4 * KzStar * (k + 1) - 1) + 1 = 4 * KzStar * (k + 1) :=
      Nat.sub_add_cancel hidx_pos
    have hcast : (((4 * KzStar * (k + 1) - 1) + 1 : ℕ) : ℝ) =
        ((4 * KzStar * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    exact hcast
  have hα_le : αSeq n ≤ 1 / (4 * (KzStar : ℝ) * ((k : ℝ) + 1)) := by
    have h := (isH3Alpha_iff.mp h3α) (4 * KzStar * (k + 1) - 1) n hn_α
    rwa [abs_of_nonneg (hαSeq₀ n), hden] at h
  have hK_pos : (0 : ℝ) < (KzStar : ℝ) := by exact_mod_cast hKz_pos
  have hterm1 : ‖resolvent A (lamSeq n) (y n) - y (n + 1)‖ ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    calc ‖resolvent A (lamSeq n) (y n) - y (n + 1)‖
        ≤ 2 * (KzStar : ℝ) * αSeq n := hJ_succ n
      _ ≤ 2 * (KzStar : ℝ) * (1 / (4 * (KzStar : ℝ) * ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hα_le (by positivity)
      _ = 1 / (2 * ((k : ℝ) + 1)) := by field_simp; ring
  have hterm2 : ‖y n - y (n + 1)‖ ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    have h := (isRateOfAsymptoticRegularity_norm_iff.mp hΦ) (2 * k + 1) n hn_Φ
    have hden2 : (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rwa [hden2] at h
  have htri : ‖y n - resolvent A (lamSeq n) (y n)‖ ≤
      ‖resolvent A (lamSeq n) (y n) - y (n + 1)‖ + ‖y n - y (n + 1)‖ := by
    rw [norm_sub_rev (y n) (resolvent A (lamSeq n) (y n)), norm_sub_rev (y n) (y (n + 1))]
    exact norm_sub_le_norm_sub_add_norm_sub _ (y (n + 1)) _
  calc ‖y n - resolvent A (lamSeq n) (y n)‖
      ≤ 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) := by linarith
    _ = 1 / ((k : ℝ) + 1) := by field_simp; ring

private lemma isRateOfMapAsymptoticRegularity_of_vam_family_rate {A : X → Set X} {y : ℕ → X}
    {lamSeq : ℕ → ℝ} (hlam : ∀ n, 0 < lamSeq n) {Λ NΛ : ℕ} (h2lam : IsH2Lambda lamSeq Λ NΛ)
    {ΨStar : ℕ → ℕ}
    (hΨ : IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (lamSeq n)) y ΨStar)
    {m Λm : ℕ} (hΛm_pos : 1 ≤ Λm) (hΛm : lamSeq m ≤ (Λm : ℝ))
    (hJ_pert : ∀ n,
      ‖resolvent A (lamSeq m) (y n) - resolvent A (lamSeq n) (y n)‖ ≤
        |1 - lamSeq m / lamSeq n| * ‖resolvent A (lamSeq n) (y n) - y n‖) :
    IsRateOfMapAsymptoticRegularity (resolvent A (lamSeq m)) y
      (vamThetaStar NΛ Λ Λm ΨStar) := by
  rw [isRateOfMapAsymptoticRegularity_norm_iff]
  intro k n hn
  have hleft : max NΛ (ΨStar (Λm * Λ * (k + 1) - 1)) ≤ n := (le_max_left _ _).trans hn
  have hn_NΛ : NΛ ≤ n := (le_max_left _ _).trans hleft
  have hn_Ψ1 : ΨStar (Λm * Λ * (k + 1) - 1) ≤ n := (le_max_right _ _).trans hleft
  have hn_Ψ2 : ΨStar (2 * k + 1) ≤ n := (le_max_right _ _).trans hn
  have hstep : ‖y n - resolvent A (lamSeq m) (y n)‖ ≤
      (|1 - lamSeq m / lamSeq n| + 1) * ‖y n - resolvent A (lamSeq n) (y n)‖ := by
    rw [norm_sub_rev (y n) (resolvent A (lamSeq m) (y n)),
      norm_sub_rev (y n) (resolvent A (lamSeq n) (y n))]
    linarith [norm_sub_le_norm_sub_add_norm_sub (resolvent A (lamSeq m) (y n))
      (resolvent A (lamSeq n) (y n)) (y n), hJ_pert n]
  rcases le_or_gt (lamSeq n) (lamSeq m) with hle | hgt
  · have hratio_ge : 1 ≤ lamSeq m / lamSeq n := (one_le_div (hlam n)).mpr hle
    have habs : |1 - lamSeq m / lamSeq n| + 1 = lamSeq m / lamSeq n := by
      rw [abs_of_nonpos (by linarith)]; ring
    have hΛ_pos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast h2lam.1
    have hΛm_rpos : (0 : ℝ) < (Λm : ℝ) := by exact_mod_cast hΛm_pos
    have hinv_le : (lamSeq n)⁻¹ ≤ (Λ : ℝ) :=
      (inv_le_comm₀ (hlam n) hΛ_pos).mpr (by simpa only [one_div] using h2lam.2 n hn_NΛ)
    have hratio_le : lamSeq m / lamSeq n ≤ (Λm : ℝ) * (Λ : ℝ) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hΛm hinv_le (inv_nonneg.mpr (hlam n).le) hΛm_rpos.le
    have hidx_pos : 1 ≤ Λm * Λ * (k + 1) :=
      Nat.mul_pos (Nat.mul_pos hΛm_pos h2lam.1) (Nat.succ_pos k)
    have hden : (((Λm * Λ * (k + 1) - 1 : ℕ) : ℝ) + 1) =
        (Λm : ℝ) * (Λ : ℝ) * ((k : ℝ) + 1) := by
      have hnat : (Λm * Λ * (k + 1) - 1) + 1 = Λm * Λ * (k + 1) := Nat.sub_add_cancel hidx_pos
      have hcast : (((Λm * Λ * (k + 1) - 1) + 1 : ℕ) : ℝ) =
          ((Λm * Λ * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast ⊢
      exact hcast
    have hΨ_le : ‖y n - resolvent A (lamSeq n) (y n)‖ ≤
        1 / ((Λm : ℝ) * (Λ : ℝ) * ((k : ℝ) + 1)) := by
      have h := (isRateOfFamilyAsymptoticRegularity_norm_iff.mp hΨ)
        (Λm * Λ * (k + 1) - 1) n hn_Ψ1
      rwa [hden] at h
    calc ‖y n - resolvent A (lamSeq m) (y n)‖
        ≤ (lamSeq m / lamSeq n) * ‖y n - resolvent A (lamSeq n) (y n)‖ := by rwa [habs] at hstep
      _ ≤ ((Λm : ℝ) * (Λ : ℝ)) * (1 / ((Λm : ℝ) * (Λ : ℝ) * ((k : ℝ) + 1))) :=
          mul_le_mul hratio_le hΨ_le (norm_nonneg _) (by positivity)
      _ = 1 / ((k : ℝ) + 1) := by field_simp
  · have hratio_pos : 0 < lamSeq m / lamSeq n := div_pos (hlam m) (hlam n)
    have hratio_lt : lamSeq m / lamSeq n < 1 := (div_lt_one (hlam n)).mpr hgt
    have habs_le : |1 - lamSeq m / lamSeq n| + 1 ≤ 2 := by
      rw [abs_of_pos (by linarith)]; linarith
    have hΨ_le : ‖y n - resolvent A (lamSeq n) (y n)‖ ≤ 1 / (2 * ((k : ℝ) + 1)) := by
      have h := (isRateOfFamilyAsymptoticRegularity_norm_iff.mp hΨ) (2 * k + 1) n hn_Ψ2
      have hden2 : (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) := by push_cast; ring
      rwa [hden2] at h
    calc ‖y n - resolvent A (lamSeq m) (y n)‖
        ≤ (|1 - lamSeq m / lamSeq n| + 1) * ‖y n - resolvent A (lamSeq n) (y n)‖ := hstep
      _ ≤ 2 * (1 / (2 * ((k : ℝ) + 1))) :=
          mul_le_mul habs_le hΨ_le (norm_nonneg _) (by positivity)
      _ = 1 / ((k : ℝ) + 1) := by field_simp

end CoreRateEngine

/-! ### 3. Quantitative Asymptotic Regularity of the Global VAM Iteration -/

section GlobalVAMQuantitative

variable {X : Type*} [NormedAddCommGroup X]

private lemma vameBoundSeq_zero_le_kzStar {α : ℝ} {f : X → X} {x z : X} {KzStar : ℕ}
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) (n : ℕ) :
    vameBoundSeq α f (0 : ℕ → X) x z n ≤ (KzStar : ℝ) := by
  rw [vameBoundSeq_zero_error]; exact hKz

variable [NormedSpace ℝ X]

private lemma norm_vamIter_succ_sub_le_kzStar {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {x z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ}
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) (n : ℕ) :
    ‖vamIter A f αSeq lamSeq x (n + 1) - vamIter A f αSeq lamSeq x n‖ ≤ 2 * (KzStar : ℝ) := by
  rw [vamIter_eq_vameIter_zero]
  exact norm_vameIter_succ_sub_le_of_vameBoundSeq_le hA hα hf hαSeq hlam 0 x hz
    (vameBoundSeq_zero_le_kzStar hKz) n

private lemma norm_resolvent_vamIter_sub_succ_le_kzStar {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {x z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ}
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) (n : ℕ) :
    ‖resolvent A (lamSeq n) (vamIter A f αSeq lamSeq x n) -
        vamIter A f αSeq lamSeq x (n + 1)‖ ≤ 2 * (KzStar : ℝ) * αSeq n := by
  rw [vamIter_eq_vameIter_zero]
  have h1 := norm_resolvent_vameIter_sub_succ_le (lamSeq := lamSeq) A f hαSeq (0 : ℕ → X) x n
  simp only [Pi.zero_apply, norm_zero, add_zero] at h1
  have h2 := (norm_resolvent_vameIter_sub_self_and_apply_le_of_vameBoundSeq_le hA hα hf hαSeq hlam
    (0 : ℕ → X) x hz (vameBoundSeq_zero_le_kzStar hKz) n n).2
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (hαSeq n).1).trans_eq (mul_comm _ _))

/-- Quantitative rate of asymptotic regularity of the error-free VAM iteration for an
$m$-accretive operator $A$ and an $\alpha$-contraction $f$ under `(H1α_n)`, `(H2α_n)`, and
`(H1λ_n)`: for any $z \in \mathrm{zer} A$ and $K_z^* \ge 1$ satisfying
$\max\{\|x - z\|, \|f(z) - z\| / (1 - \alpha)\} \le K_z^*$, `vamIter A f αSeq lamSeq x` is
asymptotically regular with rate `vamPhiStar α KzStar σ₁ (vamChiStar KzStar σ₂ γ₁)`. -/
theorem isRateOfAsymptoticRegularity_vamIter {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₁ : ℕ → ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h1lam : IsH1Lambda lamSeq γ₁) {x z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ}
    (hKz_pos : 1 ≤ KzStar) (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfAsymptoticRegularity (vamIter A f αSeq lamSeq x)
      (vamPhiStar α KzStar σ₁ (vamChiStar KzStar σ₂ γ₁)) := by
  refine isRateOfAsymptoticRegularity_of_vam_bounds hα hαSeq (fun _ ↦ abs_nonneg _) h1α h2α
    (isH1Lambda_def lamSeq γ₁ ▸ h1lam) hKz_pos
    (norm_vamIter_succ_sub_le_kzStar hA hα hf hαSeq hlam hz hKz) fun n ↦ ?_
  rw [vamIter_eq_vameIter_zero]
  have h := norm_vameIter_add_two_sub_add_one_le_of_vameBoundSeq_le_simple hA hα hf hαSeq hlam
    (0 : ℕ → X) x hz (vameBoundSeq_zero_le_kzStar hKz) n
  simpa only [Pi.zero_apply, sub_zero, norm_zero, add_zero] using h

/-- Dual-ratio variant of `isRateOfAsymptoticRegularity_vamIter` replacing `(H1λ_n)` by
`(H1λ_n^*)` with series Cauchy modulus `γ₁Star`. -/
theorem isRateOfAsymptoticRegularity_vamIter_star {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₁Star : ℕ → ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h1lamStar : IsH1StarLambda lamSeq γ₁Star) {x z : X} (hz : z ∈ zeroSet A)
    {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar) (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfAsymptoticRegularity (vamIter A f αSeq lamSeq x)
      (vamPhiStar α KzStar σ₁ (vamChiStar KzStar σ₂ γ₁Star)) := by
  refine isRateOfAsymptoticRegularity_of_vam_bounds hα hαSeq (fun _ ↦ abs_nonneg _) h1α h2α
    (isH1StarLambda_def lamSeq γ₁Star ▸ h1lamStar) hKz_pos
    (norm_vamIter_succ_sub_le_kzStar hA hα hf hαSeq hlam hz hKz) fun n ↦ ?_
  rw [vamIter_eq_vameIter_zero]
  have h := norm_vameIter_add_two_sub_add_one_star_le_of_vameBoundSeq_le_simple hA hα hf hαSeq
    hlam (0 : ℕ → X) x hz (vameBoundSeq_zero_le_kzStar hKz) n
  simpa only [Pi.zero_apply, sub_zero, norm_zero, add_zero] using h

/-- Variant of `isRateOfAsymptoticRegularity_vamIter` under `(H2λ_n)` and `(H3λ_n)`, using the
induced step-ratio modulus `k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))`. -/
theorem isRateOfAsymptoticRegularity_vamIter_of_isH2Lambda_isH3Lambda {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₃ : ℕ → ℕ} {Λ NΛ : ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h2lam : IsH2Lambda lamSeq Λ NΛ) (h3lam : IsH3Lambda lamSeq γ₃)
    {x z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfAsymptoticRegularity (vamIter A f αSeq lamSeq x)
      (vamPhiStar α KzStar σ₁
        (vamChiStar KzStar σ₂ (fun k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))))) :=
  isRateOfAsymptoticRegularity_vamIter hA hα hf hαSeq hlam h1α h2α (h2lam.isH1Lambda h3lam) hz
    hKz_pos hKz

/-- Quantitative rate of $(J^A_{\lambda_n})$-asymptotic regularity of `vamIter`: given any rate of
asymptotic regularity `ΦStar` of `vamIter A f αSeq lamSeq x` and `(H3α_n)` with rate `σ₃`,
`vamPsiStar KzStar σ₃ ΦStar` is a rate of $(J^A_{\lambda_n})$-asymptotic regularity. -/
theorem isRateOfFamilyAsymptoticRegularity_vamIter {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₃ ΦStar : ℕ → ℕ} {x z : X}
    (hΦ : IsRateOfAsymptoticRegularity (vamIter A f αSeq lamSeq x) ΦStar)
    (h3α : IsH3Alpha αSeq σ₃) (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (lamSeq n))
      (vamIter A f αSeq lamSeq x) (vamPsiStar KzStar σ₃ ΦStar) :=
  isRateOfFamilyAsymptoticRegularity_of_vam_bounds (fun n ↦ (hαSeq n).1) h3α hΦ hKz_pos
    (norm_resolvent_vamIter_sub_succ_le_kzStar hA hα hf hαSeq hlam hz hKz)

/-- Quantitative rate of $J^A_{\lambda_m}$-asymptotic regularity of `vamIter` for every index
$m \in \mathbb{N}$: under `(H3α_n)` and `(H2λ_n)` with $\lambda_m \le \tilde{\Lambda}_m$
($\tilde{\Lambda}_m \ge 1$), `vamThetaStar NΛ Λ Λm (vamPsiStar KzStar σ₃ ΦStar)` is a rate of
$J^A_{\lambda_m}$-asymptotic regularity of `vamIter A f αSeq lamSeq x`. -/
theorem isRateOfMapAsymptoticRegularity_vamIter {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₃ ΦStar : ℕ → ℕ} {Λ NΛ : ℕ} {x z : X}
    (hΦ : IsRateOfAsymptoticRegularity (vamIter A f αSeq lamSeq x) ΦStar)
    (h3α : IsH3Alpha αSeq σ₃) (h2lam : IsH2Lambda lamSeq Λ NΛ) (hz : z ∈ zeroSet A)
    {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ))
    {m Λm : ℕ} (hΛm_pos : 1 ≤ Λm) (hΛm : lamSeq m ≤ (Λm : ℝ)) :
    IsRateOfMapAsymptoticRegularity (resolvent A (lamSeq m)) (vamIter A f αSeq lamSeq x)
      (vamThetaStar NΛ Λ Λm (vamPsiStar KzStar σ₃ ΦStar)) :=
  isRateOfMapAsymptoticRegularity_of_vam_family_rate hlam h2lam
    (isRateOfFamilyAsymptoticRegularity_vamIter hA hα hf hαSeq hlam hΦ h3α hz hKz_pos hKz)
    hΛm_pos hΛm fun n ↦ hA.norm_resolvent_sub_resolvent_le (hlam n) (hlam m) _

end GlobalVAMQuantitative

/-! ### 4. Qualitative Asymptotic Regularity Corollaries for the VAM Iteration -/

section GlobalVAMQualitative

variable {X : Type*} [NormedAddCommGroup X]

private lemma exists_mem_zeroSet_and_kzStar_ge {A : X → Set X} (hzero : (zeroSet A).Nonempty)
    (α : ℝ) (f : X → X) (x : X) :
    ∃ z ∈ zeroSet A, ∃ KzStar : ℕ,
      1 ≤ KzStar ∧ max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ) := by
  obtain ⟨z, hz⟩ := hzero
  refine ⟨z, hz, max 1 (Nat.ceil (max ‖x - z‖ (‖f z - z‖ / (1 - α)))), le_max_left _ _, ?_⟩
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)

variable [NormedSpace ℝ X]

/-- Qualitative asymptotic regularity of the error-free VAM iteration: if $\mathrm{zer} A \ne
\emptyset$, $\sum_{n=0}^\infty \alpha_n = \infty$, $\sum_{n=0}^\infty |\alpha_n - \alpha_{n+1}| <
\infty$, and either $\sum_{n=0}^\infty |1 - \lambda_{n+1} / \lambda_n| < \infty$,
$\sum_{n=0}^\infty |1 - \lambda_n / \lambda_{n+1}| < \infty$, or both $\inf_n \lambda_n > 0$ and
$\sum_{n=0}^\infty |\lambda_n - \lambda_{n+1}| < \infty$, then
$\lim_{n \to \infty} \|x_n - x_{n+1}\| = 0$. -/
theorem tendsto_norm_vamIter_sub_succ_zero {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    (hzero : (zeroSet A).Nonempty) (hα_div : ¬ Summable αSeq)
    (hα_diff : Summable (fun n ↦ |αSeq n - αSeq (n + 1)|))
    (hlam_cond :
      Summable (fun n ↦ |1 - lamSeq (n + 1) / lamSeq n|) ∨
        Summable (fun n ↦ |1 - lamSeq n / lamSeq (n + 1)|) ∨
        (0 < (⨅ n : ℕ, lamSeq n) ∧ Summable (fun n ↦ |lamSeq n - lamSeq (n + 1)|)))
    (x : X) :
    Filter.Tendsto
      (fun n ↦ ‖vamIter A f αSeq lamSeq x n - vamIter A f αSeq lamSeq x (n + 1)‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨z, hz, KzStar, hKz_pos, hKz⟩ := exists_mem_zeroSet_and_kzStar_ge hzero α f x
  obtain ⟨σ₁, h1α⟩ := (not_summable_iff_exists_isH1Alpha fun n ↦ (hαSeq n).1).mp hα_div
  obtain ⟨σ₂, h2α⟩ := summable_abs_sub_iff_exists_isH2Alpha.mp hα_diff
  have hex_rate : ∃ Φ : ℕ → ℕ, IsRateOfAsymptoticRegularity (vamIter A f αSeq lamSeq x) Φ := by
    rcases hlam_cond with h1 | h1s | ⟨hinf, h3⟩
    · obtain ⟨γ₁, h1lam⟩ := summable_ratio_succ_iff_exists_isH1Lambda.mp h1
      exact ⟨_, isRateOfAsymptoticRegularity_vamIter hA hα hf hαSeq hlam h1α h2α h1lam hz
        hKz_pos hKz⟩
    · obtain ⟨γ₁Star, h1lamStar⟩ := summable_ratio_pred_iff_exists_isH1StarLambda.mp h1s
      exact ⟨_, isRateOfAsymptoticRegularity_vamIter_star hA hα hf hαSeq hlam h1α h2α h1lamStar
        hz hKz_pos hKz⟩
    · obtain ⟨Λ, h2lam⟩ := (pos_ciInf_iff_exists_pos_le hlam).mp hinf
      obtain ⟨γ₃, h3lam⟩ := summable_abs_sub_iff_exists_isH3Lambda.mp h3
      exact ⟨_, isRateOfAsymptoticRegularity_vamIter_of_isH2Lambda_isH3Lambda hA hα hf hαSeq hlam
        h1α h2α h2lam h3lam hz hKz_pos hKz⟩
  obtain ⟨Φ, hΦ⟩ := hex_rate
  simpa only [isAsymptoticallyRegular_iff, dist_eq_norm] using
    isAsymptoticallyRegular_of_isRateOfAsymptoticRegularity hΦ

/-- Qualitative $(J^A_{\lambda_n})$-asymptotic regularity of the error-free VAM iteration: if
$\mathrm{zer} A \ne \emptyset$, $\lim_{n \to \infty} \|x_n - x_{n+1}\| = 0$, and
$\lim_{n \to \infty} \alpha_n = 0$, then $\lim_{n \to \infty} \|x_n - J^A_{\lambda_n} x_n\| = 0$. -/
theorem tendsto_norm_vamIter_sub_resolvent_zero {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    (hzero : (zeroSet A).Nonempty) {x : X}
    (hasymp : Filter.Tendsto
      (fun n ↦ ‖vamIter A f αSeq lamSeq x n - vamIter A f αSeq lamSeq x (n + 1)‖)
      Filter.atTop (nhds 0))
    (hα0 : Filter.Tendsto αSeq Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n ↦ ‖vamIter A f αSeq lamSeq x n -
        resolvent A (lamSeq n) (vamIter A f αSeq lamSeq x n)‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨z, hz, KzStar, hKz_pos, hKz⟩ := exists_mem_zeroSet_and_kzStar_ge hzero α f x
  have hasymp_reg : IsAsymptoticallyRegular (vamIter A f αSeq lamSeq x) := by
    simpa only [isAsymptoticallyRegular_iff, dist_eq_norm] using hasymp
  obtain ⟨ΦStar, hΦ⟩ := isAsymptoticallyRegular_iff_exists_rate.mp hasymp_reg
  obtain ⟨σ₃, h3α⟩ := tendsto_zero_iff_exists_isH3Alpha.mp hα0
  have hΨ := isRateOfFamilyAsymptoticRegularity_vamIter hA hα hf hαSeq hlam hΦ h3α hz hKz_pos hKz
  simpa only [Metric.isFamilyAsymptoticallyRegular_iff, dist_eq_norm] using
    isFamilyAsymptoticallyRegular_of_isRateOfFamilyAsymptoticRegularity hΨ

/-- Qualitative $J^A_{\lambda_m}$-asymptotic regularity of the error-free VAM iteration: if
$\mathrm{zer} A \ne \emptyset$, $\lim_{n \to \infty} \|x_n - x_{n+1}\| = 0$,
$\lim_{n \to \infty} \alpha_n = 0$, and $\inf_{n \in \mathbb{N}} \lambda_n > 0$, then
$\lim_{n \to \infty} \|x_n - J^A_{\lambda_m} x_n\| = 0$ for every $m \in \mathbb{N}$. -/
theorem tendsto_norm_vamIter_sub_resolvent_const_zero {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    (hzero : (zeroSet A).Nonempty) {x : X}
    (hasymp : Filter.Tendsto
      (fun n ↦ ‖vamIter A f αSeq lamSeq x n - vamIter A f αSeq lamSeq x (n + 1)‖)
      Filter.atTop (nhds 0))
    (hα0 : Filter.Tendsto αSeq Filter.atTop (nhds 0))
    (hlam_inf : 0 < (⨅ n : ℕ, lamSeq n)) (m : ℕ) :
    Filter.Tendsto
      (fun n ↦ ‖vamIter A f αSeq lamSeq x n -
        resolvent A (lamSeq m) (vamIter A f αSeq lamSeq x n)‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨z, hz, KzStar, hKz_pos, hKz⟩ := exists_mem_zeroSet_and_kzStar_ge hzero α f x
  have hasymp_reg : IsAsymptoticallyRegular (vamIter A f αSeq lamSeq x) := by
    simpa only [isAsymptoticallyRegular_iff, dist_eq_norm] using hasymp
  obtain ⟨ΦStar, hΦ⟩ := isAsymptoticallyRegular_iff_exists_rate.mp hasymp_reg
  obtain ⟨σ₃, h3α⟩ := tendsto_zero_iff_exists_isH3Alpha.mp hα0
  obtain ⟨Λ, h2lam⟩ := (pos_ciInf_iff_exists_pos_le hlam).mp hlam_inf
  set Λm : ℕ := max 1 (Nat.ceil (lamSeq m))
  have hΛm_pos : 1 ≤ Λm := le_max_left _ _
  have hΛm : lamSeq m ≤ (Λm : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hΘ := isRateOfMapAsymptoticRegularity_vamIter hA hα hf hαSeq hlam hΦ h3α h2lam hz hKz_pos
    hKz hΛm_pos hΛm
  simpa only [Metric.isMapAsymptoticallyRegular_iff, dist_eq_norm] using
    isMapAsymptoticallyRegular_of_isRateOfMapAsymptoticRegularity hΘ

end GlobalVAMQualitative

/-! ### 5. Quantitative Rates for Subset-`C` Accretive VAM -/

section SubsetVAMQuantitative

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Under $\overline{\mathrm{dom} A} \subseteq C \subseteq \mathrm{ran}(\mathrm{Id} + \gamma A)$,
the resolvent $J^A_\gamma$ maps $C$ into itself. -/
theorem vamMapsTo_resolvent_of_subset {A : X → Set X} {C : Set X}
    (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {γ : ℝ} (hγ : 0 < γ) : Set.MapsTo (resolvent A γ) C C :=
  fun _ hy ↦ resolvent_mem_of_subset hdom hran hγ hy

private lemma norm_vamSubsetIter_add_two_sub_add_one_le_simple {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ k, 0 < lamSeq k)
    (x : C) {z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ}
    (hKz : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ (KzStar : ℝ)) (n : ℕ) :
    ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 2) : X) -
        (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X)‖ ≤
      (1 - (1 - α) * αSeq (n + 1)) *
          ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X) -
            (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X)‖ +
        2 * (KzStar : ℝ) * (|αSeq (n + 1) - αSeq n| + |1 - lamSeq (n + 1) / lamSeq n|) := by
  have h := norm_vamSubsetIter_add_two_sub_add_one_le hA hC_conv hdom hran hα hf hαSeq hlam x hz
    hKz n
  have h1α : (1 - αSeq (n + 1)) * |1 - lamSeq (n + 1) / lamSeq n| ≤
      |1 - lamSeq (n + 1) / lamSeq n| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (by linarith [(hαSeq (n + 1)).1] : 1 - αSeq (n + 1) ≤ 1) (abs_nonneg _)
  have hM := mul_le_mul_of_nonneg_left (add_le_add_right h1α |αSeq (n + 1) - αSeq n|)
    (by positivity : (0 : ℝ) ≤ 2 * (KzStar : ℝ))
  linarith

private lemma norm_vamSubsetIter_add_two_sub_add_one_star_le_simple {A : X → Set X}
    (hA : IsAccretive A) {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ k, 0 < lamSeq k)
    (x : C) {z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ}
    (hKz : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ (KzStar : ℝ)) (n : ℕ) :
    ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 2) : X) -
        (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X)‖ ≤
      (1 - (1 - α) * αSeq (n + 1)) *
          ‖(vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X) -
            (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X)‖ +
        2 * (KzStar : ℝ) * (|αSeq (n + 1) - αSeq n| + |1 - lamSeq n / lamSeq (n + 1)|) := by
  have h := norm_vamSubsetIter_add_two_sub_add_one_star_le hA hC_conv hdom hran hα hf hαSeq hlam
    x hz hKz n
  have h1α : (1 - αSeq (n + 1)) * |1 - lamSeq n / lamSeq (n + 1)| ≤
      |1 - lamSeq n / lamSeq (n + 1)| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (by linarith [(hαSeq (n + 1)).1] : 1 - αSeq (n + 1) ≤ 1) (abs_nonneg _)
  have hM := mul_le_mul_of_nonneg_left (add_le_add_right h1α |αSeq (n + 1) - αSeq n|)
    (by positivity : (0 : ℝ) ≤ 2 * (KzStar : ℝ))
  linarith

private lemma norm_resolvent_vamSubsetIter_sub_succ_le_kzStar {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ k, αSeq k ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ k, 0 < lamSeq k)
    (x : C) {z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ}
    (hKz : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ (KzStar : ℝ)) (n : ℕ) :
    ‖resolvent A (lamSeq n)
          (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X) -
        (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X)‖ ≤
      2 * (KzStar : ℝ) * αSeq n := by
  set xnC := vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n
  set Jn := resolvent A (lamSeq n) (xnC : X)
  have heq : Jn - (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X) =
      αSeq n • (Jn - (f xnC : X)) := by
    rw [coe_vamSubsetIter_succ]; simp only [smul_sub, sub_smul, one_smul]; abel
  have h2 := norm_resolvent_vamSubsetIter_sub_apply_le hA hC_conv hdom hran hα hf hαSeq hlam x hz
    hKz n n
  calc ‖Jn - (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x (n + 1) : X)‖
      = αSeq n * ‖Jn - (f xnC : X)‖ := by rw [heq, norm_smul, Real.norm_of_nonneg (hαSeq n).1]
    _ ≤ αSeq n * (2 * (KzStar : ℝ)) := mul_le_mul_of_nonneg_left h2 (hαSeq n).1
    _ = 2 * (KzStar : ℝ) * αSeq n := mul_comm _ _

/-- Ambient-norm quantitative rate of asymptotic regularity of the subset-$C$ VAM iteration for an
accretive operator $A$ satisfying
$\overline{\mathrm{dom} A} \subseteq C \subseteq \mathrm{ran}(\mathrm{Id} + \gamma A)$ and an
$\alpha$-contraction $f : C \to C$ under `(H1α_n)`, `(H2α_n)`, and `(H1λ_n)`. -/
theorem isRateOfAsymptoticRegularity_vamSubsetIter_coe {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₁ : ℕ → ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h1lam : IsH1Lambda lamSeq γ₁) {x : C} {z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ}
    (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfAsymptoticRegularity
      (fun n ↦ (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X))
      (vamPhiStar α KzStar σ₁ (vamChiStar KzStar σ₂ γ₁)) :=
  isRateOfAsymptoticRegularity_of_vam_bounds hα hαSeq (fun _ ↦ abs_nonneg _) h1α h2α
    (isH1Lambda_def lamSeq γ₁ ▸ h1lam) hKz_pos
    (norm_vamSubsetIter_succ_sub_le hA hC_conv hdom hran hα hf hαSeq hlam x hz hKz)
    (norm_vamSubsetIter_add_two_sub_add_one_le_simple hA hC_conv hdom hran hα hf hαSeq hlam x hz
      hKz)

/-- Quantitative rate of asymptotic regularity on the subtype $C$ for the subset-$C$ accretive VAM
iteration under `(H1α_n)`, `(H2α_n)`, and `(H1λ_n)`. -/
theorem isRateOfAsymptoticRegularity_vamSubsetIter {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₁ : ℕ → ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h1lam : IsH1Lambda lamSeq γ₁) {x : C} {z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ}
    (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfAsymptoticRegularity (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x)
      (vamPhiStar α KzStar σ₁ (vamChiStar KzStar σ₂ γ₁)) :=
  isRateOfAsymptoticRegularity_subtype_iff.mpr
    (isRateOfAsymptoticRegularity_vamSubsetIter_coe hA hC_conv hdom hran hα hf hαSeq hlam h1α h2α
      h1lam hz hKz_pos hKz)

/-- Ambient-norm dual-ratio variant of `isRateOfAsymptoticRegularity_vamSubsetIter_coe` under
`(H1λ_n^*)`. -/
theorem isRateOfAsymptoticRegularity_vamSubsetIter_star_coe {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₁Star : ℕ → ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h1lamStar : IsH1StarLambda lamSeq γ₁Star) {x : C} {z : X} (hz : z ∈ zeroSet A)
    {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfAsymptoticRegularity
      (fun n ↦ (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X))
      (vamPhiStar α KzStar σ₁ (vamChiStar KzStar σ₂ γ₁Star)) :=
  isRateOfAsymptoticRegularity_of_vam_bounds hα hαSeq (fun _ ↦ abs_nonneg _) h1α h2α
    (isH1StarLambda_def lamSeq γ₁Star ▸ h1lamStar) hKz_pos
    (norm_vamSubsetIter_succ_sub_le hA hC_conv hdom hran hα hf hαSeq hlam x hz hKz)
    (norm_vamSubsetIter_add_two_sub_add_one_star_le_simple hA hC_conv hdom hran hα hf hαSeq hlam x
      hz hKz)

/-- Subtype-$C$ dual-ratio variant of `isRateOfAsymptoticRegularity_vamSubsetIter` under
`(H1λ_n^*)`. -/
theorem isRateOfAsymptoticRegularity_vamSubsetIter_star {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₁Star : ℕ → ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h1lamStar : IsH1StarLambda lamSeq γ₁Star) {x : C} {z : X} (hz : z ∈ zeroSet A)
    {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfAsymptoticRegularity (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x)
      (vamPhiStar α KzStar σ₁ (vamChiStar KzStar σ₂ γ₁Star)) :=
  isRateOfAsymptoticRegularity_subtype_iff.mpr
    (isRateOfAsymptoticRegularity_vamSubsetIter_star_coe hA hC_conv hdom hran hα hf hαSeq hlam h1α
      h2α h1lamStar hz hKz_pos hKz)

/-- Ambient-norm `(H2λ_n)` + `(H3λ_n)` variant of
`isRateOfAsymptoticRegularity_vamSubsetIter_coe`. -/
theorem isRateOfAsymptoticRegularity_vamSubsetIter_of_isH2Lambda_isH3Lambda_coe {A : X → Set X}
    (hA : IsAccretive A) {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₃ : ℕ → ℕ} {Λ NΛ : ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h2lam : IsH2Lambda lamSeq Λ NΛ) (h3lam : IsH3Lambda lamSeq γ₃)
    {x : C} {z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfAsymptoticRegularity
      (fun n ↦ (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X))
      (vamPhiStar α KzStar σ₁
        (vamChiStar KzStar σ₂ (fun k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))))) :=
  isRateOfAsymptoticRegularity_vamSubsetIter_coe hA hC_conv hdom hran hα hf hαSeq hlam h1α h2α
    (h2lam.isH1Lambda h3lam) hz hKz_pos hKz

/-- Subtype-$C$ `(H2λ_n)` + `(H3λ_n)` variant of `isRateOfAsymptoticRegularity_vamSubsetIter`. -/
theorem isRateOfAsymptoticRegularity_vamSubsetIter_of_isH2Lambda_isH3Lambda {A : X → Set X}
    (hA : IsAccretive A) {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₃ : ℕ → ℕ} {Λ NΛ : ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h2lam : IsH2Lambda lamSeq Λ NΛ) (h3lam : IsH3Lambda lamSeq γ₃)
    {x : C} {z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfAsymptoticRegularity (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x)
      (vamPhiStar α KzStar σ₁
        (vamChiStar KzStar σ₂ (fun k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))))) :=
  isRateOfAsymptoticRegularity_vamSubsetIter hA hC_conv hdom hran hα hf hαSeq hlam h1α h2α
    (h2lam.isH1Lambda h3lam) hz hKz_pos hKz

/-- Ambient-norm quantitative rate of $(J^A_{\lambda_n})$-asymptotic regularity for the subset-$C$
accretive VAM iteration under `(H3α_n)`. -/
theorem isRateOfFamilyAsymptoticRegularity_vamSubsetIter_coe {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₃ ΦStar : ℕ → ℕ} {x : C}
    (hΦ : IsRateOfAsymptoticRegularity
      (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x) ΦStar)
    (h3α : IsH3Alpha αSeq σ₃) {z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (lamSeq n))
      (fun n ↦ (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X))
      (vamPsiStar KzStar σ₃ ΦStar) :=
  isRateOfFamilyAsymptoticRegularity_of_vam_bounds (fun n ↦ (hαSeq n).1) h3α
    (isRateOfAsymptoticRegularity_subtype_iff.mp hΦ) hKz_pos
    (norm_resolvent_vamSubsetIter_sub_succ_le_kzStar hA hC_conv hdom hran hα hf hαSeq hlam x hz
      hKz)

/-- Subtype-$C$ quantitative rate of $(J^A_{\lambda_n})$-asymptotic regularity for the subset-$C$
accretive VAM iteration under `(H3α_n)`. -/
theorem isRateOfFamilyAsymptoticRegularity_vamSubsetIter {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₃ ΦStar : ℕ → ℕ} {x : C}
    (hΦ : IsRateOfAsymptoticRegularity
      (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x) ΦStar)
    (h3α : IsH3Alpha αSeq σ₃) {z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfFamilyAsymptoticRegularity
      (fun n ↦ (vamMapsTo_resolvent_of_subset hdom hran (hlam n)).restrict
        (resolvent A (lamSeq n)) C C)
      (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x)
      (vamPsiStar KzStar σ₃ ΦStar) :=
  (isRateOfFamilyAsymptoticRegularity_subtype_iff
    (fun n ↦ vamMapsTo_resolvent_of_subset hdom hran (hlam n))).mpr
    (isRateOfFamilyAsymptoticRegularity_vamSubsetIter_coe hA hC_conv hdom hran hα hf hαSeq hlam
      hΦ h3α hz hKz_pos hKz)

/-- Ambient-norm quantitative rate of $J^A_{\lambda_m}$-asymptotic regularity for the subset-$C$
accretive VAM iteration under `(H3α_n)` and `(H2λ_n)`. -/
theorem isRateOfMapAsymptoticRegularity_vamSubsetIter_coe {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₃ ΦStar : ℕ → ℕ} {Λ NΛ : ℕ} {x : C}
    (hΦ : IsRateOfAsymptoticRegularity
      (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x) ΦStar)
    (h3α : IsH3Alpha αSeq σ₃) (h2lam : IsH2Lambda lamSeq Λ NΛ) {z : X} (hz : z ∈ zeroSet A)
    {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ (KzStar : ℝ))
    {m Λm : ℕ} (hΛm_pos : 1 ≤ Λm) (hΛm : lamSeq m ≤ (Λm : ℝ)) :
    IsRateOfMapAsymptoticRegularity (resolvent A (lamSeq m))
      (fun n ↦ (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n : X))
      (vamThetaStar NΛ Λ Λm (vamPsiStar KzStar σ₃ ΦStar)) :=
  isRateOfMapAsymptoticRegularity_of_vam_family_rate hlam h2lam
    (isRateOfFamilyAsymptoticRegularity_vamSubsetIter_coe hA hC_conv hdom hran hα hf hαSeq hlam
      hΦ h3α hz hKz_pos hKz)
    hΛm_pos hΛm fun n ↦
      hA.norm_resolvent_sub_resolvent_le (hlam n) (hlam m)
        (hran (hlam n) (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n).2)
        (hran (hlam m) (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x n).2)

/-- Subtype-$C$ quantitative rate of $J^A_{\lambda_m}$-asymptotic regularity for the subset-$C$
accretive VAM iteration under `(H3α_n)` and `(H2λ_n)`. -/
theorem isRateOfMapAsymptoticRegularity_vamSubsetIter {A : X → Set X} (hA : IsAccretive A)
    {C : Set X} (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
    (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    {f : C → C} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : C, ‖(f u : X) - (f v : X)‖ ≤ α * ‖(u : X) - (v : X)‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₃ ΦStar : ℕ → ℕ} {Λ NΛ : ℕ} {x : C}
    (hΦ : IsRateOfAsymptoticRegularity
      (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x) ΦStar)
    (h3α : IsH3Alpha αSeq σ₃) (h2lam : IsH2Lambda lamSeq Λ NΛ) {z : X} (hz : z ∈ zeroSet A)
    {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖(x : X) - z‖
      (‖(f ⟨z, zero_mem_of_mem_zeroSet hdom hz⟩ : X) - z‖ / (1 - α)) ≤ (KzStar : ℝ))
    {m Λm : ℕ} (hΛm_pos : 1 ≤ Λm) (hΛm : lamSeq m ≤ (Λm : ℝ)) :
    IsRateOfMapAsymptoticRegularity
      ((vamMapsTo_resolvent_of_subset hdom hran (hlam m)).restrict (resolvent A (lamSeq m)) C C)
      (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x)
      (vamThetaStar NΛ Λ Λm (vamPsiStar KzStar σ₃ ΦStar)) :=
  (isRateOfMapAsymptoticRegularity_subtype_iff
    (vamMapsTo_resolvent_of_subset hdom hran (hlam m))).mpr
    (isRateOfMapAsymptoticRegularity_vamSubsetIter_coe hA hC_conv hdom hran hα hf hαSeq hlam hΦ
      h3α h2lam hz hKz_pos hKz hΛm_pos hΛm)

end SubsetVAMQuantitative

/-! ### 6. Quantitative and Qualitative Rates for the Exact HPPA Iteration -/

section ExactHPPA

private lemma zero_mem_Ico_zero_one : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨le_rfl, zero_lt_one⟩

variable {X : Type*} [NormedAddCommGroup X]

private lemma const_zero_contraction (u : X) :
    ∀ w₁ w₂ : X, ‖(fun _ : X ↦ u) w₁ - (fun _ : X ↦ u) w₂‖ ≤ 0 * ‖w₁ - w₂‖ := by
  intro w₁ w₂; simp

private lemma max_div_one_sub_zero {u x z : X} {KzStar : ℕ}
    (hKz : max ‖x - z‖ ‖u - z‖ ≤ (KzStar : ℝ)) :
    max ‖x - z‖ (‖(fun _ : X ↦ u) z - z‖ / (1 - 0)) ≤ (KzStar : ℝ) := by
  simpa only [sub_zero, div_one] using hKz

variable [NormedSpace ℝ X]

/-- Quantitative rate of asymptotic regularity of the exact Halpern-type proximal point algorithm
`exactHppaIter A u αSeq lamSeq x` under `(H1α_n)`, `(H2α_n)`, and `(H1λ_n)`, with
$K_z^* \ge \max\{\|x - z\|, \|u - z\|\}$ ($K_z^* \ge 1$). -/
theorem isRateOfAsymptoticRegularity_exactHppaIter {A : X → Set X} (hA : IsMAccretive A)
    {u : X} {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ n, 0 < lamSeq n) {σ₁ σ₂ γ₁ : ℕ → ℕ} (h1α : IsH1Alpha αSeq σ₁)
    (h2α : IsH2Alpha αSeq σ₂) (h1lam : IsH1Lambda lamSeq γ₁) {x z : X} (hz : z ∈ zeroSet A)
    {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar) (hKz : max ‖x - z‖ ‖u - z‖ ≤ (KzStar : ℝ)) :
    IsRateOfAsymptoticRegularity (exactHppaIter A u αSeq lamSeq x)
      (vamPhiStar 0 KzStar σ₁ (vamChiStar KzStar σ₂ γ₁)) := by
  rw [exactHppaIter_eq_vamIter_const]
  exact isRateOfAsymptoticRegularity_vamIter hA zero_mem_Ico_zero_one (const_zero_contraction u)
    hαSeq hlam h1α h2α h1lam hz hKz_pos (max_div_one_sub_zero hKz)

/-- Dual-ratio variant of `isRateOfAsymptoticRegularity_exactHppaIter` under `(H1λ_n^*)`. -/
theorem isRateOfAsymptoticRegularity_exactHppaIter_star {A : X → Set X} (hA : IsMAccretive A)
    {u : X} {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ n, 0 < lamSeq n) {σ₁ σ₂ γ₁Star : ℕ → ℕ} (h1α : IsH1Alpha αSeq σ₁)
    (h2α : IsH2Alpha αSeq σ₂) (h1lamStar : IsH1StarLambda lamSeq γ₁Star) {x z : X}
    (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖x - z‖ ‖u - z‖ ≤ (KzStar : ℝ)) :
    IsRateOfAsymptoticRegularity (exactHppaIter A u αSeq lamSeq x)
      (vamPhiStar 0 KzStar σ₁ (vamChiStar KzStar σ₂ γ₁Star)) := by
  rw [exactHppaIter_eq_vamIter_const]
  exact isRateOfAsymptoticRegularity_vamIter_star hA zero_mem_Ico_zero_one
    (const_zero_contraction u) hαSeq hlam h1α h2α h1lamStar hz hKz_pos (max_div_one_sub_zero hKz)

/-- Variant of `isRateOfAsymptoticRegularity_exactHppaIter` under `(H2λ_n)` and `(H3λ_n)`. -/
theorem isRateOfAsymptoticRegularity_exactHppaIter_of_isH2Lambda_isH3Lambda {A : X → Set X}
    (hA : IsMAccretive A) {u : X} {αSeq lamSeq : ℕ → ℝ}
    (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₃ : ℕ → ℕ} {Λ NΛ : ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h2lam : IsH2Lambda lamSeq Λ NΛ) (h3lam : IsH3Lambda lamSeq γ₃) {x z : X}
    (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖x - z‖ ‖u - z‖ ≤ (KzStar : ℝ)) :
    IsRateOfAsymptoticRegularity (exactHppaIter A u αSeq lamSeq x)
      (vamPhiStar 0 KzStar σ₁
        (vamChiStar KzStar σ₂ (fun k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))))) :=
  isRateOfAsymptoticRegularity_exactHppaIter hA hαSeq hlam h1α h2α (h2lam.isH1Lambda h3lam) hz
    hKz_pos hKz

/-- Quantitative rate of $(J^A_{\lambda_n})$-asymptotic regularity of `exactHppaIter` under
`(H3α_n)`. -/
theorem isRateOfFamilyAsymptoticRegularity_exactHppaIter {A : X → Set X} (hA : IsMAccretive A)
    {u : X} {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ n, 0 < lamSeq n) {σ₃ ΦStar : ℕ → ℕ} {x z : X}
    (hΦ : IsRateOfAsymptoticRegularity (exactHppaIter A u αSeq lamSeq x) ΦStar)
    (h3α : IsH3Alpha αSeq σ₃) (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖x - z‖ ‖u - z‖ ≤ (KzStar : ℝ)) :
    IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (lamSeq n))
      (exactHppaIter A u αSeq lamSeq x) (vamPsiStar KzStar σ₃ ΦStar) := by
  rw [exactHppaIter_eq_vamIter_const] at hΦ ⊢
  exact isRateOfFamilyAsymptoticRegularity_vamIter hA zero_mem_Ico_zero_one
    (const_zero_contraction u) hαSeq hlam hΦ h3α hz hKz_pos (max_div_one_sub_zero hKz)

/-- Quantitative rate of $J^A_{\lambda_m}$-asymptotic regularity of `exactHppaIter` for every
$m \in \mathbb{N}$ under `(H3α_n)` and `(H2λ_n)`. -/
theorem isRateOfMapAsymptoticRegularity_exactHppaIter {A : X → Set X} (hA : IsMAccretive A)
    {u : X} {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ n, 0 < lamSeq n) {σ₃ ΦStar : ℕ → ℕ} {Λ NΛ : ℕ} {x z : X}
    (hΦ : IsRateOfAsymptoticRegularity (exactHppaIter A u αSeq lamSeq x) ΦStar)
    (h3α : IsH3Alpha αSeq σ₃) (h2lam : IsH2Lambda lamSeq Λ NΛ) (hz : z ∈ zeroSet A)
    {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar) (hKz : max ‖x - z‖ ‖u - z‖ ≤ (KzStar : ℝ))
    {m Λm : ℕ} (hΛm_pos : 1 ≤ Λm) (hΛm : lamSeq m ≤ (Λm : ℝ)) :
    IsRateOfMapAsymptoticRegularity (resolvent A (lamSeq m)) (exactHppaIter A u αSeq lamSeq x)
      (vamThetaStar NΛ Λ Λm (vamPsiStar KzStar σ₃ ΦStar)) := by
  rw [exactHppaIter_eq_vamIter_const] at hΦ ⊢
  exact isRateOfMapAsymptoticRegularity_vamIter hA zero_mem_Ico_zero_one
    (const_zero_contraction u) hαSeq hlam hΦ h3α h2lam hz hKz_pos (max_div_one_sub_zero hKz)
    hΛm_pos hΛm

/-- Qualitative asymptotic regularity of the exact HPPA iteration without error hypotheses. -/
theorem tendsto_norm_exactHppaIter_sub_succ_zero {A : X → Set X} (hA : IsMAccretive A) (u : X)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    (hzero : (zeroSet A).Nonempty) (hα_div : ¬ Summable αSeq)
    (hα_diff : Summable (fun n ↦ |αSeq n - αSeq (n + 1)|))
    (hlam_cond :
      Summable (fun n ↦ |1 - lamSeq (n + 1) / lamSeq n|) ∨
        Summable (fun n ↦ |1 - lamSeq n / lamSeq (n + 1)|) ∨
        (0 < (⨅ n : ℕ, lamSeq n) ∧ Summable (fun n ↦ |lamSeq n - lamSeq (n + 1)|)))
    (x : X) :
    Filter.Tendsto
      (fun n ↦ ‖exactHppaIter A u αSeq lamSeq x n - exactHppaIter A u αSeq lamSeq x (n + 1)‖)
      Filter.atTop (nhds 0) := by
  simp only [exactHppaIter_eq_vamIter_const]
  exact tendsto_norm_vamIter_sub_succ_zero hA zero_mem_Ico_zero_one (const_zero_contraction u)
    hαSeq hlam hzero hα_div hα_diff hlam_cond x

/-- Qualitative $(J^A_{\lambda_n})$-asymptotic regularity of the exact HPPA iteration without error
hypotheses. -/
theorem tendsto_norm_exactHppaIter_sub_resolvent_zero {A : X → Set X} (hA : IsMAccretive A)
    {u : X} {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ n, 0 < lamSeq n) (hzero : (zeroSet A).Nonempty) {x : X}
    (hasymp : Filter.Tendsto
      (fun n ↦ ‖exactHppaIter A u αSeq lamSeq x n - exactHppaIter A u αSeq lamSeq x (n + 1)‖)
      Filter.atTop (nhds 0))
    (hα0 : Filter.Tendsto αSeq Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n ↦ ‖exactHppaIter A u αSeq lamSeq x n -
        resolvent A (lamSeq n) (exactHppaIter A u αSeq lamSeq x n)‖)
      Filter.atTop (nhds 0) := by
  simp only [exactHppaIter_eq_vamIter_const] at hasymp ⊢
  exact tendsto_norm_vamIter_sub_resolvent_zero hA zero_mem_Ico_zero_one
    (const_zero_contraction u) hαSeq hlam hzero hasymp hα0

/-- Qualitative $J^A_{\lambda_m}$-asymptotic regularity of the exact HPPA iteration for every
$m \in \mathbb{N}$ without error hypotheses. -/
theorem tendsto_norm_exactHppaIter_sub_resolvent_const_zero {A : X → Set X} (hA : IsMAccretive A)
    {u : X} {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ n, 0 < lamSeq n) (hzero : (zeroSet A).Nonempty) {x : X}
    (hasymp : Filter.Tendsto
      (fun n ↦ ‖exactHppaIter A u αSeq lamSeq x n - exactHppaIter A u αSeq lamSeq x (n + 1)‖)
      Filter.atTop (nhds 0))
    (hα0 : Filter.Tendsto αSeq Filter.atTop (nhds 0))
    (hlam_inf : 0 < (⨅ n : ℕ, lamSeq n)) (m : ℕ) :
    Filter.Tendsto
      (fun n ↦ ‖exactHppaIter A u αSeq lamSeq x n -
        resolvent A (lamSeq m) (exactHppaIter A u αSeq lamSeq x n)‖)
      Filter.atTop (nhds 0) := by
  simp only [exactHppaIter_eq_vamIter_const] at hasymp ⊢
  exact tendsto_norm_vamIter_sub_resolvent_const_zero hA zero_mem_Ico_zero_one
    (const_zero_contraction u) hαSeq hlam hzero hasymp hα0 hlam_inf m

end ExactHPPA

/-! ### 7. Joint Non-Vacuity Witnesses (Non-Hilbert Banach & Non-`m`-Accretive Subset `C`) -/

section Witnesses

/-- Infinite-dimensional non-Hilbert Banach witness on $\ell^1(\mathbb{N})$: there exist a
nonlinear $m$-accretive operator $A$ with multiple distinct zeros, a strict
$\frac{1}{2}$-contraction $f$, and non-constant parameter sequences $(\alpha_n), (\lambda_n)$
simultaneously inhabiting the quantitative VAM and exact HPPA asymptotic regularity theorems. -/
theorem vam_infiniteDimensional_banach_witness :
    let L₁ := lp (fun _ : ℕ ↦ ℝ) 1
    ¬ FiniteDimensional ℝ L₁ ∧
      (∃ u v : L₁, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 ≠ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) ∧
      ∃ (A : L₁ → Set L₁) (f : L₁ → L₁) (u x z : L₁) (αSeq lamSeq : ℕ → ℝ)
        (σ₁ σ₂ σ₃ γ₁ : ℕ → ℕ) (KzStar : ℕ),
        IsMAccretive A ∧ z ∈ zeroSet A ∧ x ≠ z ∧
          IsRateOfAsymptoticRegularity (vamIter A f αSeq lamSeq x)
            (vamPhiStar (1 / 2) KzStar σ₁ (vamChiStar KzStar σ₂ γ₁)) ∧
          IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (lamSeq n))
            (vamIter A f αSeq lamSeq x)
            (vamPsiStar KzStar σ₃ (vamPhiStar (1 / 2) KzStar σ₁ (vamChiStar KzStar σ₂ γ₁))) ∧
          IsRateOfMapAsymptoticRegularity (resolvent A (lamSeq 0))
            (vamIter A f αSeq lamSeq x)
            (vamThetaStar 0 1 2
              (vamPsiStar KzStar σ₃
                (vamPhiStar (1 / 2) KzStar σ₁ (vamChiStar KzStar σ₂ γ₁)))) ∧
          IsRateOfAsymptoticRegularity (exactHppaIter A u αSeq lamSeq x)
            (vamPhiStar 0 KzStar σ₁ (vamChiStar KzStar σ₂ γ₁)) := by
  obtain ⟨hnfin, hnpar, A, hA, z₁, z₂, hz_ne, hz₁, _⟩ :=
    exists_infiniteDimensional_nonHilbert_isMAccretive_lp_one
  refine ⟨hnfin, hnpar, ?_⟩
  let L₁ := lp (fun _ : ℕ ↦ ℝ) 1
  rcases parameter_hypotheses_joint_witness (X := L₁) (v := 0) (by simp) with
    ⟨hα_mem, hlam_pos, h1α, h2α, h3α, h2lam, _, h1lam, _, _⟩
  let f : L₁ → L₁ := fun w ↦ (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z₂
  have hf_lip : ∀ w₁ w₂ : L₁, ‖f w₁ - f w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    have hsub : f w₁ - f w₂ = (1 / 2 : ℝ) • (w₁ - w₂) := by
      dsimp [f]; simp only [smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  set KzStar : ℕ := max 1 (Nat.ceil (max ‖z₂ - z₁‖ (‖f z₁ - z₁‖ / (1 - (1 / 2 : ℝ)))))
  have hKz_pos : 1 ≤ KzStar := le_max_left _ _
  have hKz_vam : max ‖z₂ - z₁‖ (‖f z₁ - z₁‖ / (1 - (1 / 2 : ℝ))) ≤ (KzStar : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hKz_hppa : max ‖z₂ - z₁‖ ‖z₁ - z₁‖ ≤ (KzStar : ℝ) := by
    have h0 : ‖z₁ - z₁‖ ≤ ‖f z₁ - z₁‖ / (1 - (1 / 2 : ℝ)) := by
      rw [sub_self, norm_zero]; positivity
    exact (max_le_max_left _ h0).trans hKz_vam
  have hα : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hvam1 := isRateOfAsymptoticRegularity_vamIter hA hα hf_lip hα_mem hlam_pos h1α h2α h1lam
    hz₁ hKz_pos hKz_vam
  have hvam2 := isRateOfFamilyAsymptoticRegularity_vamIter hA hα hf_lip hα_mem hlam_pos hvam1 h3α
    hz₁ hKz_pos hKz_vam
  have hlam0 : (1 : ℝ) + 1 / ((0 : ℕ) + 1 : ℝ) ≤ (2 : ℕ) := by norm_num
  have hvam3 := isRateOfMapAsymptoticRegularity_vamIter hA hα hf_lip hα_mem hlam_pos hvam1 h3α
    h2lam hz₁ hKz_pos hKz_vam (by decide : 1 ≤ 2) hlam0
  have hhppa := isRateOfAsymptoticRegularity_exactHppaIter hA hα_mem hlam_pos h1α h2α h1lam hz₁
    hKz_pos hKz_hppa
  exact ⟨A, f, z₁, z₂, z₁, _, _, _, _, _, _, KzStar, hA, hz₁, hz_ne.symm,
    hvam1, hvam2, hvam3, hhppa⟩

/-- Non-$m$-accretive subset-$C$ witness on the non-Hilbert $\ell^\infty$ plane $\mathbb{R} \times
\mathbb{R}$: on the closed positive quadrant $C = [0, \infty) \times [0, \infty)$, the restricted
identity $A(p) = \{u \mid p \in C \wedge u = p\}$ is accretive, is *not* $m$-accretive on
$\mathbb{R} \times \mathbb{R}$, satisfies $\overline{\mathrm{dom} A} = C \subseteq
\mathrm{ran}(\mathrm{Id} + \gamma A)$ for all $\gamma > 0$, and genuinely inhabits the subset-$C$
VAM rate theorems `isRateOfAsymptoticRegularity_vamSubsetIter`,
`isRateOfFamilyAsymptoticRegularity_vamSubsetIter`, and
`isRateOfMapAsymptoticRegularity_vamSubsetIter`. -/
theorem vam_subset_nonMAccretive_witness :
    ∃ (A : ℝ × ℝ → Set (ℝ × ℝ)) (C : Set (ℝ × ℝ)) (_ : IsClosed C)
      (hC_conv : Convex ℝ C) (hdom : closure (effectiveDomain A) ⊆ C)
      (hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)))
      (f : C → C) (x : C) (z : ℝ × ℝ) (αSeq lamSeq : ℕ → ℝ)
      (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
      (σ₁ σ₂ σ₃ γ₁ : ℕ → ℕ),
      IsAccretive A ∧ ¬ IsMAccretive A ∧ z ∈ zeroSet A ∧ (x : ℝ × ℝ) ≠ z ∧
        IsRateOfAsymptoticRegularity
          (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x)
          (vamPhiStar (1 / 2) 2 σ₁ (vamChiStar 2 σ₂ γ₁)) ∧
        IsRateOfFamilyAsymptoticRegularity
          (fun n ↦ (vamMapsTo_resolvent_of_subset hdom hran (hlam n)).restrict
            (resolvent A (lamSeq n)) C C)
          (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x)
          (vamPsiStar 2 σ₃ (vamPhiStar (1 / 2) 2 σ₁ (vamChiStar 2 σ₂ γ₁))) ∧
        IsRateOfMapAsymptoticRegularity
          ((vamMapsTo_resolvent_of_subset hdom hran (hlam 0)).restrict
            (resolvent A (lamSeq 0)) C C)
          (vamSubsetIter A C hC_conv hdom hran f αSeq lamSeq hαSeq hlam x)
          (vamThetaStar 0 1 2
            (vamPsiStar 2 σ₃ (vamPhiStar (1 / 2) 2 σ₁ (vamChiStar 2 σ₂ γ₁)))) := by
  let C : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
  let A : ℝ × ℝ → Set (ℝ × ℝ) := fun p ↦ {u | p ∈ C ∧ u = p}
  have hC_closed : IsClosed C :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)
  have hC_conv : Convex ℝ C := fun p hp q hq a b ha hb _ ↦
    ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
      add_nonneg (mul_nonneg ha hp.2) (mul_nonneg hb hq.2)⟩
  have hdom : closure (effectiveDomain A) ⊆ C :=
    closure_minimal (fun _ ⟨_, hpC, _⟩ ↦ hpC) hC_closed
  have hran : ∀ ⦃γ : ℝ⦄, 0 < γ → C ⊆ operatorRange (opAdd (ofFun id) (opSmul γ A)) := by
    intro γ hγ q hq
    have h1γ : 0 < 1 + γ := by linarith
    let p : ℝ × ℝ := (1 + γ)⁻¹ • q
    have hpC : p ∈ C :=
      ⟨mul_nonneg (inv_nonneg.mpr h1γ.le) hq.1, mul_nonneg (inv_nonneg.mpr h1γ.le) hq.2⟩
    refine ⟨p, mem_opAdd_iff.mpr ⟨p, rfl, γ • p, mem_opSmul_iff.mpr ⟨p, ⟨hpC, rfl⟩, rfl⟩, ?_⟩⟩
    nth_rw 1 [← one_smul ℝ p]
    rw [← add_smul]
    dsimp [p]
    rw [smul_smul, mul_inv_cancel₀ h1γ.ne', one_smul]
  have hA_acc : IsAccretive A :=
    isAccretive_iff.mpr fun {_ _ u v} ⟨_, hup⟩ ⟨_, hvq⟩ {γ} hγ ↦ by
      subst hup hvq
      have hcomb : u - v + γ • (u - v) = (1 + γ) • (u - v) := by rw [add_smul, one_smul]
      rw [hcomb, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  have hA_not_m : ¬ IsMAccretive A := by
    intro hm
    obtain ⟨p, u, ⟨hpC, rfl⟩, heq⟩ := hm.exists_mem_add_smul_eq zero_lt_one ((-1, -1) : ℝ × ℝ)
    have hfst := congrArg Prod.fst heq
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, one_mul] at hfst
    linarith [hpC.1]
  have hz0 : ((0, 0) : ℝ × ℝ) ∈ zeroSet A := mem_zeroSet_iff.mpr ⟨⟨le_rfl, le_rfl⟩, rfl⟩
  let f : C → C := fun p ↦
    ⟨(1 / 2 : ℝ) • (p : ℝ × ℝ) + ((1 / 2 : ℝ), 0),
      ⟨by simp; linarith [p.2.1], by simp; linarith [p.2.2]⟩⟩
  have hf_lip : ∀ u v : C,
      ‖(f u : ℝ × ℝ) - (f v : ℝ × ℝ)‖ ≤ (1 / 2 : ℝ) * ‖(u : ℝ × ℝ) - (v : ℝ × ℝ)‖ := by
    intro u v
    have hsub : (f u : ℝ × ℝ) - (f v : ℝ × ℝ) =
        (1 / 2 : ℝ) • ((u : ℝ × ℝ) - (v : ℝ × ℝ)) := by
      dsimp [f]; simp only [smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  let x : C := ⟨(1, 0), ⟨by norm_num, le_rfl⟩⟩
  have hx_ne : (x : ℝ × ℝ) ≠ (0, 0) := fun h ↦ by
    have := congrArg Prod.fst h; norm_num [x] at this
  have hKz : max ‖(x : ℝ × ℝ) - (0, 0)‖
      (‖(f ⟨(0, 0), zero_mem_of_mem_zeroSet hdom hz0⟩ : ℝ × ℝ) - (0, 0)‖ /
        (1 - (1 / 2 : ℝ))) ≤ ((2 : ℕ) : ℝ) := by
    simp [x, f, Prod.norm_def]; norm_num
  rcases parameter_hypotheses_joint_witness (X := ℝ × ℝ) (v := 0) (by simp) with
    ⟨hα_mem, hlam_pos, h1α, h2α, h3α, h2lam, _, h1lam, _, _⟩
  have hα : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsub1 := isRateOfAsymptoticRegularity_vamSubsetIter hA_acc hC_conv hdom hran hα hf_lip
    hα_mem hlam_pos h1α h2α h1lam hz0 (by decide : 1 ≤ 2) hKz
  have hsub2 := isRateOfFamilyAsymptoticRegularity_vamSubsetIter hA_acc hC_conv hdom hran hα
    hf_lip hα_mem hlam_pos hsub1 h3α hz0 (by decide : 1 ≤ 2) hKz
  have hlam0 : (1 : ℝ) + 1 / ((0 : ℕ) + 1 : ℝ) ≤ (2 : ℕ) := by norm_num
  have hsub3 := isRateOfMapAsymptoticRegularity_vamSubsetIter hA_acc hC_conv hdom hran hα hf_lip
    hα_mem hlam_pos hsub1 h3α h2lam hz0 (by decide : 1 ≤ 2) hKz (by decide : 1 ≤ 2) hlam0
  exact ⟨A, C, hC_closed, hC_conv, hdom, hran, f, x, (0, 0), _, _, hα_mem, hlam_pos,
    _, _, _, _, hA_acc, hA_not_m, hz0, hx_ne, hsub1, hsub2, hsub3⟩

end Witnesses

end Papers.arxiv_2402_17947
