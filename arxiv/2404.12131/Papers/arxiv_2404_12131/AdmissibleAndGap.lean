module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan D. Sokal, James Walrad,
   "Continued-fraction characterization of Stieltjes moment sequences with support in $[\xi,
   \infty)$", arXiv:2404.12131, https://arxiv.org/abs/2404.12131. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.StieltjesSpectralGap
public import Papers.arxiv_2404_12131.MainTheorem
public import TauCeti.Probability.Distributions.LogNormal.MomentIndeterminacy

import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Admissible Initial Parameters and Spectral Gaps (Remarks 2 and 3)

Formalization of Remarks 2 and 3 of Sokal–Walrad (`arXiv:2404.12131`) under standard Lean
axioms: `I(a) = [0, g₀^max]` (`ξ > 0`), the two-point example `(1 + 2^n) / 2` (`g₀^max = 0`) and
statement-discrepancy witnesses, and the maximal spectral gap for `a_n = q^{-n(n-1)/2}`
(`0 < q < 1`, specialized at `q = e^{-1}`).

## Main declarations
- Remark 2 (`main.tex:1054-1098`): `zero_mem_admissibleG0Set`, `admissibleG0Set_zero_eq_empty`,
  `alpha0_pos_of_isXiStieltjesMomentSeq`, `admissibleG0Set_le_bound`, `bddAbove_admissibleG0Set`,
  `sSup_admissibleG0Set_le`, `admissibleG0Set_eq_Icc`, `exists_sSup_admissibleG0Set_ge_arbitrary`,
  `twoPointSeq`, `twoPointScaledSeq`, `twoPointAlpha`, `twoPointScaledAlpha`,
  `admissibleG0Set_twoPointAlpha_eq_singleton_zero`,
  `admissibleG0Set_twoPointScaledAlpha_eq_singleton_zero`,
  `literalAdmissibleG0Set_twoPointAlpha_eq_empty`, `twoPointSeq_g3_paper_formula_ne`.
- Remark 3 (`main.tex:1182-1226`): `exists_xiStieltjes_of_sIndeterminate`,
  `maximal_spectral_gap_of_sIndeterminate`, `stieltjesWigertSeq`,
  `stieltjesWigertSeq_sIndeterminate`, `exists_maximal_spectral_gap_stieltjesWigert`,
  `stieltjesWigertBaseSeq`, `stieltjesWigertBaseSeq_sIndeterminate`,
  `exists_maximal_spectral_gap_stieltjesWigertBase`.

## Formalization Notes
- `main.tex:1057-1060`: `literalAdmissibleG0Set 1 twoPointAlpha = ∅` (`0 ∉ I_lit(a)`); S-fraction
  equivalence (`admissibleG0Set`) repairs `I(a) = [0, g₀^max]`, and `a 0 ≠ 0` is required for
  uniqueness (`admissibleG0Set ξ 0 = ∅` for `ξ > 0`).
- `main.tex:1094` (eq. `(22c)`): `g₃ = -g₀ / (3(1 - 2 g₀))` fails `1 + g₂ + g₃ = 4/3`
  (`5/3 ≠ 4/3`); the sharp identity is `g₃ = -g₀ / (1 - 2 g₀)`.
-/

public section

namespace Papers.arxiv_2404_12131

open Filter MeasureTheory PaperLib PaperLib.PowerSeries PowerSeries TauCeti.Probability Topology
open scoped BigOperators PowerSeries

/-! ### 1. Admissible set `I(a)` and `g₀^max` (Remark 2) -/

private lemma coeff_one_sFraction {R : Type*} [CommRing R] (d : ℕ → R) :
    coeff 1 (sFraction d) = d 0 := by rw [← stieltjesUnit_eq_sFraction, coeff_one_stieltjesUnit]

private lemma mem_admissibleG0Set_le {ξ : ℝ} (hξ : 0 < ξ) {α : ℕ → ℝ} {g0 : ℝ}
    (hg0 : g0 ∈ admissibleG0Set ξ α) : g0 ≤ α 0 / ξ - 1 := by
  rcases mem_admissibleG0Set_iff.mp hg0 with ⟨_, g, h0, hg, hs⟩
  have h1 := congrArg (coeff 1) hs
  rw [coeff_one_sFraction, coeff_one_sFraction, show (0 : ℕ) = 2 * 0 by rfl,
    sokalWalradAlphaCoeff_two_mul, h0] at h1
  linarith [(le_div_iff₀ hξ).mpr (by linarith [hg 1] : (1 + g0) * ξ ≤ α 0)]

private lemma mem_admissibleG0Set_of_le {ξ : ℝ} (hξ : 0 ≤ ξ) {α : ℕ → ℝ} {x y : ℝ}
    (hy : y ∈ admissibleG0Set ξ α) (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    x ∈ admissibleG0Set ξ α := by
  rcases mem_admissibleG0Set_iff.mp hy with ⟨_, g, hg0, hg, hs⟩
  obtain ⟨g', hg'0, _, _, hg'_nn, hα_eq⟩ :=
    exists_sokalWalradG_of_mem_Icc hξ hg hx0 (hg0.symm ▸ hxy)
  refine mem_admissibleG0Set_iff.mpr ⟨hx0, g', hg'0, hg'_nn, ?_⟩
  rwa [show sokalWalradAlphaCoeff ξ g' = sokalWalradAlphaCoeff ξ g from funext hα_eq]

private lemma witness_alpha_eq {ξ : ℝ} {α g : ℕ → ℝ}
    (ht : toStandardSFrac (sokalWalradAlphaCoeff ξ g) = α)
    {k : ℕ} (hk : α k ≠ 0) : sokalWalradAlphaCoeff ξ g k = α k := by
  rw [← ht] at hk ⊢; exact (toStandardSFrac_eq_self_of_ne_zero fun j hj hjz ↦
    hk (toStandardSFrac_eq_zero_of_le hj hjz)).symm

private lemma even_alpha_ne_zero {ξ : ℝ} (hξ : 0 < ξ) {α g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k)
    (ht : toStandardSFrac (sokalWalradAlphaCoeff ξ g) = α) {j : ℕ}
    (hne : ∀ i < 2 * j, α i ≠ 0) : α (2 * j) ≠ 0 := by
  intro haz
  rw [← ht] at haz
  rcases toStandardSFrac_eq_zero_iff.mp haz with ⟨m, hm, hmz⟩
  rcases eq_or_lt_of_le hm with rfl | hmlt
  · rw [sokalWalradAlphaCoeff_two_mul] at hmz
    have := hg (2 * j); have := hg (2 * j + 1); nlinarith
  · exact hne m hmlt (by rw [← ht]; exact toStandardSFrac_eq_zero_of_le le_rfl hmz)

/-- Under the hypotheses of Remark 2 (`ξ > 0`), `0 ∈ admissibleG0Set ξ α`. -/
theorem zero_mem_admissibleG0Set {ξ : ℝ} (hξ : 0 < ξ) {a α : ℕ → ℝ} (ha0 : a 0 ≠ 0)
    (ha : IsXiStieltjesMomentSeq ξ a) (hα : PowerSeries.IsStandardSFrac α)
    (hmk : PowerSeries.mk a = PowerSeries.C (a 0) * PowerSeries.sFraction α) :
    0 ∈ admissibleG0Set ξ α := by
  obtain ⟨c, g, _, hg0, hg, ha_eq⟩ := (main_theorem_a_iff_b hξ.le).mp ha
  have hc_eq : a 0 = c := by
    simpa [coeff_zero_eq_constantCoeff_apply] using congrArg (coeff 0) ha_eq
  have ha_std : C (a 0) * sFraction (toStandardSFrac (sokalWalradAlphaCoeff ξ g)) =
      C (a 0) * sFraction α := by
    rw [sFraction_toStandardSFrac, ← hmk, hc_eq, ha_eq]
  have heq := (eq_of_sFraction_repr_eq ha0 (isStandardSFrac_toStandardSFrac _) hα ha_std).2
  exact mem_admissibleG0Set_iff.mpr ⟨le_rfl, g, hg0, hg,
    (sFraction_toStandardSFrac _).symm.trans (congrArg sFraction heq)⟩

/-- Necessity of `a 0 ≠ 0` in Remark 2: for `a = 0` and `α = 0`, `mk a = C (a 0) * sFraction α`
holds trivially, yet `admissibleG0Set ξ 0 = ∅` whenever `0 < ξ`. -/
theorem admissibleG0Set_zero_eq_empty {ξ : ℝ} (hξ : 0 < ξ) : admissibleG0Set ξ 0 = ∅ := by
  ext g0
  simp only [mem_admissibleG0Set_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, g, _, hg, hs⟩
  have h1 := congrArg (coeff 1) hs
  rw [coeff_one_sFraction, coeff_one_sFraction, show (0 : ℕ) = 2 * 0 by rfl,
    sokalWalradAlphaCoeff_two_mul, Pi.zero_apply] at h1
  have := hg 0
  have := hg 1
  nlinarith

/-- Under the hypotheses of Remark 2 (`ξ > 0`, `a 0 ≠ 0`), `0 < α 0`. -/
theorem alpha0_pos_of_isXiStieltjesMomentSeq {ξ : ℝ} (hξ : 0 < ξ) {a α : ℕ → ℝ}
    (ha0 : a 0 ≠ 0) (ha : IsXiStieltjesMomentSeq ξ a) (hα : PowerSeries.IsStandardSFrac α)
    (hmk : PowerSeries.mk a = PowerSeries.C (a 0) * PowerSeries.sFraction α) : 0 < α 0 := by
  obtain ⟨_, g, _, hg, hs⟩ :=
    mem_admissibleG0Set_iff.mp (zero_mem_admissibleG0Set hξ ha0 ha hα hmk)
  have h1 := congrArg (coeff 1) hs
  rw [coeff_one_sFraction, coeff_one_sFraction, show (0 : ℕ) = 2 * 0 by rfl,
    sokalWalradAlphaCoeff_two_mul] at h1
  have := hg 0; have := hg 1; nlinarith

/-- Any `g0 ∈ admissibleG0Set ξ α` (`ξ > 0`) satisfies `g0 ≤ α 0 / ξ - 1`. -/
theorem admissibleG0Set_le_bound {ξ : ℝ} (hξ : 0 < ξ) {α : ℕ → ℝ} (hα0 : α 0 ≠ 0)
    (hα : PowerSeries.IsStandardSFrac α) {g0 : ℝ} (hg0 : g0 ∈ admissibleG0Set ξ α) :
    g0 ≤ α 0 / ξ - 1 := by
  obtain ⟨_, g, h0, hg, ht⟩ := (mem_admissibleG0Set_iff_toStandardSFrac hα).mp hg0
  have hs0 := witness_alpha_eq ht hα0
  rw [show (0 : ℕ) = 2 * 0 by rfl, sokalWalradAlphaCoeff_two_mul, h0] at hs0
  linarith [(le_div_iff₀ hξ).mpr (by linarith [hg 1] : (1 + g0) * ξ ≤ α 0)]

/-- `admissibleG0Set ξ α` is bounded above whenever `0 < ξ`. -/
theorem bddAbove_admissibleG0Set {ξ : ℝ} (hξ : 0 < ξ) (α : ℕ → ℝ) :
    BddAbove (admissibleG0Set ξ α) := ⟨α 0 / ξ - 1, fun _ hg0 ↦ mem_admissibleG0Set_le hξ hg0⟩

/-- Whenever `admissibleG0Set ξ α` is nonempty (`0 < ξ`), its supremum satisfies
`sSup (admissibleG0Set ξ α) ≤ α 0 / ξ - 1`. -/
theorem sSup_admissibleG0Set_le {ξ : ℝ} (hξ : 0 < ξ) {α : ℕ → ℝ}
    (hne : (admissibleG0Set ξ α).Nonempty) : sSup (admissibleG0Set ξ α) ≤ α 0 / ξ - 1 :=
  csSup_le hne fun _ hg0 ↦ mem_admissibleG0Set_le hξ hg0

private noncomputable def canonG (ξ : ℝ) (α : ℕ → ℝ) (g0 : ℝ) : ℕ → ℝ
  | 0 => g0
  | 1 => @ite ℝ (α 0 = 0) (Classical.propDecidable _) 0 (α 0 - ξ * (1 + g0))
  | k + 2 =>
    @ite ℝ (∃ i ≤ k + 1, α i = 0) (Classical.propDecidable _) 0
      (if k % 2 = 0 then α (k + 1) * (1 + canonG ξ α g0 k) / canonG ξ α g0 (k + 1)
       else α (k + 1) - ξ * (1 + canonG ξ α g0 (k + 1)))

private lemma canonG_of_exists_zero {ξ : ℝ} {α : ℕ → ℝ} {g0 : ℝ} {n : ℕ}
    (h : ∃ i < n, α i = 0) : canonG ξ α g0 n = 0 := by
  classical
  rcases h with ⟨i, hi, hai⟩
  rcases n with _ | _ | k
  · exact absurd hi (Nat.not_lt_zero _)
  · rw [show i = 0 by omega] at hai; simp [canonG, hai]
  · simp [canonG, (⟨i, by omega, hai⟩ : ∃ j ≤ k + 1, α j = 0)]

private lemma canonG_eq_of_witness {ξ : ℝ} {α : ℕ → ℝ} {g0 : ℝ} {g : ℕ → ℝ}
    (hg0 : g 0 = g0) (hg : ∀ k, 0 ≤ g k)
    (ht : toStandardSFrac (sokalWalradAlphaCoeff ξ g) = α) (n : ℕ)
    (hne : ∀ i < n, α i ≠ 0) : g n = canonG ξ α g0 n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact hg0
    · have h0_ne : α 0 ≠ 0 := hne 0 Nat.zero_lt_one
      have hs0 := witness_alpha_eq ht h0_ne
      rw [show (0 : ℕ) = 2 * 0 by rfl, sokalWalradAlphaCoeff_two_mul, hg0] at hs0
      simp only [canonG, h0_ne, ↓reduceIte]; linarith
    · have hk0 := ih k (by omega) fun i hi ↦ hne i (by omega)
      have hk1 := ih (k + 1) (by omega) fun i hi ↦ hne i (by omega)
      have hnex : ¬ ∃ i ≤ k + 1, α i = 0 := fun ⟨i, hi, hai⟩ ↦ hne i (by omega) hai
      have hk1_ne : α (k + 1) ≠ 0 := hne (k + 1) (by omega)
      have hsk1 := witness_alpha_eq ht hk1_ne
      simp only [canonG, hnex, ↓reduceIte]
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [← two_mul] at *
        simp only [show (2 * j) % 2 = 0 by omega, ↓reduceIte]
        rw [sokalWalradAlphaCoeff_two_mul_add_one] at hsk1
        have h1g : 0 < 1 + g (2 * j) := by linarith [hg (2 * j)]
        have hgj_ne : g (2 * j + 1) ≠ 0 := fun hz ↦ by
          rw [hz, zero_mul, zero_div] at hsk1; exact hk1_ne hsk1.symm
        rw [← hk0, ← hk1, show 2 * j + 1 + 1 = 2 * j + 2 by omega, ← hsk1]
        field_simp [h1g.ne', hgj_ne]
      · simp only [show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte]
        have heq : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
        rw [heq] at hk1 hsk1 ⊢; rw [sokalWalradAlphaCoeff_two_mul] at hsk1; rw [← hk1]; linarith

private lemma canonG_bounds {ξ : ℝ} (hξ : 0 < ξ) {α : ℕ → ℝ} (hα_nn : ∀ k, 0 ≤ α k)
    (hα_std : IsStandardSFrac α) {g0 : ℝ} (hg0_mem : g0 ∈ admissibleG0Set ξ α) :
    (∀ n, 0 ≤ canonG ξ α g0 n) ∧ (∀ j, canonG ξ α g0 (2 * j) ≤ α (2 * j) / ξ) := by
  classical
  obtain ⟨_, g, hg0, hg, ht⟩ := (mem_admissibleG0Set_iff_toStandardSFrac hα_std).mp hg0_mem
  refine ⟨fun n ↦ ?_, fun j ↦ ?_⟩
  · by_cases h : ∃ i < n, α i = 0
    · rw [canonG_of_exists_zero h]
    · push Not at h; rw [← canonG_eq_of_witness hg0 hg ht n h]; exact hg n
  · by_cases h : ∃ i < 2 * j, α i = 0
    · rw [canonG_of_exists_zero h]; exact div_nonneg (hα_nn _) hξ.le
    · push Not at h
      have hs_eq := witness_alpha_eq ht (even_alpha_ne_zero hξ hg ht h)
      rw [sokalWalradAlphaCoeff_two_mul] at hs_eq
      rw [← canonG_eq_of_witness hg0 hg ht (2 * j) h]
      exact (le_div_iff₀ hξ).mpr (by linarith [hg (2 * j + 1)])

private lemma canonG_mono_anti {ξ : ℝ} (hξ : 0 < ξ) {α : ℕ → ℝ} (hα_std : IsStandardSFrac α)
    {x y : ℝ} (hx : x ∈ admissibleG0Set ξ α) (hy : y ∈ admissibleG0Set ξ α) (hxy : x ≤ y) :
    (∀ k, canonG ξ α x (2 * k) ≤ canonG ξ α y (2 * k)) ∧
      (∀ k, canonG ξ α y (2 * k + 1) ≤ canonG ξ α x (2 * k + 1)) := by
  classical
  obtain ⟨_, gy, hy0, hgy, hty⟩ := (mem_admissibleG0Set_iff_toStandardSFrac hα_std).mp hy
  obtain ⟨gx, hx0, hle_even, hge_odd, hgx, hα_eq⟩ :=
    exists_sokalWalradG_of_mem_Icc hξ.le hgy (mem_admissibleG0Set_iff.mp hx).1 (hy0.symm ▸ hxy)
  have htx : toStandardSFrac (sokalWalradAlphaCoeff ξ gx) = α := by
    rwa [show sokalWalradAlphaCoeff ξ gx = sokalWalradAlphaCoeff ξ gy from funext hα_eq]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · by_cases h : ∃ i < 2 * k, α i = 0
    · rw [canonG_of_exists_zero h, canonG_of_exists_zero h]
    · push Not at h
      rw [← canonG_eq_of_witness hx0 hgx htx _ h, ← canonG_eq_of_witness hy0 hgy hty _ h]
      exact (hle_even k).2
  · by_cases h : ∃ i < 2 * k + 1, α i = 0
    · rw [canonG_of_exists_zero h, canonG_of_exists_zero h]
    · push Not at h
      rw [← canonG_eq_of_witness hy0 hgy hty _ h, ← canonG_eq_of_witness hx0 hgx htx _ h]
      exact hge_odd k

private lemma exists_sSup_mem_admissibleG0Set {ξ : ℝ} (hξ : 0 < ξ) {a α : ℕ → ℝ}
    (ha0 : a 0 ≠ 0) (ha : IsXiStieltjesMomentSeq ξ a) (hα_nn : ∀ k, 0 ≤ α k)
    (hα_std : IsStandardSFrac α) (hmk : mk a = C (a 0) * sFraction α) :
    sSup (admissibleG0Set ξ α) ∈ admissibleG0Set ξ α := by
  classical
  have h0_mem : 0 ∈ admissibleG0Set ξ α := zero_mem_admissibleG0Set hξ ha0 ha hα_std hmk
  let g0max : ℝ := sSup (admissibleG0Set ξ α)
  have hg0max_nn : 0 ≤ g0max := le_csSup (bddAbove_admissibleG0Set hξ α) h0_mem
  rcases eq_or_lt_of_le hg0max_nn with hzero | hpos
  · change g0max ∈ admissibleG0Set ξ α; rw [← hzero]; exact h0_mem
  · let x : ℕ → ℝ := fun t ↦ g0max * (1 - ((t : ℝ) + 2)⁻¹)
    have hx_mem : ∀ t, x t ∈ admissibleG0Set ξ α := fun t ↦ by
      have ht_pos : (0 : ℝ) < ((t : ℝ) + 2)⁻¹ := by positivity
      have ht_lt : ((t : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      obtain ⟨y, hy_mem, hxy⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (by nlinarith : x t < g0max)
      exact mem_admissibleG0Set_of_le hξ.le hy_mem (mul_nonneg hpos.le (by linarith)) hxy.le
    have hx_mono : Monotone x := fun t₁ t₂ ht ↦ mul_le_mul_of_nonneg_left
      (sub_le_sub_left (inv_anti₀ (by positivity : (0 : ℝ) < (t₁ : ℝ) + 2)
        (by exact_mod_cast (by omega : t₁ + 2 ≤ t₂ + 2))) 1) hpos.le
    have hx_tend : Tendsto x atTop (𝓝 g0max) := by
      have hinv := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa [x] using (tendsto_const_nhds (x := g0max)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
    let gStar : ℕ → ℝ := fun n ↦
      if n % 2 = 0 then ⨆ t : ℕ, canonG ξ α (x t) n else ⨅ t : ℕ, canonG ξ α (x t) n
    have hgStar_tend : ∀ n : ℕ, Tendsto (fun t ↦ canonG ξ α (x t) n) atTop (𝓝 (gStar n)) := by
      intro n; rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul]; simp only [gStar, show (2 * k) % 2 = 0 by omega, ↓reduceIte]
        exact tendsto_atTop_ciSup
          (fun t₁ t₂ ht ↦ (canonG_mono_anti hξ hα_std (hx_mem t₁) (hx_mem t₂) (hx_mono ht)).1 k)
          ⟨α (2 * k) / ξ, by
            rintro _ ⟨t, rfl⟩; exact (canonG_bounds hξ hα_nn hα_std (hx_mem t)).2 k⟩
      · simp only [gStar, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte]
        exact tendsto_atTop_ciInf
          (fun t₁ t₂ ht ↦ (canonG_mono_anti hξ hα_std (hx_mem t₁) (hx_mem t₂) (hx_mono ht)).2 k)
          ⟨0, by rintro _ ⟨t, rfl⟩; exact (canonG_bounds hξ hα_nn hα_std (hx_mem t)).1 _⟩
    have hgStar0 : gStar 0 = g0max := tendsto_nhds_unique (hgStar_tend 0) hx_tend
    have hgStar_nn : ∀ n, 0 ≤ gStar n := fun n ↦ ge_of_tendsto (hgStar_tend n)
      (Eventually.of_forall fun t ↦ (canonG_bounds hξ hα_nn hα_std (hx_mem t)).1 n)
    have hs_eq : ∀ k : ℕ, (∀ i < k, α i ≠ 0) → sokalWalradAlphaCoeff ξ gStar k = α k := by
      intro k hne; rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [← two_mul] at hne ⊢
        obtain ⟨_, g0w, _, hg0w, ht0⟩ :=
          (mem_admissibleG0Set_iff_toStandardSFrac hα_std).mp h0_mem
        have hj_ne : α (2 * j) ≠ 0 := even_alpha_ne_zero hξ hg0w ht0 hne
        have hne_le : ∀ i < 2 * j + 1, α i ≠ 0 := fun i hi ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl <;> [exact hne i hlt; exact hj_ne]
        have hstep : ∀ t : ℕ, ξ * (1 + canonG ξ α (x t) (2 * j)) +
            canonG ξ α (x t) (2 * j + 1) = α (2 * j) := fun t ↦ by
          obtain ⟨_, gt, hgt0, hgt, htt⟩ :=
            (mem_admissibleG0Set_iff_toStandardSFrac hα_std).mp (hx_mem t)
          rw [← canonG_eq_of_witness hgt0 hgt htt (2 * j) hne,
            ← canonG_eq_of_witness hgt0 hgt htt (2 * j + 1) hne_le]
          simpa only [sokalWalradAlphaCoeff_two_mul] using witness_alpha_eq htt hj_ne
        rw [sokalWalradAlphaCoeff_two_mul]
        exact tendsto_nhds_unique (((tendsto_const_nhds (x := ξ)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).add (hgStar_tend (2 * j)))).add
          (hgStar_tend (2 * j + 1))) (by simp [hstep])
      · by_cases hjz : α (2 * j + 1) = 0
        · have hg2_zero : gStar (2 * j + 2) = 0 := tendsto_nhds_unique
            ((show (fun t ↦ canonG ξ α (x t) (2 * j + 2)) = fun _ ↦ 0 from funext fun _ ↦
              canonG_of_exists_zero ⟨2 * j + 1, by omega, hjz⟩) ▸ hgStar_tend (2 * j + 2))
            tendsto_const_nhds
          rw [sokalWalradAlphaCoeff_two_mul_add_one, hg2_zero, mul_zero, zero_div, hjz]
        · have hne_le : ∀ i < 2 * j + 2, α i ≠ 0 := fun i hi ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl <;> [exact hne i hlt; exact hjz]
          have hstep : ∀ t : ℕ, canonG ξ α (x t) (2 * j + 1) * canonG ξ α (x t) (2 * j + 2) =
              α (2 * j + 1) * (1 + canonG ξ α (x t) (2 * j)) := fun t ↦ by
            obtain ⟨_, gt, hgt0, hgt, htt⟩ :=
              (mem_admissibleG0Set_iff_toStandardSFrac hα_std).mp (hx_mem t)
            rw [← canonG_eq_of_witness hgt0 hgt htt (2 * j) fun i hi ↦ hne i (by omega),
              ← canonG_eq_of_witness hgt0 hgt htt (2 * j + 1) hne,
              ← canonG_eq_of_witness hgt0 hgt htt (2 * j + 2) hne_le]
            have hsj := witness_alpha_eq htt hjz
            rw [sokalWalradAlphaCoeff_two_mul_add_one] at hsj
            rw [← hsj]; field_simp [(by linarith [hgt (2 * j)] : 1 + gt (2 * j) ≠ 0)]
          have hprod := tendsto_nhds_unique
            ((hgStar_tend (2 * j + 1)).mul (hgStar_tend (2 * j + 2)))
            (by simp_rw [hstep]
                exact tendsto_const_nhds.mul (tendsto_const_nhds.add (hgStar_tend (2 * j))))
          rw [sokalWalradAlphaCoeff_two_mul_add_one, hprod]
          field_simp [(by linarith [hgStar_nn (2 * j)] : 1 + gStar (2 * j) ≠ 0)]
    have ht_star : toStandardSFrac (sokalWalradAlphaCoeff ξ gStar) = α := by
      funext k; by_cases h : ∃ i ≤ k, α i = 0
      · let m : ℕ := Nat.find h; have hm_spec := Nat.find_spec h
        have hsm : sokalWalradAlphaCoeff ξ gStar m = 0 := (hs_eq m fun i hi hai ↦
          Nat.find_min h hi ⟨hi.le.trans hm_spec.1, hai⟩).trans hm_spec.2
        rw [toStandardSFrac_eq_zero_of_le hm_spec.1 hsm,
          (isStandardSFrac_iff.mp hα_std hm_spec.1 hm_spec.2).symm]
      · push Not at h
        refine (toStandardSFrac_eq_self_of_ne_zero fun j hj hjz ↦
          h j hj ((hs_eq j fun i hi ↦ h i (by omega)).symm.trans hjz)).trans
            (hs_eq k fun i hi ↦ h i (by omega))
    exact (mem_admissibleG0Set_iff_toStandardSFrac hα_std).mpr
      ⟨hg0max_nn, gStar, hgStar0, hgStar_nn, ht_star⟩

/-- **Remark 2 (`main.tex:1061-1067`)**: under `ξ > 0`, `a 0 ≠ 0`, and standard nonnegative
S-fraction representation `α`, `admissibleG0Set ξ α = Set.Icc 0 (sSup (admissibleG0Set ξ α))`. -/
theorem admissibleG0Set_eq_Icc {ξ : ℝ} (hξ : 0 < ξ) {a α : ℕ → ℝ} (ha0 : a 0 ≠ 0)
    (ha : IsXiStieltjesMomentSeq ξ a) (hα_nn : ∀ k, 0 ≤ α k)
    (hα_std : PowerSeries.IsStandardSFrac α)
    (hmk : PowerSeries.mk a = PowerSeries.C (a 0) * PowerSeries.sFraction α) :
    admissibleG0Set ξ α = Set.Icc 0 (sSup (admissibleG0Set ξ α)) := by
  have hmax := exists_sSup_mem_admissibleG0Set hξ ha0 ha hα_nn hα_std hmk
  exact Set.Subset.antisymm
    (fun x hx ↦ ⟨(mem_admissibleG0Set_iff.mp hx).1, le_csSup (bddAbove_admissibleG0Set hξ α) hx⟩)
    (fun _ hx ↦ mem_admissibleG0Set_of_le hξ.le hmax hx.1 hx.2)

/-- **Remark 2 (`main.tex:1068-1072`)**: choosing arbitrary `g : ℕ → [0, ∞)` produces a
`ξ`-Stieltjes moment sequence with `g₀^max ≥ g 0`. -/
theorem exists_sSup_admissibleG0Set_ge_arbitrary {ξ : ℝ} (hξ : 0 < ξ) (g : ℕ → ℝ)
    (hg : ∀ k, 0 ≤ g k) :
    let α : ℕ → ℝ := PowerSeries.toStandardSFrac (sokalWalradAlphaCoeff ξ g)
    let a : ℕ → ℝ := fun n ↦ PowerSeries.coeff n (PowerSeries.sFraction α)
    IsXiStieltjesMomentSeq ξ a ∧ PowerSeries.IsStandardSFrac α ∧
      PowerSeries.mk a = PowerSeries.C (a 0) * PowerSeries.sFraction α ∧
      g 0 ∈ admissibleG0Set ξ α ∧ g 0 ≤ sSup (admissibleG0Set ξ α) := by
  intro α a
  have hmk_s : mk a = sFraction α := by ext n; simp [a]
  have ha0 : a 0 = 1 := by
    dsimp only [a]; rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_sFraction]
  have hmk : mk a = C (a 0) * sFraction α := by rw [ha0, map_one, one_mul, hmk_s]
  have ha : IsXiStieltjesMomentSeq ξ a := (main_theorem_a_iff_c hξ.le).mpr
    ⟨1, g, zero_le_one, hg, by rw [map_one, one_mul, hmk_s, sFraction_toStandardSFrac]⟩
  have hg0_mem : g 0 ∈ admissibleG0Set ξ α :=
    mem_admissibleG0Set_iff.mpr ⟨hg 0, g, rfl, hg, (sFraction_toStandardSFrac _).symm⟩
  exact ⟨ha, isStandardSFrac_toStandardSFrac _, hmk, hg0_mem,
    le_csSup (bddAbove_admissibleG0Set hξ α) hg0_mem⟩

/-! ### 2. Explicit two-point example with `g₀^max = 0` and statement-discrepancy witnesses -/

/-- Explicit two-point `1`-Stieltjes moment sequence `a_n = (1 + 2^n) / 2`. -/
@[nolint defsWithUnderscore]
noncomputable def twoPointSeq (n : ℕ) : ℝ := (1 + (2 : ℝ) ^ n) / 2

/-- Definitional unfolding of `twoPointSeq`. -/
theorem twoPointSeq_def : twoPointSeq = fun n ↦ (1 + (2 : ℝ) ^ n) / 2 := by rfl

/-- Pointwise evaluation of `twoPointSeq`. -/
@[simp, grind =] theorem twoPointSeq_apply (n : ℕ) :
    twoPointSeq n = (1 + (2 : ℝ) ^ n) / 2 := by rfl

/-- Rescaled two-point sequence `ξ^n * (1 + 2^n) / 2`. -/
@[nolint defsWithUnderscore]
noncomputable def twoPointScaledSeq (ξ : ℝ) (n : ℕ) : ℝ := ξ ^ n * twoPointSeq n

/-- Definitional unfolding of `twoPointScaledSeq`. -/
theorem twoPointScaledSeq_def (ξ : ℝ) :
    twoPointScaledSeq ξ = fun n ↦ ξ ^ n * twoPointSeq n := by rfl

/-- Pointwise evaluation of `twoPointScaledSeq`. -/
@[simp, grind =] theorem twoPointScaledSeq_apply (ξ : ℝ) (n : ℕ) :
    twoPointScaledSeq ξ n = ξ ^ n * twoPointSeq n := by rfl

/-- Standard S-fraction coefficients `[3/2, 1/6, 4/3, 0, 0, ...]` of `twoPointSeq`. -/
@[nolint defsWithUnderscore]
noncomputable def twoPointAlpha : ℕ → ℝ
  | 0 => 3 / 2 | 1 => 1 / 6 | 2 => 4 / 3 | _ => 0

/-- Definitional unfolding of `twoPointAlpha`. -/
theorem twoPointAlpha_def : twoPointAlpha = fun k ↦ match k with
    | 0 => 3 / 2 | 1 => 1 / 6 | 2 => 4 / 3 | _ => 0 := by
  funext k; rcases k with _ | _ | _ | k <;> rfl

/-- Value of `twoPointAlpha` at index `0`. -/
@[simp, grind =] theorem twoPointAlpha_zero : twoPointAlpha 0 = 3 / 2 := by rfl

/-- Value of `twoPointAlpha` at index `1`. -/
@[simp, grind =] theorem twoPointAlpha_one : twoPointAlpha 1 = 1 / 6 := by rfl

/-- Value of `twoPointAlpha` at index `2`. -/
@[simp, grind =] theorem twoPointAlpha_two : twoPointAlpha 2 = 4 / 3 := by rfl

/-- Tail vanishing of `twoPointAlpha` at indices `k + 3`. -/
@[simp, grind =] theorem twoPointAlpha_add_three (k : ℕ) : twoPointAlpha (k + 3) = 0 := by rfl

/-- Rescaled standard S-fraction coefficients `ξ * twoPointAlpha k`. -/
@[nolint defsWithUnderscore]
noncomputable def twoPointScaledAlpha (ξ : ℝ) (k : ℕ) : ℝ := ξ * twoPointAlpha k

/-- Definitional unfolding of `twoPointScaledAlpha`. -/
theorem twoPointScaledAlpha_def (ξ : ℝ) :
    twoPointScaledAlpha ξ = fun k ↦ ξ * twoPointAlpha k := by rfl

/-- Pointwise evaluation of `twoPointScaledAlpha`. -/
@[simp, grind =] theorem twoPointScaledAlpha_apply (ξ : ℝ) (k : ℕ) :
    twoPointScaledAlpha ξ k = ξ * twoPointAlpha k := by rfl

/-- `twoPointSeq` is a `1`-Stieltjes moment sequence, represented by `(δ₁ + δ₂) / 2`. -/
theorem isXiStieltjesMomentSeq_twoPointSeq : IsXiStieltjesMomentSeq 1 twoPointSeq := by
  have hrep := ((RepresentsXiStieltjesMoment.dirac (le_rfl : (1 : ℝ) ≤ 1)).add
    (RepresentsXiStieltjesMoment.dirac (by norm_num : (1 : ℝ) ≤ 2))).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hseq : (fun m : ℕ ↦ (1 / 2 : ℝ) * (((fun m : ℕ ↦ (1 : ℝ) ^ m) +
      fun m : ℕ ↦ (2 : ℝ) ^ m) m)) = twoPointSeq := by funext m; simp [twoPointSeq_apply]; ring
  rw [hseq] at hrep; exact isXiStieltjesMomentSeq_iff.mpr ⟨_, hrep⟩

/-- `twoPointScaledSeq ξ` is a `ξ`-Stieltjes moment sequence for `ξ ≥ 0`. -/
theorem isXiStieltjesMomentSeq_twoPointScaledSeq {ξ : ℝ} (hξ : 0 ≤ ξ) :
    IsXiStieltjesMomentSeq ξ (twoPointScaledSeq ξ) := by
  have hrep := ((RepresentsXiStieltjesMoment.dirac (le_rfl : ξ ≤ ξ)).add
    (RepresentsXiStieltjesMoment.dirac (by linarith : ξ ≤ 2 * ξ))).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hseq : (fun m : ℕ ↦ (1 / 2 : ℝ) * (((fun m : ℕ ↦ ξ ^ m) +
      fun m : ℕ ↦ (2 * ξ) ^ m) m)) = twoPointScaledSeq ξ := by
    funext m; dsimp [Pi.add_apply]
    simp only [twoPointScaledSeq_apply, twoPointSeq_apply, mul_pow]; ring
  rw [hseq] at hrep; exact isXiStieltjesMomentSeq_iff.mpr ⟨_, hrep⟩

/-- `twoPointAlpha` is a standard S-fraction coefficient sequence. -/
theorem isStandardSFrac_twoPointAlpha : PowerSeries.IsStandardSFrac twoPointAlpha := by
  rw [isStandardSFrac_iff_succ]; intro i hi
  rcases i with _ | _ | _ | i <;> [norm_num at hi; norm_num at hi; norm_num at hi;
    exact twoPointAlpha_add_three (i + 1)]

/-- `∑ twoPointSeq n X^n` equals `PowerSeries.sFraction twoPointAlpha`. -/
theorem mk_twoPointSeq_eq_sFraction :
    PowerSeries.mk twoPointSeq = PowerSeries.sFraction twoPointAlpha := by
  let Q1 : ℝ⟦X⟧ := 1 - C (3 / 2 : ℝ) * X
  let Q2 : ℝ⟦X⟧ := 1 - C (4 / 3 : ℝ) * X
  let D : ℝ⟦X⟧ := (1 - X) * (1 - C (2 : ℝ) * X)
  have hQ1u : IsUnit Q1 := isUnit_iff_constantCoeff.mpr (by simp [Q1])
  have hQ2u : IsUnit Q2 := isUnit_iff_constantCoeff.mpr (by simp [Q2])
  have hgeom : ∀ r : ℝ, mk (fun n : ℕ ↦ r ^ n) * (1 - C r * X) = 1 := fun r ↦ by
    ext n; cases n with
    | zero => simp
    | succ n =>
      rw [mul_sub, mul_one, map_sub, coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
        show mk (fun n : ℕ ↦ r ^ n) * (C r * X) = X * (C r * mk (fun n : ℕ ↦ r ^ n)) by ring,
        coeff_succ_X_mul, coeff_C_mul, coeff_mk, coeff_mk, pow_succ', sub_self]
  have hD_mul : mk twoPointSeq * D = Q1 := by
    have hsplit : mk twoPointSeq =
        C (1 / 2 : ℝ) * (mk (fun n : ℕ ↦ (1 : ℝ) ^ n) + mk (fun n : ℕ ↦ (2 : ℝ) ^ n)) := by
      ext n; simp [coeff_C_mul, twoPointSeq_apply]; ring
    have h1 := hgeom 1; rw [map_one, one_mul] at h1
    have hsum : (mk (fun n : ℕ ↦ (1 : ℝ) ^ n) + mk (fun n : ℕ ↦ (2 : ℝ) ^ n)) * D =
        (1 - C (2 : ℝ) * X) + (1 - X) := by
      dsimp only [D]
      rw [add_mul, ← mul_assoc, h1, one_mul, mul_comm (1 - X), ← mul_assoc, hgeom 2, one_mul]
    rw [hsplit, mul_assoc, hsum, show C (1 / 2 : ℝ) * ((1 - C (2 : ℝ) * X) + (1 - X)) =
      C ((1 / 2 : ℝ) * (1 + 1)) - C ((1 / 2 : ℝ) * (2 + 1)) * X by
        simp only [map_add, map_mul, map_one]; ring]
    norm_num; rfl
  have hQ_rel1 : Q1 - C (3 / 2 : ℝ) * X * Q2 = D := by
    dsimp only [Q1, Q2, D]
    rw [show 1 - C (3 / 2 : ℝ) * X - C (3 / 2 : ℝ) * X * (1 - C (4 / 3 : ℝ) * X) =
      1 - C ((3 / 2 : ℝ) + 3 / 2) * X + C ((3 / 2 : ℝ) * (4 / 3)) * X ^ 2 by
        simp only [map_add, map_mul]; ring,
      show (3 / 2 : ℝ) + 3 / 2 = 1 + 2 by norm_num,
      show (3 / 2 : ℝ) * (4 / 3) = 2 by norm_num, map_add, map_one]; ring
  have hQ_rel2 : Q2 - C (1 / 6 : ℝ) * X = Q1 := by
    have hC : C (4 / 3 : ℝ) + C (1 / 6 : ℝ) = C (3 / 2 : ℝ) := by rw [← map_add]; norm_num
    dsimp only [Q1, Q2]; rw [← hC]; ring
  let T : ℕ → ℝ⟦X⟧
    | 0 => mk twoPointSeq | 1 => Q2 * Ring.inverse Q1 | 2 => Ring.inverse Q2 | _ + 3 => 1
  refine eq_sFraction_of_shift (g := T) fun k ↦ ?_
  rcases k with _ | _ | _ | k
  · change mk twoPointSeq * (1 - C (3 / 2 : ℝ) * X * (Q2 * Ring.inverse Q1)) = 1
    have hfac : (1 - C (3 / 2 : ℝ) * X * (Q2 * Ring.inverse Q1)) * Q1 = D := by
      rw [show (1 - C (3 / 2 : ℝ) * X * (Q2 * Ring.inverse Q1)) * Q1 =
        Q1 - C (3 / 2 : ℝ) * X * Q2 * (Ring.inverse Q1 * Q1) by ring,
        Ring.inverse_mul_cancel _ hQ1u, mul_one, hQ_rel1]
    exact hQ1u.mul_left_inj.mp (by rw [mul_assoc, hfac, hD_mul, one_mul])
  · change (Q2 * Ring.inverse Q1) * (1 - C (1 / 6 : ℝ) * X * Ring.inverse Q2) = 1
    have hfac : (1 - C (1 / 6 : ℝ) * X * Ring.inverse Q2) * Q2 = Q1 := by
      rw [show (1 - C (1 / 6 : ℝ) * X * Ring.inverse Q2) * Q2 =
        Q2 - C (1 / 6 : ℝ) * X * (Ring.inverse Q2 * Q2) by ring,
        Ring.inverse_mul_cancel _ hQ2u, mul_one, hQ_rel2]
    exact hQ2u.mul_left_inj.mp (by
      rw [mul_assoc, hfac, one_mul, mul_assoc, Ring.inverse_mul_cancel _ hQ1u, mul_one])
  · change Ring.inverse Q2 * (1 - C (4 / 3 : ℝ) * X * 1) = 1
    rw [mul_one]; exact Ring.inverse_mul_cancel _ hQ2u
  · change (1 : ℝ⟦X⟧) * (1 - C (twoPointAlpha (k + 3)) * X * 1) = 1
    simp [twoPointAlpha_add_three]

/-- `∑ twoPointScaledSeq ξ n X^n` equals `PowerSeries.sFraction (twoPointScaledAlpha ξ)`. -/
theorem mk_twoPointScaledSeq_eq_sFraction (ξ : ℝ) :
    PowerSeries.mk (twoPointScaledSeq ξ) = PowerSeries.sFraction (twoPointScaledAlpha ξ) := by
  rw [twoPointScaledAlpha_def, sFraction_const_mul, ← mk_twoPointSeq_eq_sFraction]
  ext n; rw [coeff_mk, coeff_rescale, coeff_mk, twoPointScaledSeq_apply, mul_comm]

/-- Explicit formulas for `g 1`, `g 2`, `g 3` in the two-point example (`main.tex:1091-1095`),
together with nonnegativity forcing `g 0 = 0`. -/
theorem twoPointSeq_g_formulas {g : ℕ → ℝ} {g0 : ℝ} (hg0 : g 0 = g0)
    (h0 : sokalWalradAlphaCoeff 1 g 0 = 3 / 2)
    (h1 : sokalWalradAlphaCoeff 1 g 1 = 1 / 6)
    (h2 : sokalWalradAlphaCoeff 1 g 2 = 4 / 3) :
    g 1 = 1 / 2 - g0 ∧
      (g0 ≠ 1 / 2 → g 2 = (1 + g0) / (3 * (1 - 2 * g0)) ∧ g 3 = -g0 / (1 - 2 * g0)) ∧
      (0 ≤ g0 → 0 ≤ g 1 → 0 ≤ g 2 → 0 ≤ g 3 → g0 = 0) := by
  have h0' : sokalWalradAlphaCoeff 1 g (2 * 0) = 3 / 2 := h0
  have h1' : sokalWalradAlphaCoeff 1 g (2 * 0 + 1) = 1 / 6 := h1
  have h2' : sokalWalradAlphaCoeff 1 g (2 * 1) = 4 / 3 := h2
  rw [sokalWalradAlphaCoeff_two_mul, hg0] at h0'
  rw [sokalWalradAlphaCoeff_two_mul_add_one, hg0] at h1'
  rw [sokalWalradAlphaCoeff_two_mul] at h2'
  have hg1 : g 1 = 1 / 2 - g0 := by linarith
  have h1g0 : 1 + g0 ≠ 0 := fun hz ↦ by rw [hz, div_zero] at h1'; norm_num at h1'
  have hform : g0 ≠ 1 / 2 →
      g 2 = (1 + g0) / (3 * (1 - 2 * g0)) ∧ g 3 = -g0 / (1 - 2 * g0) := fun hne ↦ by
    have h12 : 1 - 2 * g0 ≠ 0 := fun hz ↦ hne (by linarith)
    have h312 : 3 * (1 - 2 * g0) ≠ 0 := mul_ne_zero (by norm_num) h12
    have hg2 : g 2 = (1 + g0) / (3 * (1 - 2 * g0)) := by
      rw [hg1] at h1'; have hm := congrArg (· * (1 + g0)) h1'
      rw [div_mul_cancel₀ _ h1g0] at hm; exact (eq_div_iff h312).mpr (by linarith)
    refine ⟨hg2, (eq_div_iff h12).mpr ?_⟩
    have h3 : ((1 + g0) / (3 * (1 - 2 * g0))) * (1 - 2 * g0) = (1 + g0) / 3 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ h12]
    rw [show g 3 = 1 / 3 - g 2 by linarith, hg2, sub_mul]; linarith
  refine ⟨hg1, hform, fun hg0_nn hg1_nn _ hg3_nn ↦ ?_⟩
  have hne : g0 ≠ 1 / 2 := fun _ ↦ by
    have hz : g 1 = 0 := by linarith [hg1]
    rw [hz, zero_mul, zero_div] at h1'; norm_num at h1'
  have hpos : 0 < 1 - 2 * g0 := lt_of_le_of_ne (by linarith) (fun hz ↦ hne (by linarith))
  have hmul : 0 ≤ (-g0 / (1 - 2 * g0)) * (1 - 2 * g0) :=
    mul_nonneg ((hform hne).2 ▸ hg3_nn) hpos.le
  rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith

/-- For `a_n = (1 + 2^n) / 2` (`ξ = 1`), `admissibleG0Set 1 twoPointAlpha = {0}`. -/
theorem admissibleG0Set_twoPointAlpha_eq_singleton_zero :
    admissibleG0Set 1 twoPointAlpha = {0} := by
  refine Set.Subset.antisymm (fun g0 hg0 ↦ ?_) ?_
  · obtain ⟨hg0_nn, g, h0, hg, ht⟩ :=
      (mem_admissibleG0Set_iff_toStandardSFrac isStandardSFrac_twoPointAlpha).mp hg0
    exact (twoPointSeq_g_formulas h0
      (witness_alpha_eq ht (by norm_num : twoPointAlpha 0 ≠ 0))
      (witness_alpha_eq ht (by norm_num : twoPointAlpha 1 ≠ 0))
      (witness_alpha_eq ht (by norm_num : twoPointAlpha 2 ≠ 0))).2.2 hg0_nn (hg 1) (hg 2) (hg 3)
  · simp only [Set.singleton_subset_iff]
    refine zero_mem_admissibleG0Set zero_lt_one (by norm_num [twoPointSeq_apply])
      isXiStieltjesMomentSeq_twoPointSeq isStandardSFrac_twoPointAlpha ?_
    rw [show twoPointSeq 0 = 1 by norm_num [twoPointSeq_apply], map_one, one_mul]
    exact mk_twoPointSeq_eq_sFraction

/-- For the two-point sequence (`ξ = 1`), `sSup (admissibleG0Set 1 twoPointAlpha) = 0`. -/
theorem sSup_admissibleG0Set_twoPointAlpha : sSup (admissibleG0Set 1 twoPointAlpha) = 0 := by
  rw [admissibleG0Set_twoPointAlpha_eq_singleton_zero, csSup_singleton]

private lemma sokalWalradAlphaCoeff_rescale_odd {ξ : ℝ} (hξ : ξ ≠ 0) (g : ℕ → ℝ) :
    sokalWalradAlphaCoeff ξ g =
      fun k ↦ ξ * sokalWalradAlphaCoeff 1 (fun j ↦ if j % 2 = 0 then g j else g j / ξ) k := by
  funext k; rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, sokalWalradAlphaCoeff_two_mul, sokalWalradAlphaCoeff_two_mul]
    simp only [show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte]
    field_simp [hξ]
  · rw [sokalWalradAlphaCoeff_two_mul_add_one, sokalWalradAlphaCoeff_two_mul_add_one]
    simp only [show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 ≠ 0 by omega,
      show (2 * m + 2) % 2 = 0 by omega, ↓reduceIte]; field_simp [hξ]

private lemma rescale_injective {ξ : ℝ} (hξ : ξ ≠ 0) :
    Function.Injective (rescale ξ : ℝ⟦X⟧ →+* ℝ⟦X⟧) := fun _ _ h ↦ by
  ext n; have hn := congrArg (coeff n) h
  rw [coeff_rescale, coeff_rescale] at hn; exact mul_left_cancel₀ (pow_ne_zero n hξ) hn

/-- For any `ξ > 0`, `admissibleG0Set ξ (twoPointScaledAlpha ξ) = {0}`. -/
theorem admissibleG0Set_twoPointScaledAlpha_eq_singleton_zero {ξ : ℝ} (hξ : 0 < ξ) :
    admissibleG0Set ξ (twoPointScaledAlpha ξ) = {0} := by
  rw [← admissibleG0Set_twoPointAlpha_eq_singleton_zero]
  ext g0; simp only [mem_admissibleG0Set_iff, twoPointScaledAlpha_def]; refine ⟨?_, ?_⟩
  · rintro ⟨hg0, g, h0, hg, hs⟩
    refine ⟨hg0, fun j ↦ if j % 2 = 0 then g j else g j / ξ, by simp [h0], fun j ↦ ?_, ?_⟩
    · dsimp only; split_ifs <;> [exact hg j; exact div_nonneg (hg j) hξ.le]
    · rw [sokalWalradAlphaCoeff_rescale_odd hξ.ne',
        sFraction_const_mul, sFraction_const_mul] at hs
      exact rescale_injective hξ.ne' hs
  · rintro ⟨hg0, g, h0, hg, hs⟩
    let g' : ℕ → ℝ := fun j ↦ if j % 2 = 0 then g j else ξ * g j
    refine ⟨hg0, g', by simp [g', h0], fun j ↦ ?_, ?_⟩
    · dsimp only [g']; split_ifs <;> [exact hg j; exact mul_nonneg hξ.le (hg j)]
    · have hsc : (fun j ↦ if j % 2 = 0 then g' j else g' j / ξ) = g := by
        funext j; dsimp only [g']; split_ifs <;> [rfl; field_simp [hξ.ne']]
      rw [sokalWalradAlphaCoeff_rescale_odd hξ.ne', hsc,
        sFraction_const_mul, sFraction_const_mul, hs]

/-- For any `ξ > 0`, `sSup (admissibleG0Set ξ (twoPointScaledAlpha ξ)) = 0`. -/
theorem sSup_admissibleG0Set_twoPointScaledAlpha {ξ : ℝ} (hξ : 0 < ξ) :
    sSup (admissibleG0Set ξ (twoPointScaledAlpha ξ)) = 0 := by
  rw [admissibleG0Set_twoPointScaledAlpha_eq_singleton_zero hξ, csSup_singleton]

/-- **Terminating S-fraction discrepancy witness (`main.tex:1057-1060`)**: pointwise coefficient
matching `literalAdmissibleG0Set 1 twoPointAlpha` is empty. -/
theorem literalAdmissibleG0Set_twoPointAlpha_eq_empty :
    literalAdmissibleG0Set 1 twoPointAlpha = ∅ := by
  ext g0; simp only [mem_literalAdmissibleG0Set_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, g, _, hg, hα⟩
  have h4 : twoPointAlpha (1 + 3) = sokalWalradAlphaCoeff 1 g (2 * 2) := hα 4
  rw [twoPointAlpha_add_three, sokalWalradAlphaCoeff_two_mul] at h4; linarith [hg 4, hg 5]

/-- Consequently `0 ∉ literalAdmissibleG0Set 1 twoPointAlpha`. -/
theorem zero_not_mem_literalAdmissibleG0Set_twoPointAlpha :
    0 ∉ literalAdmissibleG0Set 1 twoPointAlpha := by
  rw [literalAdmissibleG0Set_twoPointAlpha_eq_empty]; simp

/-- **Uncancelled denominator factor witness (`main.tex:1094`, eq. `(22c)`)**: at `g0 = 1/4`,
the source formula `g3_paper = -g0 / (3(1 - 2 g0))` fails `1 * (1 + g2) + g3 = 4/3`
(`5/3 ≠ 4/3`), whereas the sharp formula `g3_sharp = -g0 / (1 - 2 g0)` holds. -/
theorem twoPointSeq_g3_paper_formula_ne :
    let g0 : ℝ := 1 / 4
    let g2 : ℝ := (1 + g0) / (3 * (1 - 2 * g0))
    let g3_paper : ℝ := -g0 / (3 * (1 - 2 * g0))
    let g3_sharp : ℝ := -g0 / (1 - 2 * g0)
    1 * (1 + g2) + g3_paper = 5 / 3 ∧ (5 / 3 : ℝ) ≠ 4 / 3 ∧
      1 * (1 + g2) + g3_sharp = 4 / 3 := by
  norm_num

/-! ### 3. S-indeterminacy and maximal spectral gap (Remark 3) -/

/-- **Remark 3 (`main.tex:1182-1186`)**: any S-indeterminate Stieltjes moment sequence `a` is
H-indeterminate and is a `ξ`-Stieltjes moment sequence for some `ξ > 0`. -/
theorem exists_xiStieltjes_of_sIndeterminate {a : ℕ → ℝ} {ρ₁ ρ₂ : Measure ℝ}
    (hρ₁ : RepresentsStieltjesMoment ρ₁ a) (hρ₂ : RepresentsStieltjesMoment ρ₂ a)
    (hne : ρ₁ ≠ ρ₂) :
    (∃ μ₁ μ₂ : Measure ℝ, RepresentsHamburgerMoment μ₁ a ∧
      RepresentsHamburgerMoment μ₂ a ∧ μ₁ ≠ μ₂) ∧
      ∃ ξ : ℝ, 0 < ξ ∧ IsXiStieltjesMomentSeq ξ a := by
  refine ⟨⟨ρ₁, ρ₂, hρ₁.representsHamburgerMoment, hρ₂.representsHamburgerMoment, hne⟩, ?_⟩
  obtain ⟨ξ, μ, hξ, hμ, hIio⟩ := exists_pos_measure_Iio_eq_zero_of_ne hρ₁ hρ₂ hne
  exact ⟨ξ, hξ, isXiStieltjesMomentSeq_iff.mpr ⟨μ,
    (representsXiStieltjesMoment_iff_representsStieltjesMoment hξ.le).mpr ⟨hμ, hIio⟩⟩⟩

/-- **Remark 3 (`main.tex:1187-1217`)**: maximal spectral gap `ξ^* > 0` and unique extremal
representing measure `μ^*` supported on `[ξ^*, ∞)` for any S-indeterminate Stieltjes moment
sequence `a`. -/
theorem maximal_spectral_gap_of_sIndeterminate {a : ℕ → ℝ} {ρ₁ ρ₂ : Measure ℝ}
    (hρ₁ : RepresentsStieltjesMoment ρ₁ a) (hρ₂ : RepresentsStieltjesMoment ρ₂ a)
    (hne : ρ₁ ≠ ρ₂) :
    let Ξ : Set ℝ := {ξ : ℝ | ∃ μ : Measure ℝ, RepresentsStieltjesMoment μ a ∧ μ (Set.Iio ξ) = 0}
    let ξstar : ℝ := sSup Ξ
    0 < ξstar ∧ IsXiStieltjesMomentSeq ξstar a ∧
      ∃ μstar : Measure ℝ, RepresentsXiStieltjesMoment ξstar μstar a ∧
        μstar.support ⊆ Set.Ici ξstar ∧ sInf μstar.support = ξstar ∧
        (∀ μ : Measure ℝ, RepresentsXiStieltjesMoment ξstar μ a → μ = μstar) ∧
        (∀ μ : Measure ℝ, RepresentsStieltjesMoment μ a → sInf μ.support ≤ ξstar) ∧
        (∀ μ : Measure ℝ,
          RepresentsStieltjesMoment μ a → sInf μ.support = ξstar → μ = μstar) := by
  intro Ξ ξstar
  obtain ⟨hξ_pos, μstar, ⟨hμstar, hIio⟩, hinf_eq, huniq_Iio, hinf_le, huniq_inf⟩ :=
    existsUnique_maximal_gap_of_stieltjes_indeterminate hρ₁ hρ₂ hne
  have hrep : RepresentsXiStieltjesMoment ξstar μstar a :=
    (representsXiStieltjesMoment_iff_representsStieltjesMoment hξ_pos.le).mpr ⟨hμstar, hIio⟩
  refine ⟨hξ_pos, isXiStieltjesMomentSeq_iff.mpr ⟨μstar, hrep⟩, μstar, hrep,
    hrep.support_subset_Ici, hinf_eq, fun μ hμ ↦ ?_, hinf_le, huniq_inf⟩
  have h := (representsXiStieltjesMoment_iff_representsStieltjesMoment hξ_pos.le).mp hμ
  exact huniq_Iio μ h.1 h.2

/-- Stieltjes–Wigert base sequence `a_n = exp(-n/2) * exp(n^2/2) = (e^{-1})^{-n(n-1)/2}`
(`q = e^{-1}` in `main.tex:1222-1225`). -/
@[nolint defsWithUnderscore]
noncomputable def stieltjesWigertBaseSeq (n : ℕ) : ℝ :=
  Real.exp (-((n : ℝ) / 2)) * Real.exp ((n : ℝ) ^ 2 / 2)

/-- Definitional unfolding of `stieltjesWigertBaseSeq`. -/
theorem stieltjesWigertBaseSeq_def : stieltjesWigertBaseSeq =
    fun n : ℕ ↦ Real.exp (-((n : ℝ) / 2)) * Real.exp ((n : ℝ) ^ 2 / 2) := by rfl

/-- Pointwise evaluation of `stieltjesWigertBaseSeq`. -/
@[simp, grind =] theorem stieltjesWigertBaseSeq_apply (n : ℕ) :
    stieltjesWigertBaseSeq n = Real.exp (-((n : ℝ) / 2)) * Real.exp ((n : ℝ) ^ 2 / 2) := by rfl

/-- Identity `stieltjesWigertBaseSeq n = (exp (-1)) ^ (-((n * (n - 1) / 2) : ℤ))`. -/
theorem stieltjesWigertBaseSeq_eq_pow (n : ℕ) :
    stieltjesWigertBaseSeq n = (Real.exp (-1 : ℝ)) ^ (-(((n * (n - 1) / 2 : ℕ) : ℤ))) := by
  have hreal : ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n : ℝ) ^ 2 - (n : ℝ)) / 2 := by
    cases n with
    | zero => norm_num
    | succ m =>
      have hdvd : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
          [exact ⟨(2 * k + 1) * k, by ring⟩; exact ⟨(k + 1) * (2 * k + 1), by ring⟩]
      have hcast : 2 * (((m + 1) * m / 2 : ℕ) : ℝ) = (((m + 1) * m : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast ⊢
      linarith [show (((m : ℝ) + 1) ^ 2 - ((m : ℝ) + 1)) = ((m : ℝ) + 1) * (m : ℝ) by ring]
  rw [stieltjesWigertBaseSeq_apply, ← Real.exp_add, zpow_neg, zpow_natCast, Real.exp_neg,
    inv_pow, inv_inv, ← Real.exp_nat_mul, mul_one, hreal]; ring_nf

private lemma representsStieltjesMoment_logNormalMomentPerturbation {ε : ℝ} (hε : |ε| ≤ 1) :
    RepresentsStieltjesMoment (logNormalMomentPerturbation ε)
      (fun n : ℕ ↦ Real.exp ((n : ℝ) ^ 2 / 2)) :=
  ⟨by have := isProbabilityMeasure_logNormalMomentPerturbation hε; exact inferInstance, by
    rw [logNormalMomentPerturbation_eq_withDensity_logNormal]
    exact withDensity_absolutelyContinuous _ _
      (measure_mono_null Set.Iio_subset_Iic_self (logNormalMeasure_Iic_zero 0 1)),
    fun n ↦ ⟨integrable_pow_logNormalMomentPerturbation hε n,
      integral_pow_logNormalMomentPerturbation hε n⟩⟩

/-- `stieltjesWigertBaseSeq` (`q = e^{-1}`) is S-indeterminate. -/
theorem stieltjesWigertBaseSeq_sIndeterminate :
    ∃ ρ₁ ρ₂ : Measure ℝ,
      RepresentsStieltjesMoment ρ₁ stieltjesWigertBaseSeq ∧
      RepresentsStieltjesMoment ρ₂ stieltjesWigertBaseSeq ∧ ρ₁ ≠ ρ₂ := by
  let c : ℝ := Real.exp (-1 / 2)
  have hc_pos : 0 < c := Real.exp_pos _
  refine ⟨(logNormalMomentPerturbation 0).map (fun x ↦ c * x),
    (logNormalMomentPerturbation 1).map (fun x ↦ c * x), ?_, ?_, fun heq ↦ ?_⟩
  · convert (representsStieltjesMoment_logNormalMomentPerturbation
      (by norm_num : |(0 : ℝ)| ≤ 1)).map_const_mul hc_pos.le using 1
    funext m; simp only [stieltjesWigertBaseSeq_apply, c, ← Real.exp_nat_mul]; ring_nf
  · convert (representsStieltjesMoment_logNormalMomentPerturbation
      (by norm_num : |(1 : ℝ)| ≤ 1)).map_const_mul hc_pos.le using 1
    funext m; simp only [stieltjesWigertBaseSeq_apply, c, ← Real.exp_nat_mul]; ring_nf
  · have hback := congrArg (Measure.map (fun y : ℝ ↦ c⁻¹ * y)) heq
    rw [Measure.map_map (measurable_const_mul c⁻¹) (measurable_const_mul c),
      Measure.map_map (measurable_const_mul c⁻¹) (measurable_const_mul c),
      show ((fun y : ℝ ↦ c⁻¹ * y) ∘ fun x : ℝ ↦ c * x) = id by
        funext x; dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul],
      Measure.map_id, Measure.map_id] at hback
    exact zero_ne_one (injOn_logNormalMomentPerturbation
      (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) hback)

/-- Maximal positive spectral gap `ξ^* > 0` and unique extremal representing measure for
`stieltjesWigertBaseSeq` (`q = e^{-1}`, `main.tex:1222-1225`). -/
theorem exists_maximal_spectral_gap_stieltjesWigertBase :
    let Ξ : Set ℝ := {ξ : ℝ | ∃ μ : Measure ℝ,
      RepresentsStieltjesMoment μ stieltjesWigertBaseSeq ∧ μ (Set.Iio ξ) = 0}
    let ξstar : ℝ := sSup Ξ
    0 < ξstar ∧ IsXiStieltjesMomentSeq ξstar stieltjesWigertBaseSeq ∧
      ∃ μstar : Measure ℝ, RepresentsXiStieltjesMoment ξstar μstar stieltjesWigertBaseSeq ∧
        μstar.support ⊆ Set.Ici ξstar ∧ sInf μstar.support = ξstar ∧
        (∀ μ : Measure ℝ, RepresentsXiStieltjesMoment ξstar μ stieltjesWigertBaseSeq →
          μ = μstar) ∧
        (∀ μ : Measure ℝ, RepresentsStieltjesMoment μ stieltjesWigertBaseSeq →
          sInf μ.support ≤ ξstar) ∧
        (∀ μ : Measure ℝ, RepresentsStieltjesMoment μ stieltjesWigertBaseSeq →
          sInf μ.support = ξstar → μ = μstar) := by
  obtain ⟨ρ₁, ρ₂, hρ₁, hρ₂, hne⟩ := stieltjesWigertBaseSeq_sIndeterminate
  exact maximal_spectral_gap_of_sIndeterminate hρ₁ hρ₂ hne

/-- Stieltjes–Wigert sequence `a_n = q ^ (-n(n-1)/2)` for arbitrary `q ∈ (0, 1)`
(`main.tex:1222-1225`). -/
@[nolint defsWithUnderscore]
noncomputable def stieltjesWigertSeq (q : ℝ) (n : ℕ) : ℝ :=
  q ^ (-(((n * (n - 1) / 2 : ℕ) : ℤ)))

/-- Definitional unfolding of `stieltjesWigertSeq`. -/
theorem stieltjesWigertSeq_def (q : ℝ) :
    stieltjesWigertSeq q = fun n : ℕ ↦ q ^ (-(((n * (n - 1) / 2 : ℕ) : ℤ))) := by rfl

/-- Pointwise evaluation of `stieltjesWigertSeq`. -/
@[simp, grind =] theorem stieltjesWigertSeq_apply (q : ℝ) (n : ℕ) :
    stieltjesWigertSeq q n = q ^ (-(((n * (n - 1) / 2 : ℕ) : ℤ))) := by rfl

/-- Identification of `stieltjesWigertSeq (exp (-1))` with `stieltjesWigertBaseSeq`. -/
theorem stieltjesWigertSeq_exp_neg_one :
    stieltjesWigertSeq (Real.exp (-1 : ℝ)) = stieltjesWigertBaseSeq := by
  funext n
  exact (stieltjesWigertBaseSeq_eq_pow n).symm

private lemma integral_exp_mul_sin_div_gaussianReal (σ : ℝ) (hσ : σ ≠ 0) (n : ℕ) :
    ∫ y : ℝ, Real.exp ((n : ℝ) * σ * y) * Real.sin (2 * Real.pi * y / σ)
      ∂ProbabilityTheory.gaussianReal 0 1 = 0 := by
  let z : ℂ := ((n : ℝ) * σ : ℝ) + ((2 * Real.pi / σ : ℝ) : ℂ) * Complex.I
  have hzint : Integrable (fun y : ℝ ↦ Complex.exp (z * y))
      (ProbabilityTheory.gaussianReal 0 1) := by
    apply ProbabilityTheory.integrable_cexp_mul_of_re_mem_integrableExpSet
      measurable_id.aemeasurable
    simp [z]
  calc
    _ = ∫ y : ℝ, (Complex.exp (z * y)).im ∂ProbabilityTheory.gaussianReal 0 1 := by
      congr with y
      rw [Complex.exp_im]
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, Complex.add_im, Complex.ofReal_im, zero_add,
        Complex.mul_im, zero_mul, add_zero]
      congr 2
      ring
    _ = (∫ y : ℝ, Complex.exp (z * y) ∂ProbabilityTheory.gaussianReal 0 1).im :=
      integral_im hzint
    _ = (ProbabilityTheory.complexMGF id (ProbabilityTheory.gaussianReal 0 1) z).im := rfl
    _ = (Complex.exp (z * 0 + (1 : ℂ) * z ^ 2 / 2)).im := by
      convert congrArg Complex.im
        (ProbabilityTheory.complexMGF_id_gaussianReal (μ := 0) (v := 1) z) using 1
      norm_num
    _ = 0 := by
      rw [Complex.exp_im]
      have him : ((n : ℝ) * σ) * (2 * Real.pi / σ) = (2 * Real.pi : ℝ) * (n : ℝ) := by
        field_simp [hσ]
      have harg : z * 0 + (1 : ℂ) * z ^ 2 / 2 =
          ((((n : ℝ) * σ) ^ 2 - (2 * Real.pi / σ) ^ 2) / 2 : ℝ) +
            ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [z, pow_two]
        · have hzre : z.re = (n : ℝ) * σ := by simp [z]
          have hzim : z.im = 2 * Real.pi / σ := by simp [z]
          have hlhs : (z * 0 + (1 : ℂ) * z ^ 2 / 2).im = (n : ℝ) * σ * (2 * Real.pi / σ) := by
            rw [show z * 0 + (1 : ℂ) * z ^ 2 / 2 = z ^ 2 / 2 by ring,
              Complex.div_ofNat_im, pow_two, Complex.mul_im, hzre, hzim]
            ring
          rw [hlhs, him]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      rw [harg]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      have hsin : Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
        convert Real.sin_nat_mul_pi (2 * n) using 2
        push_cast; ring
      rw [hsin, mul_zero]

/-- For every `q ∈ (0, 1)`, Stieltjes's moment sequence `a_n = q ^ (-n(n-1)/2)`
(`main.tex:1222-1225`) is S-indeterminate. -/
theorem stieltjesWigertSeq_sIndeterminate {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ ρ₁ ρ₂ : Measure ℝ,
      RepresentsStieltjesMoment ρ₁ (stieltjesWigertSeq q) ∧
      RepresentsStieltjesMoment ρ₂ (stieltjesWigertSeq q) ∧ ρ₁ ≠ ρ₂ := by
  let v : ℝ := -Real.log q
  have hv : 0 < v := neg_pos.mpr (Real.log_neg hq0 hq1)
  let σ : ℝ := Real.sqrt v
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv.le
  let osc : ℝ → ℝ := fun y ↦ Real.sin (2 * Real.pi * y / σ)
  let φ : ℝ → ℝ := fun y ↦ Real.exp (σ * y - v / 2)
  have hosc_meas : Measurable osc := by fun_prop
  have hφ_meas : Measurable φ := by fun_prop
  have hosc_abs : ∀ y, |osc y| ≤ 1 := fun y ↦ Real.abs_sin_le_one _
  let μ : ℝ → Measure ℝ := fun ε ↦
    (ProbabilityTheory.gaussianReal 0 1).withDensity fun y ↦ ENNReal.ofReal (1 + ε * osc y)
  have hrep : ∀ ε : ℝ, |ε| ≤ 1 →
      RepresentsStieltjesMoment ((μ ε).map φ) (stieltjesWigertSeq q) := fun ε hε ↦ by
    have hw_abs : ∀ y, |ε * osc y| ≤ 1 := fun y ↦ by
      rw [abs_mul]
      exact (mul_le_mul hε (hosc_abs y) (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hw_nn : ∀ y, 0 ≤ 1 + ε * osc y := fun y ↦ by linarith [(abs_le.mp (hw_abs y)).1]
    have hw_le : ∀ y, 1 + ε * osc y ≤ 2 := fun y ↦ by linarith [(abs_le.mp (hw_abs y)).2]
    have hw_meas : Measurable (fun y : ℝ ↦ 1 + ε * osc y) := by fun_prop
    have hμ_fin : IsFiniteMeasure (μ ε) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc
        ∫⁻ y, ENNReal.ofReal (1 + ε * osc y) ∂ProbabilityTheory.gaussianReal 0 1
          ≤ ∫⁻ _, (2 : ENNReal) ∂ProbabilityTheory.gaussianReal 0 1 :=
            lintegral_mono fun y ↦ by simpa using ENNReal.ofReal_le_ofReal (hw_le y)
        _ = 2 := by simp
        _ < ⊤ := by simp⟩
    have hmap_fin : IsFiniteMeasure ((μ ε).map φ) := ⟨by
      rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ]
      exact measure_lt_top (μ ε) Set.univ⟩
    refine ⟨hmap_fin, ?_, fun m ↦ ?_⟩
    · rw [Measure.map_apply hφ_meas measurableSet_Iio]
      have hpre : φ ⁻¹' Set.Iio 0 = ∅ := by
        ext y; simp [φ, not_lt.mpr (Real.exp_pos _).le]
      rw [hpre, measure_empty]
    · have hexp_int : ∀ a : ℝ,
          Integrable (fun y : ℝ ↦ Real.exp (a * y)) (ProbabilityTheory.gaussianReal 0 1) :=
        fun a ↦ by
          have ha : a ∈ ProbabilityTheory.integrableExpSet (fun y : ℝ ↦ y)
              (ProbabilityTheory.gaussianReal 0 1) := by simp
          exact ha
      have hφ_eq : ∀ y : ℝ, φ y ^ m =
          Real.exp (-((m : ℝ) * v / 2)) * Real.exp ((m : ℝ) * σ * y) := fun y ↦ by
        simp only [φ, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      have hφ_g_int : Integrable (fun y : ℝ ↦ φ y ^ m)
          (ProbabilityTheory.gaussianReal 0 1) := by
        simp_rw [hφ_eq]; exact (hexp_int ((m : ℝ) * σ)).const_mul _
      have hφ_μ_int : Integrable (fun y : ℝ ↦ φ y ^ m) (μ ε) := by
        dsimp only [μ]
        rw [integrable_withDensity_ofReal_iff hw_meas.aemeasurable (ae_of_all _ hw_nn)]
        refine hφ_g_int.bdd_smul 2 hw_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn y)]
        exact hw_le y
      refine ⟨(integrable_map_measure (by fun_prop) hφ_meas.aemeasurable).mpr hφ_μ_int, ?_⟩
      rw [integral_map hφ_meas.aemeasurable (by fun_prop)]
      dsimp only [μ]
      rw [integral_withDensity_ofReal hw_meas.aemeasurable (ae_of_all _ hw_nn) (fun y ↦ φ y ^ m)]
      have hosc_int : Integrable (fun y : ℝ ↦ Real.exp ((m : ℝ) * σ * y) * osc y)
          (ProbabilityTheory.gaussianReal 0 1) :=
        (hexp_int ((m : ℝ) * σ)).mul_bdd hosc_meas.aestronglyMeasurable (ae_of_all _ hosc_abs)
      have hprod_eq :
          (fun y : ℝ ↦ (1 + ε * osc y) • φ y ^ m) =
            fun y : ℝ ↦ Real.exp (-((m : ℝ) * v / 2)) *
              (Real.exp ((m : ℝ) * σ * y) + ε * (Real.exp ((m : ℝ) * σ * y) * osc y)) := by
        funext y; simp only [smul_eq_mul, hφ_eq y]; ring
      rw [hprod_eq, integral_const_mul,
        integral_add (hexp_int ((m : ℝ) * σ)) (hosc_int.const_mul ε),
        integral_const_mul, integral_exp_mul_sin_div_gaussianReal σ hσ.ne' m, mul_zero, add_zero,
        gaussian_exp_integral ((m : ℝ) * σ)]
      have hreal : ((m * (m - 1) / 2 : ℕ) : ℝ) = ((m : ℝ) ^ 2 - (m : ℝ)) / 2 := by
        cases m with
        | zero => norm_num
        | succ k =>
          have hdvd : 2 ∣ (k + 1) * k := by
            rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
              [exact ⟨(2 * j + 1) * j, by ring⟩; exact ⟨(j + 1) * (2 * j + 1), by ring⟩]
          have hcast : 2 * (((k + 1) * k / 2 : ℕ) : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' hdvd
          simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast ⊢
          linarith [show (((k : ℝ) + 1) ^ 2 - ((k : ℝ) + 1)) = ((k : ℝ) + 1) * (k : ℝ) by ring]
      rw [← Real.exp_add, stieltjesWigertSeq_apply, zpow_neg, zpow_natCast,
        ← Real.exp_log hq0, ← Real.exp_nat_mul, ← Real.exp_neg, hreal]
      congr 1
      have hσ2 : ((m : ℝ) * σ) ^ 2 / 2 = (m : ℝ) ^ 2 * v / 2 := by
        rw [mul_pow, hσ_sq]
      rw [hσ2]
      dsimp only [v]
      ring
  refine ⟨(μ 0).map φ, (μ 1).map φ, hrep 0 (by norm_num), hrep 1 (by norm_num), fun heq ↦ ?_⟩
  let ψ : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * (Real.log x + v / 2) / v)
  have hψ_meas : Measurable ψ := by fun_prop
  have hψφ : ∀ y : ℝ, ψ (φ y) = osc y := fun y ↦ by
    simp only [ψ, φ, osc, Real.log_exp, sub_add_cancel]
    congr 1
    rw [← hσ_sq]
    field_simp [hσ.ne']
  have hint_eq := congrArg (fun M : Measure ℝ ↦ ∫ x : ℝ, ψ x ∂M) heq
  rw [integral_map hφ_meas.aemeasurable hψ_meas.aestronglyMeasurable,
    integral_map hφ_meas.aemeasurable hψ_meas.aestronglyMeasurable] at hint_eq
  simp_rw [hψφ] at hint_eq
  have hw0 : ∀ y, 0 ≤ 1 + (0 : ℝ) * osc y := fun _ ↦ by norm_num
  have hw1 : ∀ y, 0 ≤ 1 + (1 : ℝ) * osc y := fun y ↦ by
    linarith [(abs_le.mp (hosc_abs y)).1]
  have hw0_meas : Measurable (fun y : ℝ ↦ 1 + (0 : ℝ) * osc y) := by fun_prop
  have hw1_meas : Measurable (fun y : ℝ ↦ 1 + (1 : ℝ) * osc y) := by fun_prop
  have h0_val : ∫ y : ℝ, osc y ∂μ 0 = 0 := by
    dsimp only [μ]
    rw [integral_withDensity_ofReal hw0_meas.aemeasurable (ae_of_all _ hw0)]
    have hsimp : (fun y : ℝ ↦ (1 + (0 : ℝ) * osc y) • osc y) = osc := by
      funext y; simp
    rw [hsimp]
    simpa [osc] using integral_exp_mul_sin_div_gaussianReal σ hσ.ne' 0
  have h1_val : ∫ y : ℝ, osc y ∂μ 1 =
      ∫ y : ℝ, osc y ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 := by
    dsimp only [μ]
    rw [integral_withDensity_ofReal hw1_meas.aemeasurable (ae_of_all _ hw1)]
    have hadd : (fun y : ℝ ↦ (1 + (1 : ℝ) * osc y) • osc y) =
        fun y : ℝ ↦ osc y + osc y ^ 2 := by
      funext y; simp only [smul_eq_mul]; ring
    have hosc_g : Integrable osc (ProbabilityTheory.gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).mono' hosc_meas.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by simpa using hosc_abs y)
    have hsq_g : Integrable (fun y : ℝ ↦ osc y ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_sq]
        simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (hosc_abs y))
    rw [hadd, integral_add hosc_g hsq_g]
    have hmean : ∫ y : ℝ, osc y ∂ProbabilityTheory.gaussianReal 0 1 = 0 := by
      simpa [osc] using integral_exp_mul_sin_div_gaussianReal σ hσ.ne' 0
    rw [hmean, zero_add]
  have hsq_pos : 0 < ∫ y : ℝ, osc y ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 := by
    have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.gaussianReal 0 1) :=
      integrable_const 1
    have hcos : Integrable (fun y : ℝ ↦ Real.cos ((4 * Real.pi / σ) * y))
        (ProbabilityTheory.gaussianReal 0 1) :=
      hconst.mono' (by fun_prop) (ae_of_all _ fun y ↦ by
        simpa only [Real.norm_eq_abs, mul_one] using
          Real.abs_cos_le_one ((4 * Real.pi / σ) * y))
    have hsq_eq : (fun y : ℝ ↦ osc y ^ 2) =
        fun y : ℝ ↦ (1 - Real.cos ((4 * Real.pi / σ) * y)) / 2 := by
      funext y
      have hangle : (4 * Real.pi / σ) * y = 2 * (2 * Real.pi * y / σ) := by ring
      rw [hangle, Real.cos_two_mul_eq_one_sub]
      dsimp only [osc]
      ring
    rw [hsq_eq, integral_div, integral_sub hconst hcos, integral_const,
      integral_cos_gaussianReal (4 * Real.pi / σ)]
    have hsq4 : 0 < (4 * Real.pi / σ) ^ 2 := sq_pos_of_pos (by positivity)
    have hexp : Real.exp (-((4 * Real.pi / σ) ^ 2) / 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    linarith
  linarith

/-- Maximal positive spectral gap `ξ^* > 0` and unique extremal representing measure for
Stieltjes's moment sequence `a_n = q ^ (-n(n-1)/2)` for any `q ∈ (0, 1)` (`main.tex:1222-1225`).
-/
theorem exists_maximal_spectral_gap_stieltjesWigert {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let Ξ : Set ℝ := {ξ : ℝ | ∃ μ : Measure ℝ,
      RepresentsStieltjesMoment μ (stieltjesWigertSeq q) ∧ μ (Set.Iio ξ) = 0}
    let ξstar : ℝ := sSup Ξ
    0 < ξstar ∧ IsXiStieltjesMomentSeq ξstar (stieltjesWigertSeq q) ∧
      ∃ μstar : Measure ℝ, RepresentsXiStieltjesMoment ξstar μstar (stieltjesWigertSeq q) ∧
        μstar.support ⊆ Set.Ici ξstar ∧ sInf μstar.support = ξstar ∧
        (∀ μ : Measure ℝ, RepresentsXiStieltjesMoment ξstar μ (stieltjesWigertSeq q) →
          μ = μstar) ∧
        (∀ μ : Measure ℝ, RepresentsStieltjesMoment μ (stieltjesWigertSeq q) →
          sInf μ.support ≤ ξstar) ∧
        (∀ μ : Measure ℝ, RepresentsStieltjesMoment μ (stieltjesWigertSeq q) →
          sInf μ.support = ξstar → μ = μstar) := by
  obtain ⟨ρ₁, ρ₂, hρ₁, hρ₂, hne⟩ := stieltjesWigertSeq_sIndeterminate hq0 hq1
  exact maximal_spectral_gap_of_sIndeterminate hρ₁ hρ₂ hne

end Papers.arxiv_2404_12131
