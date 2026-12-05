module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryann Cartor, Rafael G. L. D'Oliveira,
   Salim El Rouayheb, Daniel Heinlein, David Karpuk, Freeman Slaughter, Alex Sprintson, "Secure
   Distributed Matrix Multiplication with Precomputation", arXiv:2405.06121 (v3),
   https://arxiv.org/abs/2405.06121. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.06121/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2405_06121.GaspPrecomp

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collusion Tolerance and Asymptotic Time Complexity of $\mathsf{GASP}_{\text{big}}$

This module formalizes Section 4 (Sections 4.1–4.2 and Appendix Sections F and G) of Cartor,
D'Oliveira, El Rouayheb, Heinlein, Karpuk, Slaughter, and Sprintson, *Secure Distributed Matrix
Multiplication with Precomputation* (`arXiv:2405.06121v3`), under standard Lean axioms:

1. **Collusion tolerance in the linear regime $T = \delta N$** (Section 4.1):
   * Connected directly to `gaspNoPrecompServers` (`Defs`) and `gaspBigPrecompServers` /
     `symmGaspBigPrecompServers` (`GaspPrecomp`).
   * Without precomputation, for `K ≤ T`, `N_{\text{big}} = 2KL + 2T - 1`
     (`gaspNoPrecompServers_big_eq_of_le`), so `(1 - 2\delta) N_{\text{big}} = 2KL - 1`,
     `N_{\text{big}} = (2KL - 1) / (1 - 2\delta)`, and strictly `\delta < 1/2`
     (`collusionTolerance_noPrecomp`, `collusionTolerance_noPrecomp_half_false`).
   * With precomputation, for `2 ≤ min K L` and `max K L ≤ T`,
     `\widehat{N}_{\text{big}}^{\text{pre}} = 2KL - \max\{K, L\} + T`, so
     `(1 - \delta)\widehat{N}_{\text{big}}^{\text{pre}} = 2KL - \max\{K, L\}`,
     `\widehat{N}_{\text{big}}^{\text{pre}} = (2KL - \max\{K, L\}) / (1 - \delta)`, and
     `\delta < 1` (`collusionTolerance_symm_withPrecomp`, and unsymmetrized
     `collusionTolerance_withPrecomp`), illustrated at `60%` collusion (`(K, L, T) = (2, 2, 9)`,
     `\delta = 3/5`, `collusionTolerance_withPrecomp_sixty_percent`).
2. **Time complexity analysis** (Section 4.2, Theorems 5 and 6, Corollaries 1 and 2):
   * Formalization of the Section 4.2 complexity setting (`SDMMComplexitySetting`) with
     constructive witness `canonicalSDMMSetting` and joint non-vacuity witnesses
     (`exists_complexity_noPrecomp_witness`, `exists_complexity_withPrecomp_witness`).
   * Asymptotic total time complexity
     `\mathcal{O}(n^{\max\{\varepsilon + \omega - \varepsilon\omega, 2 + 3\varepsilon\}})`
     without precomputation (`complexity_noPrecomp_isBigO`), minimized at
     `\varepsilon = \frac{\omega - 2}{\omega + 2}` with complexity
     `\mathcal{O}(n^{5 - 12 / (\omega + 2)})` (`complexity_noPrecomp_optimal_isBigO`,
     `optimal_complexity_noPrecomp_exponent`, and `\mathcal{O}(n^{2.6})` at `\omega = 3` in
     `complexity_noPrecomp_omega3_isBigO`).
   * Asymptotic total time complexity
     `\mathcal{O}(n^{\max\{\varepsilon + \omega - \varepsilon\omega, 2 + 2\varepsilon\}})`
     with precomputation (`complexity_withPrecomp_isBigO`), minimized at
     `\varepsilon = \frac{\omega - 2}{\omega + 1}` with complexity
     `\mathcal{O}(n^{4 - 6 / (\omega + 1)})` (`complexity_withPrecomp_optimal_isBigO`,
     `optimal_complexity_withPrecomp_exponent`, and `\mathcal{O}(n^{2.5})` at `\omega = 3` in
     `complexity_withPrecomp_omega3_isBigO`).

## Main declarations

* `Papers.«arxiv-2405.06121».gaspNoPrecompServers_big_eq_of_le`,
  `Papers.«arxiv-2405.06121».gaspNoPrecompServers_big_le`,
  `Papers.«arxiv-2405.06121».gaspBigPrecompServers_le_sq`: exact formula and uniform upper bounds
  linking `\mathsf{GASP}_{\text{big}}` server counts to the Section 4.1–4.2 formulas.
* `Papers.«arxiv-2405.06121».collusionTolerance_noPrecomp`,
  `Papers.«arxiv-2405.06121».collusionTolerance_noPrecomp_half_false`,
  `Papers.«arxiv-2405.06121».collusionTolerance_symm_withPrecomp`,
  `Papers.«arxiv-2405.06121».collusionTolerance_withPrecomp`,
  `Papers.«arxiv-2405.06121».collusionTolerance_withPrecomp_sixty_percent`: Section 4.1 collusion
  bounds, `60%` collusion witness, and strict `\delta < 1/2` counterexample.
* `Papers.«arxiv-2405.06121».SDMMComplexitySetting`,
  `Papers.«arxiv-2405.06121».canonicalSDMMSetting`,
  `Papers.«arxiv-2405.06121».serverComputeTime`, `Papers.«arxiv-2405.06121».uploadTime`,
  `Papers.«arxiv-2405.06121».downloadTime`, `Papers.«arxiv-2405.06121».decodeTime`,
  `Papers.«arxiv-2405.06121».encodeTimeNoPrecomp`,
  `Papers.«arxiv-2405.06121».encodeTimeWithPrecomp`,
  `Papers.«arxiv-2405.06121».totalTimeNoPrecomp`,
  `Papers.«arxiv-2405.06121».totalTimeWithPrecomp`: Section 4.2 setting and SDMM time components.
* `Papers.«arxiv-2405.06121».complexity_noPrecomp_isBigO`,
  `Papers.«arxiv-2405.06121».optimal_complexity_noPrecomp_exponent`,
  `Papers.«arxiv-2405.06121».complexity_noPrecomp_optimal_isBigO`,
  `Papers.«arxiv-2405.06121».complexity_noPrecomp_omega3_isBigO`,
  `Papers.«arxiv-2405.06121».complexity_withPrecomp_isBigO`,
  `Papers.«arxiv-2405.06121».optimal_complexity_withPrecomp_exponent`,
  `Papers.«arxiv-2405.06121».complexity_withPrecomp_optimal_isBigO`,
  `Papers.«arxiv-2405.06121».complexity_withPrecomp_omega3_isBigO`,
  `Papers.«arxiv-2405.06121».exists_complexity_noPrecomp_witness`,
  `Papers.«arxiv-2405.06121».exists_complexity_withPrecomp_witness`: Theorems 5 and 6, Corollaries
  1 and 2, and non-vacuity witnesses.

## Source correspondence

`main.tex`:
* Section 4.1 (`main.tex:484`): `gaspNoPrecompServers_big_eq_of_le`,
  `gaspNoPrecompServers_big_le`, `gaspBigPrecompServers_le_sq`, `collusionTolerance_noPrecomp`,
  `collusionTolerance_noPrecomp_half_false`, `collusionTolerance_symm_withPrecomp`,
  `collusionTolerance_withPrecomp`, `collusionTolerance_withPrecomp_sixty_percent`.
* Section 4.2, complexity setting (`main.tex:493-509`): `SDMMComplexitySetting`,
  `canonicalSDMMSetting`.
* Section 4.2, Theorem 5 and Corollary 1 (`\label{thm:complexity_no_precomp}`, Appendix
  Section F, `main.tex:514-525, 1317-1319`): `complexity_noPrecomp_isBigO`,
  `optimal_complexity_noPrecomp_exponent`, `complexity_noPrecomp_optimal_isBigO`,
  `complexity_noPrecomp_omega3_isBigO`, `exists_complexity_noPrecomp_witness`.
* Section 4.2, Theorem 6 and Corollary 2 (`\label{thm:complexity_with_precomp}`, Appendix
  Section G, `main.tex:530-541, 1321-1323`): `complexity_withPrecomp_isBigO`,
  `optimal_complexity_withPrecomp_exponent`, `complexity_withPrecomp_optimal_isBigO`,
  `complexity_withPrecomp_omega3_isBigO`, `exists_complexity_withPrecomp_witness`.

## Formalization notes

* **Section 4.1 (`main.tex:484`, `arXiv:2405.06121v3`)**: States that
  `N_{\text{big}} = (2KL - 1) / (1 - 2\delta)` implies `\delta \le 1 / 2` in prose (while
  Theorem 5 at `main.tex:516` states `\delta \in [0, 1 / 2)`), whereas `2KL - 1 ≥ 1 > 0`
  forces strictly `\delta < 1 / 2` (`collusionTolerance_noPrecomp` and
  `collusionTolerance_noPrecomp_half_false`).
-/

public section

namespace Papers.arxiv_2405_06121

/-! ### Section 4.1: $\mathsf{GASP}_{\text{big}}$ Server Formulas and Collusion Tolerance -/

private lemma gaspAlphaR_eq_betaR_of_min {K L T : ℕ} (t : Fin T) :
    gaspAlphaR K L T (min K T) t = gaspBetaR K L T t := by
  rw [gaspAlphaR_apply, gaspBetaR_apply]
  by_cases hKT : K ≤ T
  · rw [Nat.min_eq_left hKT]
    have hdm : t.1 / K * K + t.1 % K = t.1 := Nat.div_add_mod' t.1 K
    have hZ : ((t.1 / K : ℕ) : ℤ) * (K : ℤ) + ((t.1 % K : ℕ) : ℤ) = (t.1 : ℤ) := by
      exact_mod_cast hdm
    omega
  · rw [Nat.min_eq_right (by omega), Nat.div_eq_of_lt t.2, Nat.mod_eq_of_lt t.2]
    simp

private lemma redBlockSet_gasp_subset_Icc {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    redBlockSet (gaspAlphaI K) (gaspBetaI K L) ⊆
      Finset.Icc (0 : ℤ) ((K * L : ℤ) - 1) := by
  intro z hz
  rcases mem_redBlockSet_iff.mp hz with ⟨k, ℓ, rfl⟩
  simp only [gaspAlphaI_apply, gaspBetaI_apply, Finset.mem_Icc]
  have hk : k.1 + 1 ≤ K := k.2
  have hℓ : ℓ.1 + 1 ≤ L := ℓ.2
  have hKℓ : K * ℓ.1 + K ≤ K * L := by
    calc
      K * ℓ.1 + K = K * (ℓ.1 + 1) := by ring
      _ ≤ K * L := Nat.mul_le_mul_left K hℓ
  have hbound : k.1 + K * ℓ.1 + 1 ≤ K * L := by omega
  have hnonneg : (0 : ℤ) ≤ (k.1 : ℤ) + (K : ℤ) * (ℓ.1 : ℤ) := by positivity
  have hKL1 : 1 ≤ K * L := Nat.mul_pos hK hL
  have hle_nat : k.1 + K * ℓ.1 ≤ K * L - 1 := by omega
  have hle_z : ((k.1 + K * ℓ.1 : ℕ) : ℤ) ≤ ((K * L - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hle_nat
  rw [Nat.cast_sub hKL1] at hle_z
  push_cast at hle_z
  exact ⟨hnonneg, hle_z⟩

private lemma fullTableSet_big_subset_Icc {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    fullTableSet (gaspAlphaI K) (gaspAlphaR K L T (min K T)) (gaspBetaI K L)
        (gaspBetaR K L T) ⊆
      Finset.Icc (0 : ℤ) ((2 * K * L + 2 * T : ℤ) - 2) := by
  intro z hz
  simp only [mem_fullTableSet_iff, mem_activeTableSet_iff, mem_redBlockSet_iff,
    mem_blueBlockSet_iff, mem_greenBlockSet_iff, mem_precompCornerSet_iff, Finset.mem_Icc] at hz ⊢
  have hKL1 : K ≤ K * L := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left K hL
  have h2KL_z : (2 * K * L : ℤ) = 2 * ((K * L : ℕ) : ℤ) := by push_cast; ring
  have hKL_prod : ((K * L : ℕ) : ℤ) = (K : ℤ) * (L : ℤ) := by push_cast; rfl
  have hKL_pos : (1 : ℤ) ≤ ((K * L : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hK hL
  have hKL_real : (K : ℤ) ≤ ((K * L : ℕ) : ℤ) := by exact_mod_cast hKL1
  have hT_pos : (1 : ℤ) ≤ (T : ℤ) := by exact_mod_cast hT
  rcases hz with (⟨k, ℓ, rfl⟩ | ⟨k, t, rfl⟩ | ⟨t, ℓ, rfl⟩) | ⟨t, t', rfl⟩
  · have hz_red : gaspAlphaI K k + gaspBetaI K L ℓ ∈
        Finset.Icc (0 : ℤ) ((K * L : ℤ) - 1) :=
      redBlockSet_gasp_subset_Icc hK hL (mem_redBlockSet_iff.mpr ⟨k, ℓ, rfl⟩)
    simp only [Finset.mem_Icc, gaspAlphaI_apply, gaspBetaI_apply] at hz_red ⊢
    omega
  · simp only [gaspAlphaI_apply, gaspBetaR_apply]
    have hk : (k.1 : ℤ) ≤ (K : ℤ) - 1 := by omega
    have ht : (t.1 : ℤ) ≤ (T : ℤ) - 1 := by omega
    have hnonneg : (0 : ℤ) ≤ (k.1 : ℤ) + ((K * L : ℤ) + (t.1 : ℤ)) := by positivity
    omega
  · rw [gaspAlphaR_eq_betaR_of_min t]
    simp only [gaspBetaR_apply, gaspBetaI_apply]
    have hℓ : ℓ.1 + 1 ≤ L := ℓ.2
    have hKℓ : K * ℓ.1 + K ≤ K * L := by
      calc
        K * ℓ.1 + K = K * (ℓ.1 + 1) := by ring
        _ ≤ K * L := Nat.mul_le_mul_left K hℓ
    have hKℓ_z : (K : ℤ) * (ℓ.1 : ℤ) ≤ (K * L : ℤ) - (K : ℤ) := by
      have hsub : K * ℓ.1 ≤ K * L - K := by omega
      have hsub_z : ((K * ℓ.1 : ℕ) : ℤ) ≤ ((K * L - K : ℕ) : ℤ) := Int.ofNat_le.mpr hsub
      rw [Nat.cast_sub hKL1] at hsub_z
      push_cast at hsub_z
      omega
    have ht : (t.1 : ℤ) ≤ (T : ℤ) - 1 := by omega
    have hnonneg : (0 : ℤ) ≤ (K * L : ℤ) + (t.1 : ℤ) + (K : ℤ) * (ℓ.1 : ℤ) := by positivity
    have hK_pos : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    omega
  · rw [gaspAlphaR_eq_betaR_of_min t]
    simp only [gaspBetaR_apply]
    have ht : (t.1 : ℤ) ≤ (T : ℤ) - 1 := by omega
    have ht' : (t'.1 : ℤ) ≤ (T : ℤ) - 1 := by omega
    have hnonneg : (0 : ℤ) ≤ (K * L : ℤ) + (t.1 : ℤ) + ((K * L : ℤ) + (t'.1 : ℤ)) := by
      positivity
    omega

/-- For all `1 ≤ K, L` and any `T : ℕ`, `\mathsf{GASP}_{\text{big}}` without precomputation uses
at most `2KL + 2T - 1` servers. -/
theorem gaspNoPrecompServers_big_le {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    gaspNoPrecompServers K L T (min K T) ≤ 2 * K * L + 2 * T - 1 := by
  rw [gaspNoPrecompServers_def, serverCount_def]
  have hKL_pos : 1 ≤ K * L := Nat.mul_pos hK hL
  have h2KL_nat : 2 * K * L = 2 * (K * L) := by ring
  by_cases hT : T = 0
  · subst hT
    have hfull : fullTableSet (gaspAlphaI K) (gaspAlphaR K L 0 (min K 0))
        (gaspBetaI K L) (gaspBetaR K L 0) = redBlockSet (gaspAlphaI K) (gaspBetaI K L) := by
      ext z
      simp only [mem_fullTableSet_iff, mem_activeTableSet_iff, mem_blueBlockSet_iff,
        mem_greenBlockSet_iff, mem_precompCornerSet_iff]
      constructor
      · rintro ((hz | ⟨_, t, _⟩ | ⟨t, _, _⟩) | ⟨t, _, _⟩)
        · exact hz
        · exact t.elim0
        · exact t.elim0
        · exact t.elim0
      · intro hz
        exact Or.inl (Or.inl hz)
    rw [hfull]
    have hcard := Finset.card_le_card (redBlockSet_gasp_subset_Icc hK hL)
    rw [Int.card_Icc] at hcard
    have hcard_nat : (redBlockSet (gaspAlphaI K) (gaspBetaI K L)).card ≤ K * L := by omega
    omega
  · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT
    have hcard := Finset.card_le_card (fullTableSet_big_subset_Icc hK hL hT1)
    rw [Int.card_Icc] at hcard
    have h2KL_z : (2 * K * L : ℤ) = 2 * ((K * L : ℕ) : ℤ) := by push_cast; ring
    have hcard_nat : (fullTableSet (gaspAlphaI K) (gaspAlphaR K L T (min K T))
        (gaspBetaI K L) (gaspBetaR K L T)).card ≤ 2 * (K * L) + 2 * T - 1 := by omega
    omega

/-- In the large-collusion regime `K ≤ T` (`1 ≤ K, L`), `\mathsf{GASP}_{\text{big}}` without
precomputation uses `N_{\text{big}} = 2KL + 2T - 1` servers. -/
theorem gaspNoPrecompServers_big_eq_of_le {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hKT : K ≤ T) :
    gaspNoPrecompServers K L T (min K T) = 2 * K * L + 2 * T - 1 := by
  have hT1 : 1 ≤ T := le_trans hK hKT
  have hKL_pos : 1 ≤ K * L := Nat.mul_pos hK hL
  have h2KL_nat : 2 * K * L = 2 * (K * L) := by ring
  have h2KL_z : (2 * K * L : ℤ) = 2 * ((K * L : ℕ) : ℤ) := by push_cast; ring
  have hKL_prod : ((K * L : ℕ) : ℤ) = (K : ℤ) * (L : ℤ) := by push_cast; rfl
  have hset : fullTableSet (gaspAlphaI K) (gaspAlphaR K L T (min K T))
      (gaspBetaI K L) (gaspBetaR K L T) =
      Finset.Icc (0 : ℤ) ((2 * K * L + 2 * T : ℤ) - 2) := by
    apply Finset.Subset.antisymm (fullTableSet_big_subset_Icc hK hL hT1)
    intro z hz
    rw [Finset.mem_Icc] at hz
    simp only [mem_fullTableSet_iff, mem_activeTableSet_iff, mem_redBlockSet_iff,
      mem_blueBlockSet_iff, mem_greenBlockSet_iff, mem_precompCornerSet_iff]
    by_cases h1 : z < (K * L : ℤ)
    · left; left
      set n : ℕ := z.toNat
      have hn_cast : (n : ℤ) = z := Int.toNat_of_nonneg hz.1
      have hn_lt : n < K * L := by omega
      refine ⟨⟨n % K, Nat.mod_lt n hK⟩, ⟨n / K, Nat.div_lt_of_lt_mul hn_lt⟩, ?_⟩
      simp only [gaspAlphaI_apply, gaspBetaI_apply]
      have hdm : n % K + K * (n / K) = n := Nat.mod_add_div n K
      have hdm_z : ((n % K : ℕ) : ℤ) + (K : ℤ) * ((n / K : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast hdm
      omega
    · by_cases h2 : z < 2 * (K * L : ℤ)
      · left; right; right
        set d : ℕ := (z - (K * L : ℤ)).toNat
        have hd_cast : (d : ℤ) = z - (K * L : ℤ) := Int.toNat_of_nonneg (by omega)
        have hd_lt : d < K * L := by omega
        have hmod_lt : d % K < T := lt_of_lt_of_le (Nat.mod_lt d hK) hKT
        refine ⟨⟨d % K, hmod_lt⟩, ⟨d / K, Nat.div_lt_of_lt_mul hd_lt⟩, ?_⟩
        rw [gaspAlphaR_eq_betaR_of_min]
        simp only [gaspBetaR_apply, gaspBetaI_apply]
        have hdm : d % K + K * (d / K) = d := Nat.mod_add_div d K
        have hdm_z : ((d % K : ℕ) : ℤ) + (K : ℤ) * ((d / K : ℕ) : ℤ) = (d : ℤ) := by
          exact_mod_cast hdm
        omega
      · right
        set d : ℕ := (z - 2 * (K * L : ℤ)).toNat
        have hd_cast : (d : ℤ) = z - 2 * (K * L : ℤ) := Int.toNat_of_nonneg (by omega)
        have hd_le : d ≤ 2 * T - 2 := by omega
        by_cases hdT : d < T
        · refine ⟨⟨d, hdT⟩, ⟨0, hT1⟩, ?_⟩
          rw [gaspAlphaR_eq_betaR_of_min]
          simp only [gaspBetaR_apply, Nat.cast_zero, add_zero]
          omega
        · refine ⟨⟨T - 1, by omega⟩, ⟨d - (T - 1), by omega⟩, ?_⟩
          rw [gaspAlphaR_eq_betaR_of_min]
          simp only [gaspBetaR_apply]
          have hc1 : ((T - 1 : ℕ) : ℤ) = (T : ℤ) - 1 := by omega
          have hc2 : ((d - (T - 1) : ℕ) : ℤ) = (d : ℤ) - ((T : ℤ) - 1) := by omega
          omega
  rw [gaspNoPrecompServers_def, serverCount_def, hset, Int.card_Icc]
  have hcard_nat : ((2 * K * L + 2 * T : ℤ) - 2 + 1 - 0).toNat = 2 * (K * L) + 2 * T - 1 := by
    omega
  omega

/-- For every `1 ≤ K` and any `T : ℕ`, `\mathsf{GASP}_{\text{big}}` with precomputation on square
`K × K` partitioning uses at most `2 K^2 - K + T` servers. -/
theorem gaspBigPrecompServers_le_sq {K T : ℕ} (hK : 1 ≤ K) :
    gaspBigPrecompServers K K T ≤ 2 * K * K - K + T := by
  by_cases hT : T = 0
  · subst hT
    rw [gaspBigPrecompServers_def, gaspPrecompServers_def, precompServerCount_def]
    have hact : activeTableSet (gaspAlphaI K) (gaspAlphaR K K 0 (min K 0))
        (gaspBetaI K K) (gaspBetaR K K 0) = redBlockSet (gaspAlphaI K) (gaspBetaI K K) := by
      ext z
      simp only [mem_activeTableSet_iff, mem_blueBlockSet_iff, mem_greenBlockSet_iff]
      constructor
      · rintro (hz | ⟨_, t, _⟩ | ⟨t, _, _⟩)
        · exact hz
        · exact t.elim0
        · exact t.elim0
      · intro hz
        exact Or.inl hz
    rw [hact]
    have hcard := Finset.card_le_card (redBlockSet_gasp_subset_Icc hK hK)
    rw [Int.card_Icc] at hcard
    have hKK_pos : K ≤ K * K := by nlinarith
    have h2KK : 2 * K * K = K * K + K * K := by ring
    have hcard_nat : (redBlockSet (gaspAlphaI K) (gaspBetaI K K)).card ≤ K * K := by omega
    omega
  · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT
    rw [gaspBigPrecompServers_eq hK hK hT1]
    by_cases hK1 : K = 1
    · subst hK1
      simp only [↓reduceIte, Nat.mul_one]
      omega
    · have hK2 : 2 ≤ K := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hK1)]
      split_ifs with hTK
      · have hprod : 0 ≤ (K - 2) * (K - T) := Nat.zero_le _
        have hexp : (K - 2) * (K - T) + (K * K + K * T + K - T) = 2 * K * K - K + T := by
          zify [show 2 ≤ K by omega, hTK, show T ≤ K * K + K * T + K by nlinarith,
            show K ≤ 2 * K * K by nlinarith]
          ring
        omega
      · exact le_rfl

private lemma gaspPrecompServers_ge_mul_add {K L T r : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    K * L + T ≤ gaspPrecompServers K L T r := by
  let R : Finset ℤ := Finset.univ.image (fun p : Fin K × Fin L ↦
    gaspAlphaI K p.1 + gaspBetaI K L p.2)
  let B : Finset ℤ := Finset.univ.image (fun t : Fin T ↦
    gaspAlphaI K ⟨0, hK⟩ + gaspBetaR K L T t)
  have hR_sub : R ⊆ activeTableSet (gaspAlphaI K) (gaspAlphaR K L T r)
      (gaspBetaI K L) (gaspBetaR K L T) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, _, rfl⟩
    rw [mem_activeTableSet_iff]
    exact Or.inl (mem_redBlockSet_iff.mpr ⟨p.1, p.2, rfl⟩)
  have hB_sub : B ⊆ activeTableSet (gaspAlphaI K) (gaspAlphaR K L T r)
      (gaspBetaI K L) (gaspBetaR K L T) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
    rw [mem_activeTableSet_iff]
    exact Or.inr (Or.inl (mem_blueBlockSet_iff.mpr ⟨⟨0, hK⟩, t, rfl⟩))
  have hR_inj : Function.Injective (fun p : Fin K × Fin L ↦
      gaspAlphaI K p.1 + gaspBetaI K L p.2) :=
    (gasp_isValidDegreeTable (T := T) (le_refl 1) hK).1
  have hB_inj : Function.Injective (fun t : Fin T ↦
      gaspAlphaI K ⟨0, hK⟩ + gaspBetaR K L T t) := by
    intro t₁ t₂ hEq
    simp only [gaspAlphaI_apply, gaspBetaR_apply, Nat.cast_zero, zero_add] at hEq
    ext
    omega
  have hR_card : R.card = K * L := by
    rw [Finset.card_image_of_injective _ hR_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hB_card : B.card = T := by
    rw [Finset.card_image_of_injective _ hB_inj, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint R B := by
    rw [Finset.disjoint_left]
    intro z hzR hzB
    rcases Finset.mem_image.mp hzR with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp hzB with ⟨t, _, hEq⟩
    have hz_red : gaspAlphaI K p.1 + gaspBetaI K L p.2 ∈
        Finset.Icc (0 : ℤ) ((K * L : ℤ) - 1) :=
      redBlockSet_gasp_subset_Icc hK hL (mem_redBlockSet_iff.mpr ⟨p.1, p.2, rfl⟩)
    simp only [Finset.mem_Icc, gaspAlphaI_apply, gaspBetaI_apply] at hz_red
    simp only [gaspAlphaI_apply, gaspBetaI_apply, gaspBetaR_apply, Nat.cast_zero, zero_add] at hEq
    omega
  have hcard := Finset.card_le_card (Finset.union_subset hR_sub hB_sub)
  rw [Finset.card_union_of_disjoint hdisj, hR_card, hB_card] at hcard
  simpa only [gaspPrecompServers_def, precompServerCount_def] using hcard

private lemma gaspNoPrecompServers_ge_mul_add {K L T r : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    K * L + T ≤ gaspNoPrecompServers K L T r := by
  have hpre : gaspPrecompServers K L T r ≤ gaspNoPrecompServers K L T r := by
    rw [gaspPrecompServers_def, precompServerCount_def, gaspNoPrecompServers_def, serverCount_def,
      fullTableSet_def]
    exact Finset.card_le_card Finset.subset_union_left
  exact le_trans (gaspPrecompServers_ge_mul_add hK hL) hpre

/-- Section 4.1 (no precomputation): in the regime `K ≤ T` (`1 ≤ K, L`), if `T = δ * N_{\text{big}}`
where `N_{\text{big}} = gaspNoPrecompServers K L T (min K T) = 2KL + 2T - 1`, then
`(1 - 2δ) N_{\text{big}} = 2KL - 1`, `N_{\text{big}} = (2KL - 1) / (1 - 2δ)`, and `δ < 1 / 2`. -/
theorem collusionTolerance_noPrecomp {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hKT : K ≤ T)
    {δ : ℝ} (hδ : (T : ℝ) = δ * (gaspNoPrecompServers K L T (min K T) : ℝ)) :
    (1 - 2 * δ) * (gaspNoPrecompServers K L T (min K T) : ℝ) = 2 * (K : ℝ) * L - 1 ∧
      (gaspNoPrecompServers K L T (min K T) : ℝ) = (2 * (K : ℝ) * L - 1) / (1 - 2 * δ) ∧
      δ < 1 / 2 := by
  have hKL_nat : 1 ≤ K * L := Nat.mul_pos hK hL
  have hT1 : 1 ≤ T := le_trans hK hKT
  have hN_nat : gaspNoPrecompServers K L T (min K T) = 2 * K * L + 2 * T - 1 :=
    gaspNoPrecompServers_big_eq_of_le hK hL hKT
  have hN_cast : (gaspNoPrecompServers K L T (min K T) : ℝ) =
      2 * (K : ℝ) * (L : ℝ) + 2 * (T : ℝ) - 1 := by
    rw [hN_nat, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    push_cast
    ring
  have h_eq : (1 - 2 * δ) * (gaspNoPrecompServers K L T (min K T) : ℝ) =
      2 * (K : ℝ) * L - 1 := by
    calc
      (1 - 2 * δ) * (gaspNoPrecompServers K L T (min K T) : ℝ) =
          (gaspNoPrecompServers K L T (min K T) : ℝ) -
            2 * (δ * (gaspNoPrecompServers K L T (min K T) : ℝ)) := by ring
      _ = (gaspNoPrecompServers K L T (min K T) : ℝ) - 2 * (T : ℝ) := by rw [← hδ]
      _ = 2 * (K : ℝ) * L - 1 := by linarith [hN_cast]
  have hKL_real : (1 : ℝ) ≤ (K : ℝ) * (L : ℝ) := by exact_mod_cast hKL_nat
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hN_pos : 0 < (gaspNoPrecompServers K L T (min K T) : ℝ) := by linarith [hN_cast]
  have hδ_lt : δ < 1 / 2 := by
    by_contra h_ge
    push Not at h_ge
    have h_nonpos : (1 - 2 * δ) * (gaspNoPrecompServers K L T (min K T) : ℝ) ≤ 0 := by
      nlinarith
    linarith
  have h1m2δ_ne : 1 - 2 * δ ≠ 0 := by linarith
  have hN_div : (gaspNoPrecompServers K L T (min K T) : ℝ) =
      (2 * (K : ℝ) * L - 1) / (1 - 2 * δ) := by
    field_simp [h1m2δ_ne]
    linarith [h_eq]
  exact ⟨h_eq, hN_div, hδ_lt⟩

/-- Strict collusion-threshold witness (Section 4.1): `δ = 1 / 2` is unattainable in
`T = δ * N_{\text{big}}` for every `1 ≤ K, L` and `K ≤ T`, refuting the literal prose claim
`δ ≤ 1 / 2` (`δ < 1 / 2` strictly). -/
theorem collusionTolerance_noPrecomp_half_false {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hKT : K ≤ T) :
    (T : ℝ) ≠ (1 / 2 : ℝ) * (gaspNoPrecompServers K L T (min K T) : ℝ) := by
  intro hEq
  have h := (collusionTolerance_noPrecomp hK hL hKT hEq).2.2
  linarith

/-- Section 4.1 (symmetrized precomputation): in the regime `2 ≤ min K L` and `max K L ≤ T`,
`\widehat{N}_{\text{big}}^{\text{pre}} = 2KL - max K L + T`; hence
`T = δ * \widehat{N}_{\text{big}}^{\text{pre}}` yields
`(1 - δ) \widehat{N}_{\text{big}}^{\text{pre}} = 2KL - max K L`,
`\widehat{N}_{\text{big}}^{\text{pre}} = (2KL - max K L) / (1 - δ)`, and `δ < 1`. -/
theorem collusionTolerance_symm_withPrecomp {K L T : ℕ} (hm : 2 ≤ min K L) (hMT : max K L ≤ T)
    {δ : ℝ} (hδ : (T : ℝ) = δ * (symmGaspBigPrecompServers K L T : ℝ)) :
    (1 - δ) * (symmGaspBigPrecompServers K L T : ℝ) = 2 * (K : ℝ) * L - (max K L : ℝ) ∧
      (symmGaspBigPrecompServers K L T : ℝ) =
        (2 * (K : ℝ) * L - (max K L : ℝ)) / (1 - δ) ∧
      δ < 1 := by
  have hK : 1 ≤ K := le_trans (by omega) (le_trans hm (Nat.min_le_left K L))
  have hL : 1 ≤ L := le_trans (by omega) (le_trans hm (Nat.min_le_right K L))
  have hT : 1 ≤ T := le_trans hK (le_trans (Nat.le_max_left K L) hMT)
  have hN_nat : symmGaspBigPrecompServers K L T = 2 * K * L - max K L + T :=
    symmGaspBigPrecompServers_of_max_le hK hL hT hm hMT
  have hM_le_KL : max K L ≤ K * L := by
    rcases le_total K L with hKL | hLK
    · rw [Nat.max_eq_right hKL]
      have : 1 * L ≤ K * L := Nat.mul_le_mul_right L hK
      omega
    · rw [Nat.max_eq_left hLK]
      have : K * 1 ≤ K * L := Nat.mul_le_mul_left K hL
      omega
  have hM_le_2KL : max K L ≤ 2 * K * L := by
    calc
      max K L ≤ K * L := hM_le_KL
      _ ≤ 2 * (K * L) := Nat.le_mul_of_pos_left _ (by omega)
      _ = 2 * K * L := by ring
  have hN_cast : (symmGaspBigPrecompServers K L T : ℝ) =
      2 * (K : ℝ) * (L : ℝ) - (max K L : ℝ) + (T : ℝ) := by
    rw [hN_nat, Nat.cast_add, Nat.cast_sub hM_le_2KL, Nat.cast_mul, Nat.cast_mul]
    push_cast
    ring
  have h_eq : (1 - δ) * (symmGaspBigPrecompServers K L T : ℝ) =
      2 * (K : ℝ) * L - (max K L : ℝ) := by
    calc
      (1 - δ) * (symmGaspBigPrecompServers K L T : ℝ) =
          (symmGaspBigPrecompServers K L T : ℝ) -
            δ * (symmGaspBigPrecompServers K L T : ℝ) := by ring
      _ = (symmGaspBigPrecompServers K L T : ℝ) - (T : ℝ) := by rw [← hδ]
      _ = 2 * (K : ℝ) * L - (max K L : ℝ) := by linarith [hN_cast]
  have hKL_real : (max K L : ℝ) ≤ (K : ℝ) * (L : ℝ) := by exact_mod_cast hM_le_KL
  have hM_pos : (2 : ℝ) ≤ (max K L : ℝ) := by
    exact_mod_cast le_trans hm (le_trans (Nat.min_le_left K L) (Nat.le_max_left K L))
  have h_rhs_pos : 0 < 2 * (K : ℝ) * (L : ℝ) - (max K L : ℝ) := by linarith
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hN_pos : 0 < (symmGaspBigPrecompServers K L T : ℝ) := by linarith [hN_cast]
  have hδ_lt : δ < 1 := by
    by_contra h_ge
    push Not at h_ge
    have h_nonpos : (1 - δ) * (symmGaspBigPrecompServers K L T : ℝ) ≤ 0 := by nlinarith
    linarith
  have h1mδ_ne : 1 - δ ≠ 0 := by linarith
  have hN_div : (symmGaspBigPrecompServers K L T : ℝ) =
      (2 * (K : ℝ) * L - (max K L : ℝ)) / (1 - δ) := by
    field_simp [h1mδ_ne]
    linarith [h_eq]
  exact ⟨h_eq, hN_div, hδ_lt⟩

/-- Section 4.1 (unsymmetrized precomputation): in the regime `1 ≤ K`, `2 ≤ L`, `K ≤ T`,
`N_{\text{big}}^{\text{pre}} = 2KL - K + T`; hence `T = δ * N_{\text{big}}^{\text{pre}}`
yields `(1 - δ) N_{\text{big}}^{\text{pre}} = 2KL - K`,
`N_{\text{big}}^{\text{pre}} = (2KL - K) / (1 - δ)`, and `δ < 1`. -/
theorem collusionTolerance_withPrecomp {K L T : ℕ} (hK : 1 ≤ K) (hL : 2 ≤ L) (hKT : K ≤ T)
    {δ : ℝ} (hδ : (T : ℝ) = δ * (gaspBigPrecompServers K L T : ℝ)) :
    (1 - δ) * (gaspBigPrecompServers K L T : ℝ) = 2 * (K : ℝ) * L - (K : ℝ) ∧
      (gaspBigPrecompServers K L T : ℝ) = (2 * (K : ℝ) * L - (K : ℝ)) / (1 - δ) ∧
      δ < 1 := by
  have hT1 : 1 ≤ T := le_trans hK hKT
  have hL1 : 1 ≤ L := le_trans (by omega) hL
  have hK_le_2KL : K ≤ 2 * K * L := by
    calc
      K = K * 1 := (Nat.mul_one K).symm
      _ ≤ K * (2 * L) := Nat.mul_le_mul_left K (by omega)
      _ = 2 * K * L := by ring
  have hN_eq : gaspBigPrecompServers K L T = 2 * K * L - K + T := by
    rw [gaspBigPrecompServers_eq hK hL1 hT1, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    by_cases hTK : T ≤ K
    · have hTeqK : T = K := le_antisymm hTK hKT
      subst hTeqK
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
      have hTL_ge : T ≤ T * L := by nlinarith
      have hcomm : L * T = T * L := Nat.mul_comm L T
      have h2TL : 2 * T * L = T * L + T * L := by ring
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hTK)]
  have hN_cast : (gaspBigPrecompServers K L T : ℝ) =
      2 * (K : ℝ) * (L : ℝ) - (K : ℝ) + (T : ℝ) := by
    rw [hN_eq, Nat.cast_add, Nat.cast_sub hK_le_2KL, Nat.cast_mul, Nat.cast_mul]
    push_cast
    ring
  have h_eq : (1 - δ) * (gaspBigPrecompServers K L T : ℝ) = 2 * (K : ℝ) * L - (K : ℝ) := by
    calc
      (1 - δ) * (gaspBigPrecompServers K L T : ℝ) =
          (gaspBigPrecompServers K L T : ℝ) - δ * (gaspBigPrecompServers K L T : ℝ) := by ring
      _ = (gaspBigPrecompServers K L T : ℝ) - (T : ℝ) := by rw [← hδ]
      _ = 2 * (K : ℝ) * L - (K : ℝ) := by linarith [hN_cast]
  have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have h_rhs_pos : 0 < 2 * (K : ℝ) * (L : ℝ) - (K : ℝ) := by nlinarith
  have hN_pos : 0 < (gaspBigPrecompServers K L T : ℝ) := by linarith [hN_cast]
  have hδ_lt : δ < 1 := by
    by_contra h_ge
    push Not at h_ge
    have h_nonpos : (1 - δ) * (gaspBigPrecompServers K L T : ℝ) ≤ 0 := by nlinarith
    linarith
  have h1mδ_ne : 1 - δ ≠ 0 := by linarith
  have hN_div : (gaspBigPrecompServers K L T : ℝ) =
      (2 * (K : ℝ) * L - (K : ℝ)) / (1 - δ) := by
    field_simp [h1mδ_ne]
    linarith [h_eq]
  exact ⟨h_eq, hN_div, hδ_lt⟩

/-- Concrete `60%` collusion witness (Section 4.1): at `(K, L, T) = (2, 2, 9)` and
`δ = 3 / 5 > 1 / 2`, we have `\widehat{N}_{\text{big}}^{\text{pre}} = 15`,
`(9 : ℝ) = (3 / 5) * 15`, and `15 = (2 * 2 * 2 - 2) / (1 - 3 / 5)`. -/
theorem collusionTolerance_withPrecomp_sixty_percent :
    (2 : ℕ) ≤ min 2 2 ∧ max 2 2 ≤ 9 ∧
      symmGaspBigPrecompServers 2 2 9 = 15 ∧
      (9 : ℝ) = (3 / 5 : ℝ) * (symmGaspBigPrecompServers 2 2 9 : ℝ) ∧
      (symmGaspBigPrecompServers 2 2 9 : ℝ) =
        (2 * (2 : ℝ) * 2 - (max 2 2 : ℕ)) / (1 - (3 / 5 : ℝ)) := by
  have hN : symmGaspBigPrecompServers 2 2 9 = 15 := by
    rw [symmGaspBigPrecompServers_of_max_le (by omega) (by omega) (by omega) (by decide)
      (by decide)]
    decide
  rw [hN]
  refine ⟨by decide, by decide, rfl, ?_, ?_⟩
  · norm_num
  · norm_num

/-! ### Section 4.2: Complexity Setting and Time Complexity Components -/

/-- Parameter regime of Section 4.2 (`main.tex:493-509`) for `n × n` matrices with partitioning
`K = L = Θ(n^ε)` (`ε ∈ [0, 1]`) and matrix multiplication exponent `ω ≥ 2`. -/
structure SDMMComplexitySetting where
  /-- Partitioning exponent `ε ∈ [0, 1]`. -/
  ε : ℝ
  /-- Nonnegativity of `ε`. -/
  hε0 : 0 ≤ ε
  /-- Upper bound `ε ≤ 1`. -/
  hε1 : ε ≤ 1
  /-- Matrix multiplication exponent `ω ≥ 2`. -/
  ω : ℝ
  /-- Lower bound `ω ≥ 2`. -/
  hω : 2 ≤ ω
  /-- Number of row/column blocks `K(n) = L(n)` as a function of matrix dimension `n`. -/
  K : ℕ → ℕ
  /-- At least one block for every `n ≥ 1`. -/
  hK_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ K n
  /-- At most `n` blocks for every `n ≥ 1`. -/
  hK_le : ∀ n : ℕ, 1 ≤ n → K n ≤ n
  /-- Lower scaling constant `c₁ > 0`. -/
  c₁ : ℝ
  /-- Upper scaling constant `c₂ > 0`. -/
  c₂ : ℝ
  /-- Positivity of `c₁`. -/
  hc₁ : 0 < c₁
  /-- Positivity of `c₂`. -/
  hc₂ : 0 < c₂
  /-- Asymptotic scaling `c₁ n^ε ≤ K(n) ≤ c₂ n^ε` for all `n ≥ 1`. -/
  hK_bound : ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ ε ≤ (K n : ℝ) ∧ (K n : ℝ) ≤ c₂ * (n : ℝ) ^ ε

/-- Canonical constructive instantiation `K(n) = max 1 ⌊n^ε⌋₊` of `SDMMComplexitySetting` for any
`ε ∈ [0, 1]` and `ω ≥ 2`. -/
@[expose] noncomputable def canonicalSDMMSetting (ε ω : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hω : 2 ≤ ω) : SDMMComplexitySetting where
  ε := ε
  hε0 := hε0
  hε1 := hε1
  ω := ω
  hω := hω
  K := fun n ↦ max 1 ⌊(n : ℝ) ^ ε⌋₊
  hK_pos := fun _ _ ↦ le_max_left 1 _
  hK_le := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrpow_le : (n : ℝ) ^ ε ≤ (n : ℝ) := by
      calc
        (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hε1
        _ = (n : ℝ) := Real.rpow_one (n : ℝ)
    have hfloor_le : ⌊(n : ℝ) ^ ε⌋₊ ≤ n := Nat.floor_le_of_le hrpow_le
    exact max_le hn hfloor_le
  c₁ := 1 / 2
  c₂ := 1
  hc₁ := by norm_num
  hc₂ := by norm_num
  hK_bound := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hone_le_rpow : ((1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
      simpa using Real.one_le_rpow hn1 hε0
    have hfloor_ge_one : 1 ≤ ⌊(n : ℝ) ^ ε⌋₊ := Nat.le_floor hone_le_rpow
    have hmax_eq : max 1 ⌊(n : ℝ) ^ ε⌋₊ = ⌊(n : ℝ) ^ ε⌋₊ := max_eq_right hfloor_ge_one
    rw [hmax_eq]
    have hfloor_le : (⌊(n : ℝ) ^ ε⌋₊ : ℝ) ≤ (n : ℝ) ^ ε := Nat.floor_le (by positivity)
    have hlt_succ : (n : ℝ) ^ ε < (⌊(n : ℝ) ^ ε⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfloor_real : (1 : ℝ) ≤ (⌊(n : ℝ) ^ ε⌋₊ : ℝ) := by exact_mod_cast hfloor_ge_one
    refine ⟨?_, ?_⟩
    · linarith
    · linarith

/-- Evaluation lemma for `(canonicalSDMMSetting ε ω hε0 hε1 hω).ε`. -/
@[simp]
theorem canonicalSDMMSetting_ε (ε ω : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω : 2 ≤ ω) :
    (canonicalSDMMSetting ε ω hε0 hε1 hω).ε = ε :=
  rfl

/-- Evaluation lemma for `(canonicalSDMMSetting ε ω hε0 hε1 hω).ω`. -/
@[simp]
theorem canonicalSDMMSetting_ω (ε ω : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω : 2 ≤ ω) :
    (canonicalSDMMSetting ε ω hε0 hε1 hω).ω = ω :=
  rfl

/-- Evaluation lemma for `(canonicalSDMMSetting ε ω hε0 hε1 hω).K`. -/
@[simp]
theorem canonicalSDMMSetting_K (ε ω : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω : 2 ≤ ω) (n : ℕ) :
    (canonicalSDMMSetting ε ω hε0 hε1 hω).K n = max 1 ⌊(n : ℝ) ^ ε⌋₊ :=
  rfl

/-- Per-server computation time `K(n) * ⌈n / K(n)⌉^ω` for multiplying `K(n)` pairs of
`⌈n / K(n)⌉ × ⌈n / K(n)⌉` submatrices. -/
@[expose] noncomputable def serverComputeTime (S : SDMMComplexitySetting) (n : ℕ) : ℝ :=
  (S.K n : ℝ) * ((Nat.ceil ((n : ℝ) / (S.K n : ℝ)) : ℝ) ^ S.ω)

/-- Unfolding lemma for `serverComputeTime`. -/
theorem serverComputeTime_def (S : SDMMComplexitySetting) (n : ℕ) :
    serverComputeTime S n = (S.K n : ℝ) * ((Nat.ceil ((n : ℝ) / (S.K n : ℝ)) : ℝ) ^ S.ω) :=
  rfl

/-- Upload communication time `N * (n^2 / K)` for transmitting encoded submatrices to `N`
servers. -/
@[expose] noncomputable def uploadTime (N K n : ℕ) : ℝ :=
  (N : ℝ) * ((n : ℝ) ^ 2 / (K : ℝ))

/-- Unfolding lemma for `uploadTime`. -/
theorem uploadTime_def (N K n : ℕ) :
    uploadTime N K n = (N : ℝ) * ((n : ℝ) ^ 2 / (K : ℝ)) :=
  rfl

/-- Download communication time `N * (n^2 / K^2)` for receiving `N` server responses. -/
@[expose] noncomputable def downloadTime (N K n : ℕ) : ℝ :=
  (N : ℝ) * ((n : ℝ) ^ 2 / ((K : ℝ) ^ 2))

/-- Unfolding lemma for `downloadTime`. -/
theorem downloadTime_def (N K n : ℕ) :
    downloadTime N K n = (N : ℝ) * ((n : ℝ) ^ 2 / ((K : ℝ) ^ 2)) :=
  rfl

/-- User decoding time `N^2 * (n^2 / K^2)` for interpolating `K^2` product blocks from `N`
server evaluations. -/
@[expose] noncomputable def decodeTime (N K n : ℕ) : ℝ :=
  ((N : ℝ) ^ 2) * ((n : ℝ) ^ 2 / ((K : ℝ) ^ 2))

/-- Unfolding lemma for `decodeTime`. -/
theorem decodeTime_def (N K n : ℕ) :
    decodeTime N K n = ((N : ℝ) ^ 2) * ((n : ℝ) ^ 2 / ((K : ℝ) ^ 2)) :=
  rfl

/-- User encoding time `(K + T) * N * (n^2 / K)` without precomputation. -/
@[expose] noncomputable def encodeTimeNoPrecomp (N K T n : ℕ) : ℝ :=
  ((K + T : ℕ) : ℝ) * (N : ℝ) * ((n : ℝ) ^ 2 / (K : ℝ))

/-- Unfolding lemma for `encodeTimeNoPrecomp`. -/
theorem encodeTimeNoPrecomp_def (N K T n : ℕ) :
    encodeTimeNoPrecomp N K T n = ((K + T : ℕ) : ℝ) * (N : ℝ) * ((n : ℝ) ^ 2 / (K : ℝ)) :=
  rfl

/-- Online user encoding time `K * N * (n^2 / K)` with precomputation (where random evaluations
are precomputed offline). -/
@[expose] noncomputable def encodeTimeWithPrecomp (N K n : ℕ) : ℝ :=
  (K : ℝ) * (N : ℝ) * ((n : ℝ) ^ 2 / (K : ℝ))

/-- Unfolding lemma for `encodeTimeWithPrecomp`. -/
theorem encodeTimeWithPrecomp_def (N K n : ℕ) :
    encodeTimeWithPrecomp N K n = (K : ℝ) * (N : ℝ) * ((n : ℝ) ^ 2 / (K : ℝ)) :=
  rfl

/-- Total time complexity without precomputation, summing server computation, upload, download,
decoding, and encoding times. -/
@[expose] noncomputable def totalTimeNoPrecomp (S : SDMMComplexitySetting) (N T : ℕ → ℕ)
    (n : ℕ) : ℝ :=
  serverComputeTime S n + uploadTime (N n) (S.K n) n + downloadTime (N n) (S.K n) n +
    decodeTime (N n) (S.K n) n + encodeTimeNoPrecomp (N n) (S.K n) (T n) n

/-- Unfolding lemma for `totalTimeNoPrecomp`. -/
theorem totalTimeNoPrecomp_def (S : SDMMComplexitySetting) (N T : ℕ → ℕ) (n : ℕ) :
    totalTimeNoPrecomp S N T n =
      serverComputeTime S n + uploadTime (N n) (S.K n) n + downloadTime (N n) (S.K n) n +
        decodeTime (N n) (S.K n) n + encodeTimeNoPrecomp (N n) (S.K n) (T n) n :=
  rfl

/-- Total online time complexity with precomputation, summing server computation, upload,
download, decoding, and online encoding times. -/
@[expose] noncomputable def totalTimeWithPrecomp (S : SDMMComplexitySetting) (N : ℕ → ℕ)
    (n : ℕ) : ℝ :=
  serverComputeTime S n + uploadTime (N n) (S.K n) n + downloadTime (N n) (S.K n) n +
    decodeTime (N n) (S.K n) n + encodeTimeWithPrecomp (N n) (S.K n) n

/-- Unfolding lemma for `totalTimeWithPrecomp`. -/
theorem totalTimeWithPrecomp_def (S : SDMMComplexitySetting) (N : ℕ → ℕ) (n : ℕ) :
    totalTimeWithPrecomp S N n =
      serverComputeTime S n + uploadTime (N n) (S.K n) n + downloadTime (N n) (S.K n) n +
        decodeTime (N n) (S.K n) n + encodeTimeWithPrecomp (N n) (S.K n) n :=
  rfl

/-! ### Section 4.2: Theorems 5 and 6 and Corollaries 1 and 2 -/

private lemma serverComputeTime_nonneg (S : SDMMComplexitySetting) (n : ℕ) :
    0 ≤ serverComputeTime S n := by
  rw [serverComputeTime_def]
  positivity

private lemma serverComputeTime_bound (S : SDMMComplexitySetting) {n : ℕ} (hn : 1 ≤ n) :
    serverComputeTime S n ≤
      (S.c₂ * (2 * S.c₁⁻¹) ^ S.ω) * (n : ℝ) ^ (S.ε + S.ω - S.ε * S.ω) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hK_pos_nat : 1 ≤ S.K n := S.hK_pos n hn
  have hK_le_nat : S.K n ≤ n := S.hK_le n hn
  have hK_pos : (0 : ℝ) < (S.K n : ℝ) := by exact_mod_cast (by omega : 0 < S.K n)
  have hK_le : (S.K n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hK_le_nat
  have h_one_le_div : (1 : ℝ) ≤ (n : ℝ) / (S.K n : ℝ) := (one_le_div hK_pos).mpr hK_le
  have hceil_lt : (Nat.ceil ((n : ℝ) / (S.K n : ℝ)) : ℝ) < (n : ℝ) / (S.K n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hceil_le_two_div :
      (Nat.ceil ((n : ℝ) / (S.K n : ℝ)) : ℝ) ≤ 2 * ((n : ℝ) / (S.K n : ℝ)) := by
    linarith
  have hK_lo : S.c₁ * (n : ℝ) ^ S.ε ≤ (S.K n : ℝ) := (S.hK_bound n hn).1
  have hK_hi : (S.K n : ℝ) ≤ S.c₂ * (n : ℝ) ^ S.ε := (S.hK_bound n hn).2
  have hc₁ : 0 < S.c₁ := S.hc₁
  have hc₂ : 0 < S.c₂ := S.hc₂
  have hrpow_pos : 0 < (n : ℝ) ^ S.ε := Real.rpow_pos_of_pos hn_pos S.ε
  have hdiv_le : (n : ℝ) / (S.K n : ℝ) ≤ S.c₁⁻¹ * (n : ℝ) ^ (1 - S.ε) := by
    calc
      (n : ℝ) / (S.K n : ℝ) ≤ (n : ℝ) / (S.c₁ * (n : ℝ) ^ S.ε) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) hK_lo
      _ = S.c₁⁻¹ * ((n : ℝ) / (n : ℝ) ^ S.ε) := by ring
      _ = S.c₁⁻¹ * ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ S.ε) := by rw [Real.rpow_one]
      _ = S.c₁⁻¹ * (n : ℝ) ^ (1 - S.ε) := by rw [← Real.rpow_sub hn_pos]
  have hceil_bound : (Nat.ceil ((n : ℝ) / (S.K n : ℝ)) : ℝ) ≤
      (2 * S.c₁⁻¹) * (n : ℝ) ^ (1 - S.ε) := by
    calc
      (Nat.ceil ((n : ℝ) / (S.K n : ℝ)) : ℝ) ≤ 2 * ((n : ℝ) / (S.K n : ℝ)) := hceil_le_two_div
      _ ≤ 2 * (S.c₁⁻¹ * (n : ℝ) ^ (1 - S.ε)) := by linarith
      _ = (2 * S.c₁⁻¹) * (n : ℝ) ^ (1 - S.ε) := by ring
  have hω_nonneg : 0 ≤ S.ω := by linarith [S.hω]
  have hrpow_ceil : ((Nat.ceil ((n : ℝ) / (S.K n : ℝ)) : ℝ) ^ S.ω) ≤
      ((2 * S.c₁⁻¹) * (n : ℝ) ^ (1 - S.ε)) ^ S.ω :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hceil_bound hω_nonneg
  have hrpow_prod : ((2 * S.c₁⁻¹) * (n : ℝ) ^ (1 - S.ε)) ^ S.ω =
      (2 * S.c₁⁻¹) ^ S.ω * (n : ℝ) ^ (S.ω - S.ε * S.ω) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le]
    congr 2
    ring
  rw [serverComputeTime_def]
  calc
    (S.K n : ℝ) * ((Nat.ceil ((n : ℝ) / (S.K n : ℝ)) : ℝ) ^ S.ω) ≤
        (S.c₂ * (n : ℝ) ^ S.ε) * ((2 * S.c₁⁻¹) ^ S.ω * (n : ℝ) ^ (S.ω - S.ε * S.ω)) := by
      rw [← hrpow_prod]
      exact mul_le_mul hK_hi hrpow_ceil (by positivity) (by positivity)
    _ = (S.c₂ * (2 * S.c₁⁻¹) ^ S.ω) * ((n : ℝ) ^ S.ε * (n : ℝ) ^ (S.ω - S.ε * S.ω)) := by
      ring
    _ = (S.c₂ * (2 * S.c₁⁻¹) ^ S.ω) * (n : ℝ) ^ (S.ε + (S.ω - S.ε * S.ω)) := by
      rw [← Real.rpow_add hn_pos]
    _ = (S.c₂ * (2 * S.c₁⁻¹) ^ S.ω) * (n : ℝ) ^ (S.ε + S.ω - S.ε * S.ω) := by
      ring_nf

/-- Theorem 5 (`\label{thm:complexity_no_precomp}`): under the Section 4.2 setting, if
`T(n) ≤ δ N(n)` with `δ ∈ [0, 1/2)` and
`N(n) = gaspNoPrecompServers (S.K n) (S.K n) (T n) (min (S.K n) (T n))`, then the total time
complexity of `\mathsf{GASP}_{\text{big}}` without precomputation is
`O(n^{\max\{\varepsilon + \omega - \varepsilon\omega, 2 + 3\varepsilon\}})`. -/
theorem complexity_noPrecomp_isBigO (S : SDMMComplexitySetting) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) {T N : ℕ → ℕ}
    (hN : ∀ n ≥ 1, N n = gaspNoPrecompServers (S.K n) (S.K n) (T n) (min (S.K n) (T n)))
    (hT : ∀ n ≥ 1, (T n : ℝ) ≤ δ * (N n : ℝ)) :
    (totalTimeNoPrecomp S N T) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ max (S.ε + S.ω - S.ε * S.ω) (2 + 3 * S.ε)) := by
  let cN : ℝ := 2 / (1 - 2 * δ)
  let cT : ℝ := 2 * δ / (1 - 2 * δ)
  let C : ℝ := S.c₂ * (2 * S.c₁⁻¹) ^ S.ω + cN * S.c₂ + cN + cN ^ 2 * S.c₂ ^ 2 +
    (1 + cT) * cN * S.c₂ ^ 3
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hK_pos_nat : 1 ≤ S.K n := S.hK_pos n hn
  have hK_one : (1 : ℝ) ≤ (S.K n : ℝ) := by exact_mod_cast hK_pos_nat
  have hK_pos : (0 : ℝ) < (S.K n : ℝ) := by linarith
  have hK_hi : (S.K n : ℝ) ≤ S.c₂ * (n : ℝ) ^ S.ε := (S.hK_bound n hn).2
  have hc₂ : 0 < S.c₂ := S.hc₂
  have hε0 : 0 ≤ S.ε := S.hε0
  have h1m2δ : 0 < 1 - 2 * δ := by linarith
  have hN_nat_le : N n ≤ 2 * S.K n * S.K n + 2 * T n - 1 := by
    rw [hN n hn]
    exact gaspNoPrecompServers_big_le hK_pos_nat hK_pos_nat
  have hN_cast : (N n : ℝ) ≤ 2 * (S.K n : ℝ) ^ 2 + 2 * (T n : ℝ) - 1 := by
    have hsub_le : 1 ≤ 2 * S.K n * S.K n + 2 * T n := by nlinarith
    have hN_real : (N n : ℝ) ≤ ((2 * S.K n * S.K n + 2 * T n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hN_nat_le
    rw [Nat.cast_sub hsub_le, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hN_real
    push_cast at hN_real
    linarith
  have hTn_le : (T n : ℝ) ≤ δ * (N n : ℝ) := hT n hn
  have hN_le_K2 : (N n : ℝ) ≤ cN * (S.K n : ℝ) ^ 2 := by
    have h1 : (1 - 2 * δ) * (N n : ℝ) ≤ 2 * (S.K n : ℝ) ^ 2 := by linarith [hN_cast, hTn_le]
    calc
      (N n : ℝ) = ((1 - 2 * δ) * (N n : ℝ)) / (1 - 2 * δ) := by
        field_simp [h1m2δ.ne']
      _ ≤ (2 * (S.K n : ℝ) ^ 2) / (1 - 2 * δ) :=
        div_le_div_of_nonneg_right h1 h1m2δ.le
      _ = cN * (S.K n : ℝ) ^ 2 := by simp only [cN]; ring
  have hT_le_K2 : (T n : ℝ) ≤ cT * (S.K n : ℝ) ^ 2 := by
    calc
      (T n : ℝ) ≤ δ * (N n : ℝ) := hTn_le
      _ ≤ δ * (cN * (S.K n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hN_le_K2 hδ0
      _ = cT * (S.K n : ℝ) ^ 2 := by simp only [cN, cT]; ring
  have hK2_le : (S.K n : ℝ) ^ 2 ≤ S.c₂ ^ 2 * (n : ℝ) ^ (2 * S.ε) := by
    have hrpow2 : ((n : ℝ) ^ S.ε) ^ (2 : ℕ) = (n : ℝ) ^ (2 * S.ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      push_cast
      ring_nf
    calc
      (S.K n : ℝ) ^ 2 ≤ (S.c₂ * (n : ℝ) ^ S.ε) ^ 2 := by gcongr
      _ = S.c₂ ^ 2 * ((n : ℝ) ^ S.ε) ^ (2 : ℕ) := by ring
      _ = S.c₂ ^ 2 * (n : ℝ) ^ (2 * S.ε) := by rw [hrpow2]
  have hK3_le : (S.K n : ℝ) ^ 3 ≤ S.c₂ ^ 3 * (n : ℝ) ^ (3 * S.ε) := by
    have hrpow3 : ((n : ℝ) ^ S.ε) ^ (3 : ℕ) = (n : ℝ) ^ (3 * S.ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      push_cast
      ring_nf
    calc
      (S.K n : ℝ) ^ 3 ≤ (S.c₂ * (n : ℝ) ^ S.ε) ^ 3 := by gcongr
      _ = S.c₂ ^ 3 * ((n : ℝ) ^ S.ε) ^ (3 : ℕ) := by ring
      _ = S.c₂ ^ 3 * (n : ℝ) ^ (3 * S.ε) := by rw [hrpow3]
  have h_up : uploadTime (N n) (S.K n) n ≤ (cN * S.c₂) * (n : ℝ) ^ (2 + 3 * S.ε) := by
    rw [uploadTime_def]
    calc
      (N n : ℝ) * ((n : ℝ) ^ 2 / (S.K n : ℝ)) ≤
          (cN * (S.K n : ℝ) ^ 2) * ((n : ℝ) ^ 2 / (S.K n : ℝ)) := by
        gcongr
      _ = cN * (S.K n : ℝ) * (n : ℝ) ^ 2 := by field_simp [hK_pos.ne']
      _ ≤ cN * (S.c₂ * (n : ℝ) ^ S.ε) * (n : ℝ) ^ 2 := by gcongr
      _ = (cN * S.c₂) * ((n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ S.ε) := by ring
      _ = (cN * S.c₂) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ S.ε) := by norm_cast
      _ = (cN * S.c₂) * (n : ℝ) ^ (2 + S.ε) := by rw [← Real.rpow_add hn_pos]
      _ ≤ (cN * S.c₂) * (n : ℝ) ^ (2 + 3 * S.ε) := by
        gcongr
        linarith
  have h_down : downloadTime (N n) (S.K n) n ≤ cN * (n : ℝ) ^ (2 + 3 * S.ε) := by
    rw [downloadTime_def]
    calc
      (N n : ℝ) * ((n : ℝ) ^ 2 / (S.K n : ℝ) ^ 2) ≤
          (cN * (S.K n : ℝ) ^ 2) * ((n : ℝ) ^ 2 / (S.K n : ℝ) ^ 2) := by
        gcongr
      _ = cN * (n : ℝ) ^ (2 : ℕ) := by field_simp [hK_pos.ne']
      _ = cN * (n : ℝ) ^ (2 : ℝ) := by norm_cast
      _ ≤ cN * (n : ℝ) ^ (2 + 3 * S.ε) := by
        gcongr
        linarith
  have h_dec : decodeTime (N n) (S.K n) n ≤ (cN ^ 2 * S.c₂ ^ 2) * (n : ℝ) ^ (2 + 3 * S.ε) := by
    rw [decodeTime_def]
    calc
      (N n : ℝ) ^ 2 * ((n : ℝ) ^ 2 / (S.K n : ℝ) ^ 2) ≤
          (cN * (S.K n : ℝ) ^ 2) ^ 2 * ((n : ℝ) ^ 2 / (S.K n : ℝ) ^ 2) := by
        gcongr
      _ = cN ^ 2 * (S.K n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by field_simp [hK_pos.ne']
      _ ≤ cN ^ 2 * (S.c₂ ^ 2 * (n : ℝ) ^ (2 * S.ε)) * (n : ℝ) ^ 2 := by gcongr
      _ = (cN ^ 2 * S.c₂ ^ 2) * ((n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (2 * S.ε)) := by ring
      _ = (cN ^ 2 * S.c₂ ^ 2) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (2 * S.ε)) := by norm_cast
      _ = (cN ^ 2 * S.c₂ ^ 2) * (n : ℝ) ^ (2 + 2 * S.ε) := by rw [← Real.rpow_add hn_pos]
      _ ≤ (cN ^ 2 * S.c₂ ^ 2) * (n : ℝ) ^ (2 + 3 * S.ε) := by
        gcongr
        linarith
  have hKT_le : ((S.K n + T n : ℕ) : ℝ) ≤ (1 + cT) * (S.K n : ℝ) ^ 2 := by
    rw [Nat.cast_add]
    have hK_le_K2 : (S.K n : ℝ) ≤ (S.K n : ℝ) ^ 2 := by nlinarith
    linarith [hT_le_K2]
  have h_enc : encodeTimeNoPrecomp (N n) (S.K n) (T n) n ≤
      ((1 + cT) * cN * S.c₂ ^ 3) * (n : ℝ) ^ (2 + 3 * S.ε) := by
    rw [encodeTimeNoPrecomp_def]
    calc
      ((S.K n + T n : ℕ) : ℝ) * (N n : ℝ) * ((n : ℝ) ^ 2 / (S.K n : ℝ)) ≤
          ((1 + cT) * (S.K n : ℝ) ^ 2) * (cN * (S.K n : ℝ) ^ 2) *
            ((n : ℝ) ^ 2 / (S.K n : ℝ)) := by
        gcongr
      _ = (1 + cT) * cN * (S.K n : ℝ) ^ 3 * (n : ℝ) ^ 2 := by field_simp [hK_pos.ne']
      _ ≤ (1 + cT) * cN * (S.c₂ ^ 3 * (n : ℝ) ^ (3 * S.ε)) * (n : ℝ) ^ 2 := by gcongr
      _ = ((1 + cT) * cN * S.c₂ ^ 3) * ((n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (3 * S.ε)) := by ring
      _ = ((1 + cT) * cN * S.c₂ ^ 3) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (3 * S.ε)) := by norm_cast
      _ = ((1 + cT) * cN * S.c₂ ^ 3) * (n : ℝ) ^ (2 + 3 * S.ε) := by rw [← Real.rpow_add hn_pos]
  let M_exp : ℝ := max (S.ε + S.ω - S.ε * S.ω) (2 + 3 * S.ε)
  have h_pow1 : (n : ℝ) ^ (S.ε + S.ω - S.ε * S.ω) ≤ (n : ℝ) ^ M_exp :=
    Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)
  have h_pow2 : (n : ℝ) ^ (2 + 3 * S.ε) ≤ (n : ℝ) ^ M_exp :=
    Real.rpow_le_rpow_of_exponent_le hn1 (le_max_right _ _)
  have h_comp := serverComputeTime_bound S hn
  have h_tot_nonneg : 0 ≤ totalTimeNoPrecomp S N T n := by
    rw [totalTimeNoPrecomp_def, uploadTime_def, downloadTime_def, decodeTime_def,
      encodeTimeNoPrecomp_def]
    have := serverComputeTime_nonneg S n
    positivity
  have hc₁ : 0 < S.c₁ := S.hc₁
  have h_tot_le : totalTimeNoPrecomp S N T n ≤ C * (n : ℝ) ^ M_exp := by
    rw [totalTimeNoPrecomp_def]
    have hc1_term : 0 ≤ S.c₂ * (2 * S.c₁⁻¹) ^ S.ω := by positivity
    have hc2_term : 0 ≤ cN * S.c₂ := by positivity
    have hc3_term : 0 ≤ cN := by positivity
    have hc4_term : 0 ≤ cN ^ 2 * S.c₂ ^ 2 := by positivity
    have hc5_term : 0 ≤ (1 + cT) * cN * S.c₂ ^ 3 := by positivity
    have h1 : S.c₂ * (2 * S.c₁⁻¹) ^ S.ω * (n : ℝ) ^ (S.ε + S.ω - S.ε * S.ω) ≤
        S.c₂ * (2 * S.c₁⁻¹) ^ S.ω * (n : ℝ) ^ M_exp :=
      mul_le_mul_of_nonneg_left h_pow1 hc1_term
    have h2 : cN * S.c₂ * (n : ℝ) ^ (2 + 3 * S.ε) ≤ cN * S.c₂ * (n : ℝ) ^ M_exp :=
      mul_le_mul_of_nonneg_left h_pow2 hc2_term
    have h3 : cN * (n : ℝ) ^ (2 + 3 * S.ε) ≤ cN * (n : ℝ) ^ M_exp :=
      mul_le_mul_of_nonneg_left h_pow2 hc3_term
    have h4 : cN ^ 2 * S.c₂ ^ 2 * (n : ℝ) ^ (2 + 3 * S.ε) ≤
        cN ^ 2 * S.c₂ ^ 2 * (n : ℝ) ^ M_exp :=
      mul_le_mul_of_nonneg_left h_pow2 hc4_term
    have h5 : (1 + cT) * cN * S.c₂ ^ 3 * (n : ℝ) ^ (2 + 3 * S.ε) ≤
        (1 + cT) * cN * S.c₂ ^ 3 * (n : ℝ) ^ M_exp :=
      mul_le_mul_of_nonneg_left h_pow2 hc5_term
    dsimp only [C]
    linarith
  have h_pow_nonneg : 0 ≤ (n : ℝ) ^ M_exp := by positivity
  rw [Real.norm_of_nonneg h_tot_nonneg, Real.norm_of_nonneg h_pow_nonneg]
  exact h_tot_le

/-- Corollary 1 (exponent optimization): for any `ω ≥ 2`, the exponent
`max (ε + ω - εω) (2 + 3ε)` over `ε ∈ [0, 1]` is minimized at `ε* = (ω - 2) / (ω + 2)`, where it
equals `5 - 12 / (ω + 2)` (and `2.6` when `ω = 3`). -/
theorem optimal_complexity_noPrecomp_exponent {ω : ℝ} (hω : 2 ≤ ω) :
    let ε_opt := (ω - 2) / (ω + 2)
    (0 ≤ ε_opt ∧ ε_opt ≤ 1) ∧
    max (ε_opt + ω - ε_opt * ω) (2 + 3 * ε_opt) = 5 - 12 / (ω + 2) ∧
    (∀ ε ∈ Set.Icc (0 : ℝ) 1, 5 - 12 / (ω + 2) ≤ max (ε + ω - ε * ω) (2 + 3 * ε)) ∧
    (ω = 3 → 5 - 12 / (ω + 2) = 2.6) := by
  intro ε_opt
  have hω2_pos : 0 < ω + 2 := by linarith
  have h_bounds : 0 ≤ ε_opt ∧ ε_opt ≤ 1 := by
    refine ⟨div_nonneg (by linarith) hω2_pos.le, ?_⟩
    rw [div_le_one hω2_pos]
    linarith
  have h_val1 : ε_opt + ω - ε_opt * ω = 5 - 12 / (ω + 2) := by
    dsimp only [ε_opt]
    field_simp [hω2_pos.ne']
    ring
  have h_val2 : 2 + 3 * ε_opt = 5 - 12 / (ω + 2) := by
    dsimp only [ε_opt]
    field_simp [hω2_pos.ne']
    ring
  have h_max_eq : max (ε_opt + ω - ε_opt * ω) (2 + 3 * ε_opt) = 5 - 12 / (ω + 2) := by
    rw [h_val1, h_val2, max_self]
  refine ⟨h_bounds, h_max_eq, ?_, ?_⟩
  · intro ε _
    rcases le_total ε ε_opt with hle | hge
    · apply le_max_of_le_left
      rw [← h_val1]
      nlinarith
    · apply le_max_of_le_right
      rw [← h_val2]
      linarith
  · intro hω3
    rw [hω3]
    norm_num

/-- Corollary 1: under the Section 4.2 setting at `S.ε = (S.ω - 2) / (S.ω + 2)`, the total time
complexity of `\mathsf{GASP}_{\text{big}}` without precomputation is
`O(n^{5 - 12 / (S.ω + 2)})`. -/
theorem complexity_noPrecomp_optimal_isBigO (S : SDMMComplexitySetting)
    (hε : S.ε = (S.ω - 2) / (S.ω + 2)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    {T N : ℕ → ℕ}
    (hN : ∀ n ≥ 1, N n = gaspNoPrecompServers (S.K n) (S.K n) (T n) (min (S.K n) (T n)))
    (hT : ∀ n ≥ 1, (T n : ℝ) ≤ δ * (N n : ℝ)) :
    (totalTimeNoPrecomp S N T) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (5 - 12 / (S.ω + 2))) := by
  have hexp := (optimal_complexity_noPrecomp_exponent S.hω).2.1
  have hbig := complexity_noPrecomp_isBigO S hδ0 hδ1 hN hT
  rw [hε, hexp] at hbig
  exact hbig

/-- Specialization of Corollary 1 to standard matrix multiplication (`S.ω = 3`): the total time
complexity without precomputation is `O(n^{2.6})`. -/
theorem complexity_noPrecomp_omega3_isBigO (S : SDMMComplexitySetting) (hω : S.ω = 3)
    (hε : S.ε = (S.ω - 2) / (S.ω + 2)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    {T N : ℕ → ℕ}
    (hN : ∀ n ≥ 1, N n = gaspNoPrecompServers (S.K n) (S.K n) (T n) (min (S.K n) (T n)))
    (hT : ∀ n ≥ 1, (T n : ℝ) ≤ δ * (N n : ℝ)) :
    (totalTimeNoPrecomp S N T) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (2.6 : ℝ)) := by
  have hbig := complexity_noPrecomp_optimal_isBigO S hε hδ0 hδ1 hN hT
  have hval : 5 - 12 / (S.ω + 2) = (2.6 : ℝ) := by rw [hω]; norm_num
  simpa only [hval] using hbig

/-- Theorem 6 (`\label{thm:complexity_with_precomp}`): under the Section 4.2 setting, if
`T(n) ≤ δ N(n)` with `δ < 1` (in particular for all `δ ∈ [0, 1)`) and
`N(n) = gaspBigPrecompServers (S.K n) (S.K n) (T n)` (which equals
`symmGaspBigPrecompServers (S.K n) (S.K n) (T n)`), then the total online time complexity of
`\mathsf{GASP}_{\text{big}}` with precomputation is
`O(n^{\max\{\varepsilon + \omega - \varepsilon\omega, 2 + 2\varepsilon\}})`. -/
theorem complexity_withPrecomp_isBigO (S : SDMMComplexitySetting) {δ : ℝ} (hδ1 : δ < 1)
    {T N : ℕ → ℕ} (hN : ∀ n ≥ 1, N n = gaspBigPrecompServers (S.K n) (S.K n) (T n))
    (hT : ∀ n ≥ 1, (T n : ℝ) ≤ δ * (N n : ℝ)) :
    (totalTimeWithPrecomp S N) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ max (S.ε + S.ω - S.ε * S.ω) (2 + 2 * S.ε)) := by
  let cN : ℝ := 2 / (1 - δ)
  let C : ℝ := S.c₂ * (2 * S.c₁⁻¹) ^ S.ω + cN * S.c₂ + cN + cN ^ 2 * S.c₂ ^ 2 + cN * S.c₂ ^ 2
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hK_pos_nat : 1 ≤ S.K n := S.hK_pos n hn
  have hK_one : (1 : ℝ) ≤ (S.K n : ℝ) := by exact_mod_cast hK_pos_nat
  have hK_pos : (0 : ℝ) < (S.K n : ℝ) := by linarith
  have hK_hi : (S.K n : ℝ) ≤ S.c₂ * (n : ℝ) ^ S.ε := (S.hK_bound n hn).2
  have hc₂ : 0 < S.c₂ := S.hc₂
  have hε0 : 0 ≤ S.ε := S.hε0
  have h1mδ : 0 < 1 - δ := by linarith
  have hK_le_2KK : S.K n ≤ 2 * S.K n * S.K n := by nlinarith
  have hN_nat_le : N n ≤ 2 * S.K n * S.K n - S.K n + T n := by
    rw [hN n hn]
    exact gaspBigPrecompServers_le_sq hK_pos_nat
  have hN_cast : (N n : ℝ) ≤ 2 * (S.K n : ℝ) ^ 2 - (S.K n : ℝ) + (T n : ℝ) := by
    have hN_real : (N n : ℝ) ≤ ((2 * S.K n * S.K n - S.K n + T n : ℕ) : ℝ) := by
      exact_mod_cast hN_nat_le
    rw [Nat.cast_add, Nat.cast_sub hK_le_2KK, Nat.cast_mul, Nat.cast_mul] at hN_real
    push_cast at hN_real
    linarith
  have hTn_le : (T n : ℝ) ≤ δ * (N n : ℝ) := hT n hn
  have hN_le_K2 : (N n : ℝ) ≤ cN * (S.K n : ℝ) ^ 2 := by
    have h1 : (1 - δ) * (N n : ℝ) ≤ 2 * (S.K n : ℝ) ^ 2 := by linarith [hN_cast, hTn_le, hK_pos]
    calc
      (N n : ℝ) = ((1 - δ) * (N n : ℝ)) / (1 - δ) := by
        field_simp [h1mδ.ne']
      _ ≤ (2 * (S.K n : ℝ) ^ 2) / (1 - δ) :=
        div_le_div_of_nonneg_right h1 h1mδ.le
      _ = cN * (S.K n : ℝ) ^ 2 := by simp only [cN]; ring
  have hK2_le : (S.K n : ℝ) ^ 2 ≤ S.c₂ ^ 2 * (n : ℝ) ^ (2 * S.ε) := by
    have hrpow2 : ((n : ℝ) ^ S.ε) ^ (2 : ℕ) = (n : ℝ) ^ (2 * S.ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      push_cast
      ring_nf
    calc
      (S.K n : ℝ) ^ 2 ≤ (S.c₂ * (n : ℝ) ^ S.ε) ^ 2 := by gcongr
      _ = S.c₂ ^ 2 * ((n : ℝ) ^ S.ε) ^ (2 : ℕ) := by ring
      _ = S.c₂ ^ 2 * (n : ℝ) ^ (2 * S.ε) := by rw [hrpow2]
  have h_up : uploadTime (N n) (S.K n) n ≤ (cN * S.c₂) * (n : ℝ) ^ (2 + 2 * S.ε) := by
    rw [uploadTime_def]
    calc
      (N n : ℝ) * ((n : ℝ) ^ 2 / (S.K n : ℝ)) ≤
          (cN * (S.K n : ℝ) ^ 2) * ((n : ℝ) ^ 2 / (S.K n : ℝ)) := by
        gcongr
      _ = cN * (S.K n : ℝ) * (n : ℝ) ^ 2 := by field_simp [hK_pos.ne']
      _ ≤ cN * (S.c₂ * (n : ℝ) ^ S.ε) * (n : ℝ) ^ 2 := by gcongr
      _ = (cN * S.c₂) * ((n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ S.ε) := by ring
      _ = (cN * S.c₂) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ S.ε) := by norm_cast
      _ = (cN * S.c₂) * (n : ℝ) ^ (2 + S.ε) := by rw [← Real.rpow_add hn_pos]
      _ ≤ (cN * S.c₂) * (n : ℝ) ^ (2 + 2 * S.ε) := by
        gcongr
        linarith
  have h_down : downloadTime (N n) (S.K n) n ≤ cN * (n : ℝ) ^ (2 + 2 * S.ε) := by
    rw [downloadTime_def]
    calc
      (N n : ℝ) * ((n : ℝ) ^ 2 / (S.K n : ℝ) ^ 2) ≤
          (cN * (S.K n : ℝ) ^ 2) * ((n : ℝ) ^ 2 / (S.K n : ℝ) ^ 2) := by
        gcongr
      _ = cN * (n : ℝ) ^ (2 : ℕ) := by field_simp [hK_pos.ne']
      _ = cN * (n : ℝ) ^ (2 : ℝ) := by norm_cast
      _ ≤ cN * (n : ℝ) ^ (2 + 2 * S.ε) := by
        gcongr
        linarith
  have h_dec : decodeTime (N n) (S.K n) n ≤ (cN ^ 2 * S.c₂ ^ 2) * (n : ℝ) ^ (2 + 2 * S.ε) := by
    rw [decodeTime_def]
    calc
      (N n : ℝ) ^ 2 * ((n : ℝ) ^ 2 / (S.K n : ℝ) ^ 2) ≤
          (cN * (S.K n : ℝ) ^ 2) ^ 2 * ((n : ℝ) ^ 2 / (S.K n : ℝ) ^ 2) := by
        gcongr
      _ = cN ^ 2 * (S.K n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by field_simp [hK_pos.ne']
      _ ≤ cN ^ 2 * (S.c₂ ^ 2 * (n : ℝ) ^ (2 * S.ε)) * (n : ℝ) ^ 2 := by gcongr
      _ = (cN ^ 2 * S.c₂ ^ 2) * ((n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (2 * S.ε)) := by ring
      _ = (cN ^ 2 * S.c₂ ^ 2) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (2 * S.ε)) := by norm_cast
      _ = (cN ^ 2 * S.c₂ ^ 2) * (n : ℝ) ^ (2 + 2 * S.ε) := by rw [← Real.rpow_add hn_pos]
  have h_enc : encodeTimeWithPrecomp (N n) (S.K n) n ≤
      (cN * S.c₂ ^ 2) * (n : ℝ) ^ (2 + 2 * S.ε) := by
    rw [encodeTimeWithPrecomp_def]
    calc
      (S.K n : ℝ) * (N n : ℝ) * ((n : ℝ) ^ 2 / (S.K n : ℝ)) ≤
          (S.K n : ℝ) * (cN * (S.K n : ℝ) ^ 2) * ((n : ℝ) ^ 2 / (S.K n : ℝ)) := by
        gcongr
      _ = cN * (S.K n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by field_simp [hK_pos.ne']
      _ ≤ cN * (S.c₂ ^ 2 * (n : ℝ) ^ (2 * S.ε)) * (n : ℝ) ^ 2 := by gcongr
      _ = (cN * S.c₂ ^ 2) * ((n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (2 * S.ε)) := by ring
      _ = (cN * S.c₂ ^ 2) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (2 * S.ε)) := by norm_cast
      _ = (cN * S.c₂ ^ 2) * (n : ℝ) ^ (2 + 2 * S.ε) := by rw [← Real.rpow_add hn_pos]
  let M_exp : ℝ := max (S.ε + S.ω - S.ε * S.ω) (2 + 2 * S.ε)
  have h_pow1 : (n : ℝ) ^ (S.ε + S.ω - S.ε * S.ω) ≤ (n : ℝ) ^ M_exp :=
    Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)
  have h_pow2 : (n : ℝ) ^ (2 + 2 * S.ε) ≤ (n : ℝ) ^ M_exp :=
    Real.rpow_le_rpow_of_exponent_le hn1 (le_max_right _ _)
  have h_comp := serverComputeTime_bound S hn
  have h_tot_nonneg : 0 ≤ totalTimeWithPrecomp S N n := by
    rw [totalTimeWithPrecomp_def, uploadTime_def, downloadTime_def, decodeTime_def,
      encodeTimeWithPrecomp_def]
    have := serverComputeTime_nonneg S n
    positivity
  have hc₁ : 0 < S.c₁ := S.hc₁
  have h_tot_le : totalTimeWithPrecomp S N n ≤ C * (n : ℝ) ^ M_exp := by
    rw [totalTimeWithPrecomp_def]
    have hc1_term : 0 ≤ S.c₂ * (2 * S.c₁⁻¹) ^ S.ω := by positivity
    have hc2_term : 0 ≤ cN * S.c₂ := by positivity
    have hc3_term : 0 ≤ cN := by positivity
    have hc4_term : 0 ≤ cN ^ 2 * S.c₂ ^ 2 := by positivity
    have hc5_term : 0 ≤ cN * S.c₂ ^ 2 := by positivity
    have h1 : S.c₂ * (2 * S.c₁⁻¹) ^ S.ω * (n : ℝ) ^ (S.ε + S.ω - S.ε * S.ω) ≤
        S.c₂ * (2 * S.c₁⁻¹) ^ S.ω * (n : ℝ) ^ M_exp :=
      mul_le_mul_of_nonneg_left h_pow1 hc1_term
    have h2 : cN * S.c₂ * (n : ℝ) ^ (2 + 2 * S.ε) ≤ cN * S.c₂ * (n : ℝ) ^ M_exp :=
      mul_le_mul_of_nonneg_left h_pow2 hc2_term
    have h3 : cN * (n : ℝ) ^ (2 + 2 * S.ε) ≤ cN * (n : ℝ) ^ M_exp :=
      mul_le_mul_of_nonneg_left h_pow2 hc3_term
    have h4 : cN ^ 2 * S.c₂ ^ 2 * (n : ℝ) ^ (2 + 2 * S.ε) ≤
        cN ^ 2 * S.c₂ ^ 2 * (n : ℝ) ^ M_exp :=
      mul_le_mul_of_nonneg_left h_pow2 hc4_term
    have h5 : cN * S.c₂ ^ 2 * (n : ℝ) ^ (2 + 2 * S.ε) ≤ cN * S.c₂ ^ 2 * (n : ℝ) ^ M_exp :=
      mul_le_mul_of_nonneg_left h_pow2 hc5_term
    dsimp only [C]
    linarith
  have h_pow_nonneg : 0 ≤ (n : ℝ) ^ M_exp := by positivity
  rw [Real.norm_of_nonneg h_tot_nonneg, Real.norm_of_nonneg h_pow_nonneg]
  exact h_tot_le

/-- Corollary 2 (exponent optimization): for any `ω ≥ 2`, the exponent
`max (ε + ω - εω) (2 + 2ε)` over `ε ∈ [0, 1]` is minimized at `ε* = (ω - 2) / (ω + 1)`, where it
equals `4 - 6 / (ω + 1)` (and `2.5` when `ω = 3`). -/
theorem optimal_complexity_withPrecomp_exponent {ω : ℝ} (hω : 2 ≤ ω) :
    let ε_opt := (ω - 2) / (ω + 1)
    (0 ≤ ε_opt ∧ ε_opt ≤ 1) ∧
    max (ε_opt + ω - ε_opt * ω) (2 + 2 * ε_opt) = 4 - 6 / (ω + 1) ∧
    (∀ ε ∈ Set.Icc (0 : ℝ) 1, 4 - 6 / (ω + 1) ≤ max (ε + ω - ε * ω) (2 + 2 * ε)) ∧
    (ω = 3 → 4 - 6 / (ω + 1) = 2.5) := by
  intro ε_opt
  have hω1_pos : 0 < ω + 1 := by linarith
  have h_bounds : 0 ≤ ε_opt ∧ ε_opt ≤ 1 := by
    refine ⟨div_nonneg (by linarith) hω1_pos.le, ?_⟩
    rw [div_le_one hω1_pos]
    linarith
  have h_val1 : ε_opt + ω - ε_opt * ω = 4 - 6 / (ω + 1) := by
    dsimp only [ε_opt]
    field_simp [hω1_pos.ne']
    ring
  have h_val2 : 2 + 2 * ε_opt = 4 - 6 / (ω + 1) := by
    dsimp only [ε_opt]
    field_simp [hω1_pos.ne']
    ring
  have h_max_eq : max (ε_opt + ω - ε_opt * ω) (2 + 2 * ε_opt) = 4 - 6 / (ω + 1) := by
    rw [h_val1, h_val2, max_self]
  refine ⟨h_bounds, h_max_eq, ?_, ?_⟩
  · intro ε _
    rcases le_total ε ε_opt with hle | hge
    · apply le_max_of_le_left
      rw [← h_val1]
      nlinarith
    · apply le_max_of_le_right
      rw [← h_val2]
      linarith
  · intro hω3
    rw [hω3]
    norm_num

/-- Corollary 2: under the Section 4.2 setting at `S.ε = (S.ω - 2) / (S.ω + 1)`, the total online
time complexity of `\mathsf{GASP}_{\text{big}}` with precomputation is
`O(n^{4 - 6 / (S.ω + 1)})`. -/
theorem complexity_withPrecomp_optimal_isBigO (S : SDMMComplexitySetting)
    (hε : S.ε = (S.ω - 2) / (S.ω + 1)) {δ : ℝ} (hδ1 : δ < 1) {T N : ℕ → ℕ}
    (hN : ∀ n ≥ 1, N n = gaspBigPrecompServers (S.K n) (S.K n) (T n))
    (hT : ∀ n ≥ 1, (T n : ℝ) ≤ δ * (N n : ℝ)) :
    (totalTimeWithPrecomp S N) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (4 - 6 / (S.ω + 1))) := by
  have hexp := (optimal_complexity_withPrecomp_exponent S.hω).2.1
  have hbig := complexity_withPrecomp_isBigO S hδ1 hN hT
  rw [hε, hexp] at hbig
  exact hbig

/-- Specialization of Corollary 2 to standard matrix multiplication (`S.ω = 3`): the total online
time complexity with precomputation is `O(n^{2.5})`. -/
theorem complexity_withPrecomp_omega3_isBigO (S : SDMMComplexitySetting) (hω : S.ω = 3)
    (hε : S.ε = (S.ω - 2) / (S.ω + 1)) {δ : ℝ} (hδ1 : δ < 1) {T N : ℕ → ℕ}
    (hN : ∀ n ≥ 1, N n = gaspBigPrecompServers (S.K n) (S.K n) (T n))
    (hT : ∀ n ≥ 1, (T n : ℝ) ≤ δ * (N n : ℝ)) :
    (totalTimeWithPrecomp S N) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (2.5 : ℝ)) := by
  have hbig := complexity_withPrecomp_optimal_isBigO S hε hδ1 hN hT
  have hval : 4 - 6 / (S.ω + 1) = (2.5 : ℝ) := by rw [hω]; norm_num
  simpa only [hval] using hbig

/-- Joint non-vacuity witness for Theorem 5 and Corollary 1: for every `ω ≥ 2` and `δ ∈ [0, 1/2)`,
there exist a Section 4.2 setting `S` at optimal `ε = (ω - 2) / (ω + 2)` and sequences `(T, N)`
satisfying `hN`, `hT`, and the optimal `O(n^{5 - 12 / (ω + 2)})` bound. -/
theorem exists_complexity_noPrecomp_witness {ω δ : ℝ} (hω : 2 ≤ ω) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1 / 2) :
    ∃ (S : SDMMComplexitySetting) (T N : ℕ → ℕ),
      S.ω = ω ∧ S.ε = (ω - 2) / (ω + 2) ∧
      (∀ n ≥ 1, N n = gaspNoPrecompServers (S.K n) (S.K n) (T n) (min (S.K n) (T n))) ∧
      (∀ n ≥ 1, (T n : ℝ) ≤ δ * (N n : ℝ)) ∧
      (totalTimeNoPrecomp S N T) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (5 - 12 / (S.ω + 2))) := by
  have hbounds := (optimal_complexity_noPrecomp_exponent hω).1
  let S := canonicalSDMMSetting ((ω - 2) / (ω + 2)) ω hbounds.1 hbounds.2 hω
  let T : ℕ → ℕ := fun n ↦ ⌊(δ / (1 - δ)) * ((S.K n : ℝ) ^ 2)⌋₊
  let N : ℕ → ℕ := fun n ↦ gaspNoPrecompServers (S.K n) (S.K n) (T n) (min (S.K n) (T n))
  have h1mδ : 0 < 1 - δ := by linarith
  have hT_cond : ∀ n ≥ 1, (T n : ℝ) ≤ δ * (N n : ℝ) := by
    intro n hn
    have hfl : (T n : ℝ) ≤ (δ / (1 - δ)) * ((S.K n : ℝ) ^ 2) :=
      Nat.floor_le (by positivity)
    have hmul : (1 - δ) * (T n : ℝ) ≤ δ * ((S.K n : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hfl h1mδ.le
      calc
        (1 - δ) * (T n : ℝ) ≤ (1 - δ) * ((δ / (1 - δ)) * ((S.K n : ℝ) ^ 2)) := this
        _ = δ * ((S.K n : ℝ) ^ 2) := by field_simp [h1mδ.ne']
    have hN_ge_nat : S.K n * S.K n + T n ≤ N n :=
      gaspNoPrecompServers_ge_mul_add (S.hK_pos n hn) (S.hK_pos n hn)
    have hN_ge : (S.K n : ℝ) ^ 2 + (T n : ℝ) ≤ (N n : ℝ) := by
      have : ((S.K n * S.K n + T n : ℕ) : ℝ) ≤ (N n : ℝ) := by exact_mod_cast hN_ge_nat
      push_cast at this
      linarith
    have hT_le_sum : (T n : ℝ) ≤ δ * ((S.K n : ℝ) ^ 2 + (T n : ℝ)) := by linarith
    exact le_trans hT_le_sum (mul_le_mul_of_nonneg_left hN_ge hδ0)
  exact ⟨S, T, N, rfl, rfl, fun _ _ ↦ rfl, hT_cond,
    complexity_noPrecomp_optimal_isBigO S rfl hδ0 hδ1 (fun _ _ ↦ rfl) hT_cond⟩

/-- Joint non-vacuity witness for Theorem 6 and Corollary 2: for every `ω ≥ 2` and `δ ∈ [0, 1)`
(including `δ ≥ 1/2`, e.g., `δ = 3/5`), there exist a Section 4.2 setting `S` at optimal
`ε = (ω - 2) / (ω + 1)` and sequences `(T, N)` satisfying `hN`, `hT`, and the optimal
`O(n^{4 - 6 / (ω + 1)})` bound. -/
theorem exists_complexity_withPrecomp_witness {ω δ : ℝ} (hω : 2 ≤ ω) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    ∃ (S : SDMMComplexitySetting) (T N : ℕ → ℕ),
      S.ω = ω ∧ S.ε = (ω - 2) / (ω + 1) ∧
      (∀ n ≥ 1, N n = gaspBigPrecompServers (S.K n) (S.K n) (T n)) ∧
      (∀ n ≥ 1, (T n : ℝ) ≤ δ * (N n : ℝ)) ∧
      (totalTimeWithPrecomp S N) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (4 - 6 / (S.ω + 1))) := by
  have hbounds := (optimal_complexity_withPrecomp_exponent hω).1
  let S := canonicalSDMMSetting ((ω - 2) / (ω + 1)) ω hbounds.1 hbounds.2 hω
  let T : ℕ → ℕ := fun n ↦ ⌊(δ / (1 - δ)) * ((S.K n : ℝ) ^ 2)⌋₊
  let N : ℕ → ℕ := fun n ↦ gaspBigPrecompServers (S.K n) (S.K n) (T n)
  have h1mδ : 0 < 1 - δ := by linarith
  have hT_cond : ∀ n ≥ 1, (T n : ℝ) ≤ δ * (N n : ℝ) := by
    intro n hn
    have hfl : (T n : ℝ) ≤ (δ / (1 - δ)) * ((S.K n : ℝ) ^ 2) :=
      Nat.floor_le (by positivity)
    have hmul : (1 - δ) * (T n : ℝ) ≤ δ * ((S.K n : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hfl h1mδ.le
      calc
        (1 - δ) * (T n : ℝ) ≤ (1 - δ) * ((δ / (1 - δ)) * ((S.K n : ℝ) ^ 2)) := this
        _ = δ * ((S.K n : ℝ) ^ 2) := by field_simp [h1mδ.ne']
    have hN_ge_nat : S.K n * S.K n + T n ≤ N n :=
      gaspPrecompServers_ge_mul_add (S.hK_pos n hn) (S.hK_pos n hn)
    have hN_ge : (S.K n : ℝ) ^ 2 + (T n : ℝ) ≤ (N n : ℝ) := by
      have : ((S.K n * S.K n + T n : ℕ) : ℝ) ≤ (N n : ℝ) := by exact_mod_cast hN_ge_nat
      push_cast at this
      linarith
    have hT_le_sum : (T n : ℝ) ≤ δ * ((S.K n : ℝ) ^ 2 + (T n : ℝ)) := by linarith
    exact le_trans hT_le_sum (mul_le_mul_of_nonneg_left hN_ge hδ0)
  exact ⟨S, T, N, rfl, rfl, fun _ _ ↦ rfl, hT_cond,
    complexity_withPrecomp_optimal_isBigO S rfl hδ1 (fun _ _ ↦ rfl) hT_cond⟩

end Papers.arxiv_2405_06121
