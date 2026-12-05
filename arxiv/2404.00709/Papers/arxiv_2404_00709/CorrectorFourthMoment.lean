module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Morfe, Felix Otto, Christian Wagner,
   "The Gaussian free-field as a stream function: continuum version of the scale-by-scale
   homogenization result", arXiv:2404.00709, https://arxiv.org/abs/2404.00709. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00709.CorrectorSecondMoments

/-!
# Fourth-Moment Evolution and A Priori Bound for the Proxy Corrector $\tilde\phi$

Formalizes Step 3 of Section 3 (`\label{sec:proofs}`, revisiting Lemma 4 of
Chatzigeorgiou–Morfe–Otto–Wang) of Morfe–Otto–Wagner:
1. `proxyCorrector_fourthMoment_le` (`\label{eqn4m}`): iterated Itô calculus for $|\tilde\phi|^4$
   combined with parity (`\label{wr13}`), quadratic variations (`\label{wr18}`, `\label{wr18c}`),
   and Cauchy–Schwarz contraction yields
   $$\mathbb{E}|\tilde\phi_t|^4 - \mathbb{E}|\tilde\phi_s|^4
     \le \int_s^t \left(\frac{5\varepsilon^2}{\tilde\lambda(v)^2}\mathbb{E}|\tilde\phi_v|^4 +
       6\varepsilon^2 \mathbb{E}|\tilde\phi_v|^2 \frac{L(v)^2}{\tilde\lambda(v)^2}\right) dv.$$
2. `proxyCorrector_fourthMoment_bound` (`\label{eqn4mb}`): inserting Step 1 (`\label{adda02}`)
   and integrating in $x = \tilde\lambda(s)^2 \ge 1$ gives
   $$\mathbb{E}|\tilde\phi_s|^4 \le 9096 \varepsilon^4 \frac{L(s)^4}{\tilde\lambda(s)^4}$$
   for all $0 \le \varepsilon^2 \le 1$ and $s \ge 0$.

## Main declarations

* `Papers.«arxiv-2404.00709».proxyCorrector_fourthMoment_le`,
  `Papers.«arxiv-2404.00709».proxyCorrector_fourthMoment_bound`.

## Source correspondence

* `7009527.tex`: Section 3 (`\label{eqn4m}`, `\label{eqn4mb}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2404_00709

section StepThree

private lemma proxyCorrector_sq_drift_for_fourth {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (φ : Fin 2 → ℝ) (v : ℝ≥0) :
    (2 * φ 0 * 0 + ∑ k : κ, (ε * (dφ 0 k v + ∑ i : Fin 2, φ i * gradDφ k v i 0)) ^ 2) +
      (2 * φ 1 * 0 + ∑ k : κ, (ε * (dφ 1 k v + ∑ i : Fin 2, φ i * gradDφ k v i 1)) ^ 2) =
      ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq φ +
        ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 := by
  obtain ⟨_, _, hpar_dφ, _, _, _, _⟩ := hIso v
  have h18b00 := quadVar_partialDφ_eq hH hIso hSh v 0 0
  have h18b01 := quadVar_partialDφ_eq hH hIso hSh v 0 1
  have h18b11 := quadVar_partialDφ_eq hH hIso hSh v 1 1
  have h18c := quadVar_dφ_eq hH hIso hSh v
  have hlam_ne : (effDiffProxy ε (v : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg)
  have hsum_dφ : ∑ k : κ, (dφ 0 k v ^ 2 + dφ 1 k v ^ 2) =
      (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 := by
    rw [eq_div_iff hlam_ne, ← h18c]
    simp only [Fin.sum_univ_two, covRate_apply, sq]
    rw [← Finset.sum_add_distrib, mul_comm]
  have hg00 : ∑ k : κ, (gradDφ k v 0 0 ^ 2 + gradDφ k v 0 1 ^ 2) =
      1 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hlam_ne), mul_comm]
    simpa only [Fin.sum_univ_two, sq, ite_true] using h18b00
  have hg11 : ∑ k : κ, (gradDφ k v 1 0 ^ 2 + gradDφ k v 1 1 ^ 2) =
      1 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hlam_ne), mul_comm]
    simpa only [Fin.sum_univ_two, sq, ite_true] using h18b11
  have hg01 : ∑ k : κ, (gradDφ k v 0 0 * gradDφ k v 1 0 + gradDφ k v 0 1 * gradDφ k v 1 1) = 0 := by
    have h0 : (0 : Fin 2) ≠ 1 := by decide
    have h := h18b01
    simp only [Fin.sum_univ_two, h0, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hlam_ne)
  have hp00 : ∑ k : κ, dφ 0 k v * gradDφ k v 0 0 = 0 := by
    simpa only [covRate_apply] using hpar_dφ 0 0 0
  have hp01 : ∑ k : κ, dφ 1 k v * gradDφ k v 0 1 = 0 := by
    simpa only [covRate_apply] using hpar_dφ 1 0 1
  have hp10 : ∑ k : κ, dφ 0 k v * gradDφ k v 1 0 = 0 := by
    simpa only [covRate_apply] using hpar_dφ 0 1 0
  have hp11 : ∑ k : κ, dφ 1 k v * gradDφ k v 1 1 = 0 := by
    simpa only [covRate_apply] using hpar_dφ 1 1 1
  have hexp :
      (2 * φ 0 * 0 + ∑ k : κ, (ε * (dφ 0 k v + ∑ i : Fin 2, φ i * gradDφ k v i 0)) ^ 2) +
      (2 * φ 1 * 0 + ∑ k : κ, (ε * (dφ 1 k v + ∑ i : Fin 2, φ i * gradDφ k v i 1)) ^ 2) =
      ε ^ 2 * ∑ k : κ, (dφ 0 k v ^ 2 + dφ 1 k v ^ 2) +
      2 * ε ^ 2 * φ 0 * (∑ k : κ, dφ 0 k v * gradDφ k v 0 0 +
        ∑ k : κ, dφ 1 k v * gradDφ k v 0 1) +
      2 * ε ^ 2 * φ 1 * (∑ k : κ, dφ 0 k v * gradDφ k v 1 0 +
        ∑ k : κ, dφ 1 k v * gradDφ k v 1 1) +
      ε ^ 2 * (φ 0) ^ 2 * ∑ k : κ, (gradDφ k v 0 0 ^ 2 + gradDφ k v 0 1 ^ 2) +
      ε ^ 2 * (φ 1) ^ 2 * ∑ k : κ, (gradDφ k v 1 0 ^ 2 + gradDφ k v 1 1 ^ 2) +
      2 * ε ^ 2 * φ 0 * φ 1 *
        ∑ k : κ, (gradDφ k v 0 0 * gradDφ k v 1 0 + gradDφ k v 0 1 * gradDφ k v 1 1) := by
    simp only [mul_zero, zero_add, mul_add, Fin.sum_univ_two, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, hsum_dφ, hg00, hg11, hg01, hp00, hp01, hp10, hp11]
  simp only [vecNormSq_apply]
  ring

private lemma proxyCorrector_fourth_drift_le {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (φ : Fin 2 → ℝ) (v : ℝ≥0) :
    2 * vecNormSq φ *
        (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq φ +
          ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) +
      ∑ k : κ, (∑ j : Fin 2, 2 * φ j *
        (ε * (dφ j k v + ∑ i : Fin 2, φ i * gradDφ k v i j))) ^ 2 ≤
      (5 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * (vecNormSq φ) ^ 2 +
        (6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq φ := by
  obtain ⟨_, _, hpar_dφ, _, _, _, _⟩ := hIso v
  have h18 := quadVar_gradDφ_eq hH hIso hSh v
  have h18c := quadVar_dφ_eq hH hIso hSh v
  have hlam_ne : (effDiffProxy ε (v : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg)
  have hlam_pos : 0 < (effDiffProxy ε (v : ℝ)) ^ 2 := sq_pos_of_pos (effDiffProxy_pos v.coe_nonneg)
  have hsum_dφ : ∑ k : κ, (dφ 0 k v ^ 2 + dφ 1 k v ^ 2) =
      (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 := by
    rw [eq_div_iff hlam_ne, ← h18c]
    simp only [Fin.sum_univ_two, covRate_apply, sq]
    rw [← Finset.sum_add_distrib, mul_comm]
  have hsum_grad : ∑ k : κ, frobNormSq (gradDφ k v) = 1 / (effDiffProxy ε (v : ℝ)) ^ 2 := by
    rw [eq_div_iff hlam_ne]
    linarith [h18]
  let U (k : κ) : ℝ := φ 0 * dφ 0 k v + φ 1 * dφ 1 k v
  let V (k : κ) : ℝ :=
    φ 0 * (φ 0 * gradDφ k v 0 0 + φ 1 * gradDφ k v 1 0) +
    φ 1 * (φ 0 * gradDφ k v 0 1 + φ 1 * gradDφ k v 1 1)
  have hb_eq (k : κ) :
      (∑ j : Fin 2, 2 * φ j * (ε * (dφ j k v + ∑ i : Fin 2, φ i * gradDφ k v i j))) ^ 2 =
      4 * ε ^ 2 * ((U k) ^ 2 + 2 * (U k * V k) + (V k) ^ 2) := by
    dsimp only [U, V]; simp only [Fin.sum_univ_two]; ring
  have hcross_zero : ∑ k : κ, U k * V k = 0 := by
    have hp (i m j : Fin 2) : ∑ k : κ, dφ i k v * gradDφ k v m j = 0 := by
      simpa only [covRate_apply] using hpar_dφ i m j
    have hsum_split : ∑ k : κ, U k * V k =
        φ 0 * φ 0 * φ 0 * ∑ k : κ, dφ 0 k v * gradDφ k v 0 0 +
        φ 0 * φ 0 * φ 1 * ∑ k : κ, dφ 0 k v * gradDφ k v 1 0 +
        φ 0 * φ 1 * φ 0 * ∑ k : κ, dφ 0 k v * gradDφ k v 0 1 +
        φ 0 * φ 1 * φ 1 * ∑ k : κ, dφ 0 k v * gradDφ k v 1 1 +
        φ 1 * φ 0 * φ 0 * ∑ k : κ, dφ 1 k v * gradDφ k v 0 0 +
        φ 1 * φ 0 * φ 1 * ∑ k : κ, dφ 1 k v * gradDφ k v 1 0 +
        φ 1 * φ 1 * φ 0 * ∑ k : κ, dφ 1 k v * gradDφ k v 0 1 +
        φ 1 * φ 1 * φ 1 * ∑ k : κ, dφ 1 k v * gradDφ k v 1 1 := by
      dsimp only [U, V]; simp only [Finset.mul_sum]; simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_split, hp 0 0 0, hp 0 1 0, hp 0 0 1, hp 0 1 1,
      hp 1 0 0, hp 1 1 0, hp 1 0 1, hp 1 1 1]
    ring
  have hU_cs (k : κ) : (U k) ^ 2 ≤ vecNormSq φ * (dφ 0 k v ^ 2 + dφ 1 k v ^ 2) := by
    dsimp only [U]; simp only [vecNormSq_apply]
    nlinarith [sq_nonneg (φ 0 * dφ 1 k v - φ 1 * dφ 0 k v)]
  have hV_cs (k : κ) : (V k) ^ 2 ≤ (vecNormSq φ) ^ 2 * frobNormSq (gradDφ k v) := by
    dsimp only [V]; simp only [vecNormSq_apply, frobNormSq_apply]
    nlinarith [sq_nonneg ((φ 0 * φ 0) * gradDφ k v 1 0 - (φ 0 * φ 1) * gradDφ k v 0 0),
      sq_nonneg ((φ 0 * φ 0) * gradDφ k v 0 1 - (φ 1 * φ 0) * gradDφ k v 0 0),
      sq_nonneg ((φ 0 * φ 0) * gradDφ k v 1 1 - (φ 1 * φ 1) * gradDφ k v 0 0),
      sq_nonneg ((φ 0 * φ 1) * gradDφ k v 0 1 - (φ 1 * φ 0) * gradDφ k v 1 0),
      sq_nonneg ((φ 0 * φ 1) * gradDφ k v 1 1 - (φ 1 * φ 1) * gradDφ k v 1 0),
      sq_nonneg ((φ 1 * φ 0) * gradDφ k v 1 1 - (φ 1 * φ 1) * gradDφ k v 0 1)]
  have hsum_U : ∑ k : κ, (U k) ^ 2 ≤
      vecNormSq φ * ((scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) := by
    calc ∑ k : κ, (U k) ^ 2
        ≤ ∑ k : κ, vecNormSq φ * (dφ 0 k v ^ 2 + dφ 1 k v ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hU_cs k
      _ = vecNormSq φ * ∑ k : κ, (dφ 0 k v ^ 2 + dφ 1 k v ^ 2) := (Finset.mul_sum ..).symm
      _ = vecNormSq φ * ((scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) := by rw [hsum_dφ]
  have hsum_V : ∑ k : κ, (V k) ^ 2 ≤ (vecNormSq φ) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 := by
    calc ∑ k : κ, (V k) ^ 2
        ≤ ∑ k : κ, (vecNormSq φ) ^ 2 * frobNormSq (gradDφ k v) :=
          Finset.sum_le_sum fun k _ ↦ hV_cs k
      _ = (vecNormSq φ) ^ 2 * ∑ k : κ, frobNormSq (gradDφ k v) := (Finset.mul_sum ..).symm
      _ = (vecNormSq φ) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 := by rw [hsum_grad]; ring
  have hsum_b :
      ∑ k : κ, (∑ j : Fin 2, 2 * φ j *
        (ε * (dφ j k v + ∑ i : Fin 2, φ i * gradDφ k v i j))) ^ 2 ≤
      (4 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * (vecNormSq φ) ^ 2 +
        (4 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq φ := by
    simp_rw [hb_eq]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hcross_zero, mul_zero, add_zero]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hsum_U hsum_V)
      (by positivity : 0 ≤ 4 * ε ^ 2)
    have hring : 4 * ε ^ 2 * (vecNormSq φ * ((scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) +
        (vecNormSq φ) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) =
        (4 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * (vecNormSq φ) ^ 2 +
          (4 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq φ := by ring
    linarith
  have hfirst_eq :
      2 * vecNormSq φ *
        (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq φ +
          ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) =
      (ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * (vecNormSq φ) ^ 2 +
        (2 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq φ := by
    field_simp [hlam_pos.ne']
  calc 2 * vecNormSq φ *
          (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq φ +
            ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) +
        ∑ k : κ, (∑ j : Fin 2, 2 * φ j *
          (ε * (dφ j k v + ∑ i : Fin 2, φ i * gradDφ k v i j))) ^ 2
      ≤ ((ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * (vecNormSq φ) ^ 2 +
          (2 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq φ) +
        ((4 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * (vecNormSq φ) ^ 2 +
          (4 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq φ) :=
        add_le_add hfirst_eq.le hsum_b
    _ = (5 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * (vecNormSq φ) ^ 2 +
          (6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq φ := by
        ring

private lemma isMultiItoProcess_vecNormSq_sq_proxyCorrector {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    {φTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    (hφ : IsProxyCorrectorSDE ε dφ gradDφ φTil)
    (hφ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (φTil s ω)))
    (hφ4_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ (vecNormSq (φTil s ω)) ^ 2) 2 (multiWienerMeasure κ))
    (hφ4_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ (vecNormSq (φTil s ω)) ^ 2))
    (hφ_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ ∑ j : Fin 2, 2 * φTil s ω j *
          (ε * (dφ j k s + ∑ i : Fin 2, φTil s ω i * gradDφ k s i j))))
    (hφ4_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ 2 * vecNormSq (φTil s ω) *
          (∑ j : Fin 2, 2 * φTil s ω j *
            (ε * (dφ j k s + ∑ i : Fin 2, φTil s ω i * gradDφ k s i j))))) :
    IsMultiItoProcess (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun v ω ↦ (vecNormSq (φTil v ω)) ^ 2)
      (fun _ ↦ (0 ^ 2 + 0 ^ 2) ^ 2)
      (fun v ω ↦
        2 * vecNormSq (φTil v ω) *
          (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (φTil v ω) +
            ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) +
        ∑ k : κ, (∑ j : Fin 2, 2 * φTil v ω j *
          (ε * (dφ j k v + ∑ i : Fin 2, φTil v ω i * gradDφ k v i j))) ^ 2)
      (fun k v ω ↦ 2 * vecNormSq (φTil v ω) *
        (∑ j : Fin 2, 2 * φTil v ω j *
          (ε * (dφ j k v + ∑ i : Fin 2, φTil v ω i * gradDφ k v i j)))) := by
  have hsq_loc := (isMultiLocalItoProcess_sq (hφ 0)).add (isMultiLocalItoProcess_sq (hφ 1))
  have hpred_x2 : IsStronglyPredictable (multiWienerFiltration κ)
      (fun v ω ↦ vecNormSq (φTil v ω)) := by
    convert hsq_loc.isStronglyPredictable_X using 1
    ext v ω; rw [vecNormSq_apply]; dsimp only [Pi.add_apply]
  have hpred_drift2 : IsStronglyPredictable (multiWienerFiltration κ)
      (fun v ω ↦ ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (φTil v ω) +
        ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) := by
    convert hsq_loc.isStronglyPredictable_drift using 1
    ext v ω; exact (proxyCorrector_sq_drift_for_fourth hH hIso hSh (φTil v ω) v).symm
  have hsq_congr := hsq_loc.congr_ae hpred_x2 hpred_drift2
    (fun k ↦ (hφ_diff_bi k).isStronglyPredictable)
    (.of_forall fun ω v ↦ by dsimp only [Pi.add_apply]; rw [vecNormSq_apply])
    (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun v ↦
      proxyCorrector_sq_drift_for_fourth hH hIso hSh (φTil v _) v)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp only [Fin.sum_univ_two])
  have h4_loc := isMultiLocalItoProcess_sq hsq_congr
  refine isMultiLocalItoProcess_to_isMultiItoProcess h4_loc
    stronglyMeasurable_const (memLp_const _) hφ4_lp ?_ hφ4_diff_bi
  refine ⟨h4_loc.isStronglyPredictable_drift, fun T ↦ ?_⟩
  let P := multiWienerMeasure κ
  have hterm1 := (hφ4_bi.const_mul (5 * ε ^ 2)).memLp_timeMeasure T
  have hterm2 := (hφ2_bi.const_mul (6 * ε ^ 2 * (scaleL (T : ℝ)) ^ 2)).memLp_timeMeasure T
  have hsum_mem := hterm1.add hterm2
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine hsum_mem.mono
    ((h4_loc.isStronglyPredictable_drift.mono
      (Filtration.predictable_le_prod _)).aestronglyMeasurable)
    ?_
  filter_upwards
    [(Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
      (by rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc)]
    with ⟨v, ω⟩ hv
  dsimp only [Function.uncurry, Pi.add_apply]
  have h1_le_lam2 : 1 ≤ (effDiffProxy ε (v : ℝ)) ^ 2 := one_le_effDiffProxy_sq v.coe_nonneg
  have hy_nn : 0 ≤ vecNormSq (φTil v ω) := vecNormSq_nonneg _
  have hdrift_nn : 0 ≤
      2 * vecNormSq (φTil v ω) *
        (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (φTil v ω) +
          ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) +
      ∑ k : κ, (∑ j : Fin 2, 2 * φTil v ω j *
        (ε * (dφ j k v + ∑ i : Fin 2, φTil v ω i * gradDφ k v i j))) ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (div_nonneg (sq_nonneg ε) (by positivity)) hy_nn)
      (div_nonneg (mul_nonneg (sq_nonneg ε) (sq_nonneg _)) (by positivity))))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.norm_of_nonneg hdrift_nn, Real.norm_of_nonneg (by positivity)]
  have hbd := proxyCorrector_fourth_drift_le hH hIso hSh (φTil v ω) v
  have h1 : (5 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * (vecNormSq (φTil v ω)) ^ 2 ≤
      5 * ε ^ 2 * (vecNormSq (φTil v ω)) ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_self (by positivity) h1_le_lam2) (sq_nonneg _)
  have h2 : (6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) *
      vecNormSq (φTil v ω) ≤ 6 * ε ^ 2 * (scaleL (T : ℝ)) ^ 2 * vecNormSq (φTil v ω) := by
    have hL : scaleL (v : ℝ) ≤ scaleL (T : ℝ) := Real.exp_le_exp.mpr (NNReal.coe_le_coe.mpr hv.2)
    have hL2 : (scaleL (v : ℝ)) ^ 2 ≤ (scaleL (T : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (scaleL_pos _).le hL 2
    have hdiv : 6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 ≤
        6 * ε ^ 2 * (scaleL (T : ℝ)) ^ 2 := by
      calc 6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2
          ≤ 6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one h1_le_lam2
        _ = 6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 := div_one _
        _ ≤ 6 * ε ^ 2 * (scaleL (T : ℝ)) ^ 2 := by gcongr
    exact mul_le_mul_of_nonneg_right hdiv hy_nn
  linarith

/-- **Step 3 evolution inequality (`\label{eqn4m}`)**: for all $0 \le s \le t$,
$$\mathbb{E}|\tilde\phi_t|^4 - \mathbb{E}|\tilde\phi_s|^4
  \le \int_s^t \left(\frac{5\varepsilon^2}{\tilde\lambda(v)^2}\mathbb{E}|\tilde\phi_v|^4 +
    6\varepsilon^2 \mathbb{E}|\tilde\phi_v|^2 \frac{L(v)^2}{\tilde\lambda(v)^2}\right) dv.$$ -/
theorem proxyCorrector_fourthMoment_le {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    {φTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    (hφ : IsProxyCorrectorSDE ε dφ gradDφ φTil)
    (hφ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (φTil s ω)) 2 (multiWienerMeasure κ))
    (hφ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (φTil s ω)))
    (hφ4_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ (vecNormSq (φTil s ω)) ^ 2) 2 (multiWienerMeasure κ))
    (hφ4_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ (vecNormSq (φTil s ω)) ^ 2))
    (hφ_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ ∑ j : Fin 2, 2 * φTil s ω j *
          (ε * (dφ j k s + ∑ i : Fin 2, φTil s ω i * gradDφ k s i j))))
    (hφ4_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ 2 * vecNormSq (φTil s ω) *
          (∑ j : Fin 2, 2 * φTil s ω j *
            (ε * (dφ j k s + ∑ i : Fin 2, φTil s ω i * gradDφ k s i j)))))
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, (vecNormSq (φTil t ω)) ^ 2 ∂multiWienerMeasure κ) -
      (∫ ω, (vecNormSq (φTil s ω)) ^ 2 ∂multiWienerMeasure κ) ≤
      ∫ v in Ioc s t,
        (5 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 *
            (∫ ω, (vecNormSq (φTil v ω)) ^ 2 ∂multiWienerMeasure κ) +
          6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 *
            (∫ ω, vecNormSq (φTil v ω) ∂multiWienerMeasure κ)) ∂nnvolume := by
  let P := multiWienerMeasure κ
  have hito4 := isMultiItoProcess_vecNormSq_sq_proxyCorrector hH hIso hSh hφ
    hφ2_bi hφ4_lp hφ4_bi hφ_diff_bi hφ4_diff_bi
  rw [integral_sub_eq_of_isMultiItoProcess hito4 hst]
  have hsub_le {a b : ℝ≥0} : Set.Ioc a b ⊆ Set.Ioc 0 b :=
    Set.Ioc_subset_Ioc_left (zero_le (a := a))
  have hint_lhs : IntegrableOn
      (fun v : ℝ≥0 ↦ ∫ ω,
        (2 * vecNormSq (φTil v ω) *
          (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (φTil v ω) +
            ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) +
        ∑ k : κ, (∑ j : Fin 2, 2 * φTil v ω j *
          (ε * (dφ j k v + ∑ i : Fin 2, φTil v ω i * gradDφ k v i j))) ^ 2) ∂P)
      (Ioc s t) nnvolume := by
    have hm := (hito4.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two
    rw [timeMeasure_eq_nnvolume_restrict] at hm
    rw [IntegrableOn, ← Measure.restrict_restrict_of_subset (hsub_le (a := s) (b := t))]
    exact (hm.integral_prod_left.integrableOn (s := Ioc 0 t)).mono_set hsub_le
  have hint_rhs : IntegrableOn
      (fun v : ℝ≥0 ↦
        5 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 * (∫ ω, (vecNormSq (φTil v ω)) ^ 2 ∂P) +
        6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 *
          (∫ ω, vecNormSq (φTil v ω) ∂P)) (Ioc s t) nnvolume := by
    have hm4 := (hφ4_bi.memLp_timeMeasure t).integrable one_le_two
    have hm2 := (hφ2_bi.memLp_timeMeasure t).integrable one_le_two
    rw [timeMeasure_eq_nnvolume_restrict] at hm4 hm2
    have h4_int : IntegrableOn (fun v : ℝ≥0 ↦ ∫ ω, (vecNormSq (φTil v ω)) ^ 2 ∂P)
        (Ioc s t) nnvolume := by
      rw [IntegrableOn, ← Measure.restrict_restrict_of_subset (hsub_le (a := s) (b := t))]
      exact (hm4.integral_prod_left.integrableOn (s := Ioc 0 t)).mono_set hsub_le
    have h2_int : IntegrableOn (fun v : ℝ≥0 ↦ ∫ ω, vecNormSq (φTil v ω) ∂P)
        (Ioc s t) nnvolume := by
      rw [IntegrableOn, ← Measure.restrict_restrict_of_subset (hsub_le (a := s) (b := t))]
      exact (hm2.integral_prod_left.integrableOn (s := Ioc 0 t)).mono_set hsub_le
    have hc1 : ContinuousOn (fun v : ℝ≥0 ↦ 5 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) (Icc 0 t) := by
      refine continuousOn_const.div ?_ fun v _ ↦ pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg)
      exact (Real.continuous_sqrt.comp (continuous_const.add
        (continuous_const.mul NNReal.continuous_coe))).continuousOn.pow 2
    have hc2 : ContinuousOn
        (fun v : ℝ≥0 ↦ 6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2)
        (Icc 0 t) := by
      refine (continuousOn_const.mul ((Real.continuous_exp.comp
        NNReal.continuous_coe).continuousOn.pow 2)).div ?_ fun v _ ↦
        pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg)
      exact (Real.continuous_sqrt.comp (continuous_const.add
        (continuous_const.mul NNReal.continuous_coe))).continuousOn.pow 2
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
    exact (h4_int.bdd_mul
        ((hc1.aestronglyMeasurable measurableSet_Icc).mono_set (hsub_le.trans Ioc_subset_Icc_self))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ hC₁ v ⟨zero_le (a := v), hv.2⟩)).add
      (h2_int.bdd_mul
        ((hc2.aestronglyMeasurable measurableSet_Icc).mono_set (hsub_le.trans Ioc_subset_Icc_self))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ hC₂ v ⟨zero_le (a := v), hv.2⟩))
  refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun v _ ↦ ?_
  have hint_v4 : Integrable (fun ω ↦ (vecNormSq (φTil v ω)) ^ 2) P :=
    (hφ4_lp v).integrable one_le_two
  have hint_v2 : Integrable (fun ω ↦ vecNormSq (φTil v ω)) P :=
    (hφ2_lp v).integrable one_le_two
  have hint_ω_rhs : Integrable (fun ω ↦
      (5 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) * (vecNormSq (φTil v ω)) ^ 2 +
      (6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) *
        vecNormSq (φTil v ω)) P :=
    (hint_v4.const_mul _).add (hint_v2.const_mul _)
  have hint_ω_lhs : Integrable (fun ω ↦
      2 * vecNormSq (φTil v ω) *
        (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (φTil v ω) +
          ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) +
      ∑ k : κ, (∑ j : Fin 2, 2 * φTil v ω j *
        (ε * (dφ j k v + ∑ i : Fin 2, φTil v ω i * gradDφ k v i j))) ^ 2) P := by
    refine hint_ω_rhs.mono' ?_ (.of_forall fun ω ↦ ?_)
    · exact ((hito4.brownianIntegrable_drift.isStronglyPredictable.stronglyAdapted v).mono
        ((multiWienerFiltration κ).le v)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg two_pos.le (vecNormSq_nonneg _)) (add_nonneg
          (mul_nonneg (div_nonneg (sq_nonneg ε) (by positivity)) (vecNormSq_nonneg _))
          (div_nonneg (mul_nonneg (sq_nonneg ε) (sq_nonneg _)) (by positivity))))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      exact proxyCorrector_fourth_drift_le hH hIso hSh (φTil v ω) v
  have hmono_ω := integral_mono hint_ω_lhs hint_ω_rhs fun ω ↦
    proxyCorrector_fourth_drift_le hH hIso hSh (φTil v ω) v
  have hadd_rhs := integral_add
    (hint_v4.const_mul (5 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2))
    (hint_v2.const_mul (6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2))
  rw [hadd_rhs,
    integral_const_mul (5 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2)
      (fun ω ↦ (vecNormSq (φTil v ω)) ^ 2),
    integral_const_mul (6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2)
      (fun ω ↦ vecNormSq (φTil v ω))] at hmono_ω
  exact hmono_ω

/-- **Step 3 a priori bound (`\label{eqn4mb}`)**: for $0 \le \varepsilon^2 \le 1$ and all $s \ge 0$,
$$\mathbb{E}|\tilde\phi_s|^4 \le 9096 \varepsilon^4 \frac{L(s)^4}{\tilde\lambda(s)^4}.$$ -/
theorem proxyCorrector_fourthMoment_bound {κ : Type*} [Fintype κ] {ε : ℝ} (hε : ε ^ 2 ≤ 1)
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    {φTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    (hφ : IsProxyCorrectorSDE ε dφ gradDφ φTil)
    (hφ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (φTil s ω)) 2 (multiWienerMeasure κ))
    (hφ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (φTil s ω)))
    (hφ4_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ (vecNormSq (φTil s ω)) ^ 2) 2 (multiWienerMeasure κ))
    (hφ4_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ (vecNormSq (φTil s ω)) ^ 2))
    (hφ_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ ∑ j : Fin 2, 2 * φTil s ω j *
          (ε * (dφ j k s + ∑ i : Fin 2, φTil s ω i * gradDφ k s i j))))
    (hφ4_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ 2 * vecNormSq (φTil s ω) *
          (∑ j : Fin 2, 2 * φTil s ω j *
            (ε * (dφ j k s + ∑ i : Fin 2, φTil s ω i * gradDφ k s i j)))))
    (s : ℝ≥0) :
    (∫ ω, (vecNormSq (φTil s ω)) ^ 2 ∂multiWienerMeasure κ) ≤
      9096 * ε ^ 4 * (scaleL (s : ℝ)) ^ 4 / (effDiffProxy ε (s : ℝ)) ^ 4 := by
  let P := multiWienerMeasure κ
  have hito4 := isMultiItoProcess_vecNormSq_sq_proxyCorrector hH hIso hSh hφ
    hφ2_bi hφ4_lp hφ4_bi hφ_diff_bi hφ4_diff_bi
  have hW_cont (k : κ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hM0_val : ∫ ω, (vecNormSq (φTil 0 ω)) ^ 2 ∂P = 0 := by
    have heq := hito4.integral_eq hW_cont 0
    rw [Set.Ioc_self, setIntegral_empty] at heq
    simpa only [zero_add, add_zero, sq, zero_mul, integral_zero] using heq
  rcases eq_or_ne ε 0 with rfl | hε_ne
  · have hsub := proxyCorrector_fourthMoment_le hH hIso hSh hφ
      hφ2_lp hφ2_bi hφ4_lp hφ4_bi hφ_diff_bi hφ4_diff_bi (zero_le (a := s))
    rw [hM0_val, sub_zero] at hsub
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, mul_zero, zero_div, add_zero, integral_zero] using hsub
  let M (r : ℝ) : ℝ := ∫ ω, (vecNormSq (φTil r.toNNReal ω)) ^ 2 ∂P
  let R (r : ℝ) : ℝ := 48 * ε ^ 4 * (scaleL r) ^ 4 / (effDiffProxy ε r) ^ 4
  have hM0 : M 0 = 0 := by dsimp only [M]; rw [Real.toNNReal_zero]; exact hM0_val
  have hM_cont : ContinuousOn M (Ici 0) :=
    ((continuous_integral_of_isMultiItoProcess hito4).comp continuous_real_toNNReal).continuousOn
  have hR_cont : ContinuousOn R (Ici 0) := by
    refine (continuousOn_const.mul (Real.continuous_exp.continuousOn.pow 4)).div ?_ fun r hr ↦
      pow_ne_zero 4 (effDiffProxy_ne_zero hr)
    exact (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.pow 4
  have hM_le : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ →
      M r₂ - M r₁ ≤ ∫ v in r₁..r₂, ((5 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * v) * M v + R v) := by
    intro r₁ r₂ hr₁ hr₁₂
    have hr₂ : 0 ≤ r₂ := hr₁.trans hr₁₂
    let s₁ : ℝ≥0 := r₁.toNNReal
    let s₂ : ℝ≥0 := r₂.toNNReal
    have hs₁₂ : s₁ ≤ s₂ := Real.toNNReal_le_toNNReal hr₁₂
    have hsub := proxyCorrector_fourthMoment_le hH hIso hSh hφ
      hφ2_lp hφ2_bi hφ4_lp hφ4_bi hφ_diff_bi hφ4_diff_bi hs₁₂
    have hpt_le : ∀ v ∈ Ioc s₁ s₂,
        (5 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 * (∫ ω, (vecNormSq (φTil v ω)) ^ 2 ∂P) +
          6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 *
            (∫ ω, vecNormSq (φTil v ω) ∂P)) ≤
        (5 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * (v : ℝ)) * M (v : ℝ) + R (v : ℝ) := by
      intro v _
      have hlam2_sq : (effDiffProxy ε (v : ℝ)) ^ 2 = 1 + ε ^ 2 * (v : ℝ) :=
        effDiffProxy_sq v.coe_nonneg
      have hφ_bd := proxyCorrector_secondMoment_le hε hH hIso hSh hφ hφ2_lp hφ2_bi hφ_diff_bi v
      have hpref_nn : 0 ≤ 6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 := by
        positivity
      have hstep2 :
          6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 *
            (∫ ω, vecNormSq (φTil v ω) ∂P) ≤
          6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 *
            (8 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hφ_bd hpref_nn
      have hstep2_eq :
          6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 *
            (8 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) =
          R (v : ℝ) := by dsimp only [R]; ring
      dsimp only [M]
      rw [Real.toNNReal_coe]
      rw [hlam2_sq] at hstep2 hstep2_eq ⊢
      linarith [hstep2, hstep2_eq]
    have hsub_le : Set.Ioc s₁ s₂ ⊆ Set.Ioc 0 s₂ :=
      Set.Ioc_subset_Ioc_left (zero_le (a := s₁))
    have hint_lhs_int : IntegrableOn
        (fun v : ℝ≥0 ↦
          5 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 * (∫ ω, (vecNormSq (φTil v ω)) ^ 2 ∂P) +
          6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 *
            (∫ ω, vecNormSq (φTil v ω) ∂P)) (Ioc s₁ s₂) nnvolume := by
      have hm4 := (hφ4_bi.memLp_timeMeasure s₂).integrable one_le_two
      have hm2 := (hφ2_bi.memLp_timeMeasure s₂).integrable one_le_two
      rw [timeMeasure_eq_nnvolume_restrict] at hm4 hm2
      have h4_int : IntegrableOn (fun v : ℝ≥0 ↦ ∫ ω, (vecNormSq (φTil v ω)) ^ 2 ∂P)
          (Ioc s₁ s₂) nnvolume := by
        rw [IntegrableOn, ← Measure.restrict_restrict_of_subset hsub_le]
        exact (hm4.integral_prod_left.integrableOn (s := Ioc 0 s₂)).mono_set hsub_le
      have h2_int : IntegrableOn (fun v : ℝ≥0 ↦ ∫ ω, vecNormSq (φTil v ω) ∂P)
          (Ioc s₁ s₂) nnvolume := by
        rw [IntegrableOn, ← Measure.restrict_restrict_of_subset hsub_le]
        exact (hm2.integral_prod_left.integrableOn (s := Ioc 0 s₂)).mono_set hsub_le
      have hc1 : ContinuousOn
          (fun v : ℝ≥0 ↦ 5 * ε ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) (Icc 0 s₂) := by
        refine continuousOn_const.div ?_ fun v _ ↦ pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg)
        exact (Real.continuous_sqrt.comp (continuous_const.add
          (continuous_const.mul NNReal.continuous_coe))).continuousOn.pow 2
      have hc2 : ContinuousOn
          (fun v : ℝ≥0 ↦ 6 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2)
          (Icc 0 s₂) := by
        refine (continuousOn_const.mul ((Real.continuous_exp.comp
          NNReal.continuous_coe).continuousOn.pow 2)).div ?_ fun v _ ↦
          pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg)
        exact (Real.continuous_sqrt.comp (continuous_const.add
          (continuous_const.mul NNReal.continuous_coe))).continuousOn.pow 2
      obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
      obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
      exact (h4_int.bdd_mul
          ((hc1.aestronglyMeasurable measurableSet_Icc).mono_set
            (hsub_le.trans Ioc_subset_Icc_self))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦
            hC₁ v ⟨zero_le (a := v), hv.2⟩)).add
        (h2_int.bdd_mul
          ((hc2.aestronglyMeasurable measurableSet_Icc).mono_set
            (hsub_le.trans Ioc_subset_Icc_self))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦
            hC₂ v ⟨zero_le (a := v), hv.2⟩))
    have hcont_rhs : ContinuousOn (fun v : ℝ ↦
        (5 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * v) * M v + R v) (Icc 0 (s₂ : ℝ)) := by
      refine ((continuousOn_const.div ?_ fun v (hv : v ∈ Icc 0 (s₂ : ℝ)) ↦
        (one_add_sq_mul_pos hv.1).ne').mul (hM_cont.mono Icc_subset_Ici_self)).add
        (hR_cont.mono Icc_subset_Ici_self)
      fun_prop
    have hint_rhs_int : IntegrableOn
        (fun v : ℝ≥0 ↦ (5 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * (v : ℝ)) * M (v : ℝ) + R (v : ℝ))
        (Ioc s₁ s₂) nnvolume := by
      have hc_nn : ContinuousOn
          (fun v : ℝ≥0 ↦ (5 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * (v : ℝ)) * M (v : ℝ) + R (v : ℝ))
          (Icc 0 s₂) :=
        hcont_rhs.comp NNReal.continuous_coe.continuousOn fun v hv ↦
          ⟨v.coe_nonneg, NNReal.coe_le_coe.mpr hv.2⟩
      exact hc_nn.integrableOn_Icc.mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (zero_le (a := s₁))))
    have hmono := setIntegral_mono_on hint_lhs_int hint_rhs_int measurableSet_Ioc hpt_le
    have hconv := setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_le hs₁₂ hcont_rhs
    dsimp only [M, s₁, s₂] at hsub hmono hconv ⊢
    rw [Real.coe_toNNReal r₁ hr₁, Real.coe_toNNReal r₂ hr₂] at hconv
    linarith [hsub, hmono, hconv]
  have hcomp := rpow_ode_integral_le_bound hε_ne (by norm_num : (0 : ℝ) ≤ 5)
    hM0 hM_cont hR_cont hM_le (s : ℝ) s.coe_nonneg
  have hM_s : M (s : ℝ) = ∫ ω, (vecNormSq (φTil s ω)) ^ 2 ∂P := by
    dsimp only [M]; rw [Real.toNNReal_coe]
  rw [hM_s] at hcomp
  let x : ℝ := (effDiffProxy ε (s : ℝ)) ^ 2
  have hx1 : 1 ≤ x := one_le_effDiffProxy_sq s.coe_nonneg
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε_ne
  have hα_ge : 4 ≤ 4 / ε ^ 2 := by
    rw [le_div_iff₀ hε2_pos]; linarith
  have hL4_x : (scaleL (s : ℝ)) ^ 4 = Real.exp (4 / ε ^ 2 * (x - 1)) := by
    calc (scaleL (s : ℝ)) ^ 4 = ((scaleL (s : ℝ)) ^ 2) ^ 2 := by ring
      _ = (Real.exp (2 / ε ^ 2 * (x - 1))) ^ 2 := by
        rw [scaleL_sq_eq_exp_effDiffProxy_sq hε_ne s.coe_nonneg]
      _ = Real.exp (2 * (2 / ε ^ 2 * (x - 1))) := by
        rw [← Real.exp_nat_mul]; ring_nf
      _ = Real.exp (4 / ε ^ 2 * (x - 1)) := by congr 1; ring
  have hint_rew :
      x ^ (5 : ℝ) * ∫ y in (1 : ℝ)..x, y ^ (-(5 : ℝ)) * ((ε ^ 2)⁻¹ * R ((y - 1) / ε ^ 2)) =
      (48 * ε ^ 2 * (scaleL (s : ℝ)) ^ 4 / x ^ 2) *
        ∫ y in (1 : ℝ)..x, (x / y) ^ 7 * Real.exp ((4 / ε ^ 2) * (y - x)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx1] at hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
    have hsub_nn : 0 ≤ (y - 1) / ε ^ 2 := div_nonneg (sub_nonneg.mpr hy.1) hε2_pos.le
    dsimp only [R]
    have hlam4_y : (effDiffProxy ε ((y - 1) / ε ^ 2)) ^ 4 = y ^ 2 := by
      calc (effDiffProxy ε ((y - 1) / ε ^ 2)) ^ 4
          = ((effDiffProxy ε ((y - 1) / ε ^ 2)) ^ 2) ^ 2 := by ring
        _ = (1 + ε ^ 2 * ((y - 1) / ε ^ 2)) ^ 2 := by rw [effDiffProxy_sq hsub_nn]
        _ = y ^ 2 := by congr 1; field_simp [hε2_pos.ne']; ring
    have hL4_y : (scaleL ((y - 1) / ε ^ 2)) ^ 4 = Real.exp (4 / ε ^ 2 * (y - 1)) := by
      calc (scaleL ((y - 1) / ε ^ 2)) ^ 4
          = ((scaleL ((y - 1) / ε ^ 2)) ^ 2) ^ 2 := by ring
        _ = (Real.exp (2 / ε ^ 2 * (y - 1))) ^ 2 := by
          rw [scaleL_sq]; congr 2; field_simp [hε2_pos.ne']
        _ = Real.exp (4 / ε ^ 2 * (y - 1)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hlam4_y, hL4_y, hL4_x, Real.rpow_neg hy_pos.le]
    norm_num
    have hexp_split : Real.exp (4 / ε ^ 2 * (x - 1)) * Real.exp (4 / ε ^ 2 * (y - x)) =
        Real.exp (4 / ε ^ 2 * (y - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp_split]
    have hx7 : x ^ 7 = x ^ 5 * x ^ 2 := by ring
    have hy7 : y ^ 7 = y ^ 5 * y ^ 2 := by ring
    rw [div_pow, hx7, hy7]
    field_simp [hε2_pos.ne', hy_pos.ne', hx_pos.ne']
  have hker := integral_pow_seven_div_mul_exp_le hα_ge hx1
  have hinv_eq : 758 * (4 / ε ^ 2)⁻¹ = (379 / 2) * ε ^ 2 := by
    field_simp [hε2_pos.ne']; ring
  rw [hinv_eq] at hker
  have hpref_nn : 0 ≤ 48 * ε ^ 2 * (scaleL (s : ℝ)) ^ 4 / x ^ 2 := by positivity
  calc (∫ ω, (vecNormSq (φTil s ω)) ^ 2 ∂P)
      ≤ (48 * ε ^ 2 * (scaleL (s : ℝ)) ^ 4 / x ^ 2) *
          ∫ y in (1 : ℝ)..x, (x / y) ^ 7 * Real.exp ((4 / ε ^ 2) * (y - x)) := by
        change (∫ ω, (vecNormSq (φTil s ω)) ^ 2 ∂P) ≤
          x ^ (5 : ℝ) *
            ∫ y in (1 : ℝ)..x, y ^ (-(5 : ℝ)) * ((ε ^ 2)⁻¹ * R ((y - 1) / ε ^ 2)) at hcomp
        rw [hint_rew] at hcomp
        exact hcomp
    _ ≤ (48 * ε ^ 2 * (scaleL (s : ℝ)) ^ 4 / x ^ 2) * ((379 / 2) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hker hpref_nn
    _ = 9096 * ε ^ 4 * (scaleL (s : ℝ)) ^ 4 / (effDiffProxy ε (s : ℝ)) ^ 4 := by
        dsimp only [x]; ring

end StepThree

end Papers.arxiv_2404_00709
