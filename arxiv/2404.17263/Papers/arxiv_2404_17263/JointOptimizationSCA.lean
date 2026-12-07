module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou, "Multiple-Target Detection in Cell-Free
   Massive MIMO-Assisted ISAC", arXiv:2404.17263 (v2), https://arxiv.org/abs/2404.17263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17263.JointOptimizationDefs

/-!
# JAP-OPA Algebraic Reformulations and SCA Soundness

Exact algebraic equivalences between the SINR/MASR constraints in `(P2)` and their
difference-of-squares reformulations, together with SCA conservativeness (`(P3) → (P2) → (P1)`
when binary) and reference-point self-feasibility (`(P1)`/`(P2) → (P3)`).

## Main declarations

- `Papers.arxiv_2404_17263.sinr_ge_iff_sinrReformA`,
  `Papers.arxiv_2404_17263.sinrReformA_iff_sinrReformB`,
  `Papers.arxiv_2404_17263.sinrSCAConstraint_imp_sinrReformB`,
  `Papers.arxiv_2404_17263.sinrSCAConstraint_self_iff`: SINR reformulations and SCA bounds.
- `Papers.arxiv_2404_17263.masr_ge_iff_masrReformA`,
  `Papers.arxiv_2404_17263.masrReformA_iff_masrReformB`,
  `Papers.arxiv_2404_17263.masrSCAConstraint_imp_masrReformB`,
  `Papers.arxiv_2404_17263.masrSCAConstraint_self_iff`: MASR reformulations and SCA bounds.
- `Papers.arxiv_2404_17263.IsP3Feasible.to_isP2Feasible_and_relaxedPower`,
  `Papers.arxiv_2404_17263.IsP3Feasible.to_isP1Feasible_of_binary`,
  `Papers.arxiv_2404_17263.IsP2Feasible.to_isP3Feasible_self`,
  `Papers.arxiv_2404_17263.IsP1Feasible.to_isP3Feasible_self`: feasibility bridges.

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v2`, Section IV-A):
  - Eqs. `(42)`–`(52)`:
    reformulation equivalences and SCA conservativeness.
  - Eq. `(53)` (`\label{JAPpower_final}`, `figure*` float): `(P3)` feasibility properties.
-/

public section

namespace Papers.arxiv_2404_17263

open scoped BigOperators

/-! ### Section 3: Algebraic Reformulations and SCA Soundness -/

private lemma sinrDenom_eq_mu {M K L : ℕ} (ρ : ℝ) (N : ℕ) (β γ : Fin M → Fin K → ℝ)
    (ϱ : Fin M → Fin K → Fin K → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (k : Fin K) :
    sinrDenom ρ N β γ ϱ a ηc ηs k =
      ρ * ∑ m : Fin M, a m * μCoeff ϱ β γ N ηc ηs m k +
        ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * β m k + 1 := by
  have h1 :
      ∑ m : Fin M, ∑ k' : Fin K, a m * ηc m k' * γ m k' * ϱ m k k' =
        ∑ m : Fin M, a m * ∑ k' : Fin K, ηc m k' * γ m k' * ϱ m k k' := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ by ring
  have h2 :
      ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * (1 - a m) * β m k =
        (∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * β m k) -
          ∑ m : Fin M, a m * ∑ l : Fin L, ηs m l * (N : ℝ) * β m k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have h3 :
      ∑ m : Fin M, a m * μCoeff ϱ β γ N ηc ηs m k =
        (∑ m : Fin M, a m * ∑ k' : Fin K, ηc m k' * γ m k' * ϱ m k k') -
          ∑ m : Fin M, a m * ∑ l : Fin L, ηs m l * (N : ℝ) * β m k := by
    simp_rw [μCoeff_def, mul_sub, Finset.sum_sub_distrib]
  rw [sinrDenom_def, h1, h2, h3]
  ring

private lemma sum_sqrt_mul_rho_sq {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (γ : Fin M → Fin K → ℝ) {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ}
    (ha : ∀ m, 0 ≤ a m) (k : Fin K) (hηc : ∀ m, 0 ≤ ηc m k) :
    (∑ m : Fin M, Real.sqrt (a m * ρ * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 =
      ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 := by
  have hterm :
      ∀ m : Fin M,
        Real.sqrt (a m * ρ * ηc m k) * γ m k * fCoeff S W N m k =
          Real.sqrt ρ * (Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) := by
    intro m
    have hmul : a m * ρ * ηc m k = (a m * ηc m k) * ρ := by ring
    rw [hmul, Real.sqrt_mul (mul_nonneg (ha m) (hηc m))]
    ring
  simp_rw [hterm, ← Finset.mul_sum, mul_pow, Real.sq_sqrt hρ]

/-- Equivalence between `t ≤ sinrFromCoeff ... k` and Eq. `(43)` (`sinrReformA`). -/
theorem sinr_ge_iff_sinrReformA {M K L : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ}
    {t : ℝ} {k : Fin K}
    (ht : 0 < t) (hρ : 0 ≤ ρ) (ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1)
    (hηc : ∀ m k', 0 ≤ ηc m k') (hηs : ∀ m l, 0 ≤ ηs m l)
    (hβ : ∀ m k', 0 ≤ β m k') (hγ : ∀ m k', 0 ≤ γ m k')
    (hϱ : ∀ m k₁ k₂, 0 ≤ ϱ m k₁ k₂) :
    t ≤ sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k ↔ sinrReformA S W N ρ β γ ϱ a ηc ηs t k := by
  have hden : 0 < sinrDenom ρ N β γ ϱ a ηc ηs k :=
    sinrDenom_pos hρ ha hηc hηs hβ hγ hϱ k
  have hnum :
      (∑ m : Fin M, Real.sqrt (a m * ρ * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 =
        ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 :=
    sum_sqrt_mul_rho_sq S W N hρ γ (fun m ↦ (ha m).1) k (fun m ↦ hηc m k)
  rw [sinrFromCoeff_def, sinrReformA_iff, ← sinrDenom_def, ← sinrDenom_eq_mu, hnum]
  rw [le_div_iff₀ hden, le_div_iff₀ ht, mul_comm t (sinrDenom ρ N β γ ϱ a ηc ηs k)]

/-- Equivalence between Eq. `(43)` (`sinrReformA`) and Eq. `(45)` (`sinrReformB`) for
`0 < ρ`. -/
theorem sinrReformA_iff_sinrReformB {M K L : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ}
    {t : ℝ} {k : Fin K}
    (hρ : 0 < ρ) (ha : ∀ m, 0 ≤ a m) (hηc : ∀ m, 0 ≤ ηc m k) :
    sinrReformA S W N ρ β γ ϱ a ηc ηs t k ↔ sinrReformB S W N ρ β γ ϱ a ηc ηs t k := by
  have hnum :
      (∑ m : Fin M, Real.sqrt (a m * ρ * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 =
        ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 :=
    sum_sqrt_mul_rho_sq S W N hρ.le γ ha k hηc
  have h4ρ : 0 < 4 / ρ := by positivity
  have hsq :
      (2 * ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 / t =
        (4 / ρ) *
          (ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 / t) := by
    field_simp [hρ.ne']
    ring
  have hdiffsq :
      ∀ m : Fin M,
        (a m + μCoeff ϱ β γ N ηc ηs m k) ^ 2 =
          (a m - μCoeff ϱ β γ N ηc ηs m k) ^ 2 + 4 * (a m * μCoeff ϱ β γ N ηc ηs m k) := by
    intro m; ring
  have hleft :
      (4 / ρ) *
          (ρ * ∑ m : Fin M, a m * μCoeff ϱ β γ N ηc ηs m k +
            ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * β m k + 1) =
        4 * ∑ m : Fin M, a m * μCoeff ϱ β γ N ηc ηs m k +
          4 * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * β m k + 4 / ρ := by
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hρ.ne', mul_one]
  rw [sinrReformA_iff, sinrReformB_iff, hnum]
  constructor <;> intro h
  · have hm := mul_le_mul_of_nonneg_left h h4ρ.le
    rw [hleft, ← hsq] at hm
    simp_rw [hdiffsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  · have hm := h
    simp_rw [hdiffsq, Finset.sum_add_distrib, ← Finset.mul_sum] at hm
    have h4 :
        (4 / ρ) *
            (ρ * ∑ m : Fin M, a m * μCoeff ϱ β γ N ηc ηs m k +
              ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * β m k + 1) ≤
          (4 / ρ) *
            (ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 / t) := by
      rw [hleft, ← hsq]
      linarith
    exact le_of_mul_le_mul_left h4 h4ρ

/-- SCA SINR constraint Eq. `(48)` / `(53b)` implies `sinrReformB` when `0 < t` and `0 < t₀`. -/
theorem sinrSCAConstraint_imp_sinrReformB {M K L : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {ρ : ℝ} {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ}
    {a₀ : Fin M → ℝ} {ηc₀ : Fin M → Fin K → ℝ} {ηs₀ : Fin M → Fin L → ℝ} {t₀ : ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ} {k : Fin K}
    (ht : 0 < t) (ht₀ : 0 < t₀)
    (h : sinrSCAConstraint S W N ρ β γ ϱ a₀ ηc₀ ηs₀ t₀ a ηc ηs t k) :
    sinrReformB S W N ρ β γ ϱ a ηc ηs t k := by
  rw [sinrSCAConstraint_iff] at h
  rw [sinrReformB_iff]
  have hdiv :=
    sq_div_ge_linear_sca
      (x := 2 * ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k)
      (x₀ := 2 * ∑ m : Fin M, Real.sqrt (a₀ m * ηc₀ m k) * γ m k * fCoeff S W N m k)
      ht ht₀
  have hq :
      qCoeff S W N γ a₀ ηc₀ t₀ k *
          (4 * ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k -
            qCoeff S W N γ a₀ ηc₀ t₀ k * t) ≤
        (2 * ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 / t := by
    rw [qCoeff_def]
    linarith [hdiv]
  have hsum :
      ∑ m : Fin M,
          (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k) *
            (2 * (a m - μCoeff ϱ β γ N ηc ηs m k) - (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k)) ≤
        ∑ m : Fin M, (a m - μCoeff ϱ β γ N ηc ηs m k) ^ 2 :=
    Finset.sum_le_sum fun m _ ↦
      sq_ge_linear_sca (a m - μCoeff ϱ β γ N ηc ηs m k) (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k)
  linarith

/-- At the reference point `(a₀, ηc₀, ηs₀, t₀)`, `sinrSCAConstraint` is equivalent to
`sinrReformB` for `t₀ ≠ 0`. -/
theorem sinrSCAConstraint_self_iff {M K L : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ}
    {a₀ : Fin M → ℝ} {ηc₀ : Fin M → Fin K → ℝ} {ηs₀ : Fin M → Fin L → ℝ} {t₀ : ℝ}
    {k : Fin K} (ht₀ : t₀ ≠ 0) :
    sinrSCAConstraint S W N ρ β γ ϱ a₀ ηc₀ ηs₀ t₀ a₀ ηc₀ ηs₀ t₀ k ↔
      sinrReformB S W N ρ β γ ϱ a₀ ηc₀ ηs₀ t₀ k := by
  have hq :
      qCoeff S W N γ a₀ ηc₀ t₀ k *
          (4 * ∑ m : Fin M, Real.sqrt (a₀ m * ηc₀ m k) * γ m k * fCoeff S W N m k -
            qCoeff S W N γ a₀ ηc₀ t₀ k * t₀) =
        (2 * ∑ m : Fin M, Real.sqrt (a₀ m * ηc₀ m k) * γ m k * fCoeff S W N m k) ^ 2 / t₀ := by
    rw [qCoeff_def]
    field_simp [ht₀]
    ring
  have hsum :
      ∑ m : Fin M,
          (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k) *
            (2 * (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k) -
              (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k)) =
        ∑ m : Fin M, (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k) ^ 2 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [sinrSCAConstraint_iff, sinrReformB_iff]
  dsimp only
  rw [hq, hsum]

private lemma masr_expand {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (l : Fin L) :
    (∑ m : Fin M, (1 - a m) * (N : ℝ) ^ 2 * ηs m l) -
        κ * masrDenom d lam S W N θ a ηc ηs γ l =
      (∑ m : Fin M, (N : ℝ) ^ 2 * ηs m l) -
        (∑ m : Fin M, a m * ωCoeff d lam S W N θ γ κ ηc ηs m l +
          κ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
            ηs m l' *
              ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2) := by
  have hA :
      ∑ m : Fin M, (1 - a m) * (N : ℝ) ^ 2 * ηs m l =
        (∑ m : Fin M, (N : ℝ) ^ 2 * ηs m l) - ∑ m : Fin M, a m * ((N : ℝ) ^ 2 * ηs m l) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hB :
      ∑ m : Fin M, a m * ωCoeff d lam S W N θ γ κ ηc ηs m l =
        (∑ m : Fin M, a m * ((N : ℝ) ^ 2 * ηs m l)) +
          κ * (∑ m : Fin M, ∑ k : Fin K, a m * ηc m k * γ m k * νCoeff S W N m k) -
          κ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
            a m * (ηs m l' *
              ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2) := by
    simp_rw [ωCoeff_def, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 :
        ∑ m : Fin M, a m * (κ * ∑ k : Fin K, ηc m k * γ m k * νCoeff S W N m k) =
          κ * ∑ m : Fin M, ∑ k : Fin K, a m * ηc m k * γ m k * νCoeff S W N m k := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 :
        ∑ m : Fin M, a m * (κ * ∑ l' ∈ Finset.univ.erase l,
            ηs m l' *
              ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2) =
          κ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
            a m * (ηs m l' *
              ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l' _ ↦ by ring
    rw [h1, h2]
  have hC :
      ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
          (1 - a m) * ηs m l' *
            ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 =
        (∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
          ηs m l' *
            ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2) -
        ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
          a m * (ηs m l' *
            ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l' _ ↦ by ring
  rw [masrDenom_def, hA, hB, hC]
  ring

/-- Equivalence between `κ ≤ masrClosed ... l` and Eq. `(49)` (`masrReformA`) under positive
MASR denominator. -/
theorem masr_ge_iff_masrReformA {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {θ : Fin M → Fin L → ℝ} {γ : Fin M → Fin K → ℝ} {κ : ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {l : Fin L}
    (hden : 0 < masrDenom d lam S W N θ a ηc ηs γ l) :
    κ ≤ masrClosed d lam S W N θ a ηc ηs γ l ↔ masrReformA d lam S W N θ γ κ a ηc ηs l := by
  rw [masrClosed_def, ← masrDenom_def, le_div_iff₀ hden, masrReformA_iff]
  have hexp := masr_expand d lam S W N θ γ κ a ηc ηs l
  constructor <;> intro h <;> linarith

/-- Equivalence between Eq. `(49)` (`masrReformA`) and Eq. `(51)` (`masrReformB`). -/
theorem masrReformA_iff_masrReformB {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)}
    {N : ℕ} {θ : Fin M → Fin L → ℝ} {γ : Fin M → Fin K → ℝ} {κ : ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {l : Fin L} :
    masrReformA d lam S W N θ γ κ a ηc ηs l ↔ masrReformB d lam S W N θ γ κ a ηc ηs l := by
  have hdiffsq :
      ∀ m : Fin M,
        (a m + ωCoeff d lam S W N θ γ κ ηc ηs m l) ^ 2 =
          (a m - ωCoeff d lam S W N θ γ κ ηc ηs m l) ^ 2 +
            4 * (a m * ωCoeff d lam S W N θ γ κ ηc ηs m l) := by
    intro m; ring
  rw [masrReformA_iff, masrReformB_iff]
  simp_rw [hdiffsq, Finset.sum_add_distrib, ← Finset.mul_sum]
  constructor <;> intro h <;> linarith

/-- SCA MASR constraint Eq. `(52)` / `(53c)` implies `masrReformB`. -/
theorem masrSCAConstraint_imp_masrReformB {M K L : ℕ} {d lam : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {θ : Fin M → Fin L → ℝ} {γ : Fin M → Fin K → ℝ}
    {κ : ℝ} {a₀ : Fin M → ℝ} {ηc₀ : Fin M → Fin K → ℝ} {ηs₀ : Fin M → Fin L → ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {l : Fin L}
    (h : masrSCAConstraint d lam S W N θ γ κ a₀ ηc₀ ηs₀ a ηc ηs l) :
    masrReformB d lam S W N θ γ κ a ηc ηs l := by
  rw [masrSCAConstraint_iff] at h
  rw [masrReformB_iff]
  have hsum :
      ∑ m : Fin M,
          (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l) *
            (2 * (a m - ωCoeff d lam S W N θ γ κ ηc ηs m l) -
              (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l)) ≤
        ∑ m : Fin M, (a m - ωCoeff d lam S W N θ γ κ ηc ηs m l) ^ 2 :=
    Finset.sum_le_sum fun m _ ↦
      sq_ge_linear_sca (a m - ωCoeff d lam S W N θ γ κ ηc ηs m l)
        (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l)
  linarith

/-- At the reference point `(a₀, ηc₀, ηs₀)`, `masrSCAConstraint` is equivalent to
`masrReformB`. -/
theorem masrSCAConstraint_self_iff {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)}
    {N : ℕ} {θ : Fin M → Fin L → ℝ} {γ : Fin M → Fin K → ℝ} {κ : ℝ}
    {a₀ : Fin M → ℝ} {ηc₀ : Fin M → Fin K → ℝ} {ηs₀ : Fin M → Fin L → ℝ} {l : Fin L} :
    masrSCAConstraint d lam S W N θ γ κ a₀ ηc₀ ηs₀ a₀ ηc₀ ηs₀ l ↔
      masrReformB d lam S W N θ γ κ a₀ ηc₀ ηs₀ l := by
  have hsum :
      ∑ m : Fin M,
          (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l) *
            (2 * (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l) -
              (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l)) =
        ∑ m : Fin M, (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l) ^ 2 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [masrSCAConstraint_iff, masrReformB_iff, hsum]
  rw [add_comm (∑ m : Fin M, (a₀ m + ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l) ^ 2)]

private lemma sinrSCAConstraint_exists_pos_term {M K L : ℕ} {S W : Fin M → Finset (Fin K)}
    {N : ℕ} {ρ : ℝ} {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ}
    {a₀ : Fin M → ℝ} {ηc₀ : Fin M → Fin K → ℝ} {ηs₀ : Fin M → Fin L → ℝ} {t₀ : ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ} (k : Fin K)
    (ht : 0 < t) (ht₀ : 0 < t₀) (hρ : 0 < ρ) (ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1)
    (hηc : ∀ m k', 0 ≤ ηc m k') (hηs : ∀ m l, 0 ≤ ηs m l)
    (hβ : ∀ m k', 0 ≤ β m k') (hγ : ∀ m k', 0 ≤ γ m k') (hϱ : ∀ m k₁ k₂, 0 ≤ ϱ m k₁ k₂)
    (hsca : sinrSCAConstraint S W N ρ β γ ϱ a₀ ηc₀ ηs₀ t₀ a ηc ηs t k) :
    ∃ m : Fin M, 0 < a m * ηc m k * γ m k := by
  have hB := sinrSCAConstraint_imp_sinrReformB ht ht₀ hsca
  have hA := (sinrReformA_iff_sinrReformB hρ (fun m ↦ (ha m).1) (fun m ↦ hηc m k)).mpr hB
  have hsinr :=
    (sinr_ge_iff_sinrReformA ht hρ.le ha hηc hηs hβ hγ hϱ).mpr hA
  have hpos : 0 < sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k := lt_of_lt_of_le ht hsinr
  rw [sinrFromCoeff_def, ← sinrDenom_def] at hpos
  have hden : 0 < sinrDenom ρ N β γ ϱ a ηc ηs k :=
    sinrDenom_pos hρ.le ha hηc hηs hβ hγ hϱ k
  have hnum :
      0 < ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 := by
    by_contra hle
    push Not at hle
    have hdiv :
        ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 /
            sinrDenom ρ N β γ ϱ a ηc ηs k ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle hden.le
    linarith
  have hsq :
      (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hnum
    exact lt_irrefl 0 hnum
  have hsum : ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k ≠ 0 :=
    fun hz ↦ hsq (by simp [hz])
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  refine ⟨m, ?_⟩
  have ha0 : 0 ≤ a m := (ha m).1
  have hη0 : 0 ≤ ηc m k := hηc m k
  have hγ0 : 0 ≤ γ m k := hγ m k
  have hane : a m ≠ 0 := by
    intro hae
    apply hm
    simp [hae]
  have hηne : ηc m k ≠ 0 := by
    intro hηe
    apply hm
    simp [hηe]
  have hγne : γ m k ≠ 0 := by
    intro hγe
    apply hm
    simp [hγe]
  exact mul_pos (mul_pos (lt_of_le_of_ne ha0 hane.symm) (lt_of_le_of_ne hη0 hηne.symm))
    (lt_of_le_of_ne hγ0 hγne.symm)

/-- Under `IsP3Feasible`, `NeZero K`, `IsUEPartition`, and `|S_m| < N`, every MASR denominator
is strictly positive. -/
theorem IsP3Feasible.masrDenom_pos {M K L : ℕ} [NeZero K] {d lam : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a₀ : Fin M → ℝ} {ηc₀ : Fin M → Fin K → ℝ} {ηs₀ : Fin M → Fin L → ℝ} {t₀ : ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ}
    (hp3 : IsP3Feasible d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ a ηc ηs t)
    (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N) (ht₀ : 0 < t₀) (hρ : 0 < ρ)
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k) (hϱ : ∀ m k k', 0 ≤ ϱ m k k')
    (l : Fin L) : 0 < masrDenom d lam S W N θ a ηc ηs γ l := by
  obtain ⟨hsinr, _, _, _, ha, hηc, hηs, ht⟩ := (isP3Feasible_iff).mp hp3
  let k₀ : Fin K := 0
  obtain ⟨m₀, hm₀⟩ :=
    sinrSCAConstraint_exists_pos_term k₀ ht ht₀ hρ ha hηc hηs hβ hγ hϱ (hsinr k₀)
  have hν : 0 < νCoeff S W N m₀ k₀ := νCoeff_pos hP hN m₀ k₀
  have hterm : 0 < a m₀ * ηc m₀ k₀ * γ m₀ k₀ * νCoeff S W N m₀ k₀ := mul_pos hm₀ hν
  have hinner :
      a m₀ * ηc m₀ k₀ * γ m₀ k₀ * νCoeff S W N m₀ k₀ ≤
        ∑ k : Fin K, a m₀ * ηc m₀ k * γ m₀ k * νCoeff S W N m₀ k :=
    Finset.single_le_sum (f := fun k ↦ a m₀ * ηc m₀ k * γ m₀ k * νCoeff S W N m₀ k)
      (fun k _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (ha m₀).1 (hηc m₀ k)) (hγ m₀ k))
        (νCoeff_pos hP hN m₀ k).le)
      (Finset.mem_univ k₀)
  have houter :
      (∑ k : Fin K, a m₀ * ηc m₀ k * γ m₀ k * νCoeff S W N m₀ k) ≤
        ∑ m : Fin M, ∑ k : Fin K, a m * ηc m k * γ m k * νCoeff S W N m k :=
    Finset.single_le_sum
      (f := fun m ↦ ∑ k : Fin K, a m * ηc m k * γ m k * νCoeff S W N m k)
      (fun m _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (ha m).1 (hηc m k)) (hγ m k))
          (νCoeff_pos hP hN m k).le)
      (Finset.mem_univ m₀)
  have hsdl :
      0 ≤ ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
        (1 - a m) * ηs m l' *
          ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun l' _ ↦ by
      have ha1 : 0 ≤ 1 - a m := sub_nonneg.mpr (ha m).2
      have hη : 0 ≤ ηs m l' := hηs m l'
      positivity
  rw [masrDenom_def]
  linarith

/-- SCA conservativeness: any `(P3)`-feasible point centered at `(a₀, ηc₀, ηs₀, t₀)` satisfies
`(P2)` feasibility as well as `cAPPowerSum ≤ a m` and relaxed S-AP power bound
`sAPPowerSum ≤ (1 - a_m ^ 2) / N`. -/
theorem IsP3Feasible.to_isP2Feasible_and_relaxedPower {M K L : ℕ} [NeZero K] {d lam : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a₀ : Fin M → ℝ} {ηc₀ : Fin M → Fin K → ℝ} {ηs₀ : Fin M → Fin L → ℝ} {t₀ : ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ}
    (hp3 : IsP3Feasible d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ a ηc ηs t)
    (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N) (ht₀ : 0 < t₀) (hρ : 0 < ρ)
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k) (hϱ : ∀ m k k', 0 ≤ ϱ m k k') :
    IsP2Feasible d lam S W N ρ θ β γ ϱ κ a₀ a ηc ηs t ∧
      (∀ m : Fin M, cAPPowerSum S W N ηc γ m ≤ a m) ∧
      (∀ m : Fin M, sAPPowerSum ηs m ≤ (1 - a m ^ 2) / (N : ℝ)) := by
  have hden := fun l ↦ hp3.masrDenom_pos hP hN ht₀ hρ hβ hγ hϱ l
  obtain ⟨hsinr, hmasr, hcap, hsap, ha, hηc, hηs, ht⟩ := (isP3Feasible_iff).mp hp3
  refine ⟨(isP2Feasible_iff).mpr ⟨?_, ?_, hcap, hsap, ha, hηc, hηs⟩, ?_, hsap⟩
  · intro k
    have hB := sinrSCAConstraint_imp_sinrReformB ht ht₀ (hsinr k)
    have hA := (sinrReformA_iff_sinrReformB hρ (fun m ↦ (ha m).1) (fun m ↦ hηc m k)).mpr hB
    exact (sinr_ge_iff_sinrReformA ht hρ.le ha hηc hηs hβ hγ hϱ).mpr hA
  · intro l
    have hB := masrSCAConstraint_imp_masrReformB (hmasr l)
    have hA := masrReformA_iff_masrReformB.mpr hB
    exact (masr_ge_iff_masrReformA (hden l)).mpr hA
  · intro m
    calc
      cAPPowerSum S W N ηc γ m ≤ a₀ m * (2 * a m - a₀ m) := hcap m
      _ ≤ a m ^ 2 := sq_ge_linear_sca (a m) (a₀ m)
      _ ≤ a m := sq_le_self_of_mem_Icc (ha m)

/-- When a `(P3)`-feasible point additionally satisfies binary `a_m ∈ {0, 1}`, it satisfies exact
`(P1)` feasibility (`IsPowerFeasible`). -/
theorem IsP3Feasible.to_isP1Feasible_of_binary {M K L : ℕ} [NeZero K] {d lam : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a₀ : Fin M → ℝ} {ηc₀ : Fin M → Fin K → ℝ} {ηs₀ : Fin M → Fin L → ℝ} {t₀ : ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ}
    (hp3 : IsP3Feasible d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ a ηc ηs t)
    (hbin : ∀ m, a m = 0 ∨ a m = 1)
    (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N) (ht₀ : 0 < t₀) (hρ : 0 < ρ)
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k) (hϱ : ∀ m k k', 0 ≤ ϱ m k k') :
    IsP1Feasible d lam S W N θ γ κ a ηc ηs ∧ t ≤ p1Objective S W N ρ β γ ϱ a ηc ηs := by
  obtain ⟨hp2, hcap, hsap⟩ :=
    hp3.to_isP2Feasible_and_relaxedPower hP hN ht₀ hρ hβ hγ hϱ
  obtain ⟨hsinr, hmasr, _, _, _, hηc, hηs⟩ := (isP2Feasible_iff).mp hp2
  refine ⟨(isP1Feasible_iff).mpr ⟨hmasr, (isPowerFeasible_iff).mpr ⟨hcap, ?_⟩, hbin, hηc, hηs⟩,
    le_p1Objective_iff.mpr hsinr⟩
  intro m
  have hsq : a m ^ 2 = a m := by
    rcases hbin m with ha0 | ha1
    · simp [ha0]
    · simp [ha1]
  simpa [hsq] using hsap m

/-- Positive `MASR` denominator from `(P2)` feasibility with `0 < t`. -/
theorem IsP2Feasible.masrDenom_pos {M K L : ℕ} [NeZero K] {d lam : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ} {a₀ : Fin M → ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ}
    (hp2 : IsP2Feasible d lam S W N ρ θ β γ ϱ κ a₀ a ηc ηs t)
    (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N) (ht : 0 < t) (hρ : 0 < ρ)
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k) (hϱ : ∀ m k k', 0 ≤ ϱ m k k')
    (l : Fin L) : 0 < masrDenom d lam S W N θ a ηc ηs γ l := by
  obtain ⟨hsinr, _, _, _, ha, hηc, hηs⟩ := (isP2Feasible_iff).mp hp2
  let k₀ : Fin K := 0
  have hpos : 0 < sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k₀ := lt_of_lt_of_le ht (hsinr k₀)
  have hden : 0 < sinrDenom ρ N β γ ϱ a ηc ηs k₀ :=
    sinrDenom_pos hρ.le ha hηc hηs hβ hγ hϱ k₀
  rw [sinrFromCoeff_def, ← sinrDenom_def] at hpos
  have hnum :
      0 < ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k₀) * γ m k₀ * fCoeff S W N m k₀) ^ 2 := by
    by_contra hle
    push Not at hle
    have hdiv := div_nonpos_of_nonpos_of_nonneg hle hden.le
    linarith
  have hsum : ∑ m : Fin M, Real.sqrt (a m * ηc m k₀) * γ m k₀ * fCoeff S W N m k₀ ≠ 0 := by
    intro hz
    rw [hz] at hnum
    simp at hnum
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hterm : 0 < a m₀ * ηc m₀ k₀ * γ m₀ k₀ * νCoeff S W N m₀ k₀ := by
    have hane : a m₀ ≠ 0 := fun h ↦ hm₀ (by simp [h])
    have hηne : ηc m₀ k₀ ≠ 0 := fun h ↦ hm₀ (by simp [h])
    have hγne : γ m₀ k₀ ≠ 0 := fun h ↦ hm₀ (by simp [h])
    exact mul_pos
      (mul_pos (mul_pos (lt_of_le_of_ne (ha m₀).1 hane.symm)
          (lt_of_le_of_ne (hηc m₀ k₀) hηne.symm))
        (lt_of_le_of_ne (hγ m₀ k₀) hγne.symm))
      (νCoeff_pos hP hN m₀ k₀)
  have hinner :
      a m₀ * ηc m₀ k₀ * γ m₀ k₀ * νCoeff S W N m₀ k₀ ≤
        ∑ k : Fin K, a m₀ * ηc m₀ k * γ m₀ k * νCoeff S W N m₀ k :=
    Finset.single_le_sum (f := fun k ↦ a m₀ * ηc m₀ k * γ m₀ k * νCoeff S W N m₀ k)
      (fun k _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (ha m₀).1 (hηc m₀ k)) (hγ m₀ k))
        (νCoeff_pos hP hN m₀ k).le)
      (Finset.mem_univ k₀)
  have houter :
      (∑ k : Fin K, a m₀ * ηc m₀ k * γ m₀ k * νCoeff S W N m₀ k) ≤
        ∑ m : Fin M, ∑ k : Fin K, a m * ηc m k * γ m k * νCoeff S W N m k :=
    Finset.single_le_sum
      (f := fun m ↦ ∑ k : Fin K, a m * ηc m k * γ m k * νCoeff S W N m k)
      (fun m _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (ha m).1 (hηc m k)) (hγ m k))
          (νCoeff_pos hP hN m k).le)
      (Finset.mem_univ m₀)
  have hsdl :
      0 ≤ ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
        (1 - a m) * ηs m l' *
          ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun l' _ ↦ by
      have ha1 : 0 ≤ 1 - a m := sub_nonneg.mpr (ha m).2
      have hη : 0 ≤ ηs m l' := hηs m l'
      positivity
  rw [masrDenom_def]
  linarith

/-- Reference-point self-feasibility: any `(P2)`-feasible iterate `(a, ηc, ηs, t)` with `0 < t`
is feasible for `(P3)` centered at itself. -/
theorem IsP2Feasible.to_isP3Feasible_self {M K L : ℕ} [NeZero K] {d lam : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ} {a₀ : Fin M → ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ}
    (hp2 : IsP2Feasible d lam S W N ρ θ β γ ϱ κ a₀ a ηc ηs t)
    (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N) (ht : 0 < t) (hρ : 0 < ρ)
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k) (hϱ : ∀ m k k', 0 ≤ ϱ m k k') :
    IsP3Feasible d lam S W N ρ θ β γ ϱ κ a ηc ηs t a ηc ηs t := by
  have hden := fun l ↦ hp2.masrDenom_pos hP hN ht hρ hβ hγ hϱ l
  obtain ⟨hsinr, hmasr, hcap, hsap, ha, hηc, hηs⟩ := (isP2Feasible_iff).mp hp2
  refine (isP3Feasible_iff).mpr ⟨?_, ?_, ?_, hsap, ha, hηc, hηs, ht⟩
  · intro k
    have hA := (sinr_ge_iff_sinrReformA ht hρ.le ha hηc hηs hβ hγ hϱ).mp (hsinr k)
    have hB := (sinrReformA_iff_sinrReformB hρ (fun m ↦ (ha m).1) (fun m ↦ hηc m k)).mp hA
    exact (sinrSCAConstraint_self_iff ht.ne').mpr hB
  · intro l
    have hA := (masr_ge_iff_masrReformA (hden l)).mp (hmasr l)
    have hB := masrReformA_iff_masrReformB.mp hA
    exact masrSCAConstraint_self_iff.mpr hB
  · intro m
    calc
      cAPPowerSum S W N ηc γ m ≤ a₀ m * (2 * a m - a₀ m) := hcap m
      _ ≤ a m ^ 2 := sq_ge_linear_sca (a m) (a₀ m)
      _ = a m * (2 * a m - a m) := by ring

/-- Any `(P1)`-feasible point satisfies `(P2)` feasibility centered at itself for any
`t ≤ p1Objective`. -/
theorem IsP1Feasible.to_isP2Feasible_self {M K L : ℕ} {d lam : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ}
    (hp1 : IsP1Feasible d lam S W N θ γ κ a ηc ηs)
    (ht : ∀ k : Fin K, t ≤ sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k) :
    IsP2Feasible d lam S W N ρ θ β γ ϱ κ a a ηc ηs t := by
  obtain ⟨hmasr, hpow, hbin, hηc, hηs⟩ := (isP1Feasible_iff).mp hp1
  obtain ⟨hcap, hsap⟩ := (isPowerFeasible_iff).mp hpow
  refine (isP2Feasible_iff).mpr ⟨ht, hmasr, ?_, ?_, ?_, hηc, hηs⟩
  · intro m
    have hsq : a m * (2 * a m - a m) = a m := by
      rcases hbin m with ha0 | ha1
      · simp [ha0]
      · simp [ha1]; norm_num
    rw [hsq]
    exact hcap m
  · intro m
    have hsq : a m ^ 2 = a m := by
      rcases hbin m with ha0 | ha1
      · simp [ha0]
      · simp [ha1]
    rw [hsq]
    exact hsap m
  · intro m
    rcases hbin m with ha0 | ha1
    · simp [ha0]
    · simp [ha1]

/-- Any `(P1)`-feasible point with positive `t ≤ p1Objective` is self-feasible for `(P3)`. -/
theorem IsP1Feasible.to_isP3Feasible_self {M K L : ℕ} [NeZero K] {d lam : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ}
    (hp1 : IsP1Feasible d lam S W N θ γ κ a ηc ηs)
    (htsinr : ∀ k : Fin K, t ≤ sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k)
    (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N) (ht : 0 < t) (hρ : 0 < ρ)
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k) (hϱ : ∀ m k k', 0 ≤ ϱ m k k') :
    IsP3Feasible d lam S W N ρ θ β γ ϱ κ a ηc ηs t a ηc ηs t :=
  (hp1.to_isP2Feasible_self htsinr).to_isP3Feasible_self hP hN ht hρ hβ hγ hϱ

end Papers.arxiv_2404_17263
