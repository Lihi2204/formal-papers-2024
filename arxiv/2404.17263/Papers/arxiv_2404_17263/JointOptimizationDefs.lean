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

public import Papers.arxiv_2404_17263.SystemDefs
public import Mathlib.Analysis.Convex.Function

/-!
# JAP-OPA Inequalities, Coefficients, and Formulations `(P1)`–`(P3)`

Core inequalities, binary mode-selection relaxation, SCA linearization bounds, auxiliary
coefficients, and feasibility/objective definitions for problems `(P1)`, `(P2)`, and `(P3)`
in Section IV-A of the paper.

## Main declarations

- `Papers.arxiv_2404_17263.binary_iff_sq_eq`, `Papers.arxiv_2404_17263.sq_le_self_of_mem_Icc`,
  `Papers.arxiv_2404_17263.sq_ge_linear_sca`, `Papers.arxiv_2404_17263.sq_div_ge_linear_sca`,
  `Papers.arxiv_2404_17263.sqrt_mul_concaveOn`: binary equivalence and SCA inequalities.
- `Papers.arxiv_2404_17263.μCoeff`, `Papers.arxiv_2404_17263.qCoeff`,
  `Papers.arxiv_2404_17263.ωCoeff`: auxiliary SCA coefficients from Eqs. `(44)`, `(47)`,
  and `(50)`.
- `Papers.arxiv_2404_17263.IsP1Feasible`, `Papers.arxiv_2404_17263.p1Objective`,
  `Papers.arxiv_2404_17263.IsP2Feasible`, `Papers.arxiv_2404_17263.IsP3Feasible`,
  `Papers.arxiv_2404_17263.p2PenaltyObj`, `Papers.arxiv_2404_17263.exactPenaltyObj`:
  feasibility predicates and penalized objectives for `(P1)`, `(P2)`, and `(P3)`.

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v2`, Section IV-A):
  - Eq. `(39)`: `IsP1Feasible`, `p1Objective`.
  - Eq. `(41)`: `IsP2Feasible`, `p2PenaltyObj`.
  - Eq. `(40)`, `(46)`: `sq_ge_linear_sca`,
    `sq_div_ge_linear_sca`.
  - Eqs. `(42)`–`(52)`:
    `μCoeff`, `qCoeff`, `ωCoeff`, `sinrReformA`, `sinrReformB`, `sinrSCAConstraint`,
    `masrReformA`, `masrReformB`, `masrSCAConstraint`.
  - Eq. `(53)` (`\label{JAPpower_final}`, `figure*` float): `IsP3Feasible`.

## Formalization Notes

- Eqs. `(41a)` and `(53a)` omit grouping parentheses around `a_m - a_m^{(n)} (2 a_m - a_m^{(n)})`
  inside the sum over `m`; `p2PenaltyObj` uses the mathematically intended grouped sum.
- Replacing `a_m` with `a_m^2` in `(41e)`/`(53e)` relaxes `(39d)` to `(1 - a_m^2)/N` for
  fractional `a_m ∈ (0, 1)` and coincides with `(39d)` at binary points `a_m ∈ {0, 1}`.
-/

public section

namespace Papers.arxiv_2404_17263

open scoped BigOperators

/-! ### Section 1: Core Inequalities, Binary Relaxation, and Coefficient Bounds -/

/-- Binary constraint `a ∈ {0, 1}` is equivalent to `a ∈ [0, 1]` and `a = a ^ 2`. -/
theorem binary_iff_sq_eq (a : ℝ) :
    a ∈ ({0, 1} : Set ℝ) ↔ a ∈ Set.Icc (0 : ℝ) 1 ∧ a = a ^ 2 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · rintro (rfl | rfl) <;> norm_num
  · rintro ⟨_, hsq⟩
    have hfac : a * (a - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with ha0 | ha1
    · exact Or.inl ha0
    · exact Or.inr (sub_eq_zero.mp ha1)

/-- For `a ∈ [0, 1]`, `a ^ 2 ≤ a`. -/
theorem sq_le_self_of_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : a ^ 2 ≤ a := by
  rcases ha with ⟨h0, h1⟩
  nlinarith

/-- First-order linear lower bound `x₀ (2 x - x₀) ≤ x ^ 2` from Eq. `(40)`. -/
theorem sq_ge_linear_sca (x x₀ : ℝ) : x₀ * (2 * x - x₀) ≤ x ^ 2 := by
  nlinarith [sq_nonneg (x - x₀)]

/-- Equality holds in `sq_ge_linear_sca` if and only if `x = x₀`. -/
theorem sq_eq_linear_sca_iff (x x₀ : ℝ) : x₀ * (2 * x - x₀) = x ^ 2 ↔ x = x₀ := by
  constructor
  · intro h
    have hsq : (x - x₀) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    ring

/-- Perspective linear lower bound `(x₀ / y₀) (2 x - (x₀ / y₀) y) ≤ x ^ 2 / y` from
Eq. `(46)`. -/
theorem sq_div_ge_linear_sca {x x₀ y y₀ : ℝ} (hy : 0 < y) (hy₀ : 0 < y₀) :
    (x₀ / y₀) * (2 * x - (x₀ / y₀) * y) ≤ x ^ 2 / y := by
  rw [← sub_nonneg]
  have h :
      x ^ 2 / y - (x₀ / y₀) * (2 * x - (x₀ / y₀) * y) =
        (x * y₀ - x₀ * y) ^ 2 / (y * y₀ ^ 2) := by
    field_simp [hy.ne', hy₀.ne']
    ring
  rw [h]
  positivity

/-- Equality holds in `sq_div_ge_linear_sca` if and only if `x * y₀ = x₀ * y`. -/
theorem sq_div_eq_linear_sca_iff {x x₀ y y₀ : ℝ} (hy : 0 < y) (hy₀ : 0 < y₀) :
    (x₀ / y₀) * (2 * x - (x₀ / y₀) * y) = x ^ 2 / y ↔ x * y₀ = x₀ * y := by
  have h :
      x ^ 2 / y - (x₀ / y₀) * (2 * x - (x₀ / y₀) * y) =
        (x * y₀ - x₀ * y) ^ 2 / (y * y₀ ^ 2) := by
    field_simp [hy.ne', hy₀.ne']
    ring
  constructor
  · intro heq
    have hzero : (x * y₀ - x₀ * y) ^ 2 / (y * y₀ ^ 2) = 0 := by linarith
    have hden : y * y₀ ^ 2 ≠ 0 := by positivity
    have hnum : (x * y₀ - x₀ * y) ^ 2 = 0 := (div_eq_zero_iff.mp hzero).resolve_right hden
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hnum)
  · intro heq
    have hzero : x ^ 2 / y - (x₀ / y₀) * (2 * x - (x₀ / y₀) * y) = 0 := by
      rw [h, sub_eq_zero.mpr heq]
      simp
    linarith

/-- Geometric mean `(x, y) ↦ √(x y)` is concave on `[0, ∞) × [0, ∞)`. -/
theorem sqrt_mul_concaveOn :
    ConcaveOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 * p.2)) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), ?_⟩
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ a b ha hb hab
  simp only [Set.mem_Ici] at hx₁ hx₂ hy₁ hy₂
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : 0 ≤ x₁ * x₂ := mul_nonneg hx₁ hx₂
  have h2 : 0 ≤ y₁ * y₂ := mul_nonneg hy₁ hy₂
  have h3 : 0 ≤ x₁ * y₂ := mul_nonneg hx₁ hy₂
  have h4 : 0 ≤ y₁ * x₂ := mul_nonneg hy₁ hx₂
  have hsqrt :
      Real.sqrt (x₁ * x₂) * Real.sqrt (y₁ * y₂) =
        Real.sqrt (x₁ * y₂) * Real.sqrt (y₁ * x₂) := by
    rw [Real.sqrt_mul hx₁, Real.sqrt_mul hy₁, Real.sqrt_mul hx₁, Real.sqrt_mul hy₁]
    ring
  have hgm :
      2 * (Real.sqrt (x₁ * y₂) * Real.sqrt (y₁ * x₂)) ≤ x₁ * y₂ + y₁ * x₂ := by
    have hsq := sq_nonneg (Real.sqrt (x₁ * y₂) - Real.sqrt (y₁ * x₂))
    nlinarith [Real.sq_sqrt h3, Real.sq_sqrt h4]
  calc
    (a * Real.sqrt (x₁ * x₂) + b * Real.sqrt (y₁ * y₂)) ^ 2
        = a ^ 2 * (Real.sqrt (x₁ * x₂)) ^ 2 +
            2 * (a * b) * (Real.sqrt (x₁ * x₂) * Real.sqrt (y₁ * y₂)) +
            b ^ 2 * (Real.sqrt (y₁ * y₂)) ^ 2 := by ring
    _ = a ^ 2 * (x₁ * x₂) +
          (a * b) * (2 * (Real.sqrt (x₁ * y₂) * Real.sqrt (y₁ * x₂))) +
          b ^ 2 * (y₁ * y₂) := by
        rw [Real.sq_sqrt h1, Real.sq_sqrt h2, hsqrt]
        ring
    _ ≤ a ^ 2 * (x₁ * x₂) + (a * b) * (x₁ * y₂ + y₁ * x₂) + b ^ 2 * (y₁ * y₂) := by
        have hab0 : 0 ≤ a * b := mul_nonneg ha hb
        nlinarith
    _ = (a * x₁ + b * y₁) * (a * x₂ + b * y₂) := by ring

/-- Nonnegativity of `ϱPaperCoeff` under `(S m).card < N` and `0 ≤ γ ≤ β`. -/
theorem ϱPaperCoeff_nonneg {M K : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    (hN : ∀ m, (S m).card < N) {β γ : Fin M → Fin K → ℝ}
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, γ m k ≤ β m k)
    (m : Fin M) (k : Fin K) : 0 ≤ ϱPaperCoeff S W N β γ m k := by
  rw [ϱPaperCoeff_def, ζZ_eq_δStrong, ζM_eq_δWeak]
  have hsub : (0 : ℝ) < (N : ℝ) - ((S m).card : ℝ) := by
    have : ((S m).card : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (hN m)
    linarith
  have hdiff : 0 ≤ β m k - γ m k := sub_nonneg.mpr (hγ m k)
  have h1 := δStrong_nonneg S m k
  have h2 := δWeak_nonneg W m k
  have hβmk := hβ m k
  positivity

/-- Positivity of `νCoeff` when `(S, W)` partitions `Fin K` and `|S_m| < N`. -/
theorem νCoeff_pos {M K : ℕ} {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W)
    {N : ℕ} (hN : ∀ m, (S m).card < N) (m : Fin M) (k : Fin K) : 0 < νCoeff S W N m k := by
  rw [νCoeff_def]
  have hsub : (0 : ℝ) < (N : ℝ) - ((S m).card : ℝ) := by
    have : ((S m).card : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (hN m)
    linarith
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (hN m)
  by_cases hk : k ∈ S m
  · have hW : k ∉ W m := by rw [hP.mem_weak_iff]; exact not_not.mpr hk
    simp [hk, hW, hsub]
  · have hW : k ∈ W m := (hP.mem_weak_iff m k).mpr hk
    simp only [δStrong_of_not_mem hk, zero_div, δWeak_of_mem hW, mul_one, zero_add]
    exact Nat.cast_pos.mpr hNpos

/-- Lower bound `N⁻¹ ≤ νCoeff` when `(S, W)` partitions `Fin K` and `|S_m| < N`. -/
theorem inv_le_νCoeff {M K : ℕ} {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W)
    {N : ℕ} (hN : ∀ m, (S m).card < N) (m : Fin M) (k : Fin K) :
    (N : ℝ)⁻¹ ≤ νCoeff S W N m k := by
  rw [νCoeff_def]
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (hN m)
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  by_cases hk : k ∈ S m
  · have hW : k ∉ W m := by rw [hP.mem_weak_iff]; exact not_not.mpr hk
    have hsub : (0 : ℝ) < (N : ℝ) - ((S m).card : ℝ) := by
      have : ((S m).card : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (hN m)
      linarith
    have hle : (N : ℝ) - ((S m).card : ℝ) ≤ (N : ℝ) := by
      have : (0 : ℝ) ≤ ((S m).card : ℝ) := Nat.cast_nonneg _
      linarith
    simp only [δStrong_of_mem hk, δWeak_of_not_mem hW, mul_zero, add_zero, ← one_div]
    exact one_div_le_one_div_of_le hsub hle
  · have hW : k ∈ W m := (hP.mem_weak_iff m k).mpr hk
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hinv1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
    simp only [δStrong_of_not_mem hk, zero_div, δWeak_of_mem hW, mul_one, zero_add]
    exact le_trans hinv1 hN1

/-- Nonnegativity of `fCoeff` unconditionally from nonnegative indicators. -/
theorem fCoeff_nonneg {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (m : Fin M) (k : Fin K) : 0 ≤ fCoeff S W N m k := by
  rw [fCoeff_def, ζZ_eq_δStrong, ζM_eq_δWeak]
  have h1 := δStrong_nonneg S m k
  have h2 := δWeak_nonneg W m k
  positivity

/-- Upper bound `fCoeff ≤ 1 + N`. -/
theorem fCoeff_le_one_add {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (m : Fin M) (k : Fin K) : fCoeff S W N m k ≤ 1 + (N : ℝ) := by
  rw [fCoeff_def, ζZ_eq_δStrong, ζM_eq_δWeak]
  have h1 := δStrong_le_one S m k
  have h2 := δWeak_le_one W m k
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-! ### Section 2: Auxiliary Coefficients and Formulations `(P1)`–`(P3)` -/

/-- Auxiliary interference-minus-sensing coefficient `μ_{mk}` from Eq. `(44)`. -/
def μCoeff {M K L : ℕ} (ϱ : Fin M → Fin K → Fin K → ℝ) (β γ : Fin M → Fin K → ℝ)
    (N : ℕ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (m : Fin M) (k : Fin K) : ℝ :=
  (∑ k' : Fin K, ηc m k' * γ m k' * ϱ m k k') - (∑ l : Fin L, ηs m l * (N : ℝ) * β m k)

lemma μCoeff_def {M K L : ℕ} (ϱ : Fin M → Fin K → Fin K → ℝ) (β γ : Fin M → Fin K → ℝ)
    (N : ℕ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (m : Fin M) (k : Fin K) :
    μCoeff ϱ β γ N ηc ηs m k =
      (∑ k' : Fin K, ηc m k' * γ m k' * ϱ m k k') -
        (∑ l : Fin L, ηs m l * (N : ℝ) * β m k) :=
  (rfl)

/-- Reference-point ratio `q_k^{(n)}` from Eq. `(47)`. -/
noncomputable def qCoeff {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (γ : Fin M → Fin K → ℝ) (a₀ : Fin M → ℝ) (ηc₀ : Fin M → Fin K → ℝ)
    (t₀ : ℝ) (k : Fin K) : ℝ :=
  (2 * ∑ m : Fin M, Real.sqrt (a₀ m * ηc₀ m k) * γ m k * fCoeff S W N m k) / t₀

lemma qCoeff_def {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (γ : Fin M → Fin K → ℝ) (a₀ : Fin M → ℝ) (ηc₀ : Fin M → Fin K → ℝ)
    (t₀ : ℝ) (k : Fin K) :
    qCoeff S W N γ a₀ ηc₀ t₀ k =
      (2 * ∑ m : Fin M, Real.sqrt (a₀ m * ηc₀ m k) * γ m k * fCoeff S W N m k) / t₀ :=
  (rfl)

/-- Auxiliary MASR coefficient `ω_{ml}` from Eq. `(50)`. -/
noncomputable def ωCoeff {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (m : Fin M) (l : Fin L) : ℝ :=
  (N : ℝ) ^ 2 * ηs m l + κ * ∑ k : Fin K, ηc m k * γ m k * νCoeff S W N m k -
    κ * ∑ l' ∈ Finset.univ.erase l,
      ηs m l' * ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2

lemma ωCoeff_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (m : Fin M) (l : Fin L) :
    ωCoeff d lam S W N θ γ κ ηc ηs m l =
      (N : ℝ) ^ 2 * ηs m l + κ * ∑ k : Fin K, ηc m k * γ m k * νCoeff S W N m k -
        κ * ∑ l' ∈ Finset.univ.erase l,
          ηs m l' * ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ
            ulaResponse d lam (θ m l') N‖ ^ 2 :=
  (rfl)

/-- Denominator of `sinrFromCoeff` for UE `k`. -/
def sinrDenom {M K L : ℕ} (ρ : ℝ) (N : ℕ) (β γ : Fin M → Fin K → ℝ)
    (ϱ : Fin M → Fin K → Fin K → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (k : Fin K) : ℝ :=
  ρ * ∑ m : Fin M, ∑ k' : Fin K, a m * ηc m k' * γ m k' * ϱ m k k' +
    ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * (1 - a m) * β m k + 1

lemma sinrDenom_def {M K L : ℕ} (ρ : ℝ) (N : ℕ) (β γ : Fin M → Fin K → ℝ)
    (ϱ : Fin M → Fin K → Fin K → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (k : Fin K) :
    sinrDenom ρ N β γ ϱ a ηc ηs k =
      ρ * ∑ m : Fin M, ∑ k' : Fin K, a m * ηc m k' * γ m k' * ϱ m k k' +
        ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * (1 - a m) * β m k + 1 :=
  (rfl)

/-- Strict positivity (`≥ 1`) of `sinrDenom` under nonnegative parameters and `a m ∈ [0, 1]`. -/
theorem sinrDenom_pos {M K L : ℕ} {ρ : ℝ} {N : ℕ} {β γ : Fin M → Fin K → ℝ}
    {ϱ : Fin M → Fin K → Fin K → ℝ} {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ}
    {ηs : Fin M → Fin L → ℝ} (hρ : 0 ≤ ρ) (ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1)
    (hηc : ∀ m k, 0 ≤ ηc m k) (hηs : ∀ m l, 0 ≤ ηs m l)
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k)
    (hϱ : ∀ m k k', 0 ≤ ϱ m k k') (k : Fin K) :
    0 < sinrDenom ρ N β γ ϱ a ηc ηs k := by
  rw [sinrDenom_def]
  have h1 : 0 ≤ ∑ m : Fin M, ∑ k' : Fin K, a m * ηc m k' * γ m k' * ϱ m k k' :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k' _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (ha m).1 (hηc m k')) (hγ m k')) (hϱ m k k')
  have h2 : 0 ≤ ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * (1 - a m) * β m k :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun l _ ↦ by
      have ha1 : 0 ≤ 1 - a m := sub_nonneg.mpr (ha m).2
      have hη : 0 ≤ ηs m l := hηs m l
      have hβmk : 0 ≤ β m k := hβ m k
      positivity
  linarith [mul_nonneg hρ h1, mul_nonneg hρ h2]

/-- Denominator of `masrClosed` for sensing zone `l`. -/
noncomputable def masrDenom {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (l : Fin L) : ℝ :=
  ∑ m : Fin M, ∑ k : Fin K, a m * ηc m k * γ m k * νCoeff S W N m k +
    ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
      (1 - a m) * ηs m l' *
        ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2

lemma masrDenom_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (l : Fin L) :
    masrDenom d lam S W N θ a ηc ηs γ l =
      ∑ m : Fin M, ∑ k : Fin K, a m * ηc m k * γ m k * νCoeff S W N m k +
        ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
          (1 - a m) * ηs m l' *
            ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 :=
  (rfl)

/-- Reformulated SINR constraint Eq. `(43)` (`sinrReformA`). -/
def sinrReformA {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (t : ℝ) (k : Fin K) : Prop :=
  ρ * ∑ m : Fin M, a m * μCoeff ϱ β γ N ηc ηs m k +
      ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * β m k + 1 ≤
    (∑ m : Fin M, Real.sqrt (a m * ρ * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 / t

lemma sinrReformA_def {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (t : ℝ) (k : Fin K) :
    sinrReformA S W N ρ β γ ϱ a ηc ηs t k ↔
      ρ * ∑ m : Fin M, a m * μCoeff ϱ β γ N ηc ηs m k +
          ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * β m k + 1 ≤
        (∑ m : Fin M, Real.sqrt (a m * ρ * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 / t :=
  (Iff.rfl)

theorem sinrReformA_iff {M K L : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ}
    {t : ℝ} {k : Fin K} :
    sinrReformA S W N ρ β γ ϱ a ηc ηs t k ↔
      ρ * ∑ m : Fin M, a m * μCoeff ϱ β γ N ηc ηs m k +
          ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * β m k + 1 ≤
        (∑ m : Fin M, Real.sqrt (a m * ρ * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 / t :=
  (Iff.rfl)

/-- Difference-of-squares SINR constraint Eq. `(45)` (`sinrReformB`). -/
def sinrReformB {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (t : ℝ) (k : Fin K) : Prop :=
  ∑ m : Fin M, (a m + μCoeff ϱ β γ N ηc ηs m k) ^ 2 +
      4 * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * β m k + 4 / ρ ≤
    (2 * ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 / t +
      ∑ m : Fin M, (a m - μCoeff ϱ β γ N ηc ηs m k) ^ 2

lemma sinrReformB_def {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (t : ℝ) (k : Fin K) :
    sinrReformB S W N ρ β γ ϱ a ηc ηs t k ↔
      ∑ m : Fin M, (a m + μCoeff ϱ β γ N ηc ηs m k) ^ 2 +
          4 * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * β m k + 4 / ρ ≤
        (2 * ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 / t +
          ∑ m : Fin M, (a m - μCoeff ϱ β γ N ηc ηs m k) ^ 2 :=
  (Iff.rfl)

theorem sinrReformB_iff {M K L : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ}
    {t : ℝ} {k : Fin K} :
    sinrReformB S W N ρ β γ ϱ a ηc ηs t k ↔
      ∑ m : Fin M, (a m + μCoeff ϱ β γ N ηc ηs m k) ^ 2 +
          4 * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * β m k + 4 / ρ ≤
        (2 * ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 / t +
          ∑ m : Fin M, (a m - μCoeff ϱ β γ N ηc ηs m k) ^ 2 :=
  (Iff.rfl)

/-- Linearized SCA SINR constraint Eq. `(48)` / `(53b)` (`sinrSCAConstraint`). -/
def sinrSCAConstraint {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (a₀ : Fin M → ℝ) (ηc₀ : Fin M → Fin K → ℝ) (ηs₀ : Fin M → Fin L → ℝ) (t₀ : ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (t : ℝ) (k : Fin K) : Prop :=
  let q := qCoeff S W N γ a₀ ηc₀ t₀ k
  ∑ m : Fin M, (a m + μCoeff ϱ β γ N ηc ηs m k) ^ 2 +
      4 * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * β m k + 4 / ρ ≤
    q * (4 * ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k - q * t) +
      ∑ m : Fin M,
        (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k) *
          (2 * (a m - μCoeff ϱ β γ N ηc ηs m k) - (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k))

lemma sinrSCAConstraint_def {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (a₀ : Fin M → ℝ) (ηc₀ : Fin M → Fin K → ℝ) (ηs₀ : Fin M → Fin L → ℝ) (t₀ : ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (t : ℝ) (k : Fin K) :
    sinrSCAConstraint S W N ρ β γ ϱ a₀ ηc₀ ηs₀ t₀ a ηc ηs t k ↔
      let q := qCoeff S W N γ a₀ ηc₀ t₀ k
      ∑ m : Fin M, (a m + μCoeff ϱ β γ N ηc ηs m k) ^ 2 +
          4 * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * β m k + 4 / ρ ≤
        q * (4 * ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k - q * t) +
          ∑ m : Fin M,
            (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k) *
              (2 * (a m - μCoeff ϱ β γ N ηc ηs m k) - (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k)) :=
  (Iff.rfl)

theorem sinrSCAConstraint_iff {M K L : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ}
    {a₀ : Fin M → ℝ} {ηc₀ : Fin M → Fin K → ℝ} {ηs₀ : Fin M → Fin L → ℝ} {t₀ : ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ}
    {t : ℝ} {k : Fin K} :
    sinrSCAConstraint S W N ρ β γ ϱ a₀ ηc₀ ηs₀ t₀ a ηc ηs t k ↔
      let q := qCoeff S W N γ a₀ ηc₀ t₀ k
      ∑ m : Fin M, (a m + μCoeff ϱ β γ N ηc ηs m k) ^ 2 +
          4 * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * β m k + 4 / ρ ≤
        q * (4 * ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k - q * t) +
          ∑ m : Fin M,
            (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k) *
              (2 * (a m - μCoeff ϱ β γ N ηc ηs m k) - (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k)) :=
  (Iff.rfl)

/-- Reformulated MASR constraint Eq. `(49)` (`masrReformA`). -/
def masrReformA {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (l : Fin L) : Prop :=
  ∑ m : Fin M, a m * ωCoeff d lam S W N θ γ κ ηc ηs m l +
      κ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
        ηs m l' * ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 ≤
    ∑ m : Fin M, (N : ℝ) ^ 2 * ηs m l

lemma masrReformA_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (l : Fin L) :
    masrReformA d lam S W N θ γ κ a ηc ηs l ↔
      ∑ m : Fin M, a m * ωCoeff d lam S W N θ γ κ ηc ηs m l +
          κ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
            ηs m l' *
              ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 ≤
        ∑ m : Fin M, (N : ℝ) ^ 2 * ηs m l :=
  (Iff.rfl)

theorem masrReformA_iff {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {θ : Fin M → Fin L → ℝ} {γ : Fin M → Fin K → ℝ} {κ : ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {l : Fin L} :
    masrReformA d lam S W N θ γ κ a ηc ηs l ↔
      ∑ m : Fin M, a m * ωCoeff d lam S W N θ γ κ ηc ηs m l +
          κ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
            ηs m l' *
              ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 ≤
        ∑ m : Fin M, (N : ℝ) ^ 2 * ηs m l :=
  (Iff.rfl)

/-- Difference-of-squares MASR constraint Eq. `(51)` (`masrReformB`). -/
def masrReformB {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (l : Fin L) : Prop :=
  4 * κ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
        ηs m l' * ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 +
      ∑ m : Fin M, (a m + ωCoeff d lam S W N θ γ κ ηc ηs m l) ^ 2 ≤
    4 * ∑ m : Fin M, (N : ℝ) ^ 2 * ηs m l +
      ∑ m : Fin M, (a m - ωCoeff d lam S W N θ γ κ ηc ηs m l) ^ 2

lemma masrReformB_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (l : Fin L) :
    masrReformB d lam S W N θ γ κ a ηc ηs l ↔
      4 * κ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
            ηs m l' *
              ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 +
          ∑ m : Fin M, (a m + ωCoeff d lam S W N θ γ κ ηc ηs m l) ^ 2 ≤
        4 * ∑ m : Fin M, (N : ℝ) ^ 2 * ηs m l +
          ∑ m : Fin M, (a m - ωCoeff d lam S W N θ γ κ ηc ηs m l) ^ 2 :=
  (Iff.rfl)

theorem masrReformB_iff {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {θ : Fin M → Fin L → ℝ} {γ : Fin M → Fin K → ℝ} {κ : ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {l : Fin L} :
    masrReformB d lam S W N θ γ κ a ηc ηs l ↔
      4 * κ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
            ηs m l' *
              ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 +
          ∑ m : Fin M, (a m + ωCoeff d lam S W N θ γ κ ηc ηs m l) ^ 2 ≤
        4 * ∑ m : Fin M, (N : ℝ) ^ 2 * ηs m l +
          ∑ m : Fin M, (a m - ωCoeff d lam S W N θ γ κ ηc ηs m l) ^ 2 :=
  (Iff.rfl)

/-- Linearized SCA MASR constraint Eq. `(52)` / `(53c)` (`masrSCAConstraint`). -/
def masrSCAConstraint {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ)
    (a₀ : Fin M → ℝ) (ηc₀ : Fin M → Fin K → ℝ) (ηs₀ : Fin M → Fin L → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (l : Fin L) : Prop :=
  ∑ m : Fin M, (a m + ωCoeff d lam S W N θ γ κ ηc ηs m l) ^ 2 +
      4 * κ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
        ηs m l' * ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 ≤
    4 * ∑ m : Fin M, (N : ℝ) ^ 2 * ηs m l +
      ∑ m : Fin M,
        (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l) *
          (2 * (a m - ωCoeff d lam S W N θ γ κ ηc ηs m l) -
            (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l))

lemma masrSCAConstraint_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ)
    (a₀ : Fin M → ℝ) (ηc₀ : Fin M → Fin K → ℝ) (ηs₀ : Fin M → Fin L → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (l : Fin L) :
    masrSCAConstraint d lam S W N θ γ κ a₀ ηc₀ ηs₀ a ηc ηs l ↔
      ∑ m : Fin M, (a m + ωCoeff d lam S W N θ γ κ ηc ηs m l) ^ 2 +
          4 * κ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
            ηs m l' *
              ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 ≤
        4 * ∑ m : Fin M, (N : ℝ) ^ 2 * ηs m l +
          ∑ m : Fin M,
            (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l) *
              (2 * (a m - ωCoeff d lam S W N θ γ κ ηc ηs m l) -
                (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l)) :=
  (Iff.rfl)

theorem masrSCAConstraint_iff {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {θ : Fin M → Fin L → ℝ} {γ : Fin M → Fin K → ℝ} {κ : ℝ}
    {a₀ : Fin M → ℝ} {ηc₀ : Fin M → Fin K → ℝ} {ηs₀ : Fin M → Fin L → ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {l : Fin L} :
    masrSCAConstraint d lam S W N θ γ κ a₀ ηc₀ ηs₀ a ηc ηs l ↔
      ∑ m : Fin M, (a m + ωCoeff d lam S W N θ γ κ ηc ηs m l) ^ 2 +
          4 * κ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
            ηs m l' *
              ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 ≤
        4 * ∑ m : Fin M, (N : ℝ) ^ 2 * ηs m l +
          ∑ m : Fin M,
            (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l) *
              (2 * (a m - ωCoeff d lam S W N θ γ κ ηc ηs m l) -
                (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l)) :=
  (Iff.rfl)

/-- Feasibility predicate for problem `(P1)`, Eqs. `(39b)`–`(39e)` (`P:Extended_PZF`). -/
def IsP1Feasible {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) : Prop :=
  (∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a ηc ηs γ l) ∧
    IsPowerFeasible S W N γ a ηc ηs ∧
    (∀ m : Fin M, a m = 0 ∨ a m = 1) ∧
    (∀ m : Fin M, ∀ k : Fin K, 0 ≤ ηc m k) ∧
    (∀ m : Fin M, ∀ l : Fin L, 0 ≤ ηs m l)

lemma isP1Feasible_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) :
    IsP1Feasible d lam S W N θ γ κ a ηc ηs ↔
      (∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a ηc ηs γ l) ∧
        IsPowerFeasible S W N γ a ηc ηs ∧
        (∀ m : Fin M, a m = 0 ∨ a m = 1) ∧
        (∀ m : Fin M, ∀ k : Fin K, 0 ≤ ηc m k) ∧
        (∀ m : Fin M, ∀ l : Fin L, 0 ≤ ηs m l) :=
  (Iff.rfl)

theorem isP1Feasible_iff {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {θ : Fin M → Fin L → ℝ} {γ : Fin M → Fin K → ℝ} {κ : ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} :
    IsP1Feasible d lam S W N θ γ κ a ηc ηs ↔
      (∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a ηc ηs γ l) ∧
        IsPowerFeasible S W N γ a ηc ηs ∧
        (∀ m : Fin M, a m = 0 ∨ a m = 1) ∧
        (∀ m : Fin M, ∀ k : Fin K, 0 ≤ ηc m k) ∧
        (∀ m : Fin M, ∀ l : Fin L, 0 ≤ ηs m l) :=
  (Iff.rfl)

/-- Minimum per-UE SINR objective `min_{k ∈ K} SINR_k(a, ηc, ηs)` of `(P1)`, Eq. `(39a)`. -/
noncomputable def p1Objective {M K L : ℕ} [NeZero K] (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k)

lemma p1Objective_def {M K L : ℕ} [NeZero K] (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) :
    p1Objective S W N ρ β γ ϱ a ηc ηs =
      Finset.univ.inf' Finset.univ_nonempty
        (fun k : Fin K ↦ sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k) :=
  (rfl)

theorem le_p1Objective_iff {M K L : ℕ} [NeZero K] {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {ρ : ℝ} {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ} :
    t ≤ p1Objective S W N ρ β γ ϱ a ηc ηs ↔
      ∀ k : Fin K, t ≤ sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k := by
  rw [p1Objective_def, Finset.le_inf'_iff]
  simp

/-- Feasibility predicate for problem `(P2)`, Eqs. `(41b)`–`(41f)` (`P:Extended_t`). -/
def IsP2Feasible {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ)
    (ϱ : Fin M → Fin K → Fin K → ℝ) (κ : ℝ) (a₀ : Fin M → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (t : ℝ) : Prop :=
  (∀ k : Fin K, t ≤ sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k) ∧
    (∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a ηc ηs γ l) ∧
    (∀ m : Fin M, cAPPowerSum S W N ηc γ m ≤ a₀ m * (2 * a m - a₀ m)) ∧
    (∀ m : Fin M, sAPPowerSum ηs m ≤ (1 - a m ^ 2) / (N : ℝ)) ∧
    (∀ m : Fin M, a m ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ m : Fin M, ∀ k : Fin K, 0 ≤ ηc m k) ∧
    (∀ m : Fin M, ∀ l : Fin L, 0 ≤ ηs m l)

lemma isP2Feasible_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ)
    (ϱ : Fin M → Fin K → Fin K → ℝ) (κ : ℝ) (a₀ : Fin M → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (t : ℝ) :
    IsP2Feasible d lam S W N ρ θ β γ ϱ κ a₀ a ηc ηs t ↔
      (∀ k : Fin K, t ≤ sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k) ∧
        (∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a ηc ηs γ l) ∧
        (∀ m : Fin M, cAPPowerSum S W N ηc γ m ≤ a₀ m * (2 * a m - a₀ m)) ∧
        (∀ m : Fin M, sAPPowerSum ηs m ≤ (1 - a m ^ 2) / (N : ℝ)) ∧
        (∀ m : Fin M, a m ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ m : Fin M, ∀ k : Fin K, 0 ≤ ηc m k) ∧
        (∀ m : Fin M, ∀ l : Fin L, 0 ≤ ηs m l) :=
  (Iff.rfl)

theorem isP2Feasible_iff {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {ρ : ℝ} {θ : Fin M → Fin L → ℝ} {β γ : Fin M → Fin K → ℝ}
    {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ} {a₀ : Fin M → ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ} :
    IsP2Feasible d lam S W N ρ θ β γ ϱ κ a₀ a ηc ηs t ↔
      (∀ k : Fin K, t ≤ sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k) ∧
        (∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a ηc ηs γ l) ∧
        (∀ m : Fin M, cAPPowerSum S W N ηc γ m ≤ a₀ m * (2 * a m - a₀ m)) ∧
        (∀ m : Fin M, sAPPowerSum ηs m ≤ (1 - a m ^ 2) / (N : ℝ)) ∧
        (∀ m : Fin M, a m ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ m : Fin M, ∀ k : Fin K, 0 ≤ ηc m k) ∧
        (∀ m : Fin M, ∀ l : Fin L, 0 ≤ ηs m l) :=
  (Iff.rfl)

/-- Feasibility predicate for convex SCA problem `(P3)`, Eqs. `(53b)`–`(53f)` plus `0 < t`
and power coefficient nonnegativity. -/
def IsP3Feasible {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ)
    (ϱ : Fin M → Fin K → Fin K → ℝ) (κ : ℝ)
    (a₀ : Fin M → ℝ) (ηc₀ : Fin M → Fin K → ℝ) (ηs₀ : Fin M → Fin L → ℝ) (t₀ : ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (t : ℝ) : Prop :=
  (∀ k : Fin K, sinrSCAConstraint S W N ρ β γ ϱ a₀ ηc₀ ηs₀ t₀ a ηc ηs t k) ∧
    (∀ l : Fin L, masrSCAConstraint d lam S W N θ γ κ a₀ ηc₀ ηs₀ a ηc ηs l) ∧
    (∀ m : Fin M, cAPPowerSum S W N ηc γ m ≤ a₀ m * (2 * a m - a₀ m)) ∧
    (∀ m : Fin M, sAPPowerSum ηs m ≤ (1 - a m ^ 2) / (N : ℝ)) ∧
    (∀ m : Fin M, a m ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ m : Fin M, ∀ k : Fin K, 0 ≤ ηc m k) ∧
    (∀ m : Fin M, ∀ l : Fin L, 0 ≤ ηs m l) ∧
    0 < t

lemma isP3Feasible_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ)
    (ϱ : Fin M → Fin K → Fin K → ℝ) (κ : ℝ)
    (a₀ : Fin M → ℝ) (ηc₀ : Fin M → Fin K → ℝ) (ηs₀ : Fin M → Fin L → ℝ) (t₀ : ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (t : ℝ) :
    IsP3Feasible d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ a ηc ηs t ↔
      (∀ k : Fin K, sinrSCAConstraint S W N ρ β γ ϱ a₀ ηc₀ ηs₀ t₀ a ηc ηs t k) ∧
        (∀ l : Fin L, masrSCAConstraint d lam S W N θ γ κ a₀ ηc₀ ηs₀ a ηc ηs l) ∧
        (∀ m : Fin M, cAPPowerSum S W N ηc γ m ≤ a₀ m * (2 * a m - a₀ m)) ∧
        (∀ m : Fin M, sAPPowerSum ηs m ≤ (1 - a m ^ 2) / (N : ℝ)) ∧
        (∀ m : Fin M, a m ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ m : Fin M, ∀ k : Fin K, 0 ≤ ηc m k) ∧
        (∀ m : Fin M, ∀ l : Fin L, 0 ≤ ηs m l) ∧
        0 < t :=
  (Iff.rfl)

theorem isP3Feasible_iff {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {ρ : ℝ} {θ : Fin M → Fin L → ℝ} {β γ : Fin M → Fin K → ℝ}
    {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a₀ : Fin M → ℝ} {ηc₀ : Fin M → Fin K → ℝ} {ηs₀ : Fin M → Fin L → ℝ} {t₀ : ℝ}
    {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ} :
    IsP3Feasible d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ a ηc ηs t ↔
      (∀ k : Fin K, sinrSCAConstraint S W N ρ β γ ϱ a₀ ηc₀ ηs₀ t₀ a ηc ηs t k) ∧
        (∀ l : Fin L, masrSCAConstraint d lam S W N θ γ κ a₀ ηc₀ ηs₀ a ηc ηs l) ∧
        (∀ m : Fin M, cAPPowerSum S W N ηc γ m ≤ a₀ m * (2 * a m - a₀ m)) ∧
        (∀ m : Fin M, sAPPowerSum ηs m ≤ (1 - a m ^ 2) / (N : ℝ)) ∧
        (∀ m : Fin M, a m ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ m : Fin M, ∀ k : Fin K, 0 ≤ ηc m k) ∧
        (∀ m : Fin M, ∀ l : Fin L, 0 ≤ ηs m l) ∧
        0 < t :=
  (Iff.rfl)

/-- Linearized penalized objective of `(P2)` / `(P3)`, Eqs. `(41a)` and `(53a)` (with grouped
penalty sum). -/
def p2PenaltyObj {M : ℕ} (pen : ℝ) (a₀ a : Fin M → ℝ) (t : ℝ) : ℝ :=
  t - pen * ∑ m : Fin M, (a m - a₀ m * (2 * a m - a₀ m))

lemma p2PenaltyObj_def {M : ℕ} (pen : ℝ) (a₀ a : Fin M → ℝ) (t : ℝ) :
    p2PenaltyObj pen a₀ a t = t - pen * ∑ m : Fin M, (a m - a₀ m * (2 * a m - a₀ m)) :=
  (rfl)

/-- Exact penalized objective `t - λ ∑_m (a_m - a_m ^ 2)` prior to linearizing `a_m ^ 2`. -/
def exactPenaltyObj {M : ℕ} (pen : ℝ) (a : Fin M → ℝ) (t : ℝ) : ℝ :=
  t - pen * ∑ m : Fin M, (a m - a m ^ 2)

lemma exactPenaltyObj_def {M : ℕ} (pen : ℝ) (a : Fin M → ℝ) (t : ℝ) :
    exactPenaltyObj pen a t = t - pen * ∑ m : Fin M, (a m - a m ^ 2) :=
  (rfl)

@[simp]
theorem p2PenaltyObj_self {M : ℕ} (pen : ℝ) (a : Fin M → ℝ) (t : ℝ) :
    p2PenaltyObj pen a a t = exactPenaltyObj pen a t := by
  rw [p2PenaltyObj_def, exactPenaltyObj_def]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

theorem p2PenaltyObj_le_exactPenaltyObj {M : ℕ} {pen : ℝ} (hpen : 0 ≤ pen)
    (a₀ a : Fin M → ℝ) (t : ℝ) :
    p2PenaltyObj pen a₀ a t ≤ exactPenaltyObj pen a t := by
  rw [p2PenaltyObj_def, exactPenaltyObj_def]
  have hsum :
      ∑ m : Fin M, (a m - a m ^ 2) ≤ ∑ m : Fin M, (a m - a₀ m * (2 * a m - a₀ m)) := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hsq := sq_ge_linear_sca (a m) (a₀ m)
    linarith
  nlinarith

end Papers.arxiv_2404_17263
