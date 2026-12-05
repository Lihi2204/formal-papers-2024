module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou, "Multiple-Target Detection in Cell-Free
   Massive MIMO-Assisted ISAC", arXiv:2404.17263 (v1), https://arxiv.org/abs/2404.17263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17263.JointOptimizationDefs
import Papers.arxiv_2404_17263.LowComplexityGreedy

/-!
# Low-Complexity Design II: Power Allocation `(P4)`–`(P5)` and Sensing Rate

Faithful formalization of the fixed-mode power allocation problems `(P4)` and `(P5)`
(`OP:PA`, `eq:zkn`, `OP:PA:final`), bisection slice convexity (`L1518`), and Remark 2
(`rema:SEzero`) in Section IV-B (`L1334–1379`) under standard Lean axioms, together with
counterexamples to literal Eq. `(55)` (missing `ρ`) and joint convexity in `(ξ, ηs, t)` (`L1373`).

## Main declarations

- `Papers.arxiv_2404_17263.IsP4Feasible`, `Papers.arxiv_2404_17263.zFixed`,
  `Papers.arxiv_2404_17263.sinrFixedModeSCALiteral`,
  `Papers.arxiv_2404_17263.sinrFixedModeSCARepaired`,
  `Papers.arxiv_2404_17263.IsP5FeasibleLiteral`,
  `Papers.arxiv_2404_17263.IsP5FeasibleRepaired`: fixed-mode `(P4)` and `(P5)`.
- `Papers.arxiv_2404_17263.IsP5FeasibleRepaired.to_isP4Feasible`,
  `Papers.arxiv_2404_17263.isP5FeasibleRepaired_self_iff`,
  `Papers.arxiv_2404_17263.IsP4Feasible.to_isP5FeasibleRepaired_self`,
  `Papers.arxiv_2404_17263.IsP5FeasibleRepaired.mono_t`: `(P5)` soundness, self-equivalence
  at `ξ = ξ₀`, lifting from `(P4)`, and downward `t`-monotonicity for bisection.
- `Papers.arxiv_2404_17263.exists_sinrFixedModeSCALiteral_failure`,
  `Papers.arxiv_2404_17263.exists_not_convex_p5JointFeasibleSet`,
  `Papers.arxiv_2404_17263.convex_p5Slice_fixed_t`: counterexamples to literal Eq. `(55)`
  and `L1373`, plus fixed-`t` slice convexity justifying bisection (`L1518`).
- `Papers.arxiv_2404_17263.sensingSuccessIndicator`,
  `Papers.arxiv_2404_17263.successSensingRate`,
  `Papers.arxiv_2404_17263.effectiveRealizationSE`: Remark 2 metrics and bounds.

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v1`, Section IV-B, `L1334–1379`):
  - Eqs. `(54)`–`(56)`:
    `IsP4Feasible`, `sinrFixedModeSCALiteral`, `sinrFixedModeSCARepaired`,
    `IsP5FeasibleRepaired`, `convex_p5Slice_fixed_t`.
  - Remark 2: `sensingSuccessIndicator`, `successSensingRate`,
    `effectiveRealizationSE`.

## Formalization Notes

- Eq. `(55)` (`\label{eq:zkn}`, `L1354`): omits `ρ` from the numerator, causing wrong `1 / ρ`
  scaling at `ξ = ξ₀` whenever `ρ ≠ 1`.
- Line `L1373`: claims `(P5)` is jointly convex in `(ξ, ηs, t)`, which fails when `t` varies,
  whereas every fixed-`t` slice (`t ≥ 0`) is convex (supporting bisection over `t`, `L1518`).
-/

public section

namespace Papers.arxiv_2404_17263

open scoped BigOperators

/-! ### Section 1: Fixed-Mode Power Allocation `(P4)` and `(P5)` -/

/-- Feasibility predicate for fixed-mode power allocation problem `(P4)`, Eq. `(54)` (`OP:PA`). -/
def IsP4Feasible {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (κ : ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (t : ℝ) : Prop :=
  (∀ k : Fin K, t ≤ sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k) ∧
    (∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a ηc ηs γ l) ∧
    IsPowerFeasible S W N γ a ηc ηs ∧ (∀ m k, 0 ≤ ηc m k) ∧ (∀ m l, 0 ≤ ηs m l)

lemma isP4Feasible_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (κ : ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (t : ℝ) :
    IsP4Feasible d lam S W N ρ θ β γ ϱ κ a ηc ηs t ↔
      (∀ k : Fin K, t ≤ sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k) ∧
        (∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a ηc ηs γ l) ∧
        IsPowerFeasible S W N γ a ηc ηs ∧ (∀ m k, 0 ≤ ηc m k) ∧ (∀ m l, 0 ≤ ηs m l) := (Iff.rfl)

/-- Coherent signal amplitude `z_k(ξ) := ∑_m √(a_m) ξ_{mk} γ_{mk} f_{mk}` (`L1361`). -/
noncomputable def zFixed {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (γ : Fin M → Fin K → ℝ) (a : Fin M → ℝ) (ξ : Fin M → Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ m : Fin M, Real.sqrt (a m) * ξ m k * γ m k * fCoeff S W N m k

lemma zFixed_def {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ) (γ : Fin M → Fin K → ℝ)
    (a : Fin M → ℝ) (ξ : Fin M → Fin K → ℝ) (k : Fin K) :
    zFixed S W N γ a ξ k = ∑ m : Fin M, Real.sqrt (a m) * ξ m k * γ m k * fCoeff S W N m k :=
  (rfl)

/-- Literal Eq. `(55)` (`\label{eq:zkn}`, `L1354`) omitting `ρ` in the numerator. -/
def sinrFixedModeSCALiteral {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ) (a : Fin M → ℝ)
    (ξ₀ ξ : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (t : ℝ) (k : Fin K) : Prop :=
  t ≤ zFixed S W N γ a ξ₀ k * (2 * zFixed S W N γ a ξ k - zFixed S W N γ a ξ₀ k) /
    sinrDenom ρ N β γ ϱ a (fun m k' ↦ ξ m k' ^ 2) ηs k

lemma sinrFixedModeSCALiteral_def {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ) (a : Fin M → ℝ)
    (ξ₀ ξ : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (t : ℝ) (k : Fin K) :
    sinrFixedModeSCALiteral S W N ρ β γ ϱ a ξ₀ ξ ηs t k ↔
      t ≤ zFixed S W N γ a ξ₀ k * (2 * zFixed S W N γ a ξ k - zFixed S W N γ a ξ₀ k) /
        sinrDenom ρ N β γ ϱ a (fun m k' ↦ ξ m k' ^ 2) ηs k := (Iff.rfl)

/-- Repaired Eq. `(55)` with `ρ` restored in the numerator. -/
def sinrFixedModeSCARepaired {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ) (a : Fin M → ℝ)
    (ξ₀ ξ : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (t : ℝ) (k : Fin K) : Prop :=
  t ≤ ρ * (zFixed S W N γ a ξ₀ k * (2 * zFixed S W N γ a ξ k - zFixed S W N γ a ξ₀ k)) /
    sinrDenom ρ N β γ ϱ a (fun m k' ↦ ξ m k' ^ 2) ηs k

lemma sinrFixedModeSCARepaired_def {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ) (a : Fin M → ℝ)
    (ξ₀ ξ : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (t : ℝ) (k : Fin K) :
    sinrFixedModeSCARepaired S W N ρ β γ ϱ a ξ₀ ξ ηs t k ↔
      t ≤ ρ * (zFixed S W N γ a ξ₀ k * (2 * zFixed S W N γ a ξ k - zFixed S W N γ a ξ₀ k)) /
        sinrDenom ρ N β γ ϱ a (fun m k' ↦ ξ m k' ^ 2) ηs k := (Iff.rfl)

/-- Literal `(P5)` feasibility using `sinrFixedModeSCALiteral` (`OP:PA:final`). -/
def IsP5FeasibleLiteral {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (κ : ℝ) (a : Fin M → ℝ) (ξ₀ ξ : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (t : ℝ) :
    Prop :=
  (∀ k : Fin K, sinrFixedModeSCALiteral S W N ρ β γ ϱ a ξ₀ ξ ηs t k) ∧
    (∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a (fun m k ↦ ξ m k ^ 2) ηs γ l) ∧
    IsPowerFeasible S W N γ a (fun m k ↦ ξ m k ^ 2) ηs ∧ (∀ m k, 0 ≤ ξ m k) ∧ (∀ m l, 0 ≤ ηs m l)

lemma isP5FeasibleLiteral_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (κ : ℝ) (a : Fin M → ℝ) (ξ₀ ξ : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (t : ℝ) :
    IsP5FeasibleLiteral d lam S W N ρ θ β γ ϱ κ a ξ₀ ξ ηs t ↔
      (∀ k : Fin K, sinrFixedModeSCALiteral S W N ρ β γ ϱ a ξ₀ ξ ηs t k) ∧
        (∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a (fun m k ↦ ξ m k ^ 2) ηs γ l) ∧
        IsPowerFeasible S W N γ a (fun m k ↦ ξ m k ^ 2) ηs ∧
        (∀ m k, 0 ≤ ξ m k) ∧ (∀ m l, 0 ≤ ηs m l) := (Iff.rfl)

/-- Repaired `(P5)` feasibility using `sinrFixedModeSCARepaired` (`OP:PA:final`). -/
def IsP5FeasibleRepaired {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (κ : ℝ) (a : Fin M → ℝ) (ξ₀ ξ : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (t : ℝ) :
    Prop :=
  (∀ k : Fin K, sinrFixedModeSCARepaired S W N ρ β γ ϱ a ξ₀ ξ ηs t k) ∧
    (∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a (fun m k ↦ ξ m k ^ 2) ηs γ l) ∧
    IsPowerFeasible S W N γ a (fun m k ↦ ξ m k ^ 2) ηs ∧ (∀ m k, 0 ≤ ξ m k) ∧ (∀ m l, 0 ≤ ηs m l)

lemma isP5FeasibleRepaired_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (κ : ℝ) (a : Fin M → ℝ) (ξ₀ ξ : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (t : ℝ) :
    IsP5FeasibleRepaired d lam S W N ρ θ β γ ϱ κ a ξ₀ ξ ηs t ↔
      (∀ k : Fin K, sinrFixedModeSCARepaired S W N ρ β γ ϱ a ξ₀ ξ ηs t k) ∧
        (∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a (fun m k ↦ ξ m k ^ 2) ηs γ l) ∧
        IsPowerFeasible S W N γ a (fun m k ↦ ξ m k ^ 2) ηs ∧
        (∀ m k, 0 ≤ ξ m k) ∧ (∀ m l, 0 ≤ ηs m l) := (Iff.rfl)

private lemma sinrFromCoeff_sq_eq {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ) {a : Fin M → ℝ}
    {ξ : Fin M → Fin K → ℝ} (ηs : Fin M → Fin L → ℝ) (k : Fin K)
    (ha : ∀ m, 0 ≤ a m) (hξ : ∀ m, 0 ≤ ξ m k) :
    sinrFromCoeff S W N ρ β γ ϱ a (fun m k' ↦ ξ m k' ^ 2) ηs k =
      ρ * (zFixed S W N γ a ξ k) ^ 2 / sinrDenom ρ N β γ ϱ a (fun m k' ↦ ξ m k' ^ 2) ηs k := by
  rw [sinrFromCoeff_def, ← sinrDenom_def, zFixed_def]
  have hsum : (∑ m : Fin M, Real.sqrt (a m * ξ m k ^ 2) * γ m k * fCoeff S W N m k) =
      ∑ m : Fin M, Real.sqrt (a m) * ξ m k * γ m k * fCoeff S W N m k :=
    Finset.sum_congr rfl fun m _ ↦ by rw [Real.sqrt_mul (ha m), Real.sqrt_sq (hξ m)]
  rw [hsum]

/-- Repaired Eq. `(55)` is a conservative lower bound on `sinrFromCoeff` for `ξ ≥ 0`. -/
theorem sinrFixedModeSCARepaired_imp_sinr_ge {M K L : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {ρ : ℝ} {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {a : Fin M → ℝ}
    {ξ₀ ξ : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ} {k : Fin K} (hρ : 0 ≤ ρ)
    (ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1) (hξ : ∀ m, 0 ≤ ξ m k) (hηs : ∀ m l, 0 ≤ ηs m l)
    (hβ : ∀ m k', 0 ≤ β m k') (hγ : ∀ m k', 0 ≤ γ m k') (hϱ : ∀ m k₁ k₂, 0 ≤ ϱ m k₁ k₂)
    (h : sinrFixedModeSCARepaired S W N ρ β γ ϱ a ξ₀ ξ ηs t k) :
    t ≤ sinrFromCoeff S W N ρ β γ ϱ a (fun m k' ↦ ξ m k' ^ 2) ηs k := by
  rw [sinrFixedModeSCARepaired_def] at h
  rw [sinrFromCoeff_sq_eq S W N ρ β γ ϱ ηs k (fun m ↦ (ha m).1) hξ]
  have hden := sinrDenom_pos (N := N) (ηc := fun m k' ↦ ξ m k' ^ 2) hρ ha
    (fun _ _ ↦ sq_nonneg _) hηs hβ hγ hϱ k
  have hsca := sq_ge_linear_sca (zFixed S W N γ a ξ k) (zFixed S W N γ a ξ₀ k)
  exact le_trans h (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsca hρ) hden.le)

/-- Self-equivalence of repaired Eq. `(55)` with `t ≤ sinrFromCoeff` at `ξ = ξ₀`. -/
theorem sinrFixedModeSCARepaired_self_iff {M K L : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {ρ : ℝ} {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {a : Fin M → ℝ}
    {ξ₀ : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ} {k : Fin K}
    (ha : ∀ m, 0 ≤ a m) (hξ₀ : ∀ m, 0 ≤ ξ₀ m k) :
    sinrFixedModeSCARepaired S W N ρ β γ ϱ a ξ₀ ξ₀ ηs t k ↔
      t ≤ sinrFromCoeff S W N ρ β γ ϱ a (fun m k' ↦ ξ₀ m k' ^ 2) ηs k := by
  rw [sinrFixedModeSCARepaired_def, sinrFromCoeff_sq_eq S W N ρ β γ ϱ ηs k ha hξ₀,
    show zFixed S W N γ a ξ₀ k * (2 * zFixed S W N γ a ξ₀ k - zFixed S W N γ a ξ₀ k) =
      (zFixed S W N γ a ξ₀ k) ^ 2 by ring]

/-- Soundness of repaired `(P5)`: every `(P5)`-feasible point maps to a `(P4)`-feasible point
with `ηc_{mk} = ξ_{mk}^2`. -/
theorem IsP5FeasibleRepaired.to_isP4Feasible {M K L : ℕ} {d lam : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ} {a : Fin M → ℝ}
    {ξ₀ ξ : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ}
    (hp5 : IsP5FeasibleRepaired d lam S W N ρ θ β γ ϱ κ a ξ₀ ξ ηs t) (hρ : 0 ≤ ρ)
    (ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k)
    (hϱ : ∀ m k₁ k₂, 0 ≤ ϱ m k₁ k₂) :
    IsP4Feasible d lam S W N ρ θ β γ ϱ κ a (fun m k ↦ ξ m k ^ 2) ηs t := by
  obtain ⟨hsinr, hmasr, hpow, hξ, hηs⟩ :=
    (isP5FeasibleRepaired_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hp5
  exact (isP4Feasible_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨fun k ↦ sinrFixedModeSCARepaired_imp_sinr_ge hρ ha (fun m ↦ hξ m k) hηs hβ hγ hϱ (hsinr k),
      hmasr, hpow, fun _ _ ↦ sq_nonneg _, hηs⟩

/-- Self-equivalence of repaired `(P5)` with `(P4)` at the linearization point `ξ = ξ₀ ≥ 0`. -/
theorem isP5FeasibleRepaired_self_iff {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)}
    {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ} {β γ : Fin M → Fin K → ℝ}
    {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ} {a : Fin M → ℝ} {ξ₀ : Fin M → Fin K → ℝ}
    {ηs : Fin M → Fin L → ℝ} {t : ℝ} (ha : ∀ m, 0 ≤ a m) (hξ₀ : ∀ m k, 0 ≤ ξ₀ m k) :
    IsP5FeasibleRepaired d lam S W N ρ θ β γ ϱ κ a ξ₀ ξ₀ ηs t ↔
      IsP4Feasible d lam S W N ρ θ β γ ϱ κ a (fun m k ↦ ξ₀ m k ^ 2) ηs t := by
  rw [isP5FeasibleRepaired_def, isP4Feasible_def]
  have heq : (∀ k : Fin K, sinrFixedModeSCARepaired S W N ρ β γ ϱ a ξ₀ ξ₀ ηs t k) ↔
      ∀ k : Fin K, t ≤ sinrFromCoeff S W N ρ β γ ϱ a (fun m k' ↦ ξ₀ m k' ^ 2) ηs k :=
    forall_congr' fun k ↦ sinrFixedModeSCARepaired_self_iff ha (fun m ↦ hξ₀ m k)
  rw [heq]
  exact ⟨fun ⟨h1, h2, h3, _, h5⟩ ↦ ⟨h1, h2, h3, fun _ _ ↦ sq_nonneg _, h5⟩,
    fun ⟨h1, h2, h3, _, h5⟩ ↦ ⟨h1, h2, h3, hξ₀, h5⟩⟩

/-- Any `(P4)`-feasible point lifts to `(P5)` self-feasibility via `ξ₀_{mk} = √(ηc_{mk})`. -/
theorem IsP4Feasible.to_isP5FeasibleRepaired_self {M K L : ℕ} {d lam : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ} {a : Fin M → ℝ}
    {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ}
    (hp4 : IsP4Feasible d lam S W N ρ θ β γ ϱ κ a ηc ηs t) (ha : ∀ m, 0 ≤ a m) :
    let ξ₀ := fun m k ↦ Real.sqrt (ηc m k)
    IsP5FeasibleRepaired d lam S W N ρ θ β γ ϱ κ a ξ₀ ξ₀ ηs t ∧ ∀ m k, ξ₀ m k ^ 2 = ηc m k := by
  obtain ⟨_, _, _, hηc, _⟩ := (isP4Feasible_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hp4
  have hsq : (fun m k ↦ Real.sqrt (ηc m k) ^ 2) = ηc := by ext m k; exact Real.sq_sqrt (hηc m k)
  refine ⟨(isP5FeasibleRepaired_self_iff ha (fun m k ↦ Real.sqrt_nonneg (ηc m k))).mpr ?_,
    fun m k ↦ Real.sq_sqrt (hηc m k)⟩
  simpa [hsq] using hp4

/-- Downward monotonicity of repaired `(P5)` feasibility in `t` (bisection property). -/
theorem IsP5FeasibleRepaired.mono_t {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)}
    {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ} {β γ : Fin M → Fin K → ℝ}
    {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ} {a : Fin M → ℝ} {ξ₀ ξ : Fin M → Fin K → ℝ}
    {ηs : Fin M → Fin L → ℝ} {t₁ t₂ : ℝ}
    (hp5 : IsP5FeasibleRepaired d lam S W N ρ θ β γ ϱ κ a ξ₀ ξ ηs t₂) (ht : t₁ ≤ t₂) :
    IsP5FeasibleRepaired d lam S W N ρ θ β γ ϱ κ a ξ₀ ξ ηs t₁ := by
  obtain ⟨hsinr, hmasr, hpow, hξ, hηs⟩ :=
    (isP5FeasibleRepaired_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hp5
  exact (isP5FeasibleRepaired_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨fun k ↦ le_trans ht (hsinr k), hmasr, hpow, hξ, hηs⟩

/-- At `ξ = ξ₀`, literal Eq. `(55)` (missing `ρ`) scales `sinrFromCoeff` by `1 / ρ`. -/
theorem sinrFixedModeSCALiteral_self_iff {M K L : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {ρ : ℝ} {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {a : Fin M → ℝ}
    {ξ₀ : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {t : ℝ} {k : Fin K}
    (hρ : ρ ≠ 0) (ha : ∀ m, 0 ≤ a m) (hξ₀ : ∀ m, 0 ≤ ξ₀ m k) :
    sinrFixedModeSCALiteral S W N ρ β γ ϱ a ξ₀ ξ₀ ηs t k ↔
      t ≤ sinrFromCoeff S W N ρ β γ ϱ a (fun m k' ↦ ξ₀ m k' ^ 2) ηs k / ρ := by
  rw [sinrFixedModeSCALiteral_def, sinrFromCoeff_sq_eq S W N ρ β γ ϱ ηs k ha hξ₀,
    show zFixed S W N γ a ξ₀ k * (2 * zFixed S W N γ a ξ₀ k - zFixed S W N γ a ξ₀ k) =
      (zFixed S W N γ a ξ₀ k) ^ 2 by ring,
    div_div, mul_comm _ ρ, ← div_div, mul_div_cancel_left₀ _ hρ]

private lemma singleton_γ_val : mmseGain 1 (1 / 2) 2 = 1 := by simp [mmseGain_def]; norm_num
private lemma singleton_ν_val {M : ℕ} (m : Fin M) (k : Fin 1) :
    νCoeff (fun _ : Fin M ↦ ({0} : Finset (Fin 1))) (fun _ ↦ ∅) 2 m k = 1 := by
  fin_cases k; simp [νCoeff_def]; norm_num
private lemma singleton_f_val {M : ℕ} (m : Fin M) (k : Fin 1) :
    fCoeff (fun _ : Fin M ↦ ({0} : Finset (Fin 1))) (fun _ ↦ ∅) 2 m k = 1 := by
  fin_cases k; simp [fCoeff_def]
private lemma singleton_ϱ_val {M : ℕ} (m : Fin M) (k₁ k₂ : Fin 1) :
    ϱTrueCoeff (fun _ : Fin M ↦ ({0} : Finset (Fin 1))) (fun _ ↦ ∅) 2
      (fun _ _ ↦ 2) (fun _ _ ↦ mmseGain 1 (1 / 2) 2) m k₁ k₂ = 1 := by
  fin_cases k₁; fin_cases k₂; rw [ϱTrueCoeff_def, singleton_γ_val]; simp; norm_num
private lemma singleton_uePartition {M : ℕ} :
    IsUEPartition (fun _ : Fin M ↦ ({0} : Finset (Fin 1))) (fun _ ↦ ∅) := by
  rw [isUEPartition_iff]; intro m; constructor <;> decide

/-- Counterexample to literal Eq. `(55)` (`L1354`, missing `ρ`): with `ρ = 2` on a genuine
`M = 2, K = 1, L = 2, N = 2` system, at `ξ = ξ₀` the `(P4)`-feasible target `t = SINR` is
rejected by `IsP5FeasibleLiteral`, while `IsP5FeasibleLiteral` erroneously accepts `t / 2`. -/
theorem exists_sinrFixedModeSCALiteral_failure :
    ∃ (d lam ρ κ : ℝ) (S W : Fin 2 → Finset (Fin 1)) (θ : Fin 2 → Fin 2 → ℝ)
      (β γ : Fin 2 → Fin 1 → ℝ) (a : Fin 2 → ℝ) (ξ₀ : Fin 2 → Fin 1 → ℝ)
      (ηs : Fin 2 → Fin 2 → ℝ) (t : ℝ),
      0 < ρ ∧ ρ ≠ 1 ∧ 0 < κ ∧ 0 < t ∧ (∀ m k, 0 < β m k) ∧
      (∀ m k, γ m k = mmseGain 1 (1 / 2) (β m k)) ∧
      IsUEPartition S W ∧ (∀ m, (S m).card < 2) ∧ (∀ m, a m = 0 ∨ a m = 1) ∧
      (let ϱ := ϱTrueCoeff S W 2 β γ
       IsP4Feasible d lam S W 2 ρ θ β γ ϱ κ a (fun m k ↦ ξ₀ m k ^ 2) ηs t ∧
       IsP5FeasibleRepaired d lam S W 2 ρ θ β γ ϱ κ a ξ₀ ξ₀ ηs t ∧
       ¬ IsP5FeasibleLiteral d lam S W 2 ρ θ β γ ϱ κ a ξ₀ ξ₀ ηs t ∧
       IsP5FeasibleLiteral d lam S W 2 ρ θ β γ ϱ κ a ξ₀ ξ₀ ηs (t / 2)) := by
  let S : Fin 2 → Finset (Fin 1) := fun _ ↦ {0}
  let W : Fin 2 → Finset (Fin 1) := fun _ ↦ ∅
  let θ : Fin 2 → Fin 2 → ℝ := fun _ l ↦ if l = 0 then 0 else Real.pi / 2
  let β : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 2
  let γ : Fin 2 → Fin 1 → ℝ := fun m k ↦ mmseGain 1 (1 / 2) (β m k)
  let a : Fin 2 → ℝ := ![1, 0]
  let ξ₀ : Fin 2 → Fin 1 → ℝ := fun m _ ↦ if m = 0 then 1 else 0
  let ηs : Fin 2 → Fin 2 → ℝ := fun m _ ↦ if m = 1 then 1 / 4 else 0
  have hγval : ∀ m k, γ m k = 1 := fun _ _ ↦ singleton_γ_val
  have hνval : ∀ m k, νCoeff S W 2 m k = 1 := singleton_ν_val
  have hfval : ∀ m k, fCoeff S W 2 m k = 1 := singleton_f_val
  have hϱval : ∀ m k₁ k₂, ϱTrueCoeff S W 2 β γ m k₁ k₂ = 1 := singleton_ϱ_val
  have hsinr : sinrFromCoeff S W 2 2 β γ (ϱTrueCoeff S W 2 β γ) a
      (fun m k ↦ ξ₀ m k ^ 2) ηs 0 = 2 / 7 := by
    rw [sinrFromCoeff_def]; simp [Fin.sum_univ_two, a, ξ₀, ηs, hγval, hfval, hϱval, β]; norm_num
  have hmasr : ∀ l : Fin 2, 1 / 2 ≤ masrClosed 1 4 S W 2 θ a (fun m k ↦ ξ₀ m k ^ 2) ηs γ l := by
    intro l; rw [masrClosed_def]
    have hnum : ∑ m : Fin 2, (1 - a m) * ((2 : ℕ) : ℝ) ^ 2 * ηs m l = 1 := by
      simp [a, ηs]; norm_num
    have hden1 : ∑ m : Fin 2, ∑ k : Fin 1, a m * (ξ₀ m k ^ 2) * γ m k * νCoeff S W 2 m k = 1 := by
      simp [a, ξ₀, hγval, hνval]
    have hpair : ∀ m l : Fin 2, (∑ l' ∈ Finset.univ.erase l, (1 - a m) * ηs m l' *
          ‖star (ulaResponse 1 4 (θ m l) 2) ⬝ᵥ ulaResponse 1 4 (θ m l') 2‖ ^ 2) =
        (1 - a m) * (1 / 2) := by
      intro m l; rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1) with rfl | rfl
      · rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.sum_singleton]
        simp only [θ, one_ne_zero, ↓reduceIte]; rw [ulaResponse_1_4_zero_pi_div_two_norm_sq]
        fin_cases m <;> simp [a, ηs]; ring
      · rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.sum_singleton]
        simp only [θ, one_ne_zero, ↓reduceIte]; rw [ulaResponse_1_4_pi_div_two_zero_norm_sq]
        fin_cases m <;> simp [a, ηs]; ring
    have hden2 : ∑ m : Fin 2, ∑ l' ∈ Finset.univ.erase l, (1 - a m) * ηs m l' *
        ‖star (ulaResponse 1 4 (θ m l) 2) ⬝ᵥ ulaResponse 1 4 (θ m l') 2‖ ^ 2 = 1 / 2 := by
      simp_rw [hpair, Fin.sum_univ_two, a]; norm_num
    rw [hnum, hden1, hden2]; norm_num
  have hp4 : IsP4Feasible 1 4 S W 2 2 θ β γ (ϱTrueCoeff S W 2 β γ) (1 / 2) a
      (fun m k ↦ ξ₀ m k ^ 2) ηs (2 / 7) := by
    rw [isP4Feasible_def]
    refine ⟨fun k ↦ ?_, hmasr, (isPowerFeasible_iff).mpr ⟨fun m ↦ ?_, fun m ↦ ?_⟩,
      fun _ _ ↦ sq_nonneg _, fun m l ↦ by fin_cases m <;> norm_num [ηs]⟩
    · fin_cases k; simp [Fin.isValue, hsinr]
    · fin_cases m <;> simp [cAPPowerSum_def, a, ξ₀, hγval, hνval]
    · fin_cases m <;> [simp [sAPPowerSum_def, a, ηs]; (simp [sAPPowerSum_def, a, ηs]; norm_num)]
  have ha0 : ∀ m, 0 ≤ a m := fun m ↦ by fin_cases m <;> norm_num [a]
  have hξ0 : ∀ m k, 0 ≤ ξ₀ m k := fun m k ↦ by fin_cases m <;> norm_num [ξ₀]
  refine ⟨1, 4, 2, 1 / 2, S, W, θ, β, γ, a, ξ₀, ηs, 2 / 7, by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ _ ↦ by norm_num [β], fun _ _ ↦ rfl,
    singleton_uePartition, fun _ ↦ by decide, fun m ↦ by fin_cases m <;> simp [a], ?_⟩
  dsimp only; refine ⟨hp4, (isP5FeasibleRepaired_self_iff ha0 hξ0).mpr hp4, fun hlit ↦ ?_, ?_⟩
  · have h0 := (sinrFixedModeSCALiteral_self_iff (ρ := 2) (by norm_num) ha0
      (fun m ↦ hξ0 m 0)).mp (hlit.1 0); rw [hsinr] at h0; norm_num at h0
  · rw [isP5FeasibleLiteral_def]
    refine ⟨fun k ↦ ?_, hp4.2.1, hp4.2.2.1, hξ0, hp4.2.2.2.2⟩; fin_cases k
    exact (sinrFixedModeSCALiteral_self_iff (ρ := 2) (by norm_num) ha0
      (fun m ↦ hξ0 m 0)).mpr (by simp [Fin.isValue, hsinr])

/-- Joint `(P5)` feasible set in `(ξ, ηs, t)`. -/
def p5JointFeasibleSet {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (κ : ℝ) (a : Fin M → ℝ) (ξ₀ : Fin M → Fin K → ℝ) :
    Set ((Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ) :=
  {p | IsP5FeasibleRepaired d lam S W N ρ θ β γ ϱ κ a ξ₀ p.1 p.2.1 p.2.2}

lemma p5JointFeasibleSet_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (κ : ℝ) (a : Fin M → ℝ) (ξ₀ : Fin M → Fin K → ℝ) :
    p5JointFeasibleSet d lam S W N ρ θ β γ ϱ κ a ξ₀ =
      {p | IsP5FeasibleRepaired d lam S W N ρ θ β γ ϱ κ a ξ₀ p.1 p.2.1 p.2.2} := (rfl)

@[simp]
theorem mem_p5JointFeasibleSet_iff {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)}
    {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ} {β γ : Fin M → Fin K → ℝ}
    {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ} {a : Fin M → ℝ} {ξ₀ : Fin M → Fin K → ℝ}
    {p : (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ} :
    p ∈ p5JointFeasibleSet d lam S W N ρ θ β γ ϱ κ a ξ₀ ↔
      IsP5FeasibleRepaired d lam S W N ρ θ β γ ϱ κ a ξ₀ p.1 p.2.1 p.2.2 := (Iff.rfl)

/-- Counterexample to line `L1373` (`"problem (P5) is again convex"`): on a genuine active-ISAC
`M = 2, K = 1, L = 1, N = 2, a = ![1, 0], κ = 1 / 250 > 0` instance, two strictly positive-`t`
feasible points `(ξ₁, ηs₁, t₁)` and `(ξ₂, ηs₂, t₂)` have midpoint violating repaired Eq. `(55)`. -/
theorem exists_not_convex_p5JointFeasibleSet :
    ∃ (d lam ρ κ : ℝ) (S W : Fin 2 → Finset (Fin 1)) (θ : Fin 2 → Fin 1 → ℝ)
      (β γ : Fin 2 → Fin 1 → ℝ) (a : Fin 2 → ℝ) (ξ₀ : Fin 2 → Fin 1 → ℝ),
      0 < ρ ∧ 0 < κ ∧ (∀ m k, 0 < β m k) ∧ (∀ m k, γ m k = mmseGain 1 (1 / 2) (β m k)) ∧
      IsUEPartition S W ∧ (∀ m, (S m).card < 2) ∧ a = ![1, 0] ∧ (∀ m k, 0 ≤ ξ₀ m k) ∧
      ¬ Convex ℝ (p5JointFeasibleSet d lam S W 2 ρ θ β γ (ϱTrueCoeff S W 2 β γ) κ a ξ₀) := by
  let S : Fin 2 → Finset (Fin 1) := fun _ ↦ {0}
  let W : Fin 2 → Finset (Fin 1) := fun _ ↦ ∅
  let θ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
  let β : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 2
  let γ : Fin 2 → Fin 1 → ℝ := fun m k ↦ mmseGain 1 (1 / 2) (β m k)
  let a : Fin 2 → ℝ := ![1, 0]
  let ξ₀ : Fin 2 → Fin 1 → ℝ := fun m _ ↦ if m = 0 then 1 / 10 else 0
  let ηs₁ : Fin 2 → Fin 1 → ℝ := fun m _ ↦ if m = 1 then 1 / 1000 else 0
  have hγval : ∀ m k, γ m k = 1 := fun _ _ ↦ singleton_γ_val
  have hνval : ∀ m k, νCoeff S W 2 m k = 1 := singleton_ν_val
  have hfval : ∀ m k, fCoeff S W 2 m k = 1 := singleton_f_val
  have hϱval : ∀ m k₁ k₂, ϱTrueCoeff S W 2 β γ m k₁ k₂ = 1 := singleton_ϱ_val
  refine ⟨1, 2, 100, 1 / 250, S, W, θ, β, γ, a, ξ₀, by norm_num, by norm_num,
    fun _ _ ↦ by norm_num [β], fun _ _ ↦ rfl, singleton_uePartition, fun _ ↦ by decide, rfl,
    fun m _ ↦ by fin_cases m <;> norm_num [ξ₀], fun hconv ↦ ?_⟩
  have hp_mem : ∀ (x t : ℝ), 0 < x → x ^ 2 ≤ 1 →
      1 / 250 ≤ (1 / 250) / x ^ 2 →
      t ≤ 100 * ((1 / 10) * (2 * x - 1 / 10)) / (100 * x ^ 2 + 7 / 5) →
      ((fun m (_ : Fin 1) ↦ if m = 0 then x else 0), ηs₁, t) ∈
        p5JointFeasibleSet 1 2 S W 2 100 θ β γ (ϱTrueCoeff S W 2 β γ) (1 / 250) a ξ₀ := by
    intro x t hx hxsq hmasr hsinr; rw [mem_p5JointFeasibleSet_iff, isP5FeasibleRepaired_def]
    refine ⟨fun k ↦ ?_, fun l ↦ ?_, (isPowerFeasible_iff).mpr ⟨fun m ↦ ?_, fun m ↦ ?_⟩,
      fun m _ ↦ by fin_cases m <;> simp [hx.le], fun m _ ↦ by fin_cases m <;> norm_num [ηs₁]⟩
    · fin_cases k; rw [sinrFixedModeSCARepaired_def, zFixed_def, zFixed_def, sinrDenom_def]
      have hden : 100 * x ^ 2 + 100 * (1000⁻¹ * 2 * 2) + 1 = 100 * x ^ 2 + 7 / 5 := by ring
      simpa [a, ξ₀, ηs₁, hγval, hfval, hϱval, β, hden] using hsinr
    · fin_cases l; rw [masrClosed_def]
      have hnum : (2 : ℝ) ^ 2 * 1000⁻¹ = 250⁻¹ := by norm_num
      simpa [a, ηs₁, hγval, hνval, hnum] using hmasr
    · fin_cases m
      · simpa [cAPPowerSum_def, a, hγval, hνval] using hxsq
      · simp [cAPPowerSum_def, a]
    · fin_cases m <;> [simp [sAPPowerSum_def, a, ηs₁];
        (simp [sAPPowerSum_def, a, ηs₁]; norm_num)]
  have hp₁ := hp_mem (1 / 5) (5 / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp₂ := hp_mem 1 (95 / 507) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [mem_p5JointFeasibleSet_iff, isP5FeasibleRepaired_def] at hmid
  have hsinr := hmid.1 0
  rw [sinrFixedModeSCARepaired_def, zFixed_def, zFixed_def, sinrDenom_def] at hsinr
  simp [Fin.sum_univ_two, a, ξ₀, ηs₁, hγval, hfval, hϱval, β] at hsinr; norm_num at hsinr

/-- Fixed-`t` slice of the repaired `(P5)` feasible set in `(ξ, ηs)`. -/
def p5Slice {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (κ : ℝ) (a : Fin M → ℝ) (ξ₀ : Fin M → Fin K → ℝ) (t : ℝ) :
    Set ((Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ)) :=
  {p | IsP5FeasibleRepaired d lam S W N ρ θ β γ ϱ κ a ξ₀ p.1 p.2 t}

lemma p5Slice_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ)
    (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (κ : ℝ) (a : Fin M → ℝ) (ξ₀ : Fin M → Fin K → ℝ) (t : ℝ) :
    p5Slice d lam S W N ρ θ β γ ϱ κ a ξ₀ t =
      {p | IsP5FeasibleRepaired d lam S W N ρ θ β γ ϱ κ a ξ₀ p.1 p.2 t} := (rfl)

@[simp]
theorem mem_p5Slice_iff {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ}
    {θ : Fin M → Fin L → ℝ} {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ}
    {κ : ℝ} {a : Fin M → ℝ} {ξ₀ : Fin M → Fin K → ℝ} {t : ℝ}
    {p : (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ)} :
    p ∈ p5Slice d lam S W N ρ θ β γ ϱ κ a ξ₀ t ↔
      IsP5FeasibleRepaired d lam S W N ρ θ β γ ϱ κ a ξ₀ p.1 p.2 t := (Iff.rfl)

private lemma sq_convex_comb_le {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : c₁ + c₂ = 1) (x₁ x₂ : ℝ) :
    (c₁ * x₁ + c₂ * x₂) ^ 2 ≤ c₁ * x₁ ^ 2 + c₂ * x₂ ^ 2 := by
  have h : (c₁ + c₂) * (c₁ * x₁ ^ 2 + c₂ * x₂ ^ 2) - (c₁ * x₁ + c₂ * x₂) ^ 2 =
      c₁ * c₂ * (x₁ - x₂) ^ 2 := by ring
  rw [hsum, one_mul] at h; nlinarith [mul_nonneg (mul_nonneg hc₁ hc₂) (sq_nonneg (x₁ - x₂))]

private lemma sum_sq_convex_comb_le {M K : ℕ} (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) (x₁ x₂ : Fin M → Fin K → ℝ) :
    ∑ m : Fin M, ∑ k : Fin K, (c₁ * x₁ m k + c₂ * x₂ m k) ^ 2 * w m k ≤
      c₁ * ∑ m : Fin M, ∑ k : Fin K, x₁ m k ^ 2 * w m k +
        c₂ * ∑ m : Fin M, ∑ k : Fin K, x₂ m k ^ 2 * w m k := by
  have hsq := sq_convex_comb_le hc₁ hc₂ hsum
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun k _ ↦
    by nlinarith [mul_le_mul_of_nonneg_right (hsq (x₁ m k) (x₂ m k)) (hw m k)]

private lemma masrDenom_sq_pos_comb {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)}
    {N : ℕ} {θ : Fin M → Fin L → ℝ} {a : Fin M → ℝ} {γ : Fin M → Fin K → ℝ}
    (ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1) (hN : ∀ m, (S m).card < N) (hγ : ∀ m k, 0 ≤ γ m k)
    {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) {q₁ q₂ : (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ)}
    (hq11 : ∀ m k, 0 ≤ q₁.1 m k) (hq21 : ∀ m k, 0 ≤ q₂.1 m k)
    (hq12 : ∀ m l', 0 ≤ q₁.2 m l') (hq22 : ∀ m l', 0 ≤ q₂.2 m l') (l : Fin L)
    (hpos : 0 < masrDenom d lam S W N θ a (fun m k ↦ q₁.1 m k ^ 2) q₁.2 γ l) :
    0 < masrDenom d lam S W N θ a (fun m k ↦ (c • q₁ + w • q₂).1 m k ^ 2)
      (c • q₁ + w • q₂).2 γ l := by
  let α := min (c ^ 2) c
  refine lt_of_lt_of_le (mul_pos (lt_min (sq_pos_of_pos hc) hc) hpos) ?_
  simp only [masrDenom_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun k _ ↦ ?_)
    (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun l' _ ↦ ?_)
  · have h1 : α * q₁.1 m k ^ 2 ≤ (c * q₁.1 m k + w * q₂.1 m k) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (by nlinarith [mul_nonneg hc.le (hq11 m k), mul_nonneg hw (hq21 m k)])
    nlinarith [mul_le_mul_of_nonneg_left h1
      (mul_nonneg (mul_nonneg (ha m).1 (hγ m k)) (νCoeff_nonneg (W := W) hN m k))]
  · have hlin : α * q₁.2 m l' ≤ c * q₁.2 m l' + w * q₂.2 m l' := by
      nlinarith [mul_le_mul_of_nonneg_right (min_le_right (c ^ 2) c) (hq12 m l'),
        mul_nonneg hw (hq22 m l')]
    nlinarith [mul_le_mul_of_nonneg_left hlin (mul_nonneg (sub_nonneg.mpr (ha m).2)
      (sq_nonneg ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖))]

private lemma sinrDenom_convex_comb_le {M K L : ℕ} {ρ : ℝ} {N : ℕ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {a : Fin M → ℝ}
    (hρ : 0 ≤ ρ) (ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1) (hγ : ∀ m k, 0 ≤ γ m k)
    (hϱ : ∀ m k₁ k₂, 0 ≤ ϱ m k₁ k₂) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : c₁ + c₂ = 1) (q₁ q₂ : (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ)) (k : Fin K) :
    sinrDenom ρ N β γ ϱ a (fun m k' ↦ (c₁ • q₁ + c₂ • q₂).1 m k' ^ 2)
        (c₁ • q₁ + c₂ • q₂).2 k ≤
      c₁ * sinrDenom ρ N β γ ϱ a (fun m k' ↦ q₁.1 m k' ^ 2) q₁.2 k +
        c₂ * sinrDenom ρ N β γ ϱ a (fun m k' ↦ q₂.1 m k' ^ 2) q₂.2 k := by
  simp only [sinrDenom_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ht1 : ∑ m : Fin M, ∑ k' : Fin K,
        a m * (c₁ * q₁.1 m k' + c₂ * q₂.1 m k') ^ 2 * γ m k' * ϱ m k k' ≤
      c₁ * ∑ m : Fin M, ∑ k' : Fin K, a m * q₁.1 m k' ^ 2 * γ m k' * ϱ m k k' +
        c₂ * ∑ m : Fin M, ∑ k' : Fin K, a m * q₂.1 m k' ^ 2 * γ m k' * ϱ m k k' := by
    simpa [mul_assoc, mul_left_comm] using sum_sq_convex_comb_le
      (fun m k' ↦ a m * γ m k' * ϱ m k k')
      (fun m k' ↦ mul_nonneg (mul_nonneg (ha m).1 (hγ m k')) (hϱ m k k')) hc₁ hc₂ hsum q₁.1 q₂.1
  have ht2 : ∑ m : Fin M, ∑ l : Fin L,
        (c₁ * q₁.2 m l + c₂ * q₂.2 m l) * (N : ℝ) * (1 - a m) * β m k =
      c₁ * ∑ m : Fin M, ∑ l : Fin L, q₁.2 m l * (N : ℝ) * (1 - a m) * β m k +
        c₂ * ∑ m : Fin M, ∑ l : Fin L, q₂.2 m l * (N : ℝ) * (1 - a m) * β m k := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  nlinarith [mul_le_mul_of_nonneg_left ht1 hρ]

private lemma masrDenom_convex_comb_le {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)}
    {N : ℕ} {θ : Fin M → Fin L → ℝ} {a : Fin M → ℝ} {γ : Fin M → Fin K → ℝ}
    (ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1) (hN : ∀ m, (S m).card < N) (hγ : ∀ m k, 0 ≤ γ m k)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1)
    (q₁ q₂ : (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ)) (l : Fin L) :
    masrDenom d lam S W N θ a (fun m k ↦ (c₁ • q₁ + c₂ • q₂).1 m k ^ 2)
        (c₁ • q₁ + c₂ • q₂).2 γ l ≤
      c₁ * masrDenom d lam S W N θ a (fun m k ↦ q₁.1 m k ^ 2) q₁.2 γ l +
        c₂ * masrDenom d lam S W N θ a (fun m k ↦ q₂.1 m k ^ 2) q₂.2 γ l := by
  simp only [masrDenom_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ht1 : ∑ m : Fin M, ∑ k : Fin K,
        a m * (c₁ * q₁.1 m k + c₂ * q₂.1 m k) ^ 2 * γ m k * νCoeff S W N m k ≤
      c₁ * ∑ m : Fin M, ∑ k : Fin K, a m * q₁.1 m k ^ 2 * γ m k * νCoeff S W N m k +
        c₂ * ∑ m : Fin M, ∑ k : Fin K, a m * q₂.1 m k ^ 2 * γ m k * νCoeff S W N m k := by
    simpa [mul_assoc, mul_left_comm] using sum_sq_convex_comb_le
      (fun m k ↦ a m * γ m k * νCoeff S W N m k)
      (fun m k ↦ mul_nonneg (mul_nonneg (ha m).1 (hγ m k)) (νCoeff_nonneg (W := W) hN m k))
      hc₁ hc₂ hsum q₁.1 q₂.1
  have ht2 : ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l, (1 - a m) * (c₁ * q₁.2 m l' +
        c₂ * q₂.2 m l') * ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ
          ulaResponse d lam (θ m l') N‖ ^ 2 =
      c₁ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l, (1 - a m) * q₁.2 m l' *
          ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 +
        c₂ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l, (1 - a m) * q₂.2 m l' *
          ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l' _ ↦ by ring
  linarith [ht1, ht2]

/-- For every fixed `t ≥ 0` (with `0 ≤ κ`, `a_m ∈ [0, 1]`, `|S_m| < N`), the `(ξ, ηs)` slice
`p5Slice ... t` of repaired `(P5)` is convex, justifying bisection over `t` (`L1518`). -/
theorem convex_p5Slice_fixed_t {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {ρ : ℝ} {θ : Fin M → Fin L → ℝ} {β γ : Fin M → Fin K → ℝ}
    {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ} {a : Fin M → ℝ} {ξ₀ : Fin M → Fin K → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1)
    (hN : ∀ m, (S m).card < N) (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, 0 ≤ γ m k)
    (hϱ : ∀ m k₁ k₂, 0 ≤ ϱ m k₁ k₂) :
    Convex ℝ (p5Slice d lam S W N ρ θ β γ ϱ κ a ξ₀ t) := by
  intro p₁ hp₁ p₂ hp₂ c₁ c₂ hc₁ hc₂ hsum
  rw [mem_p5Slice_iff, isP5FeasibleRepaired_def] at hp₁ hp₂ ⊢
  obtain ⟨hsinr₁, hmasr₁, hpow₁, hξ₁, hηs₁⟩ := hp₁
  obtain ⟨hsinr₂, hmasr₂, hpow₂, hξ₂, hηs₂⟩ := hp₂
  obtain ⟨hcap₁, hsap₁⟩ := (isPowerFeasible_iff).mp hpow₁
  obtain ⟨hcap₂, hsap₂⟩ := (isPowerFeasible_iff).mp hpow₂
  have ha0 : ∀ m, 0 ≤ a m := fun m ↦ (ha m).1
  have ha1 : ∀ m, 0 ≤ 1 - a m := fun m ↦ sub_nonneg.mpr (ha m).2
  have hν : ∀ m k, 0 ≤ νCoeff S W N m k := fun m k ↦ νCoeff_nonneg hN m k
  have hξ : ∀ m k, 0 ≤ (c₁ • p₁ + c₂ • p₂).1 m k := fun m k ↦
    add_nonneg (mul_nonneg hc₁ (hξ₁ m k)) (mul_nonneg hc₂ (hξ₂ m k))
  have hηs : ∀ m l, 0 ≤ (c₁ • p₁ + c₂ • p₂).2 m l := fun m l ↦
    add_nonneg (mul_nonneg hc₁ (hηs₁ m l)) (mul_nonneg hc₂ (hηs₂ m l))
  refine ⟨fun k ↦ ?_, fun l ↦ ?_, (isPowerFeasible_iff).mpr ⟨fun m ↦ ?_, fun m ↦ ?_⟩, hξ, hηs⟩
  · rw [sinrFixedModeSCARepaired_def]
    have hden₁ := sinrDenom_pos (N := N) (ηc := fun m k' ↦ p₁.1 m k' ^ 2) hρ ha
      (fun _ _ ↦ sq_nonneg _) hηs₁ hβ hγ hϱ k
    have hden₂ := sinrDenom_pos (N := N) (ηc := fun m k' ↦ p₂.1 m k' ^ 2) hρ ha
      (fun _ _ ↦ sq_nonneg _) hηs₂ hβ hγ hϱ k
    have hden := sinrDenom_pos (N := N) (ηc := fun m k' ↦ (c₁ • p₁ + c₂ • p₂).1 m k' ^ 2) hρ ha
      (fun _ _ ↦ sq_nonneg _) hηs hβ hγ hϱ k
    have h1 := (le_div_iff₀ hden₁).mp (by simpa [sinrFixedModeSCARepaired_def] using hsinr₁ k)
    have h2 := (le_div_iff₀ hden₂).mp (by simpa [sinrFixedModeSCARepaired_def] using hsinr₂ k)
    have hden_le := sinrDenom_convex_comb_le (N := N) (β := β) hρ ha hγ hϱ hc₁ hc₂ hsum p₁ p₂ k
    have hz_eq : zFixed S W N γ a (c₁ • p₁ + c₂ • p₂).1 k =
        c₁ * zFixed S W N γ a p₁.1 k + c₂ * zFixed S W N γ a p₂.1 k := by
      simp only [zFixed_def, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    refine (le_div_iff₀ hden).mpr ?_
    have ht_le := mul_le_mul_of_nonneg_left hden_le ht
    have hlin : c₁ * (ρ * (zFixed S W N γ a ξ₀ k *
          (2 * zFixed S W N γ a p₁.1 k - zFixed S W N γ a ξ₀ k))) +
        c₂ * (ρ * (zFixed S W N γ a ξ₀ k *
          (2 * zFixed S W N γ a p₂.1 k - zFixed S W N γ a ξ₀ k))) =
        ρ * (zFixed S W N γ a ξ₀ k * (2 * (c₁ * zFixed S W N γ a p₁.1 k +
          c₂ * zFixed S W N γ a p₂.1 k) - (c₁ + c₂) * zFixed S W N γ a ξ₀ k)) := by ring
    rw [hsum, one_mul] at hlin; rw [hz_eq, ← hlin]
    nlinarith [mul_le_mul_of_nonneg_left h1 hc₁, mul_le_mul_of_nonneg_left h2 hc₂]
  · rw [masrClosed_def, ← masrDenom_def]
    let num := fun q : (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) ↦
      ∑ m : Fin M, (1 - a m) * (N : ℝ) ^ 2 * q.2 m l
    let den := fun q : (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) ↦
      masrDenom d lam S W N θ a (fun m k ↦ q.1 m k ^ 2) q.2 γ l
    have hden_nn : ∀ q : (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ),
        (∀ m l', 0 ≤ q.2 m l') → 0 ≤ den q := fun q hq2 ↦ by
      dsimp only [den]; rw [masrDenom_def]
      exact add_nonneg (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (ha0 m) (sq_nonneg _)) (hγ m k)) (hν m k))
        (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun l' _ ↦
          mul_nonneg (mul_nonneg (ha1 m) (hq2 m l')) (sq_nonneg _))
    rcases eq_or_lt_of_le hκ with rfl | hκpos
    · exact div_nonneg (Finset.sum_nonneg fun m _ ↦
        mul_nonneg (mul_nonneg (ha1 m) (sq_nonneg _)) (hηs m l)) (hden_nn _ hηs)
    · have h1 : κ ≤ num p₁ / den p₁ := by
        simpa [num, den, masrClosed_def, masrDenom_def] using hmasr₁ l
      have h2 : κ ≤ num p₂ / den p₂ := by
        simpa [num, den, masrClosed_def, masrDenom_def] using hmasr₂ l
      have hden1_pos : 0 < den p₁ := lt_of_le_of_ne (hden_nn p₁ hηs₁) fun hz ↦ by
        have hp := lt_of_lt_of_le hκpos h1; rw [← hz, div_zero] at hp; exact hp.false
      have hden2_pos : 0 < den p₂ := lt_of_le_of_ne (hden_nn p₂ hηs₂) fun hz ↦ by
        have hp := lt_of_lt_of_le hκpos h2; rw [← hz, div_zero] at hp; exact hp.false
      have hden_pos : 0 < den (c₁ • p₁ + c₂ • p₂) := by
        rcases eq_or_lt_of_le hc₁ with rfl | hc1_pos
        · dsimp only [den]; rw [add_comm]
          exact masrDenom_sq_pos_comb ha hN hγ (by linarith) le_rfl hξ₂ hξ₁ hηs₂ hηs₁ l hden2_pos
        · exact masrDenom_sq_pos_comb ha hN hγ hc1_pos hc₂ hξ₁ hξ₂ hηs₁ hηs₂ l hden1_pos
      have hden_le := masrDenom_convex_comb_le (d := d) (lam := lam) (W := W) (θ := θ)
        ha hN hγ hc₁ hc₂ hsum p₁ p₂ l
      have hnum_eq : num (c₁ • p₁ + c₂ • p₂) = c₁ * num p₁ + c₂ * num p₂ := by
        simp only [num, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      refine (le_div_iff₀ hden_pos).mpr ?_
      have hle_mul := mul_le_mul_of_nonneg_left hden_le hκpos.le
      nlinarith [mul_le_mul_of_nonneg_left ((le_div_iff₀ hden1_pos).mp h1) hc₁,
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hden2_pos).mp h2) hc₂]
  · have hle : cAPPowerSum S W N (fun m k ↦ (c₁ • p₁ + c₂ • p₂).1 m k ^ 2) γ m ≤
        c₁ * cAPPowerSum S W N (fun m k ↦ p₁.1 m k ^ 2) γ m +
          c₂ * cAPPowerSum S W N (fun m k ↦ p₂.1 m k ^ 2) γ m := by
      simp only [cAPPowerSum_def, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by
        nlinarith [mul_le_mul_of_nonneg_left (sq_convex_comb_le hc₁ hc₂ hsum (p₁.1 m k) (p₂.1 m k))
          (mul_nonneg (hγ m k) (hν m k))]
    have hbound : c₁ * a m + c₂ * a m = a m := by rw [← add_mul, hsum, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hcap₁ m) hc₁, mul_le_mul_of_nonneg_left (hcap₂ m) hc₂]
  · have heq : sAPPowerSum (c₁ • p₁ + c₂ • p₂).2 m =
        c₁ * sAPPowerSum p₁.2 m + c₂ * sAPPowerSum p₂.2 m := by
      simp only [sAPPowerSum_def, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hbound : c₁ * ((1 - a m) / (N : ℝ)) + c₂ * ((1 - a m) / (N : ℝ)) = (1 - a m) / (N : ℝ) :=
      by rw [← add_mul, hsum, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hsap₁ m) hc₁, mul_le_mul_of_nonneg_left (hsap₂ m) hc₂]

/-! ### Section 2: Remark 2 (`rema:SEzero`): Success Sensing Rate and Effective SE -/

/-- Binary indicator (`1` if `∀ l, κ ≤ MASR_l`, else `0`) for a channel realization
satisfying all sensing zone MASR thresholds (`rema:SEzero`, `L1376–1378`). -/
noncomputable def sensingSuccessIndicator {M K L : ℕ} (d lam : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ) : ℝ :=
  @ite ℝ (∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a ηc ηs γ l) (Classical.propDecidable _) 1 0

lemma sensingSuccessIndicator_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K))
    (N : ℕ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ) :
    sensingSuccessIndicator d lam S W N θ a ηc ηs γ κ =
      @ite ℝ (∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a ηc ηs γ l)
        (Classical.propDecidable _) 1 0 := (rfl)

theorem sensingSuccessIndicator_nonneg {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K))
    (N : ℕ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ) :
    0 ≤ sensingSuccessIndicator d lam S W N θ a ηc ηs γ κ := by
  rw [sensingSuccessIndicator_def]; split_ifs <;> norm_num

theorem sensingSuccessIndicator_le_one {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K))
    (N : ℕ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ) :
    sensingSuccessIndicator d lam S W N θ a ηc ηs γ κ ≤ 1 := by
  rw [sensingSuccessIndicator_def]; split_ifs <;> norm_num

/-- Success sensing rate across `R` network realizations: fraction of realizations meeting
`∀ l : Fin L, κ ≤ MASR_l` (`rema:SEzero`, `L1377`). -/
noncomputable def successSensingRate {R M K L : ℕ} (d lam : ℝ) (N : ℕ) (κ : ℝ)
    (S W : Fin R → Fin M → Finset (Fin K)) (θ : Fin R → Fin M → Fin L → ℝ)
    (a : Fin R → Fin M → ℝ) (ηc : Fin R → Fin M → Fin K → ℝ) (ηs : Fin R → Fin M → Fin L → ℝ)
    (γ : Fin R → Fin M → Fin K → ℝ) : ℝ :=
  (∑ r : Fin R, sensingSuccessIndicator d lam (S r) (W r) N (θ r) (a r) (ηc r) (ηs r) (γ r) κ) /
    (R : ℝ)

lemma successSensingRate_def {R M K L : ℕ} (d lam : ℝ) (N : ℕ) (κ : ℝ)
    (S W : Fin R → Fin M → Finset (Fin K)) (θ : Fin R → Fin M → Fin L → ℝ)
    (a : Fin R → Fin M → ℝ) (ηc : Fin R → Fin M → Fin K → ℝ) (ηs : Fin R → Fin M → Fin L → ℝ)
    (γ : Fin R → Fin M → Fin K → ℝ) :
    successSensingRate d lam N κ S W θ a ηc ηs γ =
      (∑ r : Fin R, sensingSuccessIndicator d lam (S r) (W r) N (θ r) (a r) (ηc r) (ηs r) (γ r) κ) /
        (R : ℝ) := (rfl)

theorem successSensingRate_nonneg {R M K L : ℕ} (d lam : ℝ) (N : ℕ) (κ : ℝ)
    (S W : Fin R → Fin M → Finset (Fin K)) (θ : Fin R → Fin M → Fin L → ℝ)
    (a : Fin R → Fin M → ℝ) (ηc : Fin R → Fin M → Fin K → ℝ) (ηs : Fin R → Fin M → Fin L → ℝ)
    (γ : Fin R → Fin M → Fin K → ℝ) : 0 ≤ successSensingRate d lam N κ S W θ a ηc ηs γ := by
  rw [successSensingRate_def]; exact div_nonneg (Finset.sum_nonneg fun r _ ↦
    sensingSuccessIndicator_nonneg _ _ _ _ _ _ _ _ _ _ _) (Nat.cast_nonneg R)

theorem successSensingRate_le_one {R M K L : ℕ} (d lam : ℝ) (N : ℕ) (κ : ℝ)
    (S W : Fin R → Fin M → Finset (Fin K)) (θ : Fin R → Fin M → Fin L → ℝ)
    (a : Fin R → Fin M → ℝ) (ηc : Fin R → Fin M → Fin K → ℝ) (ηs : Fin R → Fin M → Fin L → ℝ)
    (γ : Fin R → Fin M → Fin K → ℝ) : successSensingRate d lam N κ S W θ a ηc ηs γ ≤ 1 := by
  rw [successSensingRate_def]; rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hR)).mpr
      ((Finset.sum_le_sum fun r _ ↦ sensingSuccessIndicator_le_one _ _ _ _ _ _ _ _ _ _ _).trans
        (by simp))

theorem successSensingRate_eq_one_of_forall {R M K L : ℕ} (hR : 0 < R) {d lam : ℝ} {N : ℕ}
    {κ : ℝ} {S W : Fin R → Fin M → Finset (Fin K)} {θ : Fin R → Fin M → Fin L → ℝ}
    {a : Fin R → Fin M → ℝ} {ηc : Fin R → Fin M → Fin K → ℝ} {ηs : Fin R → Fin M → Fin L → ℝ}
    {γ : Fin R → Fin M → Fin K → ℝ}
    (h : ∀ r l, κ ≤ masrClosed d lam (S r) (W r) N (θ r) (a r) (ηc r) (ηs r) (γ r) l) :
    successSensingRate d lam N κ S W θ a ηc ηs γ = 1 := by
  rw [successSensingRate_def]
  have hind : ∀ r, sensingSuccessIndicator d lam (S r) (W r) N (θ r) (a r) (ηc r) (ηs r)
      (γ r) κ = 1 := fun r ↦ by
    rw [sensingSuccessIndicator_def]
    exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hnot ↦ absurd (h r) hnot
  simp [hind, Nat.cast_ne_zero.mpr hR.ne']

/-- Effective per-realization minimum SE under Remark 2 (`rema:SEzero`, `L1377–1378`): evaluates
`(1 - τ_t / τ) log₂(1 + min_k SINR_k)` when `schemeFeasible` and `∀ l, κ ≤ MASR_l` both hold,
and returns `0` otherwise. -/
noncomputable def effectiveRealizationSE {M K L : ℕ} [NeZero K] (d lam τ τt : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ) (κ : ℝ) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (schemeFeasible : Prop) : ℝ :=
  @ite ℝ (schemeFeasible ∧ ∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a ηc ηs γ l)
    (Classical.propDecidable _) (spectralEfficiency τ τt (p1Objective S W N ρ β γ ϱ a ηc ηs)) 0

lemma effectiveRealizationSE_def {M K L : ℕ} [NeZero K] (d lam τ τt : ℝ)
    (S W : Fin M → Finset (Fin K)) (N : ℕ) (ρ : ℝ) (θ : Fin M → Fin L → ℝ)
    (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ) (κ : ℝ) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (schemeFeasible : Prop) :
    effectiveRealizationSE d lam τ τt S W N ρ θ β γ ϱ κ a ηc ηs schemeFeasible =
      @ite ℝ (schemeFeasible ∧ ∀ l : Fin L, κ ≤ masrClosed d lam S W N θ a ηc ηs γ l)
        (Classical.propDecidable _)
        (spectralEfficiency τ τt (p1Objective S W N ρ β γ ϱ a ηc ηs)) 0 := (rfl)

theorem effectiveRealizationSE_nonneg {M K L : ℕ} [NeZero K] {d lam τ τt : ℝ}
    {S W : Fin M → Finset (Fin K)} {N : ℕ} {ρ : ℝ} {θ : Fin M → Fin L → ℝ}
    {β γ : Fin M → Fin K → ℝ} {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ} {a : Fin M → ℝ}
    {ηc : Fin M → Fin K → ℝ} {ηs : Fin M → Fin L → ℝ} {schemeFeasible : Prop}
    (hτ : 0 < τ) (hτt : τt ≤ τ) (hρ : 0 ≤ ρ) (ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1)
    (hηc : ∀ m k, 0 ≤ ηc m k) (hηs : ∀ m l, 0 ≤ ηs m l) (hβ : ∀ m k, 0 ≤ β m k)
    (hγ : ∀ m k, 0 ≤ γ m k) (hϱ : ∀ m k₁ k₂, 0 ≤ ϱ m k₁ k₂) :
    0 ≤ effectiveRealizationSE d lam τ τt S W N ρ θ β γ ϱ κ a ηc ηs schemeFeasible := by
  rw [effectiveRealizationSE_def]; split_ifs
  · refine spectralEfficiency_nonneg hτ hτt (le_p1Objective_iff.mpr fun k ↦ ?_)
    rw [sinrFromCoeff_def, ← sinrDenom_def]
    exact div_nonneg (mul_nonneg hρ (sq_nonneg _))
      (sinrDenom_pos (N := N) hρ ha hηc hηs hβ hγ hϱ k).le
  · exact le_rfl

end Papers.arxiv_2404_17263
