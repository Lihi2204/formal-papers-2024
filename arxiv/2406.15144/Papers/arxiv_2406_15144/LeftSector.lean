module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Sergej Parkhomenko,
   "Conformal bootstrap and Heterotic string Gepner models", arXiv:2406.15144 (v1),
   https://arxiv.org/abs/2406.15144. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15144.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Left-Moving Sector: N=1 Consistency, Spacetime SUSY, and GSO Projection

Formalizes Sections 2–3 (`version_14.tex:167–496`) of Alexander Belavin and Sergej Parkhomenko,
*"Conformal bootstrap and Heterotic string Gepner models"* (`arXiv:2406.15144v1`).

## Main declarations
- Diagonal `N = 1` Virasoro constraint vectors `beta1`, `beta2`, `betaCompact`, `betaConstraint`,
  and `SatisfiesLeftN1Consistency` together with NS/R sector classification
  (`ns_sector_d2_and_even_sL`, `r_sector_d2_and_odd_sL`).
- Spacetime supersymmetry anchor `beta0` and chiral/anti-chiral Ramond currents `susyCurrentVec`
  with weights `sigmaChiral` and `sigmaAntiChiral`, plus mutual locality of the chosen pairs.
- Left GSO projection `LeftGSO`, equivalence with the coordinate GSO form and mutual locality
  against `(S^+_σ, S^-_{σ̇})` (`leftGSO_iff_sum_sigmaChiral`, `leftGSO_iff_susyCurrentPos`,
  `leftGSO_iff_susyCurrentNegDot`), and the four-class bijections `isD2Zero_iff_leftQ_of_leftGSO`
  through `isD2Cospinor_iff_leftQ_of_leftGSO`.
- Admissible GSO-preserving orbifold twists (`twistLeftShift`, `IsAdmissibleTwist`) and massless
  left-moving vector boson (`leftVectorVec`), chiral scalar (`leftChiralScalarVec`), and
  anti-chiral scalar (`leftAntiChiralScalarVec`) states.

## Source correspondence
- `sec:2`, `LVir`, `2.LVert`: diagonal `N = 1` constraints and left vector labels.
- `sec:3`, `3.Vect`, `3.LSUSYa`, `3.GSO`, `3.GSO1`, `3.class`, `3.LGSOsol`, `3.Accept`:
  massless left states, spacetime SUSY currents, left GSO projection, and admissible twists.
-/

public section

namespace Papers.arxiv_2406_15144

open TauCeti.IntegralLattice Superconformal

/-! ### 1. Diagonal N=1 Virasoro Constraint Vectors -/

section N1Constraints

/-- First spacetime `N = 1` constraint vector `(1; 1, 0; 0, ..., 0; 0, ..., 0)`. -/
def beta1 : LeftVec :=
  ⟨1, fun a ↦ if a = 0 then 1 else 0, 0, 0⟩

theorem beta1_def : beta1 = ⟨1, fun a ↦ if a = 0 then 1 else 0, 0, 0⟩ := by rfl

@[simp] theorem beta1_q : beta1.q = 1 := by rfl
@[simp] theorem beta1_lam (a : Fin 2) : beta1.lam a = if a = 0 then 1 else 0 := by rfl
@[simp] theorem beta1_qL (i : Fin 5) : beta1.qL i = 0 := by rfl
@[simp] theorem beta1_sL (i : Fin 5) : beta1.sL i = 0 := by rfl

/-- Second spacetime `N = 1` constraint vector `(1; 0, 1; 0, ..., 0; 0, ..., 0)`. -/
def beta2 : LeftVec :=
  ⟨1, fun a ↦ if a = 1 then 1 else 0, 0, 0⟩

theorem beta2_def : beta2 = ⟨1, fun a ↦ if a = 1 then 1 else 0, 0, 0⟩ := by rfl

@[simp] theorem beta2_q : beta2.q = 1 := by rfl
@[simp] theorem beta2_lam (a : Fin 2) : beta2.lam a = if a = 1 then 1 else 0 := by rfl
@[simp] theorem beta2_qL (i : Fin 5) : beta2.qL i = 0 := by rfl
@[simp] theorem beta2_sL (i : Fin 5) : beta2.sL i = 0 := by rfl

/-- Compact factor `N = 1` constraint vector `(1; 0, 0; 0, ..., 0; 2 e_i)` for `i : Fin 5`. -/
def betaCompact (i : Fin 5) : LeftVec :=
  ⟨1, 0, 0, fun j ↦ if j = i then 2 else 0⟩

theorem betaCompact_def (i : Fin 5) :
    betaCompact i = ⟨1, 0, 0, fun j ↦ if j = i then 2 else 0⟩ := by rfl

@[simp] theorem betaCompact_q (i : Fin 5) : (betaCompact i).q = 1 := by rfl
@[simp] theorem betaCompact_lam (i : Fin 5) : (betaCompact i).lam = 0 := by rfl
@[simp] theorem betaCompact_qL (i : Fin 5) : (betaCompact i).qL = 0 := by rfl
@[simp] theorem betaCompact_sL (i j : Fin 5) :
    (betaCompact i).sL j = if j = i then 2 else 0 := by rfl

/-- The seven diagonal `N = 1` constraint vectors for the spacetime and compact factors. -/
def betaConstraint (j : Fin 7) : LeftVec :=
  match j with
  | 0 => beta1
  | 1 => beta2
  | ⟨2, _⟩ => betaCompact 0
  | ⟨3, _⟩ => betaCompact 1
  | ⟨4, _⟩ => betaCompact 2
  | ⟨5, _⟩ => betaCompact 3
  | ⟨6, _⟩ => betaCompact 4

theorem betaConstraint_def (j : Fin 7) :
    betaConstraint j =
      match j with
      | 0 => beta1
      | 1 => beta2
      | ⟨2, _⟩ => betaCompact 0
      | ⟨3, _⟩ => betaCompact 1
      | ⟨4, _⟩ => betaCompact 2
      | ⟨5, _⟩ => betaCompact 3
      | ⟨6, _⟩ => betaCompact 4 := by rfl

@[simp] theorem betaConstraint_zero : betaConstraint 0 = beta1 := by rfl
@[simp] theorem betaConstraint_one : betaConstraint 1 = beta2 := by rfl
@[simp] theorem betaConstraint_two : betaConstraint 2 = betaCompact 0 := by rfl
@[simp] theorem betaConstraint_three : betaConstraint 3 = betaCompact 1 := by rfl
@[simp] theorem betaConstraint_four : betaConstraint 4 = betaCompact 2 := by rfl
@[simp] theorem betaConstraint_five : betaConstraint 5 = betaCompact 3 := by rfl
@[simp] theorem betaConstraint_six : betaConstraint 6 = betaCompact 4 := by rfl

theorem betaConstraint_add_two (i : Fin 5) :
    betaConstraint ⟨i.1 + 2, by omega⟩ = betaCompact i := by
  fin_cases i <;> rfl

/-- Left pairing with `beta1`: `beta1 · μ = -μ.q + μ.lam 0`. -/
@[simp]
theorem leftInner_beta1 (k : Fin 5 → ℕ) (μ : LeftVec) :
    LeftVec.leftInner k beta1 μ = -μ.q + μ.lam 0 := by
  simp [LeftVec.leftInner_def]

/-- Left pairing with `beta2`: `beta2 · μ = -μ.q + μ.lam 1`. -/
@[simp]
theorem leftInner_beta2 (k : Fin 5 → ℕ) (μ : LeftVec) :
    LeftVec.leftInner k beta2 μ = -μ.q + μ.lam 1 := by
  simp [LeftVec.leftInner_def]

/-- Left pairing with `betaCompact i`: `(betaCompact i) · μ = -μ.q + μ.sL i / 2`. -/
@[simp]
theorem leftInner_betaCompact (k : Fin 5 → ℕ) (i : Fin 5) (μ : LeftVec) :
    LeftVec.leftInner k (betaCompact i) μ = -μ.q + (μ.sL i : ℚ) / 2 := by
  rw [LeftVec.leftInner_def]
  simp only [betaCompact_q, betaCompact_lam, betaCompact_qL, betaCompact_sL, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero, Int.cast_zero, zero_div, zero_sub]
  have hsum : ∑ x : Fin 5, -(((if x = i then (2 : ℤ) else 0 : ℤ) : ℚ) * (μ.sL x : ℚ) / 2) =
      -(μ.sL i : ℚ) := by fin_cases i <;> simp [Fin.sum_univ_five]
  rw [hsum]; ring

/-- Consistency with the diagonal `N = 1` Virasoro superalgebra: `μ` is mutually local with
every constraint vector `betaConstraint j`. -/
def SatisfiesLeftN1Consistency (k : Fin 5 → ℕ) (μ : LeftVec) : Prop :=
  ∀ j : Fin 7, LeftVec.MutuallyLocal k (betaConstraint j) μ

theorem satisfiesLeftN1Consistency_def (k : Fin 5 → ℕ) (μ : LeftVec) :
    SatisfiesLeftN1Consistency k μ =
      ∀ j : Fin 7, LeftVec.MutuallyLocal k (betaConstraint j) μ := by
  rfl

theorem satisfiesLeftN1Consistency_iff (k : Fin 5 → ℕ) (μ : LeftVec) :
    SatisfiesLeftN1Consistency k μ ↔
      LeftVec.MutuallyLocal k beta1 μ ∧ LeftVec.MutuallyLocal k beta2 μ ∧
        ∀ i : Fin 5, LeftVec.MutuallyLocal k (betaCompact i) μ := by
  constructor
  · exact fun h ↦ ⟨h 0, h 1, fun i ↦
      by simpa [betaConstraint_add_two] using h ⟨i.1 + 2, by omega⟩⟩
  · rintro ⟨h1, h2, hc⟩ j
    fin_cases j
    exacts [h1, h2, hc 0, hc 1, hc 2, hc 3, hc 4]

/-- The zero left vector satisfies diagonal `N = 1` consistency. -/
theorem satisfiesLeftN1Consistency_zero (k : Fin 5 → ℕ) : SatisfiesLeftN1Consistency k 0 :=
  fun _ ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨0, by simp⟩

/-- Diagonal `N = 1` consistency is closed under addition. -/
theorem satisfiesLeftN1Consistency_add {k : Fin 5 → ℕ} {μ₁ μ₂ : LeftVec}
    (h₁ : SatisfiesLeftN1Consistency k μ₁) (h₂ : SatisfiesLeftN1Consistency k μ₂) :
    SatisfiesLeftN1Consistency k (μ₁ + μ₂) := fun j ↦
  LeftVec.mutuallyLocal_symm (LeftVec.mutuallyLocal_add_left
    (LeftVec.mutuallyLocal_symm (h₁ j)) (LeftVec.mutuallyLocal_symm (h₂ j)))

/-- Diagonal `N = 1` consistency is closed under negation. -/
theorem satisfiesLeftN1Consistency_neg {k : Fin 5 → ℕ} {μ : LeftVec}
    (h : SatisfiesLeftN1Consistency k μ) : SatisfiesLeftN1Consistency k (-μ) := fun j ↦
  LeftVec.mutuallyLocal_symm (LeftVec.mutuallyLocal_neg_left (LeftVec.mutuallyLocal_symm (h j)))

/-- Diagonal `N = 1` consistency is closed under subtraction. -/
theorem satisfiesLeftN1Consistency_sub {k : Fin 5 → ℕ} {μ₁ μ₂ : LeftVec}
    (h₁ : SatisfiesLeftN1Consistency k μ₁) (h₂ : SatisfiesLeftN1Consistency k μ₂) :
    SatisfiesLeftN1Consistency k (μ₁ - μ₂) :=
  sub_eq_add_neg μ₁ μ₂ ▸ satisfiesLeftN1Consistency_add h₁ (satisfiesLeftN1Consistency_neg h₂)

/-- Diagonal `N = 1` consistency is closed under integer scaling. -/
theorem satisfiesLeftN1Consistency_zsmul {k : Fin 5 → ℕ} (z : ℤ) {μ : LeftVec}
    (h : SatisfiesLeftN1Consistency k μ) : SatisfiesLeftN1Consistency k (z • μ) := fun j ↦
  LeftVec.mutuallyLocal_symm
    (LeftVec.mutuallyLocal_zsmul_left z (LeftVec.mutuallyLocal_symm (h j)))

/-- Under `SatisfiesLeftN1Consistency`, the ghost picture charge `μ.q` is a half-integer. -/
theorem two_mul_q_int_of_satisfiesLeftN1Consistency {k : Fin 5 → ℕ} {μ : LeftVec}
    (h : SatisfiesLeftN1Consistency k μ) : ∃ z : ℤ, 2 * μ.q = z := by
  obtain ⟨z, hz⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp
    (((satisfiesLeftN1Consistency_iff k μ).mp h).2.2 0)
  rw [leftInner_betaCompact] at hz
  exact ⟨μ.sL 0 - 2 * z, by push_cast; linarith⟩

private theorem top_fin_two_eq_one : (⊤ : Fin 2) = 1 := rfl

private theorem checkerboardVector_two_zero : checkerboardVector 2 0 = 0 := by
  simp [checkerboardVector_apply, top_fin_two_eq_one]

private theorem checkerboardVector_two_one : checkerboardVector 2 1 = 1 := by
  simp [checkerboardVector_apply, top_fin_two_eq_one]

private theorem checkerboardCospinor_two_zero : checkerboardCospinor 2 0 = 1 / 2 := by
  simp [checkerboardCospinor_apply, top_fin_two_eq_one]

private theorem checkerboardCospinor_two_one : checkerboardCospinor 2 1 = -(1 / 2) := by
  simp [checkerboardCospinor_apply, top_fin_two_eq_one]; norm_num

private theorem even_int_ne_odd_rat {a b : ℤ} (h : (2 : ℚ) * a = 2 * b + 1) : False := by
  have hi : 2 * a = 2 * b + 1 := by
    exact_mod_cast (show ((2 * a : ℤ) : ℚ) = ((2 * b + 1 : ℤ) : ℚ) by push_cast; exact h)
  omega

private theorem half_int_absurd {m n : ℤ} (h : (m : ℚ) = (n : ℚ) + 1 / 2) : False :=
  even_int_ne_odd_rat (a := m) (b := n) (by linarith)

private theorem isD2Zero_coords {lam : Fin 2 → ℚ} (h : IsD2Zero lam) :
    (∃ z : ℤ, lam 0 = z) ∧ ∃ m : ℤ, lam 0 + lam 1 = 2 * m := by
  obtain ⟨hint, m, hm⟩ := (mem_checkerboardLattice_carrier_iff lam).mp ((isD2Zero_def lam).mp h)
  rw [Fin.sum_univ_two] at hm; exact ⟨hint 0, m, hm⟩

private theorem isD2Vector_coords {lam : Fin 2 → ℚ} (h : IsD2Vector lam) :
    (∃ z : ℤ, lam 0 = z) ∧ ∃ m : ℤ, lam 0 + lam 1 = 2 * m + 1 := by
  obtain ⟨hint, m, hm⟩ := (mem_checkerboardLattice_carrier_iff _).mp ((isD2Vector_def lam).mp h)
  obtain ⟨z0, hz0⟩ := hint 0
  rw [Pi.sub_apply, checkerboardVector_two_zero, sub_zero] at hz0
  rw [Fin.sum_univ_two, Pi.sub_apply, Pi.sub_apply, checkerboardVector_two_zero,
    checkerboardVector_two_one] at hm
  exact ⟨⟨z0, hz0⟩, m, by linarith⟩

private theorem isD2Spinor_coords {lam : Fin 2 → ℚ} (h : IsD2Spinor lam) :
    (∃ z : ℤ, lam 0 = z + 1 / 2) ∧ ∃ m : ℤ, lam 0 + lam 1 = 2 * m + 1 := by
  obtain ⟨hint, m, hm⟩ := (mem_checkerboardLattice_carrier_iff _).mp ((isD2Spinor_def lam).mp h)
  obtain ⟨z0, hz0⟩ := hint 0
  simp only [Pi.sub_apply, checkerboardSpinor_apply] at hz0 hm
  rw [Fin.sum_univ_two] at hm; exact ⟨⟨z0, by linarith⟩, m, by linarith⟩

private theorem isD2Cospinor_coords {lam : Fin 2 → ℚ} (h : IsD2Cospinor lam) :
    (∃ z : ℤ, lam 0 = z + 1 / 2) ∧ ∃ m : ℤ, lam 0 + lam 1 = 2 * m := by
  obtain ⟨hint, m, hm⟩ := (mem_checkerboardLattice_carrier_iff _).mp ((isD2Cospinor_def lam).mp h)
  obtain ⟨z0, hz0⟩ := hint 0
  rw [Pi.sub_apply, checkerboardCospinor_two_zero] at hz0
  rw [Fin.sum_univ_two, Pi.sub_apply, Pi.sub_apply, checkerboardCospinor_two_zero,
    checkerboardCospinor_two_one] at hm
  exact ⟨⟨z0, by linarith⟩, m, by linarith⟩

/-- In the NS sector (`μ.q = -1`), `N = 1` consistency forces every internal fermion index
`μ.sL i` to be even and restricts `μ.lam` to `[0]` or `[V]` of `D₂`. -/
theorem ns_sector_d2_and_even_sL {k : Fin 5 → ℕ} {μ : LeftVec}
    (hn1 : SatisfiesLeftN1Consistency k μ)
    (hlam : μ.lam ∈ (checkerboardLattice 2).dualCarrier) (hq : μ.q = -1) :
    (∀ i : Fin 5, Even (μ.sL i)) ∧ (IsD2Zero μ.lam ∨ IsD2Vector μ.lam) := by
  have hc := (satisfiesLeftN1Consistency_iff k μ).mp hn1
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp (hc.2.2 i)
    rw [leftInner_betaCompact, hq] at hz
    have hi : μ.sL i = (z - 1) + (z - 1) := by
      exact_mod_cast
        (by push_cast; linarith : ((μ.sL i : ℤ) : ℚ) = (((z - 1) + (z - 1) : ℤ) : ℚ))
    exact ⟨z - 1, hi⟩
  · obtain ⟨z0, hz0⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp hc.1
    rw [leftInner_beta1, hq] at hz0
    rcases d2_dual_partition hlam with h0 | hv | hs | hcos
    · exact Or.inl h0
    · exact Or.inr hv
    · obtain ⟨⟨a0, ha0⟩, -⟩ := isD2Spinor_coords hs
      exact False.elim (half_int_absurd (m := z0 - 1) (n := a0) (by push_cast; linarith))
    · obtain ⟨⟨a0, ha0⟩, -⟩ := isD2Cospinor_coords hcos
      exact False.elim (half_int_absurd (m := z0 - 1) (n := a0) (by push_cast; linarith))

/-- In the R sector (`μ.q = -1 / 2`), `N = 1` consistency forces every internal fermion index
`μ.sL i` to be odd and restricts `μ.lam` to `[S]` or `[C]` of `D₂`. -/
theorem r_sector_d2_and_odd_sL {k : Fin 5 → ℕ} {μ : LeftVec}
    (hn1 : SatisfiesLeftN1Consistency k μ)
    (hlam : μ.lam ∈ (checkerboardLattice 2).dualCarrier) (hq : μ.q = -(1 / 2)) :
    (∀ i : Fin 5, Odd (μ.sL i)) ∧ (IsD2Spinor μ.lam ∨ IsD2Cospinor μ.lam) := by
  have hc := (satisfiesLeftN1Consistency_iff k μ).mp hn1
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp (hc.2.2 i)
    rw [leftInner_betaCompact, hq] at hz
    have hi : μ.sL i = 2 * (z - 1) + 1 := by
      exact_mod_cast (by push_cast; linarith : ((μ.sL i : ℤ) : ℚ) = ((2 * (z - 1) + 1 : ℤ) : ℚ))
    exact ⟨z - 1, hi⟩
  · obtain ⟨z0, hz0⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp hc.1
    rw [leftInner_beta1, hq] at hz0
    rcases d2_dual_partition hlam with h0 | hv | hs | hcos
    · obtain ⟨⟨a0, ha0⟩, -⟩ := isD2Zero_coords h0
      exact False.elim (half_int_absurd (m := a0) (n := z0 - 1) (by push_cast; linarith))
    · obtain ⟨⟨a0, ha0⟩, -⟩ := isD2Vector_coords hv
      exact False.elim (half_int_absurd (m := a0) (n := z0 - 1) (by push_cast; linarith))
    · exact Or.inl hs
    · exact Or.inr hcos

end N1Constraints

/-! ### 2. Supersymmetry Anchor `β₀` and Space-Time SUSY Currents -/

section SUSYCurrents

/-- Left-moving GSO anchor vector `(1/2; 1/2, 1/2; 1, ..., 1; 1, ..., 1)`. -/
def beta0 : LeftVec :=
  ⟨1 / 2, fun _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ 1⟩

theorem beta0_def : beta0 = ⟨1 / 2, fun _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ 1⟩ := by rfl

@[simp] theorem beta0_q : beta0.q = 1 / 2 := by rfl
@[simp] theorem beta0_lam (a : Fin 2) : beta0.lam a = 1 / 2 := by rfl
@[simp] theorem beta0_qL (i : Fin 5) : beta0.qL i = 1 := by rfl
@[simp] theorem beta0_sL (i : Fin 5) : beta0.sL i = 1 := by rfl

/-- The pairing of each `N = 1` constraint vector with `beta0` vanishes. -/
theorem leftInner_betaConstraint_beta0 (k : Fin 5 → ℕ) (j : Fin 7) :
    LeftVec.leftInner k (betaConstraint j) beta0 = 0 := by
  fin_cases j <;> simp

/-- Every `N = 1` constraint vector is mutually local with `beta0`. -/
theorem mutuallyLocal_betaConstraint_beta0 (k : Fin 5 → ℕ) (j : Fin 7) :
    LeftVec.MutuallyLocal k (betaConstraint j) beta0 :=
  (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨0, leftInner_betaConstraint_beta0 k j⟩

/-- The GSO anchor `beta0` satisfies diagonal `N = 1` consistency. -/
theorem satisfiesLeftN1Consistency_beta0 (k : Fin 5 → ℕ) : SatisfiesLeftN1Consistency k beta0 :=
  mutuallyLocal_betaConstraint_beta0 k

/-- Self-pairing `beta0 · beta0 = 3/2 - (1/2) ∑_i 1/(k_i + 2)`. -/
theorem leftInner_beta0_self (k : Fin 5 → ℕ) :
    LeftVec.leftInner k beta0 beta0 =
      (3 : ℚ) / 2 - (1 / 2 : ℚ) * ∑ i : Fin 5, (1 : ℚ) / ((k i : ℚ) + 2) := by
  rw [LeftVec.leftInner_def]
  simp [Finset.sum_sub_distrib, one_div]; ring

/-- At critical central charge, `beta0 · beta0 = 1`. -/
theorem leftInner_beta0_self_of_isCriticalModel {k : Fin 5 → ℕ} (hk : IsCriticalModel k) :
    LeftVec.leftInner k beta0 beta0 = 1 := by
  rw [leftInner_beta0_self, (isCriticalModel_iff_sum_inv k).mp hk]
  ring

/-- Undotted Weyl spinor weight `σ` with coordinates `±1/2` and sum `±1`. -/
def sigmaChiral (b : Bool) : Fin 2 → ℚ := fun _ ↦ if b then 1 / 2 else -(1 / 2)

theorem sigmaChiral_def (b : Bool) :
    sigmaChiral b = fun _ ↦ if b then 1 / 2 else -(1 / 2) := by rfl

@[simp]
theorem sigmaChiral_apply (b : Bool) (a : Fin 2) :
    sigmaChiral b a = if b then 1 / 2 else -(1 / 2) := by rfl

/-- Coordinate sum of an undotted Weyl spinor weight `sigmaChiral b` is `±1`. -/
theorem sum_sigmaChiral (b : Bool) :
    ∑ a : Fin 2, sigmaChiral b a = if b then 1 else -1 := by
  cases b <;> simp

/-- Dotted Weyl spinor weight `σ̇` with coordinates `±1/2` and sum `0`. -/
def sigmaAntiChiral (b : Bool) : Fin 2 → ℚ :=
  fun a ↦ if (b ^^ (a == 1)) then 1 / 2 else -(1 / 2)

theorem sigmaAntiChiral_def (b : Bool) :
    sigmaAntiChiral b = fun a ↦ if (b ^^ (a == 1)) then 1 / 2 else -(1 / 2) := by rfl

@[simp]
theorem sigmaAntiChiral_apply (b : Bool) (a : Fin 2) :
    sigmaAntiChiral b a = if (b ^^ (a == 1)) then 1 / 2 else -(1 / 2) := by rfl

/-- Coordinate sum of a dotted Weyl spinor weight `sigmaAntiChiral b` vanishes. -/
theorem sum_sigmaAntiChiral (b : Bool) : ∑ a : Fin 2, sigmaAntiChiral b a = 0 := by
  cases b <;> simp [Fin.sum_univ_two]

/-- Left-moving spacetime SUSY current charge vector `S^±_λ`. -/
def susyCurrentVec (pos : Bool) (lam : Fin 2 → ℚ) : LeftVec :=
  ⟨-(1 / 2), lam, fun _ ↦ if pos then -1 else 1, fun _ ↦ if pos then -1 else 1⟩

theorem susyCurrentVec_def (pos : Bool) (lam : Fin 2 → ℚ) :
    susyCurrentVec pos lam =
      ⟨-(1 / 2), lam, fun _ ↦ if pos then -1 else 1, fun _ ↦ if pos then -1 else 1⟩ := by rfl

@[simp] theorem susyCurrentVec_q (pos : Bool) (lam : Fin 2 → ℚ) :
    (susyCurrentVec pos lam).q = -(1 / 2) := by rfl
@[simp] theorem susyCurrentVec_lam (pos : Bool) (lam : Fin 2 → ℚ) :
    (susyCurrentVec pos lam).lam = lam := by rfl
@[simp] theorem susyCurrentVec_qL (pos : Bool) (lam : Fin 2 → ℚ) (i : Fin 5) :
    (susyCurrentVec pos lam).qL i = if pos then -1 else 1 := by rfl
@[simp] theorem susyCurrentVec_sL (pos : Bool) (lam : Fin 2 → ℚ) (i : Fin 5) :
    (susyCurrentVec pos lam).sL i = if pos then -1 else 1 := by rfl

private theorem sum_sigmaChiral_sigmaAntiChiral (b b' : Bool) :
    ∑ a : Fin 2, sigmaChiral b a * sigmaAntiChiral b' a = 0 := by
  cases b <;> cases b' <;> simp [Fin.sum_univ_two]

private theorem sum_sigmaChiral_sigmaChiral (b b' : Bool) :
    ∑ a : Fin 2, sigmaChiral b a * sigmaChiral b' a = if b = b' then 1 / 2 else -(1 / 2) := by
  cases b <;> cases b' <;> simp

private theorem leftInner_susyCurrentVec_of_isCritical {k : Fin 5 → ℕ}
    (hk : IsCriticalModel k) (lam₁ lam₂ : Fin 2 → ℚ) (p₁ p₂ : Bool) :
    LeftVec.leftInner k (susyCurrentVec p₁ lam₁) (susyCurrentVec p₂ lam₂) =
      (if p₁ = p₂ then 1 / 2 else -1) + ∑ a : Fin 2, lam₁ a * lam₂ a := by
  have hcrit : ∑ i : Fin 5, ((k i : ℚ) + 2)⁻¹ = 1 := by
    simpa [one_div] using (isCriticalModel_iff_sum_inv k).mp hk
  rw [LeftVec.leftInner_def]
  cases p₁ <;> cases p₂ <;> simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, neg_div, sub_neg_eq_add, hcrit] <;> ring

/-- The SUSY currents `S^+_σ` and `S^-_{σ̇}` pair to `-1` at critical central charge. -/
theorem leftInner_susyCurrentVec_pos_neg_dot {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    (b b' : Bool) :
    LeftVec.leftInner k (susyCurrentVec true (sigmaChiral b))
      (susyCurrentVec false (sigmaAntiChiral b')) = -1 := by
  rw [leftInner_susyCurrentVec_of_isCritical hk, sum_sigmaChiral_sigmaAntiChiral]
  norm_num

/-- The SUSY currents `S^+_σ` and `S^-_{σ̇}` are mutually local at critical central charge. -/
theorem mutuallyLocal_susyCurrentVec_pos_neg_dot {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    (b b' : Bool) :
    LeftVec.MutuallyLocal k (susyCurrentVec true (sigmaChiral b))
      (susyCurrentVec false (sigmaAntiChiral b')) :=
  (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨-1, by simp [leftInner_susyCurrentVec_pos_neg_dot hk]⟩

/-- The SUSY currents `S^-_σ` and `S^+_{σ̇}` pair to `-1` at critical central charge. -/
theorem leftInner_susyCurrentVec_neg_pos_dot {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    (b b' : Bool) :
    LeftVec.leftInner k (susyCurrentVec false (sigmaChiral b))
      (susyCurrentVec true (sigmaAntiChiral b')) = -1 := by
  rw [leftInner_susyCurrentVec_of_isCritical hk, sum_sigmaChiral_sigmaAntiChiral]
  norm_num

/-- The SUSY currents `S^-_σ` and `S^+_{σ̇}` are mutually local at critical central charge. -/
theorem mutuallyLocal_susyCurrentVec_neg_pos_dot {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    (b b' : Bool) :
    LeftVec.MutuallyLocal k (susyCurrentVec false (sigmaChiral b))
      (susyCurrentVec true (sigmaAntiChiral b')) :=
  (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨-1, by simp [leftInner_susyCurrentVec_neg_pos_dot hk]⟩

/-- `S^+_σ` and `S^-_σ` fail mutual locality at critical central charge. -/
theorem not_mutuallyLocal_susyCurrentVec_pos_neg_same {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    (b b' : Bool) :
    ¬LeftVec.MutuallyLocal k (susyCurrentVec true (sigmaChiral b))
      (susyCurrentVec false (sigmaChiral b')) := by
  rw [LeftVec.mutuallyLocal_def]
  rintro ⟨z, hz⟩
  rw [leftInner_susyCurrentVec_of_isCritical hk, sum_sigmaChiral_sigmaChiral] at hz
  simp only [Bool.true_eq_false, ↓reduceIte] at hz
  split_ifs at hz
  · exact half_int_absurd (m := z) (n := -1) (by linarith)
  · exact half_int_absurd (m := z) (n := -2) (by linarith)

/-- `S^+_σ` and `S^+_{σ̇}` fail mutual locality at critical central charge. -/
theorem not_mutuallyLocal_susyCurrentVec_pos_pos_dot {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    (b b' : Bool) :
    ¬LeftVec.MutuallyLocal k (susyCurrentVec true (sigmaChiral b))
      (susyCurrentVec true (sigmaAntiChiral b')) := by
  rw [LeftVec.mutuallyLocal_def]
  rintro ⟨z, hz⟩
  rw [leftInner_susyCurrentVec_of_isCritical hk, sum_sigmaChiral_sigmaAntiChiral] at hz
  exact half_int_absurd (m := z) (n := 0) (by simp at hz; linarith)

end SUSYCurrents

/-! ### 3. Left GSO Equation and Four-Row Solution -/

section LeftGSOProjection

/-- Left GSO projection: mutual locality with the anchor vector `beta0`. -/
def LeftGSO (k : Fin 5 → ℕ) (μ : LeftVec) : Prop :=
  LeftVec.MutuallyLocal k beta0 μ

theorem leftGSO_def (k : Fin 5 → ℕ) (μ : LeftVec) :
    LeftGSO k μ = LeftVec.MutuallyLocal k beta0 μ := by rfl

/-- The zero left vector satisfies the left GSO projection. -/
theorem leftGSO_zero (k : Fin 5 → ℕ) : LeftGSO k 0 :=
  (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨0, by simp⟩

/-- The left GSO projection is closed under addition. -/
theorem leftGSO_add {k : Fin 5 → ℕ} {μ₁ μ₂ : LeftVec}
    (h₁ : LeftGSO k μ₁) (h₂ : LeftGSO k μ₂) : LeftGSO k (μ₁ + μ₂) :=
  LeftVec.mutuallyLocal_symm (LeftVec.mutuallyLocal_add_left
    (LeftVec.mutuallyLocal_symm h₁) (LeftVec.mutuallyLocal_symm h₂))

/-- The left GSO projection is closed under negation. -/
theorem leftGSO_neg {k : Fin 5 → ℕ} {μ : LeftVec} (h : LeftGSO k μ) : LeftGSO k (-μ) :=
  LeftVec.mutuallyLocal_symm (LeftVec.mutuallyLocal_neg_left (LeftVec.mutuallyLocal_symm h))

/-- The left GSO projection is closed under subtraction. -/
theorem leftGSO_sub {k : Fin 5 → ℕ} {μ₁ μ₂ : LeftVec}
    (h₁ : LeftGSO k μ₁) (h₂ : LeftGSO k μ₂) : LeftGSO k (μ₁ - μ₂) := by
  rw [sub_eq_add_neg]
  exact leftGSO_add h₁ (leftGSO_neg h₂)

/-- The left GSO projection is closed under integer scaling. -/
theorem leftGSO_zsmul {k : Fin 5 → ℕ} (z : ℤ) {μ : LeftVec} (h : LeftGSO k μ) :
    LeftGSO k (z • μ) :=
  LeftVec.mutuallyLocal_symm (LeftVec.mutuallyLocal_zsmul_left z (LeftVec.mutuallyLocal_symm h))

/-- Explicit expansion of `beta0 · μ` in terms of `μ.q`, `μ.lam`, and total internal charge
`μ.leftQ k`. -/
theorem leftInner_beta0_eq (k : Fin 5 → ℕ) (μ : LeftVec) :
    LeftVec.leftInner k beta0 μ =
      -(1 / 2 : ℚ) * μ.q + (1 / 2 : ℚ) * (μ.lam 0 + μ.lam 1) - (1 / 2 : ℚ) * μ.leftQ k := by
  rw [LeftVec.leftInner_def, LeftVec.leftQ_def]
  simp only [beta0_q, beta0_lam, beta0_qL, beta0_sL, Int.cast_one, one_mul, Fin.sum_univ_two]
  ring

private theorem sum_lam_int_of_satisfiesLeftN1Consistency {k : Fin 5 → ℕ} {μ : LeftVec}
    (hn1 : SatisfiesLeftN1Consistency k μ) : ∃ z : ℤ, μ.lam 0 + μ.lam 1 = z := by
  have hc := (satisfiesLeftN1Consistency_iff k μ).mp hn1
  obtain ⟨z1, hz1⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp hc.1
  obtain ⟨z2, hz2⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp hc.2.1
  obtain ⟨zc, hzc⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp (hc.2.2 0)
  rw [leftInner_beta1] at hz1
  rw [leftInner_beta2] at hz2
  rw [leftInner_betaCompact] at hzc
  exact ⟨z1 + z2 - 2 * zc + μ.sL 0, by push_cast; linarith⟩

private theorem leftInner_susyCurrentPos_true_add_beta0 (k : Fin 5 → ℕ) (μ : LeftVec) :
    LeftVec.leftInner k (susyCurrentVec true (sigmaChiral true)) μ +
      LeftVec.leftInner k beta0 μ = μ.lam 0 + μ.lam 1 := by
  rw [LeftVec.leftInner_def, leftInner_beta0_eq, LeftVec.leftQ_def]
  simp only [susyCurrentVec_q, susyCurrentVec_lam, susyCurrentVec_qL, susyCurrentVec_sL,
    sigmaChiral_apply, Fin.sum_univ_two, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  have hsum : ∑ i : Fin 5,
        (-(μ.qL i : ℚ) / ((k i : ℚ) + 2) - -(μ.sL i : ℚ) / 2) =
      -∑ i : Fin 5, ((μ.qL i : ℚ) / ((k i : ℚ) + 2) - (μ.sL i : ℚ) / 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

private theorem susyCurrentPos_false_eq_neg_beta0 :
    susyCurrentVec true (sigmaChiral false) = -beta0 := by
  ext <;> simp

private theorem beta0_sub_susyCurrentNegDot (b' : Bool) :
    beta0 - susyCurrentVec false (sigmaAntiChiral b') = if b' then beta2 else beta1 := by
  cases b'
  · ext i
    · simp; norm_num
    · fin_cases i <;> simp; norm_num
    · simp
    · simp
  · ext i
    · simp; norm_num
    · fin_cases i <;> simp; norm_num
    · simp
    · simp

private theorem sum_sigmaChiral_mul (b : Bool) (lam : Fin 2 → ℚ) :
    ∑ a : Fin 2, sigmaChiral b a * lam a =
      if b then (1 / 2 : ℚ) * (lam 0 + lam 1) else -(1 / 2 : ℚ) * (lam 0 + lam 1) := by
  cases b <;> simp [Fin.sum_univ_two, sigmaChiral_apply] <;> ring

/-- Under `N = 1` consistency, `LeftGSO k μ` is equivalent to the coordinate GSO equation. -/
theorem leftGSO_iff_sum_sigmaChiral {k : Fin 5 → ℕ} {μ : LeftVec}
    (hn1 : SatisfiesLeftN1Consistency k μ) (b : Bool) :
    LeftGSO k μ ↔
      ∃ z : ℤ, (1 / 2 : ℚ) * μ.q + (∑ a : Fin 2, sigmaChiral b a * μ.lam a) +
        (1 / 2 : ℚ) * μ.leftQ k = z := by
  rw [leftGSO_def, LeftVec.mutuallyLocal_def, leftInner_beta0_eq, sum_sigmaChiral_mul]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  · exact ⟨fun ⟨z, hz⟩ ↦ ⟨-z, by push_cast; linarith⟩,
      fun ⟨z, hz⟩ ↦ ⟨-z, by push_cast; linarith⟩⟩
  · obtain ⟨zs, hzs⟩ := sum_lam_int_of_satisfiesLeftN1Consistency hn1
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨zs - z, by push_cast; linarith⟩,
      fun ⟨z, hz⟩ ↦ ⟨zs - z, by push_cast; linarith⟩⟩

/-- Under `N = 1` consistency, the GSO condition `beta0 · μ ∈ ℤ` is equivalent to mutual locality
with the chiral spacetime supercurrent `S^+_σ`. -/
theorem leftGSO_iff_susyCurrentPos {k : Fin 5 → ℕ} {μ : LeftVec}
    (hn1 : SatisfiesLeftN1Consistency k μ) (b : Bool) :
    LeftGSO k μ ↔ LeftVec.MutuallyLocal k (susyCurrentVec true (sigmaChiral b)) μ := by
  cases b
  · rw [susyCurrentPos_false_eq_neg_beta0, leftGSO_def]
    exact ⟨LeftVec.mutuallyLocal_neg_left,
      fun h ↦ by simpa using LeftVec.mutuallyLocal_neg_left h⟩
  · obtain ⟨zs, hzs⟩ := sum_lam_int_of_satisfiesLeftN1Consistency hn1
    have hid := leftInner_susyCurrentPos_true_add_beta0 k μ
    rw [leftGSO_def, LeftVec.mutuallyLocal_def, LeftVec.mutuallyLocal_def]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨zs - z, by push_cast; linarith⟩,
      fun ⟨z, hz⟩ ↦ ⟨zs - z, by push_cast; linarith⟩⟩

/-- Under `N = 1` consistency, the GSO condition `beta0 · μ ∈ ℤ` is equivalent to mutual locality
with the anti-chiral spacetime supercurrent `S^-_{σ̇}`. -/
theorem leftGSO_iff_susyCurrentNegDot {k : Fin 5 → ℕ} {μ : LeftVec}
    (hn1 : SatisfiesLeftN1Consistency k μ) (b' : Bool) :
    LeftGSO k μ ↔ LeftVec.MutuallyLocal k (susyCurrentVec false (sigmaAntiChiral b')) μ := by
  have hc := (satisfiesLeftN1Consistency_iff k μ).mp hn1
  have hsub : LeftVec.leftInner k beta0 μ -
      LeftVec.leftInner k (susyCurrentVec false (sigmaAntiChiral b')) μ =
      LeftVec.leftInner k (if b' then beta2 else beta1) μ := by
    rw [← LeftVec.leftInner_sub_left, beta0_sub_susyCurrentNegDot]
  have hloc : LeftVec.MutuallyLocal k (if b' then beta2 else beta1) μ := by
    cases b' <;> [exact hc.1; exact hc.2.1]
  obtain ⟨z1, hz1⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp hloc
  rw [leftGSO_def, LeftVec.mutuallyLocal_def, LeftVec.mutuallyLocal_def]
  exact ⟨fun ⟨z0, hz0⟩ ↦ ⟨z0 - z1, by push_cast; linarith⟩,
    fun ⟨z, hz⟩ ↦ ⟨z + z1, by push_cast; linarith⟩⟩

/-- Under `N = 1` consistency and `LeftGSO`, the total internal `U(1)` charge `μ.leftQ k` is an
integer or half-integer (`2 * μ.leftQ k ∈ ℤ`). -/
theorem leftQ_half_int_of_leftGSO {k : Fin 5 → ℕ} {μ : LeftVec}
    (hn1 : SatisfiesLeftN1Consistency k μ) (hgso : LeftGSO k μ) :
    ∃ z : ℤ, 2 * μ.leftQ k = z := by
  obtain ⟨z0, hz0⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp hgso
  obtain ⟨zq, hzq⟩ := two_mul_q_int_of_satisfiesLeftN1Consistency hn1
  obtain ⟨zs, hzs⟩ := sum_lam_int_of_satisfiesLeftN1Consistency hn1
  rw [leftInner_beta0_eq] at hz0
  exact ⟨2 * zs - zq - 4 * z0, by push_cast; linarith⟩

private theorem iff_even_of_disj {P Q : Prop} {s : ℚ} (h : P ∨ Q)
    (hP : P → ∃ m : ℤ, s = 2 * m) (hQ : Q → ∃ m : ℤ, s = 2 * m + 1) :
    P ↔ ∃ m : ℤ, s = 2 * m := by
  rcases h with hp | hq
  · exact ⟨hP, fun _ ↦ hp⟩
  · obtain ⟨m', hm'⟩ := hQ hq
    refine ⟨fun hp ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hP hp
      exact False.elim (even_int_ne_odd_rat (a := m) (b := m') (by linarith))
    · exact False.elim (even_int_ne_odd_rat (a := m) (b := m') (by linarith))

private theorem iff_odd_of_disj {P Q : Prop} {s : ℚ} (h : P ∨ Q)
    (hP : P → ∃ m : ℤ, s = 2 * m + 1) (hQ : Q → ∃ m : ℤ, s = 2 * m) :
    P ↔ ∃ m : ℤ, s = 2 * m + 1 := by
  rcases h with hp | hq
  · exact ⟨hP, fun _ ↦ hp⟩
  · obtain ⟨m', hm'⟩ := hQ hq
    refine ⟨fun hp ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hP hp
      exact False.elim (even_int_ne_odd_rat (a := m') (b := m) (by linarith))
    · exact False.elim (even_int_ne_odd_rat (a := m') (b := m) (by linarith))

private theorem sum_lam_even_iff_isD2Zero_of_ns {k : Fin 5 → ℕ} {μ : LeftVec}
    (hlam : μ.lam ∈ (checkerboardLattice 2).dualCarrier)
    (hn1 : SatisfiesLeftN1Consistency k μ) (hq : μ.q = -1) :
    IsD2Zero μ.lam ↔ ∃ m : ℤ, μ.lam 0 + μ.lam 1 = 2 * m :=
  iff_even_of_disj (ns_sector_d2_and_even_sL hn1 hlam hq).2
    (fun h ↦ (isD2Zero_coords h).2) (fun h ↦ (isD2Vector_coords h).2)

private theorem sum_lam_odd_iff_isD2Vector_of_ns {k : Fin 5 → ℕ} {μ : LeftVec}
    (hlam : μ.lam ∈ (checkerboardLattice 2).dualCarrier)
    (hn1 : SatisfiesLeftN1Consistency k μ) (hq : μ.q = -1) :
    IsD2Vector μ.lam ↔ ∃ m : ℤ, μ.lam 0 + μ.lam 1 = 2 * m + 1 :=
  iff_odd_of_disj (ns_sector_d2_and_even_sL hn1 hlam hq).2.symm
    (fun h ↦ (isD2Vector_coords h).2) (fun h ↦ (isD2Zero_coords h).2)

private theorem sum_lam_odd_iff_isD2Spinor_of_r {k : Fin 5 → ℕ} {μ : LeftVec}
    (hlam : μ.lam ∈ (checkerboardLattice 2).dualCarrier)
    (hn1 : SatisfiesLeftN1Consistency k μ) (hq : μ.q = -(1 / 2)) :
    IsD2Spinor μ.lam ↔ ∃ m : ℤ, μ.lam 0 + μ.lam 1 = 2 * m + 1 :=
  iff_odd_of_disj (r_sector_d2_and_odd_sL hn1 hlam hq).2
    (fun h ↦ (isD2Spinor_coords h).2) (fun h ↦ (isD2Cospinor_coords h).2)

private theorem sum_lam_even_iff_isD2Cospinor_of_r {k : Fin 5 → ℕ} {μ : LeftVec}
    (hlam : μ.lam ∈ (checkerboardLattice 2).dualCarrier)
    (hn1 : SatisfiesLeftN1Consistency k μ) (hq : μ.q = -(1 / 2)) :
    IsD2Cospinor μ.lam ↔ ∃ m : ℤ, μ.lam 0 + μ.lam 1 = 2 * m :=
  iff_even_of_disj (r_sector_d2_and_odd_sL hn1 hlam hq).2.symm
    (fun h ↦ (isD2Cospinor_coords h).2) (fun h ↦ (isD2Spinor_coords h).2)

private theorem sum_lam_even_iff_sum_sigmaChiral_int (b : Bool) (lam : Fin 2 → ℚ) :
    (∃ m : ℤ, lam 0 + lam 1 = 2 * m) ↔
      ∃ z : ℤ, ∑ a : Fin 2, sigmaChiral b a * lam a = z := by
  rw [sum_sigmaChiral_mul]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  · exact ⟨fun ⟨m, hm⟩ ↦ ⟨-m, by push_cast; linarith⟩,
      fun ⟨z, hz⟩ ↦ ⟨-z, by push_cast; linarith⟩⟩
  · exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩, fun ⟨z, hz⟩ ↦ ⟨z, by linarith⟩⟩

private theorem sum_lam_odd_iff_sum_sigmaChiral_half (b : Bool) (lam : Fin 2 → ℚ) :
    (∃ m : ℤ, lam 0 + lam 1 = 2 * m + 1) ↔
      ∃ z : ℤ, ∑ a : Fin 2, sigmaChiral b a * lam a = z + 1 / 2 := by
  rw [sum_sigmaChiral_mul]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  · exact ⟨fun ⟨m, hm⟩ ↦ ⟨-m - 1, by push_cast; linarith⟩,
      fun ⟨z, hz⟩ ↦ ⟨-z - 1, by push_cast; linarith⟩⟩
  · exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩, fun ⟨z, hz⟩ ↦ ⟨z, by linarith⟩⟩

/-- In the NS sector (`μ.q = -1`) under `N = 1` consistency and `LeftGSO`, `μ.lam` lies in
`[0]` iff `μ.leftQ k` is an odd integer. -/
theorem isD2Zero_iff_leftQ_of_leftGSO {k : Fin 5 → ℕ} {μ : LeftVec}
    (hlam : μ.lam ∈ (checkerboardLattice 2).dualCarrier)
    (hn1 : SatisfiesLeftN1Consistency k μ) (hgso : LeftGSO k μ) (hq : μ.q = -1) :
    IsD2Zero μ.lam ↔ ∃ z : ℤ, μ.leftQ k = 2 * z + 1 := by
  obtain ⟨z0, hz0⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp hgso
  rw [leftInner_beta0_eq, hq] at hz0
  exact (sum_lam_even_iff_isD2Zero_of_ns hlam hn1 hq).trans
    ⟨fun ⟨m, hm⟩ ↦ ⟨m - z0, by push_cast; linarith⟩,
     fun ⟨z, hz⟩ ↦ ⟨z + z0, by push_cast; linarith⟩⟩

/-- In the NS sector (`μ.q = -1`) under `N = 1` consistency and `LeftGSO`, `μ.lam` lies in
`[V]` iff `μ.leftQ k` is an even integer. -/
theorem isD2Vector_iff_leftQ_of_leftGSO {k : Fin 5 → ℕ} {μ : LeftVec}
    (hlam : μ.lam ∈ (checkerboardLattice 2).dualCarrier)
    (hn1 : SatisfiesLeftN1Consistency k μ) (hgso : LeftGSO k μ) (hq : μ.q = -1) :
    IsD2Vector μ.lam ↔ ∃ z : ℤ, μ.leftQ k = 2 * z := by
  obtain ⟨z0, hz0⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp hgso
  rw [leftInner_beta0_eq, hq] at hz0
  exact (sum_lam_odd_iff_isD2Vector_of_ns hlam hn1 hq).trans
    ⟨fun ⟨m, hm⟩ ↦ ⟨1 + m - z0, by push_cast; linarith⟩,
     fun ⟨z, hz⟩ ↦ ⟨z + z0 - 1, by push_cast; linarith⟩⟩

/-- In the R sector (`μ.q = -1 / 2`) under `N = 1` consistency and `LeftGSO`, `μ.lam` lies in
`[S]` iff `μ.leftQ k ∈ 2ℤ - 1 / 2`. -/
theorem isD2Spinor_iff_leftQ_of_leftGSO {k : Fin 5 → ℕ} {μ : LeftVec}
    (hlam : μ.lam ∈ (checkerboardLattice 2).dualCarrier)
    (hn1 : SatisfiesLeftN1Consistency k μ) (hgso : LeftGSO k μ) (hq : μ.q = -(1 / 2)) :
    IsD2Spinor μ.lam ↔ ∃ z : ℤ, μ.leftQ k = 2 * z - 1 / 2 := by
  obtain ⟨z0, hz0⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp hgso
  rw [leftInner_beta0_eq, hq] at hz0
  exact (sum_lam_odd_iff_isD2Spinor_of_r hlam hn1 hq).trans
    ⟨fun ⟨m, hm⟩ ↦ ⟨1 + m - z0, by push_cast; linarith⟩,
     fun ⟨z, hz⟩ ↦ ⟨z + z0 - 1, by push_cast; linarith⟩⟩

/-- In the R sector (`μ.q = -1 / 2`) under `N = 1` consistency and `LeftGSO`, `μ.lam` lies in
`[C]` iff `μ.leftQ k ∈ 2ℤ + 1 / 2`. -/
theorem isD2Cospinor_iff_leftQ_of_leftGSO {k : Fin 5 → ℕ} {μ : LeftVec}
    (hlam : μ.lam ∈ (checkerboardLattice 2).dualCarrier)
    (hn1 : SatisfiesLeftN1Consistency k μ) (hgso : LeftGSO k μ) (hq : μ.q = -(1 / 2)) :
    IsD2Cospinor μ.lam ↔ ∃ z : ℤ, μ.leftQ k = 2 * z + 1 / 2 := by
  obtain ⟨z0, hz0⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp hgso
  rw [leftInner_beta0_eq, hq] at hz0
  exact (sum_lam_even_iff_isD2Cospinor_of_r hlam hn1 hq).trans
    ⟨fun ⟨m, hm⟩ ↦ ⟨m - z0, by push_cast; linarith⟩,
     fun ⟨z, hz⟩ ↦ ⟨z + z0, by push_cast; linarith⟩⟩

/-- In the NS sector, `μ.lam ∈ [0]` iff `∑ a, sigmaChiral b a * μ.lam a ∈ ℤ`. -/
theorem isD2Zero_iff_sum_sigmaChiral_of_ns {k : Fin 5 → ℕ} {μ : LeftVec}
    (hlam : μ.lam ∈ (checkerboardLattice 2).dualCarrier)
    (hn1 : SatisfiesLeftN1Consistency k μ) (hq : μ.q = -1) (b : Bool) :
    IsD2Zero μ.lam ↔ ∃ z : ℤ, ∑ a : Fin 2, sigmaChiral b a * μ.lam a = z :=
  (sum_lam_even_iff_isD2Zero_of_ns hlam hn1 hq).trans
    (sum_lam_even_iff_sum_sigmaChiral_int b μ.lam)

/-- In the NS sector, `μ.lam ∈ [V]` iff `∑ a, sigmaChiral b a * μ.lam a ∈ ℤ + 1/2`. -/
theorem isD2Vector_iff_sum_sigmaChiral_of_ns {k : Fin 5 → ℕ} {μ : LeftVec}
    (hlam : μ.lam ∈ (checkerboardLattice 2).dualCarrier)
    (hn1 : SatisfiesLeftN1Consistency k μ) (hq : μ.q = -1) (b : Bool) :
    IsD2Vector μ.lam ↔ ∃ z : ℤ, ∑ a : Fin 2, sigmaChiral b a * μ.lam a = z + 1 / 2 :=
  (sum_lam_odd_iff_isD2Vector_of_ns hlam hn1 hq).trans
    (sum_lam_odd_iff_sum_sigmaChiral_half b μ.lam)

/-- In the R sector, `μ.lam ∈ [S]` iff `∑ a, sigmaChiral b a * μ.lam a ∈ ℤ + 1/2`. -/
theorem isD2Spinor_iff_sum_sigmaChiral_of_r {k : Fin 5 → ℕ} {μ : LeftVec}
    (hlam : μ.lam ∈ (checkerboardLattice 2).dualCarrier)
    (hn1 : SatisfiesLeftN1Consistency k μ) (hq : μ.q = -(1 / 2)) (b : Bool) :
    IsD2Spinor μ.lam ↔ ∃ z : ℤ, ∑ a : Fin 2, sigmaChiral b a * μ.lam a = z + 1 / 2 :=
  (sum_lam_odd_iff_isD2Spinor_of_r hlam hn1 hq).trans
    (sum_lam_odd_iff_sum_sigmaChiral_half b μ.lam)

/-- In the R sector, `μ.lam ∈ [C]` iff `∑ a, sigmaChiral b a * μ.lam a ∈ ℤ`. -/
theorem isD2Cospinor_iff_sum_sigmaChiral_of_r {k : Fin 5 → ℕ} {μ : LeftVec}
    (hlam : μ.lam ∈ (checkerboardLattice 2).dualCarrier)
    (hn1 : SatisfiesLeftN1Consistency k μ) (hq : μ.q = -(1 / 2)) (b : Bool) :
    IsD2Cospinor μ.lam ↔ ∃ z : ℤ, ∑ a : Fin 2, sigmaChiral b a * μ.lam a = z :=
  (sum_lam_even_iff_isD2Cospinor_of_r hlam hn1 hq).trans
    (sum_lam_even_iff_sum_sigmaChiral_int b μ.lam)

end LeftGSOProjection

/-! ### 4. Admissible GSO Twists and Massless Left States -/

section TwistsAndMassless

/-- Left-moving internal twist shift `(0; 0, 0; -2 w; 0)`. -/
def twistLeftShift (w : Fin 5 → ℤ) : LeftVec :=
  ⟨0, 0, fun i ↦ -2 * w i, 0⟩

theorem twistLeftShift_def (w : Fin 5 → ℤ) :
    twistLeftShift w = ⟨0, 0, fun i ↦ -2 * w i, 0⟩ := by rfl

@[simp] theorem twistLeftShift_q (w : Fin 5 → ℤ) : (twistLeftShift w).q = 0 := by rfl
@[simp] theorem twistLeftShift_lam (w : Fin 5 → ℤ) : (twistLeftShift w).lam = 0 := by rfl
@[simp] theorem twistLeftShift_qL (w : Fin 5 → ℤ) (i : Fin 5) :
    (twistLeftShift w).qL i = -2 * w i := by rfl
@[simp] theorem twistLeftShift_sL (w : Fin 5 → ℤ) : (twistLeftShift w).sL = 0 := by rfl

/-- Admissibility condition for an orbifold twist vector `w`: `∑_i w_i / (k_i + 2) ∈ ℤ`. -/
def IsAdmissibleTwist (k : Fin 5 → ℕ) (w : Fin 5 → ℤ) : Prop :=
  ∃ z : ℤ, ∑ i : Fin 5, (w i : ℚ) / ((k i : ℚ) + 2) = z

theorem isAdmissibleTwist_def (k : Fin 5 → ℕ) (w : Fin 5 → ℤ) :
    IsAdmissibleTwist k w = ∃ z : ℤ, ∑ i : Fin 5, (w i : ℚ) / ((k i : ℚ) + 2) = z := by rfl

theorem leftInner_beta0_twistLeftShift (k : Fin 5 → ℕ) (w : Fin 5 → ℤ) :
    LeftVec.leftInner k beta0 (twistLeftShift w) =
      ∑ i : Fin 5, (w i : ℚ) / ((k i : ℚ) + 2) := by
  rw [LeftVec.leftInner_def]
  simp only [beta0_q, beta0_lam, beta0_qL, beta0_sL, twistLeftShift_q, twistLeftShift_lam,
    twistLeftShift_qL, twistLeftShift_sL, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, Int.cast_zero, zero_div, sub_zero, Int.cast_one, one_mul, Int.cast_mul,
    Int.cast_neg, Int.cast_ofNat, zero_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A twist shift satisfies the left GSO projection iff the twist vector is admissible. -/
theorem leftGSO_twistLeftShift_iff (k : Fin 5 → ℕ) (w : Fin 5 → ℤ) :
    LeftGSO k (twistLeftShift w) ↔ IsAdmissibleTwist k w := by
  rw [leftGSO_def, LeftVec.mutuallyLocal_def, leftInner_beta0_twistLeftShift,
    isAdmissibleTwist_def]

/-- Every twist shift `twistLeftShift w` automatically satisfies `N = 1` consistency. -/
theorem satisfiesLeftN1Consistency_twistLeftShift (k : Fin 5 → ℕ) (w : Fin 5 → ℤ) :
    SatisfiesLeftN1Consistency k (twistLeftShift w) := by
  rw [satisfiesLeftN1Consistency_iff, LeftVec.mutuallyLocal_def, LeftVec.mutuallyLocal_def]
  refine ⟨⟨0, by simp⟩, ⟨0, by simp⟩, fun i ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨0, by simp⟩⟩

/-- Adding an admissible twist shift preserves the left GSO condition. -/
theorem leftGSO_add_twistLeftShift {k : Fin 5 → ℕ} {μ : LeftVec} {w : Fin 5 → ℤ}
    (hμ : LeftGSO k μ) (hw : IsAdmissibleTwist k w) :
    LeftGSO k (μ + twistLeftShift w) :=
  leftGSO_add hμ ((leftGSO_twistLeftShift_iff k w).mpr hw)

/-- At critical central charge, the canonical Gepner shift `w₀ = (1, 1, 1, 1, 1)` is
admissible. -/
theorem allOnes_isAdmissibleTwist_of_isCritical {k : Fin 5 → ℕ} (hk : IsCriticalModel k) :
    IsAdmissibleTwist k (fun _ ↦ 1) :=
  ⟨1, by simpa using (isCriticalModel_iff_sum_inv k).mp hk⟩

/-- Left charge vector of the massless vector boson in the `(-1)` ghost picture. -/
def leftVectorVec (k : Fin 5 → ℕ) : LeftVec :=
  LeftVec.ofLabels k (-1) (checkerboardVector 2)
    (fun i ↦ N2MinimalModelLabel.chiral (k i) 0 (Nat.zero_le _))

theorem leftVectorVec_def (k : Fin 5 → ℕ) :
    leftVectorVec k = LeftVec.ofLabels k (-1) (checkerboardVector 2)
      (fun i ↦ N2MinimalModelLabel.chiral (k i) 0 (Nat.zero_le _)) := by rfl

@[simp] theorem leftVectorVec_q (k : Fin 5 → ℕ) : (leftVectorVec k).q = -1 :=
  LeftVec.ofLabels_q _ _ _ _
@[simp] theorem leftVectorVec_lam (k : Fin 5 → ℕ) :
    (leftVectorVec k).lam = checkerboardVector 2 :=
  LeftVec.ofLabels_lam _ _ _ _
@[simp] theorem leftVectorVec_qL (k : Fin 5 → ℕ) (i : Fin 5) :
    (leftVectorVec k).qL i = 0 := by
  rw [leftVectorVec_def, LeftVec.ofLabels_qL, N2MinimalModelLabel.chiral_q]; rfl
@[simp] theorem leftVectorVec_sL (k : Fin 5 → ℕ) (i : Fin 5) :
    (leftVectorVec k).sL i = 0 := by
  rw [leftVectorVec_def, LeftVec.ofLabels_sL, N2MinimalModelLabel.chiral_s]

/-- The left vector boson state has conformal weight `1`. -/
theorem leftWeight_leftVectorVec (k : Fin 5 → ℕ) :
    leftWeight (leftVectorVec k).q (leftVectorVec k).lam
      (∑ i : Fin 5, (N2MinimalModelLabel.chiral (k i) 0 (Nat.zero_le _)).weight) = 1 := by
  rw [leftWeight_def, leftVectorVec_q, ghostPictureWeight_neg_one, leftVectorVec_lam,
    leftSpacetimeWeight_def, ← checkerboardLattice_form_apply,
    checkerboardLattice_form_checkerboardVector_self]
  simp [N2MinimalModelLabel.weight_chiral]; norm_num

/-- The left vector boson satisfies diagonal `N = 1` consistency. -/
theorem satisfiesLeftN1Consistency_leftVectorVec (k : Fin 5 → ℕ) :
    SatisfiesLeftN1Consistency k (leftVectorVec k) := by
  rw [satisfiesLeftN1Consistency_iff, LeftVec.mutuallyLocal_def, LeftVec.mutuallyLocal_def]
  refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩, fun i ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨1, by simp⟩⟩
  · rw [leftInner_beta1, leftVectorVec_q, leftVectorVec_lam, checkerboardVector_two_zero]
    norm_num
  · rw [leftInner_beta2, leftVectorVec_q, leftVectorVec_lam, checkerboardVector_two_one]; norm_num

/-- The left vector boson satisfies the left GSO projection. -/
theorem leftGSO_leftVectorVec (k : Fin 5 → ℕ) : LeftGSO k (leftVectorVec k) := by
  rw [leftGSO_def, LeftVec.mutuallyLocal_def, leftInner_beta0_eq, leftVectorVec_q,
    leftVectorVec_lam, LeftVec.leftQ_def]
  simp only [leftVectorVec_qL, leftVectorVec_sL, Int.cast_zero, zero_div, sub_self,
    Finset.sum_const_zero, checkerboardVector_two_zero, checkerboardVector_two_one]
  exact ⟨1, by norm_num⟩

/-- Left charge vector of a massless chiral scalar state `Φ^l_{l,0}` in the `(-1)` picture. -/
def leftChiralScalarVec (k l : Fin 5 → ℕ) (hl : ∀ i, l i ≤ k i) : LeftVec :=
  LeftVec.ofLabels k (-1) 0 (fun i ↦ N2MinimalModelLabel.chiral (k i) (l i) (hl i))

theorem leftChiralScalarVec_def (k l : Fin 5 → ℕ) (hl : ∀ i, l i ≤ k i) :
    leftChiralScalarVec k l hl =
      LeftVec.ofLabels k (-1) 0 (fun i ↦ N2MinimalModelLabel.chiral (k i) (l i) (hl i)) := by rfl

@[simp] theorem leftChiralScalarVec_q (k l : Fin 5 → ℕ) (hl : ∀ i, l i ≤ k i) :
    (leftChiralScalarVec k l hl).q = -1 := LeftVec.ofLabels_q _ _ _ _
@[simp] theorem leftChiralScalarVec_lam (k l : Fin 5 → ℕ) (hl : ∀ i, l i ≤ k i) :
    (leftChiralScalarVec k l hl).lam = 0 := LeftVec.ofLabels_lam _ _ _ _
@[simp] theorem leftChiralScalarVec_qL (k l : Fin 5 → ℕ) (hl : ∀ i, l i ≤ k i) (i : Fin 5) :
    (leftChiralScalarVec k l hl).qL i = l i := by
  rw [leftChiralScalarVec_def, LeftVec.ofLabels_qL, N2MinimalModelLabel.chiral_q]
@[simp] theorem leftChiralScalarVec_sL (k l : Fin 5 → ℕ) (hl : ∀ i, l i ≤ k i) (i : Fin 5) :
    (leftChiralScalarVec k l hl).sL i = 0 := by
  rw [leftChiralScalarVec_def, LeftVec.ofLabels_sL, N2MinimalModelLabel.chiral_s]

/-- A massless chiral scalar with total `U(1)` charge `1` has left conformal weight `1`. -/
theorem leftWeight_leftChiralScalarVec {k l : Fin 5 → ℕ} (hl : ∀ i, l i ≤ k i)
    (hsum : ∑ i : Fin 5, (l i : ℚ) / ((k i : ℚ) + 2) = 1) :
    leftWeight (leftChiralScalarVec k l hl).q (leftChiralScalarVec k l hl).lam
      (∑ i : Fin 5, (N2MinimalModelLabel.chiral (k i) (l i) (hl i)).weight) = 1 := by
  rw [leftWeight_def, leftChiralScalarVec_q, ghostPictureWeight_neg_one, leftChiralScalarVec_lam,
    leftSpacetimeWeight_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div, add_zero,
    N2MinimalModelLabel.weight_chiral_eq_charge_div_two, N2MinimalModelLabel.charge_chiral,
    ← Finset.sum_div, hsum]
  norm_num

/-- Every chiral scalar state satisfies diagonal `N = 1` consistency. -/
theorem satisfiesLeftN1Consistency_leftChiralScalarVec {k l : Fin 5 → ℕ} (hl : ∀ i, l i ≤ k i) :
    SatisfiesLeftN1Consistency k (leftChiralScalarVec k l hl) := by
  rw [satisfiesLeftN1Consistency_iff, LeftVec.mutuallyLocal_def, LeftVec.mutuallyLocal_def]
  refine ⟨⟨1, by simp⟩, ⟨1, by simp⟩, fun i ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨1, by simp⟩⟩

/-- A chiral scalar with total `U(1)` charge `1` satisfies the left GSO projection. -/
theorem leftGSO_leftChiralScalarVec {k l : Fin 5 → ℕ} (hl : ∀ i, l i ≤ k i)
    (hsum : ∑ i : Fin 5, (l i : ℚ) / ((k i : ℚ) + 2) = 1) :
    LeftGSO k (leftChiralScalarVec k l hl) := by
  rw [leftGSO_def, LeftVec.mutuallyLocal_def, leftInner_beta0_eq, leftChiralScalarVec_q,
    leftChiralScalarVec_lam, leftChiralScalarVec_def, LeftVec.leftQ_ofLabels]
  simp only [N2MinimalModelLabel.charge_chiral, hsum, Pi.zero_apply, add_zero]
  exact ⟨0, by norm_num⟩

/-- Left charge vector of a massless anti-chiral scalar state `Φ^l_{-l,0}` in the `(-1)`
picture. -/
def leftAntiChiralScalarVec (k l : Fin 5 → ℕ) (hl : ∀ i, l i ≤ k i) : LeftVec :=
  LeftVec.ofLabels k (-1) 0 (fun i ↦ N2MinimalModelLabel.antiChiral (k i) (l i) (hl i))

theorem leftAntiChiralScalarVec_def (k l : Fin 5 → ℕ) (hl : ∀ i, l i ≤ k i) :
    leftAntiChiralScalarVec k l hl =
      LeftVec.ofLabels k (-1) 0 (fun i ↦ N2MinimalModelLabel.antiChiral (k i) (l i) (hl i)) := by
  rfl

@[simp] theorem leftAntiChiralScalarVec_q (k l : Fin 5 → ℕ) (hl : ∀ i, l i ≤ k i) :
    (leftAntiChiralScalarVec k l hl).q = -1 := LeftVec.ofLabels_q _ _ _ _
@[simp] theorem leftAntiChiralScalarVec_lam (k l : Fin 5 → ℕ) (hl : ∀ i, l i ≤ k i) :
    (leftAntiChiralScalarVec k l hl).lam = 0 := LeftVec.ofLabels_lam _ _ _ _
@[simp] theorem leftAntiChiralScalarVec_qL (k l : Fin 5 → ℕ) (hl : ∀ i, l i ≤ k i) (i : Fin 5) :
    (leftAntiChiralScalarVec k l hl).qL i = -(l i : ℤ) := by
  rw [leftAntiChiralScalarVec_def, LeftVec.ofLabels_qL, N2MinimalModelLabel.antiChiral_q]
@[simp] theorem leftAntiChiralScalarVec_sL (k l : Fin 5 → ℕ) (hl : ∀ i, l i ≤ k i) (i : Fin 5) :
    (leftAntiChiralScalarVec k l hl).sL i = 0 := by
  rw [leftAntiChiralScalarVec_def, LeftVec.ofLabels_sL, N2MinimalModelLabel.antiChiral_s]

/-- A massless anti-chiral scalar with `∑_i l_i / (k_i + 2) = 1` has left conformal weight `1`.
-/
theorem leftWeight_leftAntiChiralScalarVec {k l : Fin 5 → ℕ} (hl : ∀ i, l i ≤ k i)
    (hsum : ∑ i : Fin 5, (l i : ℚ) / ((k i : ℚ) + 2) = 1) :
    leftWeight (leftAntiChiralScalarVec k l hl).q (leftAntiChiralScalarVec k l hl).lam
      (∑ i : Fin 5, (N2MinimalModelLabel.antiChiral (k i) (l i) (hl i)).weight) = 1 := by
  rw [leftWeight_def, leftAntiChiralScalarVec_q, ghostPictureWeight_neg_one,
    leftAntiChiralScalarVec_lam, leftSpacetimeWeight_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div, add_zero,
    N2MinimalModelLabel.weight_antiChiral_eq_neg_charge_div_two,
    N2MinimalModelLabel.charge_antiChiral, neg_div, neg_neg, ← Finset.sum_div, hsum]
  norm_num

/-- Every anti-chiral scalar state satisfies diagonal `N = 1` consistency. -/
theorem satisfiesLeftN1Consistency_leftAntiChiralScalarVec {k l : Fin 5 → ℕ}
    (hl : ∀ i, l i ≤ k i) :
    SatisfiesLeftN1Consistency k (leftAntiChiralScalarVec k l hl) := by
  rw [satisfiesLeftN1Consistency_iff, LeftVec.mutuallyLocal_def, LeftVec.mutuallyLocal_def]
  refine ⟨⟨1, by simp⟩, ⟨1, by simp⟩, fun i ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨1, by simp⟩⟩

/-- An anti-chiral scalar with `∑_i l_i / (k_i + 2) = 1` satisfies the left GSO projection. -/
theorem leftGSO_leftAntiChiralScalarVec {k l : Fin 5 → ℕ} (hl : ∀ i, l i ≤ k i)
    (hsum : ∑ i : Fin 5, (l i : ℚ) / ((k i : ℚ) + 2) = 1) :
    LeftGSO k (leftAntiChiralScalarVec k l hl) := by
  rw [leftGSO_def, LeftVec.mutuallyLocal_def, leftInner_beta0_eq, leftAntiChiralScalarVec_q,
    leftAntiChiralScalarVec_lam, leftAntiChiralScalarVec_def, LeftVec.leftQ_ofLabels]
  simp only [N2MinimalModelLabel.charge_antiChiral, neg_div, Finset.sum_neg_distrib, hsum,
    Pi.zero_apply, add_zero]
  exact ⟨1, by norm_num⟩

end TwistsAndMassless

end Papers.arxiv_2406_15144
