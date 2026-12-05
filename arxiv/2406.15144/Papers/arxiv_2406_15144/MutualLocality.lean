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

public import Papers.arxiv_2406_15144.LeftSector
public import Papers.arxiv_2406_15144.RightSector

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full-Vertex Mutual Locality, Spinor Picture Repair, and Orbifold Compactifications

Formalizes Sections 6 and 7 (`version_14.tex:670–798`) of Alexander Belavin and Sergej
Parkhomenko, *"Conformal bootstrap and Heterotic string Gepner models"* (`arXiv:2406.15144v1`),
including the Case-1 repair of the `[S]` row in `(6.Modinv)`.

## Main declarations
- `IsQuasiDiagonalSeed`, `fullInner_of_isQuasiDiagonalSeed`, and
  `mutuallyLocalFull_iff_of_isQuasiDiagonalSeed`: reduction of the full monodromy pairing on
  quasi-diagonal vertices.
- `QuasiDiagonalClass`, `InQuasiDiagonalClass`, `modinv_spinor_q_pos_half_false`, and
  `mutuallyLocalFull_of_inQuasiDiagonalClass`: disproof of the literal `q = +1/2` typo in the
  `[S]` row of `(6.Modinv)` and the sharp mutual-locality proof across all `16` pairs of repaired
  quasi-diagonal classes.
- `betaAll`, `betaSpan`, `leftInner_betaAll_betaAll`, `fullInner_sub_shift_eq`, and
  `mutuallyLocalFull_add_betaSpan`: invariance under `ℤ`-linear shifts by `β₀, …, β₇`.
- `IsAdmissibleGroup`, `minAdmissibleGroup`, `maxAdmissibleGroup`,
  `fullInner_add_twistLeftShift_eq`, `SatisfiesOrbifoldLocality`,
  `mutuallyLocalFull_twistLeftShift_of_loc`, and
  `mutuallyLocalFull_twistLeftShift_add_betaSpan_of_loc`:
  Section 7 orbifold admissible groups, twisted monodromy phases, the `(Loc)` equation, and
  stability under supersymmetry and `N = 1` shifts.

## Source correspondence
- `sec:6`, `6.DiagV`, `6.Modinv`: quasi-diagonal vertices, charge/class matching, and `βᵢ` shifts
  (with `version_14.tex:720` `q = 1/2` corrected to `q = -1/2`, and `version_14.tex:741`
  `\vec{\mu}_R \cdot \vec{\mu}_R` corrected to `\vec{\mu}_R \cdot \tilde{\vec{\mu}}_R`).
- `sec:7`, `6.Gadm`, `Loc`: admissible orbifold subgroups, twisted pairing, `(Loc)` locality
  conditions, and compatibility with `β₀..β₇` shifts.

## Formalization Notes
- Case-1 Erratum #1 (`version_14.tex:720`, `(6.Modinv)` `[S]` row): literal `q = 1/2` violates
  `LeftGSO` and fails `MutuallyLocalFull` against every `[C]` state; repaired to `q = -1/2`.
-/

public section

namespace Papers.arxiv_2406_15144

open TauCeti.IntegralLattice Superconformal

/-! ### 1. Quasi-Diagonal Full Vertices and Monodromy Pairing -/

section QuasiDiagonal

/-- Quasi-diagonal matching condition `q_L = q_R` and `s_L = s_R` linking left and right internal
minimal-model labels. -/
def IsQuasiDiagonalSeed (μL : LeftVec) (μR : RightVec) : Prop :=
  μL.qL = μR.qR ∧ μL.sL = μR.sR

/-- Definitional expansion of `IsQuasiDiagonalSeed`. -/
theorem isQuasiDiagonalSeed_def (μL : LeftVec) (μR : RightVec) :
    IsQuasiDiagonalSeed μL μR = (μL.qL = μR.qR ∧ μL.sL = μR.sR) := by rfl

/-- On any quasi-diagonal seed pair, the total left and right internal `U(1)` charges coincide. -/
theorem leftQ_eq_rightQ_of_isQuasiDiagonalSeed (k : Fin 5 → ℕ) {μL : LeftVec} {μR : RightVec}
    (h : IsQuasiDiagonalSeed μL μR) : μL.leftQ k = μR.rightQ k := by
  rw [LeftVec.leftQ_def, RightVec.rightQ_def, h.1, h.2]

/-- On quasi-diagonal seeds, the internal `N = 2` contributions cancel identically in
`fullInner`. -/
theorem fullInner_of_isQuasiDiagonalSeed (k : Fin 5 → ℕ) {μL₁ μL₂ : LeftVec}
    {μR₁ μR₂ : RightVec} (h₁ : IsQuasiDiagonalSeed μL₁ μR₁) (h₂ : IsQuasiDiagonalSeed μL₂ μR₂) :
    fullInner k μL₁ μL₂ μR₁ μR₂ =
      -μL₁.q * μL₂.q + (∑ a : Fin 2, μL₁.lam a * μL₂.lam a) -
        (∑ I : Fin 8, μR₁.eta I * μR₂.eta I) -
        (∑ α : Fin 5, μR₁.lamR α * μR₂.lamR α) := by
  rw [fullInner_def, LeftVec.leftInner_def, RightVec.rightInner_def, h₁.1, h₁.2, h₂.1, h₂.2]
  ring

/-- When both right-moving `E_8` components lie in `e8Lattice.carrier`, full mutual locality of
quasi-diagonal seeds reduces modulo `ℤ` to `-q₁ q₂ + λ₁ · λ₂ - Λ₁ · Λ₂ ∈ ℤ`. -/
theorem mutuallyLocalFull_iff_of_isQuasiDiagonalSeed (k : Fin 5 → ℕ) {μL₁ μL₂ : LeftVec}
    {μR₁ μR₂ : RightVec} (h₁ : IsQuasiDiagonalSeed μL₁ μR₁) (h₂ : IsQuasiDiagonalSeed μL₂ μR₂)
    (hη₁ : μR₁.eta ∈ e8Lattice.carrier) (hη₂ : μR₂.eta ∈ e8Lattice.carrier) :
    MutuallyLocalFull k μL₁ μL₂ μR₁ μR₂ ↔
      ∃ z : ℤ, -μL₁.q * μL₂.q + (∑ a : Fin 2, μL₁.lam a * μL₂.lam a) -
        (∑ α : Fin 5, μR₁.lamR α * μR₂.lamR α) = z := by
  rw [mutuallyLocalFull_def, fullInner_of_isQuasiDiagonalSeed k h₁ h₂]
  obtain ⟨m, hm⟩ := e8Lattice_pair_int hη₁ hη₂
  rw [hm]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z + m, by push_cast; linarith⟩,
    fun ⟨z, hz⟩ ↦ ⟨z - m, by push_cast; linarith⟩⟩

end QuasiDiagonal

/-! ### 2. Quasi-Diagonal Conjugacy Classes, Spinor Picture Fix, and Mutual Locality -/

section QuasiDiagonalClasses

private theorem sum_mul_sub_form_int {n : ℕ} {x y rep₁ rep₂ : Fin n → ℚ}
    (hx : x - rep₁ ∈ (checkerboardLattice n).carrier)
    (hy : y - rep₂ ∈ (checkerboardLattice n).carrier)
    (hrep₁ : rep₁ ∈ (checkerboardLattice n).dualCarrier)
    (hrep₂ : rep₂ ∈ (checkerboardLattice n).dualCarrier) :
    ∃ z : ℤ, ∑ i : Fin n, x i * y i = z + (checkerboardLattice n).form rep₁ rep₂ := by
  have hy_dual : y ∈ (checkerboardLattice n).dualCarrier := by
    simpa using (checkerboardLattice n).dualCarrier.add_mem
      ((checkerboardLattice n).le_dual hy) hrep₂
  rw [dualCarrier, LinearMap.BilinForm.mem_dualSubmodule] at hy_dual hrep₁
  obtain ⟨z₁, hz₁⟩ := Submodule.mem_one.mp (hy_dual (x - rep₁) hx)
  obtain ⟨z₂, hz₂⟩ := Submodule.mem_one.mp (hrep₁ (y - rep₂) hy)
  rw [(checkerboardLattice n).isSymm.eq, eq_intCast] at hz₁
  rw [eq_intCast] at hz₂
  refine ⟨z₁ + z₂, ?_⟩
  have hid : (checkerboardLattice n).form x y =
      (checkerboardLattice n).form (x - rep₁) y + (checkerboardLattice n).form rep₁ (y - rep₂) +
        (checkerboardLattice n).form rep₁ rep₂ := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  rw [← checkerboardLattice_form_apply, hid, ← hz₁, ← hz₂]
  push_cast
  ring

private theorem checkerboardLattice_form_checkerboardVector_checkerboardCospinor {n : ℕ}
    [NeZero n] :
    (checkerboardLattice n).form (checkerboardVector n) (checkerboardCospinor n) = -(1 / 2) := by
  rw [checkerboardLattice_form_checkerboardCospinor, sum_checkerboardVector,
    checkerboardVector_top]
  norm_num

private theorem not_exists_int_add_half_rat (a : ℤ) : ¬∃ z : ℤ, (a : ℚ) + 1 / 2 = z := by
  rintro ⟨z, hz⟩
  have h : (2 * a + 1 : ℤ) = 2 * z := by
    exact_mod_cast (by linarith : (2 * (a : ℚ) + 1 : ℚ) = 2 * z)
  omega

private theorem sum_d2Spinor_coords {lam : Fin 2 → ℚ} (h : IsD2Spinor lam) :
    ∃ m : ℤ, lam 0 + lam 1 = 2 * m + 1 := by
  obtain ⟨-, m, hm⟩ := (mem_checkerboardLattice_carrier_iff _).mp ((isD2Spinor_def lam).mp h)
  simp only [Fin.sum_univ_two, Pi.sub_apply, checkerboardSpinor_apply] at hm
  exact ⟨m, by linarith⟩

/-- The four quasi-diagonal full-vertex conjugacy classes `[V]/[0]`, `[0]/[V]`, `[C]/[C]`, and
`[S]/[S]`. -/
inductive QuasiDiagonalClass
  /-- `[V]/[0]`: `q = -1`, `lam ∈ [V]` of `D_2`, `lamR ∈ [0]` of `D_5`. -/
  | v0
  /-- `[0]/[V]`: `q = -1`, `lam ∈ [0]` of `D_2`, `lamR ∈ [V]` of `D_5`. -/
  | zeroV
  /-- `[C]/[C]`: `q = -1/2`, `lam ∈ [C]` of `D_2`, `lamR ∈ [C]` of `D_5`. -/
  | cc
  /-- `[S]/[S]`: repaired `q = -1/2`, `lam ∈ [S]` of `D_2`, `lamR ∈ [S]` of `D_5`. -/
  | ss
  deriving DecidableEq

/-- Membership of a full quasi-diagonal vertex `(μL, μR)` in one of the four repaired
quasi-diagonal classes (satisfying left `N = 1` consistency, left GSO, right gauge consistency,
right `"GSO"`, and quasi-diagonal matching). -/
def InQuasiDiagonalClass (c : QuasiDiagonalClass) (k : Fin 5 → ℕ) (μL : LeftVec)
    (μR : RightVec) : Prop :=
  SatisfiesLeftN1Consistency k μL ∧ LeftGSO k μL ∧
    SatisfiesRightGaugeConsistency μR ∧ RightGSO k μR ∧ IsQuasiDiagonalSeed μL μR ∧
    match c with
    | .v0 => μL.q = -1 ∧ IsD2Vector μL.lam ∧ IsD5Zero μR.lamR
    | .zeroV => μL.q = -1 ∧ IsD2Zero μL.lam ∧ IsD5Vector μR.lamR
    | .cc => μL.q = -(1 / 2) ∧ IsD2Cospinor μL.lam ∧ IsD5Cospinor μR.lamR
    | .ss => μL.q = -(1 / 2) ∧ IsD2Spinor μL.lam ∧ IsD5Spinor μR.lamR

/-- Definitional expansion of `InQuasiDiagonalClass`. -/
theorem inQuasiDiagonalClass_def (c : QuasiDiagonalClass) (k : Fin 5 → ℕ) (μL : LeftVec)
    (μR : RightVec) :
    InQuasiDiagonalClass c k μL μR =
      (SatisfiesLeftN1Consistency k μL ∧ LeftGSO k μL ∧
        SatisfiesRightGaugeConsistency μR ∧ RightGSO k μR ∧ IsQuasiDiagonalSeed μL μR ∧
        match c with
        | .v0 => μL.q = -1 ∧ IsD2Vector μL.lam ∧ IsD5Zero μR.lamR
        | .zeroV => μL.q = -1 ∧ IsD2Zero μL.lam ∧ IsD5Vector μR.lamR
        | .cc => μL.q = -(1 / 2) ∧ IsD2Cospinor μL.lam ∧ IsD5Cospinor μR.lamR
        | .ss => μL.q = -(1 / 2) ∧ IsD2Spinor μL.lam ∧ IsD5Spinor μR.lamR) := by rfl

/-- Any quasi-diagonal vertex pair satisfying left `N = 1` consistency, left GSO, right gauge
consistency, right `"GSO"`, `lam ∈ D_2^∨`, and canonical NS/R picture `q = -1` or `q = -1/2`
falls into one of the four `QuasiDiagonalClass`es. -/
theorem inQuasiDiagonalClass_classification {k : Fin 5 → ℕ} {μL : LeftVec} {μR : RightVec}
    (hn1 : SatisfiesLeftN1Consistency k μL) (hgsoL : LeftGSO k μL)
    (hrg : SatisfiesRightGaugeConsistency μR) (hgsoR : RightGSO k μR)
    (hseed : IsQuasiDiagonalSeed μL μR) (hlam : μL.lam ∈ (checkerboardLattice 2).dualCarrier)
    (hq : μL.q = -1 ∨ μL.q = -(1 / 2)) :
    ∃ c : QuasiDiagonalClass, InQuasiDiagonalClass c k μL μR := by
  have hqeq : μL.leftQ k = μR.rightQ k := leftQ_eq_rightQ_of_isQuasiDiagonalSeed k hseed
  have hlamR : μR.lamR ∈ (checkerboardLattice 5).dualCarrier :=
    ((satisfiesRightGaugeConsistency_def μR).mp hrg).2
  have hnot_even_odd : ∀ {a b : ℤ} {x : ℚ}, x = 2 * a → x = 2 * b + 1 → False := by
    intro a b x ha hb
    have : (2 * a : ℤ) = 2 * b + 1 := by exact_mod_cast (by linarith : (2 * a : ℚ) = 2 * b + 1)
    omega
  have hnot_half_int : ∀ {a b : ℤ} {x : ℚ}, x = 2 * a + 1 / 2 → x = b → False := by
    intro a b x ha hb
    exact not_exists_int_add_half_rat (2 * a) ⟨b, by push_cast; linarith⟩
  have hnot_neg_half_int : ∀ {a b : ℤ} {x : ℚ}, x = 2 * a - 1 / 2 → x = b → False := by
    intro a b x ha hb
    exact not_exists_int_add_half_rat (2 * a - 1) ⟨b, by push_cast; linarith⟩
  have hnot_pos_neg_half : ∀ {a b : ℤ} {x : ℚ}, x = 2 * a + 1 / 2 → x = 2 * b - 1 / 2 → False := by
    intro a b x ha hb
    have : (2 * a + 1 : ℤ) = 2 * b := by
      exact_mod_cast (by linarith : (2 * (a : ℚ) + 1 : ℚ) = 2 * b)
    omega
  rcases hq with hq1 | hq2
  · rcases (ns_sector_d2_and_even_sL hn1 hlam hq1).2 with h0 | hV
    · obtain ⟨z, hz⟩ := (isD2Zero_iff_leftQ_of_leftGSO hlam hn1 hgsoL hq1).mp h0
      rw [hqeq] at hz
      rcases d5_dual_partition hlamR with r0 | rV | rS | rC
      · obtain ⟨m, hm⟩ := (isD5Zero_iff_rightQ_of_rightGSO hlamR hgsoR).mp r0
        exact (hnot_even_odd hm hz).elim
      · exact ⟨.zeroV, hn1, hgsoL, hrg, hgsoR, hseed, hq1, h0, rV⟩
      · obtain ⟨m, hm⟩ := (isD5Spinor_iff_rightQ_of_rightGSO hlamR hgsoR).mp rS
        exact (hnot_neg_half_int (b := 2 * z + 1) hm (by push_cast; exact hz)).elim
      · obtain ⟨m, hm⟩ := (isD5Cospinor_iff_rightQ_of_rightGSO hlamR hgsoR).mp rC
        exact (hnot_half_int (b := 2 * z + 1) hm (by push_cast; exact hz)).elim
    · obtain ⟨z, hz⟩ := (isD2Vector_iff_leftQ_of_leftGSO hlam hn1 hgsoL hq1).mp hV
      rw [hqeq] at hz
      rcases d5_dual_partition hlamR with r0 | rV | rS | rC
      · exact ⟨.v0, hn1, hgsoL, hrg, hgsoR, hseed, hq1, hV, r0⟩
      · obtain ⟨m, hm⟩ := (isD5Vector_iff_rightQ_of_rightGSO hlamR hgsoR).mp rV
        exact (hnot_even_odd hz hm).elim
      · obtain ⟨m, hm⟩ := (isD5Spinor_iff_rightQ_of_rightGSO hlamR hgsoR).mp rS
        exact (hnot_neg_half_int (b := 2 * z) hm (by push_cast; exact hz)).elim
      · obtain ⟨m, hm⟩ := (isD5Cospinor_iff_rightQ_of_rightGSO hlamR hgsoR).mp rC
        exact (hnot_half_int (b := 2 * z) hm (by push_cast; exact hz)).elim
  · rcases (r_sector_d2_and_odd_sL hn1 hlam hq2).2 with hS | hC
    · obtain ⟨z, hz⟩ := (isD2Spinor_iff_leftQ_of_leftGSO hlam hn1 hgsoL hq2).mp hS
      rw [hqeq] at hz
      rcases d5_dual_partition hlamR with r0 | rV | rS | rC
      · obtain ⟨m, hm⟩ := (isD5Zero_iff_rightQ_of_rightGSO hlamR hgsoR).mp r0
        exact (hnot_neg_half_int (b := 2 * m) hz (by push_cast; exact hm)).elim
      · obtain ⟨m, hm⟩ := (isD5Vector_iff_rightQ_of_rightGSO hlamR hgsoR).mp rV
        exact (hnot_neg_half_int (b := 2 * m + 1) hz (by push_cast; exact hm)).elim
      · exact ⟨.ss, hn1, hgsoL, hrg, hgsoR, hseed, hq2, hS, rS⟩
      · obtain ⟨m, hm⟩ := (isD5Cospinor_iff_rightQ_of_rightGSO hlamR hgsoR).mp rC
        exact (hnot_pos_neg_half hm hz).elim
    · obtain ⟨z, hz⟩ := (isD2Cospinor_iff_leftQ_of_leftGSO hlam hn1 hgsoL hq2).mp hC
      rw [hqeq] at hz
      rcases d5_dual_partition hlamR with r0 | rV | rS | rC
      · obtain ⟨m, hm⟩ := (isD5Zero_iff_rightQ_of_rightGSO hlamR hgsoR).mp r0
        exact (hnot_half_int (b := 2 * m) hz (by push_cast; exact hm)).elim
      · obtain ⟨m, hm⟩ := (isD5Vector_iff_rightQ_of_rightGSO hlamR hgsoR).mp rV
        exact (hnot_half_int (b := 2 * m + 1) hz (by push_cast; exact hm)).elim
      · obtain ⟨m, hm⟩ := (isD5Spinor_iff_rightQ_of_rightGSO hlamR hgsoR).mp rS
        exact (hnot_pos_neg_half hz hm).elim
      · exact ⟨.cc, hn1, hgsoL, hrg, hgsoR, hseed, hq2, hC, rC⟩

/-- Total internal `U(1)` charge congruence forced by membership in each `QuasiDiagonalClass`. -/
theorem leftQ_of_inQuasiDiagonalClass {c : QuasiDiagonalClass} {k : Fin 5 → ℕ} {μL : LeftVec}
    {μR : RightVec} (hc : InQuasiDiagonalClass c k μL μR) :
    match c with
    | .v0 => ∃ z : ℤ, μL.leftQ k = 2 * z
    | .zeroV => ∃ z : ℤ, μL.leftQ k = 2 * z + 1
    | .cc => ∃ z : ℤ, μL.leftQ k = 2 * z + 1 / 2
    | .ss => ∃ z : ℤ, μL.leftQ k = 2 * z - 1 / 2 := by
  rcases hc with ⟨hn1, hgsoL, -, -, -, hrest⟩
  cases c <;> rcases hrest with ⟨hq, hlam, -⟩
  · exact (isD2Vector_iff_leftQ_of_leftGSO (isD2Vector_mem_dual hlam) hn1 hgsoL hq).mp hlam
  · exact (isD2Zero_iff_leftQ_of_leftGSO (isD2Zero_mem_dual hlam) hn1 hgsoL hq).mp hlam
  · exact (isD2Cospinor_iff_leftQ_of_leftGSO (isD2Cospinor_mem_dual hlam) hn1 hgsoL hq).mp hlam
  · exact (isD2Spinor_iff_leftQ_of_leftGSO (isD2Spinor_mem_dual hlam) hn1 hgsoL hq).mp hlam

/-- Taking `q = +1/2` in the `[S]` row universally violates the left GSO projection because
`β₀ · μ_L ∈ ℤ + 1/2`. -/
theorem not_leftGSO_of_spinor_q_pos_half (k : Fin 5 → ℕ) {μL : LeftVec}
    (hq : μL.q = 1 / 2) (hlam : IsD2Spinor μL.lam)
    (hQ : ∃ z : ℤ, μL.leftQ k = 2 * z - 1 / 2) : ¬ LeftGSO k μL := by
  obtain ⟨m, hm⟩ := sum_d2Spinor_coords hlam
  obtain ⟨z, hz⟩ := hQ
  rw [leftGSO_def, LeftVec.mutuallyLocal_def]
  rintro ⟨w, hw⟩
  rw [leftInner_beta0_eq, hq, hm, hz] at hw
  exact not_exists_int_add_half_rat (m - z) ⟨w, by push_cast; linarith⟩

/-- Taking `q = +1/2` in the `[S]` row universally fails mutual locality against every `[C]`
quasi-diagonal state because the full monodromy pairing lands in `ℤ - 1/2`. -/
theorem not_mutuallyLocalFull_spinor_q_pos_half_cospinor (k : Fin 5 → ℕ)
    {μL μL' : LeftVec} {μR μR' : RightVec} (hq : μL.q = 1 / 2) (hlam : IsD2Spinor μL.lam)
    (hlamR : IsD5Spinor μR.lamR) (hseed : IsQuasiDiagonalSeed μL μR)
    (hη : μR.eta ∈ e8Lattice.carrier) (hc : InQuasiDiagonalClass .cc k μL' μR') :
    ¬ MutuallyLocalFull k μL μL' μR μR' := by
  rw [inQuasiDiagonalClass_def] at hc
  rcases hc with ⟨-, -, hrg', -, hseed', hq', hlam', hlamR'⟩
  rw [mutuallyLocalFull_iff_of_isQuasiDiagonalSeed k hseed hseed' hη
    ((satisfiesRightGaugeConsistency_def _).mp hrg').1]
  rw [isD2Spinor_def] at hlam
  rw [isD2Cospinor_def] at hlam'
  rw [isD5Spinor_def] at hlamR
  rw [isD5Cospinor_def] at hlamR'
  obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int hlam hlam'
    checkerboardSpinor_mem_dualCarrier checkerboardCospinor_mem_dualCarrier
  obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int hlamR hlamR'
    checkerboardSpinor_mem_dualCarrier checkerboardCospinor_mem_dualCarrier
  rw [checkerboardLattice_form_checkerboardSpinor_checkerboardCospinor] at hz₂ hz₅
  rintro ⟨w, hw⟩
  rw [hq, hq', hz₂, hz₅] at hw
  exact not_exists_int_add_half_rat (z₂ - z₅ - 1) ⟨w, by push_cast; linarith⟩

private def quinticPosHalfSpinorLeft : LeftVec :=
  ⟨1 / 2, checkerboardSpinor 2, 0, fun _ ↦ 1⟩

private def quinticSpinorRight : RightVec :=
  ⟨0, checkerboardSpinor 5, 0, fun _ ↦ 1⟩

private def quinticCospinorLeft : LeftVec :=
  ⟨-(1 / 2), checkerboardCospinor 2, 0, fun _ ↦ -1⟩

private def quinticCospinorRight : RightVec :=
  ⟨0, checkerboardCospinor 5, 0, fun _ ↦ -1⟩

private theorem isD2Spinor_checkerboardSpinor : IsD2Spinor (checkerboardSpinor 2) := by
  rw [isD2Spinor_def, sub_self]; exact zero_mem _

private theorem isD5Spinor_checkerboardSpinor : IsD5Spinor (checkerboardSpinor 5) := by
  rw [isD5Spinor_def, sub_self]; exact zero_mem _

private theorem isD2Cospinor_checkerboardCospinor : IsD2Cospinor (checkerboardCospinor 2) := by
  rw [isD2Cospinor_def, sub_self]; exact zero_mem _

private theorem isD5Cospinor_checkerboardCospinor : IsD5Cospinor (checkerboardCospinor 5) := by
  rw [isD5Cospinor_def, sub_self]; exact zero_mem _

private theorem isD2Zero_zero : IsD2Zero (0 : Fin 2 → ℚ) := by
  rw [isD2Zero_def]; exact zero_mem _

private theorem isD5Zero_zero : IsD5Zero (0 : Fin 5 → ℚ) := by
  rw [isD5Zero_def]; exact zero_mem _

private theorem isD2Vector_checkerboardVector : IsD2Vector (checkerboardVector 2) := by
  rw [isD2Vector_def, sub_self]; exact zero_mem _

private theorem isD5Vector_checkerboardVector : IsD5Vector (checkerboardVector 5) := by
  rw [isD5Vector_def, sub_self]; exact zero_mem _

private theorem top_fin_two_eq : (⊤ : Fin 2) = 1 := rfl

private theorem quinticCospinor_inClass (k : Fin 5 → ℕ) :
    InQuasiDiagonalClass .cc k quinticCospinorLeft quinticCospinorRight := by
  rw [inQuasiDiagonalClass_def]
  refine ⟨?_, ?_, (satisfiesRightGaugeConsistency_def _).mpr
      ⟨zero_mem _, checkerboardCospinor_mem_dualCarrier⟩,
    ?_, (isQuasiDiagonalSeed_def _ _).mpr ⟨rfl, rfl⟩,
    rfl, isD2Cospinor_checkerboardCospinor, isD5Cospinor_checkerboardCospinor⟩
  · rw [satisfiesLeftN1Consistency_iff, LeftVec.mutuallyLocal_def, LeftVec.mutuallyLocal_def]
    refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩, fun i ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨0, ?_⟩⟩
    · simp [quinticCospinorLeft, checkerboardCospinor_apply, top_fin_two_eq]
      norm_num
    · simp [quinticCospinorLeft, checkerboardCospinor_apply, top_fin_two_eq]
      norm_num
    · simp [quinticCospinorLeft]; norm_num
  · rw [leftGSO_def, LeftVec.mutuallyLocal_def, leftInner_beta0_eq, LeftVec.leftQ_def]
    refine ⟨-1, ?_⟩
    simp [quinticCospinorLeft, checkerboardCospinor_apply, top_fin_two_eq]
    norm_num
  · rw [rightGSO_iff, RightVec.rightQ_def, (checkerboardLattice 5).isSymm.eq]
    dsimp only [quinticCospinorRight]
    rw [checkerboardLattice_form_checkerboardCospinor, sum_checkerboardSpinor,
      checkerboardSpinor_apply]
    refine ⟨2, ?_⟩
    simp
    norm_num

/-- Disproof of the literal `q = +1/2` formula in the `[S]` row of `(6.Modinv)`: it always
violates `LeftGSO`, always fails `MutuallyLocalFull` against every `[C]` quasi-diagonal state,
and admits an explicit `quinticLevels` witness satisfying all valid consistency, right-`"GSO"`,
and seed conditions yet failing both. -/
theorem modinv_spinor_q_pos_half_false :
    (∀ (k : Fin 5 → ℕ) (μL : LeftVec),
      μL.q = 1 / 2 → IsD2Spinor μL.lam → (∃ z : ℤ, μL.leftQ k = 2 * z - 1 / 2) →
      ¬ LeftGSO k μL) ∧
    (∀ (k : Fin 5 → ℕ) (μL μL' : LeftVec) (μR μR' : RightVec),
      μL.q = 1 / 2 → IsD2Spinor μL.lam → IsD5Spinor μR.lamR →
      IsQuasiDiagonalSeed μL μR → μR.eta ∈ e8Lattice.carrier →
      InQuasiDiagonalClass .cc k μL' μR' →
      ¬ MutuallyLocalFull k μL μL' μR μR') ∧
    (∃ (μL : LeftVec) (μR : RightVec) (μL' : LeftVec) (μR' : RightVec),
      μL.q = 1 / 2 ∧ IsD2Spinor μL.lam ∧ IsD5Spinor μR.lamR ∧
      IsQuasiDiagonalSeed μL μR ∧
      SatisfiesLeftN1Consistency quinticLevels μL ∧
      SatisfiesRightGaugeConsistency μR ∧ RightGSO quinticLevels μR ∧
      (∃ z : ℤ, μL.leftQ quinticLevels = 2 * z - 1 / 2) ∧
      InQuasiDiagonalClass .cc quinticLevels μL' μR' ∧
      ¬ LeftGSO quinticLevels μL ∧
      ¬ MutuallyLocalFull quinticLevels μL μL' μR μR') := by
  refine ⟨not_leftGSO_of_spinor_q_pos_half,
    fun k μL μL' μR μR' ↦ not_mutuallyLocalFull_spinor_q_pos_half_cospinor k,
    ⟨quinticPosHalfSpinorLeft, quinticSpinorRight, quinticCospinorLeft, quinticCospinorRight,
      rfl, isD2Spinor_checkerboardSpinor, isD5Spinor_checkerboardSpinor,
      (isQuasiDiagonalSeed_def _ _).mpr ⟨rfl, rfl⟩, ?_,
      (satisfiesRightGaugeConsistency_def _).mpr
        ⟨zero_mem _, checkerboardSpinor_mem_dualCarrier⟩,
      ?_, ⟨-1, ?_⟩, quinticCospinor_inClass quinticLevels, ?_, ?_⟩⟩
  · rw [satisfiesLeftN1Consistency_iff, LeftVec.mutuallyLocal_def, LeftVec.mutuallyLocal_def]
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, fun i ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨0, ?_⟩⟩
    · simp [quinticPosHalfSpinorLeft, checkerboardSpinor_apply]
    · simp [quinticPosHalfSpinorLeft, checkerboardSpinor_apply]
    · simp [quinticPosHalfSpinorLeft]
  · rw [rightGSO_iff, RightVec.rightQ_def]
    dsimp only [quinticSpinorRight]
    rw [checkerboardLattice_form_checkerboardSpinor_self]
    refine ⟨0, ?_⟩
    simp
    norm_num
  · rw [LeftVec.leftQ_def]
    simp [quinticPosHalfSpinorLeft]
    norm_num
  · exact not_leftGSO_of_spinor_q_pos_half quinticLevels rfl isD2Spinor_checkerboardSpinor
      ⟨-1, by rw [LeftVec.leftQ_def]; simp [quinticPosHalfSpinorLeft]; norm_num⟩
  · exact not_mutuallyLocalFull_spinor_q_pos_half_cospinor quinticLevels rfl
      isD2Spinor_checkerboardSpinor isD5Spinor_checkerboardSpinor
      ((isQuasiDiagonalSeed_def _ _).mpr ⟨rfl, rfl⟩) (zero_mem _)
      (quinticCospinor_inClass quinticLevels)

/-- **Sharp repair of `(6.Modinv)`**: with `q = -1/2` in both `[C]` and `[S]`, any two full
quasi-diagonal vertices belonging to any pair of classes `(c₁, c₂)` (covering all `16` pairs) are
mutually local. -/
theorem mutuallyLocalFull_of_inQuasiDiagonalClass (c₁ c₂ : QuasiDiagonalClass) (k : Fin 5 → ℕ)
    {μL₁ μL₂ : LeftVec} {μR₁ μR₂ : RightVec} (h₁ : InQuasiDiagonalClass c₁ k μL₁ μR₁)
    (h₂ : InQuasiDiagonalClass c₂ k μL₂ μR₂) : MutuallyLocalFull k μL₁ μL₂ μR₁ μR₂ := by
  rw [inQuasiDiagonalClass_def] at h₁ h₂
  rcases h₁ with ⟨-, -, hrg₁, -, hseed₁, hc₁⟩
  rcases h₂ with ⟨-, -, hrg₂, -, hseed₂, hc₂⟩
  rw [mutuallyLocalFull_iff_of_isQuasiDiagonalSeed k hseed₁ hseed₂
    ((satisfiesRightGaugeConsistency_def _).mp hrg₁).1
    ((satisfiesRightGaugeConsistency_def _).mp hrg₂).1]
  have hzeroL : (0 : Fin 2 → ℚ) ∈ (checkerboardLattice 2).dualCarrier := zero_mem _
  have hzeroR : (0 : Fin 5 → ℚ) ∈ (checkerboardLattice 5).dualCarrier := zero_mem _
  have hvL := checkerboardVector_mem_dualCarrier (n := 2)
  have hsL := checkerboardSpinor_mem_dualCarrier (n := 2)
  have hcL := checkerboardCospinor_mem_dualCarrier (n := 2)
  have hvR := checkerboardVector_mem_dualCarrier (n := 5)
  have hsR := checkerboardSpinor_mem_dualCarrier (n := 5)
  have hcR := checkerboardCospinor_mem_dualCarrier (n := 5)
  cases c₁ <;> cases c₂ <;> rcases hc₁ with ⟨hq₁, hlam₁, hlamR₁⟩ <;>
    rcases hc₂ with ⟨hq₂, hlam₂, hlamR₂⟩ <;>
    simp only [isD2Zero_def, isD2Vector_def, isD2Spinor_def, isD2Cospinor_def] at hlam₁ hlam₂ <;>
    simp only [isD5Zero_def, isD5Vector_def, isD5Spinor_def, isD5Cospinor_def] at hlamR₁ hlamR₂
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int hlam₁ hlam₂ hvL hvL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int (by simpa using hlamR₁) (by simpa using hlamR₂)
      hzeroR hzeroR
    rw [checkerboardLattice_form_checkerboardVector_self] at hz₂
    simp only [map_zero] at hz₅
    exact ⟨z₂ - z₅, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int hlam₁ (by simpa using hlam₂) hvL hzeroL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int (by simpa using hlamR₁) hlamR₂ hzeroR hvR
    simp only [map_zero, LinearMap.zero_apply] at hz₂ hz₅
    exact ⟨z₂ - z₅ - 1, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num; ring⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int hlam₁ hlam₂ hvL hcL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int (by simpa using hlamR₁) hlamR₂ hzeroR hcR
    rw [checkerboardLattice_form_checkerboardVector_checkerboardCospinor] at hz₂
    simp only [map_zero, LinearMap.zero_apply] at hz₅
    exact ⟨z₂ - z₅ - 1, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num; ring⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int hlam₁ hlam₂ hvL hsL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int (by simpa using hlamR₁) hlamR₂ hzeroR hsR
    rw [checkerboardLattice_form_checkerboardVector_checkerboardSpinor] at hz₂
    simp only [map_zero, LinearMap.zero_apply] at hz₅
    exact ⟨z₂ - z₅, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int (by simpa using hlam₁) hlam₂ hzeroL hvL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int hlamR₁ (by simpa using hlamR₂) hvR hzeroR
    simp only [map_zero, LinearMap.zero_apply] at hz₂ hz₅
    exact ⟨z₂ - z₅ - 1, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num; ring⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int (by simpa using hlam₁) (by simpa using hlam₂)
      hzeroL hzeroL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int hlamR₁ hlamR₂ hvR hvR
    simp only [map_zero] at hz₂
    rw [checkerboardLattice_form_checkerboardVector_self] at hz₅
    exact ⟨z₂ - z₅ - 2, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num; ring⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int (by simpa using hlam₁) hlam₂ hzeroL hcL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int hlamR₁ hlamR₂ hvR hcR
    simp only [map_zero, LinearMap.zero_apply] at hz₂
    rw [checkerboardLattice_form_checkerboardVector_checkerboardCospinor] at hz₅
    exact ⟨z₂ - z₅, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num; ring⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int (by simpa using hlam₁) hlam₂ hzeroL hsL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int hlamR₁ hlamR₂ hvR hsR
    simp only [map_zero, LinearMap.zero_apply] at hz₂
    rw [checkerboardLattice_form_checkerboardVector_checkerboardSpinor] at hz₅
    exact ⟨z₂ - z₅ - 1, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num; ring⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int hlam₁ hlam₂ hcL hvL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int hlamR₁ (by simpa using hlamR₂) hcR hzeroR
    rw [(checkerboardLattice 2).isSymm.eq,
      checkerboardLattice_form_checkerboardVector_checkerboardCospinor] at hz₂
    simp only [map_zero] at hz₅
    exact ⟨z₂ - z₅ - 1, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num; ring⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int hlam₁ (by simpa using hlam₂) hcL hzeroL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int hlamR₁ hlamR₂ hcR hvR
    simp only [map_zero] at hz₂
    rw [(checkerboardLattice 5).isSymm.eq,
      checkerboardLattice_form_checkerboardVector_checkerboardCospinor] at hz₅
    exact ⟨z₂ - z₅, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num; ring⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int hlam₁ hlam₂ hcL hcL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int hlamR₁ hlamR₂ hcR hcR
    rw [checkerboardLattice_form_checkerboardCospinor_self] at hz₂ hz₅
    exact ⟨z₂ - z₅ - 1, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num; ring⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int hlam₁ hlam₂ hcL hsL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int hlamR₁ hlamR₂ hcR hsR
    rw [(checkerboardLattice 2).isSymm.eq,
      checkerboardLattice_form_checkerboardSpinor_checkerboardCospinor] at hz₂
    rw [(checkerboardLattice 5).isSymm.eq,
      checkerboardLattice_form_checkerboardSpinor_checkerboardCospinor] at hz₅
    exact ⟨z₂ - z₅ - 1, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num; ring⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int hlam₁ hlam₂ hsL hvL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int hlamR₁ (by simpa using hlamR₂) hsR hzeroR
    rw [(checkerboardLattice 2).isSymm.eq,
      checkerboardLattice_form_checkerboardVector_checkerboardSpinor] at hz₂
    simp only [map_zero] at hz₅
    exact ⟨z₂ - z₅, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int hlam₁ (by simpa using hlam₂) hsL hzeroL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int hlamR₁ hlamR₂ hsR hvR
    simp only [map_zero] at hz₂
    rw [(checkerboardLattice 5).isSymm.eq,
      checkerboardLattice_form_checkerboardVector_checkerboardSpinor] at hz₅
    exact ⟨z₂ - z₅ - 1, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num; ring⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int hlam₁ hlam₂ hsL hcL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int hlamR₁ hlamR₂ hsR hcR
    rw [checkerboardLattice_form_checkerboardSpinor_checkerboardCospinor] at hz₂ hz₅
    exact ⟨z₂ - z₅ - 1, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num; ring⟩
  · obtain ⟨z₂, hz₂⟩ := sum_mul_sub_form_int hlam₁ hlam₂ hsL hsL
    obtain ⟨z₅, hz₅⟩ := sum_mul_sub_form_int hlamR₁ hlamR₂ hsR hsR
    rw [checkerboardLattice_form_checkerboardSpinor_self] at hz₂ hz₅
    exact ⟨z₂ - z₅ - 1, by rw [hq₁, hq₂, hz₂, hz₅]; push_cast; norm_num; ring⟩

/-- Non-vacuity witness: every repaired quasi-diagonal class is inhabited for every level tuple
`k : Fin 5 → ℕ`. -/
theorem exists_inQuasiDiagonalClass (c : QuasiDiagonalClass) (k : Fin 5 → ℕ) :
    ∃ (μL : LeftVec) (μR : RightVec), InQuasiDiagonalClass c k μL μR := by
  cases c
  · refine ⟨leftVectorVec k, 0, (inQuasiDiagonalClass_def _ _ _ _).mpr ?_⟩
    exact ⟨satisfiesLeftN1Consistency_leftVectorVec k, leftGSO_leftVectorVec k,
      (satisfiesRightGaugeConsistency_def _).mpr ⟨zero_mem _, zero_mem _⟩, rightGSO_zero k,
      (isQuasiDiagonalSeed_def _ _).mpr
        ⟨funext fun i ↦ leftVectorVec_qL k i, funext fun i ↦ leftVectorVec_sL k i⟩,
      leftVectorVec_q k, by rw [leftVectorVec_lam]; exact isD2Vector_checkerboardVector,
      isD5Zero_zero⟩
  · let s : Fin 5 → ℤ := fun i ↦ if i = 0 then -2 else 0
    refine ⟨⟨-1, 0, 0, s⟩, ⟨0, checkerboardVector 5, 0, s⟩,
      (inQuasiDiagonalClass_def _ _ _ _).mpr ?_⟩
    refine ⟨?_, ?_,
      (satisfiesRightGaugeConsistency_def _).mpr
        ⟨zero_mem _, checkerboardVector_mem_dualCarrier⟩,
      ?_, (isQuasiDiagonalSeed_def _ _).mpr ⟨rfl, rfl⟩,
      rfl, isD2Zero_zero, isD5Vector_checkerboardVector⟩
    · rw [satisfiesLeftN1Consistency_iff, LeftVec.mutuallyLocal_def, LeftVec.mutuallyLocal_def]
      refine ⟨⟨1, by simp⟩, ⟨1, by simp⟩, fun i ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ?_⟩
      fin_cases i <;> [exact ⟨0, by simp [s]⟩; exact ⟨1, by simp [s]⟩;
        exact ⟨1, by simp [s]⟩; exact ⟨1, by simp [s]⟩; exact ⟨1, by simp [s]⟩]
    · rw [leftGSO_def, LeftVec.mutuallyLocal_def, leftInner_beta0_eq, LeftVec.leftQ_def]
      exact ⟨0, by simp [s, Fin.sum_univ_five]⟩
    · rw [rightGSO_iff, RightVec.rightQ_def, (checkerboardLattice 5).isSymm.eq]
      dsimp only
      rw [checkerboardLattice_form_checkerboardVector, checkerboardSpinor_apply]
      exact ⟨1, by simp [s, Fin.sum_univ_five]; norm_num⟩
  · exact ⟨quinticCospinorLeft, quinticCospinorRight, quinticCospinor_inClass k⟩
  · refine ⟨⟨-(1 / 2), checkerboardSpinor 2, 0, fun _ ↦ 1⟩, quinticSpinorRight,
      (inQuasiDiagonalClass_def _ _ _ _).mpr ?_⟩
    refine ⟨?_, ?_,
      (satisfiesRightGaugeConsistency_def _).mpr
        ⟨zero_mem _, checkerboardSpinor_mem_dualCarrier⟩,
      ?_, (isQuasiDiagonalSeed_def _ _).mpr ⟨rfl, rfl⟩,
      rfl, isD2Spinor_checkerboardSpinor, isD5Spinor_checkerboardSpinor⟩
    · rw [satisfiesLeftN1Consistency_iff, LeftVec.mutuallyLocal_def, LeftVec.mutuallyLocal_def]
      refine ⟨⟨1, by simp [checkerboardSpinor_apply]; norm_num⟩,
        ⟨1, by simp [checkerboardSpinor_apply]; norm_num⟩,
        fun i ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨1, by simp; norm_num⟩⟩
    · rw [leftGSO_def, LeftVec.mutuallyLocal_def, leftInner_beta0_eq, LeftVec.leftQ_def]
      refine ⟨2, ?_⟩
      simp [checkerboardSpinor_apply]
      norm_num
    · rw [rightGSO_iff, RightVec.rightQ_def]
      dsimp only [quinticSpinorRight]
      rw [checkerboardLattice_form_checkerboardSpinor_self]
      refine ⟨0, ?_⟩
      simp
      norm_num

end QuasiDiagonalClasses

/-! ### 3. Spacetime Supersymmetry and Constraint Shift Invariance -/

section BetaShiftInvariance

/-- Unified `8`-tuple of left constraint vectors combining the SUSY anchor `β₀` (`j = 0`) and the
seven diagonal `N = 1` constraints `β₁, …, β₇` (`j = 1, …, 7`). -/
def betaAll (j : Fin 8) : LeftVec :=
  Fin.cases beta0 betaConstraint j

/-- Definitional expansion of `betaAll`. -/
theorem betaAll_def (j : Fin 8) : betaAll j = Fin.cases beta0 betaConstraint j := by rfl

/-- Evaluation of `betaAll` at `0` recovers `beta0`. -/
@[simp]
theorem betaAll_zero : betaAll 0 = beta0 := by rfl

/-- Evaluation of `betaAll` at `j.succ` recovers `betaConstraint j`. -/
@[simp]
theorem betaAll_succ (j : Fin 7) : betaAll j.succ = betaConstraint j := by rfl

private theorem leftInner_betaConstraint_betaConstraint (k : Fin 5 → ℕ) (i j : Fin 7) :
    LeftVec.MutuallyLocal k (betaConstraint i) (betaConstraint j) := by
  have h1 : SatisfiesLeftN1Consistency k beta1 :=
    (satisfiesLeftN1Consistency_iff k beta1).mpr
      ⟨(LeftVec.mutuallyLocal_def _ _ _).mpr ⟨0, by simp⟩,
       (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨-1, by simp⟩,
       fun _ ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨-1, by simp⟩⟩
  have h2 : SatisfiesLeftN1Consistency k beta2 :=
    (satisfiesLeftN1Consistency_iff k beta2).mpr
      ⟨(LeftVec.mutuallyLocal_def _ _ _).mpr ⟨-1, by simp⟩,
       (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨0, by simp⟩,
       fun _ ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨-1, by simp⟩⟩
  have hc : ∀ a : Fin 5, SatisfiesLeftN1Consistency k (betaCompact a) := fun a ↦
    (satisfiesLeftN1Consistency_iff k (betaCompact a)).mpr
      ⟨(LeftVec.mutuallyLocal_def _ _ _).mpr ⟨-1, by simp⟩,
       (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨-1, by simp⟩,
       fun b ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨if b = a then 0 else -1, by
         rw [leftInner_betaCompact]; split_ifs with h <;> simp [h]⟩⟩
  rcases j with ⟨n, hn⟩
  match n, hn with
  | 0, h0 =>
      rw [show (⟨0, h0⟩ : Fin 7) = 0 from rfl, betaConstraint_zero]
      exact (satisfiesLeftN1Consistency_def k _).mp h1 i
  | 1, h1' =>
      rw [show (⟨1, h1'⟩ : Fin 7) = 1 from rfl, betaConstraint_one]
      exact (satisfiesLeftN1Consistency_def k _).mp h2 i
  | a + 2, ha =>
      have hj : betaConstraint ⟨a + 2, ha⟩ = betaCompact ⟨a, by omega⟩ :=
        betaConstraint_add_two ⟨a, by omega⟩
      rw [hj]
      exact (satisfiesLeftN1Consistency_def k _).mp (hc ⟨a, by omega⟩) i

/-- At critical central charge, all eight shift vectors `β₀, …, β₇` are pairwise mutually
local. -/
theorem leftInner_betaAll_betaAll {k : Fin 5 → ℕ} (hk : IsCriticalModel k) (i j : Fin 8) :
    LeftVec.MutuallyLocal k (betaAll i) (betaAll j) := by
  refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · exact (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨1, leftInner_beta0_self_of_isCriticalModel hk⟩
    · exact LeftVec.mutuallyLocal_symm (mutuallyLocal_betaConstraint_beta0 k j')
  · exact mutuallyLocal_betaConstraint_beta0 k i'
  · exact leftInner_betaConstraint_betaConstraint k i' j'

/-- The `ℤ`-linear span of the eight shift vectors `β₀, …, β₇`. -/
def betaSpan : Submodule ℤ LeftVec :=
  Submodule.span ℤ (Set.range betaAll)

/-- Definitional expansion of `betaSpan`. -/
theorem betaSpan_def : betaSpan = Submodule.span ℤ (Set.range betaAll) := by rfl

/-- Every generator `betaAll j` lies in `betaSpan`. -/
theorem betaAll_mem_betaSpan (j : Fin 8) : betaAll j ∈ betaSpan :=
  Submodule.subset_span ⟨j, rfl⟩

/-- Any explicit `ℤ`-linear combination of `betaAll 0 .. betaAll 7` lies in `betaSpan`. -/
theorem sum_zsmul_betaAll_mem_betaSpan (c : Fin 8 → ℤ) :
    (∑ j : Fin 8, c j • betaAll j) ∈ betaSpan :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (betaAll_mem_betaSpan j)

/-- Characterization of `betaSpan` as `ℤ`-linear combinations of `betaAll 0 .. betaAll 7`. -/
theorem mem_betaSpan_iff (δ : LeftVec) :
    δ ∈ betaSpan ↔ ∃ c : Fin 8 → ℤ, δ = ∑ j : Fin 8, c j • betaAll j := by
  rw [betaSpan_def, Submodule.mem_span_range_iff_exists_fun]
  constructor <;> rintro ⟨c, rfl⟩ <;> exact ⟨c, rfl⟩

/-- Exact monodromy difference identity under shifting the left-moving vectors by `δ` and `δ'`. -/
theorem fullInner_sub_shift_eq (k : Fin 5 → ℕ) (μL μL' δ δ' : LeftVec) (μR μR' : RightVec) :
    fullInner k (μL - δ) (μL' - δ') μR μR' - fullInner k μL μL' μR μR' =
      LeftVec.leftInner k δ δ' - LeftVec.leftInner k δ' μL - LeftVec.leftInner k δ μL' := by
  rw [fullInner_def, fullInner_def, LeftVec.leftInner_sub_left, LeftVec.leftInner_sub_right,
    LeftVec.leftInner_sub_right, LeftVec.leftInner_symm k μL δ']
  ring

/-- Additive monodromy difference identity under shifting the left-moving vectors by `δ` and
`δ'`. -/
theorem fullInner_add_shift_eq (k : Fin 5 → ℕ) (μL μL' δ δ' : LeftVec) (μR μR' : RightVec) :
    fullInner k (μL + δ) (μL' + δ') μR μR' - fullInner k μL μL' μR μR' =
      LeftVec.leftInner k δ δ' + LeftVec.leftInner k δ' μL + LeftVec.leftInner k δ μL' := by
  rw [fullInner_def, fullInner_def, LeftVec.leftInner_add_left, LeftVec.leftInner_add_right,
    LeftVec.leftInner_add_right, LeftVec.leftInner_symm k μL δ']
  ring

/-- Every element of `betaSpan` satisfies diagonal `N = 1` consistency. -/
theorem satisfiesLeftN1Consistency_of_mem_betaSpan (k : Fin 5 → ℕ) {δ : LeftVec}
    (hδ : δ ∈ betaSpan) : SatisfiesLeftN1Consistency k δ := by
  induction hδ using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      induction j using Fin.cases with
      | zero =>
          rw [betaAll_zero]
          exact satisfiesLeftN1Consistency_beta0 k
      | succ i =>
          rw [satisfiesLeftN1Consistency_def]
          intro a
          rw [betaAll_succ]
          exact leftInner_betaConstraint_betaConstraint k a i
  | zero => exact satisfiesLeftN1Consistency_zero k
  | add _ _ _ _ ha hb => exact satisfiesLeftN1Consistency_add ha hb
  | smul z _ _ ha => exact satisfiesLeftN1Consistency_zsmul z ha

/-- At critical central charge, every element of `betaSpan` satisfies the left GSO projection. -/
theorem leftGSO_of_mem_betaSpan {k : Fin 5 → ℕ} (hk : IsCriticalModel k) {δ : LeftVec}
    (hδ : δ ∈ betaSpan) : LeftGSO k δ := by
  induction hδ using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      simpa [leftGSO_def, betaAll_zero] using leftInner_betaAll_betaAll hk 0 j
  | zero => exact leftGSO_zero k
  | add _ _ _ _ ha hb => exact leftGSO_add ha hb
  | smul z _ _ ha => exact leftGSO_zsmul z ha

/-- Every element of `betaSpan` is mutually local with any left vector satisfying `N = 1`
consistency and `LeftGSO`. -/
theorem mutuallyLocal_of_mem_betaSpan_left {k : Fin 5 → ℕ} {δ μ : LeftVec} (hδ : δ ∈ betaSpan)
    (hn1 : SatisfiesLeftN1Consistency k μ) (hgso : LeftGSO k μ) : LeftVec.MutuallyLocal k δ μ := by
  induction hδ using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      induction j using Fin.cases with
      | zero =>
          rw [betaAll_zero]
          exact (leftGSO_def k μ).mp hgso
      | succ i =>
          rw [betaAll_succ]
          exact (satisfiesLeftN1Consistency_def k μ).mp hn1 i
  | zero => exact (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨0, by simp⟩
  | add _ _ _ _ ha hb => exact LeftVec.mutuallyLocal_add_left ha hb
  | smul z _ _ ha => exact LeftVec.mutuallyLocal_zsmul_left z ha

/-- At critical central charge, any two elements of `betaSpan` are mutually local. -/
theorem mutuallyLocal_of_mem_betaSpan {k : Fin 5 → ℕ} (hk : IsCriticalModel k) {δ δ' : LeftVec}
    (hδ : δ ∈ betaSpan) (hδ' : δ' ∈ betaSpan) : LeftVec.MutuallyLocal k δ δ' :=
  mutuallyLocal_of_mem_betaSpan_left hδ (satisfiesLeftN1Consistency_of_mem_betaSpan k hδ')
    (leftGSO_of_mem_betaSpan hk hδ')

/-- Shifting by any element of `betaSpan` preserves diagonal `N = 1` consistency. -/
theorem satisfiesLeftN1Consistency_add_betaSpan (k : Fin 5 → ℕ) {μL δ : LeftVec}
    (hn1 : SatisfiesLeftN1Consistency k μL) (hδ : δ ∈ betaSpan) :
    SatisfiesLeftN1Consistency k (μL + δ) :=
  satisfiesLeftN1Consistency_add hn1 (satisfiesLeftN1Consistency_of_mem_betaSpan k hδ)

/-- Shifting by any element of `betaSpan` preserves `LeftGSO` at critical central charge. -/
theorem leftGSO_add_betaSpan {k : Fin 5 → ℕ} (hk : IsCriticalModel k) {μL δ : LeftVec}
    (hgso : LeftGSO k μL) (hδ : δ ∈ betaSpan) : LeftGSO k (μL + δ) :=
  leftGSO_add hgso (leftGSO_of_mem_betaSpan hk hδ)

/-- Shifting left-moving vectors by any `ℤ`-linear combinations of `β₀, …, β₇` preserves full
mutual locality when both left vectors satisfy `N = 1` consistency and `LeftGSO` at critical
central charge. -/
theorem mutuallyLocalFull_add_betaSpan {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    {μL₁ μL₂ δ₁ δ₂ : LeftVec} {μR₁ μR₂ : RightVec}
    (hn1₁ : SatisfiesLeftN1Consistency k μL₁) (hgso₁ : LeftGSO k μL₁)
    (hn1₂ : SatisfiesLeftN1Consistency k μL₂) (hgso₂ : LeftGSO k μL₂)
    (hloc : MutuallyLocalFull k μL₁ μL₂ μR₁ μR₂)
    (hδ₁ : δ₁ ∈ betaSpan) (hδ₂ : δ₂ ∈ betaSpan) :
    MutuallyLocalFull k (μL₁ + δ₁) (μL₂ + δ₂) μR₁ μR₂ := by
  obtain ⟨z0, hz0⟩ := (mutuallyLocalFull_def _ _ _ _ _).mp hloc
  obtain ⟨z₁₂, hz₁₂⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp
    (mutuallyLocal_of_mem_betaSpan hk hδ₁ hδ₂)
  obtain ⟨z₂₁, hz₂₁⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp
    (mutuallyLocal_of_mem_betaSpan_left hδ₂ hn1₁ hgso₁)
  obtain ⟨z₁₁, hz₁₁⟩ := (LeftVec.mutuallyLocal_def _ _ _).mp
    (mutuallyLocal_of_mem_betaSpan_left hδ₁ hn1₂ hgso₂)
  rw [mutuallyLocalFull_def]
  refine ⟨z0 + z₁₂ + z₂₁ + z₁₁, ?_⟩
  have hid := fullInner_add_shift_eq k μL₁ μL₂ δ₁ δ₂ μR₁ μR₂
  rw [hz0, hz₁₂, hz₂₁, hz₁₁] at hid
  push_cast
  linarith

/-- Subtracting any `ℤ`-linear combinations of `β₀, …, β₇` preserves full mutual locality under
`N = 1` consistency and `LeftGSO` at critical central charge. -/
theorem mutuallyLocalFull_sub_betaSpan {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    {μL₁ μL₂ δ₁ δ₂ : LeftVec} {μR₁ μR₂ : RightVec}
    (hn1₁ : SatisfiesLeftN1Consistency k μL₁) (hgso₁ : LeftGSO k μL₁)
    (hn1₂ : SatisfiesLeftN1Consistency k μL₂) (hgso₂ : LeftGSO k μL₂)
    (hloc : MutuallyLocalFull k μL₁ μL₂ μR₁ μR₂)
    (hδ₁ : δ₁ ∈ betaSpan) (hδ₂ : δ₂ ∈ betaSpan) :
    MutuallyLocalFull k (μL₁ - δ₁) (μL₂ - δ₂) μR₁ μR₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact mutuallyLocalFull_add_betaSpan hk hn1₁ hgso₁ hn1₂ hgso₂ hloc
    (Submodule.neg_mem _ hδ₁) (Submodule.neg_mem _ hδ₂)

end BetaShiftInvariance

/-! ### 4. Orbifold Admissible Groups and Twisted Mutual Locality -/

section OrbifoldLocality

/-- An admissible orbifold group `G ≤ ∏ i, ZMod (k_i + 2)` contains the canonical diagonal twist
`(1, 1, 1, 1, 1)` and consists exclusively of twists satisfying `IsAdmissibleTwist`. -/
def IsAdmissibleGroup (k : Fin 5 → ℕ)
    (G : AddSubgroup (∀ i : Fin 5, ZMod (k i + 2))) : Prop :=
  (fun i ↦ (1 : ZMod (k i + 2))) ∈ G ∧
    ∀ w : Fin 5 → ℤ, (fun i ↦ (w i : ZMod (k i + 2))) ∈ G → IsAdmissibleTwist k w

/-- Definitional expansion of `IsAdmissibleGroup`. -/
theorem isAdmissibleGroup_def (k : Fin 5 → ℕ)
    (G : AddSubgroup (∀ i : Fin 5, ZMod (k i + 2))) :
    IsAdmissibleGroup k G =
      ((fun i ↦ (1 : ZMod (k i + 2))) ∈ G ∧
        ∀ w : Fin 5 → ℤ, (fun i ↦ (w i : ZMod (k i + 2))) ∈ G → IsAdmissibleTwist k w) := by rfl

/-- Minimal admissible orbifold group generated by `(1, 1, 1, 1, 1)`. -/
def minAdmissibleGroup (k : Fin 5 → ℕ) : AddSubgroup (∀ i : Fin 5, ZMod (k i + 2)) :=
  AddSubgroup.zmultiples (fun i ↦ (1 : ZMod (k i + 2)))

/-- Definitional expansion of `minAdmissibleGroup`. -/
theorem minAdmissibleGroup_def (k : Fin 5 → ℕ) :
    minAdmissibleGroup k = AddSubgroup.zmultiples (fun i ↦ (1 : ZMod (k i + 2))) := by rfl

private def admissibleCoordHom (m : ℕ) [NeZero m] : ZMod m →+ AddCircle (1 : ℚ) :=
  ZMod.lift m ⟨(QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp
    { toFun := fun z ↦ (z : ℚ) / (m : ℚ)
      map_zero' := by simp
      map_add' := fun x y ↦ by push_cast; ring }, by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Int.cast_natCast]
    have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    rw [div_self hm]
    exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨1, one_smul _ _⟩⟩

private theorem admissibleCoordHom_intCast (m : ℕ) [NeZero m] (z : ℤ) :
    admissibleCoordHom m (z : ZMod m) = (((z : ℚ) / (m : ℚ)) : AddCircle (1 : ℚ)) := by
  rw [admissibleCoordHom, ZMod.lift_coe]
  rfl

/-- Homomorphism sending `w ∈ ∏ i, ZMod (k_i + 2)` to `∑_i w_i / (k_i + 2) mod ℤ` in
`AddCircle (1 : ℚ)`. -/
def admissibleTwistHom (k : Fin 5 → ℕ) :
    (∀ i : Fin 5, ZMod (k i + 2)) →+ AddCircle (1 : ℚ) where
  toFun g := ∑ i : Fin 5, admissibleCoordHom (k i + 2) (g i)
  map_zero' := by simp
  map_add' g₁ g₂ := by simp [Finset.sum_add_distrib]

/-- Evaluation of `admissibleTwistHom` on an integer-vector lift `w : Fin 5 → ℤ`. -/
theorem admissibleTwistHom_intCast (k : Fin 5 → ℕ) (w : Fin 5 → ℤ) :
    admissibleTwistHom k (fun i ↦ (w i : ZMod (k i + 2))) =
      ((∑ i : Fin 5, (w i : ℚ) / ((k i : ℚ) + 2) : ℚ) : AddCircle (1 : ℚ)) := by
  change ∑ i : Fin 5, admissibleCoordHom (k i + 2) (w i : ZMod (k i + 2)) = _
  have hterm : ∀ i : Fin 5,
      admissibleCoordHom (k i + 2) (w i : ZMod (k i + 2)) =
        (((w i : ℚ) / ((k i : ℚ) + 2)) : AddCircle (1 : ℚ)) := fun i ↦ by
    rw [admissibleCoordHom_intCast]
    push_cast
    rfl
  simp_rw [hterm]
  exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))
    (fun i ↦ (w i : ℚ) / ((k i : ℚ) + 2)) Finset.univ).symm

/-- Maximal admissible orbifold group, defined as the kernel of `admissibleTwistHom k`. -/
def maxAdmissibleGroup (k : Fin 5 → ℕ) : AddSubgroup (∀ i : Fin 5, ZMod (k i + 2)) :=
  (admissibleTwistHom k).ker

/-- Definitional expansion of `maxAdmissibleGroup`. -/
theorem maxAdmissibleGroup_def (k : Fin 5 → ℕ) :
    maxAdmissibleGroup k = (admissibleTwistHom k).ker := by rfl

/-- An integer-lifted twist lies in `maxAdmissibleGroup k` if and only if it satisfies
`IsAdmissibleTwist k w`. -/
theorem mem_maxAdmissibleGroup_iff (k : Fin 5 → ℕ) (w : Fin 5 → ℤ) :
    (fun i ↦ (w i : ZMod (k i + 2))) ∈ maxAdmissibleGroup k ↔ IsAdmissibleTwist k w := by
  rw [maxAdmissibleGroup_def, AddMonoidHom.mem_ker, admissibleTwistHom_intCast,
    AddCircle.coe_eq_zero_iff, isAdmissibleTwist_def]
  simp only [zsmul_eq_mul, mul_one]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩⟩

private theorem one_mem_maxAdmissibleGroup {k : Fin 5 → ℕ} (hk : IsCriticalModel k) :
    (fun i ↦ (1 : ZMod (k i + 2))) ∈ maxAdmissibleGroup k := by
  simpa using (mem_maxAdmissibleGroup_iff k (fun _ ↦ 1)).mpr
    (allOnes_isAdmissibleTwist_of_isCritical hk)

/-- At critical central charge, `minAdmissibleGroup k` is admissible. -/
theorem minAdmissibleGroup_isAdmissible {k : Fin 5 → ℕ} (hk : IsCriticalModel k) :
    IsAdmissibleGroup k (minAdmissibleGroup k) := by
  refine ⟨AddSubgroup.mem_zmultiples _, fun w hw ↦ ?_⟩
  have hle : minAdmissibleGroup k ≤ maxAdmissibleGroup k :=
    AddSubgroup.zmultiples_le.mpr (one_mem_maxAdmissibleGroup hk)
  exact (mem_maxAdmissibleGroup_iff k w).mp (hle hw)

/-- At critical central charge, `maxAdmissibleGroup k` is admissible. -/
theorem isAdmissibleGroup_maxAdmissibleGroup {k : Fin 5 → ℕ} (hk : IsCriticalModel k) :
    IsAdmissibleGroup k (maxAdmissibleGroup k) :=
  ⟨one_mem_maxAdmissibleGroup hk, fun w hw ↦ (mem_maxAdmissibleGroup_iff k w).mp hw⟩

/-- Every admissible group contains `minAdmissibleGroup k`. -/
theorem minAdmissibleGroup_le_of_isAdmissibleGroup {k : Fin 5 → ℕ}
    {G : AddSubgroup (∀ i : Fin 5, ZMod (k i + 2))} (hG : IsAdmissibleGroup k G) :
    minAdmissibleGroup k ≤ G :=
  AddSubgroup.zmultiples_le.mpr hG.1

/-- Every admissible group is contained in `maxAdmissibleGroup k`. -/
theorem le_maxAdmissibleGroup_of_isAdmissibleGroup {k : Fin 5 → ℕ}
    {G : AddSubgroup (∀ i : Fin 5, ZMod (k i + 2))} (hG : IsAdmissibleGroup k G) :
    G ≤ maxAdmissibleGroup k := by
  intro g hg
  let w : Fin 5 → ℤ := fun i ↦ ((g i).val : ℤ)
  have hlift : (fun i ↦ (w i : ZMod (k i + 2))) = g := funext fun i ↦ by
    simp [w]
  rw [← hlift] at hg ⊢
  exact (mem_maxAdmissibleGroup_iff k w).mpr (hG.2 w hg)

/-- Bracket bounds for any admissible orbifold group:
`minAdmissibleGroup k ≤ G ∧ G ≤ maxAdmissibleGroup k`. -/
theorem isAdmissibleGroup_bounds {k : Fin 5 → ℕ}
    {G : AddSubgroup (∀ i : Fin 5, ZMod (k i + 2))} (hG : IsAdmissibleGroup k G) :
    minAdmissibleGroup k ≤ G ∧ G ≤ maxAdmissibleGroup k :=
  ⟨minAdmissibleGroup_le_of_isAdmissibleGroup hG, le_maxAdmissibleGroup_of_isAdmissibleGroup hG⟩

/-- Left inner product of a twist shift with an arbitrary left vector. -/
@[simp]
theorem leftInner_twistLeftShift_left (k : Fin 5 → ℕ) (w : Fin 5 → ℤ) (μ : LeftVec) :
    LeftVec.leftInner k (twistLeftShift w) μ =
      ∑ i : Fin 5, (w i : ℚ) * (μ.qL i : ℚ) / ((k i : ℚ) + 2) := by
  rw [LeftVec.leftInner_def]
  simp only [twistLeftShift_q, twistLeftShift_lam, twistLeftShift_qL, twistLeftShift_sL,
    zero_mul, neg_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, Int.cast_zero,
    zero_div, sub_zero, zero_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Left inner product of an arbitrary left vector with a twist shift. -/
@[simp]
theorem leftInner_twistLeftShift_right (k : Fin 5 → ℕ) (μ : LeftVec) (w : Fin 5 → ℤ) :
    LeftVec.leftInner k μ (twistLeftShift w) =
      ∑ i : Fin 5, (w i : ℚ) * (μ.qL i : ℚ) / ((k i : ℚ) + 2) := by
  rw [LeftVec.leftInner_symm, leftInner_twistLeftShift_left]

/-- Left inner product of two twist shifts. -/
theorem leftInner_twistLeftShift_twistLeftShift (k : Fin 5 → ℕ) (w₁ w₂ : Fin 5 → ℤ) :
    LeftVec.leftInner k (twistLeftShift w₁) (twistLeftShift w₂) =
      -2 * ∑ i : Fin 5, (w₁ i : ℚ) * (w₂ i : ℚ) / ((k i : ℚ) + 2) := by
  rw [leftInner_twistLeftShift_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [twistLeftShift_qL, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  ring

/-- Exact monodromy phase identity under twisting the left-moving components by `w₁` and `w₂`. -/
theorem fullInner_add_twistLeftShift_eq (k : Fin 5 → ℕ) (μL₁ μL₂ : LeftVec)
    (μR₁ μR₂ : RightVec) (w₁ w₂ : Fin 5 → ℤ) :
    fullInner k (μL₁ + twistLeftShift w₁) (μL₂ + twistLeftShift w₂) μR₁ μR₂ =
      fullInner k μL₁ μL₂ μR₁ μR₂ +
        ∑ i : Fin 5, ((w₂ i : ℚ) * ((μL₁.qL i : ℚ) - (w₁ i : ℚ)) +
          (w₁ i : ℚ) * ((μL₂.qL i : ℚ) - (w₂ i : ℚ))) / ((k i : ℚ) + 2) := by
  have h := fullInner_add_shift_eq k μL₁ μL₂ (twistLeftShift w₁) (twistLeftShift w₂) μR₁ μR₂
  rw [leftInner_twistLeftShift_twistLeftShift, leftInner_twistLeftShift_left,
    leftInner_twistLeftShift_left] at h
  have hid :
      -2 * (∑ i : Fin 5, (w₁ i : ℚ) * (w₂ i : ℚ) / ((k i : ℚ) + 2)) +
        (∑ i : Fin 5, (w₂ i : ℚ) * (μL₁.qL i : ℚ) / ((k i : ℚ) + 2)) +
        (∑ i : Fin 5, (w₁ i : ℚ) * (μL₂.qL i : ℚ) / ((k i : ℚ) + 2)) =
      ∑ i : Fin 5, ((w₂ i : ℚ) * ((μL₁.qL i : ℚ) - (w₁ i : ℚ)) +
        (w₁ i : ℚ) * ((μL₂.qL i : ℚ) - (w₂ i : ℚ))) / ((k i : ℚ) + 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

/-- Orbifold mutual-locality constraint `(Loc)` with respect to generator set `S` for a `w`-twisted
sector with untwisted internal right charges `qR`. -/
def SatisfiesOrbifoldLocality (k : Fin 5 → ℕ) (S : Finset (Fin 5 → ℤ))
    (qR w : Fin 5 → ℤ) : Prop :=
  ∀ γ ∈ S, ∃ z : ℤ, ∑ i : Fin 5, (γ i : ℚ) * ((qR i : ℚ) - (w i : ℚ)) / ((k i : ℚ) + 2) = z

/-- Definitional expansion of `SatisfiesOrbifoldLocality`. -/
theorem satisfiesOrbifoldLocality_def (k : Fin 5 → ℕ) (S : Finset (Fin 5 → ℤ))
    (qR w : Fin 5 → ℤ) :
    SatisfiesOrbifoldLocality k S qR w =
      ∀ γ ∈ S,
        ∃ z : ℤ, ∑ i : Fin 5, (γ i : ℚ) * ((qR i : ℚ) - (w i : ℚ)) / ((k i : ℚ) + 2) = z := by rfl

/-- Reduction homomorphism `(Fin 5 → ℤ) →+ ∏ i, ZMod (k_i + 2)`. -/
def twistZModHom (k : Fin 5 → ℕ) : (Fin 5 → ℤ) →+ ∀ i : Fin 5, ZMod (k i + 2) where
  toFun w i := (w i : ZMod (k i + 2))
  map_zero' := by ext i; simp
  map_add' w₁ w₂ := by ext i; simp

/-- Evaluation of `twistZModHom`. -/
@[simp]
theorem twistZModHom_apply (k : Fin 5 → ℕ) (w : Fin 5 → ℤ) (i : Fin 5) :
    twistZModHom k w i = (w i : ZMod (k i + 2)) := by rfl

/-- Orbifold subgroup of `∏ i, ZMod (k_i + 2)` generated by a finite set `S` of twist vectors. -/
def orbifoldGroupOfGenerators (k : Fin 5 → ℕ) (S : Finset (Fin 5 → ℤ)) :
    AddSubgroup (∀ i : Fin 5, ZMod (k i + 2)) :=
  AddSubgroup.closure (twistZModHom k '' (S : Set (Fin 5 → ℤ)))

/-- Definitional expansion of `orbifoldGroupOfGenerators`. -/
theorem orbifoldGroupOfGenerators_def (k : Fin 5 → ℕ) (S : Finset (Fin 5 → ℤ)) :
    orbifoldGroupOfGenerators k S =
      AddSubgroup.closure (twistZModHom k '' (S : Set (Fin 5 → ℤ))) := by rfl

/-- Every element in the subgroup generated by admissible twists is itself an admissible twist. -/
theorem isAdmissibleTwist_of_mem_orbifoldGroupOfGenerators {k : Fin 5 → ℕ}
    {S : Finset (Fin 5 → ℤ)} (hadm : ∀ γ ∈ S, IsAdmissibleTwist k γ) {w : Fin 5 → ℤ}
    (hw : twistZModHom k w ∈ orbifoldGroupOfGenerators k S) : IsAdmissibleTwist k w := by
  have hle : orbifoldGroupOfGenerators k S ≤ maxAdmissibleGroup k := by
    rw [orbifoldGroupOfGenerators_def, AddSubgroup.closure_le]
    rintro _ ⟨γ, hγ, rfl⟩
    exact (mem_maxAdmissibleGroup_iff k γ).mpr (hadm γ hγ)
  exact (mem_maxAdmissibleGroup_iff k w).mp (hle hw)

/-- When the subgroup generated by `S` contains `(1, 1, 1, 1, 1)` and all generators in `S` are
admissible, `orbifoldGroupOfGenerators k S` is an admissible orbifold group. -/
theorem isAdmissibleGroup_orbifoldGroupOfGenerators {k : Fin 5 → ℕ} {S : Finset (Fin 5 → ℤ)}
    (h1 : (fun i ↦ (1 : ZMod (k i + 2))) ∈ orbifoldGroupOfGenerators k S)
    (hadm : ∀ γ ∈ S, IsAdmissibleTwist k γ) :
    IsAdmissibleGroup k (orbifoldGroupOfGenerators k S) :=
  ⟨h1, fun _ hw ↦ isAdmissibleTwist_of_mem_orbifoldGroupOfGenerators hadm hw⟩

private def ratScaleAddHom (c : ℚ) : ℤ →+ ℚ where
  toFun z := (z : ℚ) * c
  map_zero' := by simp
  map_add' x y := by push_cast; ring

private def orbifoldLocCoordHom (m : ℕ) [NeZero m] (a : ℤ) : ZMod m →+ AddCircle (1 : ℚ) :=
  ZMod.lift m ⟨(QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp
    (ratScaleAddHom ((a : ℚ) / (m : ℚ))), by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, ratScaleAddHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Int.cast_natCast]
    have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hdiv : (m : ℚ) * ((a : ℚ) / (m : ℚ)) = (a : ℚ) := by field_simp [hm]
    rw [hdiv]
    exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨a, by simp⟩⟩

private def orbifoldLocHom (k : Fin 5 → ℕ) (a : Fin 5 → ℤ) :
    (∀ i : Fin 5, ZMod (k i + 2)) →+ AddCircle (1 : ℚ) where
  toFun g := ∑ i : Fin 5, orbifoldLocCoordHom (k i + 2) (a i) (g i)
  map_zero' := by simp
  map_add' g₁ g₂ := by simp [Finset.sum_add_distrib]

private theorem orbifoldLocHom_twistZModHom (k : Fin 5 → ℕ) (a w : Fin 5 → ℤ) :
    orbifoldLocHom k a (twistZModHom k w) =
      ((∑ i : Fin 5, (w i : ℚ) * (a i : ℚ) / ((k i : ℚ) + 2) : ℚ) : AddCircle (1 : ℚ)) := by
  change ∑ i : Fin 5, orbifoldLocCoordHom (k i + 2) (a i) (w i : ZMod (k i + 2)) = _
  have hterm : ∀ i : Fin 5,
      orbifoldLocCoordHom (k i + 2) (a i) (w i : ZMod (k i + 2)) =
        (((w i : ℚ) * (a i : ℚ) / ((k i : ℚ) + 2)) : AddCircle (1 : ℚ)) := fun i ↦ by
    rw [orbifoldLocCoordHom, ZMod.lift_coe]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, ratScaleAddHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    push_cast
    rw [mul_div_assoc']
    rfl
  simp_rw [hterm]
  exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))
    (fun i ↦ (w i : ℚ) * (a i : ℚ) / ((k i : ℚ) + 2)) Finset.univ).symm

private theorem orbifold_cross_int_of_loc {k : Fin 5 → ℕ} {S : Finset (Fin 5 → ℤ)}
    {qR w₁ w₂ : Fin 5 → ℤ} (hloc : SatisfiesOrbifoldLocality k S qR w₁)
    (hw₂ : twistZModHom k w₂ ∈ orbifoldGroupOfGenerators k S) :
    ∃ z : ℤ, ∑ i : Fin 5, (w₂ i : ℚ) * ((qR i : ℚ) - (w₁ i : ℚ)) / ((k i : ℚ) + 2) = z := by
  have hker : orbifoldGroupOfGenerators k S ≤ (orbifoldLocHom k (qR - w₁)).ker := by
    rw [orbifoldGroupOfGenerators_def, AddSubgroup.closure_le]
    rintro _ ⟨γ, hγ, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, orbifoldLocHom_twistZModHom,
      AddCircle.coe_eq_zero_iff]
    obtain ⟨z, hz⟩ := hloc γ hγ
    refine ⟨z, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Pi.sub_apply, Int.cast_sub]
    exact hz.symm
  have hmem := hker hw₂
  rw [AddMonoidHom.mem_ker, orbifoldLocHom_twistZModHom, AddCircle.coe_eq_zero_iff] at hmem
  obtain ⟨z, hz⟩ := hmem
  refine ⟨z, ?_⟩
  simp only [zsmul_eq_mul, mul_one, Pi.sub_apply, Int.cast_sub] at hz
  exact hz.symm

/-- Twisting two mutually local quasi-diagonal seed vertices by elements `w₁, w₂` generated by `S`
and obeying `(Loc)` produces a mutually local full vertex pair. -/
theorem mutuallyLocalFull_twistLeftShift_of_loc (k : Fin 5 → ℕ) (S : Finset (Fin 5 → ℤ))
    {μL₁ μL₂ : LeftVec} {μR₁ μR₂ : RightVec} {w₁ w₂ : Fin 5 → ℤ}
    (hloc : MutuallyLocalFull k μL₁ μL₂ μR₁ μR₂)
    (hseed₁ : IsQuasiDiagonalSeed μL₁ μR₁) (hseed₂ : IsQuasiDiagonalSeed μL₂ μR₂)
    (hloc₁ : SatisfiesOrbifoldLocality k S μR₁.qR w₁)
    (hloc₂ : SatisfiesOrbifoldLocality k S μR₂.qR w₂)
    (hw₁ : twistZModHom k w₁ ∈ orbifoldGroupOfGenerators k S)
    (hw₂ : twistZModHom k w₂ ∈ orbifoldGroupOfGenerators k S) :
    MutuallyLocalFull k (μL₁ + twistLeftShift w₁) (μL₂ + twistLeftShift w₂) μR₁ μR₂ := by
  obtain ⟨z0, hz0⟩ := (mutuallyLocalFull_def _ _ _ _ _).mp hloc
  obtain ⟨z₁, hz₁⟩ := orbifold_cross_int_of_loc hloc₁ hw₂
  obtain ⟨z₂, hz₂⟩ := orbifold_cross_int_of_loc hloc₂ hw₁
  rw [mutuallyLocalFull_def, fullInner_add_twistLeftShift_eq, hz0, hseed₁.1, hseed₂.1]
  have hsplit :
      ∑ i : Fin 5, ((w₂ i : ℚ) * ((μR₁.qR i : ℚ) - (w₁ i : ℚ)) +
        (w₁ i : ℚ) * ((μR₂.qR i : ℚ) - (w₂ i : ℚ))) / ((k i : ℚ) + 2) =
      (∑ i : Fin 5, (w₂ i : ℚ) * ((μR₁.qR i : ℚ) - (w₁ i : ℚ)) / ((k i : ℚ) + 2)) +
        ∑ i : Fin 5, (w₁ i : ℚ) * ((μR₂.qR i : ℚ) - (w₂ i : ℚ)) / ((k i : ℚ) + 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, hz₁, hz₂]
  exact ⟨z0 + z₁ + z₂, by push_cast; ring⟩

/-- Twisting by a subgroup generated by admissible twists and shifting by `betaSpan` preserves
diagonal `N = 1` consistency. -/
theorem satisfiesLeftN1Consistency_twistLeftShift_add_betaSpan (k : Fin 5 → ℕ)
    {μL δ : LeftVec} {w : Fin 5 → ℤ} (hn1 : SatisfiesLeftN1Consistency k μL)
    (hδ : δ ∈ betaSpan) : SatisfiesLeftN1Consistency k (μL + twistLeftShift w + δ) :=
  satisfiesLeftN1Consistency_add_betaSpan k
    (satisfiesLeftN1Consistency_add hn1 (satisfiesLeftN1Consistency_twistLeftShift k w)) hδ

/-- At critical central charge, twisting by a subgroup generated by admissible twists and shifting
by `betaSpan` preserves `LeftGSO`. -/
theorem leftGSO_twistLeftShift_add_betaSpan {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    {S : Finset (Fin 5 → ℤ)} (hadm : ∀ γ ∈ S, IsAdmissibleTwist k γ)
    {μL δ : LeftVec} {w : Fin 5 → ℤ} (hgso : LeftGSO k μL)
    (hw : twistZModHom k w ∈ orbifoldGroupOfGenerators k S) (hδ : δ ∈ betaSpan) :
    LeftGSO k (μL + twistLeftShift w + δ) :=
  leftGSO_add_betaSpan hk
    (leftGSO_add_twistLeftShift hgso (isAdmissibleTwist_of_mem_orbifoldGroupOfGenerators hadm hw))
    hδ

/-- Further shifting any `(Loc)`-satisfying orbifold-twisted pair by `ℤ`-linear combinations of
`β₀, …, β₇` preserves full mutual locality at critical central charge. -/
theorem mutuallyLocalFull_twistLeftShift_add_betaSpan_of_loc {k : Fin 5 → ℕ}
    (hk : IsCriticalModel k) (S : Finset (Fin 5 → ℤ)) (hadm : ∀ γ ∈ S, IsAdmissibleTwist k γ)
    {μL₁ μL₂ δ₁ δ₂ : LeftVec} {μR₁ μR₂ : RightVec} {w₁ w₂ : Fin 5 → ℤ}
    (hn1₁ : SatisfiesLeftN1Consistency k μL₁) (hgso₁ : LeftGSO k μL₁)
    (hn1₂ : SatisfiesLeftN1Consistency k μL₂) (hgso₂ : LeftGSO k μL₂)
    (hloc : MutuallyLocalFull k μL₁ μL₂ μR₁ μR₂)
    (hseed₁ : IsQuasiDiagonalSeed μL₁ μR₁) (hseed₂ : IsQuasiDiagonalSeed μL₂ μR₂)
    (hloc₁ : SatisfiesOrbifoldLocality k S μR₁.qR w₁)
    (hloc₂ : SatisfiesOrbifoldLocality k S μR₂.qR w₂)
    (hw₁ : twistZModHom k w₁ ∈ orbifoldGroupOfGenerators k S)
    (hw₂ : twistZModHom k w₂ ∈ orbifoldGroupOfGenerators k S)
    (hδ₁ : δ₁ ∈ betaSpan) (hδ₂ : δ₂ ∈ betaSpan) :
    MutuallyLocalFull k (μL₁ + twistLeftShift w₁ + δ₁) (μL₂ + twistLeftShift w₂ + δ₂) μR₁ μR₂ :=
  mutuallyLocalFull_add_betaSpan hk
    (satisfiesLeftN1Consistency_add hn1₁ (satisfiesLeftN1Consistency_twistLeftShift k w₁))
    (leftGSO_add_twistLeftShift hgso₁ (isAdmissibleTwist_of_mem_orbifoldGroupOfGenerators hadm hw₁))
    (satisfiesLeftN1Consistency_add hn1₂ (satisfiesLeftN1Consistency_twistLeftShift k w₂))
    (leftGSO_add_twistLeftShift hgso₂ (isAdmissibleTwist_of_mem_orbifoldGroupOfGenerators hadm hw₂))
    (mutuallyLocalFull_twistLeftShift_of_loc k S hloc hseed₁ hseed₂ hloc₁ hloc₂ hw₁ hw₂)
    hδ₁ hδ₂

end OrbifoldLocality

end Papers.arxiv_2406_15144
