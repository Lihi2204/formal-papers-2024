module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siki Wang, Helen Wong, "Fast Algorithm for
   Multiplication on the Skein Algebra of One-hole Torus", arXiv:2405.20159v1,
   https://arxiv.org/abs/2405.20159, DOI: https://doi.org/10.1080/10586458.2025.2483946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20159.Defs

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Discrepancy Formulas for $q \in \{1, p \pm 1, -1, 2\}$ (Sections 4.1--4.2)

This module formalizes the quantum integer API, Proposition 4.1, Equations (2)--(4), the closed
formula for $D\binom{p\ 0}{0\ 2}$, and Proposition 4.2 of Siki Wang and Helen Wong,
*Fast Algorithm for Multiplication on the Skein Algebra of One-hole Torus* (`arXiv:2405.20159v1`),
inside `namespace Papers.arxiv_2405_20159`. Proposition 4.3, Example 2.6, and Remark 4.4
($S$-Chebyshev counterexample) live in `ClosedFormulasExtra`.

## Main declarations

* `Papers.arxiv_2405_20159.qInt`, `Papers.arxiv_2405_20159.qInt_zero`,
  `Papers.arxiv_2405_20159.qInt_one`, `Papers.arxiv_2405_20159.qInt_two`,
  `Papers.arxiv_2405_20159.qInt_succ`, `Papers.arxiv_2405_20159.qInt_mul_diff`,
  `Papers.arxiv_2405_20159.qInt_two_mul`, `Papers.arxiv_2405_20159.qInt_add_shift`,
  `Papers.arxiv_2405_20159.map_qInt`:
  the quantum integer $[k]_{A^4} = \sum_{j=0}^{k-1} A^{4j - 2(k-1)}$ and its algebraic API.
* `Papers.arxiv_2405_20159.discrepancy_p_1_0_1`,
  `Papers.arxiv_2405_20159.discrepancy_p_p_add_1_0_1`,
  `Papers.arxiv_2405_20159.discrepancy_p_p_sub_1_0_1`,
  `Papers.arxiv_2405_20159.discrepancy_p_neg_1_0_1`,
  `Papers.arxiv_2405_20159.discrepancy_p_0_0_2`:
  Proposition 4.1, Equations (2)--(4), and the closed formula for $D\binom{p\ 0}{0\ 2}$.
* `Papers.arxiv_2405_20159.discrepancy_1_0_k_2`,
  `Papers.arxiv_2405_20159.discrepancy_1_0_k_2_mul_y`,
  `Papers.arxiv_2405_20159.discrepancy_1_0_p_3`,
  `Papers.arxiv_2405_20159.discrepancy_2_2_0_1`,
  `Papers.arxiv_2405_20159.discrepancy_3_2_0_1`,
  `Papers.arxiv_2405_20159.discrepancy_p_2_0_1`:
  Proposition 4.2 and its mod-2 / mod-3 helper identities.
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Polynomial Matrix
open scoped MatrixGroups

variable {R : Type*} [CommRing R]

/-! ### Quantum Integers $[k]_{A^4}$ -/

/-- The quantum integer $[k]_{A^4} = \sum_{j=0}^{k-1} A^{4j - 2(k-1)}$ in any commutative ring $R$
with unit $A \in R^\times$ (L288, L467), satisfying $(A^2 - A^{-2}) [k]_{A^4} = A^{2k} - A^{-2k}$
for all $k \ge 0$ (`qInt_mul_diff`). -/
def qInt (A : Rˣ) (k : ℕ) : R :=
  ∑ j ∈ Finset.range k, (A ^ (4 * (j : ℤ) - 2 * ((k : ℤ) - 1)) : Rˣ).val

theorem qInt_def (A : Rˣ) (k : ℕ) :
    qInt A k = ∑ j ∈ Finset.range k, (A ^ (4 * (j : ℤ) - 2 * ((k : ℤ) - 1)) : Rˣ).val := by
  rw [qInt]

@[simp]
theorem qInt_zero (A : Rˣ) : qInt A 0 = 0 := by
  simp [qInt_def]

@[simp]
theorem qInt_one (A : Rˣ) : qInt A 1 = 1 := by
  simp [qInt_def]

theorem qInt_two (A : Rˣ) :
    qInt A 2 = (A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val := by
  rw [qInt_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  exact add_comm _ _

private lemma unit_zpow_mul_val (A : Rˣ) (a b : ℤ) :
    (A ^ a : Rˣ).val * (A ^ b : Rˣ).val = (A ^ (a + b) : Rˣ).val := by
  rw [← Units.val_mul, ← zpow_add]

/-- Recursive step $[k + 1]_{A^4} = A^{-2} [k]_{A^4} + A^{2k}$. -/
theorem qInt_succ (A : Rˣ) (k : ℕ) :
    qInt A (k + 1) = (A ^ (-2 : ℤ) : Rˣ).val * qInt A k + (A ^ (2 * (k : ℤ)) : Rˣ).val := by
  rw [qInt_def, Finset.sum_range_succ, qInt_def, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [unit_zpow_mul_val]
    congr 2
    push_cast
    ring
  · congr 2
    push_cast
    ring

/-- Opposite recursive step $[k + 1]_{A^4} = A^2 [k]_{A^4} + A^{-2k}$. -/
theorem qInt_succ_pos (A : Rˣ) (k : ℕ) :
    qInt A (k + 1) = (A ^ (2 : ℤ) : Rˣ).val * qInt A k + (A ^ (-(2 * (k : ℤ))) : Rˣ).val := by
  rw [qInt_def, Finset.sum_range_succ', qInt_def, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [unit_zpow_mul_val]
    congr 2
    push_cast
    ring
  · congr 2
    push_cast
    ring

/-- Shifted step $A^{-2} [k + 1]_{A^4} + A^{2k + 2} = [k + 2]_{A^4}$. -/
theorem qInt_add_shift (A : Rˣ) (k : ℕ) :
    (A ^ (-2 : ℤ) : Rˣ).val * qInt A (k + 1) + (A ^ (2 * ((k : ℤ) + 1)) : Rˣ).val =
      qInt A (k + 2) := by
  rw [qInt_succ A (k + 1)]
  push_cast
  rfl

/-- Two-step shift $[k + 2]_{A^4} = [k]_{A^4} + A^{2k + 2} + A^{-(2k + 2)}$ (used in Proposition
`\label{p=2q}`). -/
theorem qInt_add_two_eq (A : Rˣ) (k : ℕ) :
    qInt A (k + 2) =
      qInt A k + (A ^ (2 * ((k : ℤ) + 1)) : Rˣ).val +
        (A ^ (-(2 * ((k : ℤ) + 1))) : Rˣ).val := by
  rw [qInt_succ A (k + 1), qInt_succ_pos A k, mul_add, ← mul_assoc, unit_zpow_mul_val,
    unit_zpow_mul_val]
  have e0 : (-2 : ℤ) + 2 = 0 := by ring
  have e1 : (-2 : ℤ) + -(2 * (k : ℤ)) = -(2 * ((k : ℤ) + 1)) := by ring
  have e2 : 2 * ((k + 1 : ℕ) : ℤ) = 2 * ((k : ℤ) + 1) := by push_cast; ring
  rw [e0, zpow_zero, Units.val_one, one_mul, e1, e2]
  ring

/-- Three-term Chebyshev recurrence $(A^2 + A^{-2}) [k + 1]_{A^4} - [k]_{A^4} = [k + 2]_{A^4}$. -/
theorem qInt_recurrence (A : Rˣ) (k : ℕ) :
    qInt A (k + 2) =
      ((A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) * qInt A (k + 1) - qInt A k := by
  have hl : qInt A (k + 2) =
      (A ^ (-2 : ℤ) : Rˣ).val * qInt A (k + 1) + (A ^ (2 * ((k + 1 : ℕ) : ℤ)) : Rˣ).val :=
    qInt_succ A (k + 1)
  have hr : (A ^ (2 : ℤ) : Rˣ).val * qInt A (k + 1) =
      qInt A k + (A ^ (2 * ((k + 1 : ℕ) : ℤ)) : Rˣ).val := by
    rw [qInt_succ A k, mul_add, ← mul_assoc, unit_zpow_mul_val, unit_zpow_mul_val]
    have e0 : (2 : ℤ) + -2 = 0 := by ring
    have e1 : (2 : ℤ) + 2 * (k : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e0, zpow_zero, Units.val_one, one_mul, e1]
  rw [hl, add_mul, hr]
  ring

/-- Clearing-denominators identity $(A^2 - A^{-2}) [k]_{A^4} = A^{2k} - A^{-2k}$. -/
theorem qInt_mul_diff (A : Rˣ) (k : ℕ) :
    ((A ^ (2 : ℤ) : Rˣ).val - (A ^ (-2 : ℤ) : Rˣ).val) * qInt A k =
      (A ^ (2 * (k : ℤ)) : Rˣ).val - (A ^ (-(2 * (k : ℤ))) : Rˣ).val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qInt_succ, mul_add, ← mul_assoc,
      mul_comm ((A ^ (2 : ℤ) : Rˣ).val - (A ^ (-2 : ℤ) : Rˣ).val), mul_assoc, ih, mul_sub,
      sub_mul, unit_zpow_mul_val, unit_zpow_mul_val, unit_zpow_mul_val]
    have e1 : (-2 : ℤ) + -(2 * (k : ℤ)) = -(2 * ((k + 1 : ℕ) : ℤ)) := by push_cast; ring
    have e2 : (2 : ℤ) + 2 * (k : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2]
    ring

/-- Duplication identity $[2k]_{A^4} = (A^{2k} + A^{-2k}) [k]_{A^4}$. -/
theorem qInt_two_mul (A : Rˣ) (k : ℕ) :
    qInt A (2 * k) =
      ((A ^ (2 * (k : ℤ)) : Rˣ).val + (A ^ (-(2 * (k : ℤ))) : Rˣ).val) * qInt A k := by
  rw [show 2 * k = k + k by omega, qInt_def, Finset.sum_range_add, add_mul, qInt_def,
    Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [unit_zpow_mul_val]
    congr 2; push_cast; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [unit_zpow_mul_val]
    congr 2; push_cast; ring

/-- Functoriality of `qInt` under any ring homomorphism sending `A ↦ B`. -/
theorem map_qInt_unit {S : Type*} [CommRing S] (φ : R →+* S) (A : Rˣ) (B : Sˣ)
    (hφ : φ A.val = B.val) (k : ℕ) :
    φ (qInt A k) = qInt B k := by
  have hunit : Units.map φ.toMonoidHom A = B := Units.ext hφ
  rw [qInt_def, map_sum, qInt_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hz := congr_arg Units.val (MonoidHom.map_zpow (Units.map φ.toMonoidHom) A
    (4 * (j : ℤ) - 2 * ((k : ℤ) - 1)))
  rw [hunit] at hz
  exact hz

/-- Invariance of `[k]_{A^4}` under any ring homomorphism sending `A ↦ A⁻¹`. -/
theorem map_qInt (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) (k : ℕ) :
    σ (qInt A k) = qInt A k := by
  conv_lhs => rw [qInt_def]
  conv_rhs => rw [qInt_def]
  rw [map_sum]
  have hsym : ∑ x ∈ Finset.range k,
      σ (A ^ (4 * (x : ℤ) - 2 * ((k : ℤ) - 1)) : Rˣ).val =
      ∑ x ∈ Finset.range k,
        (A ^ (-(4 * (x : ℤ) - 2 * ((k : ℤ) - 1))) : Rˣ).val :=
    Finset.sum_congr rfl fun j _ ↦ map_zpow_of_map_unit hσA _
  rw [hsym, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hsub : ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - (j : ℤ) := by omega
  congr 2
  rw [hsub]
  ring

/-! ### Base-Change Functoriality Along Scalar Homomorphisms -/

private noncomputable def mapSkein {S : Type*} [CommRing S] (φ : R →+* S) (A : Rˣ) (B : Sˣ)
    (hφ : φ A.val = B.val) : PuncturedTorusSkein R A →+* PuncturedTorusSkein S B :=
  liftSemilinear φ A B hφ (x B) (y B) (z B)
    (qCommutator_x_y B) (qCommutator_z_x B) (qCommutator_y_z B)

private lemma mapSkein_smul {S : Type*} [CommRing S] (φ : R →+* S) (A : Rˣ) (B : Sˣ)
    (hφ : φ A.val = B.val) (r : R) (u : PuncturedTorusSkein R A) :
    mapSkein φ A B hφ (r • u) = φ r • mapSkein φ A B hφ u := by
  simp [mapSkein]

private lemma mapSkein_zpow {S : Type*} [CommRing S] (φ : R →+* S) (A : Rˣ) (B : Sˣ)
    (hφ : φ A.val = B.val) (n : ℤ) :
    φ (A ^ n : Rˣ).val = (B ^ n : Sˣ).val := by
  have hunit : Units.map φ.toMonoidHom A = B := Units.ext hφ
  have hz := congr_arg Units.val (MonoidHom.map_zpow (Units.map φ.toMonoidHom) A n)
  rwa [hunit] at hz

private lemma mapSkein_inv {S : Type*} [CommRing S] (φ : R →+* S) (A : Rˣ) (B : Sˣ)
    (hφ : φ A.val = B.val) :
    φ (↑A⁻¹ : R) = (↑B⁻¹ : S) := by
  simpa using mapSkein_zpow φ A B hφ (-1)

private lemma mapSkein_eta {S : Type*} [CommRing S] (φ : R →+* S) (A : Rˣ) (B : Sˣ)
    (hφ : φ A.val = B.val) :
    mapSkein φ A B hφ (eta A) = eta B := by
  have hinv : φ (↑A⁻¹ : R) = (↑B⁻¹ : S) := mapSkein_inv φ A B hφ
  have h2 : φ 2 = 2 := map_ofNat φ 2
  rw [eta_eq_sub_w, eta_eq_sub_w, w_def, w_def, casimirExpr_def, casimirExpr_def]
  simp [mapSkein, hφ, hinv, h2]

private lemma mapSkein_sl2Act {S : Type*} [CommRing S] (φ : R →+* S) (A : Rˣ) (B : Sˣ)
    (hφ : φ A.val = B.val) (γ : SL(2, ℤ)) (u : PuncturedTorusSkein R A) :
    mapSkein φ A B hφ (sl2Act A γ u) = sl2Act B γ (mapSkein φ A B hφ u) := by
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [_root_.SpecialLinearGroup.SL2Z_generators]; trivial
  induction hγ using Subgroup.closure_induction generalizing u with
  | one => simp
  | mem g hg =>
    have heq : (mapSkein φ A B hφ).comp (sl2Act A g).toRingHom =
        (sl2Act B g).toRingHom.comp (mapSkein φ A B hφ) := by
      refine ringHom_ext φ
        (fun r a ↦ by
          change mapSkein φ A B hφ (sl2Act A g (r • a)) =
            φ r • mapSkein φ A B hφ (sl2Act A g a)
          rw [map_smul, mapSkein_smul])
        (fun r a ↦ by
          change sl2Act B g (mapSkein φ A B hφ (r • a)) =
            φ r • sl2Act B g (mapSkein φ A B hφ a)
          rw [mapSkein_smul, map_smul]) ?_ ?_ ?_
      · rcases hg with rfl | rfl <;> simp [mapSkein, sl2Act_T]
      · rcases hg with rfl | rfl <;> simp [mapSkein, sl2Act_T]
      · rcases hg with rfl | rfl
        · simp [mapSkein, zAlt_eq, hφ]
        · simp [mapSkein, sl2Act_T, zAlt_eq, hφ]
    exact DFunLike.congr_fun heq u
  | mul g₁ g₂ _ _ hg₁ hg₂ =>
    rw [map_mul, AlgEquiv.mul_apply, hg₁, hg₂, map_mul, AlgEquiv.mul_apply]
  | inv g _ hg =>
    have hinv := hg (sl2Act A g⁻¹ u)
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at hinv
    apply_fun (sl2Act B g⁻¹) at hinv
    rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply] at hinv
    exact hinv.symm

private lemma mapSkein_torusCurve {S : Type*} [CommRing S] (φ : R →+* S) (A : Rˣ) (B : Sˣ)
    (hφ : φ A.val = B.val) (p q : ℤ) :
    mapSkein φ A B hφ (torusCurve A p q) = torusCurve B p q := by
  by_cases h0 : p = 0 ∧ q = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp [mapSkein, two_smul]
  · have haeval : ∀ P : Polynomial R, ∀ b : PuncturedTorusSkein R A,
        mapSkein φ A B hφ (Polynomial.aeval b P) =
          Polynomial.aeval (mapSkein φ A B hφ b) (Polynomial.map φ P) := by
      intro P b
      induction P using Polynomial.induction_on' with
      | add f₁ f₂ hf₁ hf₂ => simp only [map_add, Polynomial.map_add, hf₁, hf₂]
      | monomial n c =>
        simp only [Polynomial.aeval_monomial, Polynomial.map_monomial,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mapSkein_smul, map_pow]
    set g : ℕ := Int.gcd p q
    set p₀ : ℤ := p / (g : ℤ)
    set q₀ : ℤ := q / (g : ℤ)
    have hcop : Int.gcd p₀ q₀ = 1 :=
      Int.gcd_ediv_gcd_ediv_gcd (Nat.pos_of_ne_zero (mt Int.gcd_eq_zero_iff.mp h0))
    set γ₀ : SL(2, ℤ) := TorusSkein.coprimeSL2 p₀ q₀ hcop
    have hp : (g : ℤ) * p₀ = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
    have hq : (g : ℤ) * q₀ = q := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
    have hcol : ((γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = p₀ ∧
        ((γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = q₀ := ⟨rfl, rfl⟩
    have htcA := torusCurve_eq_of_coprime_sl2 (R := R) (A := A) (p := p₀) (q := q₀) (d := (g : ℤ))
      (γ := γ₀) (Or.inl hcol)
    have htcB := torusCurve_eq_of_coprime_sl2 (R := S) (A := B) (p := p₀) (q := q₀) (d := (g : ℤ))
      (γ := γ₀) (Or.inl hcol)
    rw [hp, hq] at htcA htcB
    rw [htcA, htcB, haeval, Polynomial.Chebyshev.map_C φ (g : ℤ), mapSkein_sl2Act]
    simp [mapSkein]

private lemma mapSkein_torusCurvePrime {S : Type*} [CommRing S] (φ : R →+* S) (A : Rˣ) (B : Sˣ)
    (hφ : φ A.val = B.val) (p q : ℤ) :
    mapSkein φ A B hφ (torusCurvePrime A p q) = torusCurvePrime B p q := by
  by_cases h0 : p = 0 ∧ q = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · rw [torusCurvePrime_of_ne (by tauto), torusCurvePrime_of_ne (by tauto), mapSkein_torusCurve]

private lemma mapSkein_discrepancy {S : Type*} [CommRing S] (φ : R →+* S) (A : Rˣ) (B : Sˣ)
    (hφ : φ A.val = B.val) (p q r s : ℤ) :
    mapSkein φ A B hφ (discrepancy A p q r s) = discrepancy B p q r s := by
  symm
  apply discrepancy_eq_of_mul_eq
  have hmul := congr_arg (mapSkein φ A B hφ) (torusCurve_mul_eq_add_eta_mul_discrepancy A p q r s)
  simp only [map_mul, map_add, Units.smul_def, mapSkein_smul, mapSkein_torusCurve,
    mapSkein_eta] at hmul
  rw [mapSkein_zpow φ A B hφ, mapSkein_zpow φ A B hφ] at hmul
  simpa only [Units.smul_def] using hmul

/-! ### Section 4.1: Closed Formulas for $q \in \{1, p+1, p-1, -1\}$ and $D\binom{p\ 0}{0\ 2}$ -/

theorem torusCurve_parallel_mul_prime (A : Rˣ) (a b : ℤ) (ha : a ≠ 0 ∨ b ≠ 0) (m : ℕ) :
    torusCurve (R := R) A a b * torusCurvePrime A ((m : ℤ) * a) ((m : ℤ) * b) =
      if m = 0 then torusCurvePrime A a b
      else if m = 1 then
        torusCurvePrime A (2 * a) (2 * b) + (2 : R) • torusCurvePrime A 0 0
      else
        torusCurvePrime A (((m : ℤ) + 1) * a) (((m : ℤ) + 1) * b) +
          torusCurvePrime A (((m : ℤ) - 1) * a) (((m : ℤ) - 1) * b) := by
  rcases m with _ | _ | m
  · simp [torusCurvePrime_of_ne ha]
  · rw [show (0 + 1 : ℕ) = 1 by rfl, Nat.cast_one, one_mul, one_mul,
      ite_eq_right one_ne_zero, ite_eq_left rfl]
    have hdet : a * b - a * b = 0 := by ring
    have h2 : 2 * a ≠ 0 ∨ 2 * b ≠ 0 := by omega
    rw [torusCurvePrime_of_ne ha, torusCurve_mul_det_zero A hdet, sub_self, sub_self,
      torusCurve_zero_zero, torusCurvePrime_zero_zero, torusCurvePrime_of_ne h2, two_mul, two_mul]
  · have hm0 : m + 2 ≠ 0 := by omega
    have hm1 : m + 2 ≠ 1 := by omega
    rw [ite_eq_right hm0, ite_eq_right hm1]
    have hm_ne : ((m + 2 : ℕ) : ℤ) * a ≠ 0 ∨ ((m + 2 : ℕ) : ℤ) * b ≠ 0 := by
      rcases ha with ha | hb
      · left; exact mul_ne_zero (by positivity) ha
      · right; exact mul_ne_zero (by positivity) hb
    have hadd_ne : (((m + 2 : ℕ) : ℤ) + 1) * a ≠ 0 ∨ (((m + 2 : ℕ) : ℤ) + 1) * b ≠ 0 := by
      rcases ha with ha | hb
      · left; exact mul_ne_zero (by positivity) ha
      · right; exact mul_ne_zero (by positivity) hb
    have hsub_ne : (((m + 2 : ℕ) : ℤ) - 1) * a ≠ 0 ∨ (((m + 2 : ℕ) : ℤ) - 1) * b ≠ 0 := by
      have hpos : (((m + 2 : ℕ) : ℤ) - 1) ≠ 0 := by omega
      rcases ha with ha | hb
      · left; exact mul_ne_zero hpos ha
      · right; exact mul_ne_zero hpos hb
    rw [torusCurvePrime_of_ne hm_ne, torusCurvePrime_of_ne hadd_ne, torusCurvePrime_of_ne hsub_ne,
      torusCurve_mul_det_zero A (by ring)]
    congr 1
    · congr 1 <;> ring
    · rw [← torusCurve_neg]
      congr 1 <;> ring

theorem discrepancy_1_0_k_2 (A : Rˣ) (k : ℤ) :
    discrepancy (R := R) A 1 0 k 2 = if Even k then 0 else 1 := by
  rw [discrepancy_1_0_p_q_eq_rev, discrepancy_2_q_0_1]
  by_cases hk : Even k
  · rw [ite_eq_left hk, map_zero]
  · rw [ite_eq_right hk, rev_def, revEquiv_one]

private lemma qOne_mid_term (A : Rˣ) {p₁ p₃ p₀ : ℕ} {k : ℕ}
    (hr : 2 ≤ p₁ - 2 * k) (h1 : (p₁ : ℤ) - 2 * (k : ℤ) + 1 = (p₃ : ℤ) - 2 * (k : ℤ))
    (h2 : (p₁ : ℤ) - 2 * (k : ℤ) - 1 = (p₀ : ℤ) - 2 * (k : ℤ)) :
    (A ^ (-1 : ℤ) : Rˣ).val •
      (torusCurve (R := R) A 1 0 *
        (((A ^ (-((p₁ : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k) •
          torusCurvePrime A ((p₁ : ℤ) - 2 * (k : ℤ)) 0)) =
      ((A ^ (-((p₃ : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k) •
        torusCurvePrime A ((p₃ : ℤ) - 2 * (k : ℤ)) 0 +
      ((A ^ (-2 : ℤ) : Rˣ).val *
        ((A ^ (-((p₀ : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k)) •
        torusCurvePrime A ((p₀ : ℤ) - 2 * (k : ℤ)) 0 := by
  set r : ℕ := p₁ - 2 * k
  have hr_eq : (p₁ : ℤ) - 2 * (k : ℤ) = (r : ℤ) := by dsimp [r]; omega
  have hmul := torusCurve_parallel_mul_prime (R := R) A 1 0 (Or.inl one_ne_zero) r
  rw [mul_one, mul_zero, ite_eq_right (by dsimp [r]; omega), ite_eq_right (by dsimp [r]; omega),
    mul_one, mul_one, mul_zero, mul_zero, ← hr_eq] at hmul
  rw [mul_smul_comm, hmul, smul_add, smul_add, smul_smul, smul_smul, h1, h2]
  have he1 : (A ^ (-1 : ℤ) : Rˣ).val *
      ((A ^ (-((p₁ : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k) =
      (A ^ (-((p₃ : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k := by
    rw [← mul_assoc, unit_zpow_mul_val]; congr 3; linarith
  have he2 : (A ^ (-1 : ℤ) : Rˣ).val *
      ((A ^ (-((p₁ : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k) =
      (A ^ (-2 : ℤ) : Rˣ).val * ((A ^ (-((p₀ : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k) := by
    rw [← mul_assoc, ← mul_assoc, unit_zpow_mul_val, unit_zpow_mul_val]; congr 3; linarith
  congr 1
  · rw [he1]
  · rw [he2]

/-- Proposition `\label{q=1}` (L478): for all $p \in \mathbb{N}$ (stated in the source for
$p \ge 1$, and holding at $p = 0$ where both sides vanish),
$D\binom{p\ 0}{1\ 1} = \sum_{k=0}^{\lfloor p/2 \rfloor} A^{-(p - 2k)} [k]_{A^4}
\binom{p - 2k}{0}_{T'}$. -/
theorem discrepancy_p_1_0_1 (A : Rˣ) (p : ℕ) :
    discrepancy (R := R) A p 1 0 1 =
      ∑ k ∈ Finset.range (p / 2 + 1),
        ((A ^ (-((p : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k) •
          torusCurvePrime A ((p : ℤ) - 2 * (k : ℤ)) 0 := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rcases p with _ | _ | _ | m
    · rw [Nat.cast_zero, discrepancy_eq_zero_of_det_le_one A (by decide)]; simp
    · rw [show ((0 + 1 : ℕ) : ℤ) = 1 by rfl, discrepancy_eq_zero_of_det_le_one A (by decide)]; simp
    · rw [show ((0 + 1 + 1 : ℕ) : ℤ) = 2 by rfl, discrepancy_2_1_0_1,
        show (0 + 1 + 1 : ℕ) / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
      simp
    · have hrec := discrepancy_one_recursion (R := R) A ((m + 2 : ℕ) : ℤ) 1
      have hd0 : discrepancy (R := R) A 1 0 ((m + 2 : ℕ) : ℤ) (1 - 1) = 0 :=
        discrepancy_eq_zero_of_det_le_one A (by omega)
      have hd1 : discrepancy (R := R) A 1 0 ((m + 2 : ℕ) : ℤ) 1 = 0 :=
        discrepancy_eq_zero_of_det_le_one A (by omega)
      rw [show ((m + 2 : ℕ) : ℤ) + 1 = ((m + 3 : ℕ) : ℤ) by push_cast; ring,
        show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
        show (1 : ℤ) + 1 = 2 by rfl, hd0, hd1, smul_zero, zero_mul, smul_zero,
        add_zero, sub_zero] at hrec
      rw [hrec, ih (m + 2) (by omega), ih (m + 1) (by omega), discrepancy_1_0_k_2]
      rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · have hev : Even ((n + n + 2 : ℕ) : ℤ) := ⟨(n : ℤ) + 1, by push_cast; ring⟩
        rw [ite_eq_left hev, smul_zero, add_zero, show (n + n + 2) / 2 + 1 = n + 2 by omega,
          show (n + n + 1) / 2 + 1 = n + 1 by omega, show (n + n + 3) / 2 + 1 = n + 2 by omega,
          Finset.mul_sum, Units.smul_def, Finset.smul_sum, Units.smul_def, Finset.smul_sum,
          Finset.sum_range_succ _ (n + 1)]
        have hlast : (A ^ (-1 : ℤ) : Rˣ).val • (torusCurve (R := R) A 1 0 *
            (((A ^ (-(((n + n + 2 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ))) : Rˣ).val *
              qInt A (n + 1)) •
              torusCurvePrime A (((n + n + 2 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) 0)) =
            ((A ^ (-1 : ℤ) : Rˣ).val * qInt A (n + 1)) • torusCurvePrime A 1 0 := by
          rw [show ((n + n + 2 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) = 0 by push_cast; ring,
            neg_zero, zpow_zero, Units.val_one, one_mul, torusCurvePrime_zero_zero,
            mul_smul_comm, mul_one, ← torusCurvePrime_of_ne (Or.inl one_ne_zero), smul_smul]
        have hmid : ∀ k ∈ Finset.range (n + 1),
            (A ^ (-1 : ℤ) : Rˣ).val • (torusCurve (R := R) A 1 0 *
              (((A ^ (-(((n + n + 2 : ℕ) : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k) •
                torusCurvePrime A (((n + n + 2 : ℕ) : ℤ) - 2 * (k : ℤ)) 0)) =
            ((A ^ (-(((n + n + 3 : ℕ) : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k) •
              torusCurvePrime A (((n + n + 3 : ℕ) : ℤ) - 2 * (k : ℤ)) 0 +
            ((A ^ (-2 : ℤ) : Rˣ).val *
              ((A ^ (-(((n + n + 1 : ℕ) : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k)) •
              torusCurvePrime A (((n + n + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) 0 :=
          fun k hk ↦ qOne_mid_term A (by rw [Finset.mem_range] at hk; omega)
            (by push_cast; ring) (by push_cast; ring)
        rw [hlast, Finset.sum_congr rfl hmid, Finset.sum_add_distrib]
        have hsub : ∑ x ∈ Finset.range (n + 1), (A ^ (-2 * (1 : ℤ)) : Rˣ).val •
            (((A ^ (-(((n + n + 1 : ℕ) : ℤ) - 2 * (x : ℤ))) : Rˣ).val * qInt A x) •
              torusCurvePrime A (((n + n + 1 : ℕ) : ℤ) - 2 * (x : ℤ)) 0) = _ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, show (-2 : ℤ) * 1 = -2 by ring]
        rw [hsub, Finset.sum_range_succ _ (n + 1)]
        have hrhs : ((A ^ (-(((n + n + 1 + 1 + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ))) : Rˣ).val *
            qInt A (n + 1)) •
            torusCurvePrime A (((n + n + 1 + 1 + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) 0 =
            ((A ^ (-1 : ℤ) : Rˣ).val * qInt A (n + 1)) • torusCurvePrime A 1 0 := by
          rw [show ((n + n + 1 + 1 + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) = 1 by push_cast; ring]
        rw [hrhs, show ∑ x ∈ Finset.range (n + 1),
            ((A ^ (-(((n + n + 1 + 1 + 1 : ℕ) : ℤ) - 2 * (x : ℤ))) : Rˣ).val * qInt A x) •
              torusCurvePrime A (((n + n + 1 + 1 + 1 : ℕ) : ℤ) - 2 * (x : ℤ)) 0 =
            ∑ x ∈ Finset.range (n + 1),
              ((A ^ (-(((n + n + 3 : ℕ) : ℤ) - 2 * (x : ℤ))) : Rˣ).val * qInt A x) •
                torusCurvePrime A (((n + n + 3 : ℕ) : ℤ) - 2 * (x : ℤ)) 0 from rfl]
        abel
      · have hodd : ¬Even ((2 * n + 1 + 2 : ℕ) : ℤ) := by
          rw [Int.not_even_iff_odd]; exact ⟨(n : ℤ) + 1, by push_cast; ring⟩
        rw [ite_eq_right hodd, show (2 * n + 1 + 2) / 2 + 1 = n + 2 by omega,
          show (2 * n + 1 + 1) / 2 + 1 = n + 2 by omega,
          show (2 * n + 1 + 3) / 2 + 1 = n + 3 by omega,
          Finset.mul_sum, Units.smul_def, Finset.smul_sum, Units.smul_def, Finset.smul_sum,
          Finset.sum_range_succ _ (n + 1)]
        have hlast : (A ^ (-1 : ℤ) : Rˣ).val • (torusCurve (R := R) A 1 0 *
            (((A ^ (-(((2 * n + 1 + 2 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ))) : Rˣ).val *
              qInt A (n + 1)) •
              torusCurvePrime A (((2 * n + 1 + 2 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) 0)) =
            ((A ^ (-2 : ℤ) : Rˣ).val * qInt A (n + 1)) • torusCurvePrime A 2 0 +
            ((2 : R) * ((A ^ (-2 : ℤ) : Rˣ).val * qInt A (n + 1))) • torusCurvePrime A 0 0 := by
          have hm1 := torusCurve_parallel_mul_prime (R := R) A 1 0 (Or.inl one_ne_zero) 1
          simp only [Nat.cast_one, mul_one, mul_zero, one_ne_zero, ↓reduceIte] at hm1
          rw [show ((2 * n + 1 + 2 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) = 1 by push_cast; ring,
            mul_smul_comm, hm1, smul_add, smul_add, smul_smul, smul_smul, smul_smul, ← mul_assoc,
            unit_zpow_mul_val, show (-1 : ℤ) + -1 = -2 by ring, mul_comm _ (2 : R)]
        have hmid : ∀ k ∈ Finset.range (n + 1),
            (A ^ (-1 : ℤ) : Rˣ).val • (torusCurve (R := R) A 1 0 *
              (((A ^ (-(((2 * n + 1 + 2 : ℕ) : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k) •
                torusCurvePrime A (((2 * n + 1 + 2 : ℕ) : ℤ) - 2 * (k : ℤ)) 0)) =
            ((A ^ (-(((2 * n + 1 + 3 : ℕ) : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k) •
              torusCurvePrime A (((2 * n + 1 + 3 : ℕ) : ℤ) - 2 * (k : ℤ)) 0 +
            ((A ^ (-2 : ℤ) : Rˣ).val *
              ((A ^ (-(((2 * n + 1 + 1 : ℕ) : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k)) •
              torusCurvePrime A (((2 * n + 1 + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) 0 :=
          fun k hk ↦ qOne_mid_term A (by rw [Finset.mem_range] at hk; omega)
            (by push_cast; ring) (by push_cast; ring)
        rw [hlast, Finset.sum_congr rfl hmid, Finset.sum_add_distrib,
          Finset.sum_range_succ _ (n + 1)]
        have hsub : ∑ x ∈ Finset.range (n + 1), (A ^ (-2 * (1 : ℤ)) : Rˣ).val •
            (((A ^ (-(((2 * n + 1 + 1 : ℕ) : ℤ) - 2 * (x : ℤ))) : Rˣ).val * qInt A x) •
              torusCurvePrime A (((2 * n + 1 + 1 : ℕ) : ℤ) - 2 * (x : ℤ)) 0) = _ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, show (-2 : ℤ) * 1 = -2 by ring]
        have hsub_last : (A ^ (-2 * (1 : ℤ)) : Rˣ).val •
            (((A ^ (-(((2 * n + 1 + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ))) : Rˣ).val *
              qInt A (n + 1)) •
              torusCurvePrime A (((2 * n + 1 + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) 0) =
            ((A ^ (-2 : ℤ) : Rˣ).val * qInt A (n + 1)) • torusCurvePrime A 0 0 := by
          rw [show ((2 * n + 1 + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) = 0 by push_cast; ring,
            neg_zero, zpow_zero, Units.val_one, one_mul, smul_smul, show (-2 : ℤ) * 1 = -2 by ring]
        rw [hsub, hsub_last, Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ _ (n + 1)]
        have hrhs1 : ((A ^ (-(((2 * n + 1 + 1 + 1 + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ))) :
            Rˣ).val * qInt A (n + 1)) •
            torusCurvePrime A (((2 * n + 1 + 1 + 1 + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) 0 =
            ((A ^ (-2 : ℤ) : Rˣ).val * qInt A (n + 1)) • torusCurvePrime A 2 0 := by
          rw [show ((2 * n + 1 + 1 + 1 + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) = 2 by
            push_cast; ring]
        have hrhs2 : ((A ^ (-(((2 * n + 1 + 1 + 1 + 1 : ℕ) : ℤ) - 2 * ((n + 2 : ℕ) : ℤ))) :
            Rˣ).val * qInt A (n + 2)) •
            torusCurvePrime A (((2 * n + 1 + 1 + 1 + 1 : ℕ) : ℤ) - 2 * ((n + 2 : ℕ) : ℤ)) 0 =
            ((A ^ (-2 : ℤ) : Rˣ).val * qInt A (n + 1)) • torusCurvePrime A 0 0 +
              (A ^ ((2 * n + 1 + 1 : ℕ) : ℤ) : Rˣ) • (1 : PuncturedTorusSkein R A) := by
          rw [show ((2 * n + 1 + 1 + 1 + 1 : ℕ) : ℤ) - 2 * ((n + 2 : ℕ) : ℤ) = 0 by
            push_cast; ring, neg_zero, zpow_zero, Units.val_one, one_mul,
            show ((2 * n + 1 + 1 : ℕ) : ℤ) = 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring,
            qInt_succ A (n + 1), add_smul, torusCurvePrime_zero_zero, Units.smul_def]
        rw [hrhs1, hrhs2, show ∑ x ∈ Finset.range (n + 1),
            ((A ^ (-(((2 * n + 1 + 1 + 1 + 1 : ℕ) : ℤ) - 2 * (x : ℤ))) : Rˣ).val * qInt A x) •
              torusCurvePrime A (((2 * n + 1 + 1 + 1 + 1 : ℕ) : ℤ) - 2 * (x : ℤ)) 0 =
            ∑ x ∈ Finset.range (n + 1),
              ((A ^ (-(((2 * n + 1 + 3 : ℕ) : ℤ) - 2 * (x : ℤ))) : Rˣ).val * qInt A x) •
                torusCurvePrime A (((2 * n + 1 + 3 : ℕ) : ℤ) - 2 * (x : ℤ)) 0 from rfl,
          show ((2 : R) * ((A ^ (-2 : ℤ) : Rˣ).val * qInt A (n + 1))) •
              torusCurvePrime (R := R) A 0 0 =
            ((A ^ (-2 : ℤ) : Rˣ).val * qInt A (n + 1)) • torusCurvePrime A 0 0 +
              ((A ^ (-2 : ℤ) : Rˣ).val * qInt A (n + 1)) • torusCurvePrime A 0 0 by
            rw [← add_smul, ← two_mul]]
        abel

/-- Equation `\label{q=p+1}` (L528): for all $p \in \mathbb{N}$ ($p \ge 1$ in the source, and
$0 = 0$ at $p = 0$),
$D\binom{p\ 0}{p+1\ 1} = \sum_{k=0}^{\lfloor p/2 \rfloor} A^{-(p-2k)} [k]_{A^4}
\binom{p-2k}{p-2k}_{T'}$. -/
theorem discrepancy_p_p_add_1_0_1 (A : Rˣ) (p : ℕ) :
    discrepancy (R := R) A p ((p : ℤ) + 1) 0 1 =
      ∑ k ∈ Finset.range (p / 2 + 1),
        ((A ^ (-((p : ℤ) - 2 * (k : ℤ))) : Rˣ).val * qInt A k) •
          torusCurvePrime A ((p : ℤ) - 2 * (k : ℤ)) ((p : ℤ) - 2 * (k : ℤ)) := by
  rw [← tw_discrepancy A p 1, discrepancy_p_1_0_1, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, tw_def, tauMinus_def, sl2Act_torusCurvePrime]
  simp [TauCeti.ModularGroup.coe_tPrime]

/-- Equation `\label{q=p-1}` (L533): for all $p \in \mathbb{N}$ ($p \ge 1$ in the source, and
$0 = 0$ at $p = 0$),
$D\binom{p\ 0}{p-1\ 1} = \sum_{k=0}^{\lfloor p/2 \rfloor} A^{p-2k} [k]_{A^4}
\binom{p-2k}{p-2k}_{T'}$.
Proved unconditionally over every commutative ring $R$ and unit $A \in R^\times$ (without
requiring an involution on $R$) by applying `opp` over `LaurentPolynomial ℤ` and base-changing
along `TauCeti.laurentEval A`. -/
theorem discrepancy_p_p_sub_1_0_1 (A : Rˣ) (p : ℕ) :
    discrepancy (R := R) A p ((p : ℤ) - 1) 0 1 =
      ∑ k ∈ Finset.range (p / 2 + 1),
        ((A ^ ((p : ℤ) - 2 * (k : ℤ)) : Rˣ).val * qInt A k) •
          torusCurvePrime A ((p : ℤ) - 2 * (k : ℤ)) ((p : ℤ) - 2 * (k : ℤ)) := by
  set U : (LaurentPolynomial ℤ)ˣ := LaurentPolynomial.genericUnit ℤ
  have huniv : discrepancy (R := LaurentPolynomial ℤ) U p ((p : ℤ) - 1) 0 1 =
      ∑ k ∈ Finset.range (p / 2 + 1),
        ((U ^ ((p : ℤ) - 2 * (k : ℤ)) : (LaurentPolynomial ℤ)ˣ).val * qInt U k) •
          torusCurvePrime U ((p : ℤ) - 2 * (k : ℤ)) ((p : ℤ) - 2 * (k : ℤ)) := by
    rw [← opp_discrepancy laurentConj laurentConj_genericUnit p 1, discrepancy_p_1_0_1 U p,
      map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [opp_def, oppHom_smul laurentConj_genericUnit, map_mul,
      map_zpow_of_map_unit laurentConj_genericUnit, neg_neg,
      map_qInt laurentConj laurentConj_genericUnit, oppHom_torusCurvePrime, sub_zero]
  let φ : LaurentPolynomial ℤ →+* R := (TauCeti.laurentEval (R := ℤ) A).toRingHom
  have hφ : φ U.val = A.val := by
    change TauCeti.laurentEval (R := ℤ) A U.val = A.val
    rw [LaurentPolynomial.genericUnit_val, TauCeti.laurentEval_T_one]
  have hbc := congr_arg (mapSkein φ U A hφ) huniv
  rw [mapSkein_discrepancy φ U A hφ, map_sum] at hbc
  rw [hbc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mapSkein_smul, map_mul, mapSkein_zpow φ U A hφ, map_qInt_unit φ U A hφ,
    mapSkein_torusCurvePrime]

/-- Equation `\label{q=-1}` (L539): for all $p \in \mathbb{N}$ ($p \ge 1$ in the source, and
$0 = 0$ at $p = 0$),
$D\binom{p\ 0}{-1\ 1} = \sum_{k=0}^{\lfloor p/2 \rfloor} A^{p-2k} [k]_{A^4}
\binom{p-2k}{0}_{T'}$. -/
theorem discrepancy_p_neg_1_0_1 (A : Rˣ) (p : ℕ) :
    discrepancy (R := R) A p (-1) 0 1 =
      ∑ k ∈ Finset.range (p / 2 + 1),
        ((A ^ ((p : ℤ) - 2 * (k : ℤ)) : Rˣ).val * qInt A k) •
          torusCurvePrime A ((p : ℤ) - 2 * (k : ℤ)) 0 := by
  have htw := tw_symm_discrepancy (R := R) A p ((p : ℤ) - 1)
  have hsub : (p : ℤ) - 1 - (p : ℤ) = -1 := by ring
  rw [hsub] at htw
  rw [← htw, discrepancy_p_p_sub_1_0_1, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]
  congr 1
  apply (AlgEquiv.symm_apply_eq _).mpr
  rw [tw_def, tauMinus_def, sl2Act_torusCurvePrime]
  simp [TauCeti.ModularGroup.coe_tPrime]

/-- Closed formula L559: for all $p \in \mathbb{N}$,
$D\binom{p\ 0}{0\ 2} = \sum_{k=0}^{\lfloor p/2 \rfloor} [2k]_{A^4} \binom{p - 2k}{0}_{T'}$. -/
theorem discrepancy_p_0_0_2 (A : Rˣ) (p : ℕ) :
    discrepancy (R := R) A p 0 0 2 =
      ∑ k ∈ Finset.range (p / 2 + 1),
        qInt A (2 * k) • torusCurvePrime A ((p : ℤ) - 2 * (k : ℤ)) 0 := by
  have hs := discrepancy_s_recursion (R := R) A p 0 1
  have h11 : (1 : ℤ) + 1 = 2 := rfl
  have h10 : (1 : ℤ) - 1 = 0 := rfl
  have h00 : discrepancy (R := R) A p 0 0 0 = 0 :=
    discrepancy_eq_zero_of_det_le_one A (by omega)
  rw [h11, h10, discrepancy_p_0_0_1, h00, zero_mul, sub_zero, zero_add, zero_add, zero_sub,
    mul_one, discrepancy_p_1_0_1, discrepancy_p_neg_1_0_1, Units.smul_def, Units.smul_def,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib] at hs
  rw [hs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  rw [← mul_assoc, ← mul_assoc, unit_zpow_mul_val, unit_zpow_mul_val, qInt_two_mul, add_mul]
  have e1 : (p : ℤ) + -((p : ℤ) - 2 * (k : ℤ)) = 2 * (k : ℤ) := by ring
  have e2 : -(p : ℤ) + ((p : ℤ) - 2 * (k : ℤ)) = -(2 * (k : ℤ)) := by ring
  rw [e1, e2]

/-! ### Section 4.2: Helper Formulas and Proposition `\label{q=2}` -/

/-- Proposition `\label{q=2}` (L626, first base case): $D\binom{2\ 0}{2\ 1} = 0$. -/
theorem discrepancy_2_2_0_1 (A : Rˣ) :
    discrepancy (R := R) A 2 2 0 1 = 0 := by
  have htw := tw_discrepancy (R := R) A 2 0
  rw [add_zero, discrepancy_2_0_0_1, map_zero] at htw
  exact htw.symm

/-- Proposition `\label{q=2}` (L627, second base case): $D\binom{3\ 0}{2\ 1} = A \binom{1}{1}_T$. -/
theorem discrepancy_3_2_0_1 (A : Rˣ) :
    discrepancy (R := R) A 3 2 0 1 = A.val • torusCurve A 1 1 := by
  have h := discrepancy_p_p_sub_1_0_1 (R := R) A 3
  rw [show ((3 : ℕ) : ℤ) - 1 = 2 by rfl, show (3 : ℕ) / 2 + 1 = 2 by rfl,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [torusCurvePrime_of_ne (Or.inl one_ne_zero)] using h

/-- Displayed helper identity L662: $D\binom{1\ k}{0\ 2} \cdot \binom{0}{1}_T$ equals $0$ when $k$
is even and $\binom{0}{1}_T$ when $k$ is odd. -/
theorem discrepancy_1_0_k_2_mul_y (A : Rˣ) (k : ℤ) :
    discrepancy (R := R) A 1 0 k 2 * torusCurve A 0 1 =
      if Even k then 0 else torusCurve A 0 1 := by
  rw [discrepancy_1_0_k_2]
  by_cases hk : Even k
  · rw [ite_eq_left hk, ite_eq_left hk, zero_mul]
  · rw [ite_eq_right hk, ite_eq_right hk, one_mul]

/-- Displayed helper identity L669: mod-3 evaluation of $D\binom{1\ p}{0\ 3}$ for all $p \in
\mathbb{Z}$. -/
theorem discrepancy_1_0_p_3 (A : Rˣ) (p : ℤ) :
    discrepancy (R := R) A 1 0 p 3 =
      if p % 3 = 0 then 0
      else if p % 3 = 1 then (↑A⁻¹ : R) • torusCurve A ((p - 1) / 3) 1
      else A.val • torusCurve A ((p + 1) / 3) 1 := by
  set a : ℤ := p / 3
  set c : ℤ := p % 3
  have hp : p = a * 3 + c := by dsimp [a, c]; omega
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by dsimp [c]; omega
  rw [discrepancy_1_0_p_q_eq_rev, hp, ← tw_zpow_discrepancy_s (R := R) A a 3 c 1]
  have htw_act : ∀ b i j : ℤ,
      ((tw (R := R) A) ^ b) (torusCurve A i j) = torusCurve A i (j + b * i) := by
    intro b i j
    rcases b with n | n
    · induction n generalizing j with
      | zero => simp
      | succ n ih =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, pow_succ, AlgEquiv.mul_apply, tw_torusCurve,
          ← zpow_natCast, ← Int.ofNat_eq_natCast, ih (j + i), Int.ofNat_eq_natCast]
        congr 1; push_cast; ring
    · rw [zpow_negSucc, ← _root_.inv_pow]
      have hinv : ∀ k : ℕ, ∀ j' : ℤ,
          ((tw (R := R) A)⁻¹ ^ k) (torusCurve A i j') = torusCurve A i (j' - (k : ℤ) * i) := by
        intro k
        induction k with
        | zero => intro j'; simp
        | succ k ih =>
          intro j'
          rw [pow_succ', AlgEquiv.mul_apply, ih]
          change (tw (R := R) A).symm (torusCurve A i _) = _
          rw [tw_symm_torusCurve]
          congr 1; push_cast; ring
      rw [hinv (n + 1) j, Int.negSucc_eq]
      congr 1; push_cast; ring
  rcases hc with hc0 | hc1 | hc2
  · have hm : p % 3 = 0 := hc0
    rw [ite_eq_left hm, hc0, discrepancy_p_0_0_1, map_zero, map_zero]
  · have hm0 : p % 3 ≠ 0 := by omega
    have hm1 : p % 3 = 1 := hc1
    rw [ite_eq_right hm0, ite_eq_left hm1, hc1]
    have hd31 : discrepancy (R := R) A 3 1 0 1 = (↑A⁻¹ : R) • torusCurve A 1 0 := by
      have h := discrepancy_p_1_0_1 (R := R) A 3
      rw [show (3 : ℕ) / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one] at h
      simpa [torusCurvePrime_of_ne (Or.inl one_ne_zero)] using h
    rw [hd31, map_smul, map_smul, htw_act, zero_add, mul_one, rev_def, revEquiv_torusCurve]
    congr 2
    dsimp [a]; omega
  · have hm0 : p % 3 ≠ 0 := by omega
    have hm1 : p % 3 ≠ 1 := by omega
    rw [ite_eq_right hm0, ite_eq_right hm1, hc2, discrepancy_3_2_0_1, map_smul, map_smul, htw_act,
      mul_one, rev_def, revEquiv_torusCurve]
    congr 2
    dsimp [a]; omega

private def qTwoCoeff (A : Rˣ) (p m : ℕ) : R :=
  if m = 0 ∨ p ≤ m ∨ (p - m) % 2 = 1 then 0
  else if 3 * m ≤ p then (A ^ (m : ℤ) : Rˣ).val * qInt A m
  else (A ^ ((p : ℤ) - 2 * (m : ℤ)) : Rˣ).val * qInt A ((p - m) / 2)

private lemma qTwoFormula_eq_sum_range (A : Rˣ) {p : ℕ} (hp : 2 ≤ p) :
    ((∑ k ∈ Finset.Icc 1 (p / 3),
      ((A ^ (-((p : ℤ) - 4 * (k : ℤ))) : Rˣ).val * qInt A k) •
        torusCurve A ((p : ℤ) - 2 * (k : ℤ)) 1) +
    if Even p then
      ∑ k ∈ Finset.Icc 1 ((p - 1) / 6),
        ((A ^ (2 * (k : ℤ)) : Rˣ).val * qInt A (2 * k)) • torusCurve A (2 * (k : ℤ)) 1
    else
      ∑ k ∈ Finset.Icc 1 ((p + 1) / 6),
        ((A ^ (2 * (k : ℤ) - 1) : Rˣ).val * qInt A (2 * k - 1)) •
          torusCurve A (2 * (k : ℤ) - 1) 1) =
    ∑ m ∈ Finset.range p, qTwoCoeff A p m • torusCurve A (m : ℤ) 1 := by
  classical
  set S₁ : Finset ℕ := (Finset.range p).filter (fun m ↦ 0 < m ∧ (p - m) % 2 = 0 ∧ p ≤ 3 * m)
  set S₂ : Finset ℕ := (Finset.range p).filter (fun m ↦ 0 < m ∧ (p - m) % 2 = 0 ∧ 3 * m < p)
  have hS₁ : ∑ k ∈ Finset.Icc 1 (p / 3),
      ((A ^ (-((p : ℤ) - 4 * (k : ℤ))) : Rˣ).val * qInt A k) •
        torusCurve A ((p : ℤ) - 2 * (k : ℤ)) 1 =
      ∑ m ∈ S₁, qTwoCoeff A p m • torusCurve A (m : ℤ) 1 := by
    refine Finset.sum_bij (fun k _ ↦ p - 2 * k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      refine ⟨(p - m) / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hcond : ¬((p - 2 * k : ℕ) = 0 ∨ p ≤ p - 2 * k ∨ (p - (p - 2 * k)) % 2 = 1) := by
        omega
      have hcast_sub : ((p - 2 * k : ℕ) : ℤ) = (p : ℤ) - 2 * (k : ℤ) := by omega
      rw [qTwoCoeff, ite_eq_right hcond, hcast_sub]
      by_cases h3 : 3 * (p - 2 * k) ≤ p
      · have h3eq : (p : ℤ) = 3 * (k : ℤ) := by omega
        have hkeq : p - 2 * k = k := by omega
        have hexp : -((p : ℤ) - 4 * (k : ℤ)) = (p : ℤ) - 2 * (k : ℤ) := by omega
        rw [ite_eq_left h3, hkeq, hexp]
      · have hexp : -((p : ℤ) - 4 * (k : ℤ)) = (p : ℤ) - 2 * ((p : ℤ) - 2 * (k : ℤ)) := by ring
        rw [ite_eq_right h3, show (p - (p - 2 * k)) / 2 = k by omega, hexp]
  have hS₂ : (if Even p then
      ∑ k ∈ Finset.Icc 1 ((p - 1) / 6),
        ((A ^ (2 * (k : ℤ)) : Rˣ).val * qInt A (2 * k)) • torusCurve A (2 * (k : ℤ)) 1
    else
      ∑ k ∈ Finset.Icc 1 ((p + 1) / 6),
        ((A ^ (2 * (k : ℤ) - 1) : Rˣ).val * qInt A (2 * k - 1)) •
          torusCurve A (2 * (k : ℤ) - 1) 1) =
      ∑ m ∈ S₂, qTwoCoeff A p m • torusCurve A (m : ℤ) 1 := by
    by_cases hp_ev : Even p
    · rw [ite_eq_left hp_ev]
      rcases hp_ev with ⟨q, rfl⟩
      refine Finset.sum_bij (fun k _ ↦ 2 * k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, by omega, by omega⟩
      · intro k₁ _ k₂ _ h; omega
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        refine ⟨m / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hcond : ¬(2 * k = 0 ∨ q + q ≤ 2 * k ∨ (q + q - 2 * k) % 2 = 1) := by omega
        rw [qTwoCoeff, ite_eq_right hcond, ite_eq_left (by omega : 3 * (2 * k) ≤ q + q)]
        push_cast; rfl
    · rw [ite_eq_right hp_ev]
      have hp_odd := Nat.not_even_iff_odd.mp hp_ev
      rcases hp_odd with ⟨q, rfl⟩
      refine Finset.sum_bij (fun k _ ↦ 2 * k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        refine ⟨(m + 1) / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hcond : ¬(2 * k - 1 = 0 ∨ 2 * q + 1 ≤ 2 * k - 1 ∨
            (2 * q + 1 - (2 * k - 1)) % 2 = 1) := by omega
        rw [qTwoCoeff, ite_eq_right hcond, ite_eq_left (by omega : 3 * (2 * k - 1) ≤ 2 * q + 1)]
        have hcast : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
        rw [hcast]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rw [Finset.mem_filter] at hm₁ hm₂
    omega
  have hunion : ∀ m ∈ Finset.range p, m ∉ S₁ ∪ S₂ → qTwoCoeff A p m = 0 := by
    intro m hm hnotin
    have hnotin' : ¬((m < p ∧ 0 < m ∧ (p - m) % 2 = 0 ∧ p ≤ 3 * m) ∨
        (m < p ∧ 0 < m ∧ (p - m) % 2 = 0 ∧ 3 * m < p)) := by
      simpa only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_range] using hnotin
    rw [Finset.mem_range] at hm
    have hcond : m = 0 ∨ p ≤ m ∨ (p - m) % 2 = 1 := by omega
    rw [qTwoCoeff, ite_eq_left hcond]
  rw [hS₁, hS₂, ← Finset.sum_union hdisj]
  refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)) fun m hm hnotin ↦ ?_
  rw [hunion m hm hnotin, zero_smul]

private lemma qTwoCoeff_one_odd {p : ℕ} (A : Rˣ) (hp : 3 ≤ p) :
    qTwoCoeff A p 1 = if Odd p then A.val else 0 := by
  by_cases hodd : Odd p
  · rw [ite_eq_left hodd, qTwoCoeff, ite_eq_right (by obtain ⟨k, rfl⟩ := hodd; omega)]
    rw [ite_eq_left (by omega : 3 * 1 ≤ p)]
    simp
  · have hev := Nat.not_odd_iff_even.mp hodd
    rw [ite_eq_right hodd, qTwoCoeff, ite_eq_left (by obtain ⟨k, rfl⟩ := hev; omega)]

private lemma qTwoCoeff_recurrence_ge_two (A : Rˣ) {p m : ℕ}
    (hp : 4 ≤ p) (hlt : m < p) (hev : (p - m) % 2 = 0) (h3ge : p + 2 ≤ 3 * m) :
    qTwoCoeff A p m =
      (A ^ (-1 : ℤ) : Rˣ).val * qTwoCoeff A (p - 1) (m - 1) +
      (A ^ (-3 : ℤ) : Rˣ).val * qTwoCoeff A (p - 1) (m + 1) -
      (A ^ (-4 : ℤ) : Rˣ).val * qTwoCoeff A (p - 2) m +
      (if (p - 1) % 3 = 1 ∧ m = (p - 2) / 3 then (A ^ ((p : ℤ) - 4) : Rˣ).val
        else if (p - 1) % 3 = 2 ∧ m = p / 3 then (A ^ ((p : ℤ) - 2) : Rˣ).val
        else 0) := by
  have hm2 : 2 ≤ m := by omega
  have hexD1 : ¬((p - 1) % 3 = 1 ∧ m = (p - 2) / 3) := by omega
  have hexD2 : ¬((p - 1) % 3 = 2 ∧ m = p / 3) := by omega
  set k : ℕ := (p - m) / 2
  have hpm : p = m + 2 * k := by dsimp [k]; omega
  have h0 : qTwoCoeff A p m = (A ^ ((p : ℤ) - 2 * (m : ℤ)) : Rˣ).val * qInt A k := by
    rw [qTwoCoeff, ite_eq_right (by omega), ite_eq_right (by omega)]
  have h1 : qTwoCoeff A (p - 1) (m - 1) =
      (A ^ ((p : ℤ) - 2 * (m : ℤ) + 1) : Rˣ).val * qInt A k := by
    rw [qTwoCoeff, ite_eq_right (by omega)]
    by_cases h1le : 3 * (m - 1) ≤ p - 1
    · have hmk : m - 1 = k := by omega
      have hcast : ((m - 1 : ℕ) : ℤ) = (p : ℤ) - 2 * (m : ℤ) + 1 := by omega
      rw [ite_eq_left h1le, hcast, hmk]
    · have hdiv : (p - 1 - (m - 1)) / 2 = k := by omega
      have hcast : ((p - 1 : ℕ) : ℤ) - 2 * ((m - 1 : ℕ) : ℤ) =
          (p : ℤ) - 2 * (m : ℤ) + 1 := by omega
      rw [ite_eq_right h1le, hdiv, hcast]
  have h2 : qTwoCoeff A (p - 1) (m + 1) =
      (A ^ ((p : ℤ) - 2 * (m : ℤ) - 3) : Rˣ).val * qInt A (k - 1) := by
    by_cases hm_top : p - 1 ≤ m + 1
    · have hk1 : k - 1 = 0 := by omega
      rw [qTwoCoeff, ite_eq_left (by omega), hk1, qInt_zero, mul_zero]
    · have hdiv : (p - 1 - (m + 1)) / 2 = k - 1 := by omega
      have hcast : ((p - 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) =
          (p : ℤ) - 2 * (m : ℤ) - 3 := by omega
      rw [qTwoCoeff, ite_eq_right (by omega), ite_eq_right (by omega), hdiv, hcast]
  have h3 : qTwoCoeff A (p - 2) m =
      (A ^ ((p : ℤ) - 2 * (m : ℤ) - 2) : Rˣ).val * qInt A (k - 1) := by
    by_cases hm_top : p - 2 ≤ m
    · have hk1 : k - 1 = 0 := by omega
      rw [qTwoCoeff, ite_eq_left (by omega), hk1, qInt_zero, mul_zero]
    · have hdiv : (p - 2 - m) / 2 = k - 1 := by omega
      have hcast : ((p - 2 : ℕ) : ℤ) - 2 * (m : ℤ) = (p : ℤ) - 2 * (m : ℤ) - 2 := by omega
      rw [qTwoCoeff, ite_eq_right (by omega), ite_eq_right (by omega), hdiv, hcast]
  rw [h0, h1, h2, h3, ite_eq_right hexD1, ite_eq_right hexD2, add_zero]
  simp only [← mul_assoc, unit_zpow_mul_val]
  rw [show (-1 : ℤ) + ((p : ℤ) - 2 * (m : ℤ) + 1) = (p : ℤ) - 2 * (m : ℤ) by ring,
    show (-3 : ℤ) + ((p : ℤ) - 2 * (m : ℤ) - 3) = (p : ℤ) - 2 * (m : ℤ) - 6 by ring,
    show (-4 : ℤ) + ((p : ℤ) - 2 * (m : ℤ) - 2) = (p : ℤ) - 2 * (m : ℤ) - 6 by ring]
  ring

private lemma qTwoCoeff_recurrence (A : Rˣ) {p m : ℕ} (hp : 4 ≤ p) (hm : 1 ≤ m) :
    qTwoCoeff A p m =
      (A ^ (-1 : ℤ) : Rˣ).val * qTwoCoeff A (p - 1) (m - 1) +
      (A ^ (-3 : ℤ) : Rˣ).val * qTwoCoeff A (p - 1) (m + 1) -
      (A ^ (-4 : ℤ) : Rˣ).val * qTwoCoeff A (p - 2) m +
      (if (p - 1) % 3 = 1 ∧ m = (p - 2) / 3 then (A ^ ((p : ℤ) - 4) : Rˣ).val
        else if (p - 1) % 3 = 2 ∧ m = p / 3 then (A ^ ((p : ℤ) - 2) : Rˣ).val
        else 0) := by
  by_cases hpar : (p - m) % 2 = 1 ∨ p ≤ m
  · have h0 : qTwoCoeff A p m = 0 := by rw [qTwoCoeff, ite_eq_left (by omega)]
    have h1 : qTwoCoeff A (p - 1) (m - 1) = 0 := by rw [qTwoCoeff, ite_eq_left (by omega)]
    have h2 : qTwoCoeff A (p - 1) (m + 1) = 0 := by rw [qTwoCoeff, ite_eq_left (by omega)]
    have h3 : qTwoCoeff A (p - 2) m = 0 := by rw [qTwoCoeff, ite_eq_left (by omega)]
    have hex1 : ¬((p - 1) % 3 = 1 ∧ m = (p - 2) / 3) := by omega
    have hex2 : ¬((p - 1) % 3 = 2 ∧ m = p / 3) := by omega
    rw [h0, h1, h2, h3, ite_eq_right hex1, ite_eq_right hex2]
    ring
  · have hlt : m < p := by omega
    have hev : (p - m) % 2 = 0 := by omega
    have h0 : qTwoCoeff A p m = if 3 * m ≤ p then (A ^ (m : ℤ) : Rˣ).val * qInt A m
        else (A ^ ((p : ℤ) - 2 * (m : ℤ)) : Rˣ).val * qInt A ((p - m) / 2) := by
      rw [qTwoCoeff, ite_eq_right (by omega)]
    have hex1 : (p - 1) % 3 = 1 ∧ m = (p - 2) / 3 ↔ 3 * m + 2 = p := by omega
    have hex2 : (p - 1) % 3 = 2 ∧ m = p / 3 ↔ 3 * m = p := by omega
    by_cases hA : 3 * m + 4 ≤ p
    · -- Regime Δ <= -4
      have hexA1 : ¬((p - 1) % 3 = 1 ∧ m = (p - 2) / 3) := by rw [hex1]; omega
      have hexA2 : ¬((p - 1) % 3 = 2 ∧ m = p / 3) := by rw [hex2]; omega
      have h1 : qTwoCoeff A (p - 1) (m - 1) =
          (A ^ ((m - 1 : ℕ) : ℤ) : Rˣ).val * qInt A (m - 1) := by
        rcases m with _ | _ | m
        · omega
        · rw [qTwoCoeff, ite_eq_left (by omega)]; simp
        · rw [qTwoCoeff, ite_eq_right (by omega), ite_eq_left (by omega)]
      have h2 : qTwoCoeff A (p - 1) (m + 1) =
          (A ^ ((m + 1 : ℕ) : ℤ) : Rˣ).val * qInt A (m + 1) := by
        rw [qTwoCoeff, ite_eq_right (by omega), ite_eq_left (by omega)]
      have h3 : qTwoCoeff A (p - 2) m = (A ^ (m : ℤ) : Rˣ).val * qInt A m := by
        rw [qTwoCoeff, ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [h0, ite_eq_left (by omega), h1, h2, h3, ite_eq_right hexA1, ite_eq_right hexA2, add_zero]
      have hrec := congr_arg ((A ^ ((m : ℤ) - 2) : Rˣ).val * ·) (qInt_recurrence A (m - 1))
      rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega, mul_sub, add_mul,
        mul_add] at hrec
      simp only [← mul_assoc, unit_zpow_mul_val] at hrec ⊢
      have e1 : (m : ℤ) - 2 + 2 = m := by ring
      have e2 : (m : ℤ) - 2 + -2 = m - 4 := by ring
      have e3 : (-1 : ℤ) + ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
      have e4 : (-3 : ℤ) + ((m + 1 : ℕ) : ℤ) = (m : ℤ) - 2 := by push_cast; ring
      have e5 : (-4 : ℤ) + (m : ℤ) = (m : ℤ) - 4 := by ring
      rw [e1, e2] at hrec
      rw [e3, e4, e5]
      linear_combination -hrec
    · by_cases hB : 3 * m + 2 = p
      · -- Regime Δ = -2
        have hexB1 : (p - 1) % 3 = 1 ∧ m = (p - 2) / 3 := hex1.mpr hB
        have h1 : qTwoCoeff A (p - 1) (m - 1) =
            (A ^ ((m - 1 : ℕ) : ℤ) : Rˣ).val * qInt A (m - 1) := by
          rcases m with _ | _ | m
          · omega
          · rw [qTwoCoeff, ite_eq_left (by omega)]; simp
          · rw [qTwoCoeff, ite_eq_right (by omega), ite_eq_left (by omega)]
        have h2 : qTwoCoeff A (p - 1) (m + 1) =
            (A ^ ((m : ℤ) - 1) : Rˣ).val * qInt A m := by
          rw [qTwoCoeff, ite_eq_right (by omega), ite_eq_right (by omega),
            show ((p - 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega,
            show (p - 1 - (m + 1)) / 2 = m by omega]
        have h3 : qTwoCoeff A (p - 2) m = (A ^ (m : ℤ) : Rˣ).val * qInt A m := by
          rw [qTwoCoeff, ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [h0, ite_eq_left (by omega), h1, h2, h3, ite_eq_left hexB1]
        simp only [← mul_assoc, unit_zpow_mul_val]
        rw [show (-1 : ℤ) + ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 2 by omega,
          show (-3 : ℤ) + ((m : ℤ) - 1) = (m : ℤ) - 4 by ring,
          show (-4 : ℤ) + (m : ℤ) = (m : ℤ) - 4 by ring]
        have hm_succ : qInt A m = (A ^ (-2 : ℤ) : Rˣ).val * qInt A (m - 1) +
            (A ^ (2 * ((m - 1 : ℕ) : ℤ)) : Rˣ).val := by
          conv_lhs => rw [show m = m - 1 + 1 by omega, qInt_succ]
        rw [hm_succ, mul_add, mul_add]
        simp only [← mul_assoc, unit_zpow_mul_val]
        rw [show (m : ℤ) + -2 = (m : ℤ) - 2 by ring,
          show (m : ℤ) + 2 * ((m - 1 : ℕ) : ℤ) = (p : ℤ) - 4 by omega,
          show (m : ℤ) - 4 + -2 = (m : ℤ) - 6 by ring,
          show (m : ℤ) - 4 + 2 * ((m - 1 : ℕ) : ℤ) = (p : ℤ) - 8 by omega]
        ring
      · by_cases hC : 3 * m = p
        · -- Regime Δ = 0
          have hexC1 : ¬((p - 1) % 3 = 1 ∧ m = (p - 2) / 3) := by rw [hex1]; omega
          have hexC2 : (p - 1) % 3 = 2 ∧ m = p / 3 := hex2.mpr hC
          have hm2 : 2 ≤ m := by omega
          have h1 : qTwoCoeff A (p - 1) (m - 1) =
              (A ^ ((m - 1 : ℕ) : ℤ) : Rˣ).val * qInt A (m - 1) := by
            rw [qTwoCoeff, ite_eq_right (by omega), ite_eq_left (by omega)]
          have h2 : qTwoCoeff A (p - 1) (m + 1) =
              (A ^ ((m : ℤ) - 3) : Rˣ).val * qInt A (m - 1) := by
            rw [qTwoCoeff, ite_eq_right (by omega), ite_eq_right (by omega),
              show ((p - 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) = (m : ℤ) - 3 by omega,
              show (p - 1 - (m + 1)) / 2 = m - 1 by omega]
          have h3 : qTwoCoeff A (p - 2) m =
              (A ^ ((m : ℤ) - 2) : Rˣ).val * qInt A (m - 1) := by
            rw [qTwoCoeff, ite_eq_right (by omega), ite_eq_right (by omega),
              show ((p - 2 : ℕ) : ℤ) - 2 * (m : ℤ) = (m : ℤ) - 2 by omega,
              show (p - 2 - m) / 2 = m - 1 by omega]
          rw [h0, ite_eq_left (by omega), h1, h2, h3, ite_eq_right hexC1, ite_eq_left hexC2]
          have hm_succ : qInt A m = (A ^ (-2 : ℤ) : Rˣ).val * qInt A (m - 1) +
              (A ^ (2 * ((m - 1 : ℕ) : ℤ)) : Rˣ).val := by
            conv_lhs => rw [show m = m - 1 + 1 by omega, qInt_succ]
          rw [hm_succ, mul_add]
          simp only [← mul_assoc, unit_zpow_mul_val]
          rw [show (m : ℤ) + -2 = (m : ℤ) - 2 by ring,
            show (m : ℤ) + 2 * ((m - 1 : ℕ) : ℤ) = (p : ℤ) - 2 by omega,
            show (-1 : ℤ) + ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 2 by omega,
            show (-3 : ℤ) + ((m : ℤ) - 3) = (m : ℤ) - 6 by ring,
            show (-4 : ℤ) + ((m : ℤ) - 2) = (m : ℤ) - 6 by ring]
          ring
        · exact qTwoCoeff_recurrence_ge_two A hp hlt hev (by omega)

private lemma x_mul_torusCurve_m_1 (A : Rˣ) (m : ℤ) :
    torusCurve (R := R) A 1 0 * torusCurve A m 1 =
      A.val • torusCurve A (m + 1) 1 + (↑A⁻¹ : R) • torusCurve A (m - 1) 1 := by
  have h := torusCurve_mul_det_one (R := R) A (p := 1) (q := 0) (r := m) (s := 1) (by omega)
  have hdet : (1 : ℤ) * 1 - m * 0 = 1 := by ring
  rw [hdet, zpow_one, show -(1 : ℤ) = (-1 : ℤ) by rfl, zpow_neg_one, Units.smul_def,
    Units.smul_def, show (1 : ℤ) + m = m + 1 by ring, zero_add] at h
  have hneg : torusCurve (R := R) A (1 - m) (0 - 1) = torusCurve A (m - 1) 1 := by
    rw [← torusCurve_neg]
    congr 1; ring
  rw [hneg] at h
  exact h

/-- Proposition `\label{q=2}` (L626, general case $p \ge 4$):
$D\binom{p\ 0}{2\ 1} = \sum_{k=1}^{\lfloor p/3 \rfloor} A^{-(p-4k)} [k]_{A^4} \binom{p-2k}{1}_T
+ \sum_{\dots} \dots$ according to the parity of $p$. -/
theorem discrepancy_p_2_0_1 (A : Rˣ) {p : ℕ} (hp : 4 ≤ p) :
    discrepancy (R := R) A p 2 0 1 =
      (∑ k ∈ Finset.Icc 1 (p / 3),
        ((A ^ (-((p : ℤ) - 4 * (k : ℤ))) : Rˣ).val * qInt A k) •
          torusCurve A ((p : ℤ) - 2 * (k : ℤ)) 1) +
      if Even p then
        ∑ k ∈ Finset.Icc 1 ((p - 1) / 6),
          ((A ^ (2 * (k : ℤ)) : Rˣ).val * qInt A (2 * k)) • torusCurve A (2 * (k : ℤ)) 1
      else
        ∑ k ∈ Finset.Icc 1 ((p + 1) / 6),
          ((A ^ (2 * (k : ℤ) - 1) : Rˣ).val * qInt A (2 * k - 1)) •
            torusCurve A (2 * (k : ℤ) - 1) 1 := by
  have hmain : ∀ n : ℕ, 2 ≤ n →
      discrepancy (R := R) A n 2 0 1 =
        ∑ m ∈ Finset.range n, qTwoCoeff A n m • torusCurve A (m : ℤ) 1 := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | _ | _ | k
      · omega
      · omega
      · rw [show (0 + 1 + 1 : ℕ) = 2 by rfl, Nat.cast_ofNat, discrepancy_2_2_0_1,
          Finset.sum_range_succ, Finset.sum_range_one]
        simp [qTwoCoeff]
      · rw [show (0 + 1 + 1 + 1 : ℕ) = 3 by rfl, Nat.cast_ofNat, discrepancy_3_2_0_1,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp [qTwoCoeff]
      · set p₁ : ℕ := k + 3
        have hrec := discrepancy_one_recursion (R := R) A (p₁ : ℤ) 2
        have hd0 : discrepancy (R := R) A 1 0 (p₁ : ℤ) (2 - 1) = 0 :=
          discrepancy_eq_zero_of_det_le_one A (by omega)
        rw [show (p₁ : ℤ) + 1 = ((k + 4 : ℕ) : ℤ) by dsimp [p₁]; omega,
          show (p₁ : ℤ) - 1 = ((k + 2 : ℕ) : ℤ) by dsimp [p₁]; omega,
          show (2 : ℤ) + 1 = 3 by rfl, hd0, smul_zero, add_zero] at hrec
        rw [hrec, ih p₁ (by dsimp [p₁]; omega) (by dsimp [p₁]; omega),
          ih (k + 2) (by omega) (by omega), discrepancy_1_0_k_2_mul_y, discrepancy_1_0_p_3]
        rw [Finset.mul_sum, Units.smul_def, Finset.smul_sum, Units.smul_def, Finset.smul_sum]
        have hmul_terms : ∀ m ∈ Finset.range p₁,
            (A ^ (-2 : ℤ) : Rˣ).val •
              (torusCurve (R := R) A 1 0 * (qTwoCoeff A p₁ m • torusCurve A (m : ℤ) 1)) =
            ((A ^ (-1 : ℤ) : Rˣ).val * qTwoCoeff A p₁ m) • torusCurve A ((m + 1 : ℕ) : ℤ) 1 +
            ((A ^ (-3 : ℤ) : Rˣ).val * qTwoCoeff A p₁ m) • torusCurve A ((m : ℤ) - 1) 1 := by
          intro m _
          have ha1 : (A ^ (-2 : ℤ) : Rˣ).val * qTwoCoeff A p₁ m * A.val =
              (A ^ (-1 : ℤ) : Rˣ).val * qTwoCoeff A p₁ m := by
            rw [mul_right_comm, show A.val = (A ^ (1 : ℤ) : Rˣ).val by simp, unit_zpow_mul_val,
              show (-2 : ℤ) + 1 = -1 by ring]
          have ha2 : (A ^ (-2 : ℤ) : Rˣ).val * qTwoCoeff A p₁ m * (↑A⁻¹ : R) =
              (A ^ (-3 : ℤ) : Rˣ).val * qTwoCoeff A p₁ m := by
            rw [mul_right_comm, show (↑A⁻¹ : R) = (A ^ (-1 : ℤ) : Rˣ).val by simp,
              unit_zpow_mul_val, show (-2 : ℤ) + -1 = -3 by ring]
          rw [mul_smul_comm, x_mul_torusCurve_m_1, smul_add, smul_add, smul_smul, smul_smul,
            smul_smul, smul_smul, ha1, ha2]
          push_cast; rfl
        rw [Finset.sum_congr rfl hmul_terms, Finset.sum_add_distrib]
        have hzero_p1 : qTwoCoeff A p₁ 0 = 0 := by rw [qTwoCoeff, ite_eq_left (Or.inl rfl)]
        have hzero_k2 : qTwoCoeff A (k + 2) 0 = 0 := by rw [qTwoCoeff, ite_eq_left (Or.inl rfl)]
        have htop_p1 : qTwoCoeff A p₁ p₁ = 0 := by
          rw [qTwoCoeff, ite_eq_left (Or.inr (Or.inl le_rfl))]
        have htop_k2a : qTwoCoeff A (k + 2) (k + 2) = 0 := by
          rw [qTwoCoeff, ite_eq_left (Or.inr (Or.inl le_rfl))]
        have htop_k2b : qTwoCoeff A (k + 2) (k + 3) = 0 := by
          rw [qTwoCoeff, ite_eq_left (Or.inr (Or.inl (by omega)))]
        have hshift_add :
            ∑ x ∈ Finset.range p₁,
              ((A ^ (-1 : ℤ) : Rˣ).val * qTwoCoeff A p₁ x) • torusCurve A ((x + 1 : ℕ) : ℤ) 1 =
            ∑ m ∈ Finset.range (k + 3),
              ((A ^ (-1 : ℤ) : Rˣ).val * qTwoCoeff A p₁ m) •
                torusCurve A ((m + 1 : ℕ) : ℤ) 1 := rfl
        have hshift_sub :
            ∑ x ∈ Finset.range p₁,
              ((A ^ (-3 : ℤ) : Rˣ).val * qTwoCoeff A p₁ x) • torusCurve A ((x : ℤ) - 1) 1 =
            ((A ^ (-3 : ℤ) : Rˣ).val * qTwoCoeff A p₁ 1) • torusCurve A 0 1 +
            ∑ m ∈ Finset.range (k + 3),
              ((A ^ (-3 : ℤ) : Rˣ).val * qTwoCoeff A p₁ (m + 2)) •
                torusCurve A ((m + 1 : ℕ) : ℤ) 1 := by
          change ∑ x ∈ Finset.range (k + 3), _ = _
          rw [Finset.sum_range_succ' _ (k + 2), hzero_p1, mul_zero, zero_smul, add_zero,
            Finset.sum_range_succ' _ (k + 1), show ((0 + 1 : ℕ) : ℤ) - 1 = 0 by rfl, add_comm]
          congr 1
          conv_rhs =>
            rw [Finset.sum_range_succ _ (k + 2),
              show qTwoCoeff A p₁ (k + 2 + 2) = 0 by
                rw [qTwoCoeff, ite_eq_left (Or.inr (Or.inl (by dsimp [p₁]; omega)))],
              mul_zero, zero_smul, add_zero, Finset.sum_range_succ _ (k + 1),
              show qTwoCoeff A p₁ (k + 1 + 2) = 0 from htop_p1, mul_zero, zero_smul, add_zero]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [show m + 1 + 1 = m + 2 by omega]
          congr 2; omega
        have hshift_k2 :
            ∑ x ∈ Finset.range (k + 2),
              (A ^ (-2 * (2 : ℤ)) : Rˣ).val •
                (qTwoCoeff A (k + 2) x • torusCurve A (x : ℤ) 1) =
            ∑ m ∈ Finset.range (k + 3),
              ((A ^ (-4 : ℤ) : Rˣ).val * qTwoCoeff A (k + 2) (m + 1)) •
                torusCurve A ((m + 1 : ℕ) : ℤ) 1 := by
          rw [Finset.sum_range_succ' _ (k + 1), hzero_k2, zero_smul, smul_zero, add_zero]
          conv_rhs =>
            rw [Finset.sum_range_succ _ (k + 2), htop_k2b, mul_zero, zero_smul, add_zero,
              Finset.sum_range_succ _ (k + 1), htop_k2a, mul_zero, zero_smul, add_zero]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [smul_smul, show (-2 : ℤ) * 2 = -4 by ring]
        have hy_cancel :
            ((A ^ (-3 : ℤ) : Rˣ).val * qTwoCoeff A p₁ 1) • torusCurve (R := R) A 0 1 -
            (A ^ (-2 : ℤ) : Rˣ) • (if Even (p₁ : ℤ) then 0 else torusCurve A 0 1) = 0 := by
          rw [qTwoCoeff_one_odd A (by dsimp [p₁]; omega), Units.smul_def]
          by_cases hodd : Odd p₁
          · have hnot_ev : ¬Even (p₁ : ℤ) := by
              rw [Int.even_natCast]; exact Nat.not_even_iff_odd.mpr hodd
            rw [ite_eq_left hodd, ite_eq_right hnot_ev, show A.val = (A ^ (1 : ℤ) : Rˣ).val by simp,
              unit_zpow_mul_val, show (-3 : ℤ) + 1 = -2 by ring, sub_self]
          · have hev : Even (p₁ : ℤ) := by
              rw [Int.even_natCast]; exact Nat.not_odd_iff_even.mp hodd
            rw [ite_eq_right hodd, ite_eq_left hev, mul_zero, zero_smul, smul_zero, sub_self]
        have hmod3 :
            (A ^ ((p₁ : ℤ) - 2) : Rˣ) •
              (if (p₁ : ℤ) % 3 = 0 then (0 : PuncturedTorusSkein R A)
                else if (p₁ : ℤ) % 3 = 1 then (↑A⁻¹ : R) • torusCurve A (((p₁ : ℤ) - 1) / 3) 1
                else A.val • torusCurve A (((p₁ : ℤ) + 1) / 3) 1) =
            ∑ m ∈ Finset.range (k + 3),
              (if (k + 4 - 1) % 3 = 1 ∧ m + 1 = (k + 4 - 2) / 3 then
                (A ^ (((k + 4 : ℕ) : ℤ) - 4) : Rˣ).val
              else if (k + 4 - 1) % 3 = 2 ∧ m + 1 = (k + 4) / 3 then
                (A ^ (((k + 4 : ℕ) : ℤ) - 2) : Rˣ).val
              else (0 : R)) • torusCurve A ((m + 1 : ℕ) : ℤ) 1 := by
          have hp₁_def : k + 4 - 1 = p₁ := rfl
          have hmod_cases : p₁ % 3 = 0 ∨ p₁ % 3 = 1 ∨ p₁ % 3 = 2 := by omega
          rcases hmod_cases with hc0 | hc1 | hc2
          · have hc0z : (p₁ : ℤ) % 3 = 0 := by exact_mod_cast hc0
            rw [ite_eq_left hc0z, smul_zero, eq_comm]
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            rw [hp₁_def, ite_eq_right (by omega), ite_eq_right (by omega), zero_smul]
          · have hc0z : (p₁ : ℤ) % 3 ≠ 0 := by omega
            have hc1z : (p₁ : ℤ) % 3 = 1 := by exact_mod_cast hc1
            rw [ite_eq_right hc0z, ite_eq_left hc1z, Units.smul_def, smul_smul,
              show (↑A⁻¹ : R) = (A ^ (-1 : ℤ) : Rˣ).val by simp, unit_zpow_mul_val,
              show (p₁ : ℤ) - 2 + -1 = ((k + 4 : ℕ) : ℤ) - 4 by dsimp [p₁]; omega]
            set m₀ : ℕ := (k + 4 - 2) / 3 - 1
            have hm₀_mem : m₀ ∈ Finset.range (k + 3) := by
              rw [Finset.mem_range]; dsimp [m₀, p₁] at *; omega
            rw [eq_comm, Finset.sum_eq_single m₀]
            · rw [hp₁_def, ite_eq_left ⟨hc1, by dsimp [m₀, p₁] at *; omega⟩]
              congr 2; dsimp [m₀, p₁] at *; omega
            · intro m _ hne
              rw [hp₁_def, ite_eq_right (by dsimp [m₀, p₁] at *; omega),
                ite_eq_right (by omega), zero_smul]
            · intro hnot; exact absurd hm₀_mem hnot
          · have hc0z : (p₁ : ℤ) % 3 ≠ 0 := by omega
            have hc1z : (p₁ : ℤ) % 3 ≠ 1 := by omega
            rw [ite_eq_right hc0z, ite_eq_right hc1z, Units.smul_def, smul_smul,
              show A.val = (A ^ (1 : ℤ) : Rˣ).val by simp, unit_zpow_mul_val,
              show (p₁ : ℤ) - 2 + 1 = ((k + 4 : ℕ) : ℤ) - 2 by dsimp [p₁]; omega]
            set m₀ : ℕ := (k + 4) / 3 - 1
            have hm₀_mem : m₀ ∈ Finset.range (k + 3) := by
              rw [Finset.mem_range]; dsimp [m₀, p₁] at *; omega
            rw [eq_comm, Finset.sum_eq_single m₀]
            · rw [hp₁_def, ite_eq_right (by omega),
                ite_eq_left ⟨hc2, by dsimp [m₀, p₁] at *; omega⟩]
              congr 2; dsimp [m₀, p₁] at *; omega
            · intro m _ hne
              rw [hp₁_def, ite_eq_right (by omega),
                ite_eq_right (by dsimp [m₀, p₁] at *; omega), zero_smul]
            · intro hnot; exact absurd hm₀_mem hnot
        rw [hshift_add, hshift_sub, hshift_k2, hmod3]
        have hy_rearr :
            (∑ m ∈ Finset.range (k + 3),
                ((A ^ (-1 : ℤ) : Rˣ).val * qTwoCoeff A p₁ m) •
                  torusCurve (R := R) A ((m + 1 : ℕ) : ℤ) 1 +
              (((A ^ (-3 : ℤ) : Rˣ).val * qTwoCoeff A p₁ 1) • torusCurve A 0 1 +
                ∑ m ∈ Finset.range (k + 3),
                  ((A ^ (-3 : ℤ) : Rˣ).val * qTwoCoeff A p₁ (m + 2)) •
                    torusCurve A ((m + 1 : ℕ) : ℤ) 1) -
              ∑ m ∈ Finset.range (k + 3),
                ((A ^ (-4 : ℤ) : Rˣ).val * qTwoCoeff A (k + 2) (m + 1)) •
                  torusCurve A ((m + 1 : ℕ) : ℤ) 1 -
              (A ^ (-2 : ℤ) : Rˣ) • (if Even (p₁ : ℤ) then 0 else torusCurve A 0 1)) =
            (∑ m ∈ Finset.range (k + 3),
                ((A ^ (-1 : ℤ) : Rˣ).val * qTwoCoeff A p₁ m) •
                  torusCurve A ((m + 1 : ℕ) : ℤ) 1 +
              ∑ m ∈ Finset.range (k + 3),
                ((A ^ (-3 : ℤ) : Rˣ).val * qTwoCoeff A p₁ (m + 2)) •
                  torusCurve A ((m + 1 : ℕ) : ℤ) 1 -
              ∑ m ∈ Finset.range (k + 3),
                ((A ^ (-4 : ℤ) : Rˣ).val * qTwoCoeff A (k + 2) (m + 1)) •
                  torusCurve A ((m + 1 : ℕ) : ℤ) 1) +
            (((A ^ (-3 : ℤ) : Rˣ).val * qTwoCoeff A p₁ 1) • torusCurve A 0 1 -
              (A ^ (-2 : ℤ) : Rˣ) • (if Even (p₁ : ℤ) then 0 else torusCurve A 0 1)) := by
          abel
        rw [hy_rearr, hy_cancel, add_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        conv_rhs =>
          rw [Finset.sum_range_succ' _ (k + 3), qTwoCoeff, ite_eq_left (Or.inl rfl), zero_smul,
            add_zero]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← add_smul, ← sub_smul, ← add_smul]
        congr 1
        exact (qTwoCoeff_recurrence A (p := k + 4) (m := m + 1) (by omega) (by omega)).symm
  exact (hmain p (by omega)).trans (qTwoFormula_eq_sum_range A (by omega)).symm


end Papers.arxiv_2405_20159
