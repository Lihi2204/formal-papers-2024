module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shou-Jyun Zou, "Moving frame and spin field
   representations of submanifolds in flat space", arXiv:2406.12855 (v1),
   https://arxiv.org/abs/2406.12855v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12855.AnsatzCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Type 1 Spin Field Ansatz Solutions (Section 3.1)

This module formalizes Section 3.1 of Shou-Jyun Zou, *Moving frame and spin field representations
of submanifolds in flat space*, proving both the existence theorem and the unique coefficient
extraction theorem for Type 1 spin fields $\psi = f + \sum_{\mu=0}^3 f^{\mu 5} \hat{e}_\mu
\hat{e}_5$, together with a non-degenerate curved witness.

## Main declarations

- `type1SpinField`, `type1Extrinsic`, `type1Connection`: the Type 1 spin field ansatz, its
  induced extrinsic curvature $H_\alpha{}^{\mu 5} = 2 f^2 \partial_\alpha(f^{\mu 5}/f)$, and its
  tangent spin connection $\omega_\alpha{}^{\mu\nu} = f^{-1}(H_{\alpha}{}^{\mu}{}_5 f^{\nu 5} -
  H_\alpha{}^{\nu}{}_5 f^{\mu 5})$.
- `reverse_type1SpinField_mul_self`, `type1SpinField_isSpinField`: norm identity and spin-field
  verification.
- `type1SpinField_solves_killingSpinEq`: constructive proof that normalized differentiable Type 1
  spin fields solve the Killing spin field equation with $A = 0$.
- `type1SpinField_killing_coefficients`: component extraction showing $(H, \omega, A)$ are
  uniquely forced to equal `(type1Extrinsic, type1Connection, 0)`.
- `type1SpinField_nonvacuity`: unconditional non-degenerate witness on an open neighborhood with
  non-constant $f, f_5$ and non-vanishing $H$ and $\omega$.

## Source correspondence

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`
  Section 3.1 (`eq:type_a_spin_field`–`eq:connection_in_terms_of_extrinsic_curvature`),
  `arXiv:2406.12855v1`.

## Formalization notes

None in Section 3.1.
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators
open CliffordAlgebra

public section

private theorem sum_univ_congr {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    {f g : ι → M} (h : ∀ i, f i = g i) : ∑ i : ι, f i = ∑ i : ι, g i :=
  Finset.sum_congr rfl fun i _ ↦ h i

private theorem sum_pair_antidiag_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (g : ι → ι → ℝ) :
    (∑ a : ι, ∑ b : ι, g a b *
      (if a = i ∧ b = j then (1 : ℝ) else if a = j ∧ b = i then -1 else 0)) =
    g i j - g j i := by
  simpa [smul_eq_mul, mul_comm] using ansatzSumPairAntidiagSmul hij g

/-! ### Type 1 Spin Field Ansatz (Section 3.1) -/

/-- Type 1 spin field ansatz $\psi = f + \sum_{\mu=0}^3 f^{\mu 5} \hat{e}_\mu \hat{e}_5$ in
$Cl_{1,9}$ (`normalIdx 1` corresponds to ambient index $5$). -/
noncomputable def type1SpinField (f : ℝ) (f5 : Fin 4 → ℝ) : Cl19 :=
  algebraMap ℝ Cl19 f + ∑ mu : Fin 4, f5 mu • (eHat (tangentIdx mu) * eHat (normalIdx 1))

/-- Defining formula for `type1SpinField`. -/
theorem type1SpinField_def (f : ℝ) (f5 : Fin 4 → ℝ) :
    type1SpinField f f5 = algebraMap ℝ Cl19 f +
        ∑ mu : Fin 4, f5 mu • (eHat (tangentIdx mu) * eHat (normalIdx 1)) := by
  unfold type1SpinField; rfl

/-- Spinor norm identity $\tilde{\psi}\psi = f^2 + \sum_{\mu=0}^3 \eta_{\mu\mu} (f^{\mu 5})^2$
for a Type 1 spin field. -/
theorem reverse_type1SpinField_mul_self (f : ℝ) (f5 : Fin 4 → ℝ) :
    reverse (type1SpinField f f5) * type1SpinField f f5 =
      algebraMap ℝ Cl19 (f ^ 2 + ∑ mu : Fin 4, eta (tangentIdx mu) * f5 mu ^ 2) := by
  rw [type1SpinField_def, map_add, reverse.commutes, map_sum]
  have hrev : ∀ mu : Fin 4, reverse (f5 mu • (eHat (tangentIdx mu) * eHat (normalIdx 1))) =
        -(f5 mu • (eHat (tangentIdx mu) * eHat (normalIdx 1))) := fun mu ↦ by
    rw [map_smul, reverse_eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx mu 1), smul_neg]
  simp only [hrev, Finset.sum_neg_distrib]
  set B : Cl19 := ∑ mu : Fin 4, f5 mu • (eHat (tangentIdx mu) * eHat (normalIdx 1))
  have hu1 : eHat (normalIdx 1) * eHat (normalIdx 1) = 1 := by
    rw [eHat_mul_self, eta_normalIdx, map_one]
  have hmul : B * B = -algebraMap ℝ Cl19 (∑ mu : Fin 4, eta (tangentIdx mu) * f5 mu * f5 mu) -
        (1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
          (f5 mu * f5 nu - f5 nu * f5 mu) • (eHat (tangentIdx mu) * eHat (tangentIdx nu)) := by
    have hswap : B = ∑ mu : Fin 4, (-f5 mu) • (eHat (normalIdx 1) * eHat (tangentIdx mu)) :=
      sum_univ_congr fun mu ↦ by
        rw [eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx mu 1), smul_neg, neg_smul]
    rw [hswap, ansatzBivectorMulBivector hu1
      (fun mu ↦ eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx mu 1))
      (fun mu ↦ eHat_mul_self _)
      (fun mu nu hne ↦ eHat_mul_eHat_of_ne (tangentIdx_inj.ne.mpr hne))]
    simp [neg_mul, mul_neg]
  have h0 : ∀ mu nu : Fin 4, f5 mu * f5 nu - f5 nu * f5 mu = 0 := fun mu nu ↦
    sub_eq_zero.mpr (mul_comm _ _)
  rw [ansatzScalarSubMulScalarAdd, hmul]
  simp only [h0, zero_smul, Finset.sum_const_zero, smul_zero, sub_zero, sub_neg_eq_add, ← map_add,
    sq]
  congr 2; exact sum_univ_congr fun mu ↦ by ring

/-- A normalized Type 1 spin field is an even-grade vector-preserving `IsSpinField`. -/
theorem type1SpinField_isSpinField {U : Set (Fin 4 → ℝ)}
    {f : (Fin 4 → ℝ) → ℝ} {f5 : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hnorm : ∀ x ∈ U, (f x) ^ 2 + ∑ mu : Fin 4, eta (tangentIdx mu) * (f5 x mu) ^ 2 = 1) :
    IsSpinField U (fun x ↦ type1SpinField (f x) (f5 x)) := by
  refine ansatzIsSpinFieldOfScalarAddIotaMulIota (f := f)
    (a := fun x ↦ ∑ mu : Fin 4, f5 x mu • Pi.single (tangentIdx mu) 1)
    (b := fun _ ↦ Pi.single (normalIdx 1) 1) ?_ ?_ ?_
  · intro x _; rw [type1SpinField_def, map_sum, Finset.sum_mul]; congr 1
    exact sum_univ_congr fun mu ↦ by
      rw [map_smul, eHat_def, eHat_def, Algebra.smul_mul_assoc]
  · intro x _
    exact ansatzIsOrthoSumSingleLeft (f5 x) tangentIdx (normalIdx 1)
      fun mu ↦ tangentIdx_ne_normalIdx mu 1
  · intro x hx; rw [reverse_type1SpinField_mul_self, hnorm x hx, map_one]

/-- Extrinsic curvature $H_\alpha{}^{\mu i}$ induced by a Type 1 spin field:
$H_\alpha{}^{\mu 5} = 2 f^2 \partial_\alpha(f^{\mu 5}/f)$ and $H_\alpha{}^{\mu i} = 0$ for
$i \neq 5$. -/
noncomputable def type1Extrinsic (f : (Fin 4 → ℝ) → ℝ) (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (alpha mu : Fin 4) (i : Fin 6) : ℝ :=
  if i = 1 then 2 * (f x) ^ 2 * fderiv ℝ (fun y ↦ f5 y mu / f y) x (Pi.single alpha 1) else 0

/-- Defining formula for `type1Extrinsic`. -/
theorem type1Extrinsic_def (f : (Fin 4 → ℝ) → ℝ) (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (alpha mu : Fin 4) (i : Fin 6) :
    type1Extrinsic f f5 x alpha mu i =
      if i = 1 then 2 * (f x) ^ 2 * fderiv ℝ (fun y ↦ f5 y mu / f y) x (Pi.single alpha 1)
      else 0 := by
  unfold type1Extrinsic; rfl

/-- Tangent spin connection $\omega_\alpha{}^{\mu\nu} =
\frac{1}{f}(H_{\alpha}{}^{\mu}{}_5 f^{\nu 5} - H_\alpha{}^{\nu}{}_5 f^{\mu 5})$ induced by a
Type 1 spin field (where $\eta_{55} = 1$, so $H_\alpha{}^{\mu}{}_5 = H_\alpha{}^{\mu 5}$). -/
noncomputable def type1Connection (f : (Fin 4 → ℝ) → ℝ) (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (alpha mu nu : Fin 4) : ℝ :=
  (1 / f x) * (type1Extrinsic f f5 x alpha mu 1 * f5 x nu -
    type1Extrinsic f f5 x alpha nu 1 * f5 x mu)

/-- Defining formula for `type1Connection`. -/
theorem type1Connection_def (f : (Fin 4 → ℝ) → ℝ) (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (alpha mu nu : Fin 4) :
    type1Connection f f5 x alpha mu nu =
      (1 / f x) * (type1Extrinsic f f5 x alpha mu 1 * f5 x nu -
        type1Extrinsic f f5 x alpha nu 1 * f5 x mu) := by
  unfold type1Connection; rfl

/-- Type 1 Existence Theorem (Section 3.1): every normalized differentiable Type 1 spin field
with $f \neq 0$ on an open set $U$ is an `IsSpinField` solving the Killing spin field equation
with `type1Connection`, `type1Extrinsic`, and $A = 0$. -/
theorem type1SpinField_solves_killingSpinEq {U : Set (Fin 4 → ℝ)} (hU : IsOpen U)
    {f : (Fin 4 → ℝ) → ℝ} {f5 : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hf5 : ∀ x ∈ U, ∀ mu : Fin 4, DifferentiableAt ℝ (fun y ↦ f5 y mu) x)
    (hf_ne : ∀ x ∈ U, f x ≠ 0)
    (hnorm : ∀ x ∈ U, (f x) ^ 2 + ∑ mu : Fin 4, eta (tangentIdx mu) * (f5 x mu) ^ 2 = 1) :
    IsSpinField U (fun x ↦ type1SpinField (f x) (f5 x)) ∧
      SatisfiesKillingSpinEq U (fun x ↦ type1SpinField (f x) (f5 x))
        (type1Connection f f5) (type1Extrinsic f f5) 0 := by
  refine ⟨type1SpinField_isSpinField hnorm, ?_⟩; rw [satisfiesKillingSpinEq_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx alpha ↦ ?_⟩
  · simp only [type1SpinField_def]
    exact ansatzDifferentiableClAtAdd (ansatzDifferentiableClAtAlgebraMap (hf x hx))
      (ansatzDifferentiableClAtSum Finset.univ fun mu _ ↦
        ansatzDifferentiableClAtSmulConst _ (hf5 x hx mu))
  · have hfn : f x ≠ 0 := hf_ne x hx
    have hH1 : ∀ mu : Fin 4, type1Extrinsic f f5 x alpha mu 1 =
        2 * (f x * fderiv ℝ (fun y ↦ f5 y mu) x (Pi.single alpha 1) -
          f5 x mu * fderiv ℝ f x (Pi.single alpha 1)) := fun mu ↦ by
      simp only [type1Extrinsic_def, ↓reduceIte,
        ansatzFderivDivSingle alpha (hf5 x hx mu) (hf x hx) hfn]
      field_simp [hfn]
    have hkb : killingBivector (type1Connection f f5) (type1Extrinsic f f5) 0 x alpha =
        ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
          ((1 / f x) * ((-type1Extrinsic f f5 x alpha mu 1) * (-f5 x nu) -
            (-type1Extrinsic f f5 x alpha nu 1) * (-f5 x mu))) •
            (eHat (tangentIdx mu) * eHat (tangentIdx nu))) +
        ((1 / 2 : ℝ) • ∑ mu : Fin 4, (-type1Extrinsic f f5 x alpha mu 1) •
          (eHat (normalIdx 1) * eHat (tangentIdx mu))) := by
      rw [killingBivector_def]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero, add_zero]; congr 1
      · congr 1; exact sum_univ_congr fun mu ↦ sum_univ_congr fun nu ↦ by
          simp only [type1Connection_def]; congr 1; ring
      · congr 1; refine sum_univ_congr fun mu ↦ ?_
        rw [Finset.sum_eq_single (1 : Fin 6)]
        · rw [eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx mu 1), smul_neg, neg_smul]
        · intro i _ hi; simp [type1Extrinsic_def, hi]
        · intro h1; exact absurd (Finset.mem_univ _) h1
    have hu1 : eHat (normalIdx 1) * eHat (normalIdx 1) = 1 := by
      rw [eHat_mul_self, eta_normalIdx, map_one]
    have hmain := ansatzKillingRhsEq hu1
      (fun mu ↦ eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx mu 1))
      (fun mu ↦ eHat_mul_self _)
      (fun mu nu hne ↦ eHat_mul_eHat_of_ne (tangentIdx_inj.ne.mpr hne))
      (f := f x) (df := fderiv ℝ f x (Pi.single alpha 1))
      (g := fun mu ↦ -f5 x mu)
      (dg := fun mu ↦ -fderiv ℝ (fun y ↦ f5 y mu) x (Pi.single alpha 1))
      (H := fun mu ↦ -type1Extrinsic f f5 x alpha mu 1) hfn
      (by simpa [neg_sq] using hnorm x hx) (fun mu ↦ by rw [hH1 mu]; ring)
      (by simpa [neg_mul, mul_neg, neg_neg] using
        ansatzFderivNormSumEqZero hU hf hf5 hnorm hx alpha)
    have hflip : ∀ (r : ℝ) (c : Fin 4 → ℝ),
        algebraMap ℝ Cl19 r + ∑ mu : Fin 4, c mu • (eHat (tangentIdx mu) * eHat (normalIdx 1)) =
        algebraMap ℝ Cl19 r +
          ∑ mu : Fin 4, (-c mu) • (eHat (normalIdx 1) * eHat (tangentIdx mu)) := fun r c ↦ by
      congr 1; exact sum_univ_congr fun mu ↦ by
        rw [eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx mu 1), smul_neg, neg_smul]
    simp only [type1SpinField_def]
    rw [ansatzPartialClScalarAddSumSmul _ (hf x hx) (hf5 x hx) alpha, hkb, hflip (f x) (f5 x),
      hflip (fderiv ℝ f x (Pi.single alpha 1)) _]
    exact hmain.symm

/-! ### Type 1 Coefficient Extraction (Section 3.1, eqs. 438–471) -/

private theorem multivectorCoords_eHat_mul_eHat_eq_zero_of_card_ne_two
    {s : Finset (Fin 10)} (hs : s.card ≠ 2) {I J : Fin 10} (hIJ : I ≠ J) :
    multivectorCoords (eHat I * eHat J) s = 0 := by
  rcases lt_trichotomy I J with hlt | rfl | hgt
  · rw [ansatzMultivectorCoordsEHatMulEHatOfLt hlt, Pi.single_eq_of_ne]
    intro h; rw [h, Finset.card_pair hIJ] at hs; exact hs rfl
  · exact absurd rfl hIJ
  · rw [eHat_mul_eHat_of_ne hIJ, map_neg, Pi.neg_apply,
      ansatzMultivectorCoordsEHatMulEHatOfLt hgt, Pi.single_eq_of_ne, neg_zero]
    intro h; rw [h, Finset.card_pair hIJ.symm] at hs; exact hs rfl

private theorem multivectorCoords_eHat_mul_eHat_pair
    {A B : Fin 10} (hAB : A < B) (I J : Fin 10) :
    multivectorCoords (eHat I * eHat J) {A, B} =
      if I = A ∧ J = B then 1 else if I = B ∧ J = A then -1 else 0 := by
  have hneq_set : ∀ {X Y : Fin 10}, ¬(X = A ∧ Y = B) → ¬(X = B ∧ Y = A) →
      ({A, B} : Finset (Fin 10)) ≠ {X, Y} := by
    intro X Y h1 h2 heq
    have hmem : ∀ Z, Z ∈ ({A, B} : Finset (Fin 10)) → Z = X ∨ Z = Y := fun Z hZ ↦
      Finset.mem_insert.mp (heq ▸ hZ) |>.imp_right Finset.mem_singleton.mp
    have hmem' : ∀ Z, Z ∈ ({X, Y} : Finset (Fin 10)) → Z = A ∨ Z = B := fun Z hZ ↦
      Finset.mem_insert.mp (heq.symm ▸ hZ) |>.imp_right Finset.mem_singleton.mp
    rcases hmem' X (Finset.mem_insert_self _ _) with rfl | rfl <;>
      rcases hmem' Y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with rfl | rfl
    · exact hAB.ne ((hmem B (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
        id id).symm
    · exact h1 ⟨rfl, rfl⟩
    · exact h2 ⟨rfl, rfl⟩
    · exact hAB.ne ((hmem A (Finset.mem_insert_self _ _)).elim id id)
  by_cases hIJ : I = J
  · subst hIJ
    have h1 : ¬(I = A ∧ I = B) := fun ⟨h1, h2⟩ ↦ hAB.ne (h1.symm.trans h2)
    have h2 : ¬(I = B ∧ I = A) := fun ⟨h1, h2⟩ ↦ hAB.ne (h2.symm.trans h1)
    simp [h1, h2, eHat_mul_self, Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply,
      ansatzMultivectorCoordsOne]
  · rcases lt_trichotomy I J with hlt | rfl | hgt
    · rw [ansatzMultivectorCoordsEHatMulEHatOfLt hlt, Pi.single_apply]
      have hp2 : ¬(I = B ∧ J = A) := by rintro ⟨rfl, rfl⟩; exact hAB.asymm hlt
      by_cases hp1 : I = A ∧ J = B
      · simp [hp1]
      · simp [hp1, hp2, hneq_set hp1 hp2]
    · exact absurd rfl hIJ
    · rw [eHat_mul_eHat_of_ne hIJ, map_neg, Pi.neg_apply,
        ansatzMultivectorCoordsEHatMulEHatOfLt hgt, Pi.single_apply]
      have hp1 : ¬(I = A ∧ J = B) := by rintro ⟨rfl, rfl⟩; exact hAB.asymm hgt
      by_cases hp2 : I = B ∧ J = A
      · obtain ⟨rfl, rfl⟩ := hp2; simp [hp1]
      · have hne : ({A, B} : Finset (Fin 10)) ≠ {J, I} := fun h ↦
          hneq_set hp1 hp2 (h.trans (Finset.pair_comm J I))
        simp [hp1, hp2, hne]

private theorem multivectorCoords_eHat_quad_eq_zero_of_card_ne_four
    {s : Finset (Fin 10)} (hs : s.card ≠ 4) {a b c d : Fin 10}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    multivectorCoords (eHat a * eHat b * eHat c * eHat d) s = 0 := by
  let inv : Fin 10 → Fin 10 → Fin 10 → Fin 10 → ℕ := fun p q r u ↦
    (if q < p then 1 else 0) + (if r < p then 1 else 0) + (if u < p then 1 else 0) +
    (if r < q then 1 else 0) + (if u < q then 1 else 0) + (if u < r then 1 else 0)
  suffices hmain : ∀ (n : ℕ) (p q r u : Fin 10),
      p ≠ q → p ≠ r → p ≠ u → q ≠ r → q ≠ u → r ≠ u → inv p q r u = n →
      multivectorCoords (eHat p * eHat q * eHat r * eHat u) s = 0 from
    hmain (inv a b c d) a b c d hab hac had hbc hbd hcd rfl
  intro n; induction n with
  | zero =>
    intro p q r u hpq hpr hpu hqr hqu hru hinv
    have hzero : ∀ {x y : Fin 10}, x ≠ y → (if y < x then 1 else 0) = 0 → x < y :=
      fun hne h ↦ lt_of_le_of_ne (not_lt.mp fun hlt ↦ by simp [hlt] at h) hne
    have h1 : p < q := hzero hpq (by dsimp only [inv] at hinv; omega)
    have h2 : q < r := hzero hqr (by dsimp only [inv] at hinv; omega)
    have h3 : r < u := hzero hru (by dsimp only [inv] at hinv; omega)
    rw [ansatzMultivectorCoordsEHatQuadOfLt h1 h2 h3, Pi.single_eq_of_ne]; intro h
    have hcard : ({p, q, r, u} : Finset (Fin 10)).card = 4 := by
      simp [hpq, hpr, hpu, hqr, hqu, hru]
    rw [h, hcard] at hs; exact hs rfl
  | succ n ih =>
    intro p q r u hpq hpr hpu hqr hqu hru hinv
    by_cases hqp : q < p
    · have hswap : eHat p * eHat q * eHat r * eHat u = -(eHat q * eHat p * eHat r * eHat u) := by
        rw [eHat_mul_eHat_of_ne hpq, neg_mul, neg_mul]
      rw [hswap, map_neg, Pi.neg_apply, neg_eq_zero]
      exact ih q p r u hpq.symm hqr hqu hpr hpu hru (by
        have : ¬(p < q) := hqp.asymm; dsimp only [inv] at hinv ⊢
        simp only [hqp, this, ↓reduceIte] at hinv ⊢; omega)
    · by_cases hrq : r < q
      · have hswap : eHat p * eHat q * eHat r * eHat u =
            -(eHat p * eHat r * eHat q * eHat u) := by
          rw [mul_assoc (eHat p), eHat_mul_eHat_of_ne hqr, mul_neg, neg_mul, ← mul_assoc (eHat p)]
        rw [hswap, map_neg, Pi.neg_apply, neg_eq_zero]
        exact ih p r q u hpr hpq hpu hqr.symm hru hqu (by
          have : ¬(q < r) := hrq.asymm; dsimp only [inv] at hinv ⊢
          simp only [hrq, this, ↓reduceIte] at hinv ⊢; omega)
      · have hur : u < r := by
          by_contra h
          have : (if q < p then 1 else 0) + (if r < p then 1 else 0) + (if u < p then 1 else 0) +
              (if r < q then 1 else 0) + (if u < q then 1 else 0) + (if u < r then 1 else 0) =
              n + 1 := hinv
          have hpq' : p < q := lt_of_le_of_ne (not_lt.mp hqp) hpq
          have hqr' : q < r := lt_of_le_of_ne (not_lt.mp hrq) hqr
          have hru' : r < u := lt_of_le_of_ne (not_lt.mp h) hru
          simp [hqp, hrq, h, (hpq'.trans hqr').asymm, ((hpq'.trans hqr').trans hru').asymm,
            (hqr'.trans hru').asymm] at this
        have hswap : eHat p * eHat q * eHat r * eHat u =
            -(eHat p * eHat q * eHat u * eHat r) := by
          rw [mul_assoc (eHat p * eHat q), eHat_mul_eHat_of_ne hru, mul_neg,
            ← mul_assoc (eHat p * eHat q)]
        rw [hswap, map_neg, Pi.neg_apply, neg_eq_zero]
        exact ih p q u r hpq hpu hpr hqu hqr hru.symm (by
          have : ¬(r < u) := hur.asymm; dsimp only [inv] at hinv ⊢
          simp only [hur, this, ↓reduceIte] at hinv ⊢; omega)

private theorem sum_fin4_fin_pair_eq {α : Type*} [DecidableEq α] (s : Finset α)
    (mu : Fin 4) {i : α} (hi : i ∈ s) (g : Fin 4 → α → ℝ) :
    (∑ rho : Fin 4, ∑ j ∈ s, g rho j * (if rho = mu ∧ j = i then (1 : ℝ) else 0)) = g mu i := by
  rw [Finset.sum_eq_single mu]
  · simp [Finset.sum_ite_eq', hi]
  · intro rho _ hrho; simp [hrho]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem eHat_mul_cancel_mid (x y : Cl19) (I : Fin 10) :
    (x * eHat I) * (eHat I * y) = eta I • (x * y) := by
  rw [mul_assoc, ← mul_assoc (eHat I), eHat_mul_self, Algebra.algebraMap_eq_smul_one,
    Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm]

private theorem eHat_swap_mid (x y : Cl19) {I J : Fin 10} (hIJ : I ≠ J) :
    x * eHat I * eHat J * y = -(x * eHat J * eHat I * y) := by
  rw [mul_assoc x, eHat_mul_eHat_of_ne hIJ, mul_neg, neg_mul, ← mul_assoc]

private theorem killingBivector_mul_type1_coords
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i)
    (f : ℝ) (f5 : Fin 4 → ℝ) (x : Fin 4 → ℝ) (alpha : Fin 4)
    {s : Finset (Fin 10)} (hs : s.card ≤ 2) :
    multivectorCoords (killingBivector omega H A x alpha * type1SpinField f f5) s =
      (if s = ∅ then -(1 / 2 : ℝ) * ∑ mu : Fin 4, eta (tangentIdx mu) * H x alpha mu 1 * f5 mu
        else 0) + (1 / 4 : ℝ) * ∑ mu : Fin 4, ∑ nu : Fin 4, omega x alpha mu nu * f *
          multivectorCoords (eHat (tangentIdx mu) * eHat (tangentIdx nu)) s +
      (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ i : Fin 6, H x alpha mu i * f *
          multivectorCoords (eHat (tangentIdx mu) * eHat (normalIdx i)) s +
      (1 / 4 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, A x alpha i j * f *
          multivectorCoords (eHat (normalIdx i) * eHat (normalIdx j)) s +
      (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ sigma : Fin 4,
        eta (tangentIdx sigma) * omega x alpha mu sigma * f5 sigma *
          multivectorCoords (eHat (tangentIdx mu) * eHat (normalIdx 1)) s -
      (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ sigma ∈ Finset.univ.erase mu, H x alpha mu 1 * f5 sigma *
          multivectorCoords (eHat (tangentIdx mu) * eHat (tangentIdx sigma)) s +
      (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ i ∈ Finset.univ.erase (1 : Fin 6),
        eta (tangentIdx mu) * H x alpha mu i * f5 mu *
          multivectorCoords (eHat (normalIdx 1) * eHat (normalIdx i)) s -
      (1 / 2 : ℝ) * ∑ sigma : Fin 4, ∑ i ∈ Finset.univ.erase (1 : Fin 6),
        A x alpha 1 i * f5 sigma *
          multivectorCoords (eHat (tangentIdx sigma) * eHat (normalIdx i)) s := by
  have hs4 : s.card ≠ 4 := by omega
  rw [killingBivector_def, type1SpinField_def]
  simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, Algebra.algebraMap_eq_smul_one, mul_one, map_add, map_sum, map_smul,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hb4 : (∑ sigma : Fin 4, ∑ mu : Fin 4, ∑ nu : Fin 4,
        f5 sigma * (1 / 4 * (omega x alpha mu nu *
          multivectorCoords (eHat (tangentIdx mu) * eHat (tangentIdx nu) *
            (eHat (tangentIdx sigma) * eHat (normalIdx 1))) s))) =
      (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ sigma : Fin 4,
        eta (tangentIdx sigma) * omega x alpha mu sigma * f5 sigma *
          multivectorCoords (eHat (tangentIdx mu) * eHat (normalIdx 1)) s := by
    let g : Fin 4 → Fin 4 → ℝ := fun a b ↦ (1 / 4 : ℝ) * (eta (tangentIdx b) *
      omega x alpha a b * f5 b * multivectorCoords (eHat (tangentIdx a) * eHat (normalIdx 1)) s)
    have hterm : ∀ mu nu sigma : Fin 4, f5 sigma * (1 / 4 * (omega x alpha mu nu *
          multivectorCoords (eHat (tangentIdx mu) * eHat (tangentIdx nu) *
            (eHat (tangentIdx sigma) * eHat (normalIdx 1))) s)) =
        if sigma = nu then g mu nu else if sigma = mu then g nu mu else 0 := fun mu nu sigma ↦ by
      by_cases hmunu : mu = nu
      · subst hmunu; have h0 : omega x alpha mu mu = 0 := by linarith [homega x alpha mu mu]
        simp [g, h0]
      · by_cases hsn : sigma = nu
        · subst hsn; simp only [g, ↓reduceIte]; rw [eHat_mul_cancel_mid, map_smul, Pi.smul_apply,
            smul_eq_mul]; ring
        · by_cases hsm : sigma = mu
          · subst hsm
            have hprod : eHat (tangentIdx sigma) * eHat (tangentIdx nu) *
                (eHat (tangentIdx sigma) * eHat (normalIdx 1)) =
                (-eta (tangentIdx sigma)) • (eHat (tangentIdx nu) * eHat (normalIdx 1)) := by
              rw [← mul_assoc (eHat (tangentIdx sigma) * eHat (tangentIdx nu)),
                eHat_swap_mid (eHat (tangentIdx sigma)) (eHat (normalIdx 1))
                  (tangentIdx_inj.ne.mpr (Ne.symm hsn)),
                eHat_mul_self, Algebra.algebraMap_eq_smul_one,
                Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, neg_smul]
            simp only [g, hsn, ↓reduceIte, hprod, map_smul, Pi.smul_apply, smul_eq_mul,
              homega x alpha sigma nu]; ring
          · simp only [hsn, hsm, ↓reduceIte,
              ← mul_assoc (eHat (tangentIdx mu) * eHat (tangentIdx nu))]
            rw [multivectorCoords_eHat_quad_eq_zero_of_card_ne_four hs4
              (tangentIdx_inj.ne.mpr hmunu) (tangentIdx_inj.ne.mpr (Ne.symm hsm))
              (tangentIdx_ne_normalIdx mu 1) (tangentIdx_inj.ne.mpr (Ne.symm hsn))
              (tangentIdx_ne_normalIdx nu 1) (tangentIdx_ne_normalIdx sigma 1),
              mul_zero, mul_zero, mul_zero]
    rw [Finset.sum_comm]; refine (sum_univ_congr fun mu ↦ Finset.sum_comm).trans ?_
    simp only [hterm]
    have h1 : ∀ mu nu : Fin 4, (∑ sigma : Fin 4, if sigma = nu then g mu nu
          else if sigma = mu then g nu mu else 0) = g mu nu + g nu mu := fun mu nu ↦ by
      by_cases hmunu : mu = nu
      · subst hmunu; have h0 : omega x alpha mu mu = 0 := by linarith [homega x alpha mu mu]
        simp [g, h0]
      · exact ansatzSumIteTwo (Ne.symm hmunu) _ _
    simp only [h1, Finset.sum_add_distrib]
    have hswap : ∑ mu : Fin 4, ∑ nu : Fin 4, g nu mu = ∑ mu : Fin 4, ∑ sigma : Fin 4, g mu sigma :=
      Finset.sum_comm
    rw [hswap, ← two_mul, Finset.mul_sum, Finset.mul_sum]; refine sum_univ_congr fun mu ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact sum_univ_congr fun sigma ↦ by simp only [g]; ring
  have hb5 : (∑ sigma : Fin 4, ∑ mu : Fin 4, ∑ i : Fin 6, f5 sigma * (1 / 2 * (H x alpha mu i *
          multivectorCoords (eHat (tangentIdx mu) * eHat (normalIdx i) *
            (eHat (tangentIdx sigma) * eHat (normalIdx 1))) s))) =
      (if s = ∅ then -(1 / 2 : ℝ) * ∑ mu : Fin 4, eta (tangentIdx mu) * H x alpha mu 1 * f5 mu
        else 0) - (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ sigma ∈ Finset.univ.erase mu,
          H x alpha mu 1 * f5 sigma *
            multivectorCoords (eHat (tangentIdx mu) * eHat (tangentIdx sigma)) s +
      (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ i ∈ Finset.univ.erase (1 : Fin 6),
        eta (tangentIdx mu) * H x alpha mu i * f5 mu *
          multivectorCoords (eHat (normalIdx 1) * eHat (normalIdx i)) s := by
    let t0 : Fin 4 → ℝ := fun mu ↦
      -(1 / 2 : ℝ) * (eta (tangentIdx mu) * H x alpha mu 1 * f5 mu) * (if s = ∅ then 1 else 0)
    let t1 : Fin 4 → Fin 4 → ℝ := fun mu sigma ↦
      (1 / 2 : ℝ) * (H x alpha mu 1 * f5 sigma *
        multivectorCoords (eHat (tangentIdx mu) * eHat (tangentIdx sigma)) s)
    let t2 : Fin 4 → Fin 6 → ℝ := fun mu i ↦
      (1 / 2 : ℝ) * (eta (tangentIdx mu) * H x alpha mu i * f5 mu *
        multivectorCoords (eHat (normalIdx 1) * eHat (normalIdx i)) s)
    have hterm : ∀ mu : Fin 4, ∀ i : Fin 6, ∀ sigma : Fin 4, f5 sigma * (1 / 2 * (H x alpha mu i *
          multivectorCoords (eHat (tangentIdx mu) * eHat (normalIdx i) *
            (eHat (tangentIdx sigma) * eHat (normalIdx 1))) s)) =
        if i = 1 then if sigma = mu then t0 mu else -t1 mu sigma
        else if sigma = mu then t2 mu i else 0 := fun mu i sigma ↦ by
      by_cases hi1 : i = 1
      · subst hi1; by_cases hsm : sigma = mu
        · subst hsm
          have hprod : eHat (tangentIdx sigma) * eHat (normalIdx 1) *
              (eHat (tangentIdx sigma) * eHat (normalIdx 1)) =
              (-eta (tangentIdx sigma)) • (1 : Cl19) := by
            rw [eHat_mul_eHat_sq_of_ne (tangentIdx_ne_normalIdx sigma 1), eta_normalIdx, mul_one,
              Algebra.algebraMap_eq_smul_one, neg_smul]
          simp only [t0, ↓reduceIte, hprod, map_smul, Pi.smul_apply, smul_eq_mul,
            ansatzMultivectorCoordsOne, Pi.single_apply]; split_ifs <;> ring
        · have hprod : eHat (tangentIdx mu) * eHat (normalIdx 1) *
              (eHat (tangentIdx sigma) * eHat (normalIdx 1)) =
              -(eHat (tangentIdx mu) * eHat (tangentIdx sigma)) := by
            rw [← mul_assoc, eHat_swap_mid _ _ (normalIdx_ne_tangentIdx 1 sigma),
              mul_assoc (eHat (tangentIdx mu) * eHat (tangentIdx sigma)), eHat_mul_self,
              eta_normalIdx, map_one, mul_one]
          simp only [t1, ↓reduceIte, hsm, hprod, map_neg, Pi.neg_apply]; ring
      · by_cases hsm : sigma = mu
        · subst hsm
          have hprod : eHat (tangentIdx sigma) * eHat (normalIdx i) *
              (eHat (tangentIdx sigma) * eHat (normalIdx 1)) =
              eta (tangentIdx sigma) • (eHat (normalIdx 1) * eHat (normalIdx i)) := by
            rw [← mul_assoc, eHat_swap_mid _ _ (normalIdx_ne_tangentIdx i sigma), eHat_mul_self,
              Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul,
              Algebra.smul_mul_assoc, eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr hi1),
              smul_neg, neg_neg]
          simp only [t2, hi1, ↓reduceIte, hprod, map_smul, Pi.smul_apply, smul_eq_mul]; ring
        · simp only [hi1, hsm, ↓reduceIte,
            ← mul_assoc (eHat (tangentIdx mu) * eHat (normalIdx i))]
          rw [multivectorCoords_eHat_quad_eq_zero_of_card_ne_four hs4
            (tangentIdx_ne_normalIdx mu i) (tangentIdx_inj.ne.mpr (Ne.symm hsm))
            (tangentIdx_ne_normalIdx mu 1) (normalIdx_ne_tangentIdx i sigma)
            (normalIdx_inj.ne.mpr hi1) (tangentIdx_ne_normalIdx sigma 1),
            mul_zero, mul_zero, mul_zero]
    rw [Finset.sum_comm]; refine (sum_univ_congr fun mu ↦ Finset.sum_comm).trans ?_
    simp only [hterm]
    have hsplit_i : ∀ mu : Fin 4, (∑ i : Fin 6, ∑ sigma : Fin 4,
          if i = 1 then if sigma = mu then t0 mu else -t1 mu sigma
          else if sigma = mu then t2 mu i else 0) =
        (t0 mu - ∑ sigma ∈ Finset.univ.erase mu, t1 mu sigma) +
          ∑ i ∈ Finset.univ.erase (1 : Fin 6), t2 mu i := fun mu ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 6))]
      simp only [↓reduceIte]; congr 1
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ mu)]
        simp only [↓reduceIte, sub_eq_add_neg]; congr 1; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun sigma hsigma ↦ by simp [(Finset.mem_erase.mp hsigma).1]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
        simp only [hi1, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [hsplit_i, t0, t1, t2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    split_ifs <;> ring
  have hb6 : (∑ sigma : Fin 4, ∑ i : Fin 6, ∑ j : Fin 6, f5 sigma * (1 / 4 * (A x alpha i j *
          multivectorCoords (eHat (normalIdx i) * eHat (normalIdx j) *
            (eHat (tangentIdx sigma) * eHat (normalIdx 1))) s))) =
      -(1 / 2 : ℝ) * ∑ sigma : Fin 4, ∑ i ∈ Finset.univ.erase (1 : Fin 6),
        A x alpha 1 i * f5 sigma *
          multivectorCoords (eHat (tangentIdx sigma) * eHat (normalIdx i)) s := by
    let c : Fin 4 → Fin 6 → ℝ := fun sigma k ↦
      -(1 / 4 : ℝ) * (A x alpha 1 k * f5 sigma *
        multivectorCoords (eHat (tangentIdx sigma) * eHat (normalIdx k)) s)
    have hterm : ∀ sigma : Fin 4, ∀ i j : Fin 6, f5 sigma * (1 / 4 * (A x alpha i j *
          multivectorCoords (eHat (normalIdx i) * eHat (normalIdx j) *
            (eHat (tangentIdx sigma) * eHat (normalIdx 1))) s)) =
        if j = 1 then if i = 1 then 0 else c sigma i
        else if i = 1 then c sigma j else 0 := fun sigma i j ↦ by
      by_cases hij : i = j
      · subst hij; have h0 : A x alpha i i = 0 := by linarith [hA x alpha i i]
        simp only [h0]; split_ifs <;> simp
      · by_cases hj1 : j = 1
        · subst hj1
          have hprod : eHat (normalIdx i) * eHat (normalIdx 1) *
              (eHat (tangentIdx sigma) * eHat (normalIdx 1)) =
              eHat (tangentIdx sigma) * eHat (normalIdx i) := by
            rw [← mul_assoc, eHat_swap_mid _ _ (normalIdx_ne_tangentIdx 1 sigma),
              mul_assoc (eHat (normalIdx i) * eHat (tangentIdx sigma)), eHat_mul_self,
              eta_normalIdx, map_one, mul_one,
              eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx i sigma), neg_neg]
          simp only [↓reduceIte, hij, hprod, hA x alpha i 1, c]; ring
        · by_cases hi1 : i = 1
          · subst hi1
            have hprod : eHat (normalIdx 1) * eHat (normalIdx j) *
                (eHat (tangentIdx sigma) * eHat (normalIdx 1)) =
                -(eHat (tangentIdx sigma) * eHat (normalIdx j)) := by
              calc eHat (normalIdx 1) * eHat (normalIdx j) *
                    (eHat (tangentIdx sigma) * eHat (normalIdx 1))
                  = -(eHat (normalIdx 1) * eHat (tangentIdx sigma) * eHat (normalIdx j) *
                      eHat (normalIdx 1)) := by
                    rw [← mul_assoc (eHat (normalIdx 1) * eHat (normalIdx j)),
                      eHat_swap_mid (eHat (normalIdx 1)) (eHat (normalIdx 1))
                        (normalIdx_ne_tangentIdx j sigma)]
                _ = -(eHat (normalIdx 1) * eHat (tangentIdx sigma) *
                      -(eHat (normalIdx 1) * eHat (normalIdx j))) := by
                    rw [mul_assoc (eHat (normalIdx 1) * eHat (tangentIdx sigma)),
                      eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr hj1)]
                _ = -(eHat (tangentIdx sigma) * (eHat (normalIdx 1) * eHat (normalIdx 1)) *
                      eHat (normalIdx j)) := by
                    rw [mul_neg, neg_neg, eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx 1 sigma),
                      neg_mul, ← mul_assoc (eHat (tangentIdx sigma)),
                      ← mul_assoc (eHat (tangentIdx sigma) * eHat (normalIdx 1))]
                _ = -(eHat (tangentIdx sigma) * eHat (normalIdx j)) := by
                    rw [eHat_mul_self, eta_normalIdx, map_one, mul_one]
            simp only [hj1, ↓reduceIte, hprod, map_neg, Pi.neg_apply, c]; ring
          · simp only [hj1, hi1, ↓reduceIte,
              ← mul_assoc (eHat (normalIdx i) * eHat (normalIdx j))]
            rw [multivectorCoords_eHat_quad_eq_zero_of_card_ne_four hs4
              (normalIdx_inj.ne.mpr hij) (normalIdx_ne_tangentIdx i sigma)
              (normalIdx_inj.ne.mpr hi1) (normalIdx_ne_tangentIdx j sigma)
              (normalIdx_inj.ne.mpr hj1) (tangentIdx_ne_normalIdx sigma 1),
              mul_zero, mul_zero, mul_zero]
    have hsigma : ∀ sigma : Fin 4, ∑ i : Fin 6, ∑ j : Fin 6,
        (if j = 1 then if i = 1 then 0 else c sigma i else if i = 1 then c sigma j else 0) =
        2 * ∑ i ∈ Finset.univ.erase (1 : Fin 6), c sigma i := fun sigma ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 6))]
      simp only [↓reduceIte, two_mul]; congr 1
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 6))]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 6))]
        simp only [↓reduceIte, hi1]
        convert add_zero (c sigma i) using 2; exact Finset.sum_eq_zero fun j hj ↦ by
          simp [(Finset.mem_erase.mp hj).1]
    simp only [hterm, hsigma, ← Finset.mul_sum, c]
    have h4 : (2 : ℝ) * -(1 / 4 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [Finset.mul_sum]
    simp only [← mul_assoc, h4, ← Finset.mul_sum]
  have hf_terms : (∑ x_1 : Fin 4, ∑ i : Fin 4, f * (1 / 4 * (omega x alpha x_1 i *
          multivectorCoords (eHat (tangentIdx x_1) * eHat (tangentIdx i)) s))) +
      (∑ x_1 : Fin 4, ∑ i : Fin 6, f * (1 / 2 * (H x alpha x_1 i *
          multivectorCoords (eHat (tangentIdx x_1) * eHat (normalIdx i)) s))) +
      (∑ x_1 : Fin 6, ∑ i : Fin 6, f * (1 / 4 * (A x alpha x_1 i *
          multivectorCoords (eHat (normalIdx x_1) * eHat (normalIdx i)) s))) =
      (1 / 4 : ℝ) * ∑ mu : Fin 4, ∑ nu : Fin 4, omega x alpha mu nu * f *
          multivectorCoords (eHat (tangentIdx mu) * eHat (tangentIdx nu)) s +
      (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ i : Fin 6, H x alpha mu i * f *
          multivectorCoords (eHat (tangentIdx mu) * eHat (normalIdx i)) s +
      (1 / 4 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, A x alpha i j * f *
          multivectorCoords (eHat (normalIdx i) * eHat (normalIdx j)) s := by
    simp only [Finset.mul_sum]; congr 1
    · congr 1
      · exact sum_univ_congr fun mu ↦ sum_univ_congr fun nu ↦ by ring
      · exact sum_univ_congr fun mu ↦ sum_univ_congr fun i ↦ by ring
    · exact sum_univ_congr fun i ↦ sum_univ_congr fun j ↦ by ring
  simp only [Finset.sum_add_distrib]
  rw [hb4, hb5, hb6, hf_terms]
  simp only [Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  split_ifs <;> ring

/-- Type 1 Component Extraction Theorem (Section 3.1, eqs. 438–471): if a normalized Type 1
spin field with $f \neq 0$ solves the Killing spin field equation with antisymmetric $\omega, A$,
then $H$, $\omega$, and $A$ are uniquely determined as `type1Extrinsic`, `type1Connection`, and
`0`. -/
theorem type1SpinField_killing_coefficients {U : Set (Fin 4 → ℝ)}
    {f : (Fin 4 → ℝ) → ℝ} {f5 : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i)
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hf5 : ∀ x ∈ U, ∀ mu : Fin 4, DifferentiableAt ℝ (fun y ↦ f5 y mu) x)
    (hf_ne : ∀ x ∈ U, f x ≠ 0)
    (hnorm : ∀ x ∈ U, (f x) ^ 2 + ∑ mu : Fin 4, eta (tangentIdx mu) * (f5 x mu) ^ 2 = 1)
    (hsol : SatisfiesKillingSpinEq U (fun x ↦ type1SpinField (f x) (f5 x)) omega H A) :
    ∀ x ∈ U, H x = type1Extrinsic f f5 x ∧ omega x = type1Connection f f5 x ∧ A x = 0 := by
  rw [satisfiesKillingSpinEq_iff] at hsol; intro x hx; have hfn : f x ≠ 0 := hf_ne x hx
  have hlhs_coords : ∀ (alpha : Fin 4) (s : Finset (Fin 10)),
      multivectorCoords (partialCl alpha (fun y ↦ type1SpinField (f y) (f5 y)) x) s =
        fderiv ℝ f x (Pi.single alpha 1) * multivectorCoords (1 : Cl19) s +
          ∑ mu : Fin 4, fderiv ℝ (fun y ↦ f5 y mu) x (Pi.single alpha 1) *
            multivectorCoords (eHat (tangentIdx mu) * eHat (normalIdx 1)) s := by
    intro alpha s; simp only [type1SpinField_def]
    rw [ansatzPartialClScalarAddSumSmul _ (hf x hx) (hf5 x hx) alpha,
      Algebra.algebraMap_eq_smul_one, map_add, map_smul, map_sum]
    simp only [map_smul, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hrel : ∀ alpha : Fin 4, (fderiv ℝ f x (Pi.single alpha 1) =
        -(1 / 2 : ℝ) * ∑ mu : Fin 4, eta (tangentIdx mu) * H x alpha mu 1 * f5 x mu) ∧
      (∀ mu nu : Fin 4, omega x alpha mu nu =
        (1 / f x) * (H x alpha mu 1 * f5 x nu - H x alpha nu 1 * f5 x mu)) ∧
      (∀ mu : Fin 4, fderiv ℝ (fun y ↦ f5 y mu) x (Pi.single alpha 1) =
        (1 / 2 : ℝ) * H x alpha mu 1 * f x + (1 / 2 : ℝ) * ∑ sigma : Fin 4,
            eta (tangentIdx sigma) * omega x alpha mu sigma * f5 x sigma) ∧
      (∀ (mu : Fin 4) (i : Fin 6), i ≠ 1 → H x alpha mu i = (1 / f x) * A x alpha 1 i * f5 x mu) ∧
      (∀ i j : Fin 6, A x alpha i j = 0) := by
    intro alpha; have heq := congrArg multivectorCoords (hsol.2 x hx alpha)
    have hzero_pair : ∀ {I J : Fin 10}, I ≠ J → multivectorCoords (eHat I * eHat J) ∅ = 0 :=
      fun hIJ ↦ multivectorCoords_eHat_mul_eHat_eq_zero_of_card_ne_two (by simp) hIJ
    let δ : Fin 10 → Fin 10 → Fin 10 → Fin 10 → ℝ := fun I J A0 B0 ↦
      if I = A0 ∧ J = B0 then 1 else if I = B0 ∧ J = A0 then -1 else 0
    have hpair : ∀ {A0 B0 : Fin 10} (hAB : A0 < B0),
        ∑ mu : Fin 4, fderiv ℝ (fun y ↦ f5 y mu) x (Pi.single alpha 1) *
          δ (tangentIdx mu) (normalIdx 1) A0 B0 =
        (1 / 4 : ℝ) * ∑ mu : Fin 4, ∑ nu : Fin 4, omega x alpha mu nu * f x *
          δ (tangentIdx mu) (tangentIdx nu) A0 B0 +
        (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ i : Fin 6, H x alpha mu i * f x *
          δ (tangentIdx mu) (normalIdx i) A0 B0 +
        (1 / 4 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, A x alpha i j * f x *
          δ (normalIdx i) (normalIdx j) A0 B0 +
        (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ sigma : Fin 4,
          eta (tangentIdx sigma) * omega x alpha mu sigma * f5 x sigma *
            δ (tangentIdx mu) (normalIdx 1) A0 B0 -
        (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ sigma ∈ Finset.univ.erase mu, H x alpha mu 1 * f5 x sigma *
          δ (tangentIdx mu) (tangentIdx sigma) A0 B0 +
        (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ i ∈ Finset.univ.erase (1 : Fin 6),
          eta (tangentIdx mu) * H x alpha mu i * f5 x mu *
            δ (normalIdx 1) (normalIdx i) A0 B0 -
        (1 / 2 : ℝ) * ∑ sigma : Fin 4, ∑ i ∈ Finset.univ.erase (1 : Fin 6),
          A x alpha 1 i * f5 x sigma * δ (tangentIdx sigma) (normalIdx i) A0 B0 := by
      intro A0 B0 hAB; have h0 := congrFun heq {A0, B0}
      have hne : ({A0, B0} : Finset (Fin 10)) ≠ ∅ := Finset.insert_ne_empty _ _
      rw [hlhs_coords alpha {A0, B0}, killingBivector_mul_type1_coords homega hA (f x) (f5 x)
        x alpha (Finset.card_pair hAB.ne).le] at h0
      simp only [ansatzMultivectorCoordsOne, Pi.single_eq_of_ne hne,
        multivectorCoords_eHat_mul_eHat_pair hAB, hne, ↓reduceIte, mul_zero, zero_add] at h0
      exact h0
    have heq0 : fderiv ℝ f x (Pi.single alpha 1) =
        -(1 / 2 : ℝ) * ∑ mu : Fin 4, eta (tangentIdx mu) * H x alpha mu 1 * f5 x mu := by
      have h0 := congrFun heq ∅; rw [hlhs_coords alpha ∅,
        killingBivector_mul_type1_coords homega hA (f x) (f5 x) x alpha (by simp)] at h0
      simp only [ansatzMultivectorCoordsOne, Pi.single_eq_same, mul_one, ↓reduceIte,
        hzero_pair (tangentIdx_ne_normalIdx _ _), mul_zero, Finset.sum_const_zero, add_zero,
        sub_zero] at h0
      have h0_tt : ∑ mu : Fin 4, ∑ nu : Fin 4, omega x alpha mu nu * f x *
          multivectorCoords (eHat (tangentIdx mu) * eHat (tangentIdx nu)) ∅ = 0 :=
        Finset.sum_eq_zero fun mu _ ↦ Finset.sum_eq_zero fun nu _ ↦ by
          by_cases hmn : mu = nu
          · subst hmn; have : omega x alpha mu mu = 0 := by linarith [homega x alpha mu mu]
            simp [this]
          · rw [hzero_pair (tangentIdx_inj.ne.mpr hmn), mul_zero]
      have h0_nn : ∑ i : Fin 6, ∑ j : Fin 6, A x alpha i j * f x *
          multivectorCoords (eHat (normalIdx i) * eHat (normalIdx j)) ∅ = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          by_cases hij : i = j
          · subst hij; have : A x alpha i i = 0 := by linarith [hA x alpha i i]
            simp [this]
          · rw [hzero_pair (normalIdx_inj.ne.mpr hij), mul_zero]
      have h0_hh : ∑ mu : Fin 4, ∑ sigma ∈ Finset.univ.erase mu, H x alpha mu 1 * f5 x sigma *
          multivectorCoords (eHat (tangentIdx mu) * eHat (tangentIdx sigma)) ∅ = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ hs ↦ by
          rw [hzero_pair (tangentIdx_inj.ne.mpr (Finset.mem_erase.mp hs).1.symm), mul_zero]
      have h0_ni : ∑ mu : Fin 4, ∑ i ∈ Finset.univ.erase (1 : Fin 6),
          eta (tangentIdx mu) * H x alpha mu i * f5 x mu *
            multivectorCoords (eHat (normalIdx 1) * eHat (normalIdx i)) ∅ = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ hi ↦ by
          rw [hzero_pair (normalIdx_inj.ne.mpr (Finset.mem_erase.mp hi).1.symm), mul_zero]
      rw [h0_tt, h0_nn, h0_hh, h0_ni] at h0; linarith
    have heq_omega : ∀ mu nu : Fin 4, omega x alpha mu nu =
        (1 / f x) * (H x alpha mu 1 * f5 x nu - H x alpha nu 1 * f5 x mu) := by
      suffices hlt : ∀ mu nu : Fin 4, mu < nu → 0 = (1 / 2 : ℝ) * omega x alpha mu nu * f x -
            (1 / 2 : ℝ) * H x alpha mu 1 * f5 x nu + (1 / 2 : ℝ) * H x alpha nu 1 * f5 x mu by
        intro mu nu; rcases lt_trichotomy mu nu with h1 | rfl | h1
        · have h2 : omega x alpha mu nu * f x =
              H x alpha mu 1 * f5 x nu - H x alpha nu 1 * f5 x mu := by linarith [hlt mu nu h1]
          field_simp [hfn] at h2 ⊢; linarith
        · have : omega x alpha mu mu = 0 := by linarith [homega x alpha mu mu]
          simp [this]
        · have h2 : omega x alpha nu mu * f x =
              H x alpha nu 1 * f5 x mu - H x alpha mu 1 * f5 x nu := by linarith [hlt nu mu h1]
          rw [homega x alpha mu nu]; field_simp [hfn] at h2 ⊢; linarith
      intro mu nu hmunu
      have h0 := hpair (A0 := tangentIdx mu) (B0 := tangentIdx nu)
        (Fin.lt_def.mpr (by simp only [tangentIdx_val]; exact hmunu))
      simp only [δ, tangentIdx_inj, normalIdx_ne_tangentIdx, and_false, ↓reduceIte, mul_zero,
        Finset.sum_const_zero, add_zero, sub_zero] at h0
      have herase_id : ∑ rho : Fin 4, ∑ sigma ∈ Finset.univ.erase rho,
          H x alpha rho 1 * f5 x sigma *
            (if rho = mu ∧ sigma = nu then (1 : ℝ) else if rho = nu ∧ sigma = mu then -1 else 0) =
          ∑ rho : Fin 4, ∑ sigma : Fin 4, H x alpha rho 1 * f5 x sigma *
              (if rho = mu ∧ sigma = nu then (1 : ℝ)
                else if rho = nu ∧ sigma = mu then -1 else 0) :=
        sum_univ_congr fun rho ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rho)]
          split_ifs with h1 h2
          · exact absurd (h1.1.symm.trans h1.2) hmunu.ne
          · exact absurd (h2.2.symm.trans h2.1) hmunu.ne
          · simp
      rw [herase_id, sum_pair_antidiag_mul hmunu.ne (fun rho tau ↦ omega x alpha rho tau * f x),
        sum_pair_antidiag_mul hmunu.ne (fun rho tau ↦ H x alpha rho 1 * f5 x tau),
        homega x alpha nu mu] at h0; linarith
    have heq_f5 : ∀ mu : Fin 4, fderiv ℝ (fun y ↦ f5 y mu) x (Pi.single alpha 1) =
          (1 / 2 : ℝ) * H x alpha mu 1 * f x + (1 / 2 : ℝ) * ∑ sigma : Fin 4,
              eta (tangentIdx sigma) * omega x alpha mu sigma * f5 x sigma := by
      intro mu
      have h0 := hpair (A0 := tangentIdx mu) (B0 := normalIdx 1)
        (Fin.lt_def.mpr (by simp only [tangentIdx_val, normalIdx_val]; omega))
      simp only [δ, tangentIdx_inj, normalIdx_inj, tangentIdx_ne_normalIdx,
        normalIdx_ne_tangentIdx, and_false, false_and, ↓reduceIte, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add, sub_zero] at h0
      have hsum4 : ∑ sigma : Fin 4, ∑ i ∈ Finset.univ.erase (1 : Fin 6),
          A x alpha 1 i * f5 x sigma * (if sigma = mu ∧ i = 1 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun i hi ↦ by
          simp [(Finset.mem_erase.mp hi).1]
      rw [sum_fin4_fin_pair_eq Finset.univ mu (Finset.mem_univ (1 : Fin 6))
          (fun rho j ↦ H x alpha rho j * f x), hsum4, mul_zero, sub_zero] at h0
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        and_true] at h0
      have hif : ∑ r : Fin 4, ∑ s : Fin 4,
          (if r = mu then eta (tangentIdx s) * omega x alpha r s * f5 x s else 0) =
          ∑ s : Fin 4, eta (tangentIdx s) * omega x alpha mu s * f5 x s := by
        rw [Finset.sum_comm]; exact sum_univ_congr fun s ↦ by simp
      rw [hif] at h0; linarith
    have heq_Hi : ∀ (mu : Fin 4) (i : Fin 6), i ≠ 1 →
        H x alpha mu i = (1 / f x) * A x alpha 1 i * f5 x mu := by
      intro mu i hi1
      have h0 := hpair (A0 := tangentIdx mu) (B0 := normalIdx i)
        (Fin.lt_def.mpr (by simp only [tangentIdx_val, normalIdx_val]; omega))
      simp only [δ, tangentIdx_inj, normalIdx_inj, tangentIdx_ne_normalIdx,
        normalIdx_ne_tangentIdx, Ne.symm hi1, and_false, false_and, ↓reduceIte, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add, sub_zero] at h0
      rw [sum_fin4_fin_pair_eq Finset.univ mu (Finset.mem_univ i)
          (fun rho j ↦ H x alpha rho j * f x),
        sum_fin4_fin_pair_eq (Finset.univ.erase (1 : Fin 6)) mu
          (Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ i⟩)
          (fun sigma j ↦ A x alpha 1 j * f5 x sigma)] at h0
      have h2 : H x alpha mu i * f x = A x alpha 1 i * f5 x mu := by linarith
      field_simp [hfn] at h2 ⊢; linarith
    have heq_A : ∀ i j : Fin 6, A x alpha i j = 0 := by
      have hnormal_lt : ∀ a b : Fin 6, a < b → normalIdx a < normalIdx b := fun a b hab ↦
        Fin.lt_def.mpr (by simp only [normalIdx_val]; have := Fin.lt_def.mp hab; omega)
      have hA_pair : ∀ {p q : Fin 6}, p < q →
          0 = (1 / 4 : ℝ) * (A x alpha p q * f x - A x alpha q p * f x) +
            (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ j ∈ Finset.univ.erase (1 : Fin 6),
              eta (tangentIdx mu) * H x alpha mu j * f5 x mu *
                (if (1 : Fin 6) = p ∧ j = q then 1
                  else if (1 : Fin 6) = q ∧ j = p then -1 else 0) := by
        intro p q hpq; have h := hpair (hnormal_lt p q hpq)
        simp only [δ, normalIdx_inj, tangentIdx_ne_normalIdx,
          and_false, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
          sub_zero] at h
        rw [sum_pair_antidiag_mul hpq.ne (fun a b ↦ A x alpha a b * f x)] at h; exact h
      have hA1 : ∀ i : Fin 6, i ≠ 1 → A x alpha 1 i = 0 := by
        intro i hi1
        have hi_mem : i ∈ Finset.univ.erase (1 : Fin 6) :=
          Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ i⟩
        have hsum_single : ∀ c : ℝ,
            (∑ mu : Fin 4, ∑ j ∈ Finset.univ.erase (1 : Fin 6),
              eta (tangentIdx mu) * H x alpha mu j * f5 x mu * (if j = i then c else 0)) =
            c * ∑ mu : Fin 4, eta (tangentIdx mu) * H x alpha mu i * f5 x mu := fun c ↦ by
          rw [Finset.mul_sum]; refine sum_univ_congr fun mu ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp [mul_comm c]
          · intro j _ hj; simp [hj]
          · intro hni; exact absurd hi_mem hni
        have h0 : 0 = (1 / 4 : ℝ) * (2 * A x alpha 1 i * f x) +
              (1 / 2 : ℝ) * ∑ mu : Fin 4, eta (tangentIdx mu) * H x alpha mu i * f5 x mu := by
          rcases lt_or_gt_of_ne (Ne.symm hi1) with hlt | hgt
          · have h := hA_pair hlt; simp only [true_and, hA x alpha i 1] at h
            have hcond : ∀ mu : Fin 4, ∑ j ∈ Finset.univ.erase (1 : Fin 6),
                eta (tangentIdx mu) * H x alpha mu j * f5 x mu *
                  (if j = i then (1 : ℝ) else if (1 : Fin 6) = i ∧ j = 1 then -1 else 0) =
                ∑ j ∈ Finset.univ.erase (1 : Fin 6),
                  eta (tangentIdx mu) * H x alpha mu j * f5 x mu * (if j = i then (1 : ℝ) else 0) :=
              fun mu ↦ Finset.sum_congr rfl fun j _ ↦ by simp [Ne.symm hi1]
            simp_rw [hcond, hsum_single 1, one_mul] at h; linarith
          · have h := hA_pair hgt; simp only [hA x alpha i 1] at h
            have hcond : ∀ mu : Fin 4, ∑ j ∈ Finset.univ.erase (1 : Fin 6),
                eta (tangentIdx mu) * H x alpha mu j * f5 x mu *
                  (if (1 : Fin 6) = i ∧ j = 1 then (1 : ℝ) else if True ∧ j = i then -1 else 0) =
                ∑ j ∈ Finset.univ.erase (1 : Fin 6),
                  eta (tangentIdx mu) * H x alpha mu j * f5 x mu * (if j = i then -1 else 0) :=
              fun mu ↦ Finset.sum_congr rfl fun j _ ↦ by simp [Ne.symm hi1]
            simp_rw [hcond, hsum_single (-1)] at h; linarith
        have hH_sub : ∑ mu : Fin 4, eta (tangentIdx mu) * H x alpha mu i * f5 x mu =
            ((1 / f x) * A x alpha 1 i) * ∑ mu : Fin 4, eta (tangentIdx mu) * (f5 x mu) ^ 2 := by
          rw [Finset.mul_sum]; exact sum_univ_congr fun mu ↦ by rw [heq_Hi mu i hi1]; ring
        have hsum_f5 : ∑ mu : Fin 4, eta (tangentIdx mu) * (f5 x mu) ^ 2 = 1 - (f x) ^ 2 := by
          linarith [hnorm x hx]
        rw [hH_sub, hsum_f5] at h0
        have hmul_f : (0 : ℝ) * (2 * f x) = ((1 / 4 : ℝ) * (2 * A x alpha 1 i * f x) +
              (1 / 2 : ℝ) * ((1 / f x) * A x alpha 1 i * (1 - (f x) ^ 2))) * (2 * f x) := by
          rw [← h0]
        have hsimp : ((1 / 4 : ℝ) * (2 * A x alpha 1 i * f x) +
            (1 / 2 : ℝ) * ((1 / f x) * A x alpha 1 i * (1 - (f x) ^ 2))) * (2 * f x) =
            A x alpha 1 i := by field_simp [hfn]; ring
        rw [zero_mul, hsimp] at hmul_f; exact hmul_f.symm
      suffices hlt_A : ∀ i j : Fin 6, i < j → i ≠ 1 → j ≠ 1 → A x alpha i j = 0 by
        intro i j; rcases lt_trichotomy i j with hlt | rfl | hgt
        · by_cases hi1 : i = 1
          · subst hi1; exact hA1 j hlt.ne.symm
          · by_cases hj1 : j = 1
            · subst hj1; rw [hA x alpha i 1, hA1 i hi1, neg_zero]
            · exact hlt_A i j hlt hi1 hj1
        · linarith [hA x alpha i i]
        · by_cases hj1 : j = 1
          · subst hj1; rw [hA x alpha i 1, hA1 i hgt.ne.symm, neg_zero]
          · by_cases hi1 : i = 1
            · subst hi1; exact hA1 j hj1
            · rw [hA x alpha i j, hlt_A j i hgt hj1 hi1, neg_zero]
      intro i j hij hi1 hj1; have h0 := hA_pair hij
      simp only [Ne.symm hi1, Ne.symm hj1, false_and, ↓reduceIte, mul_zero,
        Finset.sum_const_zero, add_zero, hA x alpha j i] at h0
      have h2 : A x alpha i j * f x = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_right hfn
    exact ⟨heq0, heq_omega, heq_f5, heq_Hi, heq_A⟩
  have hH_eq : H x = type1Extrinsic f f5 x := by
    ext alpha mu i; rcases hrel alpha with ⟨heq0, heq_omega, heq_f5, heq_Hi, heq_A⟩
    by_cases hi1 : i = 1
    · subst hi1
      simp only [type1Extrinsic_def, ↓reduceIte,
        ansatzFderivDivSingle alpha (hf5 x hx mu) (hf x hx) hfn]
      have hf5_mu := heq_f5 mu
      have hom_sub :
          ∑ sigma : Fin 4, eta (tangentIdx sigma) * omega x alpha mu sigma * f5 x sigma =
          (1 / f x) *
            (H x alpha mu 1 * (∑ sigma : Fin 4, eta (tangentIdx sigma) * (f5 x sigma) ^ 2) -
              (∑ sigma : Fin 4, eta (tangentIdx sigma) * H x alpha sigma 1 * f5 x sigma) *
                f5 x mu) := by
        have hstep :
            ∑ sigma : Fin 4, eta (tangentIdx sigma) * omega x alpha mu sigma * f5 x sigma =
            ∑ sigma : Fin 4, (1 / f x) *
              (H x alpha mu 1 * (eta (tangentIdx sigma) * (f5 x sigma) ^ 2) -
                (eta (tangentIdx sigma) * H x alpha sigma 1 * f5 x sigma) * f5 x mu) :=
          sum_univ_congr fun sigma ↦ by rw [heq_omega mu sigma]; ring
        rw [hstep, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hsum_f5 : ∑ sigma : Fin 4, eta (tangentIdx sigma) * (f5 x sigma) ^ 2 =
          1 - (f x) ^ 2 := by linarith [hnorm x hx]
      have hsum_H : ∑ sigma : Fin 4, eta (tangentIdx sigma) * H x alpha sigma 1 * f5 x sigma =
          -(2 * fderiv ℝ f x (Pi.single alpha 1)) := by linarith [heq0]
      rw [hom_sub, hsum_f5, hsum_H] at hf5_mu
      have hsol_H : H x alpha mu 1 = 2 * (f x * fderiv ℝ (fun y ↦ f5 y mu) x (Pi.single alpha 1) -
            f5 x mu * fderiv ℝ f x (Pi.single alpha 1)) := by
        have hmul_f : fderiv ℝ (fun y ↦ f5 y mu) x (Pi.single alpha 1) * (2 * f x) =
            ((1 / 2 : ℝ) * H x alpha mu 1 * f x +
              (1 / 2 : ℝ) * ((1 / f x) * (H x alpha mu 1 * (1 - (f x) ^ 2) -
                -(2 * fderiv ℝ f x (Pi.single alpha 1)) * f5 x mu))) * (2 * f x) := by
          rw [← hf5_mu]
        have hsimp : ((1 / 2 : ℝ) * H x alpha mu 1 * f x +
            (1 / 2 : ℝ) * ((1 / f x) * (H x alpha mu 1 * (1 - (f x) ^ 2) -
              -(2 * fderiv ℝ f x (Pi.single alpha 1)) * f5 x mu))) * (2 * f x) =
            H x alpha mu 1 + 2 * f5 x mu * fderiv ℝ f x (Pi.single alpha 1) := by
          field_simp [hfn]; ring
        rw [hsimp] at hmul_f; linarith
      rw [hsol_H]; field_simp [hfn]
    · simp only [type1Extrinsic_def, hi1, ↓reduceIte]
      rw [heq_Hi mu i hi1, heq_A 1 i, mul_zero, zero_mul]
  refine ⟨hH_eq, ?_, ?_⟩
  · ext alpha mu nu; rcases hrel alpha with ⟨_, heq_omega, _, _, _⟩
    rw [heq_omega mu nu, type1Connection_def, hH_eq]
  · ext alpha i j; rcases hrel alpha with ⟨_, _, _, _, heq_A⟩; exact heq_A i j

/-- Unconditional non-degenerate witness for the Type 1 spin field theorems (`IsSpinField`,
`SatisfiesKillingSpinEq`, and `type1SpinField_killing_coefficients`) on an open neighborhood
of `(0, 1/4, 1/4, 0)` where both `type1Extrinsic` and `type1Connection` are nonzero. -/
theorem type1SpinField_nonvacuity :
    ∃ (U : Set (Fin 4 → ℝ)) (f : (Fin 4 → ℝ) → ℝ) (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
      (x₀ : Fin 4 → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧
        IsSpinField U (fun x ↦ type1SpinField (f x) (f5 x)) ∧
        SatisfiesKillingSpinEq U (fun x ↦ type1SpinField (f x) (f5 x))
          (type1Connection f f5) (type1Extrinsic f f5) 0 ∧
        type1Extrinsic f f5 x₀ 1 1 1 ≠ 0 ∧
        type1Connection f f5 x₀ 1 1 2 ≠ 0 := by
  let U : Set (Fin 4 → ℝ) := {x : Fin 4 → ℝ | |x 1| < 1 / 2 ∧ |x 2| < 1 / 2}
  let f : (Fin 4 → ℝ) → ℝ := fun x ↦ Real.cos (x 1) * Real.cos (x 2)
  let f5 : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x mu ↦
    if mu = 1 then Real.sin (x 1) else if mu = 2 then Real.cos (x 1) * Real.sin (x 2) else 0
  let x₀ : Fin 4 → ℝ := ![0, 1 / 4, 1 / 4, 0]
  have hU : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_apply 2)) continuous_const)
  have hx₀ : x₀ ∈ U := by
    change |(1 / 4 : ℝ)| < 1 / 2 ∧ |(1 / 4 : ℝ)| < 1 / 2
    norm_num
  have hcos_pos : ∀ y : ℝ, |y| < 1 / 2 → 0 < Real.cos y := fun y hy ↦ by
    have hpi : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
    have hlt : -(Real.pi / 2) < y ∧ y < Real.pi / 2 := by
      have hab := abs_lt.mp hy; constructor <;> linarith
    exact Real.cos_pos_of_mem_Ioo hlt
  have hf_diff : ∀ x, DifferentiableAt ℝ f x := fun x ↦
    (Real.differentiable_cos.differentiableAt.comp x (differentiableAt_apply 1 x)).mul
      (Real.differentiable_cos.differentiableAt.comp x (differentiableAt_apply 2 x))
  have hf5_diff : ∀ x (mu : Fin 4), DifferentiableAt ℝ (fun y ↦ f5 y mu) x := fun x mu ↦ by
    fin_cases mu
    · exact differentiableAt_const 0
    · exact Real.differentiable_sin.differentiableAt.comp x (differentiableAt_apply 1 x)
    · exact (Real.differentiable_cos.differentiableAt.comp x (differentiableAt_apply 1 x)).mul
        (Real.differentiable_sin.differentiableAt.comp x (differentiableAt_apply 2 x))
    · exact differentiableAt_const 0
  have hf_ne : ∀ x ∈ U, f x ≠ 0 := fun x hx ↦
    mul_ne_zero (hcos_pos (x 1) hx.1).ne' (hcos_pos (x 2) hx.2).ne'
  have hnorm : ∀ x ∈ U, (f x) ^ 2 + ∑ mu : Fin 4, eta (tangentIdx mu) * (f5 x mu) ^ 2 = 1 := by
    intro x _
    have h1 : eta (tangentIdx 1) = 1 := eta_tangentIdx_succ 0
    have h2 : eta (tangentIdx 2) = 1 := eta_tangentIdx_succ 1
    simp only [Fin.sum_univ_four, f, f5, Fin.isValue, h1, h2]
    norm_num
    calc (Real.cos (x 1) * Real.cos (x 2)) ^ 2 +
          (Real.sin (x 1) ^ 2 + (Real.cos (x 1) * Real.sin (x 2)) ^ 2)
        = Real.cos (x 1) ^ 2 * (Real.cos (x 2) ^ 2 + Real.sin (x 2) ^ 2) +
            Real.sin (x 1) ^ 2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq (x 2), mul_one, Real.cos_sq_add_sin_sq (x 1)]
  have hsol := type1SpinField_solves_killingSpinEq hU (fun x _ ↦ hf_diff x)
    (fun x _ mu ↦ hf5_diff x mu) hf_ne hnorm
  have hp1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) x₀ :=
    hasFDerivAt_apply (1 : Fin 4) x₀
  have hp2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 2)
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)) x₀ :=
    hasFDerivAt_apply (2 : Fin 4) x₀
  have hfd_f : HasFDerivAt f
      ((-(Real.sin (x₀ 1) * Real.cos (x₀ 2))) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) +
        (-(Real.cos (x₀ 1) * Real.sin (x₀ 2))) •
          ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)) x₀ := by
    have hc1 := (Real.hasDerivAt_cos (x₀ 1)).comp_hasFDerivAt x₀ hp1
    have hc2 := (Real.hasDerivAt_cos (x₀ 2)).comp_hasFDerivAt x₀ hp2
    have hfn : f = (Real.cos ∘ fun y : Fin 4 → ℝ ↦ y 1) * (Real.cos ∘ fun y ↦ y 2) :=
      funext fun y ↦ rfl
    rw [hfn]
    refine (hc1.mul hc2).congr_fderiv ?_
    ext v; simp [Function.comp_apply]; ring
  have hfd_f51 : HasFDerivAt (fun y ↦ f5 y 1)
      (Real.cos (x₀ 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) x₀ := by
    have hfn : (fun y : Fin 4 → ℝ ↦ f5 y 1) = Real.sin ∘ fun y ↦ y 1 :=
      funext fun y ↦ by simp [f5]
    rw [hfn]
    exact (Real.hasDerivAt_sin (x₀ 1)).comp_hasFDerivAt x₀ hp1
  have hfd_f52 : HasFDerivAt (fun y ↦ f5 y 2)
      ((-(Real.sin (x₀ 1) * Real.sin (x₀ 2))) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) +
        (Real.cos (x₀ 1) * Real.cos (x₀ 2)) •
          ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)) x₀ := by
    have hc1 := (Real.hasDerivAt_cos (x₀ 1)).comp_hasFDerivAt x₀ hp1
    have hs2 := (Real.hasDerivAt_sin (x₀ 2)).comp_hasFDerivAt x₀ hp2
    have hfn : (fun y : Fin 4 → ℝ ↦ f5 y 2) =
        (Real.cos ∘ fun y ↦ y 1) * (Real.sin ∘ fun y ↦ y 2) :=
      funext fun y ↦ by simp [f5]
    rw [hfn]
    refine (hc1.mul hs2).congr_fderiv ?_
    ext v; simp [Function.comp_apply]; ring
  have hf_d1 : fderiv ℝ f x₀ (Pi.single 1 1) = -(Real.sin (1 / 4) * Real.cos (1 / 4)) := by
    rw [hfd_f.fderiv]; simp [x₀]
  have hf51_d1 : fderiv ℝ (fun y ↦ f5 y 1) x₀ (Pi.single 1 1) = Real.cos (1 / 4) := by
    rw [hfd_f51.fderiv]; simp [x₀]
  have hf52_d1 : fderiv ℝ (fun y ↦ f5 y 2) x₀ (Pi.single 1 1) =
      -(Real.sin (1 / 4) * Real.sin (1 / 4)) := by
    rw [hfd_f52.fderiv]; simp [x₀]
  have hf_x0_ne : f x₀ ≠ 0 := hf_ne x₀ hx₀
  have hH1 : type1Extrinsic f f5 x₀ 1 1 1 = 2 * Real.cos (1 / 4) := by
    simp only [type1Extrinsic_def, ↓reduceIte]
    rw [ansatzFderivDivSingle 1 (hf5_diff x₀ 1) (hf_diff x₀) hf_x0_ne, hf_d1, hf51_d1]
    have hf0 : f x₀ = Real.cos (1 / 4) * Real.cos (1 / 4) := by simp [f, x₀]
    have hg0 : f5 x₀ 1 = Real.sin (1 / 4) := by simp [f5, x₀]
    rw [hf0, hg0]
    have hc_ne : Real.cos (1 / 4) ≠ 0 := (hcos_pos (1 / 4) (by norm_num)).ne'
    field_simp [hc_ne]
    nlinarith [Real.cos_sq_add_sin_sq (1 / 4 : ℝ)]
  have hH2 : type1Extrinsic f f5 x₀ 1 2 1 = 0 := by
    simp only [type1Extrinsic_def, ↓reduceIte]
    rw [ansatzFderivDivSingle 1 (hf5_diff x₀ 2) (hf_diff x₀) hf_x0_ne, hf_d1, hf52_d1]
    have hf0 : f x₀ = Real.cos (1 / 4) * Real.cos (1 / 4) := by simp [f, x₀]
    have hg1 : f5 x₀ 2 = Real.cos (1 / 4) * Real.sin (1 / 4) := by simp [f5, x₀]
    rw [hf0, hg1]
    have hc_ne : Real.cos (1 / 4) ≠ 0 := (hcos_pos (1 / 4) (by norm_num)).ne'
    field_simp [hc_ne]; ring
  have hW12 : type1Connection f f5 x₀ 1 1 2 = 2 * Real.sin (1 / 4) := by
    rw [type1Connection_def, hH1, hH2]
    have hf0 : f x₀ = Real.cos (1 / 4) * Real.cos (1 / 4) := by simp [f, x₀]
    have hg1 : f5 x₀ 2 = Real.cos (1 / 4) * Real.sin (1 / 4) := by simp [f5, x₀]
    rw [hf0, hg1]
    have hc_ne : Real.cos (1 / 4) ≠ 0 := (hcos_pos (1 / 4) (by norm_num)).ne'
    field_simp [hc_ne]; ring
  have hsin_pos : 0 < Real.sin (1 / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  have hcos_pos_x0 : 0 < Real.cos (1 / 4) := hcos_pos (1 / 4) (by norm_num)
  exact ⟨U, f, f5, x₀, hU, hx₀, hsol.1, hsol.2,
    by rw [hH1]; linarith, by rw [hW12]; linarith⟩

end

end Papers.arxiv_2406_12855
