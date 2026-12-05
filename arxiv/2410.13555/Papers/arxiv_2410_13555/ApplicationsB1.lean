module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Abdo Saeed Bulkhali, Gedela Kavya
   Keerthana, Ranganatha Dasappa, "On a product of three theta functions and the number of
   representations of integers as mixed ternary sums involving squares, triangular, pentagonal
   and octagonal numbers", arXiv:2410.13555v1, https://arxiv.org/abs/2410.13555, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129676. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13555.PartBTheta

/-!
# Section 5 Representation Identities of Theorem `AAthm3`

Formalization of all 35 equations of Theorem `\label{AAthm3}` in Section 5 of `arXiv:2410.13555v1`
(`pro-3theta-repers.tex`, lines 1163–1202), including the six
repaired identities on lines 1179 (`aathm3_eq14`), 1186 (`aathm3_eq21`), 1190 (`aathm3_eq25`,
`aathm3_eq25_alt`), 1191 (`aathm3_eq26`), and 1193–1194 (`aathm3_eq28`, `aathm3_eq29`), under
standard Lean axioms.

## Main declarations

* `fQuadShiftVal`, `fQuadShiftVal_five_45`, `fQuadShiftVal_fifteen_35`: canonical quadratic
  evaluators for $5 + 6(5 t_n + 45 t_{-n}) / 5 = 30 n^2 - 24 n + 5$ and
  $1 + 6(15 t_n + 35 t_{-n}) / 5 = 30 n^2 - 12 n + 1$.
* `aathm3_eq1`–`aathm3_eq35`: all 35 representation identities of `\label{AAthm3}` (with integer
  companions `aathm3_eq4_int`, `aathm3_eq7_int`, alternative `4N + 3` form `aathm3_eq25_alt`, and
  coefficient forms `aathm3_eq28_coeff`, `aathm3_eq29_coeff`).
* `aathm3`: bundled conjunction of all 35 equations of `\label{AAthm3}`.
-/

@[expose] public section

namespace Papers.arxiv_2410_13555

open PowerSeries

/-! ### Private `expand`, `fQuadPS`, and Coefficient Extraction Helpers -/

private noncomputable abbrev PhiE (m : ℕ) [NeZero m] : ℤ⟦X⟧ :=
  expand m (NeZero.ne m) (ramanujanPhi ℤ)
private noncomputable abbrev PsiE (m : ℕ) [NeZero m] : ℤ⟦X⟧ :=
  expand m (NeZero.ne m) (ramanujanPsi ℤ)
private noncomputable abbrev XE (m : ℕ) [NeZero m] : ℤ⟦X⟧ := expand m (NeZero.ne m) (thetaXPS ℤ)
private noncomputable abbrev YE (m : ℕ) [NeZero m] : ℤ⟦X⟧ := expand m (NeZero.ne m) (thetaYPS ℤ)

private lemma exp_exp {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (f : R⟦X⟧) :
    expand p hp (expand q hq f) = expand (p * q) (mul_ne_zero hp hq) f :=
  (PowerSeries.expand_mul p hp q hq f).symm

private lemma exp_congr {R : Type*} [CommRing R] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m = n) (f : R⟦X⟧) : expand m hm f = expand n hn f := by subst h; rfl

private lemma phi_two (m m4 m8 : ℕ) [NeZero m] [NeZero m4] [NeZero m8]
    (h4 : m * 4 = m4 := by decide) (h8 : m * 8 = m8 := by decide) :
    PhiE m = PhiE m4 + 2 * X ^ m * PsiE m8 := by
  have h := congrArg (expand m (NeZero.ne m)) (ramanujanPhi_eq_expand_four_add (R := ℤ))
  rwa [map_add, exp_exp, exp_congr _ (NeZero.ne m4) h4, map_nsmul, map_mul, expand_X, exp_exp,
    exp_congr _ (NeZero.ne m8) h8, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc] at h

private lemma psi_sq_e (m m2 : ℕ) [NeZero m] [NeZero m2] (h2 : m * 2 = m2 := by decide) :
    PsiE m * PsiE m = PhiE m * PsiE m2 := by
  have h := congrArg (expand m (NeZero.ne m)) ramanujanPsi_sq
  rwa [map_mul, map_mul, exp_exp, exp_congr _ (NeZero.ne m2) h2] at h

private lemma psi_phi_dissect (c c2 c4 c8 : ℕ) [NeZero c] [NeZero c2] [NeZero c4] [NeZero c8]
    (h2 : c * 2 = c2 := by decide) (h4 : c * 4 = c4 := by decide) (h8 : c * 8 = c8 := by decide) :
    PsiE 2 * PsiE c * PsiE c = (PsiE 2 * PsiE c2) * (PhiE c4 + 2 * X ^ c * PsiE c8) := by
  rw [mul_assoc, psi_sq_e c c2 h2, phi_two c c4 c8 h4 h8]; ring

private lemma coeff_num_mul (c N : ℕ) [c.AtLeastTwo] (f : ℤ⟦X⟧) :
    coeff N ((OfNat.ofNat c : ℤ⟦X⟧) * f) = (OfNat.ofNat c : ℤ) * coeff N f := by
  rw [← map_ofNat (C (R := ℤ)) c, coeff_C_mul]

private lemma dissect2_0 {g₀ g₁ : ℤ⟦X⟧} (N : ℕ) :
    coeff (2 * N) (expand 2 (NeZero.ne 2) g₀ + X * expand 2 (NeZero.ne 2) g₁) = coeff N g₀ :=
  (coeff_dissect_two (R := ℤ) rfl N).1

private lemma dissect2_1 {g₀ g₁ : ℤ⟦X⟧} (N : ℕ) :
    coeff (2 * N + 1) (expand 2 (NeZero.ne 2) g₀ + X * expand 2 (NeZero.ne 2) g₁) = coeff N g₁ :=
  (coeff_dissect_two (R := ℤ) rfl N).2

private lemma coeff_X_pow_shift (c m : ℕ) (f : ℤ⟦X⟧) : coeff (m + c) (X ^ c * f) = coeff m f := by
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left c m) h,
    Nat.add_sub_cancel]

private lemma coeff_X_succ_eq (m : ℕ) (f : ℤ⟦X⟧) : coeff (m + 1) (X * f) = coeff m f := by
  simpa only [pow_one] using coeff_X_pow_shift 1 m f

private lemma neg_T (a b c : ℕ) : ∀ k : ℤ, k < 0 → T a b c k = 0 :=
  fun _ ↦ repCount_neg _ _ _ a b c
private lemma neg_Rt (a b c : ℕ) : ∀ k : ℤ, k < 0 → Rt a b c k = 0 :=
  fun _ ↦ repCount_neg _ _ _ a b c
private lemma neg_rT (a b c : ℕ) : ∀ k : ℤ, k < 0 → rT a b c k = 0 :=
  fun _ ↦ repCount_neg _ _ _ a b c
private lemma neg_tP (a b c : ℕ) : ∀ k : ℤ, k < 0 → tP a b c k = 0 :=
  fun _ ↦ repCount_neg _ _ _ a b c
private lemma neg_rpg (a b c : ℕ) : ∀ k : ℤ, k < 0 → rpg a b c k = 0 :=
  fun _ ↦ repCount_neg _ _ _ a b c
private lemma neg_tpg (a b c : ℕ) : ∀ k : ℤ, k < 0 → tpg a b c k = 0 :=
  fun _ ↦ repCount_neg _ _ _ a b c

private lemma coeff_X_shift {F : ℤ⟦X⟧} {cnt : ℤ → ℕ} (hneg : ∀ k : ℤ, k < 0 → cnt k = 0)
    (hcoeff : ∀ n : ℕ, coeff n F = (cnt n : ℤ)) (N : ℕ) :
    coeff N (X * F) = (cnt ((N : ℤ) - 1) : ℤ) := by
  simpa only [pow_one, Nat.cast_one] using coeff_X_pow_mul_sub hneg hcoeff 1 N

private lemma coeff_X_pow_at (f : ℤ⟦X⟧) {cnt : ℤ → ℕ}
    (hneg : ∀ k : ℤ, k < 0 → cnt k = 0) (a b c d s N : ℕ) (hlt : d = 0 ∨ a * (d - 1) + b < c)
    (hge : ∀ K : ℕ, a * (K + d) + b = (a * K + s) + c)
    (hval : ∀ K : ℕ, coeff (a * K + s) f = (cnt K : ℤ)) :
    coeff (a * N + b) (X ^ c * f) = (cnt ((N : ℤ) - d) : ℤ) := by
  by_cases hNd : N < d
  · rcases hlt with rfl | hlt
    · exact absurd hNd (Nat.not_lt_zero N)
    · have hle := Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.le_sub_one_of_lt hNd)) b
      rw [coeff_X_pow_mul_eq_zero_of_lt _ (Nat.lt_of_le_of_lt hle hlt), hneg _ (by omega),
        Int.ofNat_zero]
  · obtain ⟨K, rfl⟩ : ∃ K, N = K + d := ⟨N - d, by omega⟩
    rw [hge K, coeff_X_pow_shift, show ((K + d : ℕ) : ℤ) - d = (K : ℤ) by omega, hval K]

private lemma of_int_eq {a b : ℕ} (h : (a : ℤ) = (b : ℤ)) : a = b := Int.natCast_inj.mp h

/-! ### Canonical Evaluators for Shifted 5-Dissection Quadratic Forms (`AAthm3` Eqs 28–29) -/

private lemma int_tri_two (n : ℤ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  obtain ⟨m, hm⟩ := (Int.even_mul_succ_self n).two_dvd; omega
private lemma int_triPred_two (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd; omega
private lemma int_tri_nn (n : ℤ) : 0 ≤ n * (n + 1) / 2 := by
  have := int_tri_two n; nlinarith [sq_nonneg n]
private lemma int_triPred_nn (n : ℤ) : 0 ≤ n * (n - 1) / 2 := by
  have := int_triPred_two n; nlinarith [sq_nonneg n]

/-- Shifted scaled quadratic evaluator $c + m (A t_n + B t_{-n}) / d \in \mathbb{N}$ on `ℤ`. -/
def fQuadShiftVal (c m A B d : ℕ) (n : ℤ) : ℕ :=
  c + m * ((A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2)).natAbs / d

theorem fQuadShiftVal_def (c m A B d : ℕ) (n : ℤ) : fQuadShiftVal c m A B d n =
    c + m * ((A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2)).natAbs / d := rfl

private lemma fQuad_nn (A B : ℕ) (n : ℤ) :
    0 ≤ (A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2) :=
  add_nonneg (mul_nonneg (Int.natCast_nonneg A) (int_tri_nn n))
    (mul_nonneg (Int.natCast_nonneg B) (int_triPred_nn n))

private lemma quad_sub_nn {a b : ℤ} (h0 : 0 ≤ b) (h1 : b ≤ a) (n : ℤ) :
    0 ≤ a * n ^ 2 - b * n := by
  rcases le_or_gt n 0 with hn | hn <;> [nlinarith [sq_nonneg n]; nlinarith [sq_nonneg (n - 1)]]

private lemma fQuadShiftVal_closed (c A B : ℕ) (a b : ℤ) (h0 : 0 ≤ b) (h1 : b ≤ a)
    (hab : 3 * ((A : ℤ) + B) = 5 * a ∧ 3 * ((B : ℤ) - A) = 5 * b) (n : ℤ) :
    (fQuadShiftVal c 6 A B 5 n : ℤ) = a * n ^ 2 - b * n + c := by
  have ht1 := int_tri_two n; have ht2 := int_triPred_two n
  have hnn := fQuad_nn A B n; have hq := quad_sub_nn h0 h1 n
  have heq : 6 * ((A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2)) =
      5 * (a * n ^ 2 - b * n) := by
    linear_combination 3 * (A : ℤ) * ht1 + 3 * (B : ℤ) * ht2 + n ^ 2 * hab.1 - n * hab.2
  have hnat : 6 * ((A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2)).natAbs =
      5 * (a * n ^ 2 - b * n).natAbs := by
    rw [← Int.ofNat_inj, Nat.cast_mul, Nat.cast_mul, Int.ofNat_natAbs_of_nonneg hnn,
      Int.ofNat_natAbs_of_nonneg hq]; exact_mod_cast heq
  rw [fQuadShiftVal_def, hnat, Nat.mul_div_right _ (by decide : 0 < 5), Nat.cast_add,
    Int.ofNat_natAbs_of_nonneg hq]; ring

/-- Closed integer formula `(fQuadShiftVal 5 6 5 45 5 n : ℤ) = 30 * n ^ 2 - 24 * n + 5`. -/
theorem fQuadShiftVal_five_45 (n : ℤ) :
    (fQuadShiftVal 5 6 5 45 5 n : ℤ) = 30 * n ^ 2 - 24 * n + 5 :=
  fQuadShiftVal_closed 5 5 45 30 24 (by decide) (by decide) ⟨by decide, by decide⟩ n

/-- Closed integer formula `(fQuadShiftVal 1 6 15 35 5 n : ℤ) = 30 * n ^ 2 - 12 * n + 1`. -/
theorem fQuadShiftVal_fifteen_35 (n : ℤ) :
    (fQuadShiftVal 1 6 15 35 5 n : ℤ) = 30 * n ^ 2 - 12 * n + 1 :=
  fQuadShiftVal_closed 1 15 35 30 12 (by decide) (by decide) ⟨by decide, by decide⟩ n

private lemma abs_le_of_sq_le {n : ℤ} {k : ℕ} (h : n ^ 2 ≤ k) : -(k : ℤ) ≤ n ∧ n ≤ k := by
  have habs : |n| ≤ k := by
    by_contra hlt; push Not at hlt; have : (k : ℤ) + 1 ≤ |n| := by omega
    nlinarith [sq_abs n]
  exact ⟨by linarith [neg_le_abs n], by linarith [le_abs_self n]⟩

private noncomputable def fQuadFiveMK (A B : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun k ↦
    (((Finset.Icc (-(k : ℤ)) k).filter fun n ↦ fQuadShiftVal 0 6 A B 5 n = k).card : ℤ)

private lemma expand_six_fQuad_eq (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (hval : ∀ n : ℤ, 6 * ((A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2)).toNat =
      5 * fQuadShiftVal 0 6 A B 5 n) :
    expand 6 (NeZero.ne 6) (fQuadPS A B ℤ) = expand 5 (NeZero.ne 5) (fQuadFiveMK A B) := by
  ext m; by_cases h5 : 5 ∣ m
  · obtain ⟨k, rfl⟩ := h5; rw [coeff_expand_mul, fQuadFiveMK, coeff_mk]
    by_cases h6 : 6 ∣ 5 * k
    · obtain ⟨j, hj⟩ := h6; rw [hj, coeff_expand_mul, coeff_fQuadPS]; congr 1; congr 1; ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]; have hv := hval n
      have hsq : n ^ 2 ≤ (A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2) := by
        have := int_tri_nn n; have := int_triPred_nn n
        have := int_tri_two n; have := int_triPred_two n; nlinarith
      exact ⟨fun ⟨_, hn⟩ ↦ ⟨abs_le_of_sq_le (by have := fQuad_nn A B n; omega), by omega⟩,
        fun ⟨_, hfk⟩ ↦ ⟨abs_le_of_sq_le (by have := fQuad_nn A B n; omega), by omega⟩⟩
    · rw [coeff_expand_of_not_dvd 6 (NeZero.ne 6) _ h6, eq_comm, Nat.cast_eq_zero,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n _ _; exact h6 ⟨((A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2)).toNat,
        by have := hval n; omega⟩
  · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5]; by_cases h6 : 6 ∣ m
    · obtain ⟨j, rfl⟩ := h6; rw [coeff_expand_mul, coeff_fQuadPS, Nat.cast_eq_zero,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n _ _; exact h5 ⟨fQuadShiftVal 0 6 A B 5 n, by have := hval n; omega⟩
    · exact coeff_expand_of_not_dvd 6 (NeZero.ne 6) _ h6

private lemma expand_six_fQuad_5_45 :
    expand 6 (NeZero.ne 6) (fQuadPS 5 45 ℤ) = expand 5 (NeZero.ne 5) (fQuadFiveMK 5 45) :=
  expand_six_fQuad_eq 5 45 (by decide) (by decide) fun n ↦ Int.ofNat_inj.mp <| by
    have h1 := fQuadShiftVal_closed 0 5 45 30 24 (by decide) (by decide) ⟨by decide, by decide⟩ n
    have hto := Int.toNat_of_nonneg (fQuad_nn 5 45 n)
    have h2 := int_tri_two n; have h3 := int_triPred_two n; push_cast at h1 hto ⊢; linarith

private lemma expand_six_fQuad_15_35 :
    expand 6 (NeZero.ne 6) (fQuadPS 15 35 ℤ) = expand 5 (NeZero.ne 5) (fQuadFiveMK 15 35) :=
  expand_six_fQuad_eq 15 35 (by decide) (by decide) fun n ↦ Int.ofNat_inj.mp <| by
    have h1 := fQuadShiftVal_closed 0 15 35 30 12 (by decide) (by decide) ⟨by decide, by decide⟩ n
    have hto := Int.toNat_of_nonneg (fQuad_nn 15 35 n)
    have h2 := int_tri_two n; have h3 := int_triPred_two n; push_cast at h1 hto ⊢; linarith

private lemma mem_range_tri_b1 {k n : ℕ} (hn : triVal n ≤ k) : n ∈ Finset.range (k + 1) := by
  rw [Finset.mem_range]; rw [triVal_eq] at hn
  have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n)); nlinarith

private lemma coeff_psi_card_b1 (k : ℕ) : coeff k (ramanujanPsi ℤ) =
    (((Finset.range (k + 1)).filter fun x ↦ triVal x = k).card : ℤ) := by
  classical
  by_cases hx : ∃ x : ℕ, triVal x = k
  · obtain ⟨x, rfl⟩ := hx
    have hflt : (Finset.range (triVal x + 1)).filter (fun y ↦ triVal y = triVal x) = {x} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, hy⟩ ↦ ?_, fun hy ↦ hy ▸ ⟨mem_range_tri_b1 le_rfl, rfl⟩⟩
      rw [triVal_eq, triVal_eq] at hy
      have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self y))
      have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self x)); nlinarith
    rw [hflt, Finset.card_singleton, Nat.cast_one, triVal_eq, coeff_ramanujanPsi_tri]
  · rw [coeff_ramanujanPsi_eq_zero ℤ fun n hn ↦ hx ⟨n, by rw [triVal_eq]; exact hn⟩,
      Finset.filter_eq_empty_iff.mpr (fun y _ hy ↦ hx ⟨y, hy⟩), Finset.card_empty, Nat.cast_zero]

private lemma coeff_shift_mk_fQuad (c A B : ℕ)
    (hquad : ∀ n : ℤ, n ^ 2 ≤ (fQuadShiftVal c 6 A B 5 n : ℤ) - c)
    (hshift : ∀ n : ℤ, fQuadShiftVal c 6 A B 5 n = c + fQuadShiftVal 0 6 A B 5 n) (N : ℕ) :
    coeff N (PsiE 2 * PsiE 3 * (X ^ c * fQuadFiveMK A B)) =
      (repCount triVal triVal (fQuadShiftVal c 6 A B 5) 2 3 1 N : ℤ) := by
  set G : ℤ⟦X⟧ := X ^ c * fQuadFiveMK A B
  have hB3 : ∀ {k : ℕ} {n : ℤ}, fQuadShiftVal c 6 A B 5 n ≤ k → n ∈ Finset.Icc (-(k : ℤ)) k :=
    fun {k n} hn ↦ Finset.mem_Icc.mpr (abs_le_of_sq_le (by have := hquad n; omega))
  have hG : ∀ k : ℕ, coeff k G =
      (((Finset.Icc (-(k : ℤ)) k).filter fun n ↦ fQuadShiftVal c 6 A B 5 n = k).card : ℤ) := by
    intro k; rw [PowerSeries.coeff_X_pow_mul']; split_ifs with hck
    · rw [fQuadFiveMK, coeff_mk]; congr 1; congr 1; ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, hn⟩ ↦ ⟨hB3 (by rw [hshift]; omega), by rw [hshift]; omega⟩,
        fun ⟨_, hn⟩ ↦ ⟨Finset.mem_Icc.mpr (abs_le_of_sq_le (by
          have := hquad n; have := hshift n; omega)), by have := hshift n; omega⟩⟩
    · symm; rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n _ hn; have := hshift n; omega
  have hrep := repCount_eq_coeff_expand_mul mem_range_tri_b1 mem_range_tri_b1 hB3
    coeff_psi_card_b1 coeff_psi_card_b1 hG (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 1) N
  rw [PowerSeries.expand_one] at hrep; exact hrep.symm

private lemma expand2_psi_mul {c : ℕ} [NeZero c] {r : ℤ⟦X⟧} {c2 : ℕ} [NeZero c2]
    (h : ramanujanPsi ℤ * expand c (NeZero.ne c) (ramanujanPsi ℤ) = r)
    (hc2 : 2 * c = c2 := by decide) :
    PsiE 2 * PsiE c2 = expand 2 (NeZero.ne 2) r := by
  have h2 := congrArg (expand 2 (NeZero.ne 2)) h
  rwa [map_mul, exp_exp, exp_congr _ (NeZero.ne c2) hc2] at h2

/-! ### Equations 1–3: `T(1,1,4)` -/

private lemma t114_ps :
    2 * (PsiE 1 * PsiE 1 * PsiE 4) = PhiE 1 * XE 2 * YE 2 + PhiE 1 * PhiE 6 * PsiE 6 := by
  have h2 := congrArg (expand 2 (NeZero.ne 2)) two_mul_ramanujanPsi_mul_expand_two
  rw [map_mul, map_mul, map_ofNat, exp_exp, map_add, map_mul, map_mul, exp_exp, exp_exp] at h2
  calc 2 * (PsiE 1 * PsiE 1 * PsiE 4)
      = PhiE 1 * (2 * PsiE 2 * PsiE 4) := by rw [psi_sq_e 1 2]; ring
    _ = _ := by change PhiE 1 * (2 * expand 2 _ _ * expand (2 * 2) _ _) = _; rw [h2]; ring

/-- Equation 1 of `\label{AAthm3}`: $2\,T(1,1,4; N) = rpg(1,2,2; N) + Rt(1,6,6; N)$. -/
theorem aathm3_eq1 (N : ℕ) : 2 * T 1 1 4 N = rpg 1 2 2 N + Rt 1 6 6 N := by
  have hc := congrArg (coeff N) t114_ps; rw [coeff_num_mul, coeff_T, map_add, coeff_rpg,
    coeff_Rt] at hc; exact of_int_eq (by push_cast; exact hc)

private lemma t114_dissect : 2 * (PsiE 1 * PsiE 1 * PsiE 4) =
    expand 2 (NeZero.ne 2) (PhiE 2 * XE 1 * YE 1 + PhiE 2 * PhiE 3 * PsiE 3) +
      X * expand 2 (NeZero.ne 2) (2 * (PsiE 4 * XE 1 * YE 1 + PhiE 3 * PsiE 3 * PsiE 4)) := by
  rw [t114_ps, phi_two 1 4 8]; simp only [map_add, map_mul, map_ofNat, exp_exp]; ring

/-- Equation 2 of `\label{AAthm3}`: $2\,T(1,1,4; 2N) = rpg(2,1,1; N) + Rt(2,3,3; N)$. -/
theorem aathm3_eq2 (N : ℕ) : 2 * T 1 1 4 (2 * N) = rpg 2 1 1 N + Rt 2 3 3 N := by
  have hc := (coeff_dissect_two t114_dissect N).1; rw [coeff_num_mul, coeff_T, map_add, coeff_rpg,
    coeff_Rt] at hc; push_cast at hc ⊢; exact of_int_eq (by push_cast; exact hc)

/-- Equation 3 of `\label{AAthm3}`: $T(1,1,4; 2N + 1) = tpg(4,1,1; N) + rT(3,3,4; N)$. -/
theorem aathm3_eq3 (N : ℕ) : T 1 1 4 (2 * N + 1) = tpg 4 1 1 N + rT 3 3 4 N := by
  have hc := (coeff_dissect_two t114_dissect N).2; rw [coeff_num_mul, coeff_T, coeff_num_mul,
    map_add, coeff_tpg, coeff_rT] at hc; push_cast at hc; exact of_int_eq (by omega)

/-! ### Equations 4–9: `T(1,1,8)` and `r(1,1,1)` -/

private lemma r144_sub_r1416_dissect :
    PhiE 1 * PhiE 4 * PhiE 4 - PhiE 1 * PhiE 4 * PhiE 16 =
      expand 4 (NeZero.ne 4) (2 * (X * (PhiE 1 * PhiE 1 * PsiE 8))) +
        X * expand 4 (NeZero.ne 4) (4 * (X * (PsiE 1 * PsiE 1 * PsiE 8))) +
        X ^ 2 * expand 4 (NeZero.ne 4) 0 + X ^ 3 * expand 4 (NeZero.ne 4) 0 := by
  have hsub : PhiE 4 - PhiE 16 = 2 * X ^ 4 * PsiE 32 := by
    have := phi_two 4 16 32; linear_combination this
  rw [show PhiE 1 * PhiE 4 * PhiE 4 - PhiE 1 * PhiE 4 * PhiE 16 =
    PhiE 1 * PhiE 4 * (PhiE 4 - PhiE 16) by ring, hsub]
  simp only [map_zero, mul_zero, add_zero, map_mul, map_ofNat, expand_X, exp_exp]
  nth_rw 1 [phi_two 1 4 8]
  change (PhiE 4 + 2 * X ^ 1 * PsiE 8) * PhiE 4 * (2 * X ^ 4 * PsiE 32) =
    2 * (X ^ 4 * (PhiE 4 * PhiE 4 * PsiE 32)) + X * (4 * (X ^ 4 * (PsiE 4 * PsiE 4 * PsiE 32)))
  rw [psi_sq_e 4 8]; ring

/-- Integer form of Equation 4: $4\,T(1,1,8; N) = r(1,4,4; 4N + 5) - r(1,4,16; 4N + 5)$. -/
theorem aathm3_eq4_int (N : ℕ) :
    4 * (T 1 1 8 N : ℤ) = (r 1 4 4 (4 * N + 5) : ℤ) - r 1 4 16 (4 * N + 5) := by
  have hc := (coeff_dissect_four r144_sub_r1416_dissect (N + 1)).2.1
  rw [show 4 * (N + 1) + 1 = 4 * N + 5 by ring, map_sub, coeff_r, coeff_r, coeff_num_mul,
    coeff_X_succ_eq, coeff_T] at hc; push_cast at hc; linarith

/-- Equation 4 of `\label{AAthm3}`: $4\,T(1,1,8; N) = r(1,4,4; 4N + 5) - r(1,4,16; 4N + 5)$. -/
theorem aathm3_eq4 (N : ℕ) : 4 * T 1 1 8 N = r 1 4 4 (4 * N + 5) - r 1 4 16 (4 * N + 5) := by
  have := aathm3_eq4_int N; omega

private lemma t118_dissect :
    PsiE 1 * PsiE 1 * PsiE 8 = expand 2 (NeZero.ne 2) (PsiE 1 * PsiE 2 * PsiE 2) +
      X * expand 2 (NeZero.ne 2) (2 * (PsiE 1 * PsiE 4 * PsiE 4)) := by
  calc PsiE 1 * PsiE 1 * PsiE 8
      = (PhiE 4 + 2 * X ^ 1 * PsiE 8) * PsiE 2 * PsiE 8 := by rw [psi_sq_e 1 2, phi_two 1 4 8]
    _ = PsiE 2 * (PhiE 4 * PsiE 8) + X * (2 * PsiE 2 * PsiE 8 * PsiE 8) := by ring
    _ = _ := by rw [← psi_sq_e 4 8]; simp only [map_mul, map_ofNat, exp_exp]; ring

/-- Equation 5 of `\label{AAthm3}`: $T(1,1,8; 2N) = T(1,2,2; N)$. -/
theorem aathm3_eq5 (N : ℕ) : T 1 1 8 (2 * N) = T 1 2 2 N := by
  have hc := (coeff_dissect_two t118_dissect N).1
  rw [coeff_T, coeff_T] at hc; push_cast at hc; exact of_int_eq hc

/-- Equation 6 of `\label{AAthm3}`: $T(1,1,8; 2N + 1) = 2\,T(1,4,4; N)$. -/
theorem aathm3_eq6 (N : ℕ) : T 1 1 8 (2 * N + 1) = 2 * T 1 4 4 N := by
  have hc := (coeff_dissect_two t118_dissect N).2; rw [coeff_T, coeff_num_mul, coeff_T] at hc
  push_cast at hc ⊢; exact of_int_eq (by push_cast; exact hc)

/-- Integer form of Equation 7: $r(1,1,1; N) = r(1,1,4; N) + r(1,4,4; 4N) - r(1,4,16; 4N)$. -/
theorem aathm3_eq7_int (N : ℕ) :
    (r 1 1 1 N : ℤ) = r 1 1 4 N + r 1 4 4 (4 * N) - r 1 4 16 (4 * N) := by
  have hc0 := (coeff_dissect_four r144_sub_r1416_dissect N).1
  rw [map_sub, coeff_r, coeff_r] at hc0; push_cast at hc0
  have h1 : PhiE 1 * PhiE 1 * PhiE 1 - PhiE 1 * PhiE 1 * PhiE 4 =
      2 * (X * (PhiE 1 * PhiE 1 * PsiE 8)) := by
    have hp := phi_two 1 4 8; linear_combination PhiE 1 * PhiE 1 * hp
  have hc1 := congrArg (coeff N) h1; rw [map_sub, coeff_r, coeff_r] at hc1; linarith

/-- Equation 7: $r(1,1,1; N) = r(1,1,4; N) + r(1,4,4; 4N) - r(1,4,16; 4N)$. -/
theorem aathm3_eq7 (N : ℕ) : r 1 1 1 N = r 1 1 4 N + r 1 4 4 (4 * N) - r 1 4 16 (4 * N) := by
  have := aathm3_eq7_int N; omega

/-- Equation 8 of `\label{AAthm3}`: $r(1,4,4; 4N + 2) = r(1,4,16; 4N + 2)$. -/
theorem aathm3_eq8 (N : ℕ) : r 1 4 4 (4 * N + 2) = r 1 4 16 (4 * N + 2) := by
  have hc := (coeff_dissect_four r144_sub_r1416_dissect N).2.2.1; rw [map_sub, coeff_r, coeff_r,
    map_zero] at hc; push_cast at hc; exact of_int_eq (sub_eq_zero.mp hc)

/-- Equation 9 of `\label{AAthm3}`: $r(1,4,4; 4N + 3) = r(1,4,16; 4N + 3)$. -/
theorem aathm3_eq9 (N : ℕ) : r 1 4 4 (4 * N + 3) = r 1 4 16 (4 * N + 3) := by
  have hc := (coeff_dissect_four r144_sub_r1416_dissect N).2.2.2; rw [map_sub, coeff_r, coeff_r,
    map_zero] at hc; push_cast at hc; exact of_int_eq (sub_eq_zero.mp hc)

/-! ### Equations 10–13: `T(2,3,3)` -/

private lemma t233_two_dissect : PsiE 2 * PsiE 3 * PsiE 3 =
    expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (PhiE 3 * PhiE 3 * PsiE 2) +
      X * expand 2 (NeZero.ne 2) (PhiE 1 * PhiE 3 * PsiE 6)) +
      X * expand 2 (NeZero.ne 2) (2 * (X * (PsiE 1 * PsiE 3 * PsiE 12))) := by
  have h3 := expand2_psi_mul ramanujanPsi_mul_expand_three (c2 := 6)
  rw [psi_phi_dissect 3 6 12 24]
  calc (PsiE 2 * PsiE 6) * (PhiE 12 + 2 * X ^ 3 * PsiE 24)
      = (PsiE 2 * PsiE 6) * PhiE 12 + 2 * X ^ 3 * (PsiE 2 * PsiE 6 * PsiE 24) := by ring
    _ = _ := by nth_rw 1 [h3]; simp only [map_add, map_mul, map_ofNat, expand_X, exp_exp]; ring

/-- Equation 10 of `\label{AAthm3}`: $T(2,3,3; 4N) = Rt(3,3,2; N)$. -/
theorem aathm3_eq10 (N : ℕ) : T 2 3 3 (4 * N) = Rt 3 3 2 N := by
  have hev := (coeff_dissect_two t233_two_dissect (2 * N)).1
  rw [show 2 * (2 * N) = 4 * N by ring, dissect2_0, coeff_T, coeff_Rt] at hev
  push_cast at hev; exact of_int_eq hev

/-- Equation 11 of `\label{AAthm3}`: $T(2,3,3; 4N + 1) = 2\,T(1,3,12; 2N - 1)$. -/
theorem aathm3_eq11 (N : ℕ) : T 2 3 3 (4 * N + 1) = 2 * T 1 3 12 (2 * (N : ℤ) - 1) := by
  have hod := (coeff_dissect_two t233_two_dissect (2 * N)).2
  rw [show 2 * (2 * N) + 1 = 4 * N + 1 by ring, coeff_T, coeff_num_mul,
    coeff_X_shift (neg_T 1 3 12) (coeff_T _ _ _) (2 * N)] at hod
  push_cast at hod; exact of_int_eq (by push_cast; exact hod)

/-- Equation 12 of `\label{AAthm3}`: $T(2,3,3; 4N + 2) = Rt(1,3,6; N)$. -/
theorem aathm3_eq12 (N : ℕ) : T 2 3 3 (4 * N + 2) = Rt 1 3 6 N := by
  have hev := (coeff_dissect_two t233_two_dissect (2 * N + 1)).1
  rw [show 2 * (2 * N + 1) = 4 * N + 2 by ring, dissect2_1, coeff_T, coeff_Rt] at hev
  push_cast at hev; exact of_int_eq hev

/-- Equation 13 of `\label{AAthm3}`: $T(2,3,3; 4N + 3) = 2\,T(1,3,12; 2N)$. -/
theorem aathm3_eq13 (N : ℕ) : T 2 3 3 (4 * N + 3) = 2 * T 1 3 12 (2 * N) := by
  have hod := (coeff_dissect_two t233_two_dissect (2 * N + 1)).2
  rw [show 2 * (2 * N + 1) + 1 = 4 * N + 3 by ring, coeff_T, coeff_num_mul, coeff_X_succ_eq,
    coeff_T] at hod; push_cast at hod; exact of_int_eq (by push_cast; exact hod)

/-! ### Equations 14–18: `T(2,7,7)` (Erratum 3 Repaired in Eq. 14) -/

private noncomputable def t277OddCore : ℤ⟦X⟧ :=
  expand 2 (NeZero.ne 2) (PhiE 14 * PsiE 4 * PsiE 14 + X ^ 3 * (PhiE 2 * PsiE 14 * PsiE 28)) +
    X * expand 2 (NeZero.ne 2) (PsiE 1 * PsiE 7 * PsiE 14)

private lemma t277_two_dissect : PsiE 2 * PsiE 7 * PsiE 7 =
    expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2)
      (PhiE 7 * PhiE 14 * PsiE 4 + X ^ 3 * (PhiE 2 * PhiE 7 * PsiE 28)) +
        X * expand 2 (NeZero.ne 2) (PhiE 7 * PsiE 1 * PsiE 7)) +
      X * expand 2 (NeZero.ne 2) (2 * (X ^ 3 * t277OddCore)) := by
  rw [psi_phi_dissect 7 14 28 56, expand2_psi_mul ramanujanPsi_mul_expand_seven (c2 := 14),
    t277OddCore]
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X, exp_exp]; ring

/-- Equation 14 (repaired line 1179): $T(2,7,7; 4N) = Rt(7,14,4; N) + Rt(2,7,28; N - 3)$. -/
theorem aathm3_eq14 (N : ℕ) : T 2 7 7 (4 * N) = Rt 7 14 4 N + Rt 2 7 28 ((N : ℤ) - 3) := by
  have hev := (coeff_dissect_two t277_two_dissect (2 * N)).1
  rw [show 2 * (2 * N) = 4 * N by ring, dissect2_0, coeff_T, map_add, coeff_Rt,
    coeff_X_pow_mul_sub (neg_Rt 2 7 28) (coeff_Rt _ _ _) 3 N] at hev
  push_cast at hev; exact of_int_eq (by push_cast; exact hev)

/-- Equation 15 of `\label{AAthm3}`: $T(2,7,7; 4N + 2) = rT(7,1,7; N)$. -/
theorem aathm3_eq15 (N : ℕ) : T 2 7 7 (4 * N + 2) = rT 7 1 7 N := by
  have hev := (coeff_dissect_two t277_two_dissect (2 * N + 1)).1
  rw [show 2 * (2 * N + 1) = 4 * N + 2 by ring, dissect2_1, coeff_T, coeff_rT] at hev
  push_cast at hev; exact of_int_eq hev

private lemma t277_odd_8_dissect :
    PhiE 14 * PsiE 4 * PsiE 14 + X ^ 3 * (PhiE 2 * PsiE 14 * PsiE 28) =
      expand 2 (NeZero.ne 2) (PhiE 7 * PsiE 2 * PsiE 7) +
        X * expand 2 (NeZero.ne 2) (X * (PhiE 1 * PsiE 7 * PsiE 14)) := by
  simp only [map_mul, expand_X, exp_exp]; ring

/-- Equation 16 of `\label{AAthm3}`: $T(2,7,7; 8N + 3) = 2\,rT(1,7,14; N - 2)$. -/
theorem aathm3_eq16 (N : ℕ) : T 2 7 7 (8 * N + 3) = 2 * rT 1 7 14 ((N : ℤ) - 2) := by
  have hod := (coeff_dissect_two t277_two_dissect (4 * N + 1)).2
  have hc := coeff_X_pow_at t277OddCore (cnt := fun k ↦ rT 1 7 14 (k - 1))
    (fun k hk ↦ neg_rT 1 7 14 _ (by omega)) 4 1 3 1 2 N (by decide) (fun _ ↦ by ring) fun K ↦ by
      rw [t277OddCore, show 4 * K + 2 = 2 * (2 * K + 1) by ring, dissect2_0,
        (coeff_dissect_two t277_odd_8_dissect K).2,
        coeff_X_shift (neg_rT 1 7 14) (coeff_rT _ _ _)]
  rw [show 2 * (4 * N + 1) + 1 = 8 * N + 3 by ring, coeff_T, coeff_num_mul, hc,
    show (N : ℤ) - (1 : ℕ) - 1 = (N : ℤ) - 2 by omega] at hod
  push_cast at hod; exact of_int_eq (by push_cast; exact hod)

/-- Equation 17 of `\label{AAthm3}`: $T(2,7,7; 8N + 7) = 2\,rT(7,2,7; N)$. -/
theorem aathm3_eq17 (N : ℕ) : T 2 7 7 (8 * N + 7) = 2 * rT 7 2 7 N := by
  have hod := (coeff_dissect_two t277_two_dissect (4 * N + 3)).2
  rw [show 2 * (4 * N + 3) + 1 = 8 * N + 7 by ring, coeff_T, coeff_num_mul,
    show 4 * N + 3 = 2 * (2 * N) + 3 by ring, coeff_X_pow_shift, t277OddCore, dissect2_0,
    (coeff_dissect_two t277_odd_8_dissect N).1, coeff_rT] at hod
  push_cast at hod; exact of_int_eq (by push_cast; exact hod)

/-- Equation 18 of `\label{AAthm3}`: $T(2,7,7; 4N + 1) = 2\,T(1,7,14; N - 2)$. -/
theorem aathm3_eq18 (N : ℕ) : T 2 7 7 (4 * N + 1) = 2 * T 1 7 14 ((N : ℤ) - 2) := by
  have hod := (coeff_dissect_two t277_two_dissect (2 * N)).2
  have hc := coeff_X_pow_at t277OddCore (neg_T 1 7 14) 2 0 3 2 1 N (by decide) (fun _ ↦ by ring)
    fun K ↦ by rw [t277OddCore, dissect2_1, coeff_T]
  rw [add_zero] at hc; rw [show 2 * (2 * N) + 1 = 4 * N + 1 by ring, coeff_T, coeff_num_mul,
    hc] at hod; push_cast at hod; exact of_int_eq (by push_cast; exact hod)

/-! ### Equations 19–30: `T(2,5,5)` (Errata 4, 5, 6, 7, 8 Repaired) -/

private lemma t255_four_a : PsiE 2 * PsiE 5 * PsiE 5 =
    expand 4 (NeZero.ne 4) (PhiE 5 * PhiE 30 * PsiE 3 + X ^ 3 * (PhiE 5 * XE 1 * YE 10)) +
      X * expand 4 (NeZero.ne 4)
        (2 * (X * (PhiE 30 * PsiE 10 * PsiE 3)) + 2 * (X ^ 4 * (PsiE 10 * XE 1 * YE 10))) +
      X ^ 2 * expand 4 (NeZero.ne 4)
        (PhiE 5 * XE 1 * XE 20 + 2 * (X ^ 7 * (PhiE 5 * PsiE 3 * PsiE 60))) +
      X ^ 3 * expand 4 (NeZero.ne 4)
        (2 * (X * (PsiE 10 * XE 1 * XE 20)) + 4 * (X ^ 8 * (PsiE 3 * PsiE 10 * PsiE 60))) := by
  rw [psi_phi_dissect 5 10 20 40, expand2_psi_mul ramanujanPsi_mul_expand_five_a (c2 := 10)]
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X, exp_exp]
  rw [show expand (2 * 15) (mul_ne_zero (NeZero.ne 2) (NeZero.ne 15)) (ramanujanPhi ℤ) =
    PhiE 30 from rfl, phi_two 30 120 240]; ring

private lemma t255_four_b : PsiE 2 * PsiE 5 * PsiE 5 =
    expand 4 (NeZero.ne 4) (PhiE 5 * XE 4 * XE 5 + 2 * (X ^ 3 * (PhiE 5 * PsiE 12 * PsiE 15))) +
      X * expand 4 (NeZero.ne 4)
        (2 * (X * (PsiE 10 * XE 4 * XE 5)) + 4 * (X ^ 4 * (PsiE 10 * PsiE 12 * PsiE 15))) +
      X ^ 2 * expand 4 (NeZero.ne 4)
        (PhiE 5 * XE 5 * YE 2 + X * (PhiE 5 * PhiE 6 * PsiE 15)) +
      X ^ 3 * expand 4 (NeZero.ne 4)
        (2 * (X * (PsiE 10 * XE 5 * YE 2)) + 2 * (X ^ 2 * (PhiE 6 * PsiE 10 * PsiE 15))) := by
  rw [psi_phi_dissect 5 10 20 40, expand2_psi_mul ramanujanPsi_mul_expand_five_b (c2 := 10)]
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X, exp_exp]; ring

/-- Equation 19 of `\label{AAthm3}`: $T(2,5,5; 4N) = Rt(5,30,3; N) + rpg(5,1,10; N - 3)$. -/
theorem aathm3_eq19 (N : ℕ) : T 2 5 5 (4 * N) = Rt 5 30 3 N + rpg 5 1 10 ((N : ℤ) - 3) := by
  have hc := (coeff_dissect_four t255_four_a N).1; rw [coeff_T, map_add, coeff_Rt,
    coeff_X_pow_mul_sub (neg_rpg 5 1 10) (coeff_rpg _ _ _) 3 N] at hc
  push_cast at hc; exact of_int_eq (by push_cast; exact hc)

/-- Equation 20 of `\label{AAthm3}`: $T(2,5,5; 4N) = rP(5,4,5; N) + 2\,rT(5,12,15; N - 3)$. -/
theorem aathm3_eq20 (N : ℕ) : T 2 5 5 (4 * N) = rP 5 4 5 N + 2 * rT 5 12 15 ((N : ℤ) - 3) := by
  have hc := (coeff_dissect_four t255_four_b N).1; rw [coeff_T, map_add, coeff_rP, coeff_num_mul,
    coeff_X_pow_mul_sub (neg_rT 5 12 15) (coeff_rT _ _ _) 3 N] at hc
  push_cast at hc; exact of_int_eq (by push_cast; exact hc)

/-- Equation 21 (repaired): $T(2,5,5; 4N + 1) = 2\,tP(10,4,5; N - 1) + 4\,T(10,12,15; N - 4)$. -/
theorem aathm3_eq21 (N : ℕ) :
    T 2 5 5 (4 * N + 1) = 2 * tP 10 4 5 ((N : ℤ) - 1) + 4 * T 10 12 15 ((N : ℤ) - 4) := by
  have hc := (coeff_dissect_four t255_four_b N).2.1
  rw [coeff_T, map_add, coeff_num_mul, coeff_X_shift (neg_tP 10 4 5) (coeff_tP _ _ _) N,
    coeff_num_mul, coeff_X_pow_mul_sub (neg_T 10 12 15) (coeff_T _ _ _) 4 N] at hc
  push_cast at hc; exact of_int_eq (by push_cast; exact hc)

/-- Equation 22: $T(2,5,5; 4N + 1) = 2\,rT(30,10,3; N - 1) + 2\,tpg(10,1,10; N - 4)$. -/
theorem aathm3_eq22 (N : ℕ) :
    T 2 5 5 (4 * N + 1) = 2 * rT 30 10 3 ((N : ℤ) - 1) + 2 * tpg 10 1 10 ((N : ℤ) - 4) := by
  have hc := (coeff_dissect_four t255_four_a N).2.1
  rw [coeff_T, map_add, coeff_num_mul, coeff_X_shift (neg_rT 30 10 3) (coeff_rT _ _ _) N,
    coeff_num_mul, coeff_X_pow_mul_sub (neg_tpg 10 1 10) (coeff_tpg _ _ _) 4 N] at hc
  push_cast at hc; exact of_int_eq (by push_cast; exact hc)

/-- Equation 23 of `\label{AAthm3}`: $T(2,5,5; 4N + 2) = rP(5,1,20; N) + 2\,rT(5,3,60; N - 7)$. -/
theorem aathm3_eq23 (N : ℕ) :
    T 2 5 5 (4 * N + 2) = rP 5 1 20 N + 2 * rT 5 3 60 ((N : ℤ) - 7) := by
  have hc := (coeff_dissect_four t255_four_a N).2.2.1; rw [coeff_T, map_add, coeff_rP,
    coeff_num_mul, coeff_X_pow_mul_sub (neg_rT 5 3 60) (coeff_rT _ _ _) 7 N] at hc
  push_cast at hc; exact of_int_eq (by push_cast; exact hc)

/-- Equation 24 of `\label{AAthm3}`: $T(2,5,5; 4N + 2) = rpg(5,5,2; N) + Rt(5,6,15; N - 1)$. -/
theorem aathm3_eq24 (N : ℕ) : T 2 5 5 (4 * N + 2) = rpg 5 5 2 N + Rt 5 6 15 ((N : ℤ) - 1) := by
  have hc := (coeff_dissect_four t255_four_b N).2.2.1; rw [coeff_T, map_add, coeff_rpg,
    coeff_X_shift (neg_Rt 5 6 15) (coeff_Rt _ _ _) N] at hc
  push_cast at hc; exact of_int_eq (by push_cast; exact hc)

/-- Equation 25 (repaired): $T(2,5,5; 4N + 3) = 2\,tP(10,1,20; N - 1) + 4\,T(3,10,60; N - 8)$. -/
theorem aathm3_eq25 (N : ℕ) :
    T 2 5 5 (4 * N + 3) = 2 * tP 10 1 20 ((N : ℤ) - 1) + 4 * T 3 10 60 ((N : ℤ) - 8) := by
  have hc := (coeff_dissect_four t255_four_a N).2.2.2
  rw [coeff_T, map_add, coeff_num_mul, coeff_X_shift (neg_tP 10 1 20) (coeff_tP _ _ _) N,
    coeff_num_mul, coeff_X_pow_mul_sub (neg_T 3 10 60) (coeff_T _ _ _) 8 N] at hc
  push_cast at hc; exact of_int_eq (by push_cast; exact hc)

/-- Alternative `4N + 3`: $T(2,5,5; 4N + 3) = 2\,tpg(10,5,2; N - 1) + 2\,rT(6,10,15; N - 2)$. -/
theorem aathm3_eq25_alt (N : ℕ) :
    T 2 5 5 (4 * N + 3) = 2 * tpg 10 5 2 ((N : ℤ) - 1) + 2 * rT 6 10 15 ((N : ℤ) - 2) := by
  have hc := (coeff_dissect_four t255_four_b N).2.2.2
  rw [coeff_T, map_add, coeff_num_mul, coeff_X_shift (neg_tpg 10 5 2) (coeff_tpg _ _ _) N,
    coeff_num_mul, coeff_X_pow_mul_sub (neg_rT 6 10 15) (coeff_rT _ _ _) 2 N] at hc
  push_cast at hc; exact of_int_eq (by push_cast; exact hc)

private noncomputable def phi6Psi10Psi15Branch : ℕ → ℤ⟦X⟧
  | 0 => PhiE 30 * PsiE 2 * PsiE 3
  | 1 => 2 * (PsiE 2 * PsiE 3 * (X * fQuadFiveMK 15 35))
  | 4 => 2 * (PsiE 2 * PsiE 3 * (X ^ 4 * fQuadFiveMK 5 45))
  | _ => 0

private lemma phi6_psi10_psi15_five_dissect : PhiE 6 * PsiE 10 * PsiE 15 =
    ∑ r ∈ Finset.range 5, X ^ r * expand 5 (NeZero.ne 5) (phi6Psi10Psi15Branch r) := by
  have h5 := congrArg (expand 6 (NeZero.ne 6)) ramanujanPhi_five_dissect
  rw [map_add, map_add, exp_exp, map_mul, map_mul, map_ofNat, expand_X, map_mul, map_mul,
    map_ofNat, map_pow, expand_X, expand_six_fQuad_15_35, expand_six_fQuad_5_45] at h5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, phi6Psi10Psi15Branch,
    zero_add, map_zero, mul_zero, add_zero, pow_zero, one_mul, pow_one]
  change expand 6 _ (ramanujanPhi ℤ) * PsiE 10 * PsiE 15 = _
  rw [h5]; simp only [map_mul, map_pow, map_ofNat, expand_X, exp_exp]; ring

private lemma rT6_10_15_five (r : ℕ) (hr : r < 5) (K : ℕ) :
    (rT 6 10 15 (5 * (K : ℤ) + r) : ℤ) = coeff K (phi6Psi10Psi15Branch r) := by
  rw [show (5 * (K : ℤ) + r) = ((5 * K + r : ℕ) : ℤ) by push_cast; rfl,
    ← coeff_rT (NeZero.ne 6) (NeZero.ne 10) (NeZero.ne 15) (5 * K + r)]
  exact coeff_dissect_add_mod (NeZero.ne 5) phi6_psi10_psi15_five_dissect hr K

private lemma aathm3_five_sub (r : ℕ) (hr : r < 5) (N : ℕ) :
    (T 2 5 5 ((20 * N + (4 * r + 11) : ℕ)) : ℤ) =
      2 * tpg 10 5 2 ((5 * N + (r + 1) : ℕ)) + 2 * coeff N (phi6Psi10Psi15Branch r) := by
  have h := aathm3_eq25_alt (5 * N + (r + 2)); have hc := rT6_10_15_five r hr N
  rw [show 4 * ((5 * N + (r + 2) : ℕ) : ℤ) + 3 = ((20 * N + (4 * r + 11) : ℕ) : ℤ) by omega,
    show ((5 * N + (r + 2) : ℕ) : ℤ) - 1 = ((5 * N + (r + 1) : ℕ) : ℤ) by omega,
    show ((5 * N + (r + 2) : ℕ) : ℤ) - 2 = 5 * (N : ℤ) + r by omega] at h; omega

/-- Equation 26 (repaired): $T(2,5,5; 20N + 11) = 2\,tpg(10,5,2; 5N + 1) + 2\,rT(30,2,3; N)$. -/
theorem aathm3_eq26 (N : ℕ) :
    T 2 5 5 (20 * N + 11) = 2 * tpg 10 5 2 (5 * N + 1) + 2 * rT 30 2 3 N := by
  have h := aathm3_five_sub 0 (by decide) N
  rw [show phi6Psi10Psi15Branch 0 = PhiE 30 * PsiE 2 * PsiE 3 from rfl, coeff_rT] at h
  exact of_int_eq (by push_cast at h ⊢; exact h)

/-- Equation 27 of `\label{AAthm3}`: $T(2,5,5; 20N + 3) = 2\,tpg(10,5,2; 5N - 1)$. -/
theorem aathm3_eq27 (N : ℕ) : T 2 5 5 (20 * N + 3) = 2 * tpg 10 5 2 (5 * (N : ℤ) - 1) := by
  rcases N with _ | M
  · have h := aathm3_eq25_alt 0; simp only [mul_zero, zero_add, Nat.cast_zero] at h ⊢
    rwa [neg_rT 6 10 15 _ (by decide), mul_zero, add_zero] at h
  · have h := aathm3_five_sub 3 (by decide) M
    rw [show phi6Psi10Psi15Branch 3 = 0 from rfl, map_zero, mul_zero, add_zero,
      show 20 * M + (4 * 3 + 11) = 20 * (M + 1) + 3 by ring] at h
    rw [show (5 * ((M + 1 : ℕ) : ℤ) - 1) = ((5 * M + (3 + 1) : ℕ) : ℤ) by omega]
    exact of_int_eq (by push_cast at h ⊢; exact h)

private lemma coeff_five_fQuad (c A B N : ℕ)
    (heq : expand 6 (NeZero.ne 6) (fQuadPS A B ℤ) = expand 5 (NeZero.ne 5) (fQuadFiveMK A B)) :
    coeff (5 * N) (PsiE 10 * PsiE 15 * (X ^ (5 * c) * expand 6 (NeZero.ne 6) (fQuadPS A B ℤ))) =
      coeff N (PsiE 2 * PsiE 3 * (X ^ c * fQuadFiveMK A B)) := by
  rw [heq, show PsiE 10 * PsiE 15 * (X ^ (5 * c) * expand 5 (NeZero.ne 5) (fQuadFiveMK A B)) =
      expand 5 (NeZero.ne 5) (PsiE 2 * PsiE 3 * (X ^ c * fQuadFiveMK A B))
    by simp only [map_mul, map_pow, expand_X, exp_exp]; ring, coeff_expand_mul]

/-- Generating-function coefficient form of Equation 28 of `\label{AAthm3}`. -/
theorem aathm3_eq28_coeff (N : ℕ) : (T 2 5 5 (20 * N + 7) : ℤ) = 2 * tpg 10 5 2 (5 * N) +
    4 * coeff (5 * N) (expand 10 (NeZero.ne 10) (ramanujanPsi ℤ) *
      expand 15 (NeZero.ne 15) (ramanujanPsi ℤ) *
      (X ^ 25 * expand 6 (NeZero.ne 6) (fQuadPS 5 45 ℤ))) := by
  rw [show (25 : ℕ) = 5 * 5 by rfl, coeff_five_fQuad 5 5 45 N expand_six_fQuad_5_45]
  rcases N with _ | M
  · have h := aathm3_eq25_alt 1; simp only [mul_zero, zero_add, Nat.cast_zero]
    rw [show PsiE 2 * PsiE 3 * (X ^ 5 * fQuadFiveMK 5 45) =
        X ^ 5 * (PsiE 2 * PsiE 3 * fQuadFiveMK 5 45) by ring,
      coeff_X_pow_mul_eq_zero_of_lt _ (by decide : 0 < 5), mul_zero, add_zero]
    rw [show ((1 : ℕ) : ℤ) - 1 = 0 by decide, show ((1 : ℕ) : ℤ) - 2 = -1 by decide,
      neg_rT 6 10 15 _ (by decide), mul_zero, add_zero] at h; exact_mod_cast h
  · have h := aathm3_five_sub 4 (by decide) M
    rw [show phi6Psi10Psi15Branch 4 = 2 * (PsiE 2 * PsiE 3 * (X ^ 4 * fQuadFiveMK 5 45)) from rfl,
      coeff_num_mul, show 20 * M + (4 * 4 + 11) = 20 * (M + 1) + 7 by ring,
      show 5 * M + (4 + 1) = 5 * (M + 1) by ring] at h
    rw [show PsiE 2 * PsiE 3 * (X ^ 5 * fQuadFiveMK 5 45) =
      X * (PsiE 2 * PsiE 3 * (X ^ 4 * fQuadFiveMK 5 45)) by ring, coeff_X_succ_eq]
    push_cast at h ⊢; linarith

/-- Equation 28 (repaired): $T(2,5,5; 20N + 7) = 2\,tpg(10,5,2; 5N) +
4\,\mathrm{repCount}(t_l, t_m, 30 n^2 - 24 n + 5; 2, 3, 1; N)$. -/
theorem aathm3_eq28 (N : ℕ) : T 2 5 5 (20 * N + 7) =
    2 * tpg 10 5 2 (5 * N) + 4 * repCount triVal triVal (fQuadShiftVal 5 6 5 45 5) 2 3 1 N := by
  have hc := aathm3_eq28_coeff N
  rw [show (25 : ℕ) = 5 * 5 by rfl, coeff_five_fQuad 5 5 45 N expand_six_fQuad_5_45,
    coeff_shift_mk_fQuad 5 5 45 (fun n ↦ by
      rw [fQuadShiftVal_five_45]; push_cast
      have := quad_sub_nn (a := 29) (b := 24) (by decide) (by decide) n; linarith)
    (fun n ↦ by simp [fQuadShiftVal_def]) N] at hc; omega

/-- Generating-function coefficient form of Equation 29 of `\label{AAthm3}`. -/
theorem aathm3_eq29_coeff (N : ℕ) : (T 2 5 5 (20 * N + 15) : ℤ) = 2 * tpg 10 5 2 (5 * N + 2) +
    4 * coeff (5 * N) (expand 10 (NeZero.ne 10) (ramanujanPsi ℤ) *
      expand 15 (NeZero.ne 15) (ramanujanPsi ℤ) *
      (X ^ 5 * expand 6 (NeZero.ne 6) (fQuadPS 15 35 ℤ))) := by
  have h := aathm3_five_sub 1 (by decide) N
  rw [show phi6Psi10Psi15Branch 1 = 2 * (PsiE 2 * PsiE 3 * (X ^ 1 * fQuadFiveMK 15 35)) by
    simp [phi6Psi10Psi15Branch], coeff_num_mul] at h
  rw [show (X ^ 5 : ℤ⟦X⟧) = X ^ (5 * 1) by rfl,
    coeff_five_fQuad 1 15 35 N expand_six_fQuad_15_35]; push_cast at h ⊢; linarith

/-- Equation 29 (repaired): $T(2,5,5; 20N + 15) = 2\,tpg(10,5,2; 5N + 2) +
4\,\mathrm{repCount}(t_l, t_m, 30 n^2 - 12 n + 1; 2, 3, 1; N)$. -/
theorem aathm3_eq29 (N : ℕ) : T 2 5 5 (20 * N + 15) = 2 * tpg 10 5 2 (5 * N + 2) +
    4 * repCount triVal triVal (fQuadShiftVal 1 6 15 35 5) 2 3 1 N := by
  have hc := aathm3_eq29_coeff N
  rw [show (X ^ 5 : ℤ⟦X⟧) = X ^ (5 * 1) by rfl, coeff_five_fQuad 1 15 35 N expand_six_fQuad_15_35,
    coeff_shift_mk_fQuad 1 15 35 (fun n ↦ by
      rw [fQuadShiftVal_fifteen_35]; push_cast
      have := quad_sub_nn (a := 29) (b := 12) (by decide) (by decide) n; linarith)
    (fun n ↦ by simp [fQuadShiftVal_def]) N] at hc; omega

/-- Equation 30 of `\label{AAthm3}`: $T(2,5,5; 20N + 19) = 2\,tpg(10,5,2; 5N + 3)$. -/
theorem aathm3_eq30 (N : ℕ) : T 2 5 5 (20 * N + 19) = 2 * tpg 10 5 2 (5 * N + 3) := by
  have h := aathm3_five_sub 2 (by decide) N
  rw [show phi6Psi10Psi15Branch 2 = 0 from rfl, map_zero, mul_zero, add_zero] at h
  exact of_int_eq (by push_cast at h ⊢; exact h)

/-! ### Equations 31–35: `T(2,15,15)` -/

private noncomputable def t2_15_15OddCore : ℤ⟦X⟧ :=
  expand 2 (NeZero.ne 2) (PsiE 3 * PsiE 5 * PsiE 30) +
    X * expand 2 (NeZero.ne 2) (PhiE 10 * PsiE 12 * PsiE 30 + X * (PhiE 6 * PsiE 20 * PsiE 30))

private lemma t2_15_15_two_dissect : PsiE 2 * PsiE 15 * PsiE 15 =
    expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (PhiE 15 * PsiE 3 * PsiE 5) +
      X * expand 2 (NeZero.ne 2)
        (PhiE 10 * PhiE 15 * PsiE 12 + X * (PhiE 6 * PhiE 15 * PsiE 20))) +
      X * expand 2 (NeZero.ne 2) (2 * (X ^ 7 * t2_15_15OddCore)) := by
  rw [psi_phi_dissect 15 30 60 120,
    expand2_psi_mul ramanujanPsi_mul_expand_fifteen (c2 := 30), t2_15_15OddCore]
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X, exp_exp]; ring

/-- Equation 31 of `\label{AAthm3}`: $T(2,15,15; 4N) = rT(15,3,5; N)$. -/
theorem aathm3_eq31 (N : ℕ) : T 2 15 15 (4 * N) = rT 15 3 5 N := by
  have hev := (coeff_dissect_two t2_15_15_two_dissect (2 * N)).1
  rw [show 2 * (2 * N) = 4 * N by ring, dissect2_0, coeff_T, coeff_rT] at hev
  push_cast at hev; exact of_int_eq hev

/-- Equation 32: $T(2,15,15; 4N + 2) = Rt(10,15,12; N) + Rt(6,15,20; N - 1)$. -/
theorem aathm3_eq32 (N : ℕ) :
    T 2 15 15 (4 * N + 2) = Rt 10 15 12 N + Rt 6 15 20 ((N : ℤ) - 1) := by
  have hev := (coeff_dissect_two t2_15_15_two_dissect (2 * N + 1)).1
  rw [show 2 * (2 * N + 1) = 4 * N + 2 by ring, dissect2_1, coeff_T, map_add, coeff_Rt,
    coeff_X_shift (neg_Rt 6 15 20) (coeff_Rt _ _ _) N] at hev
  push_cast at hev; exact of_int_eq (by push_cast; exact hev)

/-- Equation 33 of `\label{AAthm3}`: $T(2,15,15; 4N + 3) = 2\,T(3,5,30; N - 3)$. -/
theorem aathm3_eq33 (N : ℕ) : T 2 15 15 (4 * N + 3) = 2 * T 3 5 30 ((N : ℤ) - 3) := by
  have hod := (coeff_dissect_two t2_15_15_two_dissect (2 * N + 1)).2
  have hc := coeff_X_pow_at t2_15_15OddCore (neg_T 3 5 30) 2 1 7 3 0 N (by decide)
    (fun _ ↦ by ring) fun K ↦ by rw [add_zero, t2_15_15OddCore, dissect2_0, coeff_T]
  rw [show 2 * (2 * N + 1) + 1 = 4 * N + 3 by ring, coeff_T, coeff_num_mul, hc] at hod
  push_cast at hod; exact of_int_eq (by push_cast; exact hod)

private lemma t2_15_15_odd_8_dissect :
    PhiE 10 * PsiE 12 * PsiE 30 + X * (PhiE 6 * PsiE 20 * PsiE 30) =
      expand 2 (NeZero.ne 2) (PhiE 5 * PsiE 6 * PsiE 15) +
        X * expand 2 (NeZero.ne 2) (PhiE 3 * PsiE 10 * PsiE 15) := by simp only [map_mul, exp_exp]

/-- Equation 34 of `\label{AAthm3}`: $T(2,15,15; 8N + 1) = 2\,rT(5,6,15; N - 2)$. -/
theorem aathm3_eq34 (N : ℕ) : T 2 15 15 (8 * N + 1) = 2 * rT 5 6 15 ((N : ℤ) - 2) := by
  have hod := (coeff_dissect_two t2_15_15_two_dissect (4 * N)).2
  have hc := coeff_X_pow_at t2_15_15OddCore (neg_rT 5 6 15) 4 0 7 2 1 N (by decide)
    (fun _ ↦ by ring) fun K ↦ by
      rw [t2_15_15OddCore, show 4 * K + 1 = 2 * (2 * K) + 1 by ring, dissect2_1,
        (coeff_dissect_two t2_15_15_odd_8_dissect K).1, coeff_rT]
  rw [add_zero] at hc; rw [show 2 * (4 * N) + 1 = 8 * N + 1 by ring, coeff_T, coeff_num_mul,
    hc] at hod; push_cast at hod; exact of_int_eq (by push_cast; exact hod)

/-- Equation 35 of `\label{AAthm3}`: $T(2,15,15; 8N + 5) = 2\,rT(3,10,15; N - 2)$. -/
theorem aathm3_eq35 (N : ℕ) : T 2 15 15 (8 * N + 5) = 2 * rT 3 10 15 ((N : ℤ) - 2) := by
  have hod := (coeff_dissect_two t2_15_15_two_dissect (4 * N + 2)).2
  have hc := coeff_X_pow_at t2_15_15OddCore (neg_rT 3 10 15) 4 2 7 2 3 N (by decide)
    (fun _ ↦ by ring) fun K ↦ by
      rw [t2_15_15OddCore, show 4 * K + 3 = 2 * (2 * K + 1) + 1 by ring, dissect2_1,
        (coeff_dissect_two t2_15_15_odd_8_dissect K).2, coeff_rT]
  rw [show 2 * (4 * N + 2) + 1 = 8 * N + 5 by ring, coeff_T, coeff_num_mul, hc] at hod
  push_cast at hod; exact of_int_eq (by push_cast; exact hod)

/-! ### Bundled Theorem `AAthm3` -/

/-- Bundled conjunction of all 35 equations of Theorem `\label{AAthm3}` (with the six compiled-TeX
errata on lines 1179, 1186, 1190, 1191, 1193, and 1194 repaired). -/
theorem aathm3 (N : ℕ) :
    2 * T 1 1 4 N = rpg 1 2 2 N + Rt 1 6 6 N ∧ 2 * T 1 1 4 (2 * N) = rpg 2 1 1 N + Rt 2 3 3 N ∧
    T 1 1 4 (2 * N + 1) = tpg 4 1 1 N + rT 3 3 4 N ∧
    4 * T 1 1 8 N = r 1 4 4 (4 * N + 5) - r 1 4 16 (4 * N + 5) ∧
    T 1 1 8 (2 * N) = T 1 2 2 N ∧ T 1 1 8 (2 * N + 1) = 2 * T 1 4 4 N ∧
    r 1 1 1 N = r 1 1 4 N + r 1 4 4 (4 * N) - r 1 4 16 (4 * N) ∧
    r 1 4 4 (4 * N + 2) = r 1 4 16 (4 * N + 2) ∧ r 1 4 4 (4 * N + 3) = r 1 4 16 (4 * N + 3) ∧
    T 2 3 3 (4 * N) = Rt 3 3 2 N ∧ T 2 3 3 (4 * N + 1) = 2 * T 1 3 12 (2 * (N : ℤ) - 1) ∧
    T 2 3 3 (4 * N + 2) = Rt 1 3 6 N ∧ T 2 3 3 (4 * N + 3) = 2 * T 1 3 12 (2 * N) ∧
    T 2 7 7 (4 * N) = Rt 7 14 4 N + Rt 2 7 28 ((N : ℤ) - 3) ∧
    T 2 7 7 (4 * N + 2) = rT 7 1 7 N ∧ T 2 7 7 (8 * N + 3) = 2 * rT 1 7 14 ((N : ℤ) - 2) ∧
    T 2 7 7 (8 * N + 7) = 2 * rT 7 2 7 N ∧ T 2 7 7 (4 * N + 1) = 2 * T 1 7 14 ((N : ℤ) - 2) ∧
    T 2 5 5 (4 * N) = Rt 5 30 3 N + rpg 5 1 10 ((N : ℤ) - 3) ∧
    T 2 5 5 (4 * N) = rP 5 4 5 N + 2 * rT 5 12 15 ((N : ℤ) - 3) ∧
    T 2 5 5 (4 * N + 1) = 2 * tP 10 4 5 ((N : ℤ) - 1) + 4 * T 10 12 15 ((N : ℤ) - 4) ∧
    T 2 5 5 (4 * N + 1) = 2 * rT 30 10 3 ((N : ℤ) - 1) + 2 * tpg 10 1 10 ((N : ℤ) - 4) ∧
    T 2 5 5 (4 * N + 2) = rP 5 1 20 N + 2 * rT 5 3 60 ((N : ℤ) - 7) ∧
    T 2 5 5 (4 * N + 2) = rpg 5 5 2 N + Rt 5 6 15 ((N : ℤ) - 1) ∧
    T 2 5 5 (4 * N + 3) = 2 * tP 10 1 20 ((N : ℤ) - 1) + 4 * T 3 10 60 ((N : ℤ) - 8) ∧
    T 2 5 5 (20 * N + 11) = 2 * tpg 10 5 2 (5 * N + 1) + 2 * rT 30 2 3 N ∧
    T 2 5 5 (20 * N + 3) = 2 * tpg 10 5 2 (5 * (N : ℤ) - 1) ∧
    T 2 5 5 (20 * N + 7) =
      2 * tpg 10 5 2 (5 * N) + 4 * repCount triVal triVal (fQuadShiftVal 5 6 5 45 5) 2 3 1 N ∧
    T 2 5 5 (20 * N + 15) = 2 * tpg 10 5 2 (5 * N + 2) +
      4 * repCount triVal triVal (fQuadShiftVal 1 6 15 35 5) 2 3 1 N ∧
    T 2 5 5 (20 * N + 19) = 2 * tpg 10 5 2 (5 * N + 3) ∧
    T 2 15 15 (4 * N) = rT 15 3 5 N ∧
    T 2 15 15 (4 * N + 2) = Rt 10 15 12 N + Rt 6 15 20 ((N : ℤ) - 1) ∧
    T 2 15 15 (4 * N + 3) = 2 * T 3 5 30 ((N : ℤ) - 3) ∧
    T 2 15 15 (8 * N + 1) = 2 * rT 5 6 15 ((N : ℤ) - 2) ∧
    T 2 15 15 (8 * N + 5) = 2 * rT 3 10 15 ((N : ℤ) - 2) :=
  ⟨aathm3_eq1 N, aathm3_eq2 N, aathm3_eq3 N, aathm3_eq4 N, aathm3_eq5 N, aathm3_eq6 N,
    aathm3_eq7 N, aathm3_eq8 N, aathm3_eq9 N, aathm3_eq10 N, aathm3_eq11 N, aathm3_eq12 N,
    aathm3_eq13 N, aathm3_eq14 N, aathm3_eq15 N, aathm3_eq16 N, aathm3_eq17 N, aathm3_eq18 N,
    aathm3_eq19 N, aathm3_eq20 N, aathm3_eq21 N, aathm3_eq22 N, aathm3_eq23 N, aathm3_eq24 N,
    aathm3_eq25 N, aathm3_eq26 N, aathm3_eq27 N, aathm3_eq28 N, aathm3_eq29 N, aathm3_eq30 N,
    aathm3_eq31 N, aathm3_eq32 N, aathm3_eq33 N, aathm3_eq34 N, aathm3_eq35 N⟩

end Papers.arxiv_2410_13555
