module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Parlett, "Fixed Point Homing
   Shuffles", arXiv:2410.22548, https://arxiv.org/abs/2410.22548, DOI:
   https://doi.org/10.46298/dmtcs.14653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2410_22548.MaxShuffle

/-!
# Front-and-Tail Quotient Invariance and Exact Termination Number of Max Shuffles

This module formalizes Section 6.2 (`main.tex`, lines 726--948) of Jonathan Parlett, *Fixed Point
Homing Shuffles* (`arXiv:2410.22548`, DMTCS vol. 27:1, 2025, DOI `10.46298/dmtcs.14653`;
offline staged source lacks `arxiv_metadata.json` and a `vN` suffix) in Lean under standard Lean
axioms.

## Main declarations

- `homingPrefixRel`, `homingPrefixRel_iff_oneLine`, `homingPrefixSetoid`, `quotientFrontCard`,
  `card_homingPrefixClass`, `card_homingPrefixQuotient`, `card_image_mk_homingPrefixSetoid`,
  `card_homingPrefixQuotient_eq_sum_div`, `card_homingPrefixQuotient_eq_sum_rat_div`,
  `card_homingPrefixQuotient_le`: front-and-tail equivalence relation (`~`), class sizes `(k - 1)!`,
  quotient counts `∑_{k=1}^n (n - 1)! / (k - 1)!`, and the bound `(n - 1)! * exp 1`.
- `homingPrefixRel_maxShuffle`, `quotientMaxStep`, `quotientMaxStep_mk`,
  `quotientMaxStep_iterate_mk`, `homingPrefixRel_iterate`, `maxShuffle_iterate_apply_zero_eq`,
  `quotientMaxTerminationNumber`, `terminationNumber_eq_quotientMaxTerminationNumber`,
  `maxShuffle_terminationNumber_eq`: preservation of `~` across arbitrary pairs of max shuffles
  (`shuf_inv`), front-card trajectory invariance (`f_match`), and uniform termination number
  (`mshufSt2`).
- `maxShuffle_apply_zero_eq_self`, `maxShuffle_iterate_apply_zero_of_le`,
  `maxShuffle_terminates_of_apply_zero_le`, `maxShuffle_terminates_sub_one_of_le`: front-card
  drop lemmas (`max-term-lem1`, `max-term-lem2`, `max-term-cor`).
- `maxShuffle_terminationNumber_one`, `maxShuffle_terminationNumber`,
  `canonicalMaxShuffle_finRotate_five_trajectory`, `canonicalMaxShuffle_iterate_finRotate_of_le`,
  `maxShuffle_iterate_finRotate_apply_zero`, `maxShuffle_finRotate_not_homingTerminates`,
  `maxShuffle_s4_witness`: exact termination number `2 * n - 3` (`n ≥ 2`, `0` at `n = 1`),
  explicit `finRotate n` lower-bound trajectories (`mshufTN`), and `S_4` comparison witnesses.

## Source correspondence

- Section 6.2, Definition `shuf_eq` and quotient counts (`main.tex`, lines 751--765):
  `homingPrefixRel`, `homingPrefixRel_iff_oneLine`, `homingPrefixSetoid`, `card_homingPrefixClass`,
  `card_homingPrefixQuotient`, `card_homingPrefixQuotient_eq_sum_div`,
  `card_homingPrefixQuotient_eq_sum_rat_div`, `card_homingPrefixQuotient_le`.
- Section 6.2, Lemma `shuf_inv`, Corollary `f_match`, and Theorem `mshufSt2` (`main.tex`, lines
  726--732, 769--819): `homingPrefixRel_maxShuffle`, `quotientMaxStep`, `homingPrefixRel_iterate`,
  `maxShuffle_iterate_apply_zero_eq`, `maxShuffle_terminationNumber_eq`.
- Section 6.2, Lemmas `max-term-lem1`, `max-term-lem2`, Corollary `max-term-cor` (`main.tex`,
  lines 824--883): `maxShuffle_apply_zero_eq_self`, `maxShuffle_terminates_of_apply_zero_le`,
  `maxShuffle_terminates_sub_one_of_le`.
- Section 6.2, Theorem `mshufTN` and `finRotate` trace (`main.tex`, lines 738--746, 885--948):
  `maxShuffle_terminationNumber_one`, `maxShuffle_terminationNumber`,
  `canonicalMaxShuffle_finRotate_five_trajectory`, `canonicalMaxShuffle_iterate_finRotate_of_le`,
  `maxShuffle_iterate_finRotate_apply_zero`, `maxShuffle_finRotate_not_homingTerminates`,
  `maxShuffle_s4_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_22548

open Equiv Equiv.Perm Finset Function

/-! ### Section 6.2: Front-and-tail equivalence, class counts, and quotient invariance -/

section Section62Quotient

/-- The front-and-tail equivalence relation on `Perm (Fin n)`: `w ~ w'` iff `w 0 = w' 0` and
`w` agrees with `w'` on all positions strictly greater than `w 0`. -/
def homingPrefixRel {n : ℕ} [NeZero n] (w w' : Perm (Fin n)) : Prop :=
  w 0 = w' 0 ∧ ∀ i : Fin n, w 0 < i → w i = w' i

theorem homingPrefixRel_def {n : ℕ} [NeZero n] (w w' : Perm (Fin n)) :
    homingPrefixRel w w' ↔ w 0 = w' 0 ∧ ∀ i : Fin n, w 0 < i → w i = w' i := Iff.rfl

@[simp, grind =] theorem homingPrefixRel_iff {n : ℕ} [NeZero n] (w w' : Perm (Fin n)) :
    homingPrefixRel w w' ↔ w 0 = w' 0 ∧ ∀ i : Fin n, w 0 < i → w i = w' i := Iff.rfl

/-- 1-based one-line characterization of `homingPrefixRel`. -/
theorem homingPrefixRel_iff_oneLine {n : ℕ} [NeZero n] (w w' : Perm (Fin n)) :
    homingPrefixRel w w' ↔
      oneLine w 0 = oneLine w' 0 ∧ ∀ i : Fin n, w 0 < i → oneLine w i = oneLine w' i := by
  rw [homingPrefixRel_iff]
  refine and_congr ?_ (forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_)
  · simp [oneLine_apply, Fin.ext_iff]
  · simp [oneLine_apply, Fin.ext_iff]

instance instDecidableRelHomingPrefixRel {n : ℕ} [NeZero n] :
    DecidableRel (homingPrefixRel (n := n)) :=
  fun w w' ↦ inferInstanceAs (Decidable (w 0 = w' 0 ∧ ∀ i : Fin n, w 0 < i → w i = w' i))

/-- `homingPrefixRel` is reflexive. -/
theorem homingPrefixRel_refl {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    homingPrefixRel w w :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- `homingPrefixRel` is an equivalence relation on `Perm (Fin n)`. -/
theorem homingPrefixRel_equivalence (n : ℕ) [NeZero n] :
    Equivalence (homingPrefixRel (n := n)) where
  refl := homingPrefixRel_refl
  symm h := ⟨h.1.symm, fun i hi ↦ (h.2 i (h.1 ▸ hi)).symm⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, fun i hi ↦ (h₁.2 i hi).trans (h₂.2 i (h₁.1 ▸ hi))⟩

/-- The `Setoid` on `Perm (Fin n)` induced by `homingPrefixRel`. -/
def homingPrefixSetoid (n : ℕ) [NeZero n] : Setoid (Perm (Fin n)) where
  r := homingPrefixRel
  iseqv := homingPrefixRel_equivalence n

@[simp] theorem homingPrefixSetoid_iff {n : ℕ} [NeZero n] (w w' : Perm (Fin n)) :
    (homingPrefixSetoid n).r w w' ↔ homingPrefixRel w w' := Iff.rfl

instance instDecidableRelHomingPrefixSetoid {n : ℕ} [NeZero n] :
    DecidableRel (homingPrefixSetoid n).r :=
  instDecidableRelHomingPrefixRel

private lemma card_filter_apply_zero_eq {n : ℕ} [NeZero n] (j : Fin n) :
    (Finset.univ.filter (fun w : Perm (Fin n) ↦ w 0 = j)).card = (n - 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hcard : (Finset.univ : Finset (Perm (Fin m))).card = (m + 1 - 1).factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.add_sub_cancel]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun e _ ↦ Equiv.Perm.decomposeFin.symm (j, e))
    (fun e _ ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_) (fun w hw ↦ ?_)
  · simp [Finset.mem_filter]
  · exact (Prod.ext_iff.mp (Equiv.Perm.decomposeFin.symm.injective h)).2
  · refine ⟨(Equiv.Perm.decomposeFin w).2, Finset.mem_univ _, ?_⟩
    have h0 : (Equiv.Perm.decomposeFin w).1 = j := by
      have hw0 := (Finset.mem_filter.mp hw).2
      have hdec := congrArg (fun f : Perm (Fin (m + 1)) ↦ f 0)
        (Equiv.Perm.decomposeFin.symm_apply_apply w)
      rw [Equiv.Perm.decomposeFin_symm_apply_zero] at hdec
      exact hdec.trans hw0
    have hp : (j, (Equiv.Perm.decomposeFin w).2) = Equiv.Perm.decomposeFin w :=
      Prod.ext h0.symm rfl
    rw [hp, Equiv.Perm.decomposeFin.symm_apply_apply]

/-- Every equivalence class `[w]` under `homingPrefixRel` has cardinality `(w 0 : ℕ)!` (i.e.
`(k - 1)!` where `k = w(1)` in 1-based indexing). -/
theorem card_homingPrefixClass {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    (Finset.univ.filter (homingPrefixRel w)).card = (w 0 : ℕ).factorial := by
  let p : Fin n → Prop := fun i ↦ 0 < i.1 ∧ i.1 ≤ (w 0).1
  have hp_not : ∀ i : Fin n, ¬ p i ↔ i = 0 ∨ w 0 < i := by
    intro i
    simp only [p, not_and, not_le, Fin.ext_iff, Fin.val_zero, Fin.lt_def]
    omega
  let f : Fin (w 0).1 ≃ Subtype p :=
    { toFun := fun j ↦ ⟨⟨j.1 + 1, lt_of_le_of_lt j.isLt (w 0).isLt⟩, ⟨Nat.succ_pos _, j.isLt⟩⟩
      invFun := fun x ↦ ⟨x.1.1 - 1, by have hx := x.2; dsimp [p] at hx; omega⟩
      left_inv := fun j ↦ Fin.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (Fin.ext (by
        have hx := x.2; dsimp [p] at hx; dsimp; omega)) }
  have hcard : (Finset.univ : Finset (Perm (Fin (w 0).1))).card = (w 0).1.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun σ _ ↦ w * σ.extendDomain f)
    (fun σ _ ↦ ?_) (fun σ₁ _ σ₂ _ h ↦ ?_) (fun w' hw' ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, homingPrefixRel_iff]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · have h0 : ¬ p 0 := (hp_not 0).mpr (Or.inl rfl)
      rw [Perm.mul_apply, Perm.extendDomain_apply_not_subtype σ f h0]
    · have hi' : ¬ p i := (hp_not i).mpr (Or.inr hi)
      rw [Perm.mul_apply, Perm.extendDomain_apply_not_subtype σ f hi']
  · exact Equiv.Perm.extendDomainHom_injective f (mul_left_cancel h)
  · rw [Finset.mem_filter] at hw'
    have hrel := hw'.2
    set τ : Perm (Fin n) := w⁻¹ * w'
    have hτ_fix : ∀ i : Fin n, ¬ p i → τ i = i := by
      intro i hi
      rcases (hp_not i).mp hi with rfl | hgt
      · simp only [τ, Perm.mul_apply, Perm.inv_def]
        rw [← hrel.1, Equiv.symm_apply_apply]
      · simp only [τ, Perm.mul_apply, Perm.inv_def]
        rw [← hrel.2 i hgt, Equiv.symm_apply_apply]
    have hτ_pres : ∀ i : Fin n, p (τ i) ↔ p i := by
      intro i
      by_cases hi : p i
      · refine ⟨fun _ ↦ hi, fun _ ↦ ?_⟩
        by_contra hnot
        have hfix : τ (τ i) = τ i := hτ_fix (τ i) hnot
        rw [τ.injective hfix] at hnot
        exact hnot hi
      · rw [hτ_fix i hi]
    let σ : Perm (Fin (w 0).1) := f.symm.permCongr (τ.subtypePerm hτ_pres)
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    have hσ_ext : σ.extendDomain f = τ := by
      ext i
      by_cases hi : p i
      · let x : Subtype p := ⟨i, hi⟩
        have hfx : (f (f.symm x)).1 = i := by rw [f.apply_symm_apply]
        have hval := congrArg Fin.val (Perm.extendDomain_apply_image σ f (f.symm x))
        rw [hfx] at hval
        refine hval.trans ?_
        simp only [σ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
          Perm.subtypePerm_apply, x]
      · rw [Perm.extendDomain_apply_not_subtype σ f hi, hτ_fix i hi]
    rw [hσ_ext]
    simp [τ]

/-- Front card extracted from a `homingPrefixSetoid n` equivalence class. -/
def quotientFrontCard {n : ℕ} [NeZero n] : Quotient (homingPrefixSetoid n) → Fin n :=
  Quotient.lift (fun w : Perm (Fin n) ↦ w 0) fun _ _ h ↦ h.1

@[simp] theorem quotientFrontCard_mk {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    quotientFrontCard (Quotient.mk (homingPrefixSetoid n) w) = w 0 := rfl

private lemma card_filter_quotientFrontCard_eq {n : ℕ} [NeZero n] (j : Fin n) :
    (Finset.univ.filter (fun C : Quotient (homingPrefixSetoid n) ↦
      quotientFrontCard C = j)).card * j.1.factorial = (n - 1).factorial := by
  let S : Finset (Perm (Fin n)) := Finset.univ.filter (fun w : Perm (Fin n) ↦ w 0 = j)
  let Q : Finset (Quotient (homingPrefixSetoid n)) :=
    Finset.univ.filter (fun C : Quotient (homingPrefixSetoid n) ↦ quotientFrontCard C = j)
  let mk : Perm (Fin n) → Quotient (homingPrefixSetoid n) := Quotient.mk (homingPrefixSetoid n)
  have hmaps : ∀ w ∈ S, mk w ∈ Q := by
    intro w hw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, mk, quotientFrontCard_mk, hw]
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [card_filter_apply_zero_eq j] at hfib
  have hterm : ∀ C ∈ Q, (S.filter (fun w ↦ mk w = C)).card = j.1.factorial := by
    intro C hC
    obtain ⟨w₀, rfl⟩ := Quotient.exists_rep C
    have hw₀ : w₀ 0 = j := by
      simpa [Q, quotientFrontCard_mk] using hC
    have hset : S.filter (fun w ↦ mk w = mk w₀) = Finset.univ.filter (homingPrefixRel w₀) := by
      ext w
      simp only [S, mk, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq,
        homingPrefixSetoid_iff]
      refine ⟨fun ⟨_, hrel⟩ ↦ (homingPrefixRel_equivalence n).symm hrel, fun hrel ↦ ?_⟩
      exact ⟨hrel.1.symm.trans hw₀, (homingPrefixRel_equivalence n).symm hrel⟩
    rw [hset, card_homingPrefixClass w₀, hw₀]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul] at hfib
  exact hfib.symm

private lemma card_filter_quotientFrontCard_eq_choose {n : ℕ} [NeZero n] (j : Fin n) :
    (Finset.univ.filter (fun C : Quotient (homingPrefixSetoid n) ↦
      quotientFrontCard C = j)).card =
      (n - 1).choose (n - (j.1 + 1)) * (n - (j.1 + 1)).factorial := by
  have hmul := card_filter_quotientFrontCard_eq j
  have hle : n - (j.1 + 1) ≤ n - 1 := by omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial hle
  have hsub : n - 1 - (n - (j.1 + 1)) = j.1 := by have hj := j.isLt; omega
  rw [hsub, ← hmul] at hchoose
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos j.1) hchoose.symm

/-- Exact count of `homingPrefixSetoid n` equivalence classes:
`∑ k ∈ Finset.Icc 1 n, (n - 1).choose (n - k) * (n - k)!`. -/
theorem card_homingPrefixQuotient (n : ℕ) [NeZero n] :
    Fintype.card (Quotient (homingPrefixSetoid n)) =
      ∑ k ∈ Finset.Icc 1 n, (n - 1).choose (n - k) * (n - k).factorial := by
  rw [← Finset.card_univ]
  have hfib : (Finset.univ : Finset (Quotient (homingPrefixSetoid n))).card =
      ∑ j : Fin n, (Finset.univ.filter (fun C : Quotient (homingPrefixSetoid n) ↦
        quotientFrontCard C = j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun C _ ↦ Finset.mem_univ (quotientFrontCard C))
  rw [hfib]
  have hcongr : ∑ j : Fin n, (Finset.univ.filter (fun C : Quotient (homingPrefixSetoid n) ↦
        quotientFrontCard C = j)).card =
      ∑ j : Fin n, (n - 1).choose (n - (j.1 + 1)) * (n - (j.1 + 1)).factorial :=
    Finset.sum_congr rfl fun j _ ↦ card_filter_quotientFrontCard_eq_choose j
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun j ↦ (n - 1).choose (n - (j + 1)) *
    (n - (j + 1)).factorial)]
  refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ ?_)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
    omega
  · omega
  · simp only [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Finset-image form of `card_homingPrefixQuotient`. -/
theorem card_image_mk_homingPrefixSetoid (n : ℕ) [NeZero n] :
    (Finset.univ.image (Quotient.mk (homingPrefixSetoid n))).card =
      ∑ k ∈ Finset.Icc 1 n, (n - 1).choose (n - k) * (n - k).factorial := by
  have himg : Finset.univ.image (Quotient.mk (homingPrefixSetoid n)) = Finset.univ := by
    ext C
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact Quotient.exists_rep C
  rw [himg, Finset.card_univ, card_homingPrefixQuotient]

/-- Quotient cardinality written as `∑ k ∈ Finset.Icc 1 n, (n - 1)! / (k - 1)!`. -/
theorem card_homingPrefixQuotient_eq_sum_div (n : ℕ) [NeZero n] :
    Fintype.card (Quotient (homingPrefixSetoid n)) =
      ∑ k ∈ Finset.Icc 1 n, (n - 1).factorial / (k - 1).factorial := by
  rw [card_homingPrefixQuotient]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hle : n - k ≤ n - 1 := by omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial hle
  have hsub : n - 1 - (n - k) = k - 1 := by omega
  rw [hsub] at hchoose
  exact Nat.eq_div_of_mul_eq_left (Nat.factorial_pos (k - 1)).ne' hchoose

/-- Quotient cardinality written as exact rational division
`∑ k ∈ Finset.Icc 1 n, ((n - 1)! : ℚ) / ((k - 1)! : ℚ)`. -/
theorem card_homingPrefixQuotient_eq_sum_rat_div (n : ℕ) [NeZero n] :
    (Fintype.card (Quotient (homingPrefixSetoid n)) : ℚ) =
      ∑ k ∈ Finset.Icc 1 n, ((n - 1).factorial : ℚ) / ((k - 1).factorial : ℚ) := by
  rw [card_homingPrefixQuotient_eq_sum_div, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial (show k - 1 ≤ n - 1 by omega)
  have hpos : (k - 1).factorial ≠ 0 := (Nat.factorial_pos (k - 1)).ne'
  have hne : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos
  rw [hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hpos)]
  push_cast
  exact (mul_div_cancel_left₀ (m : ℚ) hne).symm

/-- Exponential upper bound on the number of front-and-tail equivalence classes:
`|S_n / ~| ≤ (n - 1)! * exp 1`. -/
theorem card_homingPrefixQuotient_le (n : ℕ) [NeZero n] :
    (Fintype.card (Quotient (homingPrefixSetoid n)) : ℝ) ≤
      ((n - 1).factorial : ℝ) * Real.exp 1 := by
  have hfib : (Finset.univ : Finset (Quotient (homingPrefixSetoid n))).card =
      ∑ j : Fin n, (Finset.univ.filter (fun C : Quotient (homingPrefixSetoid n) ↦
        quotientFrontCard C = j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun C _ ↦ Finset.mem_univ (quotientFrontCard C))
  have hrange : ∀ j : Fin n,
      ((Finset.univ.filter (fun C : Quotient (homingPrefixSetoid n) ↦
        quotientFrontCard C = j)).card : ℝ) =
        ((n - 1).factorial : ℝ) * ((1 : ℝ) ^ j.1 / (j.1.factorial : ℝ)) := by
    intro j
    have hmul := congrArg (Nat.cast (R := ℝ)) (card_filter_quotientFrontCard_eq j)
    push_cast at hmul
    have hj_pos : (0 : ℝ) < (j.1.factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos j.1)
    rw [one_pow, mul_div_assoc', mul_one, eq_div_iff hj_pos.ne']
    exact hmul
  have hreal : (Fintype.card (Quotient (homingPrefixSetoid n)) : ℝ) =
      ((n - 1).factorial : ℝ) * ∑ j ∈ Finset.range n, (1 : ℝ) ^ j / (j.factorial : ℝ) := by
    rw [← Finset.card_univ, hfib, Nat.cast_sum, Finset.mul_sum,
      Finset.sum_congr rfl fun j _ ↦ hrange j]
    exact Fin.sum_univ_eq_sum_range
      (fun j ↦ ((n - 1).factorial : ℝ) * ((1 : ℝ) ^ j / (j.factorial : ℝ))) n
  rw [hreal]
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg zero_le_one n) (Nat.cast_nonneg _)

/-- Max shuffles preserve `homingPrefixRel` uniformly across any pair of max shuffles `M₁, M₂`. -/
theorem homingPrefixRel_maxShuffle {n : ℕ} [NeZero n]
    {M₁ M₂ : Perm (Fin n) → Perm (Fin n)} (hM₁ : IsMaxShuffle M₁) (hM₂ : IsMaxShuffle M₂)
    {w w' : Perm (Fin n)} (hrel : homingPrefixRel w w') :
    homingPrefixRel (M₁ w) (M₂ w') := by
  by_cases hw : w 0 = 0
  · have hw' : w' 0 = 0 := hrel.1.symm.trans hw
    have hww' : w = w' := by
      refine Perm.ext fun i ↦ ?_
      rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hi
      · exact hrel.1
      · exact hrel.2 i (hw.symm ▸ hi)
    rw [hM₁.toIsHomingShuffle.apply_eq_self_of_apply_zero hw,
      hM₂.toIsHomingShuffle.apply_eq_self_of_apply_zero hw', hww']
    exact homingPrefixRel_refl w'
  · set k := w 0
    have hk' : w' 0 = k := hrel.1.symm
    have himg : (Finset.Ioc 0 k).image w = (Finset.Ioc 0 k).image w' := by
      have hchar : ∀ (σ : Perm (Fin n)) (y : Fin n),
          σ 0 = k → (∀ i, k < i → σ i = w' i) →
            (y ∈ (Finset.Ioc 0 k).image σ ↔ y ≠ k ∧ ¬ ∃ i, k < i ∧ w' i = y) := by
        intro σ y hσ0 hσtail
        simp only [Finset.mem_image, Finset.mem_Ioc, not_exists, not_and]
        refine ⟨fun ⟨x, ⟨hx0, hxk⟩, hxy⟩ ↦ ⟨fun hyk ↦ ?_, fun i hi hwi ↦ ?_⟩, fun ⟨hyk, hnot⟩ ↦ ?_⟩
        · exact hx0.ne' (σ.injective (hxy.trans (hyk.trans hσ0.symm)))
        · exact hi.not_ge (σ.injective ((hσtail i hi).trans (hwi.trans hxy.symm)) ▸ hxk)
        · refine ⟨σ.symm y, ⟨Fin.pos_iff_ne_zero.mpr fun h0 ↦ hyk ?_, not_lt.mp fun hlt ↦ ?_⟩,
            σ.apply_symm_apply y⟩
          · rw [← hσ0, ← h0, σ.apply_symm_apply]
          · exact hnot (σ.symm y) hlt ((hσtail (σ.symm y) hlt).symm.trans (σ.apply_symm_apply y))
      ext y
      rw [hchar w y rfl (fun i hi ↦ hrel.2 i hi), hchar w' y hk' (fun _ _ ↦ rfl)]
    have hM0 : M₁ w 0 = M₂ w' 0 := by
      rw [hM₁.apply_zero_eq_sup' w, hM₂.apply_zero_eq_sup' w', hk']
      change (Finset.Ioc 0 k).sup w = (Finset.Ioc 0 k).sup w'
      rw [← Function.id_comp ⇑w, ← Finset.sup_image,
        ← Function.id_comp ⇑w', ← Finset.sup_image, himg]
    refine ⟨hM0, fun i hi ↦ ?_⟩
    rcases lt_or_ge k i with hki | hik
    · rw [hM₁.toIsHomingShuffle.apply_of_gt w hki, hrel.2 i hki,
        hM₂.toIsHomingShuffle.apply_of_gt w' (hk'.symm ▸ hki)]
    · rcases eq_or_lt_of_le hik with rfl | hilt
      · rw [hM₁.toIsHomingShuffle.apply_apply_zero w,
          show M₂ w' (w 0) = M₂ w' (w' 0) from congrArg (M₂ w') hrel.1,
          hM₂.toIsHomingShuffle.apply_apply_zero w', hrel.1]
      · exfalso
        have hsub : (Finset.Ioc 0 k).image w ⊆ Finset.Iic (M₁ w 0) := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_Iic.mpr (hM₁.le_apply_zero_of_mem_Ioc hx)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ w.injective, Fin.card_Ioc, Fin.card_Iic,
          Fin.val_zero, Nat.sub_zero] at hcard
        have h1 := Fin.lt_def.mp hi
        have h2 := Fin.lt_def.mp hilt
        omega

/-- The well-defined quotient action on `Quotient (homingPrefixSetoid n)`, independent of the
choice of max shuffle `M`. -/
def quotientMaxStep {n : ℕ} [NeZero n] :
    Quotient (homingPrefixSetoid n) → Quotient (homingPrefixSetoid n) :=
  Quotient.map canonicalMaxShuffle fun _ _ h ↦
    homingPrefixRel_maxShuffle isMaxShuffle_canonicalMaxShuffle isMaxShuffle_canonicalMaxShuffle h

/-- Every max shuffle descends to `quotientMaxStep`. -/
theorem quotientMaxStep_mk {n : ℕ} [NeZero n] {M : Perm (Fin n) → Perm (Fin n)}
    (hM : IsMaxShuffle M) (w : Perm (Fin n)) :
    quotientMaxStep (Quotient.mk (homingPrefixSetoid n) w) =
      Quotient.mk (homingPrefixSetoid n) (M w) :=
  Quotient.sound
    (homingPrefixRel_maxShuffle isMaxShuffle_canonicalMaxShuffle hM (homingPrefixRel_refl w))

/-- Iterating `quotientMaxStep` commutes with `Quotient.mk (homingPrefixSetoid n)` for every max
shuffle `M`. -/
theorem quotientMaxStep_iterate_mk {n : ℕ} [NeZero n] {M : Perm (Fin n) → Perm (Fin n)}
    (hM : IsMaxShuffle M) (m : ℕ) (w : Perm (Fin n)) :
    quotientMaxStep^[m] (Quotient.mk (homingPrefixSetoid n) w) =
      Quotient.mk (homingPrefixSetoid n) (M^[m] w) := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, quotientMaxStep_mk hM, ih]

/-- Iterates of any two max shuffles preserve `homingPrefixRel`. -/
theorem homingPrefixRel_iterate {n : ℕ} [NeZero n]
    {M₁ M₂ : Perm (Fin n) → Perm (Fin n)} (hM₁ : IsMaxShuffle M₁) (hM₂ : IsMaxShuffle M₂)
    {w w' : Perm (Fin n)} (hrel : homingPrefixRel w w') (m : ℕ) :
    homingPrefixRel (M₁^[m] w) (M₂^[m] w') := by
  induction m generalizing w w' with
  | zero => exact hrel
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (homingPrefixRel_maxShuffle hM₁ hM₂ hrel)

/-- Any two max shuffles produce identical front cards at every iteration `i` from every `w`. -/
theorem maxShuffle_iterate_apply_zero_eq {n : ℕ} [NeZero n]
    {M₁ M₂ : Perm (Fin n) → Perm (Fin n)} (hM₁ : IsMaxShuffle M₁) (hM₂ : IsMaxShuffle M₂)
    (i : ℕ) (w : Perm (Fin n)) : (M₁^[i] w) 0 = (M₂^[i] w) 0 :=
  (homingPrefixRel_iterate hM₁ hM₂ (homingPrefixRel_refl w) i).1

/-- The quotient termination number on `Quotient (homingPrefixSetoid n)`. -/
noncomputable def quotientMaxTerminationNumber (n : ℕ) [NeZero n] : ℕ :=
  sInf {m : ℕ | ∀ C : Quotient (homingPrefixSetoid n),
    quotientFrontCard (quotientMaxStep^[m] C) = 0}

theorem quotientMaxTerminationNumber_def (n : ℕ) [NeZero n] :
    quotientMaxTerminationNumber n =
      sInf {m : ℕ | ∀ C : Quotient (homingPrefixSetoid n),
        quotientFrontCard (quotientMaxStep^[m] C) = 0} := rfl

/-- Every max shuffle has termination number equal to `quotientMaxTerminationNumber n`. -/
theorem terminationNumber_eq_quotientMaxTerminationNumber {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) :
    terminationNumber M = quotientMaxTerminationNumber n := by
  rw [terminationNumber_def, quotientMaxTerminationNumber_def]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, homingTerminates_iff]
  refine ⟨fun hm C ↦ ?_, fun hm w ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep C
    rw [quotientMaxStep_iterate_mk hM, quotientFrontCard_mk]
    exact hm w
  · simpa [quotientMaxStep_iterate_mk hM, quotientFrontCard_mk] using
      hm (Quotient.mk (homingPrefixSetoid n) w)

/-- All max shuffles on `Perm (Fin n)` have the same termination number. -/
theorem maxShuffle_terminationNumber_eq {n : ℕ} [NeZero n]
    {M₁ M₂ : Perm (Fin n) → Perm (Fin n)} (hM₁ : IsMaxShuffle M₁) (hM₂ : IsMaxShuffle M₂) :
    terminationNumber M₁ = terminationNumber M₂ :=
  (terminationNumber_eq_quotientMaxTerminationNumber hM₁).trans
    (terminationNumber_eq_quotientMaxTerminationNumber hM₂).symm

end Section62Quotient

/-! ### Section 6.2: Drop lemmas, exact termination `2n - 3`, and `finRotate` trajectories -/

section Section62ExactTermination

/-- If a max shuffle leaves the front card unchanged (`w 0 = M w 0`), then `w 0 = 0` and
`M w = w`. -/
theorem maxShuffle_apply_zero_eq_self {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (h : w 0 = M w 0) : w 0 = 0 ∧ M w = w := by
  have hw0 : w 0 = 0 := by
    by_contra hw
    exact hM.apply_zero_ne_of_ne_zero hw h.symm
  exact ⟨hw0, hM.toIsHomingShuffle.apply_eq_self_of_apply_zero hw0⟩

private lemma prefixMinCut_eq_apply_zero_of_le {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hw0 : w 0 ≠ 0) (hle : M w 0 ≤ w 0) : w.prefixMinCut = w 0 := by
  refine le_antisymm ?_ (apply_zero_le_prefixMinCut w)
  have hlt : M w 0 < w 0 := lt_of_le_of_ne hle (hM.apply_zero_ne_of_ne_zero hw0)
  refine prefixMinCut_le_of_forall fun x hx ↦ ?_
  rcases eq_or_lt_of_le (Fin.zero_le x) with rfl | hx0
  · exact le_rfl
  · exact le_of_lt (lt_of_le_of_lt
      (hM.le_apply_zero_of_mem_Ioc (Finset.mem_Ioc.mpr ⟨hx0, hx⟩)) hlt)

private lemma apply_zero_eq_sub_one_of_eq {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hcut : w.prefixMinCut = w 0) (hw0 : w 0 ≠ 0) : M w 0 = w 0 - 1 := by
  have hcut' := prefixMinCut_eq_sub_one_of_eq hM hcut hw0
  have hle1 : M w 0 ≤ w 0 - 1 := hcut' ▸ apply_zero_le_prefixMinCut (M w)
  have hk_sub_lt : w 0 - 1 < w 0 := by
    rw [Fin.lt_def, Fin.val_sub_one_of_ne_zero hw0]
    have := Fin.pos_iff_ne_zero.mpr hw0
    omega
  have hik : (Finset.Iic (w 0)).image w = Finset.Iic (w 0) := by
    rw [← hcut, image_Iic_prefixMinCut w]
  have hmem : w 0 - 1 ∈ (Finset.Iic (w 0)).image w := by
    rw [hik, Finset.mem_Iic]
    exact hk_sub_lt.le
  obtain ⟨x, hx, hwx⟩ := Finset.mem_image.mp hmem
  have hx0 : x ≠ 0 := fun h0 ↦ hk_sub_lt.ne (hwx.symm.trans (h0 ▸ rfl))
  have hle2 : w 0 - 1 ≤ M w 0 := hwx ▸ hM.le_apply_zero_of_mem_Ioc
    (Finset.mem_Ioc.mpr ⟨Fin.pos_iff_ne_zero.mpr hx0, Finset.mem_Iic.mp hx⟩)
  exact le_antisymm hle1 hle2

private lemma iterate_prefixMinCut_and_apply_zero_of_le {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hle : M w 0 ≤ w 0) :
    ∀ j ≤ (w 0).1,
      (M^[j] w).prefixMinCut = (M^[j] w) 0 ∧ ((M^[j] w) 0).1 = (w 0).1 - j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero, and_true]
    by_cases hw0 : w 0 = 0
    · rw [hw0, prefixMinCut_eq_zero_iff]
      exact hw0
    · exact prefixMinCut_eq_apply_zero_of_le hM hw0 hle
  | succ j ih =>
    intro hj
    have hj' : j ≤ (w 0).1 := Nat.le_of_succ_le hj
    obtain ⟨ih_cut, ih_val⟩ := ih hj'
    have hpos : 0 < ((M^[j] w) 0).1 := by omega
    have hne : (M^[j] w) 0 ≠ 0 := fun h ↦ hpos.ne' (congrArg Fin.val h)
    rw [Function.iterate_succ_apply']
    have hcut_next := prefixMinCut_eq_sub_one_of_eq hM ih_cut hne
    have h0_next := apply_zero_eq_sub_one_of_eq hM ih_cut hne
    refine ⟨hcut_next.trans h0_next.symm, ?_⟩
    rw [h0_next, Fin.val_sub_one_of_ne_zero hne, ih_val]
    omega

/-- Whenever `M w 0 ≤ w 0`, the front card decreases by `1` at each step `0 ≤ j ≤ (w 0).1`. -/
theorem maxShuffle_iterate_apply_zero_of_le {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hle : M w 0 ≤ w 0) {j : ℕ} (hj : j ≤ (w 0).1) : ((M^[j] w) 0).1 = (w 0).1 - j :=
  (iterate_prefixMinCut_and_apply_zero_of_le hM hle j hj).2

/-- Whenever `M w 0 ≤ w 0`, `M` terminates on `w` within `(w 0 : ℕ)` steps (`k - 1` steps in
1-based indexing). -/
theorem maxShuffle_terminates_of_apply_zero_le {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hle : M w 0 ≤ w 0) : HomingTerminates M w (w 0 : ℕ) := by
  rw [homingTerminates_iff]
  ext
  rw [maxShuffle_iterate_apply_zero_of_le hM hle le_rfl, Nat.sub_self, Fin.val_zero]

/-- Whenever `M w 0 ≤ w 0`, `M` terminates on `w` within `n - 1` steps. -/
theorem maxShuffle_terminates_sub_one_of_le {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hle : M w 0 ≤ w 0) : HomingTerminates M w (n - 1) :=
  hM.toIsHomingShuffle.homingTerminates_of_le (maxShuffle_terminates_of_apply_zero_le hM hle)
    (Nat.le_pred_of_lt (w 0).isLt)

/-- On `Perm (Fin 1)`, every max shuffle has termination number `0`. -/
theorem maxShuffle_terminationNumber_one {M : Perm (Fin 1) → Perm (Fin 1)}
    (hM : IsMaxShuffle M) : terminationNumber M = 0 :=
  let _ := hM
  Nat.eq_zero_of_le_zero (terminationNumber_le_of_forall fun w ↦ by
    rw [homingTerminates_zero]
    exact Subsingleton.elim (w 0) 0)

private def finRotateTraj (n t : ℕ) [NeZero n] (hn : 2 ≤ n) (ht : t ≤ n - 2) :
    Perm (Fin n) where
  toFun i :=
    if i = 0 then ⟨t + 1, by omega⟩
    else if i.1 ≤ t then i
    else if _ : i.1 < n - 1 then ⟨i.1 + 1, by omega⟩
    else 0
  invFun j :=
    if j.1 = t + 1 then 0
    else if j.1 = 0 then ⟨n - 1, by omega⟩
    else if j.1 ≤ t then j
    else ⟨j.1 - 1, by omega⟩
  left_inv i := by
    ext
    dsimp only
    have hi := i.isLt
    by_cases h0 : i = 0
    · subst h0
      simp
    · by_cases h1 : i.1 ≤ t
      · have hto : (if i = 0 then ⟨t + 1, by omega⟩ else if i.1 ≤ t then i
            else if _ : i.1 < n - 1 then ⟨i.1 + 1, by omega⟩ else (0 : Fin n)) = i := by
          rw [ite_eq_right h0, ite_eq_left h1]
        simp only [hto]
        rw [ite_eq_right (by omega : i.1 ≠ t + 1),
          ite_eq_right (by simpa using Fin.val_ne_of_ne h0 : i.1 ≠ 0), ite_eq_left h1]
      · by_cases h2 : i.1 < n - 1
        · have hto : (if i = 0 then ⟨t + 1, by omega⟩ else if i.1 ≤ t then i
              else if _ : i.1 < n - 1 then ⟨i.1 + 1, by omega⟩ else (0 : Fin n)) =
              ⟨i.1 + 1, by omega⟩ := by
            rw [ite_eq_right h0, ite_eq_right h1, dite_eq_left h2]
          simp only [hto]
          rw [ite_eq_right (by dsimp; omega : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ t + 1),
            ite_eq_right (by dsimp; omega : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ 0),
            ite_eq_right (by dsimp; omega : ¬ (⟨i.1 + 1, by omega⟩ : Fin n).1 ≤ t)]
          dsimp
        · have hto : (if i = 0 then ⟨t + 1, by omega⟩ else if i.1 ≤ t then i
              else if _ : i.1 < n - 1 then ⟨i.1 + 1, by omega⟩ else (0 : Fin n)) = 0 := by
            rw [ite_eq_right h0, ite_eq_right h1, dite_eq_right h2]
          simp only [hto]
          simp
          omega
  right_inv j := by
    ext
    dsimp only
    have hj := j.isLt
    by_cases h1 : j.1 = t + 1
    · have hinv : (if j.1 = t + 1 then (0 : Fin n) else if j.1 = 0 then ⟨n - 1, by omega⟩
          else if j.1 ≤ t then j else ⟨j.1 - 1, by omega⟩) = 0 := ite_eq_left h1
      simp only [hinv]
      simp [h1]
    · by_cases h2 : j.1 = 0
      · have hinv : (if j.1 = t + 1 then (0 : Fin n) else if j.1 = 0 then ⟨n - 1, by omega⟩
            else if j.1 ≤ t then j else ⟨j.1 - 1, by omega⟩) = ⟨n - 1, by omega⟩ := by
          rw [ite_eq_right h1, ite_eq_left h2]
        have hne0 : (⟨n - 1, by omega⟩ : Fin n) ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [hinv]
        rw [ite_eq_right hne0, ite_eq_right (by omega : ¬ n - 1 ≤ t),
          dite_eq_right (by omega : ¬ n - 1 < n - 1)]
        exact h2.symm
      · by_cases h3 : j.1 ≤ t
        · have hinv : (if j.1 = t + 1 then (0 : Fin n) else if j.1 = 0 then ⟨n - 1, by omega⟩
              else if j.1 ≤ t then j else ⟨j.1 - 1, by omega⟩) = j := by
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          simp only [hinv]
          rw [ite_eq_right (fun h ↦ h2 (congrArg Fin.val h)), ite_eq_left h3]
        · have hinv : (if j.1 = t + 1 then (0 : Fin n) else if j.1 = 0 then ⟨n - 1, by omega⟩
              else if j.1 ≤ t then j else ⟨j.1 - 1, by omega⟩) = ⟨j.1 - 1, by omega⟩ := by
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          have hne0 : (⟨j.1 - 1, by omega⟩ : Fin n) ≠ 0 := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp only [hinv]
          rw [ite_eq_right hne0, ite_eq_right (by omega : ¬ j.1 - 1 ≤ t),
            dite_eq_left (by omega : j.1 - 1 < n - 1)]
          dsimp
          omega

private lemma finRotateTraj_zero (n : ℕ) [NeZero n] (hn : 2 ≤ n) (ht : 0 ≤ n - 2) :
    finRotateTraj n 0 hn ht = finRotate n := by
  refine Perm.ext fun i ↦ ?_
  dsimp [finRotateTraj]
  rw [finRotate_apply]
  have h1 : (1 : Fin n).1 = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  ext
  have hi := i.isLt
  split_ifs with h0 hle hlt
  · simp [h0, Nat.mod_eq_of_lt (by omega : 1 < n)]
  · exfalso
    exact h0 (Fin.ext (Nat.le_zero.mp hle))
  · rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
  · have hilast : i.1 = n - 1 := by omega
    rw [Fin.val_zero, Fin.val_add, h1, hilast, Nat.sub_add_cancel (by omega), Nat.mod_self]

private lemma finRotateTraj_succ (n t : ℕ) [NeZero n] (hn : 2 ≤ n) (ht : t + 1 ≤ n - 2) :
    canonicalMaxShuffle (finRotateTraj n t hn (Nat.le_of_succ_le ht)) =
      finRotateTraj n (t + 1) hn ht := by
  set v := finRotateTraj n t hn (Nat.le_of_succ_le ht)
  let k : Fin n := ⟨t + 1, by omega⟩
  let k' : Fin n := ⟨t + 2, by omega⟩
  have hk0 : k ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
  have hv0 : v 0 = k := by simp [v, finRotateTraj, k]
  have hvk : v k = k' := by
    have hkt : ¬ k.1 ≤ t := by dsimp [k]; omega
    have hklt : k.1 < n - 1 := by dsimp [k]; omega
    simp [v, finRotateTraj, hk0, hkt, hklt]
    rfl
  have hsup : (Finset.Ioc 0 (v 0)).sup v = k' := by
    rw [hv0]
    refine le_antisymm (Finset.sup_le fun x hx ↦ ?_) ?_
    · obtain ⟨hx0, hxk⟩ := Finset.mem_Ioc.mp hx
      have hx_ne0 : x ≠ 0 := hx0.ne'
      have hxk' : x.1 ≤ t + 1 := Fin.le_iff_val_le_val.mp hxk
      rw [Fin.le_iff_val_le_val]
      by_cases hxt : x.1 ≤ t
      · have hvx : v x = x := by simp [v, finRotateTraj, hx_ne0, hxt]
        rw [hvx]; dsimp [k']; omega
      · have hxeq : x = k := Fin.ext (by dsimp [k]; omega)
        rw [hxeq, hvk]
    · have hkmem : k ∈ Finset.Ioc 0 k :=
        Finset.mem_Ioc.mpr ⟨Fin.pos_iff_ne_zero.mpr hk0, le_rfl⟩
      exact hvk ▸ Finset.le_sup hkmem
  have hw0 : v 0 ≠ 0 := hv0 ▸ hk0
  have hstep : canonicalMaxShuffle v = Equiv.swap k k' * v := by
    rw [canonicalMaxShuffle_def, ite_eq_right hw0]
    dsimp only
    rw [hv0, show (Finset.Ioc 0 k).sup v = k' from hv0 ▸ hsup, hvk, ite_eq_left rfl]
  rw [hstep]
  refine Perm.ext fun i ↦ ?_
  rw [Perm.mul_apply]
  dsimp [finRotateTraj]
  by_cases hi0 : i = 0
  · subst hi0
    rw [ite_eq_left rfl, hv0, Equiv.swap_apply_left]
  · rw [ite_eq_right hi0]
    by_cases hxt : i.1 ≤ t
    · have hxt1 : i.1 ≤ t + 1 := Nat.le_succ_of_le hxt
      rw [ite_eq_left hxt1]
      have hvi : v i = i := by simp [v, finRotateTraj, hi0, hxt]
      rw [hvi]
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
      · intro h; have := congrArg Fin.val h; dsimp [k'] at this; omega
    · by_cases hxeq : i.1 = t + 1
      · have hxt1 : i.1 ≤ t + 1 := hxeq.le
        rw [ite_eq_left hxt1]
        have hik : i = k := Fin.ext hxeq
        rw [hik, hvk, Equiv.swap_apply_right]
      · have hxt1 : ¬ i.1 ≤ t + 1 := by omega
        rw [ite_eq_right hxt1]
        by_cases hilt : i.1 < n - 1
        · rw [dite_eq_left hilt]
          have hvi : v i = ⟨i.1 + 1, by omega⟩ := by
            simp [v, finRotateTraj, hi0, hxt, hilt]
          rw [hvi]
          refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
          · intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
          · intro h; have := congrArg Fin.val h; dsimp [k'] at this; omega
        · rw [dite_eq_right hilt]
          have hvi : v i = 0 := by simp [v, finRotateTraj, hi0, hxt, hilt]
          rw [hvi]
          refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
          · intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
          · intro h; have := congrArg Fin.val h; dsimp [k'] at this; omega

/-- General explicit trajectory of `canonicalMaxShuffle^[t] (finRotate n)` for `0 ≤ t ≤ n - 2`. -/
theorem canonicalMaxShuffle_iterate_finRotate_of_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {t : ℕ}
    (ht : t ≤ n - 2) (i : Fin n) :
    (canonicalMaxShuffle^[t] (finRotate n)) i =
      if i = 0 then ⟨t + 1, by omega⟩
      else if i.1 ≤ t then i
      else if _ : i.1 < n - 1 then ⟨i.1 + 1, by omega⟩
      else 0 := by
  have htraj : ∀ m (hm : m ≤ n - 2),
      canonicalMaxShuffle^[m] (finRotate n) = finRotateTraj n m hn hm := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact (finRotateTraj_zero n hn hm).symm
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hm)]
      exact finRotateTraj_succ n m hn hm
  rw [htraj t ht]
  rfl

/-- For every max shuffle `M` and `2 ≤ n`, `M^[2 * n - 4] (finRotate n)` has front card
`1 ≠ 0`, witnessing `2 * n - 3 ≤ terminationNumber M`. -/
theorem maxShuffle_iterate_finRotate_apply_zero {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) (hn : 2 ≤ n) :
    (M^[2 * n - 4] (finRotate n)) 0 = ⟨1, by omega⟩ := by
  rw [maxShuffle_iterate_apply_zero_eq hM isMaxShuffle_canonicalMaxShuffle (2 * n - 4)
    (finRotate n)]
  set u := canonicalMaxShuffle^[n - 2] (finRotate n)
  have hu0 : u 0 = ⟨n - 1, by omega⟩ := by
    have h := canonicalMaxShuffle_iterate_finRotate_of_le hn (le_rfl : n - 2 ≤ n - 2) 0
    ext
    rw [h]
    dsimp
    omega
  have hle : canonicalMaxShuffle u 0 ≤ u 0 := by
    rw [canonicalMaxShuffle_apply_zero, Finset.sup_le_iff]
    intro x hx
    obtain ⟨hx0, _⟩ := Finset.mem_Ioc.mp hx
    have hx_ne0 : x ≠ 0 := hx0.ne'
    have hux := canonicalMaxShuffle_iterate_finRotate_of_le hn (le_rfl : n - 2 ≤ n - 2) x
    change u x = _ at hux
    rw [ite_eq_right hx_ne0] at hux
    rw [Fin.le_iff_val_le_val, hux, hu0]
    dsimp only
    split_ifs with h1 h2
    · exact Nat.le_trans h1 (by omega)
    · have := x.isLt; omega
    · exact Nat.zero_le _
  have hj : n - 2 ≤ (u 0).1 := by rw [hu0]; dsimp; omega
  have hdrop := maxShuffle_iterate_apply_zero_of_le isMaxShuffle_canonicalMaxShuffle hle hj
  have hsum : (n - 2) + (n - 2) = 2 * n - 4 := by omega
  rw [← hsum, add_comm, Function.iterate_add_apply]
  change canonicalMaxShuffle^[n - 2] u 0 = ⟨1, by omega⟩
  ext
  rw [hdrop, hu0]
  dsimp
  omega

/-- Exact termination number of every max shuffle on `Perm (Fin n)` for `2 ≤ n`:
`terminationNumber M = 2 * n - 3`. -/
theorem maxShuffle_terminationNumber {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) (hn : 2 ≤ n) :
    terminationNumber M = 2 * n - 3 := by
  refine le_antisymm (terminationNumber_le_of_forall fun w ↦ ?_) ?_
  · by_cases hw0 : w 0 = 0
    · exact hM.toIsHomingShuffle.homingTerminates_of_le
        ((homingTerminates_zero M w).mpr hw0) (Nat.zero_le _)
    · have hnot_inc : ∃ t < n - 1, M^[t + 1] w 0 ≤ M^[t] w 0 := by
        by_contra hall
        push Not at hall
        have hstep : ∀ t ≤ n - 1, ((w 0).1 + t) ≤ ((M^[t] w) 0).1 := by
          intro t
          induction t with
          | zero => intro _; simp
          | succ t ih =>
            intro ht
            have ht' : t < n - 1 := Nat.lt_of_succ_le ht
            have hlt : ((M^[t] w) 0).1 < ((M^[t + 1] w) 0).1 :=
              Fin.lt_def.mp (hall t ht')
            have ih' := ih ht'.le
            omega
        have hbad := hstep (n - 1) le_rfl
        have hpos : 1 ≤ (w 0).1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw0)
        have hlt := ((M^[n - 1] w) 0).isLt
        omega
      obtain ⟨t, ht, hle⟩ := hnot_inc
      rw [Function.iterate_succ_apply'] at hle
      have hterm_t := maxShuffle_terminates_of_apply_zero_le hM hle
      rw [homingTerminates_iff, ← Function.iterate_add_apply] at hterm_t
      have hle_sum : ((M^[t] w) 0).1 + t ≤ 2 * n - 3 := by
        have := ((M^[t] w) 0).isLt
        omega
      exact hM.toIsHomingShuffle.homingTerminates_of_le hterm_t hle_sum
  · have hnot : ¬ HomingTerminates M (finRotate n) (2 * n - 4) := by
      rw [homingTerminates_iff, maxShuffle_iterate_finRotate_apply_zero hM hn]
      intro h
      have := congrArg Fin.val h
      dsimp at this
      omega
    have hle := le_terminationNumber_of_not_homingTerminates hM.toIsHomingShuffle hnot
    omega

/-- Explicit 7-step one-line trajectory of `canonicalMaxShuffle` on `finRotate 5`
(`(2, 3, 4, 5, 1)`), reaching `(1, 2, 3, 4, 5)` at step 7 and not terminating by step 6. -/
theorem canonicalMaxShuffle_finRotate_five_trajectory :
    let w : Perm (Fin 5) := finRotate 5
    oneLineList w = [2, 3, 4, 5, 1] ∧
      oneLineList (canonicalMaxShuffle^[1] w) = [3, 2, 4, 5, 1] ∧
      oneLineList (canonicalMaxShuffle^[2] w) = [4, 2, 3, 5, 1] ∧
      oneLineList (canonicalMaxShuffle^[3] w) = [5, 2, 3, 4, 1] ∧
      oneLineList (canonicalMaxShuffle^[4] w) = [4, 2, 3, 1, 5] ∧
      oneLineList (canonicalMaxShuffle^[5] w) = [3, 2, 1, 4, 5] ∧
      oneLineList (canonicalMaxShuffle^[6] w) = [2, 1, 3, 4, 5] ∧
      oneLineList (canonicalMaxShuffle^[7] w) = [1, 2, 3, 4, 5] ∧
      canonicalMaxShuffle^[7] w = 1 ∧
      ¬ HomingTerminates canonicalMaxShuffle w 6 ∧
      HomingTerminates canonicalMaxShuffle w 7 := by
  let w : Perm (Fin 5) := finRotate 5
  have h1 : canonicalMaxShuffle^[1] w = Equiv.swap 1 2 * w := by decide
  have h2 : canonicalMaxShuffle^[2] w = Equiv.swap 2 3 * (canonicalMaxShuffle^[1] w) := by
    rw [Function.iterate_succ_apply', h1]; decide
  have h3 : canonicalMaxShuffle^[3] w = Equiv.swap 3 4 * (canonicalMaxShuffle^[2] w) := by
    rw [Function.iterate_succ_apply', h2]; decide
  have h4 : canonicalMaxShuffle^[4] w =
      Equiv.swap 0 4 * Equiv.swap 4 3 * (canonicalMaxShuffle^[3] w) := by
    rw [Function.iterate_succ_apply', h3]; decide
  have h5 : canonicalMaxShuffle^[5] w =
      Equiv.swap 0 3 * Equiv.swap 3 2 * (canonicalMaxShuffle^[4] w) := by
    rw [Function.iterate_succ_apply', h4]; decide
  have h6 : canonicalMaxShuffle^[6] w =
      Equiv.swap 0 2 * Equiv.swap 2 1 * (canonicalMaxShuffle^[5] w) := by
    rw [Function.iterate_succ_apply', h5]; decide
  have h7 : canonicalMaxShuffle^[7] w = 1 := by
    rw [Function.iterate_succ_apply', h6]; decide
  have hnot6 : ¬ HomingTerminates canonicalMaxShuffle w 6 := by
    rw [homingTerminates_iff, h6]
    decide
  have hterm7 : HomingTerminates canonicalMaxShuffle w 7 := by
    rw [homingTerminates_iff, h7]
    rfl
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h7, hnot6, hterm7⟩
  · rw [h1]; decide
  · rw [h2, h1]; decide
  · rw [h3, h2, h1]; decide
  · rw [h4, h3, h2, h1]; decide
  · rw [h5, h4, h3, h2, h1]; decide
  · rw [h6, h5, h4, h3, h2, h1]; decide
  · rw [h7]; decide

/-- For every max shuffle `M` and `2 ≤ n`, `M` does not terminate on `finRotate n` by step
`2 * n - 4`. -/
theorem maxShuffle_finRotate_not_homingTerminates {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) (hn : 2 ≤ n) :
    ¬ HomingTerminates M (finRotate n) (2 * n - 4) := by
  rw [homingTerminates_iff, maxShuffle_iterate_finRotate_apply_zero hM hn]
  intro h
  have hval := congrArg Fin.val h
  dsimp at hval
  omega

/-- Concrete `S_4` comparison witnesses:
- `w = (2, 3, 0, 1) = swap 0 2 * swap 1 3` is sorted by `canonicalMaxShuffle` in 4 steps while
  both `transpositionShuffle` and `topswopsShuffle` terminate immediately at step 1 without
  sorting `w`;
- `u = (1, 0, 3, 2) = swap 0 1 * swap 2 3` belongs to `homingUnsortables 4` and is not sorted
  by `canonicalMaxShuffle`;
- `terminationNumber (canonicalMaxShuffle (n := 4)) = 5` and
  `Fintype.card (Quotient (homingPrefixSetoid 4)) = 16`. -/
theorem maxShuffle_s4_witness :
    let w : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let u : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    IsMaxShuffle (canonicalMaxShuffle (n := 4)) ∧
      canonicalMaxShuffle w = mckinleyShuffle w ∧
      canonicalMaxShuffle^[4] w = 1 ∧
      HomingSorts canonicalMaxShuffle w ∧
      w ∉ homingUnsortables 4 ∧
      transpositionShuffle w 0 = 0 ∧
      transpositionShuffle w ≠ 1 ∧
      topswopsShuffle w 0 = 0 ∧
      topswopsShuffle w ≠ 1 ∧
      u ∈ homingUnsortables 4 ∧
      ¬ HomingSorts canonicalMaxShuffle u ∧
      terminationNumber (canonicalMaxShuffle (n := 4)) = 5 ∧
      Fintype.card (Quotient (homingPrefixSetoid 4)) = 16 := by
  dsimp only
  have hmax : IsMaxShuffle (canonicalMaxShuffle (n := 4)) := isMaxShuffle_canonicalMaxShuffle
  have hcm : canonicalMaxShuffle (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) =
      mckinleyShuffle (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) := by decide
  have h4 : canonicalMaxShuffle^[4] (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) = 1 := by
    decide
  have hsorts : HomingSorts canonicalMaxShuffle (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) :=
    ⟨4, h4⟩
  have hnotu : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) ∉ homingUnsortables 4 := by decide
  have ht0 : transpositionShuffle (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) 0 = 0 := by decide
  have ht1 : transpositionShuffle (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) ≠ 1 := by decide
  have hs0 : topswopsShuffle (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) 0 = 0 := by decide
  have hs1 : topswopsShuffle (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) ≠ 1 := by decide
  have hu : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) ∈ homingUnsortables 4 := by decide
  have hunsorts : ¬ HomingSorts canonicalMaxShuffle (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) :=
    homingUnsortable_not_homingSorts hu hmax.toIsHomingShuffle
  have htn : terminationNumber (canonicalMaxShuffle (n := 4)) = 5 :=
    maxShuffle_terminationNumber hmax (by decide)
  have hcard : Fintype.card (Quotient (homingPrefixSetoid 4)) = 16 := by
    rw [card_homingPrefixQuotient]
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc]
    decide
  exact ⟨hmax, hcm, h4, hsorts, hnotu, ht0, ht1, hs0, hs1, hu, hunsorts, htn, hcard⟩

end Section62ExactTermination

end Papers.arxiv_2410_22548
