module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Mohammed
   Mouniane, "Hyperstability of some functional equations in modular spaces", arXiv:2410.09082,
   https://arxiv.org/abs/2410.09082. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09082.Preliminaries

/-!
# Domain Extension for the General Linear Functional Equation (`arXiv:2410.09082`)

Auxiliary lemmas extending the general linear functional equation from non-zero, non-diagonal pairs
to all of `E × E` via shifted rays in a symmetric linearly closed subset `E`, supporting Section 3
of Baza, Rossafi, and Mouniane (`arXiv:2410.09082`).

## Main declarations

* `Papers.arxiv_2410_09082.eventually_add_mul_nat_ne_zero`: affine scalar non-vanishing for
  large `n : ℕ`.
* `Papers.arxiv_2410_09082.generalLinear_extend_to_all`: extends the general linear equation from
  `x ≠ 0`, `y ≠ 0`, `a • x + b • y ≠ 0`, `(a ≠ b → x + y ≠ 0)`, `(a ≠ -b → x - y ≠ 0)` to all
  `x, y ∈ E` given `∃ w ∈ E, w ≠ 0` and the zero-normalization identities.
-/

public section

open Filter Finset Function Set
open scoped Topology

namespace Papers.arxiv_2410_09082

section GeneralLinearExtend

/-- For `c ≠ 0` or `d ≠ 0` in an `RCLike` field, `c * n + d ≠ 0` for all sufficiently large
`n : ℕ`. -/
lemma eventually_add_mul_nat_ne_zero {𝕜 : Type*} [RCLike 𝕜] (c d : 𝕜)
    (hcd : c ≠ 0 ∨ d ≠ 0) : ∀ᶠ n : ℕ in atTop, c * (n : 𝕜) + d ≠ 0 := by
  by_cases hc : c = 0
  · subst hc
    have hd : d ≠ 0 := hcd.resolve_left (not_not.mpr rfl)
    exact Eventually.of_forall fun n ↦ by simpa using hd
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨N, hN⟩ := exists_nat_gt (‖d‖ / ‖c‖)
    filter_upwards [eventually_ge_atTop N] with n hn h0
    have hnorm : ‖c‖ * (n : ℝ) = ‖d‖ := by
      have h1 : c * (n : 𝕜) = -d := eq_neg_of_add_eq_zero_left h0
      simpa only [norm_mul, RCLike.norm_natCast, norm_neg] using congr_arg norm h1
    have hlt : ‖d‖ < ‖c‖ * (n : ℝ) := by
      calc
        ‖d‖ = ‖c‖ * (‖d‖ / ‖c‖) := (mul_div_cancel₀ _ hc_pos.ne').symm
        _ < ‖c‖ * (N : ℝ) := mul_lt_mul_of_pos_left hN hc_pos
        _ ≤ ‖c‖ * (n : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hc_pos.le
    linarith

private lemma eventually_add_nat_smul_ne_zero (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] (u v : X) (hv : v ≠ 0) :
    ∀ᶠ k : ℕ in atTop, u + (k : 𝕜) • v ≠ 0 := by
  by_cases h_ex : ∃ k : ℕ, u + (k : 𝕜) • v = 0
  · obtain ⟨k₀, hk₀⟩ := h_ex
    filter_upwards [eventually_gt_atTop k₀] with k hk h0
    have hdiff : ((k : 𝕜) - (k₀ : 𝕜)) • v = 0 := by
      rw [sub_smul, eq_neg_of_add_eq_zero_right h0, eq_neg_of_add_eq_zero_right hk₀, sub_self]
    rcases smul_eq_zero.mp hdiff with hc | hv0
    · exact absurd (Nat.cast_injective (sub_eq_zero.mp hc)) (by omega)
    · exact hv hv0
  · push Not at h_ex
    exact Eventually.of_forall h_ex

/-- Extends the general linear functional equation from non-zero, non-diagonal pairs in `E`
to all `x, y ∈ E`, assuming `∃ w ∈ E, w ≠ 0` and the zero-normalization identities. -/
lemma generalLinear_extend_to_all {𝕜 𝕜' X Y : Type*} [RCLike 𝕜] [RCLike 𝕜']
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) (hE_ne : ∃ w ∈ E, w ≠ 0) {a b : 𝕜} (ha : a ≠ 0)
    (hb : b ≠ 0) {A B : ℝ} {C : Y} {φ : X → Y}
    (hgen : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 → a • x + b • y ≠ 0 →
      (a ≠ b → x + y ≠ 0) → (a ≠ -b → x - y ≠ 0) →
      φ (a • x + b • y) = (A : 𝕜') • φ x + (B : 𝕜') • φ y + C)
    (h0_sym : ∀ x ∈ E,
      ((A + B : ℝ) : 𝕜') • φ 0 = (A : 𝕜') • φ x + (B : 𝕜') • φ ((-a * b⁻¹) • x))
    (hC : C = ((1 - A - B : ℝ) : 𝕜') • φ 0) :
    ∀ x ∈ E, ∀ y ∈ E, φ (a • x + b • y) = (A : 𝕜') • φ x + (B : 𝕜') • φ y + C := by
  let g : X → Y := fun z ↦ φ z - φ 0
  have hg0 : g 0 = 0 := sub_self _
  have hiff : ∀ u v : X,
      φ (a • u + b • v) = (A : 𝕜') • φ u + (B : 𝕜') • φ v + C ↔
      g (a • u + b • v) = (A : 𝕜') • g u + (B : 𝕜') • g v := by
    intro u v
    dsimp only [g]
    rw [hC, RCLike.ofReal_sub, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, sub_smul, one_smul,
      smul_sub, smul_sub]
    constructor
    · intro h
      have h' := congr_arg (fun z : Y ↦ z - φ 0) h
      abel_nf at h' ⊢
      exact h'
    · intro h
      have h' := congr_arg (fun z : Y ↦ z + φ 0) h
      abel_nf at h' ⊢
      exact h'
  have hg_cancel : ∀ u ∈ E, (A : 𝕜') • g u + (B : 𝕜') • g ((-a * b⁻¹) • u) = 0 := by
    intro u hu
    have h1 := h0_sym u hu
    rw [RCLike.ofReal_add, add_smul] at h1
    calc
      (A : 𝕜') • g u + (B : 𝕜') • g ((-a * b⁻¹) • u)
        = (A : 𝕜') • φ u + (B : 𝕜') • φ ((-a * b⁻¹) • u) -
            ((A : 𝕜') • φ 0 + (B : 𝕜') • φ 0) := by
          dsimp only [g]; rw [smul_sub, smul_sub]; abel
      _ = ((A : 𝕜') • φ 0 + (B : 𝕜') • φ 0) - ((A : 𝕜') • φ 0 + (B : 𝕜') • φ 0) := by
          rw [← h1]
      _ = 0 := sub_self _
  have hg_nz_ok : ∀ u ∈ E, u ≠ 0 → ∀ v ∈ E, v ≠ 0 →
      (a ≠ b → u + v ≠ 0) → (a ≠ -b → u - v ≠ 0) →
      g (a • u + b • v) = (A : 𝕜') • g u + (B : 𝕜') • g v := by
    intro u hu hu0 v hv hv0 huv_add huv_sub
    by_cases huv0 : a • u + b • v = 0
    · have hv_eq : v = (-a * b⁻¹) • u := by
        have hbv : b • v = (b * (-a * b⁻¹)) • u := by
          have hb1 : b • v = -(a • u) := eq_neg_of_add_eq_zero_right huv0
          rw [hb1]
          calc
            -(a • u) = (-a) • u := (neg_smul a u).symm
            _ = (-a * (b * b⁻¹)) • u := by rw [mul_inv_cancel₀ hb, mul_one]
            _ = (b * (-a * b⁻¹)) • u := by ring_nf
        have hinv := congr_arg (fun z : X ↦ b⁻¹ • z) hbv
        rw [smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul, ← mul_assoc, inv_mul_cancel₀ hb,
          one_mul] at hinv
        exact hinv
      rw [huv0, hg0, hv_eq, hg_cancel u hu]
    · exact (hiff u v).mp (hgen u hu hu0 v hv hv0 huv0 huv_add huv_sub)
  have h_ax_by_ok : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 →
      (a ≠ b → x + (a * b⁻¹) • y ≠ 0) → (a ≠ -b → x - (a * b⁻¹) • y ≠ 0) →
      g (a • (x + y)) = (A : 𝕜') • g x + (B : 𝕜') • g ((a * b⁻¹) • y) := by
    intro x hx hx0 y hy hy0 hadd hsub
    have hvec : a • (x + y) = a • x + b • ((a * b⁻¹) • y) := by
      rw [smul_add, smul_smul]
      congr 2
      calc
        a = a * (b * b⁻¹) := by rw [mul_inv_cancel₀ hb, mul_one]
        _ = b * (a * b⁻¹) := by ring
    rw [hvec]
    exact hg_nz_ok x hx hx0 ((a * b⁻¹) • y) (hE.smul_mem (a * b⁻¹) hy)
      (smul_ne_zero (mul_ne_zero ha (inv_ne_zero hb)) hy0) hadd hsub
  obtain ⟨w₀, hw₀, hw₀_ne⟩ := hE_ne
  set c₀ : Y := (B : 𝕜') • g ((a * b⁻¹) • w₀) - (A : 𝕜') • g w₀
  have h_by_to_ay : ∀ y ∈ E, y ≠ 0 → (B : 𝕜') • g ((a * b⁻¹) • y) = (A : 𝕜') • g y + c₀ := by
    intro y hy hy0
    have haw0_ne : (a * b⁻¹) • w₀ ≠ 0 := smul_ne_zero (mul_ne_zero ha (inv_ne_zero hb)) hw₀_ne
    have h1 := eventually_add_nat_smul_ne_zero 𝕜 w₀ ((a * b⁻¹) • w₀) haw0_ne
    have h2 := eventually_add_nat_smul_ne_zero 𝕜 w₀ (-((a * b⁻¹) • w₀))
      (neg_ne_zero.mpr haw0_ne)
    have h3 := eventually_add_nat_smul_ne_zero 𝕜 ((a * b⁻¹) • w₀) w₀ hw₀_ne
    have h4 := eventually_add_nat_smul_ne_zero 𝕜 (-((a * b⁻¹) • w₀)) w₀ hw₀_ne
    have h5 := eventually_add_nat_smul_ne_zero 𝕜 y ((a * b⁻¹) • w₀) haw0_ne
    have h6 := eventually_add_nat_smul_ne_zero 𝕜 y (-((a * b⁻¹) • w₀))
      (neg_ne_zero.mpr haw0_ne)
    have h7 := eventually_add_nat_smul_ne_zero 𝕜 ((a * b⁻¹) • y) w₀ hw₀_ne
    have h8 := eventually_add_nat_smul_ne_zero 𝕜 (-((a * b⁻¹) • y)) w₀ hw₀_ne
    obtain ⟨k, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk_pos⟩ :=
      (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and
        (eventually_ge_atTop 1))))))))).exists
    set z : X := (k : 𝕜) • w₀
    have hz : z ∈ E := hE.smul_mem (k : 𝕜) hw₀
    have hz0 : z ≠ 0 := smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hw₀_ne
    have h_zw₀_1 : w₀ + (a * b⁻¹) • z ≠ 0 := by
      have heq : w₀ + (a * b⁻¹) • z = w₀ + (k : 𝕜) • ((a * b⁻¹) • w₀) := by
        dsimp only [z]
        rw [smul_smul, smul_smul, mul_comm]
      rw [heq]
      exact hk1
    have h_zw₀_2 : w₀ - (a * b⁻¹) • z ≠ 0 := by
      have heq : w₀ - (a * b⁻¹) • z = w₀ + (k : 𝕜) • (-((a * b⁻¹) • w₀)) := by
        dsimp only [z]
        rw [smul_neg, smul_smul, smul_smul, mul_comm, ← sub_eq_add_neg]
      rw [heq]
      exact hk2
    have h_zw₀_3 : z + (a * b⁻¹) • w₀ ≠ 0 := by
      rw [add_comm]
      exact hk3
    have h_zw₀_4 : z - (a * b⁻¹) • w₀ ≠ 0 := by
      rw [sub_eq_add_neg, add_comm]
      exact hk4
    have h_zy_1 : y + (a * b⁻¹) • z ≠ 0 := by
      have heq : y + (a * b⁻¹) • z = y + (k : 𝕜) • ((a * b⁻¹) • w₀) := by
        dsimp only [z]
        rw [smul_smul, smul_smul, mul_comm]
      rw [heq]
      exact hk5
    have h_zy_2 : y - (a * b⁻¹) • z ≠ 0 := by
      have heq : y - (a * b⁻¹) • z = y + (k : 𝕜) • (-((a * b⁻¹) • w₀)) := by
        dsimp only [z]
        rw [smul_neg, smul_smul, smul_smul, mul_comm, ← sub_eq_add_neg]
      rw [heq]
      exact hk6
    have h_zy_3 : z + (a * b⁻¹) • y ≠ 0 := by
      rw [add_comm]
      exact hk7
    have h_zy_4 : z - (a * b⁻¹) • y ≠ 0 := by
      rw [sub_eq_add_neg, add_comm]
      exact hk8
    have h_w₀z := h_ax_by_ok w₀ hw₀ hw₀_ne z hz hz0 (fun _ ↦ h_zw₀_1) (fun _ ↦ h_zw₀_2)
    have h_zw₀ := h_ax_by_ok z hz hz0 w₀ hw₀ hw₀_ne (fun _ ↦ h_zw₀_3) (fun _ ↦ h_zw₀_4)
    rw [add_comm z w₀] at h_zw₀
    have hc_z : (B : 𝕜') • g ((a * b⁻¹) • z) - (A : 𝕜') • g z = c₀ := by
      have heq := h_w₀z.symm.trans h_zw₀
      have hsub := congr_arg (fun w : Y ↦ w - (A : 𝕜') • g z - (A : 𝕜') • g w₀) heq
      dsimp only [c₀]
      calc
        (B : 𝕜') • g ((a * b⁻¹) • z) - (A : 𝕜') • g z
          = (A : 𝕜') • g w₀ + (B : 𝕜') • g ((a * b⁻¹) • z) - (A : 𝕜') • g z -
              (A : 𝕜') • g w₀ := by abel
        _ = (A : 𝕜') • g z + (B : 𝕜') • g ((a * b⁻¹) • w₀) - (A : 𝕜') • g z -
              (A : 𝕜') • g w₀ := hsub
        _ = (B : 𝕜') • g ((a * b⁻¹) • w₀) - (A : 𝕜') • g w₀ := by abel
    have h_yz := h_ax_by_ok y hy hy0 z hz hz0 (fun _ ↦ h_zy_1) (fun _ ↦ h_zy_2)
    have h_zy := h_ax_by_ok z hz hz0 y hy hy0 (fun _ ↦ h_zy_3) (fun _ ↦ h_zy_4)
    rw [add_comm z y] at h_zy
    have heq_yz : (B : 𝕜') • g ((a * b⁻¹) • y) - (A : 𝕜') • g y =
        (B : 𝕜') • g ((a * b⁻¹) • z) - (A : 𝕜') • g z := by
      have heq := h_zy.symm.trans h_yz
      have hsub := congr_arg (fun w : Y ↦ w - (A : 𝕜') • g y - (A : 𝕜') • g z) heq
      calc
        (B : 𝕜') • g ((a * b⁻¹) • y) - (A : 𝕜') • g y
          = (A : 𝕜') • g z + (B : 𝕜') • g ((a * b⁻¹) • y) - (A : 𝕜') • g y -
              (A : 𝕜') • g z := by abel
        _ = (A : 𝕜') • g y + (B : 𝕜') • g ((a * b⁻¹) • z) - (A : 𝕜') • g y -
              (A : 𝕜') • g z := hsub
        _ = (B : 𝕜') • g ((a * b⁻¹) • z) - (A : 𝕜') • g z := by abel
    have heq_c : (B : 𝕜') • g ((a * b⁻¹) • y) - (A : 𝕜') • g y = c₀ := heq_yz.trans hc_z
    exact eq_add_of_sub_eq' heq_c
  have h_sum_a_ok : ∀ u ∈ E, u ≠ 0 → ∀ v ∈ E, v ≠ 0 →
      (a ≠ b → u + (a * b⁻¹) • v ≠ 0) → (a ≠ -b → u - (a * b⁻¹) • v ≠ 0) →
      g (a • (u + v)) = (A : 𝕜') • g u + (A : 𝕜') • g v + c₀ := by
    intro u hu hu0 v hv hv0 hadd hsub
    rw [h_ax_by_ok u hu hu0 v hv hv0 hadd hsub, h_by_to_ay v hv hv0, add_assoc]
  have h_odd_a : ∀ x ∈ E, x ≠ 0 → (A : 𝕜') • g x + (A : 𝕜') • g (-x) = -c₀ := by
    intro x hx hx0
    have hadd : a ≠ b → x + (a * b⁻¹) • (-x) ≠ 0 := by
      intro hab
      rw [smul_neg, ← sub_eq_add_neg]
      have hvec : x - (a * b⁻¹) • x = (1 - a * b⁻¹) • x := by rw [sub_smul, one_smul]
      rw [hvec]
      refine smul_ne_zero ?_ hx0
      intro h0
      apply hab
      have h1 : a * b⁻¹ = 1 := (sub_eq_zero.mp h0).symm
      calc
        a = a * b⁻¹ * b := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
        _ = 1 * b := by rw [h1]
        _ = b := one_mul b
    have hsub : a ≠ -b → x - (a * b⁻¹) • (-x) ≠ 0 := by
      intro hab
      rw [smul_neg, sub_neg_eq_add]
      have hvec : x + (a * b⁻¹) • x = (1 + a * b⁻¹) • x := by rw [add_smul, one_smul]
      rw [hvec]
      refine smul_ne_zero ?_ hx0
      intro h0
      apply hab
      have h1 : a * b⁻¹ = -1 := eq_neg_of_add_eq_zero_right h0
      calc
        a = a * b⁻¹ * b := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
        _ = -1 * b := by rw [h1]
        _ = -b := neg_one_mul b
    have h1 := h_sum_a_ok x hx hx0 (-x) (hE.neg_mem hx) (neg_ne_zero.mpr hx0) hadd hsub
    rw [add_neg_cancel, smul_zero, hg0] at h1
    have hres := congr_arg (fun z : Y ↦ z - c₀) h1.symm
    abel_nf at hres ⊢
    exact hres
  have h_mul_nat : ∀ x ∈ E, x ≠ 0 → ∀ k : ℕ, 1 ≤ k →
      g (a • ((k : 𝕜) • x)) = (k : ℕ) • g (a • x) := by
    intro x hx hx0 k hk
    have h_step : ∀ᶠ r : ℕ in atTop,
        (A : 𝕜') • g (((r + 1 : ℕ) : 𝕜) • x) - (A : 𝕜') • g ((r : 𝕜) • x) = g (a • x) := by
      have hc1 : (1 - a * b⁻¹ : 𝕜) ≠ 0 ∨ (1 : 𝕜) ≠ 0 := Or.inr one_ne_zero
      have hc2 : (1 + a * b⁻¹ : 𝕜) ≠ 0 ∨ (1 : 𝕜) ≠ 0 := Or.inr one_ne_zero
      filter_upwards [eventually_ge_atTop 1,
        eventually_add_mul_nat_ne_zero (1 - a * b⁻¹ : 𝕜) (1 : 𝕜) hc1,
        eventually_add_mul_nat_ne_zero (1 + a * b⁻¹ : 𝕜) (1 : 𝕜) hc2]
        with r hr hne1 hne2
      have hr1_ne : ((r + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      have hr_ne : (r : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hadd : ((r + 1 : ℕ) : 𝕜) • x + (a * b⁻¹) • (-((r : 𝕜) • x)) ≠ 0 := by
        rw [smul_neg, ← sub_eq_add_neg, smul_smul, ← sub_smul]
        refine smul_ne_zero ?_ hx0
        push_cast
        have hlin : (r : 𝕜) + 1 - a * b⁻¹ * (r : 𝕜) = (1 - a * b⁻¹) * (r : 𝕜) + 1 := by ring
        rw [hlin]
        exact hne1
      have hsub : ((r + 1 : ℕ) : 𝕜) • x - (a * b⁻¹) • (-((r : 𝕜) • x)) ≠ 0 := by
        rw [smul_neg, sub_neg_eq_add, smul_smul, ← add_smul]
        refine smul_ne_zero ?_ hx0
        push_cast
        have hlin : (r : 𝕜) + 1 + a * b⁻¹ * (r : 𝕜) = (1 + a * b⁻¹) * (r : 𝕜) + 1 := by ring
        rw [hlin]
        exact hne2
      have hs := h_sum_a_ok (((r + 1 : ℕ) : 𝕜) • x) (hE.smul_mem _ hx) (smul_ne_zero hr1_ne hx0)
        (-((r : 𝕜) • x)) (hE.neg_mem (hE.smul_mem _ hx))
        (neg_ne_zero.mpr (smul_ne_zero hr_ne hx0)) (fun _ ↦ hadd) (fun _ ↦ hsub)
      have hvec : ((r + 1 : ℕ) : 𝕜) • x + (-((r : 𝕜) • x)) = x := by
        push_cast
        rw [add_smul, one_smul]
        abel
      have hodd := h_odd_a ((r : 𝕜) • x) (hE.smul_mem _ hx) (smul_ne_zero hr_ne hx0)
      have hodd_sub : (A : 𝕜') • g (-((r : 𝕜) • x)) = -c₀ - (A : 𝕜') • g ((r : 𝕜) • x) :=
        eq_sub_of_add_eq' hodd
      rw [hvec, hodd_sub] at hs
      rw [hs]
      abel
    have h_direct : ∀ᶠ n : ℕ in atTop,
        g (a • ((k : 𝕜) • x)) =
          (A : 𝕜') • g (((n + k : ℕ) : 𝕜) • x) - (A : 𝕜') • g ((n : 𝕜) • x) := by
      have hc1 : (1 - a * b⁻¹ : 𝕜) ≠ 0 ∨ (k : 𝕜) ≠ 0 :=
        Or.inr (Nat.cast_ne_zero.mpr (by omega))
      have hc2 : (1 + a * b⁻¹ : 𝕜) ≠ 0 ∨ (k : 𝕜) ≠ 0 :=
        Or.inr (Nat.cast_ne_zero.mpr (by omega))
      filter_upwards [eventually_ge_atTop 1,
        eventually_add_mul_nat_ne_zero (1 - a * b⁻¹ : 𝕜) (k : 𝕜) hc1,
        eventually_add_mul_nat_ne_zero (1 + a * b⁻¹ : 𝕜) (k : 𝕜) hc2]
        with n hn hne1 hne2
      have hnk_ne : ((n + k : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn_ne : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hadd : ((n + k : ℕ) : 𝕜) • x + (a * b⁻¹) • (-((n : 𝕜) • x)) ≠ 0 := by
        rw [smul_neg, ← sub_eq_add_neg, smul_smul, ← sub_smul]
        refine smul_ne_zero ?_ hx0
        push_cast
        have hlin : (n : 𝕜) + (k : 𝕜) - a * b⁻¹ * (n : 𝕜) =
            (1 - a * b⁻¹) * (n : 𝕜) + (k : 𝕜) := by ring
        rw [hlin]
        exact hne1
      have hsub : ((n + k : ℕ) : 𝕜) • x - (a * b⁻¹) • (-((n : 𝕜) • x)) ≠ 0 := by
        rw [smul_neg, sub_neg_eq_add, smul_smul, ← add_smul]
        refine smul_ne_zero ?_ hx0
        push_cast
        have hlin : (n : 𝕜) + (k : 𝕜) + a * b⁻¹ * (n : 𝕜) =
            (1 + a * b⁻¹) * (n : 𝕜) + (k : 𝕜) := by ring
        rw [hlin]
        exact hne2
      have hs := h_sum_a_ok (((n + k : ℕ) : 𝕜) • x) (hE.smul_mem _ hx) (smul_ne_zero hnk_ne hx0)
        (-((n : 𝕜) • x)) (hE.neg_mem (hE.smul_mem _ hx))
        (neg_ne_zero.mpr (smul_ne_zero hn_ne hx0)) (fun _ ↦ hadd) (fun _ ↦ hsub)
      have hvec : ((n + k : ℕ) : 𝕜) • x + (-((n : 𝕜) • x)) = (k : 𝕜) • x := by
        push_cast
        rw [add_smul]
        abel
      have hodd := h_odd_a ((n : 𝕜) • x) (hE.smul_mem _ hx) (smul_ne_zero hn_ne hx0)
      have hodd_sub : (A : 𝕜') • g (-((n : 𝕜) • x)) = -c₀ - (A : 𝕜') • g ((n : 𝕜) • x) :=
        eq_sub_of_add_eq' hodd
      rw [hvec, hodd_sub] at hs
      rw [hs]
      abel
    obtain ⟨N, hN_step⟩ := eventually_atTop.mp h_step
    obtain ⟨M, hM_dir⟩ := eventually_atTop.mp h_direct
    set n := max N M
    have hdir := hM_dir n (le_max_right N M)
    have htel : (A : 𝕜') • g (((n + k : ℕ) : 𝕜) • x) - (A : 𝕜') • g ((n : 𝕜) • x) =
        ∑ j ∈ Finset.range k,
          ((A : 𝕜') • g (((n + j + 1 : ℕ) : 𝕜) • x) -
            (A : 𝕜') • g (((n + j : ℕ) : 𝕜) • x)) := by
      have hs := Finset.sum_range_sub
        (fun j ↦ (A : 𝕜') • g (((n + j : ℕ) : 𝕜) • x)) k
      simpa only [add_zero, add_assoc] using hs.symm
    have hsum_const : ∑ j ∈ Finset.range k,
        ((A : 𝕜') • g (((n + j + 1 : ℕ) : 𝕜) • x) - (A : 𝕜') • g (((n + j : ℕ) : 𝕜) • x)) =
        (k : ℕ) • g (a • x) := by
      have hcongr : ∀ j ∈ Finset.range k,
          (A : 𝕜') • g (((n + j + 1 : ℕ) : 𝕜) • x) -
            (A : 𝕜') • g (((n + j : ℕ) : 𝕜) • x) = g (a • x) := by
        intro j _
        exact hN_step (n + j) (le_trans (le_max_left N M) (Nat.le_add_right n j))
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range]
    rw [hdir, htel, hsum_const]
  have h_shift_a : ∀ x ∈ E, x ≠ 0 →
      g (a • x) = (A : 𝕜') • g x + ((1 / 2 : ℝ) : 𝕜') • c₀ := by
    intro x hx hx0
    have h_step_m : ∀ᶠ m : ℕ in atTop,
        (A : 𝕜') • g (((m + 1 : ℕ) : 𝕜) • x) - (A : 𝕜') • g ((m : 𝕜) • x) = g (a • x) := by
      have hc1 : (1 - a * b⁻¹ : 𝕜) ≠ 0 ∨ (1 : 𝕜) ≠ 0 := Or.inr one_ne_zero
      have hc2 : (1 + a * b⁻¹ : 𝕜) ≠ 0 ∨ (1 : 𝕜) ≠ 0 := Or.inr one_ne_zero
      filter_upwards [eventually_ge_atTop 1,
        eventually_add_mul_nat_ne_zero (1 - a * b⁻¹ : 𝕜) (1 : 𝕜) hc1,
        eventually_add_mul_nat_ne_zero (1 + a * b⁻¹ : 𝕜) (1 : 𝕜) hc2]
        with m hm hne1 hne2
      have hm1_ne : ((m + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hm_ne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hadd : ((m + 1 : ℕ) : 𝕜) • x + (a * b⁻¹) • (-((m : 𝕜) • x)) ≠ 0 := by
        rw [smul_neg, ← sub_eq_add_neg, smul_smul, ← sub_smul]
        refine smul_ne_zero ?_ hx0
        push_cast
        have hlin : (m : 𝕜) + 1 - a * b⁻¹ * (m : 𝕜) = (1 - a * b⁻¹) * (m : 𝕜) + 1 := by ring
        rw [hlin]
        exact hne1
      have hsub : ((m + 1 : ℕ) : 𝕜) • x - (a * b⁻¹) • (-((m : 𝕜) • x)) ≠ 0 := by
        rw [smul_neg, sub_neg_eq_add, smul_smul, ← add_smul]
        refine smul_ne_zero ?_ hx0
        push_cast
        have hlin : (m : 𝕜) + 1 + a * b⁻¹ * (m : 𝕜) = (1 + a * b⁻¹) * (m : 𝕜) + 1 := by ring
        rw [hlin]
        exact hne2
      have hs := h_sum_a_ok (((m + 1 : ℕ) : 𝕜) • x) (hE.smul_mem _ hx) (smul_ne_zero hm1_ne hx0)
        (-((m : 𝕜) • x)) (hE.neg_mem (hE.smul_mem _ hx))
        (neg_ne_zero.mpr (smul_ne_zero hm_ne hx0)) (fun _ ↦ hadd) (fun _ ↦ hsub)
      have hvec : ((m + 1 : ℕ) : 𝕜) • x + (-((m : 𝕜) • x)) = x := by
        push_cast
        rw [add_smul, one_smul]
        abel
      have hodd := h_odd_a ((m : 𝕜) • x) (hE.smul_mem _ hx) (smul_ne_zero hm_ne hx0)
      have hodd_sub : (A : 𝕜') • g (-((m : 𝕜) • x)) = -c₀ - (A : 𝕜') • g ((m : 𝕜) • x) :=
        eq_sub_of_add_eq' hodd
      rw [hvec, hodd_sub] at hs
      rw [hs]
      abel
    have hev_xm1 := eventually_add_mul_nat_ne_zero (a * b⁻¹) (1 : 𝕜) (Or.inr one_ne_zero)
    have hev_xm2 := eventually_add_mul_nat_ne_zero (-a * b⁻¹) (1 : 𝕜) (Or.inr one_ne_zero)
    have hev_mm1 := eventually_add_mul_nat_ne_zero (1 + a * b⁻¹ : 𝕜) (1 : 𝕜) (Or.inr one_ne_zero)
    have hev_mm2 := eventually_add_mul_nat_ne_zero (1 - a * b⁻¹ : 𝕜) (1 : 𝕜) (Or.inr one_ne_zero)
    obtain ⟨m, hm1, hm_step, hxm1, hxm2, hmm1, hmm2⟩ :=
      ((eventually_ge_atTop 1).and (h_step_m.and (hev_xm1.and (hev_xm2.and
        (hev_mm1.and hev_mm2))))).exists
    have hm_ne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : ((m + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hx_m_add : x + (a * b⁻¹) • ((m : 𝕜) • x) ≠ 0 := by
      have hvec : x + (a * b⁻¹) • ((m : 𝕜) • x) = (a * b⁻¹ * (m : 𝕜) + 1) • x := by
        rw [smul_smul, add_smul, one_smul]
        abel
      rw [hvec]
      exact smul_ne_zero hxm1 hx0
    have hx_m_sub : x - (a * b⁻¹) • ((m : 𝕜) • x) ≠ 0 := by
      have hvec : x - (a * b⁻¹) • ((m : 𝕜) • x) = (-a * b⁻¹ * (m : 𝕜) + 1) • x := by
        rw [smul_smul, add_smul, one_smul, neg_mul, neg_mul, neg_smul]
        abel
      rw [hvec]
      exact smul_ne_zero hxm2 hx0
    have hm_m_add : ((m + 1 : ℕ) : 𝕜) • x + (a * b⁻¹) • ((m : 𝕜) • x) ≠ 0 := by
      rw [smul_smul, ← add_smul]
      refine smul_ne_zero ?_ hx0
      push_cast
      have hlin : (m : 𝕜) + 1 + a * b⁻¹ * (m : 𝕜) = (1 + a * b⁻¹) * (m : 𝕜) + 1 := by ring
      rw [hlin]
      exact hmm1
    have hm_m_sub : ((m + 1 : ℕ) : 𝕜) • x - (a * b⁻¹) • ((m : 𝕜) • x) ≠ 0 := by
      rw [smul_smul, ← sub_smul]
      refine smul_ne_zero ?_ hx0
      push_cast
      have hlin : (m : 𝕜) + 1 - a * b⁻¹ * (m : 𝕜) = (1 - a * b⁻¹) * (m : 𝕜) + 1 := by ring
      rw [hlin]
      exact hmm2
    have h1 := h_sum_a_ok x hx hx0 ((m : 𝕜) • x) (hE.smul_mem _ hx) (smul_ne_zero hm_ne hx0)
      (fun _ ↦ hx_m_add) (fun _ ↦ hx_m_sub)
    have hvec1 : x + (m : 𝕜) • x = ((m + 1 : ℕ) : 𝕜) • x := by
      push_cast
      rw [add_smul, one_smul]
      abel
    rw [hvec1, h_mul_nat x hx hx0 (m + 1) (by omega)] at h1
    have h2 := h_sum_a_ok (((m + 1 : ℕ) : 𝕜) • x) (hE.smul_mem _ hx) (smul_ne_zero hm1_ne hx0)
      ((m : 𝕜) • x) (hE.smul_mem _ hx) (smul_ne_zero hm_ne hx0)
      (fun _ ↦ hm_m_add) (fun _ ↦ hm_m_sub)
    have hvec2 : ((m + 1 : ℕ) : 𝕜) • x + (m : 𝕜) • x = ((2 * m + 1 : ℕ) : 𝕜) • x := by
      push_cast
      rw [add_smul, add_smul, two_mul, add_smul]
      abel
    rw [hvec2, h_mul_nat x hx hx0 (2 * m + 1) (by omega)] at h2
    have hm_eq : (A : 𝕜') • g (((m + 1 : ℕ) : 𝕜) • x) =
        (A : 𝕜') • g ((m : 𝕜) • x) + g (a • x) := by
      rw [← hm_step]
      abel
    have h_m_val : (A : 𝕜') • g ((m : 𝕜) • x) =
        (m + 1) • g (a • x) - (A : 𝕜') • g x - c₀ := by
      rw [h1]
      abel
    rw [hm_eq, h_m_val] at h2
    have h_diff_2 : ((2 : ℝ) : 𝕜') • g (a • x) =
        ((2 : ℝ) : 𝕜') • ((A : 𝕜') • g x) + c₀ := by
      have hvec : (2 * m + 1) • g (a • x) + (2 : ℕ) • g (a • x) =
          (m + 1) • g (a • x) + g (a • x) + (m + 1) • g (a • x) := by
        simp only [add_nsmul, two_mul, one_nsmul]
        abel
      have h_eq : (2 * m + 1) • g (a • x) + (2 : ℕ) • g (a • x) -
          (2 : ℕ) • ((A : 𝕜') • g x) - c₀ = (2 * m + 1) • g (a • x) := by
        rw [hvec, two_nsmul, h2]
        abel
      have h0 : (2 : ℕ) • g (a • x) - (2 : ℕ) • ((A : 𝕜') • g x) - c₀ = 0 := by
        have hsub := congr_arg (fun z : Y ↦ z - (2 * m + 1) • g (a • x)) h_eq
        simp only [sub_self] at hsub
        rw [← hsub]
        abel
      have h0' : (2 : 𝕜') • g (a • x) - (2 : 𝕜') • ((A : 𝕜') • g x) - c₀ = 0 := by
        have hc : ((2 : ℕ) : 𝕜') = (2 : 𝕜') := by norm_num
        simpa only [← Nat.cast_smul_eq_nsmul 𝕜' 2, hc] using h0
      rw [RCLike.ofReal_ofNat]
      have hsub := congr_arg (fun z : Y ↦ z + (2 : 𝕜') • ((A : 𝕜') • g x) + c₀) h0'
      abel_nf at hsub ⊢
      exact hsub
    have hhalf := congr_arg (fun z : Y ↦ ((1 / 2 : ℝ) : 𝕜') • z) h_diff_2
    rw [smul_add, smul_smul, smul_smul, ← RCLike.ofReal_mul] at hhalf
    have hhalf2 : ((1 / 2 : ℝ) * (2 : ℝ) : ℝ) = 1 := by norm_num
    rw [hhalf2, RCLike.ofReal_one, one_smul, one_smul] at hhalf
    exact hhalf
  have hg_add_ok : ∀ z ∈ E, z ≠ 0 → ∀ w ∈ E, w ≠ 0 →
      (a ≠ b → z + (a * b⁻¹) • w ≠ 0) → (a ≠ -b → z - (a * b⁻¹) • w ≠ 0) →
      g (z + w) = g z + g w := by
    intro z hz hz0 w hw hw0 hadd hsub
    have haz : a⁻¹ • z ∈ E := hE.smul_mem a⁻¹ hz
    have haz0 : a⁻¹ • z ≠ 0 := smul_ne_zero (inv_ne_zero ha) hz0
    have haw : a⁻¹ • w ∈ E := hE.smul_mem a⁻¹ hw
    have haw0 : a⁻¹ • w ≠ 0 := smul_ne_zero (inv_ne_zero ha) hw0
    have h1 := h_shift_a (a⁻¹ • z) haz haz0
    have h2 := h_shift_a (a⁻¹ • w) haw haw0
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul] at h1 h2
    have hadd' : a ≠ b → a⁻¹ • z + (a * b⁻¹) • (a⁻¹ • w) ≠ 0 := by
      intro hab h0
      apply hadd hab
      have h0' : a • (a⁻¹ • z + (a * b⁻¹) • (a⁻¹ • w)) = 0 := by rw [h0, smul_zero]
      have hac : a • ((a * b⁻¹) • (a⁻¹ • w)) = (a * b⁻¹) • w := by
        rw [smul_smul, smul_smul]
        congr 1
        calc
          a * (a * b⁻¹) * a⁻¹ = (a * a⁻¹) * (a * b⁻¹) := by ring
          _ = 1 * (a * b⁻¹) := by rw [mul_inv_cancel₀ ha]
          _ = a * b⁻¹ := one_mul _
      rw [smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul, hac] at h0'
      exact h0'
    have hsub' : a ≠ -b → a⁻¹ • z - (a * b⁻¹) • (a⁻¹ • w) ≠ 0 := by
      intro hab h0
      apply hsub hab
      have h0' : a • (a⁻¹ • z - (a * b⁻¹) • (a⁻¹ • w)) = 0 := by rw [h0, smul_zero]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ha, one_smul] at h0'
      have hvec : a • ((a * b⁻¹) • (a⁻¹ • w)) = (a * b⁻¹) • w := by
        rw [smul_smul, smul_smul]
        congr 1
        calc
          a * (a * b⁻¹) * a⁻¹ = (a * a⁻¹) * (a * b⁻¹) := by ring
          _ = 1 * (a * b⁻¹) := by rw [mul_inv_cancel₀ ha]
          _ = a * b⁻¹ := one_mul _
      rw [hvec] at h0'
      exact h0'
    have hsum := h_sum_a_ok (a⁻¹ • z) haz haz0 (a⁻¹ • w) haw haw0 hadd' hsub'
    have hvec : a • (a⁻¹ • z + a⁻¹ • w) = z + w := by
      rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, one_smul]
    rw [hvec] at hsum
    have h1' : (A : 𝕜') • g (a⁻¹ • z) = g z - ((1 / 2 : ℝ) : 𝕜') • c₀ := eq_sub_of_add_eq h1.symm
    have h2' : (A : 𝕜') • g (a⁻¹ • w) = g w - ((1 / 2 : ℝ) : 𝕜') • c₀ := eq_sub_of_add_eq h2.symm
    rw [hsum, h1', h2']
    have hhalf_c : ((1 / 2 : ℝ) : 𝕜') • c₀ + ((1 / 2 : ℝ) : 𝕜') • c₀ = c₀ := by
      rw [← add_smul, ← RCLike.ofReal_add]
      norm_num
    calc
      g z - ((1 / 2 : ℝ) : 𝕜') • c₀ + (g w - ((1 / 2 : ℝ) : 𝕜') • c₀) + c₀
        = g z + g w - (((1 / 2 : ℝ) : 𝕜') • c₀ + ((1 / 2 : ℝ) : 𝕜') • c₀) + c₀ := by abel
      _ = g z + g w - c₀ + c₀ := by rw [hhalf_c]
      _ = g z + g w := sub_add_cancel _ _
  have hg_neg : ∀ t ∈ E, t ≠ 0 → g (-t) = -g t := by
    intro t ht ht0
    have hev1 := eventually_add_mul_nat_ne_zero (1 : 𝕜) (a * b⁻¹ : 𝕜) (Or.inl one_ne_zero)
    have hev2 := eventually_add_mul_nat_ne_zero (1 : 𝕜) (-a * b⁻¹ : 𝕜) (Or.inl one_ne_zero)
    have hev3 := eventually_add_mul_nat_ne_zero (1 : 𝕜) (-(a * b⁻¹) + 1 : 𝕜) (Or.inl one_ne_zero)
    have hev4 := eventually_add_mul_nat_ne_zero (1 : 𝕜) (a * b⁻¹ + 1 : 𝕜) (Or.inl one_ne_zero)
    obtain ⟨m, hm1, hm_a1, hm_s1, hm_a2, hm_s2⟩ :=
      ((eventually_ge_atTop 1).and (hev1.and (hev2.and (hev3.and hev4)))).exists
    have hm_ne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : ((m + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hp1 : g (((m + 1 : ℕ) : 𝕜) • t) = g ((m : 𝕜) • t) + g t := by
      have hvec : ((m + 1 : ℕ) : 𝕜) • t = (m : 𝕜) • t + t := by
        push_cast; rw [add_smul, one_smul]
      rw [hvec]
      refine hg_add_ok ((m : 𝕜) • t) (hE.smul_mem _ ht) (smul_ne_zero hm_ne ht0) t ht ht0
        (fun _ ↦ ?_) (fun _ ↦ ?_)
      · have hsum : (m : 𝕜) • t + (a * b⁻¹) • t = ((1 : 𝕜) * (m : 𝕜) + a * b⁻¹) • t := by
          rw [one_mul, add_smul]
        rw [hsum]
        exact smul_ne_zero hm_a1 ht0
      · have hsub : (m : 𝕜) • t - (a * b⁻¹) • t = ((1 : 𝕜) * (m : 𝕜) + -a * b⁻¹) • t := by
          rw [one_mul, add_smul, neg_mul, neg_smul, ← sub_eq_add_neg]
        rw [hsub]
        exact smul_ne_zero hm_s1 ht0
    have hp2 : g ((m : 𝕜) • t) = g (((m + 1 : ℕ) : 𝕜) • t) + g (-t) := by
      have hvec : (m : 𝕜) • t = ((m + 1 : ℕ) : 𝕜) • t + (-t) := by
        push_cast; rw [add_smul, one_smul]; abel
      rw [hvec]
      refine hg_add_ok (((m + 1 : ℕ) : 𝕜) • t) (hE.smul_mem _ ht) (smul_ne_zero hm1_ne ht0)
        (-t) (hE.neg_mem ht) (neg_ne_zero.mpr ht0) (fun _ ↦ ?_) (fun _ ↦ ?_)
      · have hsum : ((m + 1 : ℕ) : 𝕜) • t + (a * b⁻¹) • (-t) =
            ((1 : 𝕜) * (m : 𝕜) + (-(a * b⁻¹) + 1)) • t := by
          push_cast
          rw [smul_neg, one_mul, add_smul, add_smul, add_smul, neg_smul, one_smul]
          abel
        rw [hsum]
        exact smul_ne_zero hm_a2 ht0
      · have hsub : ((m + 1 : ℕ) : 𝕜) • t - (a * b⁻¹) • (-t) =
            ((1 : 𝕜) * (m : 𝕜) + (a * b⁻¹ + 1)) • t := by
          push_cast
          rw [smul_neg, one_mul, sub_neg_eq_add, add_smul, add_smul, add_smul, one_smul]
          abel
        rw [hsub]
        exact smul_ne_zero hm_s2 ht0
    have hsum := congr_arg₂ (· + ·) hp1 hp2
    have h0 : g t + g (-t) = 0 := by
      have hsub := congr_arg (fun z : Y ↦ z - (g (((m + 1 : ℕ) : 𝕜) • t) + g ((m : 𝕜) • t))) hsum
      abel_nf at hsub ⊢
      exact hsub.symm
    exact eq_neg_of_add_eq_zero_right h0
  have hg_add_nz : ∀ z ∈ E, z ≠ 0 → ∀ w ∈ E, w ≠ 0 → g (z + w) = g z + g w := by
    intro z hz hz0 w hw hw0
    have haw0_ne : (a * b⁻¹) • w₀ ≠ 0 := smul_ne_zero (mul_ne_zero ha (inv_ne_zero hb)) hw₀_ne
    have h1 := eventually_add_nat_smul_ne_zero 𝕜 z w₀ hw₀_ne
    have h2 := eventually_add_nat_smul_ne_zero 𝕜 (-w) w₀ hw₀_ne
    have h3 := eventually_add_nat_smul_ne_zero 𝕜 z ((a * b⁻¹) • w₀) haw0_ne
    have h4 := eventually_add_nat_smul_ne_zero 𝕜 z (-((a * b⁻¹) • w₀)) (neg_ne_zero.mpr haw0_ne)
    have h5 := eventually_add_nat_smul_ne_zero 𝕜 w (-((a * b⁻¹) • w₀)) (neg_ne_zero.mpr haw0_ne)
    have h6 := eventually_add_nat_smul_ne_zero 𝕜 w ((a * b⁻¹) • w₀) haw0_ne
    have h7 : ∀ᶠ k : ℕ in atTop,
        a ≠ b → z + (a * b⁻¹) • w + (k : 𝕜) • (w₀ - (a * b⁻¹) • w₀) ≠ 0 := by
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ h ↦ absurd hab h
      · have hne : w₀ - (a * b⁻¹) • w₀ ≠ 0 := by
          have hvec : w₀ - (a * b⁻¹) • w₀ = (1 - a * b⁻¹) • w₀ := by
            rw [sub_smul, one_smul]
          rw [hvec]
          refine smul_ne_zero ?_ hw₀_ne
          intro h0
          apply hab
          have h1' : a * b⁻¹ = 1 := (sub_eq_zero.mp h0).symm
          calc
            a = a * b⁻¹ * b := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
            _ = 1 * b := by rw [h1']
            _ = b := one_mul b
        exact (eventually_add_nat_smul_ne_zero 𝕜 (z + (a * b⁻¹) • w) (w₀ - (a * b⁻¹) • w₀) hne).mono
          fun _ hk _ ↦ hk
    have h8 : ∀ᶠ k : ℕ in atTop,
        a ≠ -b → z - (a * b⁻¹) • w + (k : 𝕜) • (w₀ + (a * b⁻¹) • w₀) ≠ 0 := by
      by_cases hab : a = -b
      · exact Eventually.of_forall fun _ h ↦ absurd hab h
      · have hne : w₀ + (a * b⁻¹) • w₀ ≠ 0 := by
          have hvec : w₀ + (a * b⁻¹) • w₀ = (1 + a * b⁻¹) • w₀ := by
            rw [add_smul, one_smul]
          rw [hvec]
          refine smul_ne_zero ?_ hw₀_ne
          intro h0
          apply hab
          have h1' : a * b⁻¹ = -1 := eq_neg_of_add_eq_zero_right h0
          calc
            a = a * b⁻¹ * b := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
            _ = -1 * b := by rw [h1']
            _ = -b := neg_one_mul b
        exact (eventually_add_nat_smul_ne_zero 𝕜 (z - (a * b⁻¹) • w) (w₀ + (a * b⁻¹) • w₀) hne).mono
          fun _ hk _ ↦ hk
    obtain ⟨k, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk_pos⟩ :=
      (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and
        (eventually_ge_atTop 1))))))))).exists
    set t : X := (k : 𝕜) • w₀
    have ht : t ∈ E := hE.smul_mem _ hw₀
    have ht0 : t ≠ 0 := smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hw₀_ne
    have hzt0 : z + t ≠ 0 := by simpa only [t] using hk1
    have hwt0 : w - t ≠ 0 := by
      intro h0
      apply hk2
      have hneg : -(w - t) = -w + t := by abel
      rw [h0, neg_zero] at hneg
      exact hneg.symm
    have hs1 : g (z + t) = g z + g t := by
      refine hg_add_ok z hz hz0 t ht ht0 (fun _ ↦ ?_) (fun _ ↦ ?_)
      · have heq : z + (a * b⁻¹) • t = z + (k : 𝕜) • ((a * b⁻¹) • w₀) := by
          dsimp only [t]
          rw [smul_smul, smul_smul, mul_comm]
        rw [heq]
        exact hk3
      · have heq : z - (a * b⁻¹) • t = z + (k : 𝕜) • (-((a * b⁻¹) • w₀)) := by
          dsimp only [t]
          rw [smul_neg, smul_smul, smul_smul, mul_comm, ← sub_eq_add_neg]
        rw [heq]
        exact hk4
    have hs2 : g (w - t) = g w + g (-t) := by
      rw [sub_eq_add_neg]
      refine hg_add_ok w hw hw0 (-t) (hE.neg_mem ht) (neg_ne_zero.mpr ht0)
        (fun _ ↦ ?_) (fun _ ↦ ?_)
      · have heq : w + (a * b⁻¹) • (-t) = w + (k : 𝕜) • (-((a * b⁻¹) • w₀)) := by
          dsimp only [t]
          rw [smul_neg, smul_neg, smul_smul, smul_smul, mul_comm]
        rw [heq]
        exact hk5
      · have heq : w - (a * b⁻¹) • (-t) = w + (k : 𝕜) • ((a * b⁻¹) • w₀) := by
          dsimp only [t]
          rw [smul_neg, sub_neg_eq_add, smul_smul, smul_smul, mul_comm]
        rw [heq]
        exact hk6
    have hs3 : g ((z + t) + (w - t)) = g (z + t) + g (w - t) := by
      refine hg_add_ok (z + t) (hE.add_mem hz ht) hzt0 (w - t) (hE.sub_mem hw ht) hwt0
        (fun hab ↦ ?_) (fun hab ↦ ?_)
      · have hvec : (z + t) + (a * b⁻¹) • (w - t) =
            z + (a * b⁻¹) • w + (k : 𝕜) • (w₀ - (a * b⁻¹) • w₀) := by
          dsimp only [t]
          rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_comm (a * b⁻¹) (k : 𝕜)]
          abel
        rw [hvec]
        exact hk7 hab
      · have hvec : (z + t) - (a * b⁻¹) • (w - t) =
            z - (a * b⁻¹) • w + (k : 𝕜) • (w₀ + (a * b⁻¹) • w₀) := by
          dsimp only [t]
          rw [smul_sub, smul_add, smul_smul, smul_smul, mul_comm (a * b⁻¹) (k : 𝕜)]
          abel
        rw [hvec]
        exact hk8 hab
    have hvec_zw : (z + t) + (w - t) = z + w := by abel
    rw [hvec_zw, hs1, hs2, hg_neg t ht ht0] at hs3
    rw [hs3]
    abel
  have hg_add : ∀ z ∈ E, ∀ w ∈ E, g (z + w) = g z + g w := by
    intro z hz w hw
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [hg0]
    · rcases eq_or_ne w 0 with rfl | hw0
      · simp [hg0]
      · exact hg_add_nz z hz hz0 w hw hw0
  have hg_a : ∀ x ∈ E, g (a • x) = (A : 𝕜') • g x := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [hg0]
    · have h2x : (2 : 𝕜) • x ∈ E := hE.smul_mem 2 hx
      have h2x0 : (2 : 𝕜) • x ≠ 0 := smul_ne_zero two_ne_zero hx0
      have hdouble_x : g ((2 : 𝕜) • x) = g x + g x := by
        have e11 : x + x = (2 : 𝕜) • x := by module
        rw [← e11]
        exact hg_add x hx x hx
      have hdouble_ax : g (a • ((2 : 𝕜) • x)) = g (a • x) + g (a • x) := by
        have hvec : a • ((2 : 𝕜) • x) = a • x + a • x := by module
        rw [hvec]
        exact hg_add (a • x) (hE.smul_mem a hx) (a • x) (hE.smul_mem a hx)
      have hs1 := h_shift_a x hx hx0
      have hs2 := h_shift_a ((2 : 𝕜) • x) h2x h2x0
      rw [hdouble_x, smul_add] at hs2
      have hc0 : ((1 / 2 : ℝ) : 𝕜') • c₀ = 0 := by
        have hcmp : ((A : 𝕜') • g x + ((1 / 2 : ℝ) : 𝕜') • c₀) +
            ((A : 𝕜') • g x + ((1 / 2 : ℝ) : 𝕜') • c₀) =
            (A : 𝕜') • g x + (A : 𝕜') • g x + ((1 / 2 : ℝ) : 𝕜') • c₀ := by
          rw [← hs1, ← hdouble_ax, hs2]
        have hsub := congr_arg (fun z : Y ↦ z - ((A : 𝕜') • g x + (A : 𝕜') • g x +
          ((1 / 2 : ℝ) : 𝕜') • c₀)) hcmp
        simp only [sub_self] at hsub
        abel_nf at hsub
        exact hsub
      rw [hs1, hc0, add_zero]
  have hg_b : ∀ y ∈ E, g (b • y) = (B : 𝕜') • g y := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [hg0]
    · have hby : b • y ∈ E := hE.smul_mem b hy
      have hby0 : b • y ≠ 0 := smul_ne_zero hb hy0
      have hneg_by : g (-(b • y)) = -g (b • y) := hg_neg (b • y) hby hby0
      have hu_mem : (-b * a⁻¹) • y ∈ E := hE.smul_mem (-b * a⁻¹) hy
      have hu0 : (-b * a⁻¹) • y ≠ 0 :=
        smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) (inv_ne_zero ha)) hy0
      have h_add : a ≠ b → (-b * a⁻¹) • y + y ≠ 0 := by
        intro hab
        rw [← one_smul 𝕜 y, smul_smul, mul_one, ← add_smul]
        refine smul_ne_zero ?_ hy0
        intro h0
        apply hab
        have h1 : -b * a⁻¹ = -1 := eq_neg_of_add_eq_zero_left h0
        calc
          a = 1 * a := (one_mul a).symm
          _ = -(-1) * a := by ring
          _ = -(-b * a⁻¹) * a := by rw [← h1]
          _ = b * (a⁻¹ * a) := by ring
          _ = b * 1 := by rw [inv_mul_cancel₀ ha]
          _ = b := mul_one b
      have h_sub : a ≠ -b → (-b * a⁻¹) • y - y ≠ 0 := by
        intro hab
        rw [← one_smul 𝕜 y, smul_smul, mul_one, ← sub_smul]
        refine smul_ne_zero ?_ hy0
        intro h0
        apply hab
        have h1 : -b * a⁻¹ = 1 := sub_eq_zero.mp h0
        calc
          a = 1 * a := (one_mul a).symm
          _ = (-b * a⁻¹) * a := by rw [← h1]
          _ = -b * (a⁻¹ * a) := by ring
          _ = -b * 1 := by rw [inv_mul_cancel₀ ha]
          _ = -b := mul_one (-b)
      have h0_eq := hg_nz_ok ((-b * a⁻¹) • y) hu_mem hu0 y hy hy0 h_add h_sub
      have harg0 : a • ((-b * a⁻¹) • y) + b • y = 0 := by
        rw [smul_smul]
        have hc : a * (-b * a⁻¹) = -b := by
          calc
            a * (-b * a⁻¹) = -b * (a * a⁻¹) := by ring
            _ = -b * 1 := by rw [mul_inv_cancel₀ ha]
            _ = -b := by ring
        rw [hc, neg_smul, neg_add_cancel]
      have ha_u : a • ((-b * a⁻¹) • y) = -(b • y) := by
        rw [smul_smul]
        have hc : a * (-b * a⁻¹) = -b := by
          calc
            a * (-b * a⁻¹) = -b * (a * a⁻¹) := by ring
            _ = -b * 1 := by rw [mul_inv_cancel₀ ha]
            _ = -b := by ring
        rw [hc, neg_smul]
      have hA_term : (A : 𝕜') • g ((-b * a⁻¹) • y) = -g (b • y) := by
        rw [← hg_a _ hu_mem, ha_u, hneg_by]
      rw [harg0, hg0, hA_term] at h0_eq
      exact eq_of_neg_add_eq_zero h0_eq.symm
  intro x hx y hy
  rw [hiff, hg_add (a • x) (hE.smul_mem a hx) (b • y) (hE.smul_mem b hy), hg_a x hx, hg_b y hy]

end GeneralLinearExtend

end Papers.arxiv_2410_09082
