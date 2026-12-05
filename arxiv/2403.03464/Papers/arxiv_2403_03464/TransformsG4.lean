module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v1),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03464.Defs

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.Summation
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Papers.arxiv_2403_03464.AuxiliarySeries
import Papers.arxiv_2403_03464.AuxiliarySeriesT
import Papers.arxiv_2403_03464.QSeriesPrereqs
import Papers.arxiv_2403_03464.SearsHall

/-!
# Section 5 Theorem VOA-1 and Appendix C Theorem G4-2

This module formalizes Theorem `\ref{th:VOA-1}` (`\eqref{eq:VOA-1-3}` and `\eqref{eq:VOA-1-3-T-1}`)
from Section 5 and its four product-form specializations in Appendix C Theorem `\ref{th:G4-2}`
(`\eqref{eq:G4-2-sp1}`--`\eqref{eq:G4-2-sp4}`) of Bouwknegt, Chern, and Han,
*"q-Identities for parafermion theories"* (`arXiv:2403.03464v1`), over $\mathbb{C}$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_03464.transform_VOA_1_untwisted`,
  `Papers.arxiv_2403_03464.transform_VOA_1_twisted`: Theorem `\ref{th:VOA-1}`
  (`\eqref{eq:VOA-1-3}`, `\eqref{eq:VOA-1-3-T-1}`), transforming the untwisted and twisted
  sextuple $\mathbf{G}_4$ summations via the confluent Sears--Hall ${}_3\phi_2$ limit.
* `Papers.arxiv_2403_03464.transform_G4_2_sp1`, `Papers.arxiv_2403_03464.transform_G4_2_sp2`,
  `Papers.arxiv_2403_03464.transform_G4_2_sp3`, `Papers.arxiv_2403_03464.transform_G4_2_sp4`:
  Appendix C Theorem `\ref{th:G4-2}` (`\eqref{eq:G4-2-sp1}`--`\eqref{eq:G4-2-sp4}`).

## Source correspondence

* Section 5, Theorem `\ref{th:VOA-1}` (`\eqref{eq:VOA-1-3}`, `\eqref{eq:VOA-1-3-T-1}`):
  `transform_VOA_1_untwisted`, `transform_VOA_1_twisted`.
* Appendix C, Theorem `\ref{th:G4-2}` (`\eqref{eq:G4-2-sp1}`--`\eqref{eq:G4-2-sp4}`):
  `transform_G4_2_sp1`, `transform_G4_2_sp2`, `transform_G4_2_sp3`, `transform_G4_2_sp4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03464

/-! ### Private analytic, summability, and $q$-Pochhammer helpers -/

section Helpers

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma mul_pow_ne_one_of_qPochhammerInf_ne_zero {a q : ℂ} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) (k : ℕ) : a * q ^ k ≠ 1 := by
  intro h
  have h0 : TauCeti.qPochhammer a q (k + 1) = 0 := by
    rw [TauCeti.qPochhammer_succ, h, sub_self, mul_zero]
  exact ha (by rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a (k + 1), h0, zero_mul])

private lemma mul_pow_ne_one_of_norm_lt_one {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (k : ℕ) :
    a * q ^ k ≠ 1 := by
  intro h
  have hlt : ‖a * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha
  rw [h, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma qPochhammerInf_mul_pow_eq_div {a q : ℂ} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammerInf (a * q ^ m) q =
      TauCeti.qPochhammerInf a q / TauCeti.qPochhammer a q m := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a m
  have hm : TauCeti.qPochhammer a q m ≠ 0 := left_ne_zero_of_mul (hfac ▸ ha)
  exact eq_div_of_mul_eq hm (by rw [mul_comm, ← hfac])

private lemma norm_inv_qPochhammer_sq_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)⁻¹‖ ≤ C := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  refine ⟨(1 + ‖q ^ 2‖) * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) /
      ‖TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)‖, by positivity, fun n ↦ ?_⟩
  have hdiv : (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)⁻¹ =
      TauCeti.qPochhammerInf (q ^ 2 * (q ^ 2) ^ n) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    rw [qPochhammerInf_mul_pow_eq_div hq2 hne n, div_div_cancel_left₀ hne]
  rw [hdiv, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hle : ‖q ^ 2 * (q ^ 2) ^ n‖ ≤ ‖q ^ 2‖ := by
    rw [norm_mul, norm_pow (q ^ 2) n]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq2.le)
  have h1 : ‖1 - q ^ 2 * (q ^ 2) ^ n‖ ≤ 1 + ‖q ^ 2‖ :=
    (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
  have h2 : ‖q ^ 2‖ * ‖q ^ 2 * (q ^ 2) ^ n‖ / (1 - ‖q ^ 2‖) ≤ ‖q ^ 2‖ / (1 - ‖q ^ 2‖) :=
    div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hq2.le).trans hle) (sub_pos.mpr hq2).le
  exact (TauCeti.norm_qPochhammerInf_le hq2 _).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

private lemma summable_geom_sq {q : ℂ} (hq : ‖q‖ < 1) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ R ^ n * ‖q‖ ^ (n ^ 2) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ R * ‖q‖ ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul R
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 / 2) (by norm_num))
  refine Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (by positivity), sq, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hN n hn).le n

private def fin6Equiv : (Fin 6 → ℕ) ≃ (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ where
  toFun N := ((N 0, N 1, N 2, N 3, N 4), N 5)
  invFun p := ![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2, p.2]
  left_inv N := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma summable_fin6_prod {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg : Summable g) :
    Summable fun N : Fin 6 → ℕ ↦ ∏ i : Fin 6, g (N i) := by
  rw [← fin6Equiv.symm.summable_iff]
  have h2 : Summable fun p : ℕ × ℕ ↦ g p.1 * g p.2 := hg.mul_of_nonneg hg hg_nn hg_nn
  have h3 : Summable fun p : ℕ × ℕ × ℕ ↦ g p.1 * (g p.2.1 * g p.2.2) :=
    hg.mul_of_nonneg h2 hg_nn fun p ↦ mul_nonneg (hg_nn p.1) (hg_nn p.2)
  have h4 : Summable fun p : ℕ × ℕ × ℕ × ℕ ↦ g p.1 * (g p.2.1 * (g p.2.2.1 * g p.2.2.2)) :=
    hg.mul_of_nonneg h3 hg_nn fun p ↦ mul_nonneg (hg_nn _) (mul_nonneg (hg_nn _) (hg_nn _))
  have h5 : Summable fun p : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      g p.1 * (g p.2.1 * (g p.2.2.1 * (g p.2.2.2.1 * g p.2.2.2.2))) :=
    hg.mul_of_nonneg h4 hg_nn fun p ↦
      mul_nonneg (hg_nn _) (mul_nonneg (hg_nn _) (mul_nonneg (hg_nn _) (hg_nn _)))
  have h6 := h5.mul_of_nonneg hg
    (fun p ↦ mul_nonneg (hg_nn _) (mul_nonneg (hg_nn _)
      (mul_nonneg (hg_nn _) (mul_nonneg (hg_nn _) (hg_nn _))))) hg_nn
  exact h6.congr fun p ↦ by
    change _ = ∏ i : Fin 6, g (![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2, p.2] i)
    rw [Fin.prod_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma summable_prod_tsum {α β : Type*} {f : α × β → ℂ} (hf : Summable f) :
    Summable fun a : α ↦ ∑' b : β, f (a, b) :=
  ((Equiv.sigmaEquivProd α β).summable_iff.mpr hf).sigma

private lemma tsum_fiber_eq_finset {α β : Type*} (f : α → ℂ) (φ : α → β)
    (S : β → Finset α) (hS : ∀ a b, a ∈ S b ↔ φ a = b) (b : β) :
    (∑' y : {a : α // φ a = b}, f y.1) = ∑ a ∈ S b, f a := by
  let e : {a : α // φ a = b} ≃ {a : α // a ∈ S b} :=
    Equiv.subtypeEquivRight fun a ↦ (hS a b).symm
  rw [← e.symm.tsum_eq (fun y ↦ f y.1), tsum_fintype, ← Finset.sum_coe_sort (S b) f]; rfl

private lemma tsum_eq_tsum_finset_fiber {α β : Type*} {f : α → ℂ} (hf : Summable f)
    (φ : α → β) (S : β → Finset α) (hS : ∀ a b, a ∈ S b ↔ φ a = b) :
    (∑' a : α, f a) = ∑' b : β, ∑ a ∈ S b, f a := by
  have hσ : Summable fun s : Σ b : β, {a : α // φ a = b} ↦ f s.2.1 :=
    (Equiv.sigmaFiberEquiv φ).summable_iff.mpr hf
  rw [← (Equiv.sigmaFiberEquiv φ).tsum_eq f]
  change (∑' s : Σ b : β, {a : α // φ a = b}, f s.2.1) = _
  rw [hσ.tsum_sigma' hσ.sigma_factor]
  exact tsum_congr fun b ↦ tsum_fiber_eq_finset f φ S hS b

private lemma summable_finset_fiber {α β : Type*} {f : α → ℂ} (hf : Summable f)
    (φ : α → β) (S : β → Finset α) (hS : ∀ a b, a ∈ S b ↔ φ a = b) :
    Summable fun b : β ↦ ∑ a ∈ S b, f a :=
  ((Equiv.sigmaFiberEquiv φ).summable_iff.mpr hf).sigma.congr fun b ↦
    tsum_fiber_eq_finset f φ S hS b

private def natEvenOddEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun m ↦ 2 * m) (fun m ↦ 2 * m + 1)
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv := by
    rintro (m | m) <;> dsimp <;> split_ifs <;> first | omega | (congr 1; omega)
  right_inv n := by dsimp; split_ifs <;> dsimp <;> omega

private lemma tsum_nat_even_odd {f : ℕ → ℂ} (hf : Summable f) :
    (∑' M : ℕ, f M) = (∑' M : ℕ, f (2 * M)) + (∑' M : ℕ, f (2 * M + 1)) := by
  have hsum : Summable (f ∘ natEvenOddEquiv) := natEvenOddEquiv.summable_iff.mpr hf
  rw [← natEvenOddEquiv.tsum_eq f]
  exact (HasSum.sum (f := fun c ↦ f (natEvenOddEquiv c))
    (hsum.comp_injective Sum.inl_injective).hasSum
    (hsum.comp_injective Sum.inr_injective).hasSum).tsum_eq

private lemma add_le_quadFormG4 (N₀ N₁ N₂ N₃ N₄ N₅ : ℕ) :
    N₀ + N₁ + N₅ ≤ quadFormG4 N₀ N₁ N₂ N₃ N₄ N₅ := by
  rw [quadFormG4_def]
  have := Nat.le_self_pow two_ne_zero N₀
  have := Nat.le_self_pow two_ne_zero N₁
  have := Nat.le_self_pow two_ne_zero N₅
  omega

private lemma sum_sq_le_quadFormG4 (N : Fin 6 → ℕ) :
    (∑ i : Fin 6, (N i) ^ 2) ≤ quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) := by
  rw [Fin.sum_univ_six, quadFormG4_def]; omega

private lemma norm_voa1_term_le {q ε z₁ z₂ : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {C R₁ : ℝ} (hC : ∀ n : ℕ, ‖(TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)⁻¹‖ ≤ C)
    (hz₁ : ‖z₁‖ ≤ R₁) (N : Fin 6 → ℕ) :
    ‖ε ^ (N 0 + N 1 + N 5) * z₁ ^ (N 0 + N 2 + N 3 + N 5) * z₂ ^ (N 1 + N 2 + N 4 + N 5) *
        q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
        (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))‖ ≤
      C ^ 6 * ∏ i : Fin 6,
        ((max 1 ‖ε‖ * max 1 R₁ * max 1 ‖z₂‖ * ‖q‖⁻¹) ^ (N i) * ‖q‖ ^ ((N i) ^ 2)) := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hqi1 : 1 ≤ ‖q‖⁻¹ := (one_le_inv₀ hqpos).mpr hq.le
  let Bε : ℝ := max 1 ‖ε‖
  let B₁ : ℝ := max 1 R₁
  let B₂ : ℝ := max 1 ‖z₂‖
  let R : ℝ := Bε * B₁ * B₂ * ‖q‖⁻¹
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hε : ‖ε ^ (N 0 + N 1 + N 5)‖ ≤ Bε ^ (∑ i : Fin 6, N i) := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by rw [Fin.sum_univ_six]; omega))
  have hz1 : ‖z₁ ^ (N 0 + N 2 + N 3 + N 5)‖ ≤ B₁ ^ (∑ i : Fin 6, N i) := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hz₁.trans (le_max_right _ _)) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by rw [Fin.sum_univ_six]; omega))
  have hz2 : ‖z₂ ^ (N 1 + N 2 + N 4 + N 5)‖ ≤ B₂ ^ (∑ i : Fin 6, N i) := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by rw [Fin.sum_univ_six]; omega))
  have hqpow :
      ‖q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5))‖ ≤
        (∏ i : Fin 6, ‖q‖ ^ ((N i) ^ 2)) * (‖q‖⁻¹) ^ (∑ i : Fin 6, N i) := by
    have hle := add_le_quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5)
    have hmul_eq : ‖q‖ ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) =
        ‖q‖ ^ quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) * (‖q‖⁻¹) ^ (N 0 + N 1 + N 5) := by
      have h1 := pow_add ‖q‖ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5))
        (N 0 + N 1 + N 5)
      rw [Nat.sub_add_cancel hle] at h1
      rw [h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hqpos.ne', one_pow, mul_one]
    rw [norm_pow, hmul_eq]
    refine mul_le_mul ?_ (pow_le_pow_right₀ hqi1 (by rw [Fin.sum_univ_six]; omega))
      (by positivity) (by positivity)
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (sum_sq_le_quadFormG4 N)
  have hden : ‖(∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))⁻¹‖ ≤ C ^ 6 := by
    rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
    calc (∏ i : Fin 6, ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)‖⁻¹)
        ≤ ∏ _ : Fin 6, C :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
            rw [← norm_inv]; exact hC (N i)
      _ = C ^ 6 := by simp
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul]
  calc _ ≤ Bε ^ (∑ i : Fin 6, N i) * B₁ ^ (∑ i : Fin 6, N i) * B₂ ^ (∑ i : Fin 6, N i) *
            ((∏ i : Fin 6, ‖q‖ ^ ((N i) ^ 2)) * (‖q‖⁻¹) ^ (∑ i : Fin 6, N i)) * C ^ 6 := by gcongr
    _ = C ^ 6 * (R ^ (∑ i : Fin 6, N i) * ∏ i : Fin 6, ‖q‖ ^ ((N i) ^ 2)) := by
          dsimp [R]; rw [mul_pow, mul_pow, mul_pow]; ring
    _ = C ^ 6 * ∏ i : Fin 6, (R ^ (N i) * ‖q‖ ^ ((N i) ^ 2)) := by
          rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]

end Helpers

/-! ### Theorem `\ref{th:VOA-1}` (`\eqref{eq:VOA-1-3}` and `\eqref{eq:VOA-1-3-T-1}`) -/

section TransformVOA1

private lemma summable_voa1_lhs {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ε z₁ z₂ : ℂ) :
    Summable fun N : Fin 6 → ℕ ↦
      ε ^ (N 0 + N 1 + N 5) * z₁ ^ (N 0 + N 2 + N 3 + N 5) * z₂ ^ (N 1 + N 2 + N 4 + N 5) *
        q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
        (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) := by
  obtain ⟨C, _, hC⟩ := norm_inv_qPochhammer_sq_le hq
  let R : ℝ := max 1 ‖ε‖ * max 1 ‖z₁‖ * max 1 ‖z₂‖ * ‖q‖⁻¹
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  exact Summable.of_norm_bounded
    ((summable_fin6_prod (fun n ↦ by positivity) (summable_geom_sq hq hR_nn)).mul_left (C ^ 6))
    fun N ↦ norm_voa1_term_le hq0 hq hC le_rfl N

private lemma voa1_lhs_eq_even_add_odd {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ε z₁ z₂ : ℂ) :
    (∑' N : Fin 6 → ℕ,
        ε ^ (N 0 + N 1 + N 5) * z₁ ^ (N 0 + N 2 + N 3 + N 5) * z₂ ^ (N 1 + N 2 + N 4 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      (∑' M : ℕ, TauCeti.qPochhammerInf (-ε * z₁ * z₂ * q ^ (2 * M)) (q ^ 2) *
        auxSeriesTCore (2 * M) z₁ z₂ q ε) +
      (∑' M : ℕ, TauCeti.qPochhammerInf (-ε * z₁ * z₂ * q ^ (2 * M + 1)) (q ^ 2) *
        auxSeriesTCore (2 * M + 1) z₁ z₂ q ε) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  let F : (Fin 6 → ℕ) → ℂ := fun N ↦
    ε ^ (N 0 + N 1 + N 5) * z₁ ^ (N 0 + N 2 + N 3 + N 5) * z₂ ^ (N 1 + N 2 + N 4 + N 5) *
      q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
      (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))
  have hsum : Summable fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦ F (fin6Equiv.symm p) :=
    fin6Equiv.symm.summable_iff.mpr (summable_voa1_lhs hq0 hq ε z₁ z₂)
  change (∑' N : Fin 6 → ℕ, F N) = _
  rw [← fin6Equiv.symm.tsum_eq, hsum.tsum_prod' hsum.prod_factor]
  let φ : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun t ↦ t.1 + t.2.1 + 2 * t.2.2.1 + t.2.2.2.1 + t.2.2.2.2
  have hinner : ∀ t : ℕ × ℕ × ℕ × ℕ × ℕ,
      (∑' N₅ : ℕ, F (fin6Equiv.symm (t, N₅))) =
      TauCeti.qPochhammerInf (-ε * z₁ * z₂ * q ^ φ t) (q ^ 2) *
        auxTerm z₁ z₂ q ε t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := fun t ↦ by
    rcases t with ⟨N₀, N₁, N₂, N₃, N₄⟩
    dsimp only [φ]
    have hpull :
        (∑' N₅ : ℕ, F (fin6Equiv.symm ((N₀, N₁, N₂, N₃, N₄), N₅))) =
        auxTerm z₁ z₂ q ε N₀ N₁ N₂ N₃ N₄ *
          ∑' N₅ : ℕ, (-1 : ℂ) ^ N₅ * (-ε * z₁ * z₂ * q ^ (N₀ + N₁ + 2 * N₂ + N₃ + N₄)) ^ N₅ *
            (q ^ 2) ^ Nat.choose N₅ 2 / TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₅ := by
      rw [← tsum_mul_left]
      refine tsum_congr fun N₅ ↦ ?_
      change ε ^ ((![N₀, N₁, N₂, N₃, N₄, N₅] 0) + (![N₀, N₁, N₂, N₃, N₄, N₅] 1) +
            (![N₀, N₁, N₂, N₃, N₄, N₅] 5)) *
          z₁ ^ ((![N₀, N₁, N₂, N₃, N₄, N₅] 0) + (![N₀, N₁, N₂, N₃, N₄, N₅] 2) +
            (![N₀, N₁, N₂, N₃, N₄, N₅] 3) + (![N₀, N₁, N₂, N₃, N₄, N₅] 5)) *
          z₂ ^ ((![N₀, N₁, N₂, N₃, N₄, N₅] 1) + (![N₀, N₁, N₂, N₃, N₄, N₅] 2) +
            (![N₀, N₁, N₂, N₃, N₄, N₅] 4) + (![N₀, N₁, N₂, N₃, N₄, N₅] 5)) *
          q ^ (quadFormG4 (![N₀, N₁, N₂, N₃, N₄, N₅] 0) (![N₀, N₁, N₂, N₃, N₄, N₅] 1)
            (![N₀, N₁, N₂, N₃, N₄, N₅] 2) (![N₀, N₁, N₂, N₃, N₄, N₅] 3)
            (![N₀, N₁, N₂, N₃, N₄, N₅] 4) (![N₀, N₁, N₂, N₃, N₄, N₅] 5) -
            ((![N₀, N₁, N₂, N₃, N₄, N₅] 0) + (![N₀, N₁, N₂, N₃, N₄, N₅] 1) +
              (![N₀, N₁, N₂, N₃, N₄, N₅] 5))) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (![N₀, N₁, N₂, N₃, N₄, N₅] i)) = _
      rw [Fin.prod_univ_six, auxTerm_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hexp : quadFormG4 N₀ N₁ N₂ N₃ N₄ N₅ - (N₀ + N₁ + N₅) =
          auxExponent N₀ N₁ N₂ N₃ N₄ +
            ((N₀ + N₁ + 2 * N₂ + N₃ + N₄) * N₅ + 2 * Nat.choose N₅ 2) := by
        rw [quadFormG4_def, auxExponent_def]
        have h5 := two_mul_choose_two_add N₅
        have hle1 : N₀ + N₁ + N₅ ≤ N₀ ^ 2 + N₁ ^ 2 + N₂ ^ 2 + N₃ ^ 2 + N₄ ^ 2 + N₅ ^ 2 +
            N₀ * N₁ + N₀ * N₂ + N₀ * N₄ + N₀ * N₅ + N₁ * N₂ + N₁ * N₃ + N₁ * N₅ +
            N₂ * N₃ + N₂ * N₄ + 2 * N₂ * N₅ + N₃ * N₄ + N₃ * N₅ + N₄ * N₅ := by
          have := Nat.le_self_pow two_ne_zero N₀
          have := Nat.le_self_pow two_ne_zero N₁
          have := Nat.le_self_pow two_ne_zero N₅; omega
        have hle2 : N₀ + N₁ ≤ N₀ ^ 2 + N₁ ^ 2 + N₂ ^ 2 + N₃ ^ 2 + N₄ ^ 2 +
            N₀ * N₁ + N₀ * N₂ + N₀ * N₄ + N₁ * N₂ + N₁ * N₃ + N₂ * N₃ + N₂ * N₄ + N₃ * N₄ := by
          have := Nat.le_self_pow two_ne_zero N₀
          have := Nat.le_self_pow two_ne_zero N₁; omega
        rw [Nat.sub_sub]; zify [hle1, hle2] at h5 ⊢; nlinarith
      have hneg : (-1 : ℂ) ^ N₅ * (-ε * z₁ * z₂ * q ^ (N₀ + N₁ + 2 * N₂ + N₃ + N₄)) ^ N₅ =
          ε ^ N₅ * z₁ ^ N₅ * z₂ ^ N₅ * q ^ ((N₀ + N₁ + 2 * N₂ + N₃ + N₄) * N₅) := by
        rw [← mul_pow, show (-1 : ℂ) * (-ε * z₁ * z₂ * q ^ (N₀ + N₁ + 2 * N₂ + N₃ + N₄)) =
          ε * z₁ * z₂ * q ^ (N₀ + N₁ + 2 * N₂ + N₃ + N₄) by ring,
          mul_pow, mul_pow, mul_pow, ← pow_mul]
      rw [hexp, pow_add q, pow_add q, pow_mul q 2, pow_add ε, pow_add z₁, pow_add z₂, hneg]; ring
    rw [hpull, ← euler_second_sum hq2 (-ε * z₁ * z₂ * q ^ (N₀ + N₁ + 2 * N₂ + N₃ + N₄))]; ring
  have houter_sum : Summable fun t : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      TauCeti.qPochhammerInf (-ε * z₁ * z₂ * q ^ φ t) (q ^ 2) *
        auxTerm z₁ z₂ q ε t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 :=
    (summable_prod_tsum hsum).congr hinner
  rw [tsum_congr hinner]
  have hS : ∀ (t : ℕ × ℕ × ℕ × ℕ × ℕ) (M : ℕ), t ∈ auxTupleFinset M ↔ φ t = M := fun t M ↦ by
    change t ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1) ×ˢ Finset.range (M / 2 + 1) ×ˢ
        Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
        (fun s ↦ s.1 + s.2.1 + 2 * s.2.2.1 + s.2.2.2.1 + s.2.2.2.2 = M) ↔ φ t = M
    simp only [φ, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, h⟩⟩
  have hM_sum := summable_finset_fiber houter_sum φ auxTupleFinset hS
  rw [tsum_eq_tsum_finset_fiber houter_sum φ auxTupleFinset hS]
  have hfib : ∀ M : ℕ,
      (∑ t ∈ auxTupleFinset M,
        TauCeti.qPochhammerInf (-ε * z₁ * z₂ * q ^ φ t) (q ^ 2) *
          auxTerm z₁ z₂ q ε t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) =
      TauCeti.qPochhammerInf (-ε * z₁ * z₂ * q ^ M) (q ^ 2) *
        auxSeriesTCore M z₁ z₂ q ε := fun M ↦ by
    rw [auxSeriesTCore_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(hS t M).mp ht]
  rw [tsum_congr hfib, tsum_nat_even_odd (hM_sum.congr hfib)]

private lemma confluent_weight_sq (z₁ z₂ q : ℂ) (M : ℕ) :
    (-1 : ℂ) ^ M * (q ^ 2) ^ Nat.choose M 2 * (-z₁ * z₂ * q) ^ M =
      z₁ ^ M * z₂ ^ M * q ^ (M ^ 2) := by
  rw [← pow_mul q 2, ← mul_right_comm ((-1 : ℂ) ^ M), ← mul_pow,
    show (-1 : ℂ) * (-z₁ * z₂ * q) = z₁ * z₂ * q by ring, mul_pow, mul_pow,
    show z₁ ^ M * z₂ ^ M * q ^ M * q ^ (2 * Nat.choose M 2) =
      z₁ ^ M * z₂ ^ M * (q ^ (2 * Nat.choose M 2) * q ^ M) by ring,
    ← pow_add, two_mul_choose_two_add]

private lemma confluent_weight_sq_add (z₁ z₂ q : ℂ) (M : ℕ) :
    (-1 : ℂ) ^ M * (q ^ 2) ^ Nat.choose M 2 * (-z₁ * z₂ * q ^ 2) ^ M =
      z₁ ^ M * z₂ ^ M * q ^ (M * (M + 1)) := by
  rw [← pow_mul q 2, ← mul_right_comm ((-1 : ℂ) ^ M), ← mul_pow,
    show (-1 : ℂ) * (-z₁ * z₂ * q ^ 2) = z₁ * z₂ * q ^ 2 by ring,
    mul_pow, mul_pow, ← pow_mul q 2 M,
    show z₁ ^ M * z₂ ^ M * q ^ (2 * M) * q ^ (2 * Nat.choose M 2) =
      z₁ ^ M * z₂ ^ M * (q ^ (2 * Nat.choose M 2) * q ^ (2 * M)) by ring,
    ← pow_add, show 2 * Nat.choose M 2 + 2 * M = M * (M + 1) by
      have := two_mul_choose_two_add M; nlinarith]

/-- Theorem `\ref{th:VOA-1}`, untwisted case (`\eqref{eq:VOA-1-3}`): transformation of the
untwisted sextuple $\mathbf{G}_4$ summation for $0 < \lVert q \rVert < 1$, $z_1, z_2 \ne 0$,
and $(-z_1 z_2; q)_\infty \ne 0$. -/
theorem transform_VOA_1_untwisted {q z₁ z₂ : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hden : TauCeti.qPochhammerInf (-z₁ * z₂) q ≠ 0) :
    (∑' N : Fin 6 → ℕ,
        z₁ ^ (N 0 + N 2 + N 3 + N 5) * z₂ ^ (N 1 + N 2 + N 4 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      (TauCeti.qPochhammerInf (-z₁ * z₂) q / TauCeti.qPochhammerInf q (q ^ 2)) *
        (∑' M : ℕ, (-1 : ℂ) ^ M * q ^ (M ^ 2) *
          TauCeti.qPochhammer (z₁ ^ 2) (q ^ 2) M * TauCeti.qPochhammer (z₂ ^ 2) (q ^ 2) M /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M * TauCeti.qPochhammer (-z₁ * z₂) q (2 * M))) +
      (TauCeti.qPochhammerInf (-z₁ * z₂) q / TauCeti.qPochhammerInf q (q ^ 2)) *
        (∑' M : ℕ, (-1 : ℂ) ^ M * (z₁ + z₂) * q ^ (M ^ 2 + 2 * M) *
          TauCeti.qPochhammer (z₁ ^ 2) (q ^ 2) M * TauCeti.qPochhammer (z₂ ^ 2) (q ^ 2) M /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
            TauCeti.qPochhammer (-z₁ * z₂) q (2 * M + 1))) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hred := voa1_lhs_eq_even_add_odd hq0 hq 1 z₁ z₂
  simp only [one_pow, one_mul, neg_one_mul, ← auxSeriesT_eq_core] at hred
  rw [hred]
  have hsplit := QCalculus.qPochhammerInf_eq_mul_even_odd (-z₁ * z₂) hq
  have hne_e : TauCeti.qPochhammerInf (-z₁ * z₂) (q ^ 2) ≠ 0 :=
    left_ne_zero_of_mul (hsplit ▸ hden)
  have hne_o : TauCeti.qPochhammerInf (-z₁ * z₂ * q) (q ^ 2) ≠ 0 :=
    right_ne_zero_of_mul (hsplit ▸ hden)
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq2 (-z₁ * z₂)
  have h1zz : 1 - -z₁ * z₂ ≠ 0 := left_ne_zero_of_mul (hshift ▸ hne_e)
  have hne_e2 : TauCeti.qPochhammerInf (-z₁ * z₂ * q ^ 2) (q ^ 2) ≠ 0 :=
    right_ne_zero_of_mul (hshift ▸ hne_e)
  have hne_q3 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq3
  have h1q : 1 - q ≠ 0 := fun h ↦ by
    rw [← sub_eq_zero.mp h, norm_one] at hq; exact lt_irrefl 1 hq
  have hq_shift : TauCeti.qPochhammerInf q (q ^ 2) =
      (1 - q) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) := by
    simpa only [show q * q ^ 2 = q ^ 3 by ring] using TauCeti.qPochhammerInf_eq_mul_shift hq2 q
  congr 1
  · have hstep :
        (∑' M : ℕ, TauCeti.qPochhammerInf (-z₁ * z₂ * q ^ (2 * M)) (q ^ 2) *
          auxSeriesT (2 * M) z₁ z₂ q) =
        TauCeti.qPochhammerInf (-z₁ * z₂) (q ^ 2) *
          ∑' M : ℕ, (-1 : ℂ) ^ M * (q ^ 2) ^ Nat.choose M 2 *
            TauCeti.qPochhammer (-z₁ * z₂⁻¹) (q ^ 2) M *
            TauCeti.qPochhammer (-z₁⁻¹ * z₂) (q ^ 2) M *
            ((-z₁ * z₂) * q / ((-z₁ * z₂⁻¹) * (-z₁⁻¹ * z₂))) ^ M /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
              TauCeti.qPochhammer (-z₁ * z₂) (q ^ 2) M *
              TauCeti.qPochhammer q (q ^ 2) M) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun M ↦ ?_
      rw [auxSeriesT_two_mul_complex M hq0 hq hz₁ hz₂,
        show -z₁ * z₂ * q ^ (2 * M) = (-z₁ * z₂) * (q ^ 2) ^ M by rw [pow_mul],
        qPochhammerInf_mul_pow_eq_div hq2 hne_e M,
        show (-z₁ * z₂) * q / ((-z₁ * z₂⁻¹) * (-z₁⁻¹ * z₂)) = -z₁ * z₂ * q by
          field_simp [hz₁, hz₂]]
      have hwt := confluent_weight_sq z₁ z₂ q M
      rw [show (-1 : ℂ) ^ M * (q ^ 2) ^ Nat.choose M 2 *
          TauCeti.qPochhammer (-z₁ * z₂⁻¹) (q ^ 2) M *
          TauCeti.qPochhammer (-z₁⁻¹ * z₂) (q ^ 2) M * (-z₁ * z₂ * q) ^ M =
        ((-1 : ℂ) ^ M * (q ^ 2) ^ Nat.choose M 2 * (-z₁ * z₂ * q) ^ M) *
          TauCeti.qPochhammer (-z₁ * z₂⁻¹) (q ^ 2) M *
          TauCeti.qPochhammer (-z₁⁻¹ * z₂) (q ^ 2) M by ring, hwt]
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hsears := sears_3phi2_confluent (b := -z₁ * z₂⁻¹) (c := -z₁⁻¹ * z₂)
      (d := -z₁ * z₂) (e := q) hq2
      (mul_ne_zero (neg_ne_zero.mpr hz₁) (inv_ne_zero hz₂))
      (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hz₁)) hz₂)
      (mul_pow_ne_one_of_qPochhammerInf_ne_zero hq2 hne_e)
      (mul_pow_ne_one_of_norm_lt_one hq2 hq)
      (by
        rw [show (-z₁ * z₂) * q / ((-z₁ * z₂⁻¹) * (-z₁⁻¹ * z₂)) = -z₁ * z₂ * q by
          field_simp [hz₁, hz₂]]
        exact mul_pow_ne_one_of_qPochhammerInf_ne_zero hq2 hne_o)
    rw [hstep, hsears,
      show (-z₁ * z₂) * q / ((-z₁ * z₂⁻¹) * (-z₁⁻¹ * z₂)) = -z₁ * z₂ * q by field_simp [hz₁, hz₂],
      show (-z₁ * z₂) / (-z₁ * z₂⁻¹) = z₂ ^ 2 by field_simp [hz₁, hz₂],
      show (-z₁ * z₂) / (-z₁⁻¹ * z₂) = z₁ ^ 2 by field_simp [hz₁, hz₂],
      ← mul_assoc, mul_div_assoc', ← hsplit]
    congr 1
    refine tsum_congr fun M ↦ ?_
    rw [QCalculus.qPochhammer_two_mul (-z₁ * z₂) q M, ← pow_mul q 2,
      show (-1 : ℂ) ^ M * q ^ (2 * Nat.choose M 2) *
          TauCeti.qPochhammer (z₂ ^ 2) (q ^ 2) M *
          TauCeti.qPochhammer (z₁ ^ 2) (q ^ 2) M * q ^ M =
        (-1 : ℂ) ^ M * (q ^ (2 * Nat.choose M 2) * q ^ M) *
          TauCeti.qPochhammer (z₁ ^ 2) (q ^ 2) M *
          TauCeti.qPochhammer (z₂ ^ 2) (q ^ 2) M by ring,
      ← pow_add, two_mul_choose_two_add]
    simp only [div_eq_mul_inv, mul_inv]; ring
  · have hstep :
        (∑' M : ℕ, TauCeti.qPochhammerInf (-z₁ * z₂ * q ^ (2 * M + 1)) (q ^ 2) *
          auxSeriesT (2 * M + 1) z₁ z₂ q) =
        TauCeti.qPochhammerInf (-z₁ * z₂ * q) (q ^ 2) * ((z₁ + z₂) / (1 - q)) *
          ∑' M : ℕ, (-1 : ℂ) ^ M * (q ^ 2) ^ Nat.choose M 2 *
            TauCeti.qPochhammer (-z₁ * z₂⁻¹ * q) (q ^ 2) M *
            TauCeti.qPochhammer (-z₁⁻¹ * z₂ * q) (q ^ 2) M *
            ((-z₁ * z₂ * q) * q ^ 3 / ((-z₁ * z₂⁻¹ * q) * (-z₁⁻¹ * z₂ * q))) ^ M /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
              TauCeti.qPochhammer (-z₁ * z₂ * q) (q ^ 2) M *
              TauCeti.qPochhammer (q ^ 3) (q ^ 2) M) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun M ↦ ?_
      rw [auxSeriesT_two_mul_add_one_complex M hq0 hq hz₁ hz₂,
        show -z₁ * z₂ * q ^ (2 * M + 1) = (-z₁ * z₂ * q) * (q ^ 2) ^ M by
          rw [pow_succ, pow_mul]; ring,
        qPochhammerInf_mul_pow_eq_div hq2 hne_o M,
        TauCeti.qPochhammer_succ_left q (q ^ 2) M, show q * q ^ 2 = q ^ 3 by ring,
        show (-z₁ * z₂ * q) * q ^ 3 / ((-z₁ * z₂⁻¹ * q) * (-z₁⁻¹ * z₂ * q)) =
          -z₁ * z₂ * q ^ 2 by field_simp [hz₁, hz₂, hq0]]
      have hwt := confluent_weight_sq_add z₁ z₂ q M
      rw [show (-1 : ℂ) ^ M * (q ^ 2) ^ Nat.choose M 2 *
          TauCeti.qPochhammer (-z₁ * z₂⁻¹ * q) (q ^ 2) M *
          TauCeti.qPochhammer (-z₁⁻¹ * z₂ * q) (q ^ 2) M * (-z₁ * z₂ * q ^ 2) ^ M =
        ((-1 : ℂ) ^ M * (q ^ 2) ^ Nat.choose M 2 * (-z₁ * z₂ * q ^ 2) ^ M) *
          TauCeti.qPochhammer (-z₁ * z₂⁻¹ * q) (q ^ 2) M *
          TauCeti.qPochhammer (-z₁⁻¹ * z₂ * q) (q ^ 2) M by ring, hwt]
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hsears := sears_3phi2_confluent (b := -z₁ * z₂⁻¹ * q) (c := -z₁⁻¹ * z₂ * q)
      (d := -z₁ * z₂ * q) (e := q ^ 3) hq2
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hz₁) (inv_ne_zero hz₂)) hq0)
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hz₁)) hz₂) hq0)
      (mul_pow_ne_one_of_qPochhammerInf_ne_zero hq2 hne_o)
      (mul_pow_ne_one_of_norm_lt_one hq2 hq3)
      (by
        rw [show (-z₁ * z₂ * q) * q ^ 3 / ((-z₁ * z₂⁻¹ * q) * (-z₁⁻¹ * z₂ * q)) =
          -z₁ * z₂ * q ^ 2 by field_simp [hz₁, hz₂, hq0]]
        exact mul_pow_ne_one_of_qPochhammerInf_ne_zero hq2 hne_e2)
    rw [hstep, hsears,
      show (-z₁ * z₂ * q) * q ^ 3 / ((-z₁ * z₂⁻¹ * q) * (-z₁⁻¹ * z₂ * q)) =
        -z₁ * z₂ * q ^ 2 by field_simp [hz₁, hz₂, hq0],
      show (-z₁ * z₂ * q) / (-z₁ * z₂⁻¹ * q) = z₂ ^ 2 by field_simp [hz₁, hz₂, hq0],
      show (-z₁ * z₂ * q) / (-z₁⁻¹ * z₂ * q) = z₁ ^ 2 by field_simp [hz₁, hz₂, hq0]]
    have hpre : TauCeti.qPochhammerInf (-z₁ * z₂ * q) (q ^ 2) * ((z₁ + z₂) / (1 - q)) *
        (TauCeti.qPochhammerInf (-z₁ * z₂ * q ^ 2) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 2)) =
        (TauCeti.qPochhammerInf (-z₁ * z₂) q / TauCeti.qPochhammerInf q (q ^ 2)) *
          ((z₁ + z₂) / (1 - -z₁ * z₂)) := by
      have h1zz' : 1 + z₁ * z₂ ≠ 0 := by convert h1zz using 1; ring
      rw [hsplit, hshift, hq_shift, show 1 - -z₁ * z₂ = 1 + z₁ * z₂ by ring]
      field_simp [h1q, hne_q3, h1zz']
    rw [← mul_assoc, hpre, mul_assoc, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun M ↦ ?_
    rw [QCalculus.qPochhammer_two_mul_add_one (-z₁ * z₂) q M, ← pow_mul q 2, ← pow_mul q 3,
      show (z₁ + z₂) / (1 - -z₁ * z₂) *
          ((-1 : ℂ) ^ M * q ^ (2 * Nat.choose M 2) *
            TauCeti.qPochhammer (z₂ ^ 2) (q ^ 2) M *
            TauCeti.qPochhammer (z₁ ^ 2) (q ^ 2) M * q ^ (3 * M) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
              TauCeti.qPochhammer (-z₁ * z₂ * q) (q ^ 2) M *
              TauCeti.qPochhammer (-z₁ * z₂ * q ^ 2) (q ^ 2) M)) =
        (-1 : ℂ) ^ M * (z₁ + z₂) * (q ^ (2 * Nat.choose M 2) * q ^ (3 * M)) *
          TauCeti.qPochhammer (z₁ ^ 2) (q ^ 2) M *
          TauCeti.qPochhammer (z₂ ^ 2) (q ^ 2) M /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
            ((1 - -z₁ * z₂) * TauCeti.qPochhammer (-z₁ * z₂ * q) (q ^ 2) M *
              TauCeti.qPochhammer (-z₁ * z₂ * q ^ 2) (q ^ 2) M)) by
        simp only [div_eq_mul_inv, mul_inv]; ring,
      ← pow_add, show 2 * Nat.choose M 2 + 3 * M = M ^ 2 + 2 * M by
        have := two_mul_choose_two_add M; nlinarith]

/-- Theorem `\ref{th:VOA-1}`, twisted case (`\eqref{eq:VOA-1-3-T-1}`): transformation of the
twisted sextuple $\mathbf{G}_4$ summation for $0 < \lVert q \rVert < 1$, $z_1, z_2 \ne 0$,
and $(z_1 z_2; -q)_\infty, (-z_1 z_2; -q)_\infty \ne 0$. -/
theorem transform_VOA_1_twisted {q z₁ z₂ : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hden₁ : TauCeti.qPochhammerInf (z₁ * z₂) (-q) ≠ 0)
    (hden₂ : TauCeti.qPochhammerInf (-z₁ * z₂) (-q) ≠ 0) :
    (∑' N : Fin 6 → ℕ,
        (-1 : ℂ) ^ (N 0 + N 1 + N 5) *
          z₁ ^ (N 0 + N 2 + N 3 + N 5) * z₂ ^ (N 1 + N 2 + N 4 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      (TauCeti.qPochhammerInf (z₁ * z₂) (-q) / TauCeti.qPochhammerInf (-q) (q ^ 2)) *
        (∑' M : ℕ, q ^ (M ^ 2) *
          TauCeti.qPochhammer (z₁ ^ 2) (q ^ 2) M * TauCeti.qPochhammer (z₂ ^ 2) (q ^ 2) M /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M * TauCeti.qPochhammer (z₁ * z₂) (-q) (2 * M))) -
      (TauCeti.qPochhammerInf (-z₁ * z₂) (-q) / TauCeti.qPochhammerInf (-q) (q ^ 2)) *
        (∑' M : ℕ, (z₁ + z₂) * q ^ (M ^ 2 + 2 * M) *
          TauCeti.qPochhammer (z₁ ^ 2) (q ^ 2) M * TauCeti.qPochhammer (z₂ ^ 2) (q ^ 2) M /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
            TauCeti.qPochhammer (-z₁ * z₂) (-q) (2 * M + 1))) := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hnq3 : ‖-(q ^ 3)‖ < 1 := by rw [norm_neg]; exact norm_pow_lt_one hq (by norm_num)
  have hred := voa1_lhs_eq_even_add_odd hq0 hq (-1) z₁ z₂
  simp only [neg_neg, one_mul, ← auxSeriesTTilde_eq_core] at hred
  rw [hred]
  have hsplit1 := QCalculus.qPochhammerInf_eq_mul_even_odd (z₁ * z₂) hnq
  rw [neg_sq, show z₁ * z₂ * -q = -z₁ * z₂ * q by ring] at hsplit1
  have hne1_e : TauCeti.qPochhammerInf (z₁ * z₂) (q ^ 2) ≠ 0 :=
    left_ne_zero_of_mul (hsplit1 ▸ hden₁)
  have hne1_o : TauCeti.qPochhammerInf (-z₁ * z₂ * q) (q ^ 2) ≠ 0 :=
    right_ne_zero_of_mul (hsplit1 ▸ hden₁)
  have hsplit2 := QCalculus.qPochhammerInf_eq_mul_even_odd (-z₁ * z₂) hnq
  rw [neg_sq, show -z₁ * z₂ * -q = z₁ * z₂ * q by ring] at hsplit2
  have hne2_e : TauCeti.qPochhammerInf (-z₁ * z₂) (q ^ 2) ≠ 0 :=
    left_ne_zero_of_mul (hsplit2 ▸ hden₂)
  have hne2_o : TauCeti.qPochhammerInf (z₁ * z₂ * q) (q ^ 2) ≠ 0 :=
    right_ne_zero_of_mul (hsplit2 ▸ hden₂)
  have hshift2 := TauCeti.qPochhammerInf_eq_mul_shift hq2 (-z₁ * z₂)
  have h1zz : 1 - -z₁ * z₂ ≠ 0 := left_ne_zero_of_mul (hshift2 ▸ hne2_e)
  have hne2_e2 : TauCeti.qPochhammerInf (-z₁ * z₂ * q ^ 2) (q ^ 2) ≠ 0 :=
    right_ne_zero_of_mul (hshift2 ▸ hne2_e)
  have hne_nq3 : TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hnq3
  have h1nq : 1 - -q ≠ 0 := fun h ↦ by
    rw [← sub_eq_zero.mp h, norm_one] at hnq; exact lt_irrefl 1 hnq
  have hnq_shift : TauCeti.qPochhammerInf (-q) (q ^ 2) =
      (1 - -q) * TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2) := by
    simpa only [show -q * q ^ 2 = -(q ^ 3) by ring] using
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (-q)
  rw [sub_eq_add_neg]
  congr 1
  · have hstep :
        (∑' M : ℕ, TauCeti.qPochhammerInf (z₁ * z₂ * q ^ (2 * M)) (q ^ 2) *
          auxSeriesTTilde (2 * M) z₁ z₂ q) =
        TauCeti.qPochhammerInf (z₁ * z₂) (q ^ 2) *
          ∑' M : ℕ, (-1 : ℂ) ^ M * (q ^ 2) ^ Nat.choose M 2 *
            TauCeti.qPochhammer (z₁ * z₂⁻¹) (q ^ 2) M *
            TauCeti.qPochhammer (z₁⁻¹ * z₂) (q ^ 2) M *
            ((z₁ * z₂) * (-q) / ((z₁ * z₂⁻¹) * (z₁⁻¹ * z₂))) ^ M /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
              TauCeti.qPochhammer (z₁ * z₂) (q ^ 2) M *
              TauCeti.qPochhammer (-q) (q ^ 2) M) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun M ↦ ?_
      rw [auxSeriesTTilde_two_mul_complex M hq0 hq hz₁ hz₂,
        show z₁ * z₂ * q ^ (2 * M) = (z₁ * z₂) * (q ^ 2) ^ M by rw [pow_mul],
        qPochhammerInf_mul_pow_eq_div hq2 hne1_e M,
        show (z₁ * z₂) * (-q) / ((z₁ * z₂⁻¹) * (z₁⁻¹ * z₂)) = -z₁ * z₂ * q by
          field_simp [hz₁, hz₂]]
      have hwt := confluent_weight_sq z₁ z₂ q M
      rw [show (-1 : ℂ) ^ M * (q ^ 2) ^ Nat.choose M 2 *
          TauCeti.qPochhammer (z₁ * z₂⁻¹) (q ^ 2) M *
          TauCeti.qPochhammer (z₁⁻¹ * z₂) (q ^ 2) M * (-z₁ * z₂ * q) ^ M =
        ((-1 : ℂ) ^ M * (q ^ 2) ^ Nat.choose M 2 * (-z₁ * z₂ * q) ^ M) *
          TauCeti.qPochhammer (z₁ * z₂⁻¹) (q ^ 2) M *
          TauCeti.qPochhammer (z₁⁻¹ * z₂) (q ^ 2) M by ring, hwt]
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hsears := sears_3phi2_confluent (b := z₁ * z₂⁻¹) (c := z₁⁻¹ * z₂)
      (d := z₁ * z₂) (e := -q) hq2
      (mul_ne_zero hz₁ (inv_ne_zero hz₂))
      (mul_ne_zero (inv_ne_zero hz₁) hz₂)
      (mul_pow_ne_one_of_qPochhammerInf_ne_zero hq2 hne1_e)
      (mul_pow_ne_one_of_norm_lt_one hq2 hnq)
      (by
        rw [show (z₁ * z₂) * (-q) / ((z₁ * z₂⁻¹) * (z₁⁻¹ * z₂)) = -z₁ * z₂ * q by
          field_simp [hz₁, hz₂]]
        exact mul_pow_ne_one_of_qPochhammerInf_ne_zero hq2 hne1_o)
    rw [hstep, hsears,
      show (z₁ * z₂) * (-q) / ((z₁ * z₂⁻¹) * (z₁⁻¹ * z₂)) = -z₁ * z₂ * q by field_simp [hz₁, hz₂],
      show (z₁ * z₂) / (z₁ * z₂⁻¹) = z₂ ^ 2 by field_simp [hz₁, hz₂],
      show (z₁ * z₂) / (z₁⁻¹ * z₂) = z₁ ^ 2 by field_simp [hz₁, hz₂],
      ← mul_assoc, mul_div_assoc', ← hsplit1]
    congr 1
    refine tsum_congr fun M ↦ ?_
    rw [QCalculus.qPochhammer_two_mul (z₁ * z₂) (-q) M, neg_sq,
      show z₁ * z₂ * -q = -z₁ * z₂ * q by ring, ← pow_mul q 2]
    have hwt : (-1 : ℂ) ^ M * q ^ (2 * Nat.choose M 2) * (-q) ^ M = q ^ (M ^ 2) := by
      rw [← mul_right_comm ((-1 : ℂ) ^ M), ← mul_pow,
        show (-1 : ℂ) * -q = q by ring, mul_comm (q ^ M), ← pow_add, two_mul_choose_two_add]
    rw [show (-1 : ℂ) ^ M * q ^ (2 * Nat.choose M 2) *
          TauCeti.qPochhammer (z₂ ^ 2) (q ^ 2) M *
          TauCeti.qPochhammer (z₁ ^ 2) (q ^ 2) M * (-q) ^ M =
        ((-1 : ℂ) ^ M * q ^ (2 * Nat.choose M 2) * (-q) ^ M) *
          TauCeti.qPochhammer (z₁ ^ 2) (q ^ 2) M *
          TauCeti.qPochhammer (z₂ ^ 2) (q ^ 2) M by ring, hwt]
    simp only [div_eq_mul_inv, mul_inv]; ring
  · have hstep :
        (∑' M : ℕ, TauCeti.qPochhammerInf (z₁ * z₂ * q ^ (2 * M + 1)) (q ^ 2) *
          auxSeriesTTilde (2 * M + 1) z₁ z₂ q) =
        -(TauCeti.qPochhammerInf (z₁ * z₂ * q) (q ^ 2) * ((z₁ + z₂) / (1 - -q)) *
          ∑' M : ℕ, (-1 : ℂ) ^ M * (q ^ 2) ^ Nat.choose M 2 *
            TauCeti.qPochhammer (z₁ * z₂⁻¹ * q) (q ^ 2) M *
            TauCeti.qPochhammer (z₁⁻¹ * z₂ * q) (q ^ 2) M *
            ((z₁ * z₂ * q) * (-(q ^ 3)) / ((z₁ * z₂⁻¹ * q) * (z₁⁻¹ * z₂ * q))) ^ M /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
              TauCeti.qPochhammer (z₁ * z₂ * q) (q ^ 2) M *
              TauCeti.qPochhammer (-(q ^ 3)) (q ^ 2) M)) := by
      rw [← neg_mul, ← tsum_mul_left]
      refine tsum_congr fun M ↦ ?_
      rw [auxSeriesTTilde_two_mul_add_one_complex M hq0 hq hz₁ hz₂,
        show z₁ * z₂ * q ^ (2 * M + 1) = (z₁ * z₂ * q) * (q ^ 2) ^ M by
          rw [pow_succ, pow_mul]; ring,
        qPochhammerInf_mul_pow_eq_div hq2 hne2_o M,
        TauCeti.qPochhammer_succ_left (-q) (q ^ 2) M, show -q * q ^ 2 = -(q ^ 3) by ring,
        show (z₁ * z₂ * q) * (-(q ^ 3)) / ((z₁ * z₂⁻¹ * q) * (z₁⁻¹ * z₂ * q)) =
          -z₁ * z₂ * q ^ 2 by field_simp [hz₁, hz₂, hq0]]
      have hwt := confluent_weight_sq_add z₁ z₂ q M
      rw [show (-1 : ℂ) ^ M * (q ^ 2) ^ Nat.choose M 2 *
          TauCeti.qPochhammer (z₁ * z₂⁻¹ * q) (q ^ 2) M *
          TauCeti.qPochhammer (z₁⁻¹ * z₂ * q) (q ^ 2) M * (-z₁ * z₂ * q ^ 2) ^ M =
        ((-1 : ℂ) ^ M * (q ^ 2) ^ Nat.choose M 2 * (-z₁ * z₂ * q ^ 2) ^ M) *
          TauCeti.qPochhammer (z₁ * z₂⁻¹ * q) (q ^ 2) M *
          TauCeti.qPochhammer (z₁⁻¹ * z₂ * q) (q ^ 2) M by ring, hwt]
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hsears := sears_3phi2_confluent (b := z₁ * z₂⁻¹ * q) (c := z₁⁻¹ * z₂ * q)
      (d := z₁ * z₂ * q) (e := -(q ^ 3)) hq2
      (mul_ne_zero (mul_ne_zero hz₁ (inv_ne_zero hz₂)) hq0)
      (mul_ne_zero (mul_ne_zero (inv_ne_zero hz₁) hz₂) hq0)
      (mul_pow_ne_one_of_qPochhammerInf_ne_zero hq2 hne2_o)
      (mul_pow_ne_one_of_norm_lt_one hq2 hnq3)
      (by
        rw [show (z₁ * z₂ * q) * (-(q ^ 3)) / ((z₁ * z₂⁻¹ * q) * (z₁⁻¹ * z₂ * q)) =
          -z₁ * z₂ * q ^ 2 by field_simp [hz₁, hz₂, hq0]]
        exact mul_pow_ne_one_of_qPochhammerInf_ne_zero hq2 hne2_e2)
    rw [hstep, hsears,
      show (z₁ * z₂ * q) * (-(q ^ 3)) / ((z₁ * z₂⁻¹ * q) * (z₁⁻¹ * z₂ * q)) =
        -z₁ * z₂ * q ^ 2 by field_simp [hz₁, hz₂, hq0],
      show (z₁ * z₂ * q) / (z₁ * z₂⁻¹ * q) = z₂ ^ 2 by field_simp [hz₁, hz₂, hq0],
      show (z₁ * z₂ * q) / (z₁⁻¹ * z₂ * q) = z₁ ^ 2 by field_simp [hz₁, hz₂, hq0]]
    have hpre : TauCeti.qPochhammerInf (z₁ * z₂ * q) (q ^ 2) * ((z₁ + z₂) / (1 - -q)) *
        (TauCeti.qPochhammerInf (-z₁ * z₂ * q ^ 2) (q ^ 2) /
          TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2)) =
        (TauCeti.qPochhammerInf (-z₁ * z₂) (-q) / TauCeti.qPochhammerInf (-q) (q ^ 2)) *
          ((z₁ + z₂) / (1 - -z₁ * z₂)) := by
      have h1zz' : 1 + z₁ * z₂ ≠ 0 := by convert h1zz using 1; ring
      have h1nq' : 1 + q ≠ 0 := by convert h1nq using 1; ring
      rw [hsplit2, hshift2, hnq_shift, show 1 - -z₁ * z₂ = 1 + z₁ * z₂ by ring,
        show 1 - -q = 1 + q by ring]
      field_simp [h1nq', hne_nq3, h1zz']
    rw [← mul_assoc, hpre, mul_assoc, ← tsum_mul_left]
    congr 2
    refine tsum_congr fun M ↦ ?_
    rw [QCalculus.qPochhammer_two_mul_add_one (-z₁ * z₂) (-q) M, neg_sq,
      show -z₁ * z₂ * -q = z₁ * z₂ * q by ring, ← pow_mul q 2]
    have hwt : (-1 : ℂ) ^ M * q ^ (2 * Nat.choose M 2) * (-(q ^ 3)) ^ M =
        q ^ (M ^ 2 + 2 * M) := by
      rw [← mul_right_comm ((-1 : ℂ) ^ M), ← mul_pow, show (-1 : ℂ) * -(q ^ 3) = q ^ 3 by ring,
        ← pow_mul q 3 M, mul_comm (q ^ (3 * M)), ← pow_add,
        show 2 * Nat.choose M 2 + 3 * M = M ^ 2 + 2 * M by
          have := two_mul_choose_two_add M; nlinarith]
    rw [show (z₁ + z₂) / (1 - -z₁ * z₂) *
          ((-1 : ℂ) ^ M * q ^ (2 * Nat.choose M 2) *
            TauCeti.qPochhammer (z₂ ^ 2) (q ^ 2) M *
            TauCeti.qPochhammer (z₁ ^ 2) (q ^ 2) M * (-(q ^ 3)) ^ M /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
              TauCeti.qPochhammer (z₁ * z₂ * q) (q ^ 2) M *
              TauCeti.qPochhammer (-z₁ * z₂ * q ^ 2) (q ^ 2) M)) =
        (z₁ + z₂) * ((-1 : ℂ) ^ M * q ^ (2 * Nat.choose M 2) * (-(q ^ 3)) ^ M) *
          TauCeti.qPochhammer (z₁ ^ 2) (q ^ 2) M *
          TauCeti.qPochhammer (z₂ ^ 2) (q ^ 2) M /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
            ((1 - -z₁ * z₂) * TauCeti.qPochhammer (z₁ * z₂ * q) (q ^ 2) M *
              TauCeti.qPochhammer (-z₁ * z₂ * q ^ 2) (q ^ 2) M)) by
        simp only [div_eq_mul_inv, mul_inv]; ring, hwt]

end TransformVOA1

/-! ### Appendix C Theorem `\ref{th:G4-2}` (`\eqref{eq:G4-2-sp1}`--`\eqref{eq:G4-2-sp4}`) -/

section TheoremG4_2

private lemma voa1_lhs_differentiable {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ε z₂ : ℂ) :
    Differentiable ℂ fun z : ℂ ↦
      ∑' N : Fin 6 → ℕ,
        ε ^ (N 0 + N 1 + N 5) * z ^ (N 0 + N 2 + N 3 + N 5) * z₂ ^ (N 1 + N 2 + N 4 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) := by
  intro z₀
  let R₀ : ℝ := ‖z₀‖ + 1
  obtain ⟨C, _, hC⟩ := norm_inv_qPochhammer_sq_le hq
  let R : ℝ := max 1 ‖ε‖ * max 1 R₀ * max 1 ‖z₂‖ * ‖q‖⁻¹
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hdiffOn : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' N : Fin 6 → ℕ,
        ε ^ (N 0 + N 1 + N 5) * z ^ (N 0 + N 2 + N 3 + N 5) * z₂ ^ (N 1 + N 2 + N 4 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)))
      (Metric.ball 0 R₀) :=
    Complex.differentiableOn_tsum_of_summable_norm
      (u := fun N : Fin 6 → ℕ ↦ C ^ 6 * ∏ i : Fin 6, (R ^ (N i) * ‖q‖ ^ ((N i) ^ 2)))
      ((summable_fin6_prod (fun n ↦ by positivity) (summable_geom_sq hq hR_nn)).mul_left (C ^ 6))
      (fun N ↦ (((((differentiable_const _).mul (differentiable_id.pow _)).mul
        (differentiable_const _)).mul (differentiable_const _)).div_const _).differentiableOn)
      Metric.isOpen_ball (fun N w hw ↦
        norm_voa1_term_le hq0 hq hC (by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le) N)
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds
    (by rw [Metric.mem_ball, dist_zero_right]; dsimp [R₀]; linarith))

private lemma eq_of_differentiable_eq_on_punctured_unit_ball {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (heq : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → f w = g w) (z : ℂ) : f z = g z := by
  have h0 : f 0 = g 0 := by
    let s : ℕ → ℂ := fun n ↦ (1 / 2 : ℂ) / ((n : ℂ) + 1)
    have hs_tend : Filter.Tendsto s Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hrew : (fun n : ℕ ↦ ‖s n‖) = fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹ := by
        funext n; dsimp [s]
        rw [norm_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          Complex.norm_real, Real.norm_of_nonneg (by norm_num),
          show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      rw [hrew]; simpa using hnat.const_mul (1 / 2 : ℝ)
    have hfg : ∀ n : ℕ, f (s n) = g (s n) := fun n ↦ heq (s n)
      (div_ne_zero (by norm_num) (by exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)))
      (by
        dsimp [s]
        rw [norm_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          Complex.norm_real, Real.norm_of_nonneg (by norm_num),
          show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        calc (1 / 2 : ℝ) / ((n : ℝ) + 1) ≤ (1 / 2) / 1 :=
              div_le_div_of_nonneg_left (by norm_num) zero_lt_one hge
          _ < 1 := by norm_num)
    exact tendsto_nhds_unique ((hf.continuous.tendsto 0).comp hs_tend)
      (((hg.continuous.tendsto 0).comp hs_tend).congr fun n ↦ (hfg n).symm)
  have hev : f =ᶠ[nhds 0] g := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · simpa [hw0] using h0
    · exact heq w hw0 hw
  exact (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ 0) hev
    (Set.mem_univ z)

private lemma tsum_collapse_one (q : ℂ) (f g : ℕ → ℂ) :
    (∑' M : ℕ, f M * TauCeti.qPochhammer (1 : ℂ) (q ^ 2) M / g M) = f 0 / g 0 := by
  rw [tsum_eq_single 0]
  · simp
  · intro M hM
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM
    rw [TauCeti.qPochhammer_one_left_succ, mul_zero, zero_div]

/-- Appendix C, Theorem `\ref{th:G4-2}`, first specialization (`\eqref{eq:G4-2-sp1}`):
specialization $(z_1, z_2) = (z, 1)$ of `\eqref{eq:VOA-1-3}`, valid for all $z \in \mathbb{C}$
and $0 < \lVert q \rVert < 1$. -/
theorem transform_G4_2_sp1 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (z : ℂ) :
    (∑' N : Fin 6 → ℕ,
        z ^ (N 0 + N 2 + N 3 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      2 * TauCeti.qPochhammerInf (-z) q / TauCeti.qPochhammerInf q (q ^ 2) := by
  have hf : Differentiable ℂ fun w : ℂ ↦
      ∑' N : Fin 6 → ℕ,
        w ^ (N 0 + N 2 + N 3 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) := by
    simpa only [one_pow, one_mul, mul_one] using voa1_lhs_differentiable hq0 hq 1 1
  have hg : Differentiable ℂ fun w : ℂ ↦
      2 * TauCeti.qPochhammerInf (-w) q / TauCeti.qPochhammerInf q (q ^ 2) :=
    ((differentiable_const 2).mul
      ((TauCeti.differentiable_qPochhammerInf_left hq).comp differentiable_neg)).div_const _
  refine eq_of_differentiable_eq_on_punctured_unit_ball hf hg (fun w hw0 hw ↦ ?_) z
  have hden : TauCeti.qPochhammerInf (-w * 1) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hw)
  have htr := transform_VOA_1_untwisted hq0 hq hw0 one_ne_zero hden
  simp only [mul_one, one_pow] at htr
  rw [htr, tsum_collapse_one q (fun M ↦ (-1 : ℂ) ^ M * q ^ (M ^ 2) *
      TauCeti.qPochhammer (w ^ 2) (q ^ 2) M),
    tsum_collapse_one q (fun M ↦ (-1 : ℂ) ^ M * (w + 1) * q ^ (M ^ 2 + 2 * M) *
      TauCeti.qPochhammer (w ^ 2) (q ^ 2) M)]
  simp only [pow_zero, mul_zero, zero_add, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one,
    one_mul, mul_one, div_one]
  have hw1 : 1 - -w ≠ 0 := fun h ↦ by
    have : w = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hw; exact lt_irrefl 1 hw
  field_simp [hw1]; ring

/-- Appendix C, Theorem `\ref{th:G4-2}`, second specialization (`\eqref{eq:G4-2-sp2}`):
specialization $(z_1, z_2) = (z, -1)$ of `\eqref{eq:VOA-1-3}`, valid for all $z \in \mathbb{C}$
and $0 < \lVert q \rVert < 1$. -/
theorem transform_G4_2_sp2 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (z : ℂ) :
    (∑' N : Fin 6 → ℕ,
        (-1 : ℂ) ^ (N 1 + N 2 + N 4 + N 5) * z ^ (N 0 + N 2 + N 3 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) = 0 := by
  have heq_fn :
      (fun w : ℂ ↦ ∑' N : Fin 6 → ℕ,
        (-1 : ℂ) ^ (N 1 + N 2 + N 4 + N 5) * w ^ (N 0 + N 2 + N 3 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      fun w : ℂ ↦ ∑' N : Fin 6 → ℕ,
        (1 : ℂ) ^ (N 0 + N 1 + N 5) * w ^ (N 0 + N 2 + N 3 + N 5) *
          (-1 : ℂ) ^ (N 1 + N 2 + N 4 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) :=
    funext fun _ ↦ tsum_congr fun _ ↦ by simp only [one_pow, one_mul]; ring
  have hf : Differentiable ℂ fun w : ℂ ↦
      ∑' N : Fin 6 → ℕ,
        (-1 : ℂ) ^ (N 1 + N 2 + N 4 + N 5) * w ^ (N 0 + N 2 + N 3 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) :=
    heq_fn ▸ voa1_lhs_differentiable hq0 hq 1 (-1)
  refine eq_of_differentiable_eq_on_punctured_unit_ball hf (differentiable_const 0)
    (fun w hw0 hw ↦ ?_) z
  have hden : TauCeti.qPochhammerInf (-w * -1) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hw)
  have htr := transform_VOA_1_untwisted hq0 hq hw0 (by norm_num : (-1 : ℂ) ≠ 0) hden
  rw [congrFun heq_fn w]
  simp only [one_pow, one_mul]
  rw [htr]
  simp only [mul_neg, mul_one, neg_neg, neg_one_sq]
  rw [tsum_collapse_one q (fun M ↦ (-1 : ℂ) ^ M * q ^ (M ^ 2) *
      TauCeti.qPochhammer (w ^ 2) (q ^ 2) M),
    tsum_collapse_one q (fun M ↦ (-1 : ℂ) ^ M * (w + -1) * q ^ (M ^ 2 + 2 * M) *
      TauCeti.qPochhammer (w ^ 2) (q ^ 2) M)]
  simp only [pow_zero, mul_zero, zero_add, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one,
    one_mul, mul_one, div_one]
  have hw1 : 1 - w ≠ 0 := fun h ↦ by
    have : w = 1 := by linear_combination -h
    rw [this, norm_one] at hw; exact lt_irrefl 1 hw
  field_simp [hw1]; ring

/-- Appendix C, Theorem `\ref{th:G4-2}`, third specialization (`\eqref{eq:G4-2-sp3}`):
specialization $(z_1, z_2) = (z, 1)$ of `\eqref{eq:VOA-1-3-T-1}`, valid for all $z \in \mathbb{C}$
and $0 < \lVert q \rVert < 1$. -/
theorem transform_G4_2_sp3 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (z : ℂ) :
    (∑' N : Fin 6 → ℕ,
        (-1 : ℂ) ^ (N 0 + N 1 + N 5) * z ^ (N 0 + N 2 + N 3 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      TauCeti.qPochhammerInf z (-q) / TauCeti.qPochhammerInf (-q) (q ^ 2) -
        TauCeti.qPochhammerInf (-z) (-q) / TauCeti.qPochhammerInf (-q) (q ^ 2) := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hf : Differentiable ℂ fun w : ℂ ↦
      ∑' N : Fin 6 → ℕ,
        (-1 : ℂ) ^ (N 0 + N 1 + N 5) * w ^ (N 0 + N 2 + N 3 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) := by
    simpa only [one_pow, mul_one] using voa1_lhs_differentiable hq0 hq (-1) 1
  have hg : Differentiable ℂ fun w : ℂ ↦
      TauCeti.qPochhammerInf w (-q) / TauCeti.qPochhammerInf (-q) (q ^ 2) -
        TauCeti.qPochhammerInf (-w) (-q) / TauCeti.qPochhammerInf (-q) (q ^ 2) :=
    ((TauCeti.differentiable_qPochhammerInf_left hnq).div_const _).sub
      (((TauCeti.differentiable_qPochhammerInf_left hnq).comp differentiable_neg).div_const _)
  refine eq_of_differentiable_eq_on_punctured_unit_ball hf hg (fun w hw0 hw ↦ ?_) z
  have hden₁ : TauCeti.qPochhammerInf (w * 1) (-q) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnq (by simpa using hw)
  have hden₂ : TauCeti.qPochhammerInf (-w * 1) (-q) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnq (by simpa using hw)
  have htr := transform_VOA_1_twisted hq0 hq hw0 one_ne_zero hden₁ hden₂
  simp only [mul_one, one_pow] at htr
  rw [htr, tsum_collapse_one q (fun M ↦ q ^ (M ^ 2) * TauCeti.qPochhammer (w ^ 2) (q ^ 2) M),
    tsum_collapse_one q (fun M ↦ (w + 1) * q ^ (M ^ 2 + 2 * M) *
      TauCeti.qPochhammer (w ^ 2) (q ^ 2) M)]
  simp only [mul_zero, zero_add, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one,
    one_mul, mul_one, div_one]
  have hw1 : 1 - -w ≠ 0 := fun h ↦ by
    have : w = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hw; exact lt_irrefl 1 hw
  field_simp [hw1]; ring

/-- Appendix C, Theorem `\ref{th:G4-2}`, fourth specialization (`\eqref{eq:G4-2-sp4}`):
specialization $(z_1, z_2) = (z, -1)$ of `\eqref{eq:VOA-1-3-T-1}`, valid for all $z \in \mathbb{C}$
and $0 < \lVert q \rVert < 1$. -/
theorem transform_G4_2_sp4 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (z : ℂ) :
    (∑' N : Fin 6 → ℕ,
        (-1 : ℂ) ^ (N 0 + N 2 + N 4) * z ^ (N 0 + N 2 + N 3 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      TauCeti.qPochhammerInf z (-q) / TauCeti.qPochhammerInf (-q) (q ^ 2) +
        TauCeti.qPochhammerInf (-z) (-q) / TauCeti.qPochhammerInf (-q) (q ^ 2) := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hsign : ∀ N : Fin 6 → ℕ,
      (-1 : ℂ) ^ (N 0 + N 1 + N 5) * (-1 : ℂ) ^ (N 1 + N 2 + N 4 + N 5) =
        (-1 : ℂ) ^ (N 0 + N 2 + N 4) := fun N ↦ by
    rw [← pow_add,
      show N 0 + N 1 + N 5 + (N 1 + N 2 + N 4 + N 5) = (N 0 + N 2 + N 4) + 2 * (N 1 + N 5) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have heq_fn :
      (fun w : ℂ ↦ ∑' N : Fin 6 → ℕ,
        (-1 : ℂ) ^ (N 0 + N 2 + N 4) * w ^ (N 0 + N 2 + N 3 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      fun w : ℂ ↦ ∑' N : Fin 6 → ℕ,
        (-1 : ℂ) ^ (N 0 + N 1 + N 5) * w ^ (N 0 + N 2 + N 3 + N 5) *
          (-1 : ℂ) ^ (N 1 + N 2 + N 4 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) :=
    funext fun _ ↦ tsum_congr fun N ↦ by rw [← hsign N]; ring
  have hf : Differentiable ℂ fun w : ℂ ↦
      ∑' N : Fin 6 → ℕ,
        (-1 : ℂ) ^ (N 0 + N 2 + N 4) * w ^ (N 0 + N 2 + N 3 + N 5) *
          q ^ (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) - (N 0 + N 1 + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) :=
    heq_fn ▸ voa1_lhs_differentiable hq0 hq (-1) (-1)
  have hg : Differentiable ℂ fun w : ℂ ↦
      TauCeti.qPochhammerInf w (-q) / TauCeti.qPochhammerInf (-q) (q ^ 2) +
        TauCeti.qPochhammerInf (-w) (-q) / TauCeti.qPochhammerInf (-q) (q ^ 2) :=
    ((TauCeti.differentiable_qPochhammerInf_left hnq).div_const _).add
      (((TauCeti.differentiable_qPochhammerInf_left hnq).comp differentiable_neg).div_const _)
  refine eq_of_differentiable_eq_on_punctured_unit_ball hf hg (fun w hw0 hw ↦ ?_) z
  have hden₁ : TauCeti.qPochhammerInf (w * -1) (-q) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnq (by simpa using hw)
  have hden₂ : TauCeti.qPochhammerInf (-w * -1) (-q) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnq (by simpa using hw)
  have htr := transform_VOA_1_twisted hq0 hq hw0 (by norm_num : (-1 : ℂ) ≠ 0) hden₁ hden₂
  rw [congrFun heq_fn w, htr]
  simp only [mul_neg, mul_one, neg_neg, neg_one_sq]
  rw [tsum_collapse_one q (fun M ↦ q ^ (M ^ 2) * TauCeti.qPochhammer (w ^ 2) (q ^ 2) M),
    tsum_collapse_one q (fun M ↦ (w + -1) * q ^ (M ^ 2 + 2 * M) *
      TauCeti.qPochhammer (w ^ 2) (q ^ 2) M)]
  simp only [mul_zero, zero_add, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one,
    one_mul, mul_one, div_one]
  have hw1 : 1 - w ≠ 0 := fun h ↦ by
    have : w = 1 := by linear_combination -h
    rw [this, norm_one] at hw; exact lt_irrefl 1 hw
  field_simp [hw1]; ring

end TheoremG4_2

end Papers.arxiv_2403_03464
