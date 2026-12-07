module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v2),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03464.Defs
public import Papers.arxiv_2403_03464.TransformsG4

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Papers.arxiv_2403_03464.AuxiliarySeries
import Papers.arxiv_2403_03464.QSeriesPrereqs

/-!
# Section 5 $q$-Series Transforms (`th:G3-general`, `th:VOA-z`) and Re-exports

This module formalizes Theorems `\ref{th:G3-general}` (`\eqref{eq:G3-general}`) and
`\ref{th:VOA-z}` (`\eqref{eq:VOA-z-1}`) from Section 5 of Bouwknegt, Chern, and Han,
*"q-Identities for parafermion theories"* (`arXiv:2403.03464v2`), over $\mathbb{C}$ under
standard Lean axioms, and re-exports Theorem `\ref{th:VOA-1}` and Appendix C Theorem
`\ref{th:G4-2}` from `Papers.arxiv_2403_03464.TransformsG4`.

## Main declarations

* `Papers.arxiv_2403_03464.transform_G3_general`: Theorem `\ref{th:G3-general}`
  (`\eqref{eq:G3-general}`), transforming the triple $\mathbf{G}_3$ summation into a sum of two
  single $q$-series.
* `Papers.arxiv_2403_03464.summable_transform_VOA_z_lhs`,
  `Papers.arxiv_2403_03464.transform_VOA_z`: absolute summability and Theorem `\ref{th:VOA-z}`
  (`\eqref{eq:VOA-z-1}`), transforming the sextuple $\mathbf{G}_4$ summation into a double
  bilateral theta sum.

## Source correspondence

* Section 5, Theorem `\ref{th:G3-general}` (`\eqref{eq:G3-general}`): `transform_G3_general`.
* Section 5, Theorem `\ref{th:VOA-z}` (`\eqref{eq:VOA-z-1}`): `transform_VOA_z`.
* Section 5, Theorem `\ref{th:VOA-1}` and Appendix C, Theorem `\ref{th:G4-2}`: re-exported via
  `Papers.arxiv_2403_03464.TransformsG4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03464

/-! ### Private analytic and summability helpers -/

section Helpers

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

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

private def fin3Equiv : (Fin 3 → ℕ) ≃ (ℕ × ℕ) × ℕ where
  toFun N := ((N 1, N 2), N 0)
  invFun p := ![p.2, p.1.1, p.1.2]
  left_inv N := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private def fin6Equiv : (Fin 6 → ℕ) ≃ (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ where
  toFun N := ((N 0, N 1, N 2, N 3, N 4), N 5)
  invFun p := ![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2, p.2]
  left_inv N := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma summable_fin3_prod {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg : Summable g) :
    Summable fun N : Fin 3 → ℕ ↦ g (N 0) * g (N 1) * g (N 2) := by
  rw [← fin3Equiv.symm.summable_iff]
  have h2 : Summable fun p : ℕ × ℕ ↦ g p.1 * g p.2 := hg.mul_of_nonneg hg hg_nn hg_nn
  exact (h2.mul_of_nonneg hg (fun p ↦ mul_nonneg (hg_nn p.1) (hg_nn p.2)) hg_nn).congr
    fun p ↦ by
      change _ = g (![p.2, p.1.1, p.1.2] 0) * g (![p.2, p.1.1, p.1.2] 1) *
        g (![p.2, p.1.1, p.1.2] 2)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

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

private lemma sum_sq_le_quadFormG4 (N : Fin 6 → ℕ) :
    (∑ i : Fin 6, (N i) ^ 2) ≤ quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) := by
  rw [Fin.sum_univ_six, quadFormG4_def]; omega

private lemma summable_norm_qGauss_sq {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (δ : ℕ) (M : ℤ) :
    Summable fun n : ℕ ↦ ‖(q ^ 2) ^ ((n : ℤ) ^ 2 + (n : ℤ) * (M - (δ : ℤ))) *
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)⁻¹ * invQPochInt (q ^ 2) ((n : ℤ) + M)‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  obtain ⟨C, hC_nn, hC⟩ := norm_inv_qPochhammer_sq_le hq
  refine Summable.of_norm_bounded_eventually
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left (C * C)) ?_
  rw [Nat.cofinite_eq_atTop]
  let n₀ : ℕ := Int.toNat (1 - (M - (δ : ℤ)))
  filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul]
  have hinv1 := hC n
  have hinv2 : ‖invQPochInt (q ^ 2) ((n : ℤ) + M)‖ ≤ C := by
    rw [invQPochInt_def]; split_ifs
    · exact hC _
    · simpa using hC_nn
  have hexp : (n : ℤ) ≤ (n : ℤ) ^ 2 + (n : ℤ) * (M - (δ : ℤ)) := by
    have : 1 - (M - (δ : ℤ)) ≤ (n : ℤ) := by dsimp [n₀] at hn; omega
    nlinarith
  have hqp : ‖(q ^ 2) ^ ((n : ℤ) ^ 2 + (n : ℤ) * (M - (δ : ℤ)))‖ ≤ ‖q ^ 2‖ ^ n := by
    rw [norm_zpow, ← zpow_natCast]
    exact zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr hq2_ne) hq2.le hexp
  calc _ ≤ ‖q ^ 2‖ ^ n * C * C := by gcongr
    _ = C * C * ‖q ^ 2‖ ^ n := by ring

end Helpers

/-! ### Theorem `\ref{th:G3-general}` (`\eqref{eq:G3-general}`) -/

section TransformG3

private lemma summable_transform_G3_lhs {q : ℂ} (hq : ‖q‖ < 1) (z₁ z₂ z₃ : ℂ) :
    Summable fun N : Fin 3 → ℕ ↦
      z₁ ^ (N 0) * z₂ ^ (N 1) * z₃ ^ (N 2) * q ^ (quadFormG3 (N 0) (N 1) (N 2)) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 0) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 1) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 2)) := by
  obtain ⟨C, hC_nn, hC⟩ := norm_inv_qPochhammer_sq_le hq
  let R : ℝ := max 1 (max ‖z₁‖ (max ‖z₂‖ ‖z₃‖))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_nn : 0 ≤ R := zero_le_one.trans hR1
  refine Summable.of_norm_bounded
    ((summable_fin3_prod (fun n ↦ by positivity) (summable_geom_sq hq hR_nn)).mul_left (C ^ 3))
    fun N ↦ ?_
  have hQ : (N 0) ^ 2 + (N 1) ^ 2 + (N 2) ^ 2 ≤ quadFormG3 (N 0) (N 1) (N 2) := by
    rw [quadFormG3_def]; omega
  have hqpow : ‖q ^ (quadFormG3 (N 0) (N 1) (N 2))‖ ≤
      ‖q‖ ^ ((N 0) ^ 2) * ‖q‖ ^ ((N 1) ^ 2) * ‖q‖ ^ ((N 2) ^ 2) := by
    rw [norm_pow, ← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hQ
  have hz1 : ‖z₁ ^ (N 0)‖ ≤ R ^ (N 0) := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
      ((le_max_left _ _).trans (le_max_right _ _)) _
  have hz2 : ‖z₂ ^ (N 1)‖ ≤ R ^ (N 1) := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) _
  have hz3 : ‖z₃ ^ (N 2)‖ ≤ R ^ (N 2) := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) _
  have hi0 := hC (N 0); have hi1 := hC (N 1); have hi2 := hC (N 2)
  rw [div_eq_mul_inv, mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  calc _ ≤ R ^ N 0 * R ^ N 1 * R ^ N 2 *
          (‖q‖ ^ ((N 0) ^ 2) * ‖q‖ ^ ((N 1) ^ 2) * ‖q‖ ^ ((N 2) ^ 2)) * (C * C * C) := by gcongr
    _ = C ^ 3 * (R ^ N 0 * ‖q‖ ^ (N 0 ^ 2) * (R ^ N 1 * ‖q‖ ^ (N 1 ^ 2)) *
          (R ^ N 2 * ‖q‖ ^ (N 2 ^ 2))) := by ring

/-- Theorem `\ref{th:G3-general}` (`\eqref{eq:G3-general}`): transformation of the triple
$\mathbf{G}_3$ summation into a sum of two single $q$-series for $0 < \lVert q \rVert < 1$,
$z_2, z_3 \ne 0$, and nonvanishing $(-z_1 q; q^2)_\infty, (-z_1 q^2; q^2)_\infty \ne 0$. -/
theorem transform_G3_general {q z₁ z₂ z₃ : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0)
    (h1 : TauCeti.qPochhammerInf (-z₁ * q) (q ^ 2) ≠ 0)
    (h2 : TauCeti.qPochhammerInf (-z₁ * q ^ 2) (q ^ 2) ≠ 0) :
    (∑' N : Fin 3 → ℕ,
        z₁ ^ (N 0) * z₂ ^ (N 1) * z₃ ^ (N 2) * q ^ (quadFormG3 (N 0) (N 1) (N 2)) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 0) *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 1) *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 2))) =
      TauCeti.qPochhammerInf (-z₁ * q) (q ^ 2) *
        (∑' M : ℕ, z₂ ^ M * z₃ ^ M * q ^ (3 * M ^ 2) *
          TauCeti.qPochhammer (-z₂ * z₃⁻¹ * q) (q ^ 2) M *
          TauCeti.qPochhammer (-z₂⁻¹ * z₃ * q) (q ^ 2) M /
          (TauCeti.qPochhammer (-z₁ * q) (q ^ 2) M *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M))) +
      TauCeti.qPochhammerInf (-z₁ * q ^ 2) (q ^ 2) *
        (∑' M : ℕ, (z₂ + z₃) * z₂ ^ M * z₃ ^ M * q ^ (3 * M ^ 2 + 3 * M + 1) *
          TauCeti.qPochhammer (-z₂ * z₃⁻¹ * q ^ 2) (q ^ 2) M *
          TauCeti.qPochhammer (-z₂⁻¹ * z₃ * q ^ 2) (q ^ 2) M /
          (TauCeti.qPochhammer (-z₁ * q ^ 2) (q ^ 2) M *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M + 1))) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  let F : (Fin 3 → ℕ) → ℂ := fun N ↦
    z₁ ^ (N 0) * z₂ ^ (N 1) * z₃ ^ (N 2) * q ^ (quadFormG3 (N 0) (N 1) (N 2)) /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 0) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 1) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N 2))
  have hsum : Summable fun x : (ℕ × ℕ) × ℕ ↦ F (fin3Equiv.symm x) :=
    fin3Equiv.symm.summable_iff.mpr (summable_transform_G3_lhs hq z₁ z₂ z₃)
  change (∑' N : Fin 3 → ℕ, F N) = _
  rw [← fin3Equiv.symm.tsum_eq, hsum.tsum_prod' hsum.prod_factor]
  have hinner : ∀ p : ℕ × ℕ,
      (∑' N₀ : ℕ, F (fin3Equiv.symm (p, N₀))) =
      TauCeti.qPochhammerInf (-z₁ * q ^ (p.1 + p.2 + 1)) (q ^ 2) *
        q ^ (Nat.choose (p.1 + p.2) 2 + (p.1 + p.2)) *
        (z₂ ^ p.1 * z₃ ^ p.2 * q ^ (Nat.choose p.1 2 + Nat.choose p.2 2) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2)) := fun p ↦ by
    have hpull :
        (∑' N₀ : ℕ, F (fin3Equiv.symm (p, N₀))) =
        (q ^ (Nat.choose (p.1 + p.2) 2 + (p.1 + p.2)) *
          (z₂ ^ p.1 * z₃ ^ p.2 * q ^ (Nat.choose p.1 2 + Nat.choose p.2 2) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1 *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2))) *
        (∑' N₀ : ℕ, (-1 : ℂ) ^ N₀ * (-z₁ * q ^ (p.1 + p.2 + 1)) ^ N₀ *
          (q ^ 2) ^ Nat.choose N₀ 2 / TauCeti.qPochhammer (q ^ 2) (q ^ 2) N₀) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun N₀ ↦ ?_
      change z₁ ^ (![N₀, p.1, p.2] 0) * z₂ ^ (![N₀, p.1, p.2] 1) * z₃ ^ (![N₀, p.1, p.2] 2) *
          q ^ quadFormG3 (![N₀, p.1, p.2] 0) (![N₀, p.1, p.2] 1) (![N₀, p.1, p.2] 2) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (![N₀, p.1, p.2] 0) *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (![N₀, p.1, p.2] 1) *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (![N₀, p.1, p.2] 2)) = _
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hexp : quadFormG3 N₀ p.1 p.2 =
          (Nat.choose (p.1 + p.2) 2 + (p.1 + p.2)) + (Nat.choose p.1 2 + Nat.choose p.2 2) +
            ((p.1 + p.2 + 1) * N₀ + 2 * Nat.choose N₀ 2) := by
        rw [quadFormG3_def]
        have h0 := two_mul_choose_two_add N₀
        have h1' := two_mul_choose_two_add p.1
        have h2' := two_mul_choose_two_add p.2
        have h12 := two_mul_choose_two_add (p.1 + p.2)
        zify at h0 h1' h2' h12 ⊢; nlinarith
      have hneg : (-1 : ℂ) ^ N₀ * (-z₁ * q ^ (p.1 + p.2 + 1)) ^ N₀ =
          z₁ ^ N₀ * q ^ ((p.1 + p.2 + 1) * N₀) := by
        rw [← mul_pow, show (-1 : ℂ) * (-z₁ * q ^ (p.1 + p.2 + 1)) =
          z₁ * q ^ (p.1 + p.2 + 1) by ring, mul_pow, ← pow_mul]
      rw [hexp, pow_add q ((Nat.choose (p.1 + p.2) 2 + (p.1 + p.2)) +
          (Nat.choose p.1 2 + Nat.choose p.2 2)),
        pow_add q (Nat.choose (p.1 + p.2) 2 + (p.1 + p.2)),
        pow_add q ((p.1 + p.2 + 1) * N₀), pow_mul q 2, hneg]; ring
    rw [hpull, ← euler_second_sum hq2 (-z₁ * q ^ (p.1 + p.2 + 1))]; ring
  have houter_sum : Summable fun p : ℕ × ℕ ↦
      TauCeti.qPochhammerInf (-z₁ * q ^ (p.1 + p.2 + 1)) (q ^ 2) *
        q ^ (Nat.choose (p.1 + p.2) 2 + (p.1 + p.2)) *
        (z₂ ^ p.1 * z₃ ^ p.2 * q ^ (Nat.choose p.1 2 + Nat.choose p.2 2) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2)) :=
    (summable_prod_tsum hsum).congr hinner
  rw [tsum_congr hinner]
  let S : ℕ → Finset (ℕ × ℕ) := fun M ↦
    (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter fun p ↦ p.1 + p.2 = M
  have hS : ∀ (p : ℕ × ℕ) (M : ℕ), p ∈ S M ↔ p.1 + p.2 = M := fun p M ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩
  have hM_sum := summable_finset_fiber houter_sum (fun p : ℕ × ℕ ↦ p.1 + p.2) S hS
  rw [tsum_eq_tsum_finset_fiber houter_sum (fun p : ℕ × ℕ ↦ p.1 + p.2) S hS]
  have hfiber_eq : ∀ M : ℕ,
      (∑ p ∈ S M,
        TauCeti.qPochhammerInf (-z₁ * q ^ (p.1 + p.2 + 1)) (q ^ 2) *
          q ^ (Nat.choose (p.1 + p.2) 2 + (p.1 + p.2)) *
          (z₂ ^ p.1 * z₃ ^ p.2 * q ^ (Nat.choose p.1 2 + Nat.choose p.2 2) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1 *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2))) =
      TauCeti.qPochhammerInf (-z₁ * q ^ (M + 1)) (q ^ 2) * q ^ (Nat.choose M 2 + M) *
        auxSeriesS M z₂ z₃ q := fun M ↦ by
    rw [auxSeriesS_eq_sum_pairs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(hS p M).mp hp]
  rw [tsum_congr hfiber_eq, tsum_nat_even_odd (hM_sum.congr hfiber_eq)]
  congr 1
  · rw [← tsum_mul_left]
    refine tsum_congr fun M ↦ ?_
    rw [auxSeriesS_two_mul_complex M hz₂ hz₃ hq0 hq,
      show -z₁ * q ^ (2 * M + 1) = (-z₁ * q) * (q ^ 2) ^ M by
        rw [pow_succ, ← pow_mul]; ring,
      qPochhammerInf_mul_pow_eq_div hq2 h1 M]
    have hexp : Nat.choose (2 * M) 2 + 2 * M + (M ^ 2 - M) = 3 * M ^ 2 := by
      have hc := two_mul_choose_two_add (2 * M)
      have hM : M ≤ M ^ 2 := Nat.le_self_pow two_ne_zero M
      zify [hM] at hc ⊢; nlinarith
    have hqpow : q ^ (Nat.choose (2 * M) 2 + 2 * M) * q ^ (M ^ 2 - M) = q ^ (3 * M ^ 2) := by
      rw [← pow_add, hexp]
    rw [show TauCeti.qPochhammerInf (-z₁ * q) (q ^ 2) / TauCeti.qPochhammer (-z₁ * q) (q ^ 2) M *
        q ^ (Nat.choose (2 * M) 2 + 2 * M) *
        (z₂ ^ M * z₃ ^ M * q ^ (M ^ 2 - M) *
          TauCeti.qPochhammer (-z₂ * z₃⁻¹ * q) (q ^ 2) M *
          TauCeti.qPochhammer (-z₂⁻¹ * z₃ * q) (q ^ 2) M /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M)) =
        TauCeti.qPochhammerInf (-z₁ * q) (q ^ 2) *
          (z₂ ^ M * z₃ ^ M * (q ^ (Nat.choose (2 * M) 2 + 2 * M) * q ^ (M ^ 2 - M)) *
            TauCeti.qPochhammer (-z₂ * z₃⁻¹ * q) (q ^ 2) M *
            TauCeti.qPochhammer (-z₂⁻¹ * z₃ * q) (q ^ 2) M /
            (TauCeti.qPochhammer (-z₁ * q) (q ^ 2) M *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M))) by ring, hqpow]
  · rw [← tsum_mul_left]
    refine tsum_congr fun M ↦ ?_
    rw [auxSeriesS_two_mul_add_one_complex M hz₂ hz₃ hq0 hq,
      show -z₁ * q ^ (2 * M + 1 + 1) = (-z₁ * q ^ 2) * (q ^ 2) ^ M by
        rw [pow_succ, pow_succ, ← pow_mul]; ring,
      qPochhammerInf_mul_pow_eq_div hq2 h2 M]
    have hexp : Nat.choose (2 * M + 1) 2 + (2 * M + 1) + M ^ 2 = 3 * M ^ 2 + 3 * M + 1 := by
      have hc := two_mul_choose_two_add (2 * M + 1)
      zify at hc ⊢; nlinarith
    have hqpow : q ^ (Nat.choose (2 * M + 1) 2 + (2 * M + 1)) * q ^ (M ^ 2) =
        q ^ (3 * M ^ 2 + 3 * M + 1) := by
      rw [← pow_add, hexp]
    rw [show TauCeti.qPochhammerInf (-z₁ * q ^ 2) (q ^ 2) /
          TauCeti.qPochhammer (-z₁ * q ^ 2) (q ^ 2) M *
        q ^ (Nat.choose (2 * M + 1) 2 + (2 * M + 1)) *
        ((z₂ + z₃) * z₂ ^ M * z₃ ^ M * q ^ (M ^ 2) *
          TauCeti.qPochhammer (-z₂ * z₃⁻¹ * q ^ 2) (q ^ 2) M *
          TauCeti.qPochhammer (-z₂⁻¹ * z₃ * q ^ 2) (q ^ 2) M /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M + 1)) =
        TauCeti.qPochhammerInf (-z₁ * q ^ 2) (q ^ 2) *
          ((z₂ + z₃) * z₂ ^ M * z₃ ^ M *
            (q ^ (Nat.choose (2 * M + 1) 2 + (2 * M + 1)) * q ^ (M ^ 2)) *
            TauCeti.qPochhammer (-z₂ * z₃⁻¹ * q ^ 2) (q ^ 2) M *
            TauCeti.qPochhammer (-z₂⁻¹ * z₃ * q ^ 2) (q ^ 2) M /
            (TauCeti.qPochhammer (-z₁ * q ^ 2) (q ^ 2) M *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * M + 1))) by ring, hqpow]

end TransformG3

/-! ### Theorem `\ref{th:VOA-z}` (`\eqref{eq:VOA-z-1}`) -/

section TransformVOAZ

private lemma norm_zpow_add_sub_le {z : ℂ} (hz : z ≠ 0) (a b c d : ℕ) :
    ‖z ^ ((a : ℤ) + b - c - d)‖ ≤ (max 1 (max ‖z‖ ‖z‖⁻¹)) ^ (a + b + c + d) := by
  let B : ℝ := max 1 (max ‖z‖ ‖z‖⁻¹)
  have hzB : ‖z‖ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hziB : ‖z‖⁻¹ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hrew : (a : ℤ) + b - c - d = ((a + b : ℕ) : ℤ) + (-((c + d : ℕ) : ℤ)) := by
    push_cast; ring
  rw [norm_zpow, hrew, zpow_add₀ (norm_ne_zero_iff.mpr hz), zpow_neg, zpow_natCast, zpow_natCast,
    ← inv_pow]
  calc ‖z‖ ^ (a + b) * (‖z‖⁻¹) ^ (c + d)
      ≤ B ^ (a + b) * B ^ (c + d) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzB _)
          (pow_le_pow_left₀ (by positivity) hziB _) (by positivity) (by positivity)
    _ = B ^ (a + b + c + d) := by rw [← pow_add]; congr 1; omega

/-- Absolute summability of the sextuple $\mathbf{G}_4$ series in Theorem `\ref{th:VOA-z}` for
$0 < \lVert q \rVert < 1$ and $z_1, z_2 \ne 0$. -/
theorem summable_transform_VOA_z_lhs {q z₁ z₂ : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (δ₁ δ₂ : ℕ) :
    Summable fun N : Fin 6 → ℕ ↦
      z₁ ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) *
        z₂ ^ ((N 1 : ℤ) + N 2 - N 4 - N 5) *
        q ^ ((quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) : ℤ) -
          2 * (δ₁ : ℤ) * ((N 3 : ℤ) + N 5) - 2 * (δ₂ : ℤ) * ((N 4 : ℤ) + N 5)) /
        (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)) := by
  obtain ⟨C, hC_nn, hC⟩ := norm_inv_qPochhammer_sq_le hq
  let B₁ : ℝ := max 1 (max ‖z₁‖ ‖z₁‖⁻¹)
  let B₂ : ℝ := max 1 (max ‖z₂‖ ‖z₂‖⁻¹)
  let Bq : ℝ := (‖q‖⁻¹) ^ (2 * (δ₁ + δ₂))
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hqi1 : 1 ≤ ‖q‖⁻¹ := (one_le_inv₀ hqpos).mpr hq.le
  have hB₁ : 1 ≤ B₁ := le_max_left _ _
  have hB₂ : 1 ≤ B₂ := le_max_left _ _
  let R : ℝ := B₁ * B₂ * Bq
  have hR_nn : 0 ≤ R := by dsimp [R, B₁, B₂, Bq]; positivity
  refine Summable.of_norm_bounded
    ((summable_fin6_prod (fun n ↦ by positivity) (summable_geom_sq hq hR_nn)).mul_left (C ^ 6))
    fun N ↦ ?_
  have hz1 : ‖z₁ ^ ((N 0 : ℤ) + N 2 - N 3 - N 5)‖ ≤ B₁ ^ (∑ i : Fin 6, N i) :=
    (norm_zpow_add_sub_le hz₁ (N 0) (N 2) (N 3) (N 5)).trans <|
      pow_le_pow_right₀ hB₁ (by rw [Fin.sum_univ_six]; omega)
  have hz2 : ‖z₂ ^ ((N 1 : ℤ) + N 2 - N 4 - N 5)‖ ≤ B₂ ^ (∑ i : Fin 6, N i) :=
    (norm_zpow_add_sub_le hz₂ (N 1) (N 2) (N 4) (N 5)).trans <|
      pow_le_pow_right₀ hB₂ (by rw [Fin.sum_univ_six]; omega)
  have hqpow :
      ‖q ^ ((quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) : ℤ) -
          2 * (δ₁ : ℤ) * ((N 3 : ℤ) + N 5) - 2 * (δ₂ : ℤ) * ((N 4 : ℤ) + N 5))‖ ≤
        (∏ i : Fin 6, ‖q‖ ^ ((N i) ^ 2)) * Bq ^ (∑ i : Fin 6, N i) := by
    have hrew : (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) : ℤ) -
        2 * (δ₁ : ℤ) * ((N 3 : ℤ) + N 5) - 2 * (δ₂ : ℤ) * ((N 4 : ℤ) + N 5) =
        (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) : ℤ) +
          -(((2 * δ₁ * (N 3 + N 5) + 2 * δ₂ * (N 4 + N 5) : ℕ) : ℤ)) := by
      push_cast; ring
    rw [norm_zpow, hrew, zpow_add₀ hqpos.ne', zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow]
    have h1 : ‖q‖ ^ quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) ≤
        ∏ i : Fin 6, ‖q‖ ^ ((N i) ^ 2) := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (sum_sq_le_quadFormG4 N)
    have h2 : (‖q‖⁻¹) ^ (2 * δ₁ * (N 3 + N 5) + 2 * δ₂ * (N 4 + N 5)) ≤
        Bq ^ (∑ i : Fin 6, N i) := by
      dsimp [Bq]; rw [← pow_mul]
      refine pow_le_pow_right₀ hqi1 ?_
      rw [Fin.sum_univ_six]; nlinarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hden : ‖(∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))⁻¹‖ ≤ C ^ 6 := by
    rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
    calc (∏ i : Fin 6, ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i)‖⁻¹)
        ≤ ∏ _ : Fin 6, C :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
            rw [← norm_inv]; exact hC (N i)
      _ = C ^ 6 := by simp
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul]
  calc _ ≤ B₁ ^ (∑ i : Fin 6, N i) * B₂ ^ (∑ i : Fin 6, N i) *
            ((∏ i : Fin 6, ‖q‖ ^ ((N i) ^ 2)) * Bq ^ (∑ i : Fin 6, N i)) * C ^ 6 := by gcongr
    _ = C ^ 6 * (R ^ (∑ i : Fin 6, N i) * ∏ i : Fin 6, ‖q‖ ^ ((N i) ^ 2)) := by
          dsimp [R]; rw [mul_pow, mul_pow]; ring
    _ = C ^ 6 * ∏ i : Fin 6, (R ^ (N i) * ‖q‖ ^ ((N i) ^ 2)) := by
          rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]

private def voaZMap (N : Fin 6 → ℕ) : (ℤ × ℤ) × (ℕ × ℕ) :=
  (((N 0 : ℤ) + N 2 - N 3 - N 5, (N 1 : ℤ) + N 2 - N 4 - N 5), (N 3 + N 5, N 4 + N 5))

private def voaZFiber (x : (ℤ × ℤ) × (ℕ × ℕ)) : Finset (Fin 6 → ℕ) :=
  if 0 ≤ x.1.1 + x.2.1 ∧ 0 ≤ x.1.2 + x.2.2 then
    let A₁ := (x.1.1 + x.2.1).toNat
    let A₂ := (x.1.2 + x.2.2).toNat
    (Finset.range (min A₁ A₂ + 1) ×ˢ Finset.range (min x.2.1 x.2.2 + 1)).image fun r ↦
      ![A₁ - r.1, A₂ - r.1, r.1, x.2.1 - r.2, x.2.2 - r.2, r.2]
  else ∅

private lemma mem_voaZFiber_iff (N : Fin 6 → ℕ) (x : (ℤ × ℤ) × (ℕ × ℕ)) :
    N ∈ voaZFiber x ↔ voaZMap N = x := by
  rcases x with ⟨⟨M₁, M₂⟩, ⟨M₃, M₄⟩⟩
  dsimp only [voaZFiber, voaZMap]
  split_ifs with h
  · rcases h with ⟨h1, h2⟩
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨n₃, n₆⟩, ⟨hn₃, hn₆⟩, rfl⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ext <;> dsimp <;> omega
    · intro hN
      have h1' : (N 0 : ℤ) + N 2 - N 3 - N 5 = M₁ := congrArg (fun t ↦ t.1.1) hN
      have h2' : (N 1 : ℤ) + N 2 - N 4 - N 5 = M₂ := congrArg (fun t ↦ t.1.2) hN
      have h3' : N 3 + N 5 = M₃ := congrArg (fun t ↦ t.2.1) hN
      have h4' : N 4 + N 5 = M₄ := congrArg (fun t ↦ t.2.2) hN
      refine ⟨(N 2, N 5), ⟨by omega, by omega⟩, ?_⟩
      funext i; fin_cases i <;> simp <;> omega
  · simp only [Finset.notMem_empty, false_iff]
    intro hN
    have h1' : (N 0 : ℤ) + N 2 - N 3 - N 5 = M₁ := congrArg (fun t ↦ t.1.1) hN
    have h2' : (N 1 : ℤ) + N 2 - N 4 - N 5 = M₂ := congrArg (fun t ↦ t.1.2) hN
    have h3' : N 3 + N 5 = M₃ := congrArg (fun t ↦ t.2.1) hN
    have h4' : N 4 + N 5 = M₄ := congrArg (fun t ↦ t.2.2) hN
    exact h ⟨by omega, by omega⟩

private lemma quadFormG4_voaZ_eq {M₁ M₂ : ℤ} {M₃ M₄ A₁ A₂ n₃ n₆ δ₁ δ₂ : ℕ}
    (hA₁ : (A₁ : ℤ) = M₁ + M₃) (hA₂ : (A₂ : ℤ) = M₂ + M₄)
    (hn₃₁ : n₃ ≤ A₁) (hn₃₂ : n₃ ≤ A₂) (hn₆₁ : n₆ ≤ M₃) (hn₆₂ : n₆ ≤ M₄) :
    (quadFormG4 (A₁ - n₃) (A₂ - n₃) n₃ (M₃ - n₆) (M₄ - n₆) n₆ : ℤ) -
        2 * (δ₁ : ℤ) * (((M₃ - n₆ : ℕ) : ℤ) + n₆) -
        2 * (δ₂ : ℤ) * (((M₄ - n₆ : ℕ) : ℤ) + n₆) =
      (M₁ ^ 2 + M₂ ^ 2 - M₁ * M₂) +
        2 * ((M₃ : ℤ) ^ 2 + (M₃ : ℤ) * (M₁ - (δ₁ : ℤ))) +
        2 * ((M₄ : ℤ) ^ 2 + (M₄ : ℤ) * (M₂ - (δ₂ : ℤ))) +
        2 * ((A₁ : ℤ) * (A₂ : ℤ)) + 2 * ((M₃ : ℤ) * (M₄ : ℤ)) +
        2 * ((n₃ : ℤ) ^ 2 - ((A₁ : ℤ) + (A₂ : ℤ)) * (n₃ : ℤ)) +
        2 * ((n₆ : ℤ) ^ 2 - ((M₃ : ℤ) + (M₄ : ℤ)) * (n₆ : ℤ)) := by
  rw [quadFormG4_def]
  push_cast [Nat.cast_sub hn₃₁, Nat.cast_sub hn₃₂, Nat.cast_sub hn₆₁, Nat.cast_sub hn₆₂]
  rw [hA₁, hA₂]; ring

/-- Theorem `\ref{th:VOA-z}` (`\eqref{eq:VOA-z-1}`): transformation of the sextuple
$\mathbf{G}_4$ summation into a double bilateral theta sum for $0 < \lVert q \rVert < 1$,
$z_1, z_2 \ne 0$, and $\delta_1, \delta_2 \in \{0, 1\}$. -/
theorem transform_VOA_z {q z₁ z₂ : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) {δ₁ δ₂ : ℕ}
    (hδ₁ : δ₁ = 0 ∨ δ₁ = 1) (hδ₂ : δ₂ = 0 ∨ δ₂ = 1) :
    (∑' N : Fin 6 → ℕ,
        z₁ ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) *
        z₂ ^ ((N 1 : ℤ) + N 2 - N 4 - N 5) *
        q ^ ((quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) : ℤ) -
            2 * (δ₁ : ℤ) * ((N 3 : ℤ) + N 5) - 2 * (δ₂ : ℤ) * ((N 4 : ℤ) + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2)⁻¹ *
        ∑' p : ℤ × ℤ,
          z₁ ^ p.1 * z₂ ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2) *
            (1 + (δ₁ : ℂ) * q ^ (2 * p.1)) * (1 + (δ₂ : ℂ) * q ^ (2 * p.2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hsum := summable_transform_VOA_z_lhs hq0 hq hz₁ hz₂ δ₁ δ₂
  have hfib_sum := summable_finset_fiber hsum voaZMap voaZFiber mem_voaZFiber_iff
  rw [tsum_eq_tsum_finset_fiber hsum voaZMap voaZFiber mem_voaZFiber_iff,
    hfib_sum.tsum_prod' hfib_sum.prod_factor]
  have hfib_eval : ∀ (p : ℤ × ℤ) (m : ℕ × ℕ),
      (∑ N ∈ voaZFiber (p, m),
        z₁ ^ ((N 0 : ℤ) + N 2 - N 3 - N 5) *
          z₂ ^ ((N 1 : ℤ) + N 2 - N 4 - N 5) *
          q ^ ((quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) : ℤ) -
            2 * (δ₁ : ℤ) * ((N 3 : ℤ) + N 5) - 2 * (δ₂ : ℤ) * ((N 4 : ℤ) + N 5)) /
          (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N i))) =
      (z₁ ^ p.1 * z₂ ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2)) *
        (((q ^ 2) ^ ((m.1 : ℤ) ^ 2 + (m.1 : ℤ) * (p.1 - (δ₁ : ℤ))) *
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) m.1)⁻¹ *
            invQPochInt (q ^ 2) ((m.1 : ℤ) + p.1)) *
          ((q ^ 2) ^ ((m.2 : ℤ) ^ 2 + (m.2 : ℤ) * (p.2 - (δ₂ : ℤ))) *
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) m.2)⁻¹ *
            invQPochInt (q ^ 2) ((m.2 : ℤ) + p.2))) := fun p m ↦ by
    rcases p with ⟨M₁, M₂⟩; rcases m with ⟨M₃, M₄⟩
    dsimp only [voaZFiber]
    split_ifs with h
    · rcases h with ⟨h1, h2⟩
      set A₁ : ℕ := (M₁ + M₃).toNat
      set A₂ : ℕ := (M₂ + M₄).toNat
      have hA₁ : (A₁ : ℤ) = M₁ + M₃ := Int.toNat_of_nonneg h1
      have hA₂ : (A₂ : ℤ) = M₂ + M₄ := Int.toNat_of_nonneg h2
      have hinj : Set.InjOn
          (fun r : ℕ × ℕ ↦ ![A₁ - r.1, A₂ - r.1, r.1, M₃ - r.2, M₄ - r.2, r.2])
          ↑(Finset.range (min A₁ A₂ + 1) ×ˢ Finset.range (min M₃ M₄ + 1)) := by
        intro r₁ _ r₂ _ hEq
        have h2e := congrFun hEq 2
        have h5e := congrFun hEq 5
        simp only [Matrix.cons_val] at h2e h5e
        exact Prod.ext h2e h5e
      rw [Finset.sum_image hinj, Finset.sum_product]
      have hfactor :
          (∑ x ∈ Finset.range (min A₁ A₂ + 1), ∑ y ∈ Finset.range (min M₃ M₄ + 1),
            z₁ ^ ((![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 0 : ℤ) +
                ![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 2 -
                ![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 3 -
                ![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 5) *
              z₂ ^ ((![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 1 : ℤ) +
                ![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 2 -
                ![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 4 -
                ![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 5) *
              q ^ ((quadFormG4 (![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 0)
                (![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 1)
                (![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 2)
                (![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 3)
                (![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 4)
                (![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 5) : ℤ) -
                2 * (δ₁ : ℤ) * ((![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 3 : ℤ) +
                  ![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 5) -
                2 * (δ₂ : ℤ) * ((![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 4 : ℤ) +
                  ![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] 5)) /
              (∏ i : Fin 6, TauCeti.qPochhammer (q ^ 2) (q ^ 2)
                (![A₁ - x, A₂ - x, x, M₃ - y, M₄ - y, y] i))) =
          (z₁ ^ M₁ * z₂ ^ M₂ * q ^ (M₁ ^ 2 + M₂ ^ 2 - M₁ * M₂) *
            (q ^ 2) ^ ((M₃ : ℤ) ^ 2 + (M₃ : ℤ) * (M₁ - (δ₁ : ℤ))) *
            (q ^ 2) ^ ((M₄ : ℤ) ^ 2 + (M₄ : ℤ) * (M₂ - (δ₂ : ℤ))) *
            (q ^ 2) ^ ((A₁ : ℤ) * (A₂ : ℤ)) * (q ^ 2) ^ ((M₃ : ℤ) * (M₄ : ℤ))) *
          (∑ n₃ ∈ Finset.range (min A₁ A₂ + 1),
            (q ^ 2) ^ ((n₃ : ℤ) ^ 2 - ((A₁ : ℤ) + (A₂ : ℤ)) * (n₃ : ℤ)) /
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n₃ *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) (A₁ - n₃) *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) (A₂ - n₃))) *
          (∑ n₆ ∈ Finset.range (min M₃ M₄ + 1),
            (q ^ 2) ^ ((n₆ : ℤ) ^ 2 - ((M₃ : ℤ) + (M₄ : ℤ)) * (n₆ : ℤ)) /
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n₆ *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M₃ - n₆) *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M₄ - n₆))) := by
        rw [Finset.mul_sum (s := Finset.range (min A₁ A₂ + 1)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun n₃ hn₃ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₆ hn₆ ↦ ?_
        have hn₃_le : n₃ ≤ min A₁ A₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₃)
        have hn₆_le : n₆ ≤ min M₃ M₄ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₆)
        have hn₃₁ : n₃ ≤ A₁ := hn₃_le.trans (min_le_left _ _)
        have hn₃₂ : n₃ ≤ A₂ := hn₃_le.trans (min_le_right _ _)
        have hn₆₁ : n₆ ≤ M₃ := hn₆_le.trans (min_le_left _ _)
        have hn₆₂ : n₆ ≤ M₄ := hn₆_le.trans (min_le_right _ _)
        rw [Fin.prod_univ_six]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have he1 : ((A₁ - n₃ : ℕ) : ℤ) + n₃ - ((M₃ - n₆ : ℕ) : ℤ) - n₆ = M₁ := by omega
        have he2 : ((A₂ - n₃ : ℕ) : ℤ) + n₃ - ((M₄ - n₆ : ℕ) : ℤ) - n₆ = M₂ := by omega
        rw [he1, he2, quadFormG4_voaZ_eq hA₁ hA₂ hn₃₁ hn₃₂ hn₆₁ hn₆₂]
        simp only [zpow_add₀ hq0, ← zpow_natCast q 2, ← zpow_mul]
        ring_nf
      rw [hfactor, qChuVandermonde_special_of_norm_lt_one A₁ A₂ hq2_ne hq2,
        qChuVandermonde_special_of_norm_lt_one M₃ M₄ hq2_ne hq2]
      have hinv1 : invQPochInt (q ^ 2) ((M₃ : ℤ) + M₁) =
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) A₁)⁻¹ := by
        rw [add_comm (M₃ : ℤ) M₁, ← hA₁, invQPochInt_natCast]
      have hinv2 : invQPochInt (q ^ 2) ((M₄ : ℤ) + M₂) =
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) A₂)⁻¹ := by
        rw [add_comm (M₄ : ℤ) M₂, ← hA₂, invQPochInt_natCast]
      have hc1 : (q ^ 2) ^ ((A₁ : ℤ) * (A₂ : ℤ)) * (q ^ 2) ^ (-((A₁ : ℤ) * (A₂ : ℤ))) = 1 := by
        rw [← zpow_add₀ hq2_ne, add_neg_cancel, zpow_zero]
      have hc2 : (q ^ 2) ^ ((M₃ : ℤ) * (M₄ : ℤ)) * (q ^ 2) ^ (-((M₃ : ℤ) * (M₄ : ℤ))) = 1 := by
        rw [← zpow_add₀ hq2_ne, add_neg_cancel, zpow_zero]
      rw [hinv1, hinv2]
      calc _ = (z₁ ^ M₁ * z₂ ^ M₂ * q ^ (M₁ ^ 2 + M₂ ^ 2 - M₁ * M₂)) *
              (((q ^ 2) ^ ((A₁ : ℤ) * (A₂ : ℤ)) * (q ^ 2) ^ (-((A₁ : ℤ) * (A₂ : ℤ)))) *
                ((q ^ 2) ^ ((M₃ : ℤ) * (M₄ : ℤ)) * (q ^ 2) ^ (-((M₃ : ℤ) * (M₄ : ℤ))))) *
              (((q ^ 2) ^ ((M₃ : ℤ) ^ 2 + (M₃ : ℤ) * (M₁ - (δ₁ : ℤ))) *
                  (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M₃)⁻¹ *
                  (TauCeti.qPochhammer (q ^ 2) (q ^ 2) A₁)⁻¹) *
                ((q ^ 2) ^ ((M₄ : ℤ) ^ 2 + (M₄ : ℤ) * (M₂ - (δ₂ : ℤ))) *
                  (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M₄)⁻¹ *
                  (TauCeti.qPochhammer (q ^ 2) (q ^ 2) A₂)⁻¹)) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
        _ = _ := by rw [hc1, hc2, mul_one, mul_one]
    · rw [Finset.sum_empty]
      push Not at h
      by_cases h1 : 0 ≤ M₁ + M₃
      · have h2 : (M₄ : ℤ) + M₂ < 0 := by linarith [h h1]
        rw [invQPochInt_of_neg (q ^ 2) h2, mul_zero, mul_zero, mul_zero]
      · have h1' : (M₃ : ℤ) + M₁ < 0 := by linarith
        rw [invQPochInt_of_neg (q ^ 2) h1', mul_zero, zero_mul, mul_zero]
  rw [← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [tsum_congr (hfib_eval p), tsum_mul_left]
  have hprod_sum := summable_mul_of_summable_norm
    (summable_norm_qGauss_sq hq0 hq δ₁ p.1) (summable_norm_qGauss_sq hq0 hq δ₂ p.2)
  rw [hprod_sum.tsum_prod' hprod_sum.prod_factor]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right, qGauss_special hq2_ne hq2 hδ₁ p.1, qGauss_special hq2_ne hq2 hδ₂ p.2,
    ← zpow_natCast q 2, ← zpow_mul, ← zpow_mul]
  simp only [Nat.cast_ofNat, div_eq_mul_inv]
  ring

end TransformVOAZ

end Papers.arxiv_2403_03464
