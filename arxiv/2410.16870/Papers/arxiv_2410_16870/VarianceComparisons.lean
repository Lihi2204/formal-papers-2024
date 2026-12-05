module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Khellaf, Aurélien Bellet, Julie Josse,
   "Federated Causal Inference: Multi-Study ATE Estimation beyond Meta-Analysis",
   arXiv:2410.16870 (v1), https://arxiv.org/abs/2410.16870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16870.OptimalityAndFedAvg

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Variance Comparisons Across Homogeneous and Covariate-Shift Regimes

Formalization of the asymptotic variance comparisons, equality characterizations, strict-separation
criteria, and illustrative numerical examples of `arXiv:2410.16870v1`:

1. **Theorem 2 (`prop:metas_larger_var_than_pool`, `main_aistats.tex:1045-1080`,
   `appendix.tex:522-607`)**: $V_{\mathrm{pool}}^{\mathrm{hom}} \le V_{\mathrm{Meta\text{-}IVW}}
   \le V_{\mathrm{Meta\text{-}SW}}$ via exact concavity identities for $p \mapsto p(1-p)$ and
   $x \mapsto x / (\sigma^2 + a x)$ and inverse-variance optimality (`sum_sq_mul_ge_inv_sum_inv`),
   strict separation criteria, and the two $K = 2$ numerical examples (`appendix.tex:605-607`).
2. **Single-RCT special case (`subsec:one_rct_special_case`, `appendix.tex:609-655`)**:
   $V_{\mathrm{pool}}^{\mathrm{hom}} = V_{\mathrm{Meta\text{-}IVW}} = V_{\mathrm{Meta\text{-}SW}}$
   whenever $p_k = p_0$ for all studies $k$.
3. **Proposition 2 (`prop:1s_diff_means_var`, `main_aistats.tex:1189-1198`,
   `appendix.tex:726-783`)**: under covariate shift $(\mu_k, S_k)$, Loewner inverse convexity gives
   $V_{\mathrm{pool}}^{\mathrm{het}} \le V_{\mathrm{1S\text{-}SW}}^{\mathrm{het}}$ and the
   intercept-variance bound $1 + \bar\mu^{\mathsf{T}} S_{\mathrm{mix}}^{-1} \bar\mu \le \sum_k q_k
   (1 + \mu_k^{\mathsf{T}} S_k^{-1} \mu_k)$, with equal-means invariance ($\mu_k = \mu_0$) and the
   exact strict covariate-shift gap for constant $p_k = p_0$ and distinct means.
4. **Theorem 3 (`main_aistats.tex:1203-1207`)**: joint convexity of $(v, M) \mapsto v^{\mathsf{T}}
   M^{-1} v$ yields $V_{\mathrm{pool}}^{\mathrm{het}} \le V_{\mathrm{Meta\text{-}SW}}$ under
   arbitrary simultaneous covariate shift and heterogeneous $p_k$, equality when $p_k = p_0$, and
   the exact Mahalanobis shift decomposition $V_{\mathrm{pool}}^{\mathrm{hom}} \le
   V_{\mathrm{pool}}^{\mathrm{het}} \le V_{\mathrm{Meta\text{-}SW}}$.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators Matrix

namespace Papers.arxiv_2410_16870

/-! ### 1. Theorem 2: Asymptotic Variance Ordering in the Homogeneous Setting -/

section ConcavityIdentities

variable {κ : Type*} [Fintype κ]

/-- Exact variance identity for $p \mapsto p(1-p)$:
$p(1-p) - \sum_k \rho_k p_k (1-p_k) = \sum_k \rho_k (p_k - p)^2$ whenever $\sum_k \rho_k = 1$. -/
theorem pooledTreatProb_mul_one_sub_sub_sum {ρ p : κ → ℝ} (hρsum : ∑ k : κ, ρ k = 1) :
    pooledTreatProb ρ p * (1 - pooledTreatProb ρ p) - ∑ k : κ, ρ k * (p k * (1 - p k)) =
      ∑ k : κ, ρ k * (p k - pooledTreatProb ρ p) ^ 2 := by
  set pb : ℝ := pooledTreatProb ρ p
  have hL : pb * (1 - pb) - ∑ k : κ, ρ k * (p k * (1 - p k)) =
      (∑ k : κ, ρ k * (p k) ^ 2) - pb ^ 2 := by
    have hsplit : ∑ k : κ, ρ k * (p k * (1 - p k)) = pb - ∑ k : κ, ρ k * (p k) ^ 2 := by
      simp_rw [show ∀ k : κ, ρ k * (p k * (1 - p k)) = ρ k * p k - ρ k * (p k) ^ 2 from
        fun _ ↦ by ring, Finset.sum_sub_distrib]; rfl
    rw [hsplit]; ring
  have hR : ∑ k : κ, ρ k * (p k - pb) ^ 2 = (∑ k : κ, ρ k * (p k) ^ 2) - pb ^ 2 := by
    simp_rw [show ∀ k : κ, ρ k * (p k - pb) ^ 2 =
        ρ k * (p k) ^ 2 - 2 * pb * (ρ k * p k) + pb ^ 2 * ρ k from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hρsum]
    rw [show ∑ k : κ, ρ k * p k = pb from rfl]; ring
  rw [hL, hR]

/-- Concavity inequality for $p \mapsto p(1-p)$ (`appendix.tex:543-546`). -/
theorem sum_rho_mul_p_one_sub_le {ρ p : κ → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (hρsum : ∑ k : κ, ρ k = 1) :
    ∑ k : κ, ρ k * (p k * (1 - p k)) ≤ pooledTreatProb ρ p * (1 - pooledTreatProb ρ p) := by
  have hnn : 0 ≤ ∑ k : κ, ρ k * (p k - pooledTreatProb ρ p) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hρ k) (sq_nonneg _)
  linarith [pooledTreatProb_mul_one_sub_sub_sum (p := p) hρsum]

/-- Strict concavity of $p \mapsto p(1-p)$ when $\rho_k > 0$ and $p_k \ne p_l$ for some $k, l$. -/
theorem sum_rho_mul_p_one_sub_lt {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1)
    (hne : ∃ k l, p k ≠ p l) :
    ∑ k : κ, ρ k * (p k * (1 - p k)) < pooledTreatProb ρ p * (1 - pooledTreatProb ρ p) := by
  obtain ⟨k, l, hkl⟩ := hne
  obtain ⟨m, hm⟩ : ∃ m : κ, p m ≠ pooledTreatProb ρ p := by
    by_cases hkm : p k = pooledTreatProb ρ p
    · exact ⟨l, fun hlm ↦ hkl (hkm.trans hlm.symm)⟩
    · exact ⟨k, hkm⟩
  have hm_pos := mul_pos (hρ m) (sq_pos_of_ne_zero (sub_ne_zero.mpr hm))
  have hm_le := Finset.single_le_sum (f := fun i ↦ ρ i * (p i - pooledTreatProb ρ p) ^ 2)
    (fun i _ ↦ mul_nonneg (hρ i).le (sq_nonneg _)) (Finset.mem_univ m)
  linarith [pooledTreatProb_mul_one_sub_sub_sum (p := p) hρsum]

/-- Exact Jensen-gap identity for the concave function $x \mapsto x / (\sigma^2 + a x)$. -/
theorem div_add_sub_sum_rho_mul_div_add {ρ x : κ → ℝ} {σ a : ℝ} (hρsum : ∑ k : κ, ρ k = 1)
    (hDbar : σ ^ 2 + a * ∑ k : κ, ρ k * x k ≠ 0) (hDk : ∀ k, σ ^ 2 + a * x k ≠ 0) :
    (∑ k : κ, ρ k * x k) / (σ ^ 2 + a * ∑ k : κ, ρ k * x k) -
        ∑ k : κ, ρ k * (x k / (σ ^ 2 + a * x k)) =
      (a * σ ^ 2 / (σ ^ 2 + a * ∑ k : κ, ρ k * x k) ^ 2) *
        ∑ k : κ, ρ k * ((∑ l : κ, ρ l * x l) - x k) ^ 2 / (σ ^ 2 + a * x k) := by
  set xb : ℝ := ∑ k : κ, ρ k * x k
  set Db : ℝ := σ ^ 2 + a * xb
  have hzero : ∑ k : κ, ρ k * (σ ^ 2 * (xb - x k) / Db ^ 2) = 0 := by
    rw [show ∑ k : κ, ρ k * (σ ^ 2 * (xb - x k) / Db ^ 2) =
        (σ ^ 2 / Db ^ 2) * ∑ k : κ, (ρ k * xb - ρ k * x k) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hρsum, one_mul,
      show ∑ k : κ, ρ k * x k = xb from rfl, sub_self, mul_zero]
  have hLHS : xb / Db - ∑ k : κ, ρ k * (x k / (σ ^ 2 + a * x k)) =
      ∑ k : κ, ρ k * (xb / Db - x k / (σ ^ 2 + a * x k)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hρsum, one_mul]
  rw [hLHS, ← sub_zero (∑ k : κ, ρ k * (xb / Db - x k / (σ ^ 2 + a * x k))), ← hzero,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : xb / Db - x k / (σ ^ 2 + a * x k) =
      σ ^ 2 * (xb - x k) / (Db * (σ ^ 2 + a * x k)) := by
    rw [div_sub_div _ _ hDbar (hDk k),
      div_eq_div_iff (mul_ne_zero hDbar (hDk k)) (mul_ne_zero hDbar (hDk k))]
    dsimp only [Db]; ring
  have h2 : σ ^ 2 * (xb - x k) / (Db * (σ ^ 2 + a * x k)) - σ ^ 2 * (xb - x k) / Db ^ 2 =
      a * σ ^ 2 * (xb - x k) ^ 2 / (Db ^ 2 * (σ ^ 2 + a * x k)) := by
    have hne1 : Db * (σ ^ 2 + a * x k) ≠ 0 := mul_ne_zero hDbar (hDk k)
    have hne2 : Db ^ 2 ≠ 0 := pow_ne_zero 2 hDbar
    rw [div_sub_div _ _ hne1 hne2,
      div_eq_div_iff (mul_ne_zero hne1 hne2) (mul_ne_zero hne2 (hDk k))]
    dsimp only [Db]; ring
  rw [← mul_sub, h1, h2, mul_div_assoc', div_mul_div_comm]; ring

/-- Jensen's inequality for $x \mapsto x / (\sigma^2 + a x)$ (`appendix.tex:538`). -/
theorem sum_rho_mul_div_add_le {ρ x : κ → ℝ} {σ a : ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hx : ∀ k, 0 < x k) (hσ : 0 < σ) (ha : 0 ≤ a) :
    ∑ k : κ, ρ k * (x k / (σ ^ 2 + a * x k)) ≤
      (∑ k : κ, ρ k * x k) / (σ ^ 2 + a * ∑ k : κ, ρ k * x k) := by
  have hxb : 0 ≤ ∑ k : κ, ρ k * x k := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hρ k) (hx k).le
  have hDbar : 0 < σ ^ 2 + a * ∑ k : κ, ρ k * x k := by positivity
  have hDk : ∀ k, 0 < σ ^ 2 + a * x k := fun k ↦ by have := hx k; positivity
  have hgap := div_add_sub_sum_rho_mul_div_add hρsum hDbar.ne' (fun k ↦ (hDk k).ne')
  have hsum_nn : 0 ≤ ∑ k : κ, ρ k * ((∑ l : κ, ρ l * x l) - x k) ^ 2 / (σ ^ 2 + a * x k) :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg (hρ k) (sq_nonneg _)) (hDk k).le
  have hcoeff_nn : 0 ≤ a * σ ^ 2 / (σ ^ 2 + a * ∑ k : κ, ρ k * x k) ^ 2 := by positivity
  linarith [mul_nonneg hcoeff_nn hsum_nn]

end ConcavityIdentities

section Theorem2Homogeneous

private lemma aVarLocal_pos {γ : Type*} [Fintype γ] {σ p_k : ℝ} {S : Matrix γ γ ℝ} (hσ : 0 < σ)
    (hp0 : 0 < p_k) (hp1 : p_k < 1) (hS : S.PosSemidef) (dβ : γ → ℝ) :
    0 < aVarLocal σ p_k S dβ := by
  rw [aVarLocal_def]
  linarith [div_pos (sq_pos_of_pos hσ) (mul_pos hp0 (sub_pos.mpr hp1)), quadForm_nonneg hS dβ]

private lemma aVarMetaSW_eq_sum_sq_mul {κ γ : Type*} [Fintype κ] [Fintype γ] {σ : ℝ}
    {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (S : Matrix γ γ ℝ)
    (dβ : γ → ℝ) :
    aVarMetaSW σ ρ p S dβ = ∑ k : κ, (ρ k) ^ 2 * (aVarLocal σ (p k) S dβ / ρ k) := by
  rw [aVarMetaSW_def]
  simp_rw [show ∀ k : κ, (ρ k) ^ 2 * (aVarLocal σ (p k) S dβ / ρ k) =
      σ ^ 2 * (ρ k / (p k * (1 - p k))) + ρ k * quadForm S dβ from fun k ↦ by
    rw [aVarLocal_def]; field_simp [(hρ k).ne'],
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hρsum, one_mul]

private lemma aVarMetaIVW_eq_inv_sum_inv {κ γ : Type*} [Fintype κ] [Fintype γ] {σ : ℝ}
    {ρ p : κ → ℝ} (S : Matrix γ γ ℝ) (dβ : γ → ℝ) :
    aVarMetaIVW σ ρ p S dβ = (∑ k : κ, (aVarLocal σ (p k) S dβ / ρ k)⁻¹)⁻¹ := by
  rw [aVarMetaIVW_def]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [inv_div]

variable {κ γ : Type*} [Fintype κ] [Nonempty κ] [Fintype γ]

private lemma inv_sum_rho_div_aVarLocal_ge {σ : ℝ} {ρ p : κ → ℝ} {S : Matrix γ γ ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hσ : 0 < σ) (hS : S.PosSemidef) (dβ : γ → ℝ) :
    σ ^ 2 / (∑ k : κ, ρ k * (p k * (1 - p k))) + quadForm S dβ ≤ aVarMetaIVW σ ρ p S dβ := by
  let x : κ → ℝ := fun k ↦ p k * (1 - p k); let a : ℝ := quadForm S dβ
  have hx : ∀ k, 0 < x k := fun k ↦ mul_pos (hp0 k) (sub_pos.mpr (hp1 k))
  have ha : 0 ≤ a := quadForm_nonneg hS dβ
  have hxb : 0 < ∑ k : κ, ρ k * x k :=
    Finset.sum_pos (fun k _ ↦ mul_pos (hρ k) (hx k)) Finset.univ_nonempty
  have hD_eq : ∑ k : κ, ρ k / aVarLocal σ (p k) S dβ =
      ∑ k : κ, ρ k * (x k / (σ ^ 2 + a * x k)) := Finset.sum_congr rfl fun k _ ↦ by
    change ρ k / (σ ^ 2 / x k + a) = ρ k * (x k / (σ ^ 2 + a * x k))
    have hdk : 0 < σ ^ 2 + a * x k := by have := hx k; positivity
    have hloc : σ ^ 2 / x k + a ≠ 0 := (aVarLocal_pos hσ (hp0 k) (hp1 k) hS dβ).ne'
    field_simp [(hx k).ne', hdk.ne', hloc]
  have hD_pos : 0 < ∑ k : κ, ρ k / aVarLocal σ (p k) S dβ :=
    Finset.sum_pos (fun k _ ↦ div_pos (hρ k) (aVarLocal_pos hσ (hp0 k) (hp1 k) hS dβ))
      Finset.univ_nonempty
  have hinv : ((∑ k : κ, ρ k * x k) / (σ ^ 2 + a * ∑ k : κ, ρ k * x k))⁻¹ ≤
      aVarMetaIVW σ ρ p S dβ := by
    rw [aVarMetaIVW_def]
    exact inv_anti₀ hD_pos (hD_eq ▸ sum_rho_mul_div_add_le (fun k ↦ (hρ k).le) hρsum hx hσ ha)
  rwa [show ((∑ k : κ, ρ k * x k) / (σ ^ 2 + a * ∑ k : κ, ρ k * x k))⁻¹ =
      σ ^ 2 / (∑ k : κ, ρ k * x k) + a by field_simp [hxb.ne']] at hinv

/-- **Theorem 2 (Part 1)** (`prop:metas_larger_var_than_pool`, `appendix.tex:531-548`):
$V_{\mathrm{pool}}^{\mathrm{hom}} \le V_{\mathrm{Meta\text{-}IVW}}$. -/
theorem aVarPooledHomog_le_aVarMetaIVW {σ : ℝ} {ρ p : κ → ℝ} {S : Matrix γ γ ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hσ : 0 < σ) (hS : S.PosSemidef) (dβ : γ → ℝ) :
    aVarPooledHomog σ (pooledTreatProb ρ p) S dβ ≤ aVarMetaIVW σ ρ p S dβ := by
  have hxb : 0 < ∑ k : κ, ρ k * (p k * (1 - p k)) :=
    Finset.sum_pos (fun k _ ↦ mul_pos (hρ k) (mul_pos (hp0 k) (sub_pos.mpr (hp1 k))))
      Finset.univ_nonempty
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg σ) hxb
    (sum_rho_mul_p_one_sub_le (p := p) (fun k ↦ (hρ k).le) hρsum)
  rw [aVarPooledHomog_def]
  linarith [inv_sum_rho_div_aVarLocal_ge hρ hρsum hp0 hp1 hσ hS dβ]

/-- **Theorem 2 (Part 2)** (`prop:metas_larger_var_than_pool`, `appendix.tex:530`):
$V_{\mathrm{Meta\text{-}IVW}} \le V_{\mathrm{Meta\text{-}SW}}$. -/
theorem aVarMetaIVW_le_aVarMetaSW {σ : ℝ} {ρ p : κ → ℝ} {S : Matrix γ γ ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hσ : 0 < σ) (hS : S.PosSemidef) (dβ : γ → ℝ) :
    aVarMetaIVW σ ρ p S dβ ≤ aVarMetaSW σ ρ p S dβ := by
  rw [aVarMetaIVW_eq_inv_sum_inv, aVarMetaSW_eq_sum_sq_mul hρ hρsum]
  exact sum_sq_mul_ge_inv_sum_inv
    (fun k ↦ div_pos (aVarLocal_pos hσ (hp0 k) (hp1 k) hS dβ) (hρ k)) hρsum

/-- **Theorem 2** (`prop:metas_larger_var_than_pool`, `main_aistats.tex:1045-1054`,
`appendix.tex:522-601`): $V_{\mathrm{pool}}^{\mathrm{hom}} \le V_{\mathrm{Meta\text{-}IVW}} \le
V_{\mathrm{Meta\text{-}SW}}$. -/
theorem theorem2_homog_aVar_chain {σ : ℝ} {ρ p : κ → ℝ} {S : Matrix γ γ ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hσ : 0 < σ) (hS : S.PosSemidef) (dβ : γ → ℝ) :
    aVarPooledHomog σ (pooledTreatProb ρ p) S dβ ≤ aVarMetaIVW σ ρ p S dβ ∧
      aVarMetaIVW σ ρ p S dβ ≤ aVarMetaSW σ ρ p S dβ :=
  ⟨aVarPooledHomog_le_aVarMetaIVW hρ hρsum hp0 hp1 hσ hS dβ,
   aVarMetaIVW_le_aVarMetaSW hρ hρsum hp0 hp1 hσ hS dβ⟩

/-- Strict separation in Theorem 2 (`main_aistats.tex:1079`, `appendix.tex:605`):
$V_{\mathrm{pool}}^{\mathrm{hom}} < V_{\mathrm{Meta\text{-}IVW}}$ whenever $p_k \ne p_l$. -/
theorem aVarPooledHomog_lt_aVarMetaIVW {σ : ℝ} {ρ p : κ → ℝ} {S : Matrix γ γ ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hσ : 0 < σ) (hS : S.PosSemidef) (dβ : γ → ℝ) (hne : ∃ k l, p k ≠ p l) :
    aVarPooledHomog σ (pooledTreatProb ρ p) S dβ < aVarMetaIVW σ ρ p S dβ := by
  have hxb : 0 < ∑ k : κ, ρ k * (p k * (1 - p k)) :=
    Finset.sum_pos (fun k _ ↦ mul_pos (hρ k) (mul_pos (hp0 k) (sub_pos.mpr (hp1 k))))
      Finset.univ_nonempty
  have hdiv := div_lt_div_of_pos_left (sq_pos_of_pos hσ) hxb
    (sum_rho_mul_p_one_sub_lt hρ hρsum hne)
  rw [aVarPooledHomog_def]
  linarith [inv_sum_rho_div_aVarLocal_ge hρ hρsum hp0 hp1 hσ hS dβ]

/-- Strict separation between Meta-IVW and Meta-SW (`main_aistats.tex:1079`, `appendix.tex:606`):
$V_{\mathrm{Meta\text{-}IVW}} < V_{\mathrm{Meta\text{-}SW}}$ whenever
$\exists k\,l, p_k(1 - p_k) \ne p_l(1 - p_l)$. -/
theorem aVarMetaIVW_lt_aVarMetaSW {σ : ℝ} {ρ p : κ → ℝ} {S : Matrix γ γ ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hσ : 0 < σ) (hS : S.PosSemidef) (dβ : γ → ℝ)
    (hne : ∃ k l, p k * (1 - p k) ≠ p l * (1 - p l)) :
    aVarMetaIVW σ ρ p S dβ < aVarMetaSW σ ρ p S dβ := by
  refine lt_of_le_of_ne (aVarMetaIVW_le_aVarMetaSW hρ hρsum hp0 hp1 hσ hS dβ) fun heq ↦ ?_
  let v : κ → ℝ := fun k ↦ aVarLocal σ (p k) S dβ / ρ k
  have hv : ∀ k, 0 < v k := fun k ↦ div_pos (aVarLocal_pos hσ (hp0 k) (hp1 k) hS dβ) (hρ k)
  have hwt := (sum_sq_mul_eq_inv_sum_inv_iff hv hρsum).mp <| by
    rw [← aVarMetaSW_eq_sum_sq_mul hρ hρsum, ← aVarMetaIVW_eq_inv_sum_inv]; exact heq.symm
  set D : ℝ := ∑ m : κ, (v m)⁻¹
  have hD : 0 < D := Finset.sum_pos (fun m _ ↦ inv_pos.mpr (hv m)) Finset.univ_nonempty
  have hconst : ∀ m : κ, aVarLocal σ (p m) S dβ = D⁻¹ := fun m ↦ by
    have hm : ρ m = ρ m / aVarLocal σ (p m) S dβ / D := by
      have h0 : ρ m = (v m)⁻¹ / D := congr_fun hwt m
      simpa only [v, inv_div] using h0
    have hloc := (aVarLocal_pos hσ (hp0 m) (hp1 m) hS dβ).ne'
    have h1 : aVarLocal σ (p m) S dβ * D = 1 := mul_left_cancel₀ (hρ m).ne' <| by
      calc ρ m * (aVarLocal σ (p m) S dβ * D)
          = (ρ m / aVarLocal σ (p m) S dβ / D) * (aVarLocal σ (p m) S dβ * D) := by rw [← hm]
        _ = ρ m * 1 := by field_simp [hloc, hD.ne']
    exact eq_inv_of_mul_eq_one_left h1
  obtain ⟨k, l, hkl⟩ := hne
  have hdiv : σ ^ 2 / (p k * (1 - p k)) = σ ^ 2 / (p l * (1 - p l)) := by
    have hloc := (hconst k).trans (hconst l).symm
    rw [aVarLocal_def, aVarLocal_def] at hloc; linarith
  have hinv_eq : (p k * (1 - p k))⁻¹ = (p l * (1 - p l))⁻¹ :=
    mul_left_cancel₀ (sq_pos_of_pos hσ).ne' (by simpa [div_eq_mul_inv] using hdiv)
  exact hkl (inv_injective hinv_eq)

end Theorem2Homogeneous

/-- Illustrating numerical example 1 (`appendix.tex:605`): for $K = 2$,
$\rho = (1/2, 1/2)$, $p = (0.99, 0.01)$, $\sigma = 1$, and $\|\Delta\beta\|_S^2 = 10$,
$V_{\mathrm{Meta\text{-}IVW}} / V_{\mathrm{pool}}^{\mathrm{hom}} = 785 / 99 \approx 7.93$. -/
theorem example1_metaIVW_vs_pooled_ratio :
    let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let p : Fin 2 → ℝ := ![99 / 100, 1 / 100]
    let S : Matrix (Fin 1) (Fin 1) ℝ := (10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let dβ : Fin 1 → ℝ := fun _ ↦ 1
    let r := aVarMetaIVW 1 ρ p S dβ / aVarPooledHomog 1 (pooledTreatProb ρ p) S dβ
    r = 785 / 99 ∧ 7.9 < r ∧ r < 8.0 := by
  intro ρ p S dβ r
  have hr : r = 785 / 99 := by
    simp only [r, ρ, p, S, dβ, aVarMetaIVW_def, aVarPooledHomog_def, aVarLocal_def,
      pooledTreatProb_def, quadForm_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, dotProduct, mulVec, Fin.sum_univ_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul]
    norm_num
  refine ⟨hr, ?_, ?_⟩ <;> rw [hr] <;> norm_num

/-- Illustrating numerical example 2 (`appendix.tex:606`): for $K = 2$,
$\rho = (1/2, 1/2)$, $p = (0.99, 0.5)$, $\sigma = 1$, and $\|\Delta\beta\|_S^2 = 10$,
$V_{\mathrm{Meta\text{-}SW}} / V_{\mathrm{Meta\text{-}IVW}} = 195364 / 77715 \approx 2.514$. -/
theorem example2_metaSW_vs_metaIVW_ratio :
    let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let p : Fin 2 → ℝ := ![99 / 100, 1 / 2]
    let S : Matrix (Fin 1) (Fin 1) ℝ := (10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let dβ : Fin 1 → ℝ := fun _ ↦ 1
    let r := aVarMetaSW 1 ρ p S dβ / aVarMetaIVW 1 ρ p S dβ
    r = 195364 / 77715 ∧ 2.5 < r ∧ r < 2.52 := by
  intro ρ p S dβ r
  have hr : r = 195364 / 77715 := by
    simp only [r, ρ, p, S, dβ, aVarMetaSW_def, aVarMetaIVW_def, aVarLocal_def, quadForm_def,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, mulVec,
      Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    norm_num
  refine ⟨hr, ?_, ?_⟩ <;> rw [hr] <;> norm_num

/-! ### 2. Single-RCT Special Case ($p_k = p_0$) -/

section SingleRCTSpecialCase

variable {κ : Type*} [Fintype κ]

/-- When every study has the same treatment probability $p_k = p_0$, `pooledTreatProb ρ p = p₀`. -/
theorem pooledTreatProb_of_const_p {ρ p : κ → ℝ} {p₀ : ℝ} (hρsum : ∑ k : κ, ρ k = 1)
    (hp : ∀ k, p k = p₀) : pooledTreatProb ρ p = p₀ := by
  rw [pooledTreatProb_def]; simp_rw [hp, ← Finset.sum_mul, hρsum, one_mul]

variable {γ : Type*} [Fintype γ]

/-- Single-RCT equality (`subsec:one_rct_special_case`, `appendix.tex:635-641`):
when $p_k = p_0$ for all studies $k$, Meta-SW matches the pooled asymptotic variance. -/
theorem aVarMetaSW_eq_aVarPooledHomog_of_const_p (σ : ℝ) {ρ p : κ → ℝ} {p₀ : ℝ}
    (hρsum : ∑ k : κ, ρ k = 1) (hp : ∀ k, p k = p₀) (S : Matrix γ γ ℝ) (dβ : γ → ℝ) :
    aVarMetaSW σ ρ p S dβ = aVarPooledHomog σ (pooledTreatProb ρ p) S dβ := by
  rw [pooledTreatProb_of_const_p hρsum hp, aVarMetaSW_def, aVarPooledHomog_def]
  simp_rw [hp, ← Finset.sum_div, hρsum]; ring

/-- Single-RCT equality (`subsec:one_rct_special_case`, `appendix.tex:643-651`):
when $p_k = p_0$ for all studies $k$, Meta-IVW matches the pooled asymptotic variance. -/
theorem aVarMetaIVW_eq_aVarPooledHomog_of_const_p (σ : ℝ) {ρ p : κ → ℝ} {p₀ : ℝ}
    (hρsum : ∑ k : κ, ρ k = 1) (hp : ∀ k, p k = p₀) (S : Matrix γ γ ℝ) (dβ : γ → ℝ) :
    aVarMetaIVW σ ρ p S dβ = aVarPooledHomog σ (pooledTreatProb ρ p) S dβ := by
  rw [pooledTreatProb_of_const_p hρsum hp, aVarMetaIVW_def]
  simp_rw [hp, ← Finset.sum_div, hρsum, one_div, inv_inv]; rfl

/-- Combined single-RCT asymptotic variance equality (`appendix.tex:653-654`). -/
theorem single_rct_aVar_eq (σ : ℝ) {ρ p : κ → ℝ} {p₀ : ℝ} (hρsum : ∑ k : κ, ρ k = 1)
    (hp : ∀ k, p k = p₀) (S : Matrix γ γ ℝ) (dβ : γ → ℝ) :
    aVarPooledHomog σ p₀ S dβ = aVarMetaIVW σ ρ p S dβ ∧
      aVarMetaIVW σ ρ p S dβ = aVarMetaSW σ ρ p S dβ := by
  have hpbar := pooledTreatProb_of_const_p hρsum hp
  have hIVW := aVarMetaIVW_eq_aVarPooledHomog_of_const_p σ hρsum hp S dβ
  have hSW := aVarMetaSW_eq_aVarPooledHomog_of_const_p σ hρsum hp S dβ
  rw [hpbar] at hIVW hSW
  exact ⟨hIVW.symm, hIVW.trans hSW.symm⟩

end SingleRCTSpecialCase

/-! ### 3. Proposition 2: Covariate-Shift Dominance over One-Shot SW -/

section CovariateShiftHelpers

private lemma armProb_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (w : Bool) : 0 < armProb p w := by
  cases w with | true => exact hp0 | false => exact sub_pos.mpr hp1

private lemma armProb_pooledTreatProb_pos {κ : Type*} [Fintype κ] [Nonempty κ] {ρ p : κ → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (w : Bool) : 0 < armProb (pooledTreatProb ρ p) w :=
  armProb_pos (pooledTreatProb_pos hρ hp0) (pooledTreatProb_lt_one hρ hρsum hp1) w

private lemma dotProduct_sum_smul_mulVec {κ α : Type*} [Fintype κ] [Fintype α]
    (q : κ → ℝ) (M : κ → Matrix α α ℝ) (v : α → ℝ) :
    v ⬝ᵥ ((∑ k : κ, q k • M k) *ᵥ v) = ∑ k : κ, q k * (v ⬝ᵥ (M k *ᵥ v)) := by
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private lemma mixtureMean_of_const {κ γ : Type*} [Fintype κ] {q : κ → ℝ}
    (hqsum : ∑ k : κ, q k = 1) {μ : κ → γ → ℝ} {μ₀ : γ → ℝ} (hμ : ∀ k, μ k = μ₀) :
    mixtureMean q μ = μ₀ := by
  ext j; simp_rw [mixtureMean_apply, hμ, ← Finset.sum_mul, hqsum, one_mul]

private lemma betweenStudyCov_of_const {κ γ : Type*} [Fintype κ] {q : κ → ℝ}
    (hqsum : ∑ k : κ, q k = 1) {μ : κ → γ → ℝ} {μ₀ : γ → ℝ} (hμ : ∀ k, μ k = μ₀) :
    betweenStudyCov q μ = 0 := by
  ext i j
  simp [betweenStudyCov_def, mixtureMean_of_const hqsum hμ, hμ, Matrix.sum_apply]

private lemma armStudyWeight_of_const_p {κ : Type*} [Fintype κ] {ρ p : κ → ℝ} {p₀ : ℝ}
    (hρsum : ∑ k : κ, ρ k = 1) (hp : ∀ k, p k = p₀) (hp0 : 0 < p₀) (hp1 : p₀ < 1) (w : Bool) :
    armStudyWeight ρ p w = ρ := by
  ext k
  rw [armStudyWeight_def, hp k, pooledTreatProb_of_const_p hρsum hp]
  exact mul_div_cancel_right₀ (ρ k) (armProb_pos hp0 hp1 w).ne'

private lemma mixtureCov_posDef_of_nonneg {κ γ : Type*} [Fintype κ] [Finite γ] {q : κ → ℝ}
    (hq : ∀ k, 0 ≤ q k) (hqsum : ∑ k : κ, q k = 1) (μ : κ → γ → ℝ) {S : κ → Matrix γ γ ℝ}
    (hS : ∀ k, (S k).PosDef) : (mixtureCov q μ S).PosDef := by
  classical
  have hpos : ∃ k₀ : κ, 0 < q k₀ := by
    by_contra hall; push Not at hall
    have h0 : ∑ k : κ, q k = 0 := Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) (hq k)
    linarith
  obtain ⟨k₀, hk₀⟩ := hpos
  rw [mixtureCov_def, withinStudyCov_def]
  have hwithin : (∑ k : κ, q k • S k).PosDef := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    exact ((hS k₀).smul hk₀).add_posSemidef <|
      posSemidef_finset_sum fun k _ ↦ (hS k).posSemidef.smul (hq k)
  exact hwithin.add_posSemidef (betweenStudyCov_posSemidef hq μ)

/-- Intercept-variance dominance under covariate shift (`appendix.tex:763-775`): specializing
Loewner inverse convexity of $A(\mu, S)^{-1}$ to $v = (1, 0)$ yields
$1 + \bar\mu^{\mathsf{T}} S_{\mathrm{mix}}^{-1} \bar\mu
\le \sum_k q_k (1 + \mu_k^{\mathsf{T}} S_k^{-1} \mu_k)$. -/
theorem interceptVar_mixture_le_sum {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq γ]
    {q : κ → ℝ} (hq : ∀ k, 0 ≤ q k) (hqsum : ∑ k : κ, q k = 1) (μ : κ → γ → ℝ)
    {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef) :
    1 + mixtureMean q μ ⬝ᵥ ((mixtureCov q μ S)⁻¹ *ᵥ mixtureMean q μ) ≤
      ∑ k : κ, q k * (1 + μ k ⬝ᵥ ((S k)⁻¹ *ᵥ μ k)) := by
  have hparam : ∀ (m : γ → ℝ) {M : Matrix γ γ ℝ}, M.PosDef →
      paramVec 1 0 ⬝ᵥ ((augmentedSecondMomentMatrix m M)⁻¹ *ᵥ paramVec 1 0) =
        1 + m ⬝ᵥ (M⁻¹ *ᵥ m) := fun m M hM ↦ by
    have h0 : paramVec (1 : ℝ) (0 : γ → ℝ) = augmentVec 0 := by ext o; cases o <;> rfl
    rw [h0, dotProduct_augmentedSecondMomentMatrix_inv m 0 hM, zero_sub, Matrix.mulVec_neg,
      neg_dotProduct, dotProduct_neg, neg_neg]
  have hq_nn := quadForm_nonneg (posDef_inv_loewner_convex hq hqsum
    (fun k ↦ augmentedSecondMomentMatrix_posDef (μ k) (hS k))) (paramVec 1 0)
  rw [quadForm_def, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sum_smul_mulVec,
    sum_augmentedSecondMomentMatrix_eq hqsum μ S,
    hparam _ (mixtureCov_posDef_of_nonneg hq hqsum μ hS)] at hq_nn
  have hsum : ∑ k : κ, q k * (paramVec 1 0 ⬝ᵥ
        ((augmentedSecondMomentMatrix (μ k) (S k))⁻¹ *ᵥ paramVec 1 0)) =
      ∑ k : κ, q k * (1 + μ k ⬝ᵥ ((S k)⁻¹ *ᵥ μ k)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hparam (μ k) (hS k)]
  linarith

end CovariateShiftHelpers

section Proposition2AndTheorem3

variable {κ γ : Type*} [Fintype κ] [Nonempty κ] [Fintype γ] [DecidableEq γ]

private lemma dotProduct_arm_pooled_inv_eq {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (μ : κ → γ → ℝ)
    {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef) (w : Bool) :
    augmentVec (mixtureMean ρ μ) ⬝ᵥ
      ((∑ k : κ, armStudyWeight ρ p w k • augmentedSecondMomentMatrix (μ k) (S k))⁻¹ *ᵥ
        augmentVec (mixtureMean ρ μ)) =
      1 + (mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p w) μ) ⬝ᵥ
        ((mixtureCov (armStudyWeight ρ p w) μ S)⁻¹ *ᵥ
          (mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p w) μ)) := by
  rw [sum_augmentedSecondMomentMatrix_eq (sum_armStudyWeight hρ hρsum hp0 hp1 w) μ S]
  exact dotProduct_augmentedSecondMomentMatrix_inv _ _
    (mixtureCov_posDef (armStudyWeight_pos hρ hρsum hp0 hp1 w) μ hS)

/-- Arm-level matrix dominance under covariate shift: for every $v \in \mathbb{R}^{1+d}$ and
arm $w$, $v^{\mathsf{T}} (\sum_k \rho_k^{(w)} A(\mu_k, S_k))^{-1} v \le
\sum_k \rho_k^{(w)} v^{\mathsf{T}} A(\mu_k, S_k)^{-1} v$. -/
theorem dotProduct_arm_pooled_inv_le_sum {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (μ : κ → γ → ℝ)
    {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef) (w : Bool) (v : Option γ → ℝ) :
    v ⬝ᵥ ((∑ k : κ, armStudyWeight ρ p w k • augmentedSecondMomentMatrix (μ k) (S k))⁻¹ *ᵥ v) ≤
      ∑ k : κ, armStudyWeight ρ p w k *
        (v ⬝ᵥ ((augmentedSecondMomentMatrix (μ k) (S k))⁻¹ *ᵥ v)) := by
  have hq := quadForm_nonneg (posDef_inv_loewner_convex (w := armStudyWeight ρ p w)
    (M := fun k ↦ augmentedSecondMomentMatrix (μ k) (S k))
    (fun k ↦ (armStudyWeight_pos hρ hρsum hp0 hp1 w k).le)
    (sum_armStudyWeight hρ hρsum hp0 hp1 w)
    (fun k ↦ augmentedSecondMomentMatrix_posDef (μ k) (hS k))) v
  rw [quadForm_def, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sum_smul_mulVec] at hq
  linarith

/-- **Proposition 2** (`prop:1s_diff_means_var`, `main_aistats.tex:1189-1198`,
`appendix.tex:726-783`): under arbitrary covariate shift $(\mu_k, S_k)$ and $p_k \in (0, 1)$,
$V_{\mathrm{pool}}^{\mathrm{het}} \le V_{\mathrm{1S\text{-}SW}}^{\mathrm{het}}$. -/
theorem aVarPooledHetero_le_aVarOneShotSWHetero (σ : ℝ) {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (μ : κ → γ → ℝ)
    {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef) (dβ : γ → ℝ) :
    aVarPooledHetero σ ρ p μ S dβ ≤ aVarOneShotSWHetero σ ρ p μ S dβ := by
  rw [aVarPooledHetero_def, aVarOneShotSWHetero_def,
    dotProduct_sum_smul_mulVec, dotProduct_sum_smul_mulVec]
  linarith [mul_le_mul_of_nonneg_left (dotProduct_arm_pooled_inv_le_sum hρ hρsum hp0 hp1 μ hS true
      (augmentVec (mixtureMean ρ μ))) (div_nonneg (sq_nonneg σ) (pooledTreatProb_pos hρ hp0).le),
    mul_le_mul_of_nonneg_left (dotProduct_arm_pooled_inv_le_sum hρ hρsum hp0 hp1 μ hS false
      (augmentVec (mixtureMean ρ μ)))
      (div_nonneg (sq_nonneg σ) (sub_pos.mpr (pooledTreatProb_lt_one hρ hρsum hp1)).le)]

/-- Exact Mahalanobis decomposition of `aVarPooledHetero` into the homogeneous pooled variance on
`mixtureCov ρ μ S` plus the two arm-specific covariate-shift Mahalanobis distance penalties. -/
theorem aVarPooledHetero_eq_homog_add_shift (σ : ℝ) {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (μ : κ → γ → ℝ)
    {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef) (dβ : γ → ℝ) :
    aVarPooledHetero σ ρ p μ S dβ =
      aVarPooledHomog σ (pooledTreatProb ρ p) (mixtureCov ρ μ S) dβ +
        (σ ^ 2 / pooledTreatProb ρ p) *
          ((mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p true) μ) ⬝ᵥ
            ((mixtureCov (armStudyWeight ρ p true) μ S)⁻¹ *ᵥ
              (mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p true) μ))) +
        (σ ^ 2 / (1 - pooledTreatProb ρ p)) *
          ((mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p false) μ) ⬝ᵥ
            ((mixtureCov (armStudyWeight ρ p false) μ S)⁻¹ *ᵥ
              (mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p false) μ))) := by
  rw [aVarPooledHetero_def, aVarPooledHomog_def,
    dotProduct_arm_pooled_inv_eq hρ hρsum hp0 hp1 μ hS true,
    dotProduct_arm_pooled_inv_eq hρ hρsum hp0 hp1 μ hS false]
  set qt := (mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p true) μ) ⬝ᵥ
    ((mixtureCov (armStudyWeight ρ p true) μ S)⁻¹ *ᵥ
      (mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p true) μ))
  set qf := (mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p false) μ) ⬝ᵥ
    ((mixtureCov (armStudyWeight ρ p false) μ S)⁻¹ *ᵥ
      (mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p false) μ))
  field_simp [(pooledTreatProb_pos hρ hp0).ne',
    (sub_pos.mpr (pooledTreatProb_lt_one hρ hρsum hp1)).ne']; ring

/-- Under equal covariate means $\mu_k = \mu_0$, $V_{\mathrm{pool}}^{\mathrm{het}}$ equals
$V_{\mathrm{pool}}^{\mathrm{hom}}$ on `withinStudyCov ρ S`. -/
theorem aVarPooledHetero_of_const_mean (σ : ℝ) {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) {μ : κ → γ → ℝ}
    {μ₀ : γ → ℝ} (hμ : ∀ k, μ k = μ₀) {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef)
    (dβ : γ → ℝ) :
    aVarPooledHetero σ ρ p μ S dβ =
      aVarPooledHomog σ (pooledTreatProb ρ p) (withinStudyCov ρ S) dβ := by
  rw [aVarPooledHetero_eq_homog_add_shift σ hρ hρsum hp0 hp1 μ hS dβ,
    mixtureMean_of_const hρsum hμ,
    mixtureMean_of_const (sum_armStudyWeight hρ hρsum hp0 hp1 true) hμ,
    mixtureMean_of_const (sum_armStudyWeight hρ hρsum hp0 hp1 false) hμ]
  simp_rw [sub_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero]
  rw [mixtureCov_def, betweenStudyCov_of_const hρsum hμ, add_zero]

/-- Under equal covariate means $\mu_k = \mu_0$, $V_{\mathrm{1S\text{-}SW}}^{\mathrm{het}}$ equals
$V_{\mathrm{pool}}^{\mathrm{hom}}$ on `withinStudyCov ρ S`. -/
theorem aVarOneShotSWHetero_of_const_mean (σ : ℝ) {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) {μ : κ → γ → ℝ}
    {μ₀ : γ → ℝ} (hμ : ∀ k, μ k = μ₀) {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef)
    (dβ : γ → ℝ) :
    aVarOneShotSWHetero σ ρ p μ S dβ =
      aVarPooledHomog σ (pooledTreatProb ρ p) (withinStudyCov ρ S) dβ := by
  rw [aVarOneShotSWHetero_def, aVarPooledHomog_def,
    dotProduct_sum_smul_mulVec, dotProduct_sum_smul_mulVec, mixtureMean_of_const hρsum hμ,
    mixtureCov_def, betweenStudyCov_of_const hρsum hμ, add_zero]
  simp_rw [show ∀ k : κ, augmentVec μ₀ ⬝ᵥ
      ((augmentedSecondMomentMatrix (μ k) (S k))⁻¹ *ᵥ augmentVec μ₀) = 1 from fun k ↦ by
    rw [hμ k]; exact dotProduct_augmentedSecondMomentMatrix_inv_self μ₀ (hS k),
    mul_one, sum_armStudyWeight hρ hρsum hp0 hp1 true, sum_armStudyWeight hρ hρsum hp0 hp1 false]
  field_simp [(pooledTreatProb_pos hρ hp0).ne',
    (sub_pos.mpr (pooledTreatProb_lt_one hρ hρsum hp1)).ne']; ring

/-- Equal-means invariance (`appendix.tex:780`): whenever all studies share a common covariate mean
$\mu_k = \mu_0$ (even with distinct $S_k$ and $p_k$),
$V_{\mathrm{pool}}^{\mathrm{het}} = V_{\mathrm{1S\text{-}SW}}^{\mathrm{het}}$. -/
theorem aVarPooledHetero_eq_aVarOneShotSWHetero_of_const_mean (σ : ℝ) {ρ p : κ → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    {μ : κ → γ → ℝ} {μ₀ : γ → ℝ} (hμ : ∀ k, μ k = μ₀) {S : κ → Matrix γ γ ℝ}
    (hS : ∀ k, (S k).PosDef) (dβ : γ → ℝ) :
    aVarPooledHetero σ ρ p μ S dβ = aVarOneShotSWHetero σ ρ p μ S dβ :=
  (aVarPooledHetero_of_const_mean σ hρ hρsum hp0 hp1 hμ hS dβ).trans
    (aVarOneShotSWHetero_of_const_mean σ hρ hρsum hp0 hp1 hμ hS dβ).symm

/-- Exact covariate-shift variance gap between 1S-SW and Pool when $p_k = p_0$. -/
theorem aVarOneShotSWHetero_sub_aVarPooledHetero_of_const_p (σ : ℝ) {ρ p : κ → ℝ} {p₀ : ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp : ∀ k, p k = p₀) (hp0 : 0 < p₀)
    (hp1 : p₀ < 1) (μ : κ → γ → ℝ) {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef)
    (dβ : γ → ℝ) :
    aVarOneShotSWHetero σ ρ p μ S dβ - aVarPooledHetero σ ρ p μ S dβ =
      (σ ^ 2 / (p₀ * (1 - p₀))) *
        ∑ k : κ, ρ k * ((mixtureMean ρ μ - μ k) ⬝ᵥ ((S k)⁻¹ *ᵥ (mixtureMean ρ μ - μ k))) := by
  have hp0' : ∀ k, 0 < p k := fun k ↦ by rw [hp k]; exact hp0
  have hp1' : ∀ k, p k < 1 := fun k ↦ by rw [hp k]; exact hp1
  rw [aVarOneShotSWHetero_def, aVarPooledHetero_eq_homog_add_shift σ hρ hρsum hp0' hp1' μ hS dβ,
    aVarPooledHomog_def, dotProduct_sum_smul_mulVec, dotProduct_sum_smul_mulVec,
    armStudyWeight_of_const_p hρsum hp hp0 hp1 true,
    armStudyWeight_of_const_p hρsum hp hp0 hp1 false, pooledTreatProb_of_const_p hρsum hp]
  simp_rw [sub_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero,
    show ∀ k : κ, ρ k * (augmentVec (mixtureMean ρ μ) ⬝ᵥ
        ((augmentedSecondMomentMatrix (μ k) (S k))⁻¹ *ᵥ augmentVec (mixtureMean ρ μ))) =
        ρ k + ρ k * ((mixtureMean ρ μ - μ k) ⬝ᵥ ((S k)⁻¹ *ᵥ (mixtureMean ρ μ - μ k))) from
      fun k ↦ by rw [dotProduct_augmentedSecondMomentMatrix_inv (μ k) _ (hS k)]; ring,
    Finset.sum_add_distrib, hρsum]
  field_simp [hp0.ne', (sub_pos.mpr hp1).ne']; ring

/-- Strict covariate-shift dominance of Pool over 1S-SW: when $p_k = p_0$, $\sigma > 0$, and
$\mu_k \ne \mu_l$ for some studies $k, l$,
$V_{\mathrm{pool}}^{\mathrm{het}} < V_{\mathrm{1S\text{-}SW}}^{\mathrm{het}}$. -/
theorem aVarPooledHetero_lt_aVarOneShotSWHetero_of_const_p_ne_mean {σ : ℝ} {ρ p : κ → ℝ} {p₀ : ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp : ∀ k, p k = p₀) (hp0 : 0 < p₀)
    (hp1 : p₀ < 1) (hσ : 0 < σ) {μ : κ → γ → ℝ} (hne : ∃ k l, μ k ≠ μ l)
    {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef) (dβ : γ → ℝ) :
    aVarPooledHetero σ ρ p μ S dβ < aVarOneShotSWHetero σ ρ p μ S dβ := by
  obtain ⟨k, l, hkl⟩ := hne
  obtain ⟨m, hm⟩ : ∃ m : κ, mixtureMean ρ μ - μ m ≠ 0 := by
    by_cases hkm : μ k = mixtureMean ρ μ
    · exact ⟨l, sub_ne_zero.mpr fun hlm ↦ hkl (hkm.trans hlm)⟩
    · exact ⟨k, sub_ne_zero.mpr fun h ↦ hkm h.symm⟩
  have hqm : 0 < (mixtureMean ρ μ - μ m) ⬝ᵥ ((S m)⁻¹ *ᵥ (mixtureMean ρ μ - μ m)) := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp (hS m).inv).2 hm
  have hm_le := Finset.single_le_sum
    (f := fun i ↦ ρ i * ((mixtureMean ρ μ - μ i) ⬝ᵥ ((S i)⁻¹ *ᵥ (mixtureMean ρ μ - μ i))))
    (fun i _ ↦ mul_nonneg (hρ i).le (quadForm_nonneg (hS i).inv.posSemidef _)) (Finset.mem_univ m)
  have hgap := aVarOneShotSWHetero_sub_aVarPooledHetero_of_const_p σ hρ hρsum hp hp0 hp1 μ hS dβ
  linarith [mul_pos (div_pos (sq_pos_of_pos hσ) (mul_pos hp0 (sub_pos.mpr hp1)))
    (lt_of_lt_of_le (mul_pos (hρ m) hqm) hm_le)]

/-! ### 4. Theorem 3: Covariate-Shift Dominance over Meta-SW and Shift Decomposition -/

private lemma inv_smul_of_posDef {α : Type*} [Fintype α] [DecidableEq α] {c : ℝ} (hc : c ≠ 0)
    {M : Matrix α α ℝ} (hM : M.PosDef) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hM_u := isUnit_det_of_posDef hM
  have hcM_u : IsUnit (c • M).det := by
    rw [Matrix.det_smul]; exact ((IsUnit.mk0 c hc).pow _).mul hM_u
  rw [← Matrix.mul_one (c • M)⁻¹, ← show (c • M) * (c⁻¹ • M⁻¹) = 1 by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        Matrix.mul_nonsing_inv M hM_u],
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hcM_u, Matrix.one_mul]

/-- Arm-level joint-convexity bound (`quadForm_inv_sum_le_of_posDef`):
$(p^{(w)})^{-1} \bar x^{\mathsf{T}} (\sum_k \rho_k^{(w)} A(\mu_k, S_k))^{-1} \bar x
\le \sum_k \rho_k / p_k^{(w)}$. -/
theorem arm_pooled_quadForm_le_metaSW {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (μ : κ → γ → ℝ)
    {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef) (w : Bool) :
    (armProb (pooledTreatProb ρ p) w)⁻¹ *
      (augmentVec (mixtureMean ρ μ) ⬝ᵥ
        ((∑ k : κ, armStudyWeight ρ p w k • augmentedSecondMomentMatrix (μ k) (S k))⁻¹ *ᵥ
          augmentVec (mixtureMean ρ μ))) ≤
      ∑ k : κ, ρ k / armProb (p k) w := by
  set pw : ℝ := armProb (pooledTreatProb ρ p) w
  have hpw : 0 < pw := armProb_pooledTreatProb_pos hρ hρsum hp0 hp1 w
  let c : κ → ℝ := fun k ↦ ρ k * armProb (p k) w
  have hc : ∀ k, 0 < c k := fun k ↦ mul_pos (hρ k) (armProb_pos (hp0 k) (hp1 k) w)
  let M : κ → Matrix (Option γ) (Option γ) ℝ :=
    fun k ↦ c k • augmentedSecondMomentMatrix (μ k) (S k)
  let v : κ → Option γ → ℝ := fun k ↦ ρ k • augmentVec (μ k)
  have hM : ∀ k, (M k).PosDef :=
    fun k ↦ (augmentedSecondMomentMatrix_posDef (μ k) (hS k)).smul (hc k)
  have hv_sum : ∑ k : κ, v k = augmentVec (mixtureMean ρ μ) := by
    ext o; cases o with | none => simp [v, hρsum] | some j => simp [v, Finset.sum_apply]
  have hA_pool_pd :
      (∑ k : κ, armStudyWeight ρ p w k • augmentedSecondMomentMatrix (μ k) (S k)).PosDef := by
    rw [sum_augmentedSecondMomentMatrix_eq (sum_armStudyWeight hρ hρsum hp0 hp1 w) μ S]
    exact augmentedSecondMomentMatrix_posDef _
      (mixtureCov_posDef (armStudyWeight_pos hρ hρsum hp0 hp1 w) μ hS)
  have hM_sum : ∑ k : κ, M k =
      pw • ∑ k : κ, armStudyWeight ρ p w k • augmentedSecondMomentMatrix (μ k) (S k) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [M]; rw [smul_smul, armStudyWeight_def]
    congr 1; exact (mul_div_cancel₀ (c k) hpw.ne').symm
  have hbound := quadForm_inv_sum_le_of_posDef hM v
  rw [hv_sum, hM_sum, inv_smul_of_posDef hpw.ne' hA_pool_pd, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul] at hbound
  refine hbound.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  dsimp only [v, M]
  rw [inv_smul_of_posDef (hc k).ne' (augmentedSecondMomentMatrix_posDef (μ k) (hS k)),
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_augmentedSecondMomentMatrix_inv_self (μ k) (hS k), mul_one]
  dsimp only [c]; field_simp [(hρ k).ne', (armProb_pos (hp0 k) (hp1 k) w).ne']

/-- **Theorem 3** (`main_aistats.tex:1203-1207`): under arbitrary simultaneous covariate shift
$(\mu_k, S_k)$ and heterogeneous treatment probabilities $p_k \in (0, 1)$,
$V_{\mathrm{pool}}^{\mathrm{het}} \le V_{\mathrm{Meta\text{-}SW}}(S_{\mathrm{total}})$. -/
theorem aVarPooledHetero_le_aVarMetaSW (σ : ℝ) {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (μ : κ → γ → ℝ)
    {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef) (dβ : γ → ℝ) :
    aVarPooledHetero σ ρ p μ S dβ ≤ aVarMetaSW σ ρ p (mixtureCov ρ μ S) dβ := by
  have htrue := mul_le_mul_of_nonneg_left
    (arm_pooled_quadForm_le_metaSW hρ hρsum hp0 hp1 μ hS true) (sq_nonneg σ)
  have hfalse := mul_le_mul_of_nonneg_left
    (arm_pooled_quadForm_le_metaSW hρ hρsum hp0 hp1 μ hS false) (sq_nonneg σ)
  simp only [armProb_true, armProb_false, ← mul_assoc, ← div_eq_mul_inv] at htrue hfalse
  have hsum : σ ^ 2 * (∑ k : κ, ρ k / p k) + σ ^ 2 * (∑ k : κ, ρ k / (1 - p k)) =
      σ ^ 2 * ∑ k : κ, ρ k / (p k * (1 - p k)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [(hp0 k).ne', (sub_pos.mpr (hp1 k)).ne']; ring
  rw [aVarPooledHetero_def, aVarMetaSW_def]; linarith

/-- Under constant treatment probability $p_k = p_0$ (even with arbitrary covariate shift
$\mu_k, S_k$), $V_{\mathrm{pool}}^{\mathrm{het}} = V_{\mathrm{Meta\text{-}SW}}$. -/
theorem aVarPooledHetero_eq_aVarMetaSW_of_const_p (σ : ℝ) {ρ p : κ → ℝ} {p₀ : ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp : ∀ k, p k = p₀) (hp0 : 0 < p₀)
    (hp1 : p₀ < 1) (μ : κ → γ → ℝ) {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef)
    (dβ : γ → ℝ) :
    aVarPooledHetero σ ρ p μ S dβ = aVarMetaSW σ ρ p (mixtureCov ρ μ S) dβ := by
  have hp0' : ∀ k, 0 < p k := fun k ↦ by rw [hp k]; exact hp0
  have hp1' : ∀ k, p k < 1 := fun k ↦ by rw [hp k]; exact hp1
  rw [aVarPooledHetero_eq_homog_add_shift σ hρ hρsum hp0' hp1' μ hS dβ,
    armStudyWeight_of_const_p hρsum hp hp0 hp1 true,
    armStudyWeight_of_const_p hρsum hp hp0 hp1 false]
  simp_rw [sub_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero]
  exact (aVarMetaSW_eq_aVarPooledHomog_of_const_p σ hρsum hp _ _).symm

/-- Lower bound from the Mahalanobis decomposition: covariate shift can only increase the pooled
asymptotic variance above the homogeneous pooled formula on `mixtureCov ρ μ S`. -/
theorem aVarPooledHomog_le_aVarPooledHetero (σ : ℝ) {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (μ : κ → γ → ℝ)
    {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef) (dβ : γ → ℝ) :
    aVarPooledHomog σ (pooledTreatProb ρ p) (mixtureCov ρ μ S) dβ ≤
      aVarPooledHetero σ ρ p μ S dβ := by
  rw [aVarPooledHetero_eq_homog_add_shift σ hρ hρsum hp0 hp1 μ hS dβ]
  have harm_nn : ∀ w : Bool, 0 ≤ (σ ^ 2 / armProb (pooledTreatProb ρ p) w) *
      ((mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p w) μ) ⬝ᵥ
        ((mixtureCov (armStudyWeight ρ p w) μ S)⁻¹ *ᵥ
          (mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p w) μ))) := fun w ↦
    mul_nonneg (div_nonneg (sq_nonneg σ) (armProb_pooledTreatProb_pos hρ hρsum hp0 hp1 w).le)
      (quadForm_nonneg
        (mixtureCov_posDef (armStudyWeight_pos hρ hρsum hp0 hp1 w) μ hS).inv.posSemidef _)
  have ht := harm_nn true; have hf := harm_nn false
  simp only [armProb_true, armProb_false] at ht hf; linarith

/-- Complete covariate-shift sandwich inequality:
$V_{\mathrm{pool}}^{\mathrm{hom}}(S_{\mathrm{total}}) \le V_{\mathrm{pool}}^{\mathrm{het}}
\le V_{\mathrm{Meta\text{-}SW}}(S_{\mathrm{total}})$. -/
theorem theorem3_hetero_aVar_chain (σ : ℝ) {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (μ : κ → γ → ℝ)
    {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef) (dβ : γ → ℝ) :
    aVarPooledHomog σ (pooledTreatProb ρ p) (mixtureCov ρ μ S) dβ ≤
        aVarPooledHetero σ ρ p μ S dβ ∧
      aVarPooledHetero σ ρ p μ S dβ ≤ aVarMetaSW σ ρ p (mixtureCov ρ μ S) dβ :=
  ⟨aVarPooledHomog_le_aVarPooledHetero σ hρ hρsum hp0 hp1 μ hS dβ,
   aVarPooledHetero_le_aVarMetaSW σ hρ hρsum hp0 hp1 μ hS dβ⟩

end Proposition2AndTheorem3

end Papers.arxiv_2410_16870
