module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2410_17958.Prelims

import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 6 (Part 2a): Gauss–Hankel Moment-Matching Gadgets and Smooth Inner Comparison

This module formalizes Propositions 32a, 32b, and 32c of Section 6.1.1
(`sections/two-sided-nonadaptive.tex:13-59`) of `arXiv:2410.17958`:

* **Proposition 32a (`prop:matchmoments`, `two-sided-nonadaptive.tex:18-26`)**:
  `prop_matchmoments` — for every odd $\ell \ge 1$, there exist $\mu > 0$ and a finitely supported
  probability measure $\nu_{\mathrm{yes}}$ on $(0, \infty)$ of support size at most $\ell$ matching
  the first $\ell$ moments of $N(\mu, 1)$.
* **Proposition 32b (`prop:negsupport`, `two-sided-nonadaptive.tex:28-36`)**:
  `prop_negsupport` — for every $\mu > 0$ and $\ell \in \mathbb{N}$, there exists a finitely
  supported probability measure $\nu_{\mathrm{no}}$ on $\mathbb{R}$ of support size at most
  $\ell + 1$ with $\nu_{\mathrm{no}}((-\infty, 0)) > 0$ matching the first $\ell$ moments of
  $N(\mu, 1)$.
* **Proposition 32c (`simplepro`, `two-sided-nonadaptive.tex:44-59`, [CDST15, Prop. 4.1])**:
  `prop_simplepro` — smooth inner-indicator comparison bound for
  $|\Pr[S \in \mathcal{A}] - \Pr[T \in \mathcal{A}]|$.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Polynomial
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Sum of two squares for nonnegative real polynomials and Gauss–Hankel quadrature -/

private theorem brahmagupta_poly (A₁ B₁ A₂ B₂ : ℝ[X]) :
    (A₁ ^ 2 + B₁ ^ 2) * (A₂ ^ 2 + B₂ ^ 2) =
      (A₁ * A₂ - B₁ * B₂) ^ 2 + (A₁ * B₂ + B₁ * A₂) ^ 2 := by
  ring

/-- Every real polynomial `F ∈ ℝ[X]` satisfying `∀ x : ℝ, 0 ≤ F.eval x` is a sum of two squares
`A ^ 2 + B ^ 2` in `ℝ[X]`, with `A.natDegree, B.natDegree ≤ F.natDegree / 2` whenever `F ≠ 0`. -/
private theorem exists_eq_add_sq_of_eval_nonneg :
    ∀ (n : ℕ) (F : ℝ[X]), F.natDegree ≤ n → (∀ x : ℝ, 0 ≤ F.eval x) →
      ∃ A B : ℝ[X], F = A ^ 2 + B ^ 2 ∧
        (F ≠ 0 → A.natDegree ≤ F.natDegree / 2 ∧ B.natDegree ≤ F.natDegree / 2)
  | n, F, hdeg, hnn => by
      rcases eq_or_ne F 0 with rfl | hF0
      · exact ⟨0, 0, by simp, fun h ↦ False.elim (h rfl)⟩
      rcases Nat.eq_zero_or_pos F.natDegree with hdeg0 | hdeg_pos
      · have hFc : F = C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        set c : ℝ := F.coeff 0
        have hc0 : 0 ≤ c := by
          have := hnn 0
          rwa [hFc, Polynomial.eval_C] at this
        refine ⟨C √c, 0, ?_, fun _ ↦ by simp⟩
        rw [hFc, sq, ← C_mul, Real.mul_self_sqrt hc0, zero_pow two_ne_zero, add_zero]
      · let Fℂ : ℂ[X] := F.map (algebraMap ℝ ℂ)
        have hdegℂ : 0 < Fℂ.degree := by
          rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
          exact Polynomial.natDegree_pos_iff_degree_pos.1 hdeg_pos
        obtain ⟨z, hz⟩ := Complex.exists_root hdegℂ
        have hzv : Polynomial.eval₂ (algebraMap ℝ ℂ) z F = 0 := by
          simpa [Fℂ, Polynomial.IsRoot, Polynomial.eval_map] using hz
        by_cases hzim : z.im = 0
        · set r : ℝ := z.re
          have hzeq : z = algebraMap ℝ ℂ r := Complex.ext rfl hzim
          have hFr : F.eval r = 0 := by
            rw [hzeq, Polynomial.eval₂_at_apply] at hzv
            exact (algebraMap ℝ ℂ).injective (by simpa using hzv)
          obtain ⟨F₁, hF₁⟩ := Polynomial.dvd_iff_isRoot.2 hFr
          have hF₁0 : F₁ ≠ 0 := fun h ↦ hF0 (by simp [hF₁, h])
          have hF₁r : F₁.eval r = 0 := by
            have hcont : Continuous (fun x : ℝ ↦ F₁.eval x) := F₁.continuous
            have hge : 0 ≤ F₁.eval r := by
              have hpos_seq : ∀ m : ℕ, 0 ≤ F₁.eval (r + 1 / ((m : ℝ) + 1)) := fun m ↦ by
                have hd : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
                have h := hnn (r + 1 / ((m : ℝ) + 1))
                rw [hF₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C, add_sub_cancel_left] at h
                exact nonneg_of_mul_nonneg_right h hd
              have htend : Tendsto (fun m : ℕ ↦ r + 1 / ((m : ℝ) + 1)) atTop (𝓝 r) := by
                simpa using tendsto_const_nhds.add
                  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              exact ge_of_tendsto (hcont.continuousAt.tendsto.comp htend)
                (Eventually.of_forall hpos_seq)
            have hle : F₁.eval r ≤ 0 := by
              have hneg_seq : ∀ m : ℕ, F₁.eval (r - 1 / ((m : ℝ) + 1)) ≤ 0 := fun m ↦ by
                have hd : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
                have h := hnn (r - 1 / ((m : ℝ) + 1))
                rw [hF₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C, sub_sub_cancel_left] at h
                by_contra! hgt
                have : (-(1 / ((m : ℝ) + 1))) * F₁.eval (r - 1 / ((m : ℝ) + 1)) < 0 :=
                  mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hgt
                linarith
              have htend : Tendsto (fun m : ℕ ↦ r - 1 / ((m : ℝ) + 1)) atTop (𝓝 r) := by
                simpa using tendsto_const_nhds.sub
                  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              exact le_of_tendsto (hcont.continuousAt.tendsto.comp htend)
                (Eventually.of_forall hneg_seq)
            exact le_antisymm hle hge
          obtain ⟨G, hG⟩ := Polynomial.dvd_iff_isRoot.2 hF₁r
          have hFG : F = (X - C r) ^ 2 * G := by rw [hF₁, hG, sq, mul_assoc]
          have hG0 : G ≠ 0 := fun h ↦ hF0 (by simp [hFG, h])
          have hG_nn : ∀ x : ℝ, 0 ≤ G.eval x := fun x ↦ by
            by_cases hxr : x = r
            · subst hxr
              have hpos_seq : ∀ m : ℕ, 0 ≤ G.eval (r + 1 / ((m : ℝ) + 1)) := fun m ↦ by
                have hd : 0 < (1 / ((m : ℝ) + 1)) ^ 2 := by positivity
                have h := hnn (r + 1 / ((m : ℝ) + 1))
                rw [hFG, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C, add_sub_cancel_left] at h
                exact nonneg_of_mul_nonneg_right h hd
              have htend : Tendsto (fun m : ℕ ↦ r + 1 / ((m : ℝ) + 1)) atTop (𝓝 r) := by
                simpa using tendsto_const_nhds.add
                  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              exact ge_of_tendsto (G.continuous.continuousAt.tendsto.comp htend)
                (Eventually.of_forall hpos_seq)
            · have hsq_pos : 0 < (x - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hxr)
              have h := hnn x
              rw [hFG, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_C] at h
              exact nonneg_of_mul_nonneg_right h hsq_pos
          have hdeg_lin : ((X - C r) ^ 2 : ℝ[X]).natDegree = 2 := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
          have hlin0 : ((X - C r) ^ 2 : ℝ[X]) ≠ 0 := pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r)
          have hFdeg_eq : F.natDegree = 2 + G.natDegree := by
            rw [hFG, Polynomial.natDegree_mul hlin0 hG0, hdeg_lin]
          obtain ⟨A₁, B₁, hG_eq, hAB_deg⟩ :=
            exists_eq_add_sq_of_eval_nonneg (n - 2) G (by omega) hG_nn
          obtain ⟨hA₁_deg, hB₁_deg⟩ := hAB_deg hG0
          refine ⟨(X - C r) * A₁, (X - C r) * B₁, ?_, fun _ ↦ ⟨?_, ?_⟩⟩
          · rw [hFG, hG_eq]; ring
          · rcases eq_or_ne A₁ 0 with rfl | hA₁0
            · simp
            · rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hA₁0,
                Polynomial.natDegree_X_sub_C]; omega
          · rcases eq_or_ne B₁ 0 with rfl | hB₁0
            · simp
            · rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hB₁0,
                Polynomial.natDegree_X_sub_C]; omega
        · set a : ℝ := z.re
          set b : ℝ := z.im
          let Q : ℝ[X] := (X - C a) ^ 2 + C (b ^ 2)
          have hQ_alt : Q = X ^ 2 + (-(C (2 * a) * X) + C (a ^ 2 + b ^ 2)) := by
            dsimp [Q]; simp only [map_pow, map_add, map_mul, map_ofNat]; ring
          have hQ_monic : Q.Monic := by
            rw [hQ_alt]
            refine Polynomial.monic_X_pow_add ?_
            calc (-(C (2 * a) * X) + C (a ^ 2 + b ^ 2)).degree
                ≤ max (-(C (2 * a) * X)).degree (C (a ^ 2 + b ^ 2)).degree :=
                  Polynomial.degree_add_le _ _
              _ < (2 : WithBot ℕ) := by
                  rw [max_lt_iff, Polynomial.degree_neg]
                  exact ⟨(Polynomial.degree_C_mul_X_le _).trans_lt (by decide),
                    (Polynomial.degree_C_le).trans_lt (by decide)⟩
          have hQ_deg : Q.natDegree = 2 := by
            have hd2 : (X ^ 2 : ℝ[X]).natDegree = 2 := Polynomial.natDegree_X_pow 2
            have hrem_deg : (-(C (2 * a) * X) + C (a ^ 2 + b ^ 2)).natDegree ≤ 1 := by
              refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
              · rw [Polynomial.natDegree_neg]
                exact (Polynomial.natDegree_C_mul_le (2 * a) X).trans (by simp)
              · rw [Polynomial.natDegree_C]
                exact Nat.zero_le 1
            rw [hQ_alt, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hd2]
          have hQz : Polynomial.eval₂ (algebraMap ℝ ℂ) z Q = 0 := by
            dsimp [Q]
            simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
              Polynomial.eval₂_X, Polynomial.eval₂_C]
            change (z - (a : ℂ)) ^ 2 + ((b ^ 2 : ℝ) : ℂ) = 0
            have hza : z - (a : ℂ) = (b : ℂ) * Complex.I := by
              apply Complex.ext <;> simp [a, b]
            rw [hza, mul_pow, Complex.I_sq]
            push_cast; ring
          let R : ℝ[X] := F %ₘ Q
          let G : ℝ[X] := F /ₘ Q
          have hdiv_eq : R + Q * G = F := Polynomial.modByMonic_add_div F Q
          have hR_zero : R = 0 := by
            by_contra hR_ne
            have hR_lt : R.natDegree < 2 := by
              have hlt := Polynomial.degree_modByMonic_lt F hQ_monic
              rw [Polynomial.degree_eq_natDegree hR_ne,
                Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_deg] at hlt
              exact WithBot.coe_lt_coe.1 hlt
            have hR_lin : R = C (R.coeff 0) + C (R.coeff 1) * X := by
              ext k
              simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X]
              rcases k with _ | _ | k
              · simp
              · simp
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < k + 2)]
                simp
            have hRz : Polynomial.eval₂ (algebraMap ℝ ℂ) z R = 0 := by
              have hev := congrArg (Polynomial.eval₂ (algebraMap ℝ ℂ) z) hdiv_eq
              rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQz, zero_mul, add_zero, hzv] at hev
              exact hev
            rw [hR_lin] at hRz
            simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
              Polynomial.eval₂_X] at hRz
            change (R.coeff 0 : ℂ) + (R.coeff 1 : ℂ) * z = 0 at hRz
            have him0 : R.coeff 1 * b = 0 := by
              have := congrArg Complex.im hRz
              simpa [b] using this
            have hr1 : R.coeff 1 = 0 := (mul_eq_zero.1 him0).resolve_right hzim
            have hr0 : R.coeff 0 = 0 := by
              have := congrArg Complex.re hRz
              simpa [hr1] using this
            rw [hr1, hr0, C_0, zero_mul, add_zero] at hR_lin
            exact hR_ne hR_lin
          have hFG : F = Q * G := by rw [← hdiv_eq, hR_zero, zero_add]
          have hG0 : G ≠ 0 := fun h ↦ hF0 (by simp [hFG, h])
          have hG_nn : ∀ x : ℝ, 0 ≤ G.eval x := fun x ↦ by
            have hQx_pos : 0 < Q.eval x := by
              dsimp [Q]
              simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_C]
              have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hzim
              linarith [sq_nonneg (x - a)]
            have h := hnn x
            rw [hFG, Polynomial.eval_mul] at h
            exact nonneg_of_mul_nonneg_right h hQx_pos
          have hFdeg_eq : F.natDegree = 2 + G.natDegree := by
            rw [hFG, Polynomial.natDegree_mul hQ_monic.ne_zero hG0, hQ_deg]
          obtain ⟨A₁, B₁, hG_eq, hAB_deg⟩ :=
            exists_eq_add_sq_of_eval_nonneg (n - 2) G (by omega) hG_nn
          obtain ⟨hA₁_deg, hB₁_deg⟩ := hAB_deg hG0
          have hQ_sos : Q = (X - C a) ^ 2 + (C b) ^ 2 := by dsimp [Q]; rw [C_pow]
          let A : ℝ[X] := (X - C a) * A₁ - C b * B₁
          let B : ℝ[X] := (X - C a) * B₁ + C b * A₁
          refine ⟨A, B, ?_, fun _ ↦ ⟨?_, ?_⟩⟩
          · rw [hFG, hQ_sos, hG_eq]
            exact brahmagupta_poly (X - C a) (C b) A₁ B₁
          · dsimp [A]
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
            · rcases eq_or_ne A₁ 0 with rfl | hA₁0
              · simp
              · rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hA₁0,
                  Polynomial.natDegree_X_sub_C]; omega
            · exact (Polynomial.natDegree_C_mul_le b B₁).trans (by omega)
          · dsimp [B]
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · rcases eq_or_ne B₁ 0 with rfl | hB₁0
              · simp
              · rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hB₁0,
                  Polynomial.natDegree_X_sub_C]; omega
            · exact (Polynomial.natDegree_C_mul_le b A₁).trans (by omega)

/-- Any monic real polynomial with no real roots is strictly positive everywhere on `ℝ`. -/
private theorem eval_pos_of_monic_of_forall_eval_ne_zero {H : ℝ[X]} (hm : H.Monic)
    (hne : ∀ x : ℝ, H.eval x ≠ 0) (x : ℝ) : 0 < H.eval x := by
  rcases Nat.eq_zero_or_pos H.natDegree with hd0 | hd_pos
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hm hd0]
    simp
  · let S : ℝ := ∑ i ∈ Finset.range H.natDegree, |H.coeff i|
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let R : ℝ := max (|x| + 1) (1 + S)
    have hR_ge1 : 1 ≤ R := le_trans (by linarith : (1 : ℝ) ≤ 1 + S) (le_max_right _ _)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
    have hHR_pos : 0 < H.eval R := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul]
      have hrem : |∑ i ∈ Finset.range H.natDegree, H.coeff i * R ^ i| ≤
          S * R ^ (H.natDegree - 1) := by
        calc |∑ i ∈ Finset.range H.natDegree, H.coeff i * R ^ i|
            ≤ ∑ i ∈ Finset.range H.natDegree, |H.coeff i * R ^ i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ Finset.range H.natDegree, |H.coeff i| * R ^ i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (pow_nonneg hR_pos.le i)]
          _ ≤ ∑ i ∈ Finset.range H.natDegree, |H.coeff i| * R ^ (H.natDegree - 1) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hR_ge1 (by have := Finset.mem_range.1 hi; omega))
                (abs_nonneg _)
          _ = S * R ^ (H.natDegree - 1) := (Finset.sum_mul _ _ _).symm
      have hpow_split : R ^ H.natDegree = R * R ^ (H.natDegree - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
      have hSR : (1 + S) * R ^ (H.natDegree - 1) ≤ R ^ H.natDegree := by
        rw [hpow_split]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hR_pos.le _)
      have hpow_pos : 0 < R ^ (H.natDegree - 1) := pow_pos hR_pos _
      linarith [(abs_le.1 hrem).1]
    by_contra! hx_le
    have hx_lt : H.eval x < 0 := lt_of_le_of_ne hx_le (hne x)
    have hmem0 : (0 : ℝ) ∈ Icc (H.eval x) (H.eval R) := ⟨hx_lt.le, hHR_pos.le⟩
    have hx_le_R : x ≤ R :=
      (le_abs_self x).trans ((by linarith : |x| ≤ |x| + 1).trans (le_max_left _ _))
    obtain ⟨c, _, hc0⟩ := intermediate_value_Icc hx_le_R H.continuous.continuousOn hmem0
    exact hne c hc0

/-- Odd-multiplicity real-root factorization of any monic real polynomial. -/
private theorem monic_odd_roots_factorization :
    ∀ (n : ℕ) (f : ℝ[X]), f.Monic → f.natDegree ≤ n →
      ∃ (S : Finset ℝ) (G : ℝ[X]), G.Monic ∧ (∀ x : ℝ, 0 ≤ G.eval x) ∧
        f = (∏ s ∈ S, (X - C s)) * G ∧ S.card + G.natDegree = f.natDegree
  | n, f, hfm, hdeg => by
      classical
      by_cases hroot : ∃ r : ℝ, f.eval r = 0
      · obtain ⟨r, hr⟩ := hroot
        obtain ⟨f₁, hf₁⟩ := Polynomial.dvd_iff_isRoot.2 hr
        have hf₁_monic : f₁.Monic :=
          Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C r) (hf₁ ▸ hfm)
        have hf_deg : f.natDegree = 1 + f₁.natDegree := by
          rw [hf₁, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hf₁_monic.ne_zero,
            Polynomial.natDegree_X_sub_C]
        obtain ⟨S₁, G₁, hG₁m, hG₁nn, hf₁_eq, hcard₁⟩ :=
          monic_odd_roots_factorization (n - 1) f₁ hf₁_monic (by omega)
        by_cases hrS : r ∈ S₁
        · refine ⟨S₁.erase r, (X - C r) ^ 2 * G₁,
            ((Polynomial.monic_X_sub_C r).pow 2).mul hG₁m, fun x ↦ ?_, ?_, ?_⟩
          · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]
            exact mul_nonneg (sq_nonneg _) (hG₁nn x)
          · rw [hf₁, hf₁_eq, ← Finset.mul_prod_erase S₁ (fun s ↦ X - C s) hrS]
            ring
          · have hdeg2 : ((X - C r) ^ 2 * G₁).natDegree = 2 + G₁.natDegree := by
              rw [Polynomial.natDegree_mul (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r))
                hG₁m.ne_zero, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
            have hce : (S₁.erase r).card + 1 = S₁.card := Finset.card_erase_add_one hrS
            omega
        · refine ⟨insert r S₁, G₁, hG₁m, hG₁nn, ?_, ?_⟩
          · rw [hf₁, hf₁_eq, Finset.prod_insert hrS, mul_assoc]
          · rw [Finset.card_insert_of_notMem hrS]; omega
      · push Not at hroot
        exact ⟨∅, f, hfm, fun x ↦ (eval_pos_of_monic_of_forall_eval_ne_zero hfm hroot x).le,
          by simp, by simp⟩

/-- Gram–Schmidt orthogonal polynomial sequence for a strictly positive Hankel functional `L`. -/
private noncomputable def hankelOrthPoly (L : ℝ[X] →ₗ[ℝ] ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | m + 1 =>
      let Pm := hankelOrthPoly L m
      X * Pm - ∑ j : Fin (m + 1),
        have : j.1 < m + 1 := j.2
        C (L (X * Pm * hankelOrthPoly L j.1) / L ((hankelOrthPoly L j.1) ^ 2)) *
          hankelOrthPoly L j.1

private theorem hankelOrthPoly_zero (L : ℝ[X] →ₗ[ℝ] ℝ) : hankelOrthPoly L 0 = 1 := by
  rw [hankelOrthPoly]

private theorem hankelOrthPoly_succ (L : ℝ[X] →ₗ[ℝ] ℝ) (m : ℕ) :
    hankelOrthPoly L (m + 1) =
      X * hankelOrthPoly L m - ∑ j ∈ Finset.range (m + 1),
        C (L (X * hankelOrthPoly L m * hankelOrthPoly L j) / L ((hankelOrthPoly L j) ^ 2)) *
          hankelOrthPoly L j := by
  conv_lhs => rw [hankelOrthPoly]
  rw [← Fin.sum_univ_eq_sum_range]

private theorem hankelOrthPoly_props {d : ℕ} {L : ℝ[X] →ₗ[ℝ] ℝ}
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ d → 0 < L (p ^ 2)) :
    ∀ m ≤ d, (hankelOrthPoly L m).Monic ∧ (hankelOrthPoly L m).natDegree = m ∧
      (∀ k < m, L (hankelOrthPoly L m * hankelOrthPoly L k) = 0)
  | 0, _ => by
      rw [hankelOrthPoly_zero]
      exact ⟨Polynomial.monic_one, Polynomial.natDegree_one, fun _ hk ↦ by omega⟩
  | m + 1, hm1 => by
      have ih_all : ∀ j ≤ m, (hankelOrthPoly L j).Monic ∧ (hankelOrthPoly L j).natDegree = j ∧
          (∀ k < j, L (hankelOrthPoly L j * hankelOrthPoly L k) = 0) :=
        fun j hj ↦ hankelOrthPoly_props hpos j (by omega)
      obtain ⟨hPm_mon, hPm_deg, _⟩ := ih_all m le_rfl
      set S_corr : ℝ[X] := ∑ j ∈ Finset.range (m + 1),
        C (L (X * hankelOrthPoly L m * hankelOrthPoly L j) / L ((hankelOrthPoly L j) ^ 2)) *
          hankelOrthPoly L j
      have hsucc : hankelOrthPoly L (m + 1) = X * hankelOrthPoly L m - S_corr :=
        hankelOrthPoly_succ L m
      have hXPm_mon : (X * hankelOrthPoly L m).Monic := Polynomial.monic_X.mul hPm_mon
      have hXPm_deg : (X * hankelOrthPoly L m).natDegree = m + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hPm_mon.ne_zero,
          Polynomial.natDegree_X, hPm_deg, add_comm]
      have hS_deg : S_corr.natDegree ≤ m := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        exact (Polynomial.natDegree_C_mul_le _ _).trans ((ih_all j hjm).2.1.le.trans hjm)
      have hdeg_lt : S_corr.degree < (X * hankelOrthPoly L m).degree := by
        rcases eq_or_ne S_corr 0 with hS0 | hS0
        · rw [hS0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hXPm_mon.ne_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hS0,
            Polynomial.degree_eq_natDegree hXPm_mon.ne_zero, hXPm_deg]
          exact WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le hS_deg)
      have hmon_next : (hankelOrthPoly L (m + 1)).Monic := by
        rw [hsucc]
        exact hXPm_mon.sub_of_left hdeg_lt
      have hdeg_next : (hankelOrthPoly L (m + 1)).natDegree = m + 1 := by
        rw [hsucc, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hXPm_deg]
      refine ⟨hmon_next, hdeg_next, fun k hk ↦ ?_⟩
      have hkm : k ≤ m := Nat.lt_succ_iff.1 hk
      rw [hsucc, sub_mul, map_sub]
      have hS_mul : S_corr * hankelOrthPoly L k =
          ∑ j ∈ Finset.range (m + 1),
            (L (X * hankelOrthPoly L m * hankelOrthPoly L j) / L ((hankelOrthPoly L j) ^ 2)) •
              (hankelOrthPoly L j * hankelOrthPoly L k) := by
        dsimp [S_corr]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.smul_eq_C_mul, mul_assoc]
      rw [hS_mul, map_sum]
      have hterm_eq : ∀ j ∈ Finset.range (m + 1),
          L ((L (X * hankelOrthPoly L m * hankelOrthPoly L j) / L ((hankelOrthPoly L j) ^ 2)) •
            (hankelOrthPoly L j * hankelOrthPoly L k)) =
            if j = k then L (X * hankelOrthPoly L m * hankelOrthPoly L k) else 0 := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [map_smul, smul_eq_mul]
        by_cases hjk : j = k
        · subst hjk
          have hPk_pos : 0 < L ((hankelOrthPoly L j) ^ 2) :=
            hpos _ (ih_all j hjm).1.ne_zero ((ih_all j hjm).2.1.le.trans (by omega))
          simp only [↓reduceIte, ← sq, div_mul_cancel₀ _ hPk_pos.ne']
        · simp only [hjk, ↓reduceIte]
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · rw [mul_comm (hankelOrthPoly L j), (ih_all k hkm).2.2 j hlt, mul_zero]
          · rw [(ih_all j hjm).2.2 k hgt, mul_zero]
      have hk_mem : k ∈ Finset.range (m + 1) := Finset.mem_range.2 hk
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_ite_eq']
      simp only [hk_mem, ↓reduceIte, sub_self]

/-- Orthogonality of `hankelOrthPoly L d` against every polynomial of degree `< d`. -/
private theorem hankelOrthPoly_orth_of_natDegree_lt {d : ℕ} {L : ℝ[X] →ₗ[ℝ] ℝ}
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ d → 0 < L (p ^ 2)) :
    ∀ (m : ℕ) (r : ℝ[X]), m < d → r.natDegree ≤ m → L (hankelOrthPoly L d * r) = 0
  | 0, r, hd, hr => by
      have hrc : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hr)
      have horth := (hankelOrthPoly_props hpos d le_rfl).2.2 0 hd
      rw [hankelOrthPoly_zero, mul_one] at horth
      rw [hrc, show hankelOrthPoly L d * C (r.coeff 0) = r.coeff 0 • hankelOrthPoly L d by
        rw [Polynomial.smul_eq_C_mul, mul_comm], map_smul, horth, smul_zero]
  | m + 1, r, hd, hr => by
      by_cases hr_lt : r.natDegree ≤ m
      · exact hankelOrthPoly_orth_of_natDegree_lt hpos m r (by omega) hr_lt
      · have hr_deg : r.natDegree = m + 1 := by omega
        obtain ⟨hPm_mon, hPm_deg, _⟩ := hankelOrthPoly_props hpos (m + 1) (by omega)
        let r' : ℝ[X] := r - C r.leadingCoeff * hankelOrthPoly L (m + 1)
        have hr'_le : r'.natDegree ≤ m := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro k hkm
          dsimp [r']
          rw [Polynomial.coeff_C_mul]
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkm) with rfl | hgt
          · have h1 : r.coeff (m + 1) = r.leadingCoeff := by
              rw [← Polynomial.coeff_natDegree, hr_deg]
            have h2 : (hankelOrthPoly L (m + 1)).coeff (m + 1) = 1 := by
              have hc := hPm_mon.coeff_natDegree
              rwa [hPm_deg] at hc
            rw [h1, h2, mul_one, sub_self]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hr_deg.trans_lt hgt),
              Polynomial.coeff_eq_zero_of_natDegree_lt (hPm_deg.trans_lt hgt),
              mul_zero, sub_self]
        have horth_m1 := (hankelOrthPoly_props hpos d le_rfl).2.2 (m + 1) hd
        have horth_r' := hankelOrthPoly_orth_of_natDegree_lt hpos m r' (by omega) hr'_le
        have hmul_eq : hankelOrthPoly L d * r =
            r.leadingCoeff • (hankelOrthPoly L d * hankelOrthPoly L (m + 1)) +
              hankelOrthPoly L d * r' := by
          have hr_eq : r = C r.leadingCoeff * hankelOrthPoly L (m + 1) + r' := by
            dsimp [r']; ring
          conv_lhs => rw [hr_eq]
          rw [mul_add, Polynomial.smul_eq_C_mul]
          ring
        rw [hmul_eq, map_add, map_smul, horth_m1, horth_r', smul_zero, add_zero]

/-- If `x` is injective on `s` and `D` vanishes on `x '' s`, then `∏ j ∈ s, (X - C (x j)) ∣ D`. -/
private theorem prod_X_sub_C_dvd_of_forall_eval_eq_zero {ι : Type*}
    (s : Finset ι) {x : ι → ℝ} (hinj : Set.InjOn x s) {D : ℝ[X]}
    (hroot : ∀ j ∈ s, D.eval (x j) = 0) :
    (∏ j ∈ s, (X - C (x j))) ∣ D := by
  classical
  induction s using Finset.induction_on generalizing D with
  | empty => simp
  | @insert k s hk ih =>
      have hk_root : D.eval (x k) = 0 := hroot k (Finset.mem_insert_self k s)
      obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.2 hk_root
      have hQ_roots : ∀ j ∈ s, Q.eval (x j) = 0 := fun j hj ↦ by
        have hne : x j - x k ≠ 0 := sub_ne_zero.2 fun h ↦ hk <|
          hinj (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self k s) h ▸ hj
        have hev := hroot j (Finset.mem_insert_of_mem hj)
        rw [hQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at hev
        exact (mul_eq_zero.1 hev).resolve_left hne
      obtain ⟨R, hR⟩ := ih (hinj.mono (Finset.subset_insert k s)) hQ_roots
      refine ⟨R, ?_⟩
      rw [Finset.prod_insert hk, hQ, hR, mul_assoc]

/-- **General Gauss–Hankel Quadrature Engine**: for any `d ≥ 1` and any linear functional
`L : ℝ[X] →ₗ[ℝ] ℝ` that is strictly positive on nonzero squares of degree at most `d`, there exist
`d` distinct real nodes `x : Fin d → ℝ` and strictly positive weights `w : Fin d → ℝ` such that
`L P = ∑ i : Fin d, w i * P.eval (x i)` for every `P ∈ ℝ[X]` with `P.natDegree ≤ 2 * d - 1`. -/
private theorem exists_gauss_quadrature_of_hankel_pos {d : ℕ} (hd : 1 ≤ d)
    {L : ℝ[X] →ₗ[ℝ] ℝ}
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ d → 0 < L (p ^ 2)) :
    ∃ (x w : Fin d → ℝ), Function.Injective x ∧ (∀ i, 0 < w i) ∧
      ∀ P : ℝ[X], P.natDegree ≤ 2 * d - 1 → L P = ∑ i : Fin d, w i * P.eval (x i) := by
  classical
  set πd : ℝ[X] := hankelOrthPoly L d
  obtain ⟨hπ_mon, hπ_deg, _⟩ := hankelOrthPoly_props hpos d le_rfl
  have hπ_deg' : πd.natDegree = d := hπ_deg
  have hπ_orth : ∀ r : ℝ[X], r.natDegree < d → L (πd * r) = 0 := fun r hr ↦
    hankelOrthPoly_orth_of_natDegree_lt hpos (d - 1) r (by omega) (by omega)
  obtain ⟨S, G, hGm, hGnn, hπ_fac, hcard_sum⟩ :=
    monic_odd_roots_factorization d πd hπ_mon hπ_deg'.le
  have hScard : S.card = d := by
    by_contra hne
    have hS_lt : S.card < d := by omega
    let QS : ℝ[X] := ∏ s ∈ S, (X - C s)
    have hQS_mon : QS.Monic :=
      Polynomial.monic_prod_of_monic S _ fun s _ ↦ Polynomial.monic_X_sub_C s
    have hQS_deg : QS.natDegree = S.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun s _ ↦ Polynomial.monic_X_sub_C s]
      simp
    have horth0 : L (πd * QS) = 0 := hπ_orth QS (by rw [hQS_deg]; exact hS_lt)
    have hprod_ne : πd * QS ≠ 0 := mul_ne_zero hπ_mon.ne_zero hQS_mon.ne_zero
    have hprod_nn : ∀ t : ℝ, 0 ≤ (πd * QS).eval t := fun t ↦ by
      have heq : πd * QS = QS ^ 2 * G := by rw [hπ_fac]; ring
      rw [heq, Polynomial.eval_mul, Polynomial.eval_pow]
      exact mul_nonneg (sq_nonneg _) (hGnn t)
    have hprod_deg : (πd * QS).natDegree = d + S.card := by
      rw [Polynomial.natDegree_mul hπ_mon.ne_zero hQS_mon.ne_zero, hπ_deg', hQS_deg]
    obtain ⟨A, B, hAB_eq, hAB_deg⟩ :=
      exists_eq_add_sq_of_eval_nonneg (d + S.card) (πd * QS) hprod_deg.le hprod_nn
    obtain ⟨hA_deg, hB_deg⟩ := hAB_deg hprod_ne
    have hA_le : A.natDegree ≤ d := by omega
    have hB_le : B.natDegree ≤ d := by omega
    have hLA_nn : 0 ≤ L (A ^ 2) := by
      rcases eq_or_ne A 0 with rfl | hA0
      · simp
      · exact (hpos A hA0 hA_le).le
    have hLB_nn : 0 ≤ L (B ^ 2) := by
      rcases eq_or_ne B 0 with rfl | hB0
      · simp
      · exact (hpos B hB0 hB_le).le
    have hAB_pos : 0 < L (A ^ 2) + L (B ^ 2) := by
      by_cases hA0 : A = 0
      · have hB0 : B ≠ 0 := fun hB0 ↦ hprod_ne (by simp [hAB_eq, hA0, hB0])
        linarith [hpos B hB0 hB_le]
      · linarith [hpos A hA0 hA_le]
    rw [hAB_eq, map_add] at horth0
    linarith
  have hG_deg0 : G.natDegree = 0 := by omega
  have hG_one : G = 1 := Polynomial.eq_one_of_monic_natDegree_zero hGm hG_deg0
  rw [hG_one, mul_one] at hπ_fac
  let e : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let x : Fin d → ℝ := fun i ↦ (e i : ℝ)
  have hx_inj : Function.Injective x := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hπ_prod : πd = ∏ i : Fin d, (X - C (x i)) := by
    rw [hπ_fac]
    exact (Finset.prod_bij (fun i _ ↦ (e i : ℝ)) (fun i _ ↦ (e i).2)
      (fun i _ j _ h ↦ hx_inj h)
      (fun s hs ↦ ⟨e.symm ⟨s, hs⟩, Finset.mem_univ _, by simp⟩)
      (fun i _ ↦ rfl)).symm
  let ℓ : Fin d → ℝ[X] := fun i ↦
    ∏ j ∈ Finset.univ.erase i, (C (x i - x j)⁻¹ * (X - C (x j)))
  have hℓ_self : ∀ i : Fin d, (ℓ i).eval (x i) = 1 := fun i ↦ by
    dsimp [ℓ]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hij : x i - x j ≠ 0 := sub_ne_zero.2 fun h ↦ (Finset.mem_erase.1 hj).1 (hx_inj h).symm
    simp [hij]
  have hℓ_other : ∀ i j : Fin d, j ≠ i → (ℓ i).eval (x j) = 0 := fun i j hji ↦ by
    dsimp [ℓ]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩) (by simp)
  have hℓ_ne : ∀ i : Fin d, ℓ i ≠ 0 := fun i h0 ↦ by
    have := hℓ_self i; simp [h0] at this
  have hℓ_deg : ∀ i : Fin d, (ℓ i).natDegree ≤ d - 1 := fun i ↦ by
    dsimp [ℓ]
    calc (∏ j ∈ Finset.univ.erase i, (C (x i - x j)⁻¹ * (X - C (x j)))).natDegree
        ≤ ∑ j ∈ Finset.univ.erase i, (C (x i - x j)⁻¹ * (X - C (x j))).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      _ = d - 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  let w : Fin d → ℝ := fun i ↦ L ((ℓ i) ^ 2)
  have hw_pos : ∀ i : Fin d, 0 < w i := fun i ↦ hpos (ℓ i) (hℓ_ne i) ((hℓ_deg i).trans (by omega))
  refine ⟨x, w, hx_inj, hw_pos, fun P hP_deg ↦ ?_⟩
  let Q_P : ℝ[X] := ∑ i : Fin d, C (P.eval (x i)) * (ℓ i) ^ 2
  have hQ_deg : Q_P.natDegree ≤ 2 * d - 2 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_pow]
    have := hℓ_deg i
    omega
  have hdiff_deg : (P - Q_P).natDegree ≤ 2 * d - 1 :=
    (Polynomial.natDegree_sub_le P Q_P).trans (max_le hP_deg (hQ_deg.trans (by omega)))
  have hdiff_roots : ∀ j ∈ (Finset.univ : Finset (Fin d)), (P - Q_P).eval (x j) = 0 :=
    fun j _ ↦ by
      rw [Polynomial.eval_sub, sub_eq_zero]
      dsimp [Q_P]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom]
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          (C (P.eval (x i)) * (ℓ i) ^ 2).eval (x j) =
            if i = j then P.eval (x j) else 0 := fun i _ ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, hℓ_self i, one_pow, mul_one]
        · simp only [hij, ↓reduceIte, hℓ_other i j (Ne.symm hij), sq, mul_zero]
      have hj_mem : j ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ j
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [hj_mem, ↓reduceIte]
  obtain ⟨q, hq⟩ := prod_X_sub_C_dvd_of_forall_eval_eq_zero Finset.univ
    (fun i _ j _ h ↦ hx_inj h) hdiff_roots
  rw [← hπ_prod] at hq
  have hL_diff : L (P - Q_P) = 0 := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [hq]
    · have hq_lt : q.natDegree < d := by
        have hdeg_eq : (P - Q_P).natDegree = d + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul hπ_mon.ne_zero hq0, hπ_deg']
        omega
      rw [hq]
      exact hπ_orth q hq_lt
  have hLQ : L Q_P = ∑ i : Fin d, w i * P.eval (x i) := by
    dsimp [Q_P, w]
    simp_rw [← Polynomial.smul_eq_C_mul]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [map_sub, sub_eq_zero] at hL_diff
  exact hL_diff.trans hLQ

/-! ### Gaussian polynomial moment integrability and strict positivity -/

/-- Every monomial `x ↦ x ^ k` is integrable under `gaussianReal μ 1`. -/
theorem integrable_pow_gaussianReal (μ : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal μ 1) := by
  have hzero : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) (gaussianReal 0 1) := fun m ↦ by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have hg1 : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
    have hg2 : Integrable (gaussianPDFReal 0 (2 : ℝ≥0)) volume :=
      integrable_gaussianPDFReal 0 (2 : ℝ≥0)
    set C_m : ℝ := (4 : ℝ) ^ m * (m ! : ℝ) * √2
    refine (hg1.add (hg2.const_mul C_m)).mono'
      (((continuous_pow m).mul (continuous_gaussianPDFReal 0 1)).aestronglyMeasurable.congr
        (ae_of_all _ fun x ↦ by
          simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]))
      (ae_of_all _ fun x ↦ ?_)
    simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x),
      Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x),
      Pi.add_apply]
    rcases le_or_gt |x| 1 with hx1 | hx1
    · have h1 : |x| ^ m * gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 x :=
        mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 x) (pow_le_one₀ (abs_nonneg x) hx1)
      have h2 : 0 ≤ C_m * gaussianPDFReal 0 (2 : ℝ≥0) x :=
        mul_nonneg (by dsimp [C_m]; positivity) (gaussianPDFReal_nonneg 0 (2 : ℝ≥0) x)
      linarith
    · have hpow_le : |x| ^ m ≤ (4 : ℝ) ^ m * (m ! : ℝ) * Real.exp (x ^ 2 / 4) := by
        have hle2 : |x| ^ m ≤ (x ^ 2) ^ m := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg x) (by nlinarith : |x| ≤ |x| ^ 2) m
        have hexp := Real.pow_div_factorial_le_exp (x := x ^ 2 / 4) (by positivity) m
        have hfac : (x ^ 2) ^ m = (4 : ℝ) ^ m * (m ! : ℝ) * ((x ^ 2 / 4) ^ m / (m ! : ℝ)) := by
          rw [div_pow]; field_simp
        calc |x| ^ m ≤ (x ^ 2) ^ m := hle2
          _ = (4 : ℝ) ^ m * (m ! : ℝ) * ((x ^ 2 / 4) ^ m / (m ! : ℝ)) := hfac
          _ ≤ (4 : ℝ) ^ m * (m ! : ℝ) * Real.exp (x ^ 2 / 4) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
      have hpdf_rel : Real.exp (x ^ 2 / 4) * gaussianPDFReal 0 1 x =
          √2 * gaussianPDFReal 0 (2 : ℝ≥0) x := by
        simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, NNReal.coe_ofNat]
        have hexp_eq : x ^ 2 / 4 + -x ^ 2 / (2 * 1) = -x ^ 2 / (2 * 2) := by ring
        have hsq_pi : (√(2 * π))⁻¹ = √2 * (√(2 * (2 * π)))⁻¹ := by
          rw [Real.sqrt_mul two_pos.le (2 * π), mul_inv,
            mul_inv_cancel_left₀ (Real.sqrt_pos.2 two_pos).ne']
        calc Real.exp (x ^ 2 / 4) * ((√(2 * π * 1))⁻¹ * Real.exp (-x ^ 2 / (2 * 1)))
            = (√(2 * π))⁻¹ * (Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / (2 * 1))) := by
              rw [mul_one]; ring
          _ = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / (2 * 2)) := by
              rw [← Real.exp_add, hexp_eq]
          _ = √2 * ((√(2 * π * 2))⁻¹ * Real.exp (-x ^ 2 / (2 * 2))) := by
              rw [show 2 * π * 2 = 2 * (2 * π) by ring, hsq_pi]; ring
      have hterm : |x| ^ m * gaussianPDFReal 0 1 x ≤ C_m * gaussianPDFReal 0 (2 : ℝ≥0) x := by
        calc |x| ^ m * gaussianPDFReal 0 1 x
            ≤ ((4 : ℝ) ^ m * (m ! : ℝ) * Real.exp (x ^ 2 / 4)) * gaussianPDFReal 0 1 x :=
              mul_le_mul_of_nonneg_right hpow_le (gaussianPDFReal_nonneg 0 1 x)
          _ = (4 : ℝ) ^ m * (m ! : ℝ) * (Real.exp (x ^ 2 / 4) * gaussianPDFReal 0 1 x) := by ring
          _ = C_m * gaussianPDFReal 0 (2 : ℝ≥0) x := by rw [hpdf_rel]; dsimp [C_m]; ring
      linarith [gaussianPDFReal_nonneg 0 1 x]
  have hmap := gaussianReal_map_add_const (μ := 0) (v := (1 : ℝ≥0)) μ
  rw [zero_add] at hmap
  rw [← hmap, integrable_map_measure (continuous_pow k).aestronglyMeasurable
    (measurable_add_const μ).aemeasurable]
  have hbinom : ((fun x : ℝ ↦ x ^ k) ∘ (· + μ)) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * μ ^ (k - j)) * x ^ j := by
    funext x
    simp only [Function.comp_apply, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hbinom]
  exact integrable_finsetSum _ fun j _ ↦ (hzero j).const_mul _

private theorem integrable_eval_gaussianReal (μ : ℝ) (P : ℝ[X]) :
    Integrable (fun x : ℝ ↦ P.eval x) (gaussianReal μ 1) := by
  have heq : (fun x : ℝ ↦ P.eval x) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x ^ j :=
    funext fun x ↦ Polynomial.eval_eq_sum_range x
  rw [heq]
  exact integrable_finsetSum _ fun j _ ↦ (integrable_pow_gaussianReal μ j).const_mul _

/-- Linear moment functional `P ↦ ∫ x, P.eval x ∂(gaussianReal μ 1)` on `ℝ[X]`. -/
private noncomputable def gaussianMomentLM (μ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := ∫ x, P.eval x ∂gaussianReal μ 1
  map_add' P Q := by
    have heq : (fun x : ℝ ↦ (P + Q).eval x) = fun x : ℝ ↦ P.eval x + Q.eval x :=
      funext fun x ↦ Polynomial.eval_add
    rw [heq]
    exact integral_add (integrable_eval_gaussianReal μ P) (integrable_eval_gaussianReal μ Q)
  map_smul' c P := by
    have heq : (fun x : ℝ ↦ (c • P).eval x) = fun x : ℝ ↦ c * P.eval x :=
      funext fun x ↦ by simp
    rw [heq, RingHom.id_apply]
    exact integral_const_mul c _

private theorem gaussianMomentLM_sq_pos (μ : ℝ) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < gaussianMomentLM μ (p ^ 2) := by
  change 0 < ∫ x, (p ^ 2).eval x ∂gaussianReal μ 1
  have heq : (fun x : ℝ ↦ (p ^ 2).eval x) = fun x : ℝ ↦ (p.eval x) ^ 2 :=
    funext fun x ↦ by simp
  rw [heq]
  have hex_pt : ∃ x₀ : ℝ, p.eval x₀ ≠ 0 := by
    by_contra! hall
    exact hp (Polynomial.funext fun x ↦ by simp [hall x])
  obtain ⟨x₀, hx₀⟩ := hex_pt
  set c₀ : ℝ := (p.eval x₀) ^ 2 / 2
  have hc₀_pos : 0 < c₀ := div_pos (sq_pos_of_ne_zero hx₀) two_pos
  have hcont : Continuous (fun x : ℝ ↦ (p.eval x) ^ 2) := p.continuous.pow 2
  obtain ⟨δ, hδ_pos, hδ_nbhd⟩ := Metric.continuousAt_iff.1 hcont.continuousAt c₀ hc₀_pos
  set r : ℝ := δ / 2
  have hr_eq : r = δ / 2 := rfl
  have hr_pos : 0 < r := half_pos hδ_pos
  have hpt_ge : ∀ x ∈ Icc (x₀ - r) (x₀ + r), c₀ ≤ (p.eval x) ^ 2 := fun x ⟨hx1, hx2⟩ ↦ by
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have hlt := hδ_nbhd hdist
    rw [Real.dist_eq] at hlt
    have := (abs_lt.1 hlt).1
    dsimp [c₀] at this ⊢
    linarith
  have hint_sq : Integrable (fun x : ℝ ↦ (p.eval x) ^ 2) (gaussianReal μ 1) :=
    (integrable_eval_gaussianReal μ (p ^ 2)).congr (ae_of_all _ fun x ↦ heq ▸ rfl)
  have hsub_int : ∫ _x in Icc (x₀ - r) (x₀ + r), c₀ ∂gaussianReal μ 1 ≤
      ∫ x, (p.eval x) ^ 2 ∂gaussianReal μ 1 :=
    (setIntegral_mono_on (integrable_const c₀).integrableOn hint_sq.integrableOn
      measurableSet_Icc hpt_ge).trans
      (setIntegral_le_integral hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _))
  have hmass_pos : 0 < (gaussianReal μ 1).real (Icc (x₀ - r) (x₀ + r)) := by
    set J := Icc (x₀ - r) (x₀ + r)
    rw [measureReal_def, gaussianReal_of_var_ne_zero μ one_ne_zero,
      withDensity_apply _ measurableSet_Icc]
    have hlint_eq : ∫⁻ x in J, gaussianPDF μ 1 x =
        ENNReal.ofReal (∫ x in J, gaussianPDFReal μ 1 x) :=
      (setLIntegral_congr_fun measurableSet_Icc fun x _ ↦ rfl).trans
        (ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal μ 1).integrableOn
          (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg μ 1 x)).symm
    set m_pdf : ℝ := (√(2 * π))⁻¹ * Real.exp (-((|x₀ - μ| + r) ^ 2) / 2)
    have hm_pos : 0 < m_pdf := by dsimp [m_pdf]; positivity
    have hpdf_ge : ∀ x ∈ J, m_pdf ≤ gaussianPDFReal μ 1 x := fun x ⟨hx1, hx2⟩ ↦ by
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have habs : |x - μ| ≤ |x₀ - μ| + r := by
        have hxr : |x - x₀| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
        calc |x - μ| = |(x - x₀) + (x₀ - μ)| := by ring_nf
          _ ≤ |x - x₀| + |x₀ - μ| := abs_add_le _ _
          _ ≤ r + |x₀ - μ| := by linarith
          _ = |x₀ - μ| + r := add_comm _ _
      have hsq : (x - μ) ^ 2 ≤ (|x₀ - μ| + r) ^ 2 := by
        rw [← sq_abs (x - μ)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith
    have hint_ge : 2 * r * m_pdf ≤ ∫ x in J, gaussianPDFReal μ 1 x := by
      have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (integrable_gaussianPDFReal μ 1).integrableOn measurableSet_Icc hpdf_ge
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), show x₀ + r - (x₀ - r) = 2 * r by ring] at h1
      linarith
    rw [hlint_eq, ENNReal.toReal_ofReal (by linarith [mul_pos (mul_pos two_pos hr_pos) hm_pos])]
    exact lt_of_lt_of_le (mul_pos (mul_pos two_pos hr_pos) hm_pos) hint_ge
  rw [setIntegral_const, smul_eq_mul] at hsub_int
  exact lt_of_lt_of_le (mul_pos hmass_pos hc₀_pos) hsub_int

/-! ### Finite discrete measure builder for Propositions 32a & 32b -/

/-- Weighted Dirac mixture `∑ i : Fin m, ENNReal.ofReal (w i) • Measure.dirac (x i)`. -/
@[expose]
noncomputable def weightedDiracMeasure {m : ℕ} (x w : Fin m → ℝ) : Measure ℝ :=
  ∑ i : Fin m, ENNReal.ofReal (w i) • Measure.dirac (x i)

private theorem measure_finset_sum_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (E : Set ℝ) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, FunLike.coe_add, Pi.add_apply, ih]

theorem isProbabilityMeasure_weightedDiracMeasure {m : ℕ} {x w : Fin m → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin m, w i = 1) :
    IsProbabilityMeasure (weightedDiracMeasure x w) where
  measure_univ := by
    rw [weightedDiracMeasure, measure_finset_sum_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn i, hw_sum, ENNReal.ofReal_one]

theorem integrable_weightedDiracMeasure {m : ℕ} {x w : Fin m → ℝ} (f : ℝ → ℝ) :
    Integrable f (weightedDiracMeasure x w) := by
  dsimp [weightedDiracMeasure]
  refine integrable_finsetSum_measure.2 fun i _ ↦ ?_
  exact (integrable_dirac (a := x i) (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem integral_weightedDiracMeasure {m : ℕ} {x w : Fin m → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (f : ℝ → ℝ) :
    ∫ u, f u ∂weightedDiracMeasure x w = ∑ i : Fin m, w i * f (x i) := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable f (ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
    fun i _ ↦ (integrable_dirac (a := x i) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [weightedDiracMeasure, integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw_nn i)]

theorem measureReal_weightedDiracMeasure_apply {m : ℕ} {x w : Fin m → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) {E : Set ℝ} (hE : MeasurableSet E) :
    (weightedDiracMeasure x w).real E = ∑ i : Fin m, E.indicator (fun _ ↦ w i) (x i) := by
  rw [measureReal_def, weightedDiracMeasure, measure_finset_sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ hE, smul_eq_mul]
  rw [ENNReal.toReal_sum fun i _ ↦
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by by_cases hx : x i ∈ E <;> simp [hx])).ne]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x i ∈ E
  · simp [hx, ENNReal.toReal_ofReal (hw_nn i)]
  · simp [hx]

private theorem measure_compl_range_weightedDiracMeasure {m : ℕ} (x w : Fin m → ℝ) :
    weightedDiracMeasure x w (Finset.univ.image x : Set ℝ)ᶜ = 0 := by
  classical
  have hm : MeasurableSet ((Finset.univ.image x : Finset ℝ) : Set ℝ)ᶜ :=
    (Finset.measurableSet _).compl
  rw [weightedDiracMeasure, measure_finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
  have hnot : x i ∉ ((Finset.univ.image x : Finset ℝ) : Set ℝ)ᶜ := by simp
  rw [Set.indicator_of_notMem hnot, mul_zero]

/-- **Proposition 32a (`prop:matchmoments`, `two-sided-nonadaptive.tex:18-26`)**:
for every odd integer $\ell \ge 1$, there exist $\mu > 0$, a finite support $S \subset (0, \infty)$
with $|S| \le \ell$, and a probability measure $\nu_{\mathrm{yes}}$ on $\mathbb{R}$ supported on $S$
matching the first $\ell$ moments of $N(\mu, 1)$. -/
theorem prop_matchmoments {ℓ : ℕ} (hℓ_odd : Odd ℓ) :
    ∃ (μ : ℝ) (S : Finset ℝ) (ν : Measure ℝ),
      0 < μ ∧ S.Nonempty ∧ S.card ≤ ℓ ∧ (∀ u ∈ S, 0 < u) ∧
      IsProbabilityMeasure ν ∧ ν (S : Set ℝ)ᶜ = 0 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ ℓ →
        ∫ u, u ^ k ∂ν = ∫ g, g ^ k ∂gaussianReal μ 1 := by
  classical
  obtain ⟨m₀, rfl⟩ := hℓ_odd
  set d : ℕ := m₀ + 1
  have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le m₀)
  have hd_le_ℓ : d ≤ 2 * m₀ + 1 := by omega
  have h2d_eq : 2 * d - 1 = 2 * m₀ + 1 := by omega
  obtain ⟨x, w, _, hw_pos, hquad⟩ :=
    exists_gauss_quadrature_of_hankel_pos hd
      (L := gaussianMomentLM 0) (fun p hp _ ↦ gaussianMomentLM_sq_pos 0 hp)
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have hw_sum : ∑ i : Fin d, w i = 1 := by
    have h1 := hquad 1 (by simp)
    simp only [gaussianMomentLM, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_one,
      integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    exact h1.symm
  let i0 : Fin d := ⟨0, hd⟩
  set M_abs : ℝ := Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ (fun i ↦ |x i|)
  set μ : ℝ := 1 + M_abs
  have hM_nn : 0 ≤ M_abs :=
    le_trans (abs_nonneg (x i0))
      (Finset.le_sup' (fun i : Fin d ↦ |x i|) (Finset.mem_univ i0))
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  let u : Fin d → ℝ := fun i ↦ x i + μ
  have hu_pos : ∀ i : Fin d, 0 < u i := fun i ↦ by
    have hle : |x i| ≤ M_abs := Finset.le_sup' (fun j : Fin d ↦ |x j|) (Finset.mem_univ i)
    have := neg_abs_le (x i)
    dsimp [u, μ]
    linarith
  let S : Finset ℝ := Finset.univ.image u
  let ν : Measure ℝ := weightedDiracMeasure u w
  refine ⟨μ, S, ν, hμ_pos, ⟨u i0, Finset.mem_image_of_mem u (Finset.mem_univ i0)⟩,
    Finset.card_image_le.trans (by simpa using hd_le_ℓ),
    fun y hy ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy; exact hu_pos i,
    isProbabilityMeasure_weightedDiracMeasure hw_nn hw_sum,
    measure_compl_range_weightedDiracMeasure u w, fun k _ hk_le ↦ ?_⟩
  rw [integral_weightedDiracMeasure hw_nn]
  let Pk : ℝ[X] := (X + C μ) ^ k
  have hPk_deg : Pk.natDegree ≤ 2 * d - 1 := by
    dsimp [Pk]
    rw [Polynomial.natDegree_pow,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; exact zero_lt_one),
      Polynomial.natDegree_X, mul_one, h2d_eq]
    exact hk_le
  have hqk := (hquad Pk hPk_deg).symm
  have hPk_eval : ∀ z : ℝ, Pk.eval z = (z + μ) ^ k := fun z ↦ by simp [Pk]
  simp only [gaussianMomentLM, LinearMap.coe_mk, AddHom.coe_mk] at hqk
  simp_rw [hPk_eval] at hqk
  refine hqk.trans ?_
  have hmap := gaussianReal_map_add_const (μ := 0) (v := (1 : ℝ≥0)) μ
  rw [zero_add] at hmap
  rw [← hmap, integral_map (measurable_add_const μ).aemeasurable
    (continuous_pow k).aestronglyMeasurable]

private theorem sq_sum_le_card_mul_sum_sq {m : ℕ} (a : Fin m → ℝ) :
    (∑ i : Fin m, a i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (a i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 =
      2 * (m : ℝ) * (∑ i : Fin m, (a i) ^ 2) - 2 * (∑ i : Fin m, a i) ^ 2 := by
    have h1 : ∀ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 =
        (m : ℝ) * (a i) ^ 2 - (2 * ∑ j : Fin m, a j) * a i + ∑ j : Fin m, (a j) ^ 2 := fun i ↦ by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- **Proposition 32b (`prop:negsupport`, `two-sided-nonadaptive.tex:28-36`)**:
for every $\mu > 0$ and every $\ell \in \mathbb{N}$, there exist a finite support $S \subset
\mathbb{R}$ with $|S| \le \ell + 1$ and a probability measure $\nu_{\mathrm{no}}$ on $\mathbb{R}$
supported on $S$ such that $\nu_{\mathrm{no}}((-\infty, 0)) > 0$ and $\nu_{\mathrm{no}}$ matches
the first $\ell$ moments of $N(\mu, 1)$. -/
theorem prop_negsupport {μ : ℝ} (hμ : 0 < μ) (ℓ : ℕ) :
    ∃ (S : Finset ℝ) (ν : Measure ℝ),
      S.Nonempty ∧ S.card ≤ ℓ + 1 ∧
      IsProbabilityMeasure ν ∧ ν (S : Set ℝ)ᶜ = 0 ∧
      0 < ν.real (Iio 0) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ ℓ →
        ∫ v, v ^ k ∂ν = ∫ g, g ^ k ∂gaussianReal μ 1 := by
  classical
  rcases ℓ with _ | _ | m₀
  · refine ⟨{-1}, Measure.dirac (-1), by simp, by simp, inferInstance, ?_, ?_, fun _ hk1 hk0 ↦ by
      omega⟩
    · rw [Measure.dirac_apply' _ (Finset.measurableSet _).compl]
      simp
    · rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
      simp
  · let v : Fin 2 → ℝ := ![-1, 2 * μ + 1]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    have hw_nn : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
    have hw_sum : ∑ i : Fin 2, w i = 1 := by simp [Fin.sum_univ_two, w]; norm_num
    let S : Finset ℝ := Finset.univ.image v
    let ν : Measure ℝ := weightedDiracMeasure v w
    refine ⟨S, ν, ⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩,
      Finset.card_image_le.trans (by simp),
      isProbabilityMeasure_weightedDiracMeasure hw_nn hw_sum,
      measure_compl_range_weightedDiracMeasure v w, ?_, fun k hk1 hk_le ↦ ?_⟩
    · rw [measureReal_weightedDiracMeasure_apply hw_nn measurableSet_Iio, Fin.sum_univ_two]
      have h0 : v 0 ∈ Iio (0 : ℝ) := by simp [v]
      have h1 : v 1 ∉ Iio (0 : ℝ) := by simp [v]; linarith
      rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h1]
      simp [w]
    · have hk : k = 1 := by omega
      subst hk
      rw [integral_weightedDiracMeasure hw_nn]
      simp only [Fin.sum_univ_two, v, w, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one]
      have hmean : ∫ g, g ∂gaussianReal μ 1 = μ := integral_id_gaussianReal
      simpa [pow_one, hmean] using (by ring : (1 / 2 : ℝ) * (-1) + (1 / 2) * (2 * μ + 1) = μ)
  · set d : ℕ := (m₀ + 2) / 2 + 1
    have hd : 1 ≤ d := by omega
    have hd1_le : d + 1 ≤ m₀ + 2 + 1 := by omega
    have hℓ_le_2d : m₀ + 2 ≤ 2 * d - 1 := by omega
    obtain ⟨y, uw, hy_inj, huw_pos, hquad_ref⟩ :=
      exists_gauss_quadrature_of_hankel_pos (by omega : 1 ≤ d + 1)
        (L := gaussianMomentLM μ) (fun p hp _ ↦ gaussianMomentLM_sq_pos μ hp)
    let Lj : Fin (d + 1) → ℝ[X] := fun j ↦
      ∏ r ∈ Finset.univ.erase j, (C (y j - y r)⁻¹ * (X - C (y r)))
    have hLj_self : ∀ j : Fin (d + 1), (Lj j).eval (y j) = 1 := fun j ↦ by
      dsimp [Lj]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_one fun r hr ↦ ?_
      have hjr : y j - y r ≠ 0 :=
        sub_ne_zero.2 fun h ↦ (Finset.mem_erase.1 hr).1 (hy_inj h).symm
      simp [hjr]
    have hLj_other : ∀ j r : Fin (d + 1), r ≠ j → (Lj j).eval (y r) = 0 := fun j r hrj ↦ by
      dsimp [Lj]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hrj, Finset.mem_univ r⟩) (by simp)
    have hLj_deg : ∀ j : Fin (d + 1), (Lj j).natDegree ≤ d := fun j ↦ by
      dsimp [Lj]
      calc (∏ r ∈ Finset.univ.erase j, (C (y j - y r)⁻¹ * (X - C (y r)))).natDegree
          ≤ ∑ r ∈ Finset.univ.erase j, (C (y j - y r)⁻¹ * (X - C (y r))).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _r ∈ Finset.univ.erase j, 1 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        _ = d := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.add_sub_cancel]
    have hlins_eval : ∀ p : ℝ[X], p.natDegree ≤ d →
        p.eval (-1) = ∑ j : Fin (d + 1), p.eval (y j) * (Lj j).eval (-1) := fun p hp ↦ by
      let P_int : ℝ[X] := ∑ j : Fin (d + 1), C (p.eval (y j)) * Lj j
      have hP_deg : P_int.natDegree ≤ d :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
          (Polynomial.natDegree_C_mul_le _ _).trans (hLj_deg j)
      have hdiff_deg : (p - P_int).natDegree ≤ d :=
        (Polynomial.natDegree_sub_le p P_int).trans (max_le hp hP_deg)
      have hroots : ∀ r ∈ (Finset.univ : Finset (Fin (d + 1))), (p - P_int).eval (y r) = 0 :=
        fun r _ ↦ by
          rw [Polynomial.eval_sub, sub_eq_zero]
          dsimp [P_int]
          rw [← Polynomial.coe_evalRingHom, map_sum]
          simp only [Polynomial.coe_evalRingHom]
          have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))),
              (C (p.eval (y j)) * Lj j).eval (y r) =
                if j = r then p.eval (y r) else 0 := fun j _ ↦ by
            simp only [Polynomial.eval_mul, Polynomial.eval_C]
            by_cases hjr : j = r
            · subst hjr; simp only [↓reduceIte, hLj_self j, mul_one]
            · simp only [hjr, ↓reduceIte, hLj_other j r (Ne.symm hjr), mul_zero]
          have hr_mem : r ∈ (Finset.univ : Finset (Fin (d + 1))) := Finset.mem_univ r
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp only [hr_mem, ↓reduceIte]
      obtain ⟨q_fac, hq_fac⟩ := prod_X_sub_C_dvd_of_forall_eval_eq_zero Finset.univ
        (fun i _ j _ h ↦ hy_inj h) hroots
      have hprod_mon : (∏ j : Fin (d + 1), (X - C (y j))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (y j)
      have hprod_deg : (∏ j : Fin (d + 1), (X - C (y j))).natDegree = d + 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (y j)]
        simp
      have hq0 : q_fac = 0 := by
        by_contra hq_ne
        have := hdiff_deg
        rw [hq_fac, Polynomial.natDegree_mul hprod_mon.ne_zero hq_ne, hprod_deg] at this
        omega
      have heq_p : p = P_int := sub_eq_zero.1 (by simp [hq_fac, hq0])
      conv_lhs => rw [heq_p]
      dsimp [P_int]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    set B_sum : ℝ := ∑ j : Fin (d + 1), ((Lj j).eval (-1)) ^ 2 / uw j
    have hB_nn : 0 ≤ B_sum := Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (huw_pos j).le
    set M_const : ℝ := 1 + (d + 1 : ℝ) * B_sum
    have hM_pos : 1 ≤ M_const := le_add_of_nonneg_right (mul_nonneg (by positivity) hB_nn)
    set ε : ℝ := 1 / (2 * M_const)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    let L_ε : ℝ[X] →ₗ[ℝ] ℝ :=
      { toFun := fun P ↦ gaussianMomentLM μ P - ε * P.eval (-1)
        map_add' := fun P Q ↦ by simp only [map_add, Polynomial.eval_add]; ring
        map_smul' := fun c P ↦ by
          rw [map_smul, Polynomial.eval_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
          ring }
    have hLε_pos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ d → 0 < L_ε (p ^ 2) := fun p hp hp_deg ↦ by
      have hp2_deg : (p ^ 2).natDegree ≤ 2 * (d + 1) - 1 := by
        rw [Polynomial.natDegree_pow]; omega
      have hmom_eq := hquad_ref (p ^ 2) hp2_deg
      have hmom_pos : 0 < gaussianMomentLM μ (p ^ 2) := gaussianMomentLM_sq_pos μ hp
      have hev_sq : (p.eval (-1)) ^ 2 ≤ (d + 1 : ℝ) * B_sum * gaussianMomentLM μ (p ^ 2) := by
        rw [hlins_eval p hp_deg, hmom_eq]
        calc (∑ j : Fin (d + 1), p.eval (y j) * (Lj j).eval (-1)) ^ 2
            ≤ ((d + 1 : ℕ) : ℝ) *
                ∑ j : Fin (d + 1), (p.eval (y j) * (Lj j).eval (-1)) ^ 2 :=
              sq_sum_le_card_mul_sum_sq _
          _ ≤ (d + 1 : ℝ) *
                ∑ j : Fin (d + 1), B_sum * (uw j * (p ^ 2).eval (y j)) := by
              rw [Nat.cast_add, Nat.cast_one]
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
              have hj_le : ((Lj j).eval (-1)) ^ 2 / uw j ≤ B_sum := by
                dsimp [B_sum]
                exact Finset.single_le_sum
                  (fun r _ ↦ div_nonneg (sq_nonneg ((Lj r).eval (-1))) (huw_pos r).le)
                  (Finset.mem_univ j)
              have hrew : (p.eval (y j) * (Lj j).eval (-1)) ^ 2 =
                  (((Lj j).eval (-1)) ^ 2 / uw j) * (uw j * (p ^ 2).eval (y j)) := by
                rw [Polynomial.eval_pow, mul_pow]
                have huw_ne : uw j ≠ 0 := (huw_pos j).ne'
                field_simp
              rw [hrew]
              exact mul_le_mul_of_nonneg_right hj_le
                (mul_nonneg (huw_pos j).le (by rw [Polynomial.eval_pow]; exact sq_nonneg _))
          _ = (d + 1 : ℝ) * B_sum * ∑ j : Fin (d + 1), uw j * (p ^ 2).eval (y j) := by
              rw [← Finset.mul_sum, mul_assoc]
      change 0 < gaussianMomentLM μ (p ^ 2) - ε * (p ^ 2).eval (-1)
      rw [Polynomial.eval_pow]
      have hε_prod : ε * (p.eval (-1)) ^ 2 ≤ (1 / 2) * gaussianMomentLM μ (p ^ 2) := by
        have h1 : (p.eval (-1)) ^ 2 ≤ M_const * gaussianMomentLM μ (p ^ 2) := by
          dsimp [M_const]; nlinarith
        dsimp [ε]
        have hM_ne : M_const ≠ 0 := by linarith
        calc 1 / (2 * M_const) * (p.eval (-1)) ^ 2
            ≤ 1 / (2 * M_const) * (M_const * gaussianMomentLM μ (p ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 hε_pos.le
          _ = (1 / 2) * gaussianMomentLM μ (p ^ 2) := by field_simp
      linarith
    obtain ⟨x, w, _, hw_pos, hquad_ε⟩ := exists_gauss_quadrature_of_hankel_pos hd hLε_pos
    let v_all : Fin (d + 1) → ℝ := Fin.snoc x (-1)
    let w_all : Fin (d + 1) → ℝ := Fin.snoc w ε
    have hw_all_pos : ∀ i : Fin (d + 1), 0 < w_all i := by
      refine Fin.lastCases ?_ (fun i ↦ ?_)
      · simp [w_all, hε_pos]
      · simp [w_all, hw_pos i]
    have hw_all_nn : ∀ i : Fin (d + 1), 0 ≤ w_all i := fun i ↦ (hw_all_pos i).le
    have hquad_all : ∀ P : ℝ[X], P.natDegree ≤ 2 * d - 1 →
        gaussianMomentLM μ P = ∑ i : Fin (d + 1), w_all i * P.eval (v_all i) := fun P hP ↦ by
      have h1 := hquad_ε P hP
      change gaussianMomentLM μ P - ε * P.eval (-1) = ∑ i : Fin d, w i * P.eval (x i) at h1
      rw [Fin.sum_univ_castSucc]
      simp only [v_all, w_all, Fin.snoc_castSucc, Fin.snoc_last]
      linarith
    have hw_all_sum : ∑ i : Fin (d + 1), w_all i = 1 := by
      have h1 := hquad_all 1 (by simp)
      simp only [gaussianMomentLM, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_one,
        integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
      exact h1.symm
    let S : Finset ℝ := Finset.univ.image v_all
    let ν : Measure ℝ := weightedDiracMeasure v_all w_all
    refine ⟨S, ν, ⟨v_all (Fin.last d), Finset.mem_image_of_mem v_all (Finset.mem_univ _)⟩,
      Finset.card_image_le.trans (by simpa using hd1_le),
      isProbabilityMeasure_weightedDiracMeasure hw_all_nn hw_all_sum,
      measure_compl_range_weightedDiracMeasure v_all w_all, ?_, fun k _ hk_le ↦ ?_⟩
    · rw [measureReal_weightedDiracMeasure_apply hw_all_nn measurableSet_Iio]
      have hlast_lt : ε ≤
          ∑ i : Fin (d + 1), (Iio (0 : ℝ)).indicator (fun _ ↦ w_all i) (v_all i) := by
        have hle := Finset.single_le_sum
          (f := fun i : Fin (d + 1) ↦ (Iio (0 : ℝ)).indicator (fun _ ↦ w_all i) (v_all i))
          (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ hw_all_nn i) _)
          (Finset.mem_univ (Fin.last d))
        have hmem : v_all (Fin.last d) ∈ Iio (0 : ℝ) := by simp [v_all]
        rw [Set.indicator_of_mem hmem] at hle
        simpa [w_all] using hle
      exact lt_of_lt_of_le hε_pos hlast_lt
    · rw [integral_weightedDiracMeasure hw_all_nn]
      have hX_deg : (X ^ k : ℝ[X]).natDegree ≤ 2 * d - 1 := by
        rw [Polynomial.natDegree_X_pow]; omega
      have hqk := (hquad_all (X ^ k) hX_deg).symm
      simp only [Polynomial.eval_pow, Polynomial.eval_X, gaussianMomentLM, LinearMap.coe_mk,
        AddHom.coe_mk] at hqk
      exact hqk

/-! ### Proposition 32c (`simplepro`, `two-sided-nonadaptive.tex:44-59`) -/

private theorem simplepro_sandwich {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {q : ℕ} {A A_in : Set (Euc q)}
    (hAm : MeasurableSet A) (hAin_m : MeasurableSet A_in)
    {Ψ_in : Euc q → ℝ} (hΨm : Measurable Ψ_in)
    (hΨ_range : ∀ X : Euc q, 0 ≤ Ψ_in X ∧ Ψ_in X ≤ 1)
    (hΨ_one : ∀ X ∈ A_in, Ψ_in X = 1) (hΨ_zero : ∀ X ∉ A, Ψ_in X = 0)
    (Z : Ω → Euc q) (hZm : Measurable Z) :
    ∫ ω, Ψ_in (Z ω) ∂P ≤ P.real {ω | Z ω ∈ A} ∧
      P.real {ω | Z ω ∈ A} ≤ ∫ ω, Ψ_in (Z ω) ∂P + P.real {ω | Z ω ∈ A \ A_in} := by
  let EA : Set Ω := {ω | Z ω ∈ A}
  let ED : Set Ω := {ω | Z ω ∈ A \ A_in}
  have hintΨ : Integrable (fun ω ↦ Ψ_in (Z ω)) P :=
    Integrable.of_bound (hΨm.comp hZm).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΨ_range (Z ω)).1]; exact (hΨ_range (Z ω)).2)
  have hEm : MeasurableSet EA := hAm.preimage hZm
  have hDm : MeasurableSet ED := (hAm.diff hAin_m).preimage hZm
  have hlb : ∫ ω, Ψ_in (Z ω) ∂P ≤ P.real EA := by
    have hpt : ∀ ω, Ψ_in (Z ω) ≤ EA.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      by_cases h : ω ∈ EA
      · rw [Set.indicator_of_mem h]; exact (hΨ_range (Z ω)).2
      · rw [Set.indicator_of_notMem h, hΨ_zero (Z ω) h]
    have hm := integral_mono hintΨ ((integrable_const (1 : ℝ)).indicator hEm) hpt
    have hind : EA.indicator (fun _ : Ω ↦ (1 : ℝ)) = EA.indicator 1 := rfl
    rwa [hind, integral_indicator_one hEm] at hm
  have hub : P.real EA ≤ ∫ ω, Ψ_in (Z ω) ∂P + P.real ED := by
    have hpt : ∀ ω, EA.indicator (fun _ ↦ (1 : ℝ)) ω ≤
        Ψ_in (Z ω) + ED.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      by_cases hA : ω ∈ EA
      · by_cases hIn : Z ω ∈ A_in
        · have hnotD : ω ∉ ED := fun hd ↦ hd.2 hIn
          rw [Set.indicator_of_mem hA, Set.indicator_of_notMem hnotD, hΨ_one (Z ω) hIn, add_zero]
        · have hD : ω ∈ ED := ⟨hA, hIn⟩
          rw [Set.indicator_of_mem hA, Set.indicator_of_mem hD]
          linarith [(hΨ_range (Z ω)).1]
      · have hnotD : ω ∉ ED := fun hd ↦ hA hd.1
        rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hnotD]
        linarith [(hΨ_range (Z ω)).1]
    have hm := integral_mono (g := fun ω ↦ Ψ_in (Z ω) + ED.indicator (fun _ ↦ (1 : ℝ)) ω)
      ((integrable_const (1 : ℝ)).indicator hEm)
      (hintΨ.add ((integrable_const (1 : ℝ)).indicator hDm)) hpt
    have hindA : EA.indicator (fun _ : Ω ↦ (1 : ℝ)) = EA.indicator 1 := rfl
    have hindD : ED.indicator (fun _ : Ω ↦ (1 : ℝ)) = ED.indicator 1 := rfl
    rw [integral_add hintΨ ((integrable_const (1 : ℝ)).indicator hDm), hindA, hindD,
      integral_indicator_one hEm, integral_indicator_one hDm] at hm
    exact hm
  exact ⟨hlb, hub⟩

/-- **Proposition 32c (`simplepro`, `two-sided-nonadaptive.tex:44-59`, [CDST15, Prop. 4.1])**:
let $\mathcal{A}_{in} \subseteq \mathcal{A} \subseteq \mathbb{R}^q$ be measurable sets and
$\Psi_{in} : \mathbb{R}^q \to [0, 1]$ a measurable function satisfying $\Psi_{in}(X) = 1$ for all
$X \in \mathcal{A}_{in}$ and $\Psi_{in}(X) = 0$ for all $X \notin \mathcal{A}$. Then for any random
variables $S$ and $T$,
$|\Pr[S \in \mathcal{A}] - \Pr[T \in \mathcal{A}]| \le |\mathbb{E}[\Psi_{in}(S)] -
\mathbb{E}[\Psi_{in}(T)]| + \max\{\Pr[S \in \mathcal{A} \setminus \mathcal{A}_{in}],
\Pr[T \in \mathcal{A} \setminus \mathcal{A}_{in}]\}$. -/
theorem prop_simplepro {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {q : ℕ} {A A_in : Set (Euc q)} (_hsub : A_in ⊆ A)
    (hAm : MeasurableSet A) (hAin_m : MeasurableSet A_in)
    {Ψ_in : Euc q → ℝ} (hΨm : Measurable Ψ_in)
    (hΨ_range : ∀ X : Euc q, 0 ≤ Ψ_in X ∧ Ψ_in X ≤ 1)
    (hΨ_one : ∀ X ∈ A_in, Ψ_in X = 1) (hΨ_zero : ∀ X ∉ A, Ψ_in X = 0)
    {S : Ω₁ → Euc q} {T : Ω₂ → Euc q} (hSm : Measurable S) (hTm : Measurable T) :
    |P₁.real {ω | S ω ∈ A} - P₂.real {ω | T ω ∈ A}| ≤
      |(∫ ω, Ψ_in (S ω) ∂P₁) - ∫ ω, Ψ_in (T ω) ∂P₂| +
        max (P₁.real {ω | S ω ∈ A \ A_in}) (P₂.real {ω | T ω ∈ A \ A_in}) := by
  obtain ⟨hS_lb, hS_ub⟩ := simplepro_sandwich P₁ hAm hAin_m hΨm hΨ_range hΨ_one hΨ_zero S hSm
  obtain ⟨hT_lb, hT_ub⟩ := simplepro_sandwich P₂ hAm hAin_m hΨm hΨ_range hΨ_one hΨ_zero T hTm
  have hd_abs := le_abs_self ((∫ ω, Ψ_in (S ω) ∂P₁) - ∫ ω, Ψ_in (T ω) ∂P₂)
  have hd_neg := neg_le_abs ((∫ ω, Ψ_in (S ω) ∂P₁) - ∫ ω, Ψ_in (T ω) ∂P₂)
  have hm1 := le_max_left (P₁.real {ω | S ω ∈ A \ A_in}) (P₂.real {ω | T ω ∈ A \ A_in})
  have hm2 := le_max_right (P₁.real {ω | S ω ∈ A \ A_in}) (P₂.real {ω | T ω ∈ A \ A_in})
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Papers.arxiv_2410_17958
