module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Milićević, "Good bounds for sets
   lacking skew corners", arXiv:2404.07180, https://arxiv.org/abs/2404.07180v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07180.Imbalance

/-!
# Unbalancing and Sifting Steps for Skew-Corner-Free Sets

This module formalizes Steps 3–4 of the density-increment argument for Luka Milićević's paper
*Good bounds for sets lacking skew corners* (`arXiv:2404.07180v1`) under standard Lean axioms:

1. **Unbalancing step** (`step3_unbalancing`): passing from a large `2r`-th vertical segments
   norm of `balancedFn B.carrier A` at scale `r` to a large `2(64 * r)`-th vertical segments norm
   of `setInd A` via Gowers–Hölder and the Kelley–Meka even-index binomial inequality.
2. **Sifting step** (`step4_sifting`): extracting `y'₀ ∈ (B.dilate μ).carrier` and dense subsets
   `D, Y ⊆ (B.dilate μ).carrier`, `Z ⊆ (B.dilate ν).carrier` with boosted joint fiber
   correlation on `D` and dense difference-set incidence `D ∩ (Y - Z)`.

## Main declarations

* `Papers.arxiv_2404_07180.step3_unbalancing`
* `Papers.arxiv_2404_07180.step4_sifting`

## Source correspondence

* Section 3, Steps 3–4 (`main.tex` lines 577–656): `step3_unbalancing`, `step4_sifting`.

## Formalization Notes

None in this file (see `README.md#formalization-notes` for Corollary 2, Lemma 3, Corollary 6,
and Lemma 10).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2404_07180

/-! ### 1. Step 3: Passing from Balanced Function to Set Indicator -/

section Step3Unbalancing

private lemma abs_finAvg_le_of_le {α : Type*} (S : Finset α) (f : α → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x ∈ S, |f x| ≤ M) : |finAvg S f| ≤ M := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hM
  · exact (abs_finAvg_le_finAvg_abs S f).trans ((finAvg_le_finAvg hf).trans_eq (finAvg_const hS M))

/-- **Unbalancing step**: passing from `balancedFn B.carrier A` at scale `r` to `setInd A` at
scale `64 * r` via vertical segments Gowers–Hölder and the Kelley–Meka even binomial inequality. -/
theorem step3_unbalancing {N : ℕ} [NeZero N] (B : BohrSet N) (hB_reg : B.IsRegular)
    {d : ℕ} (hd : 1 ≤ d) (hrank : B.rank ≤ d)
    {μ α δ : ℝ} (hμ0 : 0 < μ) (hα0 : 0 < α) (hδ0 : 0 < δ)
    {X : Finset (ZMod N)} {A : Finset (ZMod N × ZMod N)}
    (hcol : ∀ x ∈ X, (1 - (2 : ℝ) ^ (-13 : ℤ)) * α ≤ vertDensity B.carrier A x)
    {x₀ : ZMod N} {r : ℕ} (hr_even : Even r) (hr_pos : 2 ≤ r)
    (hδ_μ_lb : (α ^ 2 * δ) / 8 ≤ finAvg (B.dilate μ).carrier (fun a ↦ setInd X (x₀ + a)))
    (hδ_μ_ub : finAvg (B.dilate μ).carrier (fun a ↦ setInd X (x₀ + a)) ≤
      (1 + (2 : ℝ) ^ (-14 : ℤ)) * δ)
    (himbal : ((α ^ 2 * δ) / 16) ^ r ≤
      vsNorm B.carrier (B.dilate μ).carrier r
        (fun p ↦ balancedFn B.carrier A (x₀ + p.1, p.2)) ^ (2 * r))
    (hμ_unbal : μ ≤ (1 / ((2 : ℝ) ^ 20 * (d : ℝ))) * ((α ^ 4 * δ) / 32) ^ (64 * r)) :
    let δ_μ := finAvg (B.dilate μ).carrier (fun a ↦ setInd X (x₀ + a))
    (1 + 1 / 256 : ℝ) ^ (64 * r) * α ^ (2 * (64 * r)) * δ_μ ^ (64 * r) ≤
      vsNorm B.carrier (B.dilate μ).carrier (64 * r)
        (fun p ↦ setInd A (x₀ + p.1, p.2)) ^ (2 * (64 * r)) := by
  classical
  intro δ_μ
  let B_μ := B.dilate μ; let r' : ℕ := 64 * r
  let c₁ : ℝ := (2 : ℝ) ^ (-13 : ℤ); let c₂ : ℝ := (2 : ℝ) ^ (-14 : ℤ)
  have hr1 : 1 ≤ r := by omega
  have hr'1 : 1 ≤ r' := by dsimp [r']; omega
  have hr'_even : Even r' := Even.mul_left hr_even 64
  have hδ_μ_pos : 0 < δ_μ := (by positivity : 0 < (α ^ 2 * δ) / 8).trans_le hδ_μ_lb
  let f₀ : ZMod N × ZMod N → ℝ := fun p ↦ vertDensity B.carrier A (x₀ + p.1)
  let f₁ : ZMod N × ZMod N → ℝ := fun p ↦ balancedFn B.carrier A (x₀ + p.1, p.2)
  let F_u : (Fin r' → Bool) → Fin r' → ZMod N × ZMod N → ℝ := fun u i ↦ if u i then f₁ else f₀
  have hexpand : vsNorm B.carrier B_μ.carrier r' (fun p ↦ setInd A (x₀ + p.1, p.2)) ^ (2 * r') =
      ∑ u : Fin r' → Bool, ∑ v : Fin r' → Bool,
        vsInner B.carrier B_μ.carrier r' (F_u u) (F_u v) := by
    rw [vsNorm_pow_two_mul B.carrier B_μ.carrier hr'1, show
      (fun p : ZMod N × ZMod N ↦ setInd A (x₀ + p.1, p.2)) = f₀ + f₁ by
        ext p; change setInd A (x₀ + p.1, p.2) = f₀ p + f₁ p
        dsimp only [f₀, f₁]; rw [balancedFn_mk]; ring]
    exact vsInner_const_add B.carrier B_μ.carrier r' f₀ f₁
  have hmixed : vsInner B.carrier B_μ.carrier r' (fun _ ↦ f₁) (fun _ ↦ f₀) ≤
      (50 * (d : ℝ) * μ) ^ r' := by
    rw [vsInner_const]
    refine (finAvg_le_finAvg fun s hs ↦ (finAvg_le_finAvg fun _ _ ↦ ?_).trans_eq
      (finAvg_const B_μ.carrier_nonempty _)).trans_eq (finAvg_const B_μ.carrier_nonempty _)
    rw [← hr'_even.pow_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ r'
    rw [finAvg_comm B.carrier B_μ.carrier]
    refine abs_finAvg_le_of_le B_μ.carrier _ (by positivity) fun a _ ↦ ?_
    dsimp only [f₀, f₁]; rw [finAvg_mul_const, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_vertDensity_le_one _ _ _)).trans ?_
    have hbal_avg : finAvg B.carrier (fun y ↦ balancedFn B.carrier A (x₀ + a, y + s)) =
        finAvg B.carrier (fun y ↦ setInd A (x₀ + a, y + s)) -
          finAvg B.carrier (fun y ↦ setInd A (x₀ + a, y)) := by
      simp_rw [balancedFn_mk, finAvg_sub, finAvg_const B.carrier_nonempty, vertDensity_def]
    have hcv := chVar_single B hB_reg hμ0.le (Finset.singleton_subset_iff.mpr hs) 1
      (fun y _ ↦ setInd A (x₀ + a, y)) (fun _ _ ↦ abs_setInd_le_one _ _)
    simp only [finAvg_def, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, inv_one,
      one_mul, one_smul, Int.cast_one, abs_one, mul_one] at hcv
    simp_rw [← finAvg_def] at hcv; rw [hbal_avg, abs_sub_comm]
    exact (hcv.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank) (by positivity))).trans_eq
      (by ring)
  have hoff_diag : ∀ u v : Fin r' → Bool, u ≠ v →
      |vsInner B.carrier B_μ.carrier r' (F_u u) (F_u v)| ≤ 50 * (d : ℝ) * μ := fun u v hne ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    refine abs_vsInner_le_of_exists_le_pow B.carrier B_μ.carrier hr'1 hr'_even
      (by positivity) i₀ ?_ fun j ↦ ?_
    · dsimp only [F_u]; cases hu : u i₀ <;> cases hv : v i₀
      · exact absurd (hu.trans hv.symm) hi₀
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show vsInner B.carrier B_μ.carrier r' (fun _ ↦ f₀) (fun _ ↦ f₁) =
            vsInner B.carrier B_μ.carrier r' (fun _ ↦ f₁) (fun _ ↦ f₀) by
          rw [vsInner_const, vsInner_const, finAvg_comm B_μ.carrier B_μ.carrier]
          exact finAvg_congr rfl fun _ _ ↦ finAvg_congr rfl fun _ _ ↦ by
            congr 1; exact finAvg_congr rfl fun _ _ ↦ finAvg_congr rfl fun _ _ ↦ mul_comm _ _]
        exact hmixed
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hmixed
      · exact absurd (hu.trans hv.symm) hi₀
    · rw [vsInner_const]
      refine (finAvg_le_finAvg fun s _ ↦ (finAvg_le_finAvg fun s' _ ↦ ?_).trans_eq
        (finAvg_const B_μ.carrier_nonempty 1)).trans_eq (finAvg_const B_μ.carrier_nonempty 1)
      rw [← hr'_even.pow_abs]; refine (pow_le_pow_left₀ (abs_nonneg _) ?_ r').trans_eq (one_pow r')
      refine abs_finAvg_le_of_le B.carrier _ zero_le_one fun y _ ↦
        abs_finAvg_le_of_le B_μ.carrier _ zero_le_one fun a _ ↦ ?_
      rw [abs_mul]; dsimp only [F_u]
      have hb1 : |(if u j = true then f₁ else f₀) (a, y + s)| ≤ 1 := by
        cases u j
        · exact abs_vertDensity_le_one _ _ _
        · exact abs_balancedFn_le_one _ _ _
      have hb2 : |(if v j = true then f₁ else f₀) (a, y + s')| ≤ 1 := by
        cases v j
        · exact abs_vertDensity_le_one _ _ _
        · exact abs_balancedFn_le_one _ _ _
      exact (mul_le_of_le_one_left (abs_nonneg _) hb1).trans hb2
  have hsum_all : (∑ u : Fin r' → Bool, vsInner B.carrier B_μ.carrier r' (F_u u) (F_u u)) -
      (4 : ℝ) ^ r' * (50 * (d : ℝ) * μ) ≤
      ∑ u : Fin r' → Bool, ∑ v : Fin r' → Bool,
        vsInner B.carrier B_μ.carrier r' (F_u u) (F_u v) := by
    have hsum2 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ show
        (if u = v then vsInner B.carrier B_μ.carrier r' (F_u u) (F_u u) else 0) -
          50 * (d : ℝ) * μ ≤ vsInner B.carrier B_μ.carrier r' (F_u u) (F_u v) by
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte, sub_le_self_iff]; positivity
        · simp only [huv, ↓reduceIte, zero_sub]; exact (abs_le.mp (hoff_diag u v huv)).1
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum2
    linarith [show (2 : ℝ) ^ r' * ((2 : ℝ) ^ r' * (50 * (d : ℝ) * μ)) =
      (4 : ℝ) ^ r' * (50 * (d : ℝ) * μ) by rw [← mul_assoc, ← mul_pow]; norm_num]
  let Q : ZMod N × ZMod N → ℝ := fun ss' ↦
    finAvg B.carrier (fun y ↦ finAvg B_μ.carrier (fun a ↦ f₁ (a, y + ss'.1) * f₁ (a, y + ss'.2)))
  let V : ℝ := finAvg B_μ.carrier (fun a ↦ (f₀ (a, 0)) ^ 2)
  let diagTerm : ℕ → ℝ := fun k ↦ finAvg B_μ.carrier (fun s ↦ finAvg B_μ.carrier (fun s' ↦
    (finAvg B.carrier fun y ↦ finAvg B_μ.carrier fun a ↦ f₁ (a, y + s) * f₁ (a, y + s')) ^ k *
      (finAvg B.carrier fun y ↦ finAvg B_μ.carrier fun a ↦
        f₀ (a, y + s) * f₀ (a, y + s')) ^ (r' - k)))
  have hdiag_sum_lb : (1 + 1 / 128 : ℝ) ^ r' * α ^ (2 * r') * δ_μ ^ r' ≤
      ∑ u : Fin r' → Bool, vsInner B.carrier B_μ.carrier r' (F_u u) (F_u u) := by
    rw [sum_diag_vsInner_bool B.carrier B_μ.carrier r' f₀ f₁]
    change _ ≤ ∑ k ∈ Finset.range (r' + 1), (r'.choose k : ℝ) * diagTerm k
    have hterm_nn : ∀ k ∈ Finset.range (r' + 1), 0 ≤ (r'.choose k : ℝ) * diagTerm k := fun k hk ↦ by
      have hk_le : k ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      let uk : Fin r' → Bool := fun i ↦ decide (i.val < k)
      have huk_card : #(Finset.univ.filter fun i : Fin r' ↦ uk i = true) = k :=
        (Finset.card_bij (fun (j : Fin k) _ ↦ Fin.castLE hk_le j) (fun j _ ↦ by simp [uk, j.isLt])
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi ↦ ⟨⟨i.val, by simpa [uk] using hi⟩, Finset.mem_univ _, rfl⟩)).symm.trans
          (Fintype.card_fin k)
      have hbd := vsInner_bool_diag B.carrier B_μ.carrier r' f₀ f₁ uk
      rw [huk_card] at hbd
      dsimp only [diagTerm]
      rw [← hbd]
      exact mul_nonneg (Nat.cast_nonneg _) (vsInner_self_nonneg B.carrier B_μ.carrier r' _)
    have hIcc_sub : (Finset.Icc r r').filter Even ⊆ Finset.range (r' + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun k hk _ ↦ hterm_nn k hk)
    have hV_lb : ∀ k ≤ r', ((1 - c₁) ^ 2 * α ^ 2 * δ_μ) ^ (r' - k) ≤ V ^ (r' - k) := fun k _ ↦ by
      refine pow_le_pow_left₀ (by dsimp [c₁]; positivity) ?_ (r' - k)
      dsimp [V, f₀, δ_μ]; rw [← finAvg_const_mul]; refine finAvg_le_finAvg fun a _ ↦ ?_
      by_cases hx : x₀ + a ∈ X
      · rw [setInd_of_mem hx, mul_one]
        have hc1_nn : 0 ≤ (1 - c₁) * α := mul_nonneg (by dsimp [c₁]; norm_num) hα0.le
        nlinarith [pow_le_pow_left₀ hc1_nn (hcol (x₀ + a) hx) 2, mul_pow (1 - c₁) α 2]
      · rw [setInd_of_notMem hx, mul_zero]; exact sq_nonneg _
    have hQ_r : ((α ^ 2 * δ) / 16) ^ r ≤
        finAvg (B_μ.carrier ×ˢ B_μ.carrier) (fun ss' ↦ Q ss' ^ r) := by
      refine himbal.trans_eq ?_
      rw [vsNorm_pow_two_mul B.carrier B_μ.carrier hr1, vsInner_const, finAvg_product]
    have hk_lb : ∀ k ∈ (Finset.Icc r r').filter Even,
        ((r'.choose k : ℝ) * (1 / 32 : ℝ) ^ k) * ((1 - c₁) ^ (2 * r') * α ^ (2 * r') * δ_μ ^ r') ≤
          (r'.choose k : ℝ) * diagTerm k := fun k hk ↦ by
      obtain ⟨hk_Icc, hk_ev⟩ := Finset.mem_filter.mp hk
      obtain ⟨hrk, hk_le⟩ := Finset.mem_Icc.mp hk_Icc
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hfac_V : diagTerm k =
          finAvg (B_μ.carrier ×ˢ B_μ.carrier) (fun ss' ↦ Q ss' ^ k) * V ^ (r' - k) := by
        dsimp [diagTerm]; rw [finAvg_product, ← finAvg_mul_const]
        refine finAvg_congr rfl fun s _ ↦ ?_; rw [← finAvg_mul_const]
        refine finAvg_congr rfl fun s' _ ↦ ?_
        rw [show (finAvg B.carrier fun _ ↦ finAvg B_μ.carrier fun a ↦ f₀ (a, _) * f₀ (a, _)) = V by
          dsimp [f₀, V]; simp_rw [← sq]; exact finAvg_const B.carrier_nonempty _]
      rw [hfac_V]
      have hQ_k : ((α ^ 2 * δ) / 16) ^ k ≤
          finAvg (B_μ.carrier ×ˢ B_μ.carrier) (fun ss' ↦ Q ss' ^ k) := by
        have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hexp_eq : (((α ^ 2 * δ) / 16) ^ r) ^ ((k : ℝ) / (r : ℝ)) = ((α ^ 2 * δ) / 16) ^ k := by
          rw [← Real.rpow_natCast _ r, ← Real.rpow_mul (by positivity),
            mul_div_cancel₀ _ hr_ne, Real.rpow_natCast]
        exact hexp_eq ▸ (Real.rpow_le_rpow (by positivity) hQ_r (by positivity)).trans
          (finAvg_even_pow_rpow_le (B_μ.carrier ×ˢ B_μ.carrier) hr1 hrk hr_even hk_ev Q)
      have hδ_ge : δ_μ / (1 + c₂) ≤ δ := (div_le_iff₀' (by dsimp [c₂]; positivity)).mpr hδ_μ_ub
      have hQ_k' : (α ^ 2 * δ_μ / (16 * (1 + c₂))) ^ k ≤
          finAvg (B_μ.carrier ×ˢ B_μ.carrier) (fun ss' ↦ Q ss' ^ k) :=
        (pow_le_pow_left₀ (by dsimp [c₂]; positivity)
          ((by ring : α ^ 2 * δ_μ / (16 * (1 + c₂)) = (α ^ 2 / 16) * (δ_μ / (1 + c₂))).trans_le
            ((mul_le_mul_of_nonneg_left hδ_ge (by positivity)).trans_eq (by ring))) k).trans hQ_k
      have h32_le : (1 - c₁) ^ 2 * (1 / 32) ≤ 1 / (16 * (1 + c₂)) := by dsimp [c₁, c₂]; norm_num
      have halg : (1 / 32 : ℝ) ^ k * ((1 - c₁) ^ (2 * r') * α ^ (2 * r') * δ_μ ^ r') =
          (((1 - c₁) ^ 2 * (1 / 32)) ^ k * (α ^ 2 * δ_μ) ^ k) *
            ((1 - c₁) ^ 2 * α ^ 2 * δ_μ) ^ (r' - k) := by
        have hp1 : (1 - c₁) ^ (2 * r') = (1 - c₁) ^ (2 * k) * (1 - c₁) ^ (2 * (r' - k)) := by
          rw [← pow_add, show 2 * k + 2 * (r' - k) = 2 * r' by omega]
        have hp2 : α ^ (2 * r') = α ^ (2 * k) * α ^ (2 * (r' - k)) := by
          rw [← pow_add, show 2 * k + 2 * (r' - k) = 2 * r' by omega]
        have hp3 : δ_μ ^ r' = δ_μ ^ k * δ_μ ^ (r' - k) := by
          rw [← pow_add, show k + (r' - k) = r' by omega]
        rw [hp1, hp2, hp3]; simp only [pow_mul, mul_pow]; ring
      exact (halg.trans_le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [c₁]; positivity) h32_le k)
          (by positivity)) (by dsimp [c₁]; positivity))).trans
        (((by rw [← mul_pow]; ring : ((1 / (16 * (1 + c₂))) ^ k * (α ^ 2 * δ_μ) ^ k) *
            ((1 - c₁) ^ 2 * α ^ 2 * δ_μ) ^ (r' - k) =
          (α ^ 2 * δ_μ / (16 * (1 + c₂))) ^ k * ((1 - c₁) ^ 2 * α ^ 2 * δ_μ) ^ (r' - k)).trans_le
          (mul_le_mul hQ_k' (hV_lb k hk_le) (by dsimp [c₁]; positivity)
            (finAvg_nonneg fun _ _ ↦ hk_ev.pow_nonneg _))))
    have hkm := kelleyMeka_binomial_ineq hr_pos (by dsimp [r']; omega)
      (by norm_num : (0 : ℝ) < 1 / 32) (by norm_num)
      (by dsimp [r']; push_cast; linarith : 2 * (1 / 32 : ℝ)⁻¹ * (r : ℝ) ≤ (r' : ℝ))
    have hc1_64 : (1 + 1 / 128 : ℝ) ≤ (1 - c₁) ^ 2 * (1 + (1 / 32 : ℝ) / 2) := by
      dsimp [c₁]; norm_num
    have hpow_128 : (1 + 1 / 128 : ℝ) ^ r' ≤ (1 - c₁) ^ (2 * r') * (1 + (1 / 32 : ℝ) / 2) ^ r' :=
      (pow_le_pow_left₀ (by norm_num) hc1_64 r').trans_eq
        (by rw [mul_pow, ← pow_mul (1 - c₁) 2 r'])
    have h128_step : (1 + 1 / 128 : ℝ) ^ r' * α ^ (2 * r') * δ_μ ^ r' ≤
        (1 + (1 / 32 : ℝ) / 2) ^ r' * ((1 - c₁) ^ (2 * r') * α ^ (2 * r') * δ_μ ^ r') := by
      have hm := mul_le_mul_of_nonneg_right hpow_128 (by positivity : 0 ≤ α ^ (2 * r') * δ_μ ^ r')
      linarith [show (1 + 1 / 128 : ℝ) ^ r' * (α ^ (2 * r') * δ_μ ^ r') =
          (1 + 1 / 128 : ℝ) ^ r' * α ^ (2 * r') * δ_μ ^ r' by ring,
        show ((1 - c₁) ^ (2 * r') * (1 + (1 / 32 : ℝ) / 2) ^ r') * (α ^ (2 * r') * δ_μ ^ r') =
          (1 + (1 / 32 : ℝ) / 2) ^ r' * ((1 - c₁) ^ (2 * r') * α ^ (2 * r') * δ_μ ^ r') by ring]
    exact (h128_step.trans (mul_le_mul_of_nonneg_right hkm (by dsimp [c₁]; positivity))).trans
      ((Finset.sum_mul _ _ _).trans_le (Finset.sum_le_sum hk_lb))
  have herr_ub : (4 : ℝ) ^ r' * (50 * (d : ℝ) * μ) ≤
      (1 / 256 : ℝ) * α ^ (2 * r') * δ_μ ^ r' := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hd_μ : (d : ℝ) * μ ≤ (1 / (2 : ℝ) ^ 20) * ((α ^ 4 * δ) / 32) ^ r' := by
      have hm := mul_le_mul_of_nonneg_left hμ_unbal hd_pos.le
      rwa [show (d : ℝ) * ((1 / ((2 : ℝ) ^ 20 * (d : ℝ))) * ((α ^ 4 * δ) / 32) ^ r') =
        (1 / (2 : ℝ) ^ 20) * ((α ^ 4 * δ) / 32) ^ r' by field_simp [hd_pos.ne']] at hm
    have h4_32 : (4 : ℝ) ^ r' * ((α ^ 4 * δ) / 32) ^ r' ≤ α ^ (2 * r') * δ_μ ^ r' := by
      rw [← mul_pow, pow_mul α 2 r', ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        ((by ring : 4 * ((α ^ 4 * δ) / 32) = α ^ 2 * ((α ^ 2 * δ) / 8)).trans_le
          (mul_le_mul_of_nonneg_left hδ_μ_lb (by positivity))) r'
    have hm1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_μ
      (by positivity : 0 ≤ (4 : ℝ) ^ r')) (by norm_num : (0 : ℝ) ≤ 50)
    have hm2 := mul_le_mul (by norm_num : (50 / (2 : ℝ) ^ 20) ≤ 1 / 256) h4_32
      (by positivity) (by norm_num)
    linarith [show (4 : ℝ) ^ r' * (50 * (d : ℝ) * μ) = 50 * ((4 : ℝ) ^ r' * ((d : ℝ) * μ)) by ring,
      show 50 * ((4 : ℝ) ^ r' * ((1 / (2 : ℝ) ^ 20) * ((α ^ 4 * δ) / 32) ^ r')) =
        (50 / (2 : ℝ) ^ 20) * ((4 : ℝ) ^ r' * ((α ^ 4 * δ) / 32) ^ r') by ring,
      show (1 / 256 : ℝ) * (α ^ (2 * r') * δ_μ ^ r') =
        (1 / 256 : ℝ) * α ^ (2 * r') * δ_μ ^ r' by ring]
  have hpow_gap : (1 + 1 / 256 : ℝ) ^ r' + 1 / 256 ≤ (1 + 1 / 128 : ℝ) ^ r' := by
    have haux : ∀ m : ℕ, (1 + 1 / 256 : ℝ) ^ (m + 1) + 1 / 256 ≤ (1 + 1 / 128 : ℝ) ^ (m + 1) := by
      intro m; induction m with
      | zero => norm_num
      | succ k ih =>
        have hstep := mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 1 + 1 / 128)
        rw [pow_succ _ (k + 1), pow_succ _ (k + 1)]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1 / 256) (k + 1)]
    exact (show r' = (r' - 1) + 1 by omega) ▸ haux (r' - 1)
  rw [hexpand]
  have hgap_mul := mul_le_mul_of_nonneg_right hpow_gap
    (by positivity : 0 ≤ α ^ (2 * r') * δ_μ ^ r')
  linarith [hsum_all, hdiag_sum_lb, herr_ub,
    show ((1 + 1 / 256 : ℝ) ^ r' + 1 / 256) * (α ^ (2 * r') * δ_μ ^ r') =
      (1 + 1 / 256 : ℝ) ^ r' * α ^ (2 * r') * δ_μ ^ r' +
        (1 / 256 : ℝ) * α ^ (2 * r') * δ_μ ^ r' by ring,
    show (1 + 1 / 128 : ℝ) ^ r' * (α ^ (2 * r') * δ_μ ^ r') =
      (1 + 1 / 128 : ℝ) ^ r' * α ^ (2 * r') * δ_μ ^ r' by ring]

end Step3Unbalancing

/-! ### 2. Step 4: Sifting to Dense Bohr Subsets -/

section Step4Sifting

/-- **Sifting step**: from a large `2r'`-th vertical segments norm of `setInd A (x₀ + ·, ·)` at
scale `r' ≥ 2 ^ 22`, extract `y'₀ ∈ (B.dilate μ).carrier` and subsets `D, Y ⊆ (B.dilate μ).carrier`,
`Z ⊆ (B.dilate ν).carrier` of relative densities at least `(1 / 2) * α ^ (2 * r') * δ_μ ^ r'` with
joint fiber correlation at least `(1 + 1 / 512) * α ^ 2 * δ_μ` on `D` and dense difference-set
correlation `≥ (1 - 2 ^ (-12 : ℤ)) * β * γ`. -/
theorem step4_sifting {N : ℕ} [NeZero N] (B : BohrSet N) (hB_reg : B.IsRegular)
    {d : ℕ} (hd : 1 ≤ d) (hrank : B.rank ≤ d)
    {μ ν α δ δ_μ : ℝ} (hμ0 : 0 < μ) (hμ_le1 : μ ≤ 1) (hν0 : 0 < ν)
    (hα0 : 0 < α) (hδ0 : 0 < δ) (hδ_μ_lb : (α ^ 2 * δ) / 8 ≤ δ_μ)
    (hreg_μ : (B.dilate μ).IsRegular) {x₀ : ZMod N} {A : Finset (ZMod N × ZMod N)}
    {r' : ℕ} (hr'_ge : 2 ^ 22 ≤ r')
    (hunbal : (1 + 1 / 256 : ℝ) ^ r' * α ^ (2 * r') * δ_μ ^ r' ≤
      vsNorm B.carrier (B.dilate μ).carrier r' (fun p ↦ setInd A (x₀ + p.1, p.2)) ^ (2 * r'))
    (hν_ub : ν ≤ (1 / (100 * ((r' : ℝ) + 1) * (d : ℝ))) * ((α ^ 4 * δ) / 8) ^ r' * μ) :
    ∃ (y'₀ : ZMod N) (D Y Z : Finset (ZMod N)),
      y'₀ ∈ (B.dilate μ).carrier ∧ D ⊆ (B.dilate μ).carrier ∧
      Y ⊆ (B.dilate μ).carrier ∧ Z ⊆ (B.dilate ν).carrier ∧
      (∀ u ∈ D, (1 + 1 / 512 : ℝ) * α ^ 2 * δ_μ ≤
        finAvg (B.dilate μ).carrier (fun a ↦ finAvg B.carrier (fun b ↦
          setInd A (x₀ + a, b + u) * setInd A (x₀ + a, y'₀ + b)))) ∧
      (let β := (#Y : ℝ) / (#(B.dilate μ).carrier : ℝ)
       let γ := (#Z : ℝ) / (#(B.dilate ν).carrier : ℝ)
       (1 - (2 : ℝ) ^ (-12 : ℤ)) * β * γ ≤
         finAvg (B.dilate μ).carrier (fun y ↦ finAvg (B.dilate ν).carrier (fun z ↦
           setInd D (y - z) * setInd Y y * setInd Z z)) ∧
       (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' ≤ β ∧
       (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' ≤ γ ∧
       (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' ≤ (#D : ℝ) / (#(B.dilate μ).carrier : ℝ)) := by
  classical
  let B_μ := B.dilate μ; let B_ν := B.dilate ν; let c₃ : ℝ := (2 : ℝ) ^ (-12 : ℤ)
  have hc₃_nn : 0 ≤ c₃ := by dsimp [c₃]; norm_num
  have hr'1 : 1 ≤ r' := (by decide : 1 ≤ 2 ^ 22).trans hr'_ge
  have hδ_μ_pos : 0 < δ_μ := (by positivity : 0 < (α ^ 2 * δ) / 8).trans_le hδ_μ_lb
  have hexp_vs : vsNorm B.carrier B_μ.carrier r'
      (fun p ↦ setInd A (x₀ + p.1, p.2)) ^ (2 * r') =
      finAvg B_μ.carrier (fun y' ↦ finAvg B_μ.carrier (fun y ↦
        (finAvg B_μ.carrier (fun a ↦ finAvg B.carrier (fun b ↦
          setInd A (x₀ + a, b + y) * setInd A (x₀ + a, y' + b)))) ^ r')) := by
    rw [vsNorm_pow_two_mul B.carrier B_μ.carrier hr'1, vsInner_const,
      finAvg_comm B_μ.carrier B_μ.carrier]
    refine finAvg_congr rfl fun y' _ ↦ finAvg_congr rfl fun y _ ↦ ?_
    rw [finAvg_comm B.carrier B_μ.carrier]; congr 1
    exact finAvg_congr rfl fun _ _ ↦ finAvg_congr rfl fun b _ ↦ by rw [add_comm b y']
  have hsum_y' : ∑ _y' ∈ B_μ.carrier, (1 + 1 / 256 : ℝ) ^ r' * α ^ (2 * r') * δ_μ ^ r' ≤
      ∑ y' ∈ B_μ.carrier, finAvg B_μ.carrier (fun y ↦
        (finAvg B_μ.carrier (fun a ↦ finAvg B.carrier (fun b ↦
          setInd A (x₀ + a, b + y) * setInd A (x₀ + a, y' + b)))) ^ r') := by
    have h1 := hunbal.trans_eq hexp_vs; rw [finAvg_def] at h1; rw [Finset.sum_const, nsmul_eq_mul]
    exact (le_inv_mul_iff₀ (Nat.cast_pos.mpr B_μ.card_carrier_pos)).mp h1
  obtain ⟨y'₀, hy'₀_mem, hy'₀_ge⟩ := Finset.exists_le_of_sum_le B_μ.carrier_nonempty hsum_y'
  let g : ZMod N → ℝ := fun u ↦ finAvg B_μ.carrier (fun a ↦ finAvg B.carrier (fun b ↦
    setInd A (x₀ + a, b + u) * setInd A (x₀ + a, y'₀ + b)))
  have hg_nn : ∀ u, 0 ≤ g u := fun _ ↦
    finAvg_nonneg fun _ _ ↦ finAvg_nonneg fun _ _ ↦
      mul_nonneg (setInd_nonneg _ _) (setInd_nonneg _ _)
  have hg_le1 : ∀ u, g u ≤ 1 := fun _ ↦
    (finAvg_le_finAvg fun _ _ ↦ (finAvg_le_finAvg fun _ _ ↦
      (mul_le_of_le_one_left (setInd_nonneg _ _) (setInd_le_one _ _)).trans
        (setInd_le_one _ _)).trans_eq (finAvg_const B.carrier_nonempty 1)).trans_eq
      (finAvg_const B_μ.carrier_nonempty 1)
  let D : Finset (ZMod N) := B_μ.carrier.filter fun u ↦ (1 + 1 / 512 : ℝ) * α ^ 2 * δ_μ ≤ g u
  have hsift_avg : α ^ (2 * r') * δ_μ ^ r' ≤
      finAvg B_μ.carrier (fun y ↦ (setInd D y - (1 - c₃)) * (g y) ^ r') := by
    have hexp_pow : c₃ * (1 + 1 / 256 : ℝ) ^ r' - (1 + 1 / 512 : ℝ) ^ r' ≥ 1 := by
      have hbern : (2 : ℝ) ≤ (1 + 1 / 513 : ℝ) ^ 1024 :=
        (by norm_num : (2 : ℝ) ≤ 1 + (1024 : ℕ) * (1 / 513 : ℝ)).trans
          (one_add_mul_le_pow (by norm_num) 1024)
      have h13 : (8192 : ℝ) ≤ (1 + 1 / 513 : ℝ) ^ r' :=
        ((by norm_num : (8192 : ℝ) = (2 : ℝ) ^ 13).trans_le
          ((pow_le_pow_left₀ (by norm_num) hbern 13).trans_eq (pow_mul _ _ _).symm)).trans
          (pow_le_pow_right₀ (by norm_num) ((by decide : 1024 * 13 ≤ 2 ^ 22).trans hr'_ge))
      have hc3_mul : (2 : ℝ) ≤ c₃ * (1 + 1 / 513 : ℝ) ^ r' := by dsimp [c₃]; linarith only [h13]
      have hm := mul_le_mul_of_nonneg_right hc3_mul (by positivity : 0 ≤ (1 + 1 / 512 : ℝ) ^ r')
      rw [show (1 + 1 / 256 : ℝ) ^ r' = (1 + 1 / 513 : ℝ) ^ r' * (1 + 1 / 512 : ℝ) ^ r' by
        rw [← mul_pow]; congr 1; norm_num, ← mul_assoc]
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1 + 1 / 512) (n := r')]
    have hpt_sift : ∀ y ∈ B_μ.carrier,
        c₃ * (g y) ^ r' - ((1 + 1 / 512 : ℝ) * α ^ 2 * δ_μ) ^ r' ≤
          (setInd D y - (1 - c₃)) * (g y) ^ r' := fun y hy ↦ by
      by_cases hyD : y ∈ D
      · rw [setInd_of_mem hyD, show (1 : ℝ) - (1 - c₃) = c₃ by ring]
        linarith [(by positivity : 0 ≤ ((1 + 1 / 512 : ℝ) * α ^ 2 * δ_μ) ^ r')]
      · rw [setInd_of_notMem hyD]
        have hlt : g y < (1 + 1 / 512 : ℝ) * α ^ 2 * δ_μ := by
          by_contra hge; push Not at hge; exact hyD (Finset.mem_filter.mpr ⟨hy, hge⟩)
        linarith only [pow_le_pow_left₀ (hg_nn y) hlt.le r']
    have hstep1 := (le_mul_of_one_le_left (by positivity : 0 ≤ α ^ (2 * r') * δ_μ ^ r')
      hexp_pow).trans_eq (by rw [mul_pow, mul_pow, pow_mul]; ring :
        (c₃ * (1 + 1 / 256 : ℝ) ^ r' - (1 + 1 / 512 : ℝ) ^ r') * (α ^ (2 * r') * δ_μ ^ r') =
        c₃ * ((1 + 1 / 256 : ℝ) ^ r' * α ^ (2 * r') * δ_μ ^ r') -
          ((1 + 1 / 512 : ℝ) * α ^ 2 * δ_μ) ^ r')
    exact (hstep1.trans (by linarith [mul_le_mul_of_nonneg_left hy'₀_ge hc₃_nn])).trans
      ((by rw [finAvg_sub, finAvg_const_mul, finAvg_const B_μ.carrier_nonempty] :
        c₃ * finAvg B_μ.carrier (fun y ↦ (g y) ^ r') - ((1 + 1 / 512 : ℝ) * α ^ 2 * δ_μ) ^ r' =
        finAvg B_μ.carrier (fun y ↦ c₃ * (g y) ^ r' -
          ((1 + 1 / 512 : ℝ) * α ^ 2 * δ_μ) ^ r')).trans_le (finAvg_le_finAvg hpt_sift))
  have hD_dens : (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' ≤ (#D : ℝ) / (#B_μ.carrier : ℝ) := by
    rw [← finAvg_setInd_of_subset (Finset.filter_subset _ _)]
    refine (by linarith [(by positivity : 0 < α ^ (2 * r') * δ_μ ^ r')] :
      (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' ≤ α ^ (2 * r') * δ_μ ^ r').trans
      (hsift_avg.trans (finAvg_le_finAvg fun y _ ↦ ?_))
    have hgnn : 0 ≤ (g y) ^ r' := pow_nonneg (hg_nn y) r'
    have hgle1 : (g y) ^ r' ≤ 1 := (pow_le_pow_left₀ (hg_nn y) (hg_le1 y) r').trans_eq (one_pow _)
    by_cases hyD : y ∈ D
    · rw [setInd_of_mem hyD]; have : 1 - (1 - c₃) ≤ 1 := by dsimp [c₃]; norm_num
      nlinarith
    · rw [setInd_of_notMem hyD]; have : 0 ≤ 1 - c₃ := by dsimp [c₃]; norm_num
      nlinarith
  let B_pi := Fintype.piFinset fun _ : Fin r' ↦ B.carrier
  let Bμ_pi := Fintype.piFinset fun _ : Fin r' ↦ B_μ.carrier
  have hgr'_eq : ∀ y : ZMod N, (g y) ^ r' = finAvg B_pi (fun t ↦ finAvg Bμ_pi (fun a ↦
      ∏ i : Fin r', setInd A (x₀ + a i, t i + y) * setInd A (x₀ + a i, y'₀ + t i))) := fun y ↦ by
    dsimp only [B_pi, Bμ_pi]
    have ht_prod : ∀ t : Fin r' → ZMod N,
        finAvg (Fintype.piFinset fun _ : Fin r' ↦ B_μ.carrier) (fun a ↦
          ∏ i : Fin r', setInd A (x₀ + a i, t i + y) * setInd A (x₀ + a i, y'₀ + t i)) =
          ∏ i : Fin r', finAvg B_μ.carrier (fun a ↦
            setInd A (x₀ + a, t i + y) * setInd A (x₀ + a, y'₀ + t i)) := fun t ↦
      finAvg_piFinset_prod (fun _ : Fin r' ↦ B_μ.carrier)
        (fun i a ↦ setInd A (x₀ + a, t i + y) * setInd A (x₀ + a, y'₀ + t i))
    simp_rw [ht_prod]
    rw [finAvg_piFinset_prod (fun _ : Fin r' ↦ B.carrier) (fun _ b ↦ finAvg B_μ.carrier (fun a ↦
      setInd A (x₀ + a, b + y) * setInd A (x₀ + a, y'₀ + b))),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; exact finAvg_comm B_μ.carrier B.carrier _
  let Bs : Fin (r' + 1) → BohrSet N := fun i ↦ if i.val < r' then B else B_μ
  have hBs_reg : ∀ i, (Bs i).IsRegular := fun i ↦ by
    dsimp only [Bs]; split_ifs
    · exact hB_reg
    · exact hreg_μ
  have hBs_rank : ∀ i, (Bs i).rank ≤ d := fun i ↦ by
    dsimp only [Bs]; split_ifs
    · exact hrank
    · dsimp only [B_μ]; rw [BohrSet.rank_dilate]; exact hrank
  have hρ_nn : 0 ≤ ν / μ := (div_pos hν0 hμ0).le
  have hY_sub : ∀ (_ : Fin 1) (i : Fin (r' + 1)),
      B_ν.carrier ⊆ ((Bs i).dilate (ν / μ)).carrier := fun _ i ↦ by
    dsimp only [Bs]; split_ifs
    · exact B.carrier_dilate_mono ((le_div_iff₀ hμ0).mpr (mul_le_of_le_one_right hν0.le hμ_le1))
    · dsimp only [B_μ, B_ν]; rw [B.dilate_dilate hμ0.le hρ_nn, div_mul_cancel₀ _ hμ0.ne']
  let ν_mat : Fin (r' + 1) → Fin 1 → ℤ := fun i _ ↦ if i.val < r' then 1 else -1
  let G_cv : (Fin (r' + 1) → ZMod N) → (Fin 1 → ZMod N) → (Fin r' → ZMod N) → ℝ :=
    fun w _ a ↦ (setInd D (w (Fin.last r')) - (1 - c₃)) *
      ∏ i : Fin r', (setInd A (x₀ + a i, w i.castSucc + w (Fin.last r')) *
        setInd A (x₀ + a i, y'₀ + w i.castSucc))
  have hG_cv_le : ∀ w z a, |G_cv w z a| ≤ 1 := fun w _ a ↦ by
    dsimp [G_cv]; rw [abs_mul, Finset.abs_prod]
    have h1 : |setInd D (w (Fin.last r')) - (1 - c₃)| ≤ 1 := by
      rcases setInd_zero_or_one D (w (Fin.last r')) with h0 | h1
      · rw [h0]; dsimp [c₃]; norm_num
      · rw [h1]; dsimp [c₃]; norm_num
    have h2 : (∏ i : Fin r', |setInd A (x₀ + a i, w i.castSucc + w (Fin.last r')) *
        setInd A (x₀ + a i, y'₀ + w i.castSucc)|) ≤ 1 :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_setInd_le_one _ _)).trans
          (abs_setInd_le_one _ _)).trans_eq Finset.prod_const_one
    exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) h1).trans h2
  have hcv := chVar_general Bs hBs_reg hBs_rank hρ_nn
    (fun _ : Fin 1 ↦ B_ν.carrier) hY_sub (fun _ : Fin r' ↦ B_μ.carrier) ν_mat G_cv hG_cv_le
  have hpi_snoc : ∀ H : (Fin (r' + 1) → ZMod N) → ℝ,
      finAvg (Fintype.piFinset fun i : Fin (r' + 1) ↦ (Bs i).carrier) H =
        finAvg B_pi (fun t ↦ finAvg B_μ.carrier (fun y ↦ H (Fin.snoc t y))) := fun H ↦ by
    rw [show (finAvg B_pi fun t ↦ finAvg B_μ.carrier fun y ↦ H (Fin.snoc t y)) =
        finAvg (B_pi ×ˢ B_μ.carrier) (fun ty ↦ H (Fin.snoc ty.1 ty.2)) from
      (finAvg_product B_pi B_μ.carrier (fun ty ↦ H (Fin.snoc ty.1 ty.2))).symm,
      finAvg_def, finAvg_def]
    have hbij : ∀ ty : (Fin r' → ZMod N) × ZMod N, ty ∈ B_pi ×ˢ B_μ.carrier ↔
        Fin.snoc ty.1 ty.2 ∈ Fintype.piFinset (fun i : Fin (r' + 1) ↦ (Bs i).carrier) := by
      intro ⟨t, y⟩; simp only [Finset.mem_product, B_pi, Fintype.mem_piFinset]
      refine ⟨fun ⟨ht, hy⟩ i ↦ ?_, fun h ↦
        ⟨fun j ↦ by simpa [Bs, Fin.val_castSucc, j.isLt] using h j.castSucc,
          by simpa [Bs] using h (Fin.last r')⟩⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
      · rw [show i = (⟨i.val, hlt⟩ : Fin r').castSucc from Fin.ext rfl, Fin.snoc_castSucc]
        simpa [Bs, hlt] using ht ⟨i.val, hlt⟩
      · rw [show i = Fin.last r' from Fin.ext heq, Fin.snoc_last]
        simpa [Bs] using hy
    have hinj : ∀ (u₁ : (Fin r' → ZMod N) × ZMod N), u₁ ∈ B_pi ×ˢ B_μ.carrier →
        ∀ (u₂ : (Fin r' → ZMod N) × ZMod N), u₂ ∈ B_pi ×ˢ B_μ.carrier →
        (Fin.snoc u₁.1 u₁.2 : Fin (r' + 1) → ZMod N) =
          (Fin.snoc u₂.1 u₂.2 : Fin (r' + 1) → ZMod N) → u₁ = u₂ := by
      intro ⟨_, _⟩ _ ⟨_, _⟩ _ h
      exact Prod.ext (by ext j; simpa using congrFun h j.castSucc)
        (by simpa using congrFun h (Fin.last r'))
    have hsurj : ∀ w ∈ Fintype.piFinset (fun i : Fin (r' + 1) ↦ (Bs i).carrier),
        ∃ ty, ∃ _ : ty ∈ B_pi ×ˢ B_μ.carrier, Fin.snoc ty.1 ty.2 = w := fun w hw ↦
      ⟨(Fin.init w, w (Fin.last r')), (hbij _).mpr (by simpa [Fin.snoc_init_self] using hw),
        Fin.snoc_init_self w⟩
    rw [(Finset.card_bij (fun ty _ ↦ Fin.snoc ty.1 ty.2) (fun ty hty ↦ (hbij ty).mp hty)
      hinj hsurj).symm]
    congr 1; exact (Finset.sum_bij (fun ty _ ↦ Fin.snoc ty.1 ty.2) (fun ty hty ↦ (hbij ty).mp hty)
      hinj hsurj (fun _ _ ↦ rfl)).symm
  have hpi_1 : ∀ H : (Fin 1 → ZMod N) → ℝ,
      finAvg (Fintype.piFinset fun _ : Fin 1 ↦ B_ν.carrier) H =
        finAvg B_ν.carrier (fun z ↦ H (fun _ ↦ z)) := fun H ↦ by
    rw [finAvg_def, finAvg_def, show #(Fintype.piFinset fun _ : Fin 1 ↦ B_ν.carrier) =
      #B_ν.carrier by simp [Fintype.card_piFinset]]; congr 1
    exact (Finset.sum_bij (fun z _ ↦ fun _ : Fin 1 ↦ z)
      (fun _ hz ↦ Fintype.mem_piFinset.mpr fun _ ↦ hz) (fun _ _ _ _ h ↦ congrFun h 0)
      (fun f hf ↦ ⟨f 0, Fintype.mem_piFinset.mp hf 0, by ext i; rw [Subsingleton.elim i 0]⟩)
      (fun _ _ ↦ rfl)).symm
  let shTerm : (Fin r' → ZMod N) × (Fin r' → ZMod N) → ZMod N → ZMod N → ℝ := fun ta y z ↦
    (setInd D (y - z) - (1 - c₃)) * (∏ i : Fin r', setInd A (x₀ + ta.2 i, ta.1 i + y)) *
      (∏ i : Fin r', setInd A (x₀ + ta.2 i, y'₀ + ta.1 i + z))
  have hunshifted_eq :
      finAvg (Fintype.piFinset fun i ↦ (Bs i).carrier) (fun w ↦
        finAvg (Fintype.piFinset fun _ : Fin 1 ↦ B_ν.carrier) (fun z ↦
          finAvg Bμ_pi (fun a ↦ G_cv w z a))) =
      finAvg B_μ.carrier (fun y ↦ (setInd D y - (1 - c₃)) * (g y) ^ r') := by
    dsimp only [G_cv]
    simp_rw [finAvg_const (Fintype.piFinset_nonempty.mpr fun _ ↦ B_ν.carrier_nonempty)]
    rw [hpi_snoc, finAvg_comm B_pi B_μ.carrier]; refine finAvg_congr rfl fun y _ ↦ ?_
    simp_rw [Fin.snoc_last, Fin.snoc_castSucc]
    rw [hgr'_eq y, ← finAvg_const_mul]; refine finAvg_congr rfl fun _ _ ↦ ?_
    rw [← finAvg_const_mul]
  have hshifted_eq :
      finAvg (Fintype.piFinset fun i ↦ (Bs i).carrier) (fun w ↦
        finAvg (Fintype.piFinset fun _ : Fin 1 ↦ B_ν.carrier) (fun z ↦
          finAvg Bμ_pi (fun a ↦ G_cv (fun i ↦ w i + ∑ j : Fin 1, ν_mat i j • z j) z a))) =
      finAvg (B_pi ×ˢ Bμ_pi) (fun ta ↦
        finAvg B_μ.carrier (fun y ↦ finAvg B_ν.carrier (fun z ↦ shTerm ta y z))) := by
    rw [hpi_snoc]; simp_rw [hpi_1]; rw [finAvg_product B_pi Bμ_pi]
    refine finAvg_congr rfl fun t _ ↦ ?_
    rw [finAvg_congr rfl fun _ _ ↦ finAvg_comm B_ν.carrier Bμ_pi _,
      finAvg_comm B_μ.carrier Bμ_pi]
    refine finAvg_congr rfl fun a _ ↦ finAvg_congr rfl fun y _ ↦ finAvg_congr rfl fun z _ ↦ ?_
    dsimp only [G_cv, ν_mat, shTerm]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.val_last,
      lt_self_iff_false, ↓reduceIte, Fin.snoc_last, Fin.val_castSucc, Fin.is_lt,
      Fin.snoc_castSucc, neg_one_smul, one_smul, ← sub_eq_add_neg]
    rw [show (∏ i : Fin r', setInd A (x₀ + a i, (t i + z) + (y - z)) *
        setInd A (x₀ + a i, y'₀ + (t i + z))) =
        (∏ i : Fin r', setInd A (x₀ + a i, t i + y)) *
          (∏ i : Fin r', setInd A (x₀ + a i, y'₀ + t i + z)) by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ by
        rw [show (t i + z) + (y - z) = t i + y by abel, add_assoc y'₀ (t i) z], mul_assoc]
  rw [hunshifted_eq, hshifted_eq] at hcv
  have hsup_ν : ((Finset.univ.sup fun p : Fin (r' + 1) × Fin 1 ↦
      (ν_mat p.1 p.2).natAbs : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast Finset.sup_le fun _ _ ↦ by dsimp [ν_mat]; split_ifs <;> decide
  have herr_cv : 50 * (ν / μ) * ((r' + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (d : ℝ) *
      ((Finset.univ.sup fun p : Fin (r' + 1) × Fin 1 ↦ (ν_mat p.1 p.2).natAbs : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have h100_pos : (0 : ℝ) < 100 * ((r' : ℝ) + 1) * (d : ℝ) := by positivity
    have hν_div := mul_le_mul_of_nonneg_left ((div_le_iff₀ hμ0).mpr hν_ub) h100_pos.le
    rw [show (100 * ((r' : ℝ) + 1) * (d : ℝ)) *
        ((1 / (100 * ((r' : ℝ) + 1) * (d : ℝ))) * ((α ^ 4 * δ) / 8) ^ r') =
        ((α ^ 4 * δ) / 8) ^ r' by field_simp [h100_pos.ne']] at hν_div
    have h4_le : ((α ^ 4 * δ) / 8) ^ r' ≤ α ^ (2 * r') * δ_μ ^ r' := by
      rw [pow_mul α 2 r', ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        ((by ring : (α ^ 4 * δ) / 8 = α ^ 2 * ((α ^ 2 * δ) / 8)).trans_le
          (mul_le_mul_of_nonneg_left hδ_μ_lb (by positivity))) r'
    push_cast
    have hm1 := mul_le_mul_of_nonneg_left hsup_ν
      (by positivity : 0 ≤ 50 * (ν / μ) * ((r' : ℝ) + 1) * 1 * (d : ℝ))
    linarith [show 50 * (ν / μ) * ((r' : ℝ) + 1) * 1 * (d : ℝ) * 1 =
      (1 / 2 : ℝ) * ((100 * ((r' : ℝ) + 1) * (d : ℝ)) * (ν / μ)) by ring]
  have hsh_lb : (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' ≤
      finAvg (B_pi ×ˢ Bμ_pi) (fun ta ↦
        finAvg B_μ.carrier (fun y ↦ finAvg B_ν.carrier (fun z ↦ shTerm ta y z))) := by
    have hdiff_le := (abs_le.mp (hcv.trans herr_cv)).2
    have h1 : (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' ≤
        finAvg B_μ.carrier (fun y ↦ (setInd D y - (1 - c₃)) * (g y) ^ r') -
          (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' := by
      have h2 := sub_le_sub_right hsift_avg ((1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r')
      rwa [show α ^ (2 * r') * δ_μ ^ r' - (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' =
        (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' by ring] at h2
    linarith only [h1, hdiff_le]
  have hne_ta : (B_pi ×ˢ Bμ_pi).Nonempty :=
    (Fintype.piFinset_nonempty.mpr fun _ ↦ B.carrier_nonempty).product
      (Fintype.piFinset_nonempty.mpr fun _ ↦ B_μ.carrier_nonempty)
  have hsum_ta : ∑ _ta ∈ B_pi ×ˢ Bμ_pi, (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' ≤
      ∑ ta ∈ B_pi ×ˢ Bμ_pi,
        finAvg B_μ.carrier (fun y ↦ finAvg B_ν.carrier (fun z ↦ shTerm ta y z)) := by
    rw [finAvg_def] at hsh_lb; rw [Finset.sum_const, nsmul_eq_mul]
    exact (le_inv_mul_iff₀ (Nat.cast_pos.mpr hne_ta.card_pos)).mp hsh_lb
  obtain ⟨⟨t₀, a₀⟩, _, hta_ge⟩ := Finset.exists_le_of_sum_le hne_ta hsum_ta
  let Y : Finset (ZMod N) := B_μ.carrier.filter fun y ↦ ∀ i : Fin r', (x₀ + a₀ i, t₀ i + y) ∈ A
  let Z : Finset (ZMod N) := B_ν.carrier.filter fun z ↦
    ∀ i : Fin r', (x₀ + a₀ i, y'₀ + t₀ i + z) ∈ A
  have hprod_ind : ∀ (S : Finset (ZMod N)) (P : ZMod N → Fin r' → ZMod N × ZMod N) (u : ZMod N),
      u ∈ S → (∏ i : Fin r', setInd A (P u i)) = setInd (S.filter fun w ↦ ∀ i, P w i ∈ A) u :=
    fun S P u hu ↦ by
      by_cases hall : ∀ i : Fin r', P u i ∈ A
      · rw [setInd_of_mem (Finset.mem_filter.mpr ⟨hu, hall⟩)]
        exact Finset.prod_eq_one fun i _ ↦ setInd_of_mem (hall i)
      · rw [setInd_of_notMem (fun hmem ↦ hall (Finset.mem_filter.mp hmem).2)]
        push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (setInd_of_notMem hi₀)
  let E_DYZ := finAvg B_μ.carrier (fun y ↦ finAvg B_ν.carrier (fun z ↦
    setInd D (y - z) * setInd Y y * setInd Z z))
  have hYZ_ineq : (1 - c₃) * ((#Y : ℝ) / (#B_μ.carrier : ℝ)) * ((#Z : ℝ) / (#B_ν.carrier : ℝ)) +
      (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' ≤ E_DYZ := by
    have hrew : finAvg B_μ.carrier (fun y ↦ finAvg B_ν.carrier (fun z ↦ shTerm (t₀, a₀) y z)) =
        E_DYZ - (1 - c₃) * ((#Y : ℝ) / (#B_μ.carrier : ℝ)) * ((#Z : ℝ) / (#B_ν.carrier : ℝ)) := by
      rw [finAvg_congr rfl fun y hy ↦ finAvg_congr rfl fun z hz ↦ show
          shTerm (t₀, a₀) y z =
          setInd D (y - z) * setInd Y y * setInd Z z - (1 - c₃) * setInd Y y * setInd Z z by
        dsimp only [shTerm]
        rw [hprod_ind B_μ.carrier (fun w i ↦ (x₀ + a₀ i, t₀ i + w)) y hy,
          hprod_ind B_ν.carrier (fun w i ↦ (x₀ + a₀ i, y'₀ + t₀ i + w)) z hz]
        ring]
      simp_rw [finAvg_sub, finAvg_const_mul, finAvg_mul_const]
      rw [finAvg_const_mul,
        finAvg_setInd_of_subset (Finset.filter_subset _ _),
        finAvg_setInd_of_subset (Finset.filter_subset _ _)]
    linarith only [hta_ge, hrew]
  refine ⟨y'₀, D, Y, Z, hy'₀_mem, Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, fun _ hu ↦ (Finset.mem_filter.mp hu).2, ?_⟩
  intro β γ
  have hc3_nn : 0 ≤ (1 - c₃) * β * γ := mul_nonneg (mul_nonneg (by dsimp [c₃]; norm_num)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  dsimp only [B_μ, B_ν, c₃, β, γ] at hYZ_ineq hc3_nn ⊢
  have hlhs_ge : (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' ≤ E_DYZ := by
    linarith only [hYZ_ineq, hc3_nn]
  have hle_β : E_DYZ ≤ (#Y : ℝ) / (#(B.dilate μ).carrier : ℝ) := by
    dsimp [E_DYZ, B_μ]; rw [← finAvg_setInd_of_subset (Finset.filter_subset _ _)]
    refine finAvg_le_finAvg fun y _ ↦ (finAvg_le_finAvg fun _ _ ↦ ?_).trans_eq
      (finAvg_const B_ν.carrier_nonempty _)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (setInd_le_one _ _) (setInd_nonneg _ _))
      (setInd_le_one _ _) (setInd_nonneg _ _) (by linarith [setInd_nonneg Y y])).trans_eq (by ring)
  have hle_γ : E_DYZ ≤ (#Z : ℝ) / (#(B.dilate ν).carrier : ℝ) := by
    dsimp [E_DYZ, B_ν]; rw [← finAvg_setInd_of_subset (Finset.filter_subset _ _),
      finAvg_comm B_μ.carrier (B.dilate ν).carrier]
    refine finAvg_le_finAvg fun _ _ ↦ (finAvg_le_finAvg fun _ _ ↦ ?_).trans_eq
      (finAvg_const B_μ.carrier_nonempty _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (setInd_le_one _ _) (setInd_le_one _ _)
      (setInd_nonneg _ _) zero_le_one) (setInd_nonneg _ _)).trans_eq (by ring)
  exact ⟨by dsimp only [E_DYZ, B_μ, B_ν] at hYZ_ineq; linarith only [hYZ_ineq,
      (by positivity : 0 < (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r')],
    hlhs_ge.trans hle_β, hlhs_ge.trans hle_γ, hD_dens⟩

end Step4Sifting

end Papers.arxiv_2404_07180
