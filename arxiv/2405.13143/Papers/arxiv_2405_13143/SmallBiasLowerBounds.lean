module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, symmetry, smoothing: I", arXiv:2405.13143,
   https://arxiv.org/abs/2405.13143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13143.DistAlpha
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.SmallBias.Pointwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Rounding, O'Donnell–Zhao Distinguisher, and Separation from Bounded Uniformity

This module formalizes deterministic symmetric Boolean rounding (L518), `claim:OZ-distinguish`
(with `claim_OZ_distinguish_kwise_counterexample`), and `thm:sbpn-vs-k-wise`
(`sbpn_vs_kwise_real`, `sbpn_vs_kwise_bool`, and `sbpn_vs_kwise_bool_uniform_counterexample`).
-/

public section

namespace Papers.arxiv_2405_13143

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators Cslib.Probability.PMF

/-! ### Deterministic symmetric Boolean rounding (`L518`), `claim:OZ-distinguish`,
  `thm:sbpn-vs-k-wise` -/

/-- **Unlabeled Claim (L518)**: if a bounded symmetric real function `f : BitString n → [-1, 1]`
distinguishes `D₁` from `D₂` by `ε`, then there exists a symmetric Boolean function `f'`
(`signVal ∘ f'`) with at least the same distinguishing advantage `ε`. -/
theorem exists_symmetric_bool_advantage_ge {n : ℕ} (D₁ D₂ : PMF (BitString n))
    {f : BitString n → ℝ} {ε : ℝ} (hf : IsSymmetricFun f) (hbd : ∀ x, |f x| ≤ 1)
    (hadv : (∑ x, (D₂ x).toReal * f x) + ε ≤ ∑ x, (D₁ x).toReal * f x) :
    ∃ f' : BooleanFunction n, f'.IsSymmetric ∧
      (∑ x, (D₂ x).toReal * signVal (f' x)) + ε ≤ ∑ x, (D₁ x).toReal * signVal (f' x) := by
  classical
  -- Deterministic optimal symmetric Boolean test: `false` (`+1`) iff `Pr[wt D₁ = w] ≥ Pr[wt D₂ =
  -- w]`
  let f' : BooleanFunction n := fun x =>
    decide (((D₁.map weightFin) (weightFin x)).toReal < ((D₂.map weightFin) (weightFin x)).toReal)
  have hf'_sym : f'.IsSymmetric := by
    intro x y hxy
    have hw : weightFin x = weightFin y := Fin.ext hxy
    simp only [f', hw]
  obtain ⟨g, hg⟩ := hf.exists_eq_comp_weight
  have hg_bd : ∀ w : Fin (n + 1), |g w.1| ≤ 1 := by
    intro w
    obtain ⟨x, hx⟩ := weightLayer_nonempty (Nat.lt_succ_iff.1 w.2)
    rw [← mem_weightLayer.1 hx, ← hg x]
    exact hbd x
  let s : Fin (n + 1) → ℝ := fun w =>
    if ((D₁.map weightFin) w).toReal < ((D₂.map weightFin) w).toReal then -1 else 1
  have hf'_sign (x : BitString n) : signVal (f' x) = s (weightFin x) := by
    simp only [f', s]
    by_cases h :
        ((D₁.map weightFin) (weightFin x)).toReal < ((D₂.map weightFin) (weightFin x)).toReal
    · simp only [h, decide_true, ↓reduceIte]; rfl
    · simp only [h, decide_false, ↓reduceIte]; rfl
  have hpush (D : PMF (BitString n)) (hfun : Fin (n + 1) → ℝ) :
      ∑ x : BitString n, (D x).toReal * hfun (weightFin x) =
        ∑ w : Fin (n + 1), ((D.map weightFin) w).toReal * hfun w :=
    (sum_map_mul D weightFin hfun).symm
  have hdiff_le :
      (∑ x, (D₁ x).toReal * f x) - (∑ x, (D₂ x).toReal * f x) ≤
        (∑ x, (D₁ x).toReal * signVal (f' x)) - (∑ x, (D₂ x).toReal * signVal (f' x)) := by
    simp_rw [hg, hf'_sign]
    change (∑ x, (D₁ x).toReal * (fun w : Fin (n + 1) => g w.1) (weightFin x)) -
        (∑ x, (D₂ x).toReal * (fun w : Fin (n + 1) => g w.1) (weightFin x)) ≤ _
    rw [hpush D₁ (fun w => g w.1), hpush D₂ (fun w => g w.1), hpush D₁ s, hpush D₂ s,
      ← sum_sub_distrib, ← sum_sub_distrib]
    simp_rw [← sub_mul]
    refine sum_le_sum fun w _ => ?_
    set Δ := ((D₁.map weightFin) w).toReal - ((D₂.map weightFin) w).toReal
    have h1 : Δ * g w.1 ≤ |Δ| := by
      calc Δ * g w.1 ≤ |Δ * g w.1| := le_abs_self _
        _ = |Δ| * |g w.1| := abs_mul _ _
        _ ≤ |Δ| * 1 := mul_le_mul_of_nonneg_left (hg_bd w) (abs_nonneg _)
        _ = |Δ| := mul_one _
    have h2 : Δ * s w = |Δ| := by
      simp only [s, Δ]
      split_ifs with hlt
      · rw [abs_of_neg (sub_neg.2 hlt)]; ring
      · rw [abs_of_nonneg (sub_nonneg.2 (not_lt.1 hlt))]; ring
    linarith
  exact ⟨f', hf'_sym, by linarith⟩

/-- `{0, 1}`-valued corollary of `exists_symmetric_bool_advantage_ge`: if a bounded symmetric
real function `f : BitString n → [-1, 1]` distinguishes `D₁` from `D₂` by `ε`, then there exists
a symmetric Boolean function `f''` whose `bitVal` expectation distinguishes `D₁` from `D₂` by
at least `ε / 2`. -/
theorem exists_symmetric_bool_bitVal_advantage_ge {n : ℕ} (D₁ D₂ : PMF (BitString n))
    {f : BitString n → ℝ} {ε : ℝ} (hf : IsSymmetricFun f) (hbd : ∀ x, |f x| ≤ 1)
    (hadv : (∑ x, (D₂ x).toReal * f x) + ε ≤ ∑ x, (D₁ x).toReal * f x) :
    ∃ f'' : BooleanFunction n, f''.IsSymmetric ∧
      (∑ x, (D₂ x).toReal * bitVal ℝ (f'' x)) + ε / 2 ≤
        ∑ x, (D₁ x).toReal * bitVal ℝ (f'' x) := by
  obtain ⟨f', hf'_sym, hf'_adv⟩ := exists_symmetric_bool_advantage_ge D₁ D₂ hf hbd hadv
  let f'' : BooleanFunction n := fun x => !f' x
  have hf''_sym : f''.IsSymmetric := fun x y hxy => congrArg Bool.not (hf'_sym x y hxy)
  have hbit (b : Bool) : bitVal ℝ (!b) = (1 + signVal b) / 2 := by
    cases b <;> norm_num [bitVal, signVal]
  have hsum (D : PMF (BitString n)) :
      ∑ x, (D x).toReal * bitVal ℝ (f'' x) = (1 + ∑ x, (D x).toReal * signVal (f' x)) / 2 := by
    simp_rw [f'', hbit]
    have h1 : ∑ x, (D x).toReal * ((1 + signVal (f' x)) / 2) =
        ((∑ x, (D x).toReal) + ∑ x, (D x).toReal * signVal (f' x)) / 2 := by
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun x _ => by ring
    rw [h1, sum_toReal]
  refine ⟨f'', hf''_sym, ?_⟩
  rw [hsum D₁, hsum D₂]
  linarith

/-- Exact third moment of the level-`(2k)` elementary symmetric character sum under uniform:
`𝔼_x [(∑_{|S|=2k} χ_S(x))^3] = C(n, 2k) * C(2k, k) * C(n - 2k, k)`. -/
private theorem expect_krawtchoukEval_two_cube (n k : ℕ) (_h2kn : 2 * k ≤ n) :
    𝔼 x : BitString n, Real.krawtchoukEval 2 n (2 * k) (weight x) ^ 3 =
      (n.choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) * ((n - 2 * k).choose k : ℝ) := by
  classical
  set P := (univ : Finset (Fin n)).powersetCard (2 * k)
  simp_rw [← sum_powersetCard_chi_eq_krawtchoukEval]
  have hcube (x : BitString n) :
      (∑ S ∈ P, chi ℝ S x) ^ 3 =
        ∑ S ∈ P, ∑ T ∈ P, ∑ R ∈ P, chi ℝ (symmDiff (symmDiff S T) R) x := by
    rw [pow_succ, sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun T _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun R _ => ?_
    rw [chi_mul_chi, chi_mul_chi]
  change 𝔼 x : BitString n, (∑ S ∈ P, chi ℝ S x) ^ 3 = _
  simp_rw [hcube]
  rw [expect_sum_comm]
  have hinner1 (S : Finset (Fin n)) (hS : S ∈ P) :
      𝔼 x : BitString n, ∑ T ∈ P, ∑ R ∈ P, chi ℝ (symmDiff (symmDiff S T) R) x =
        ((2 * k).choose k : ℝ) * ((n - 2 * k).choose k : ℝ) := by
    rw [expect_sum_comm]
    have hinner2 (T : Finset (Fin n)) :
        𝔼 x : BitString n, ∑ R ∈ P, chi ℝ (symmDiff (symmDiff S T) R) x =
          if symmDiff S T ∈ P then 1 else 0 := by
      rw [expect_sum_comm]
      simp_rw [expect_chi]
      have hiff (R : Finset (Fin n)) : (symmDiff (symmDiff S T) R = ∅) ↔ R = symmDiff S T := by
        rw [← bot_eq_empty, symmDiff_eq_bot, eq_comm]
      simp_rw [hiff]
      by_cases hmem : symmDiff S T ∈ P
      · simp only [hmem, ↓reduceIte]
        rw [sum_eq_single (symmDiff S T)]
        · simp
        · intro R _ hR; simp only [hR, ↓reduceIte]
        · intro hnot; exact absurd hmem hnot
      · simp only [hmem, ↓reduceIte]
        refine sum_eq_zero fun R hR => ?_
        have hne : R ≠ symmDiff S T := fun h => hmem (h ▸ hR)
        simp only [hne, ↓reduceIte]
    simp_rw [hinner2]
    rw [sum_boole]
    have hScard : #S = 2 * k := (mem_powersetCard.1 hS).2
    have hSc_card : #(Sᶜ : Finset (Fin n)) = n - 2 * k := by
      rw [card_compl, Fintype.card_fin, hScard]
    -- Bijection between `{T ∈ P | symmDiff S T ∈ P}` and `S.powersetCard k ×ˢ Sᶜ.powersetCard k`
    have hcard_bij : (P.filter fun T => symmDiff S T ∈ P).card =
        (S.powersetCard k ×ˢ Sᶜ.powersetCard k).card := by
      refine card_bij (fun T _ => (T ∩ S, T \ S)) (fun T hT => ?_) (fun T₁ _ T₂ _ hEq => ?_)
        (fun p hp => ?_)
      · have hTP : T ∈ P := (mem_filter.1 hT).1
        have hST_P : symmDiff S T ∈ P := (mem_filter.1 hT).2
        have hTcard : #T = 2 * k := (mem_powersetCard.1 hTP).2
        have hSTcard : #(symmDiff S T) = 2 * k := (mem_powersetCard.1 hST_P).2
        have h1 := card_sdiff_add_card_inter S T
        have h2 := card_sdiff_add_card_inter T S
        rw [inter_comm T S] at h2
        have hdisj : Disjoint (S \ T) (T \ S) := disjoint_left.2 fun a ha hb =>
          (mem_sdiff.1 ha).2 (mem_sdiff.1 hb).1
        have hsd : #(symmDiff S T) = #(S \ T) + #(T \ S) := by
          rw [symmDiff_def, card_union_of_disjoint hdisj]
        have hinter : #(T ∩ S) = k := by rw [inter_comm]; omega
        have hsdiff : #(T \ S) = k := by omega
        refine mem_product.2 ⟨mem_powersetCard.2 ⟨inter_subset_right, hinter⟩,
          mem_powersetCard.2 ⟨fun a ha => mem_compl.2 (mem_sdiff.1 ha).2, hsdiff⟩⟩
      · have h1 : T₁ ∩ S = T₂ ∩ S := congrArg Prod.fst hEq
        have h2 : T₁ \ S = T₂ \ S := congrArg Prod.snd hEq
        rw [← sdiff_union_inter T₁ S, ← sdiff_union_inter T₂ S, h1, h2]
      · rcases mem_product.1 hp with ⟨hp1, hp2⟩
        rcases mem_powersetCard.1 hp1 with ⟨hsub1, hc1⟩
        rcases mem_powersetCard.1 hp2 with ⟨hsub2, hc2⟩
        have hdisj : Disjoint p.1 p.2 := disjoint_left.2 fun a ha1 ha2 =>
          mem_compl.1 (hsub2 ha2) (hsub1 ha1)
        have hinter : (p.1 ∪ p.2) ∩ S = p.1 := by
          ext a; simp only [mem_inter, mem_union]
          exact ⟨by rintro ⟨h1 | h2, hS'⟩; exacts [h1, absurd hS' (mem_compl.1 (hsub2 h2))],
            fun h1 => ⟨Or.inl h1, hsub1 h1⟩⟩
        have hsdiff : (p.1 ∪ p.2) \ S = p.2 := by
          ext a; simp only [mem_sdiff, mem_union]
          exact ⟨by rintro ⟨h1 | h2, hS'⟩; exacts [absurd (hsub1 h1) hS', h2],
            fun h2 => ⟨Or.inr h2, mem_compl.1 (hsub2 h2)⟩⟩
        have hTcard : #(p.1 ∪ p.2) = 2 * k := by
          rw [card_union_of_disjoint hdisj, hc1, hc2]; omega
        have hSTcard : #(symmDiff S (p.1 ∪ p.2)) = 2 * k := by
          have hdisj2 : Disjoint (S \ (p.1 ∪ p.2)) ((p.1 ∪ p.2) \ S) :=
            disjoint_left.2 fun a ha hb => (mem_sdiff.1 ha).2 (mem_sdiff.1 hb).1
          rw [symmDiff_def, card_union_of_disjoint hdisj2, hsdiff, hc2]
          have hSdiff : S \ (p.1 ∪ p.2) = S \ p.1 := by
            ext a; simp only [mem_sdiff, mem_union, not_or]
            exact ⟨fun ⟨haS, ha1, _⟩ => ⟨haS, ha1⟩,
              fun ⟨haS, ha1⟩ => ⟨haS, ha1, fun ha2 => mem_compl.1 (hsub2 ha2) haS⟩⟩
          rw [hSdiff, card_sdiff_of_subset hsub1, hScard, hc1]; omega
        refine ⟨p.1 ∪ p.2, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hTcard⟩,
          mem_powersetCard.2 ⟨subset_univ _, hSTcard⟩⟩, Prod.ext hinter hsdiff⟩
    rw [hcard_bij, card_product, card_powersetCard, card_powersetCard, hScard, hSc_card,
      Nat.cast_mul]
  rw [sum_congr rfl hinner1, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

/-- **Claim (`claim:OZ-distinguish`, sharp form)**: for `1 ≤ k`, `2 k ≤ n`,
`0 < α ≤ 1 / (100 e)`, setting `β = 1 / (100 log (1 / α))` and
`f_β(x) = min 1 (β^k C(n, 2k)^(-1/2) K_n(2k, wt x))`, we have `f_β` symmetric, `|f_β x| ≤ 1`,
and `𝔼[f_β(D_α)] - 𝔼[f_β(Q)] ≥ (α * β)^k / 2` for every `(2k)`-wise uniform distribution `Q`. -/
theorem distAlpha_oz_distinguish {n k : ℕ} (hk1 : 1 ≤ k) (h2kn : 2 * k ≤ n) {α : ℝ}
    (hα_pos : 0 < α) (hα_small : α ≤ 1 / (100 * Real.exp 1)) :
    let β := 1 / (100 * Real.log (1 / α))
    let f_β : BitString n → ℝ := fun x =>
      min 1 (β ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
        Real.krawtchoukEval 2 n (2 * k) (weight x))
    0 < β ∧ IsSymmetricFun f_β ∧ (∀ x, |f_β x| ≤ 1) ∧
    ∀ Q : PMF (BitString n), IsKWiseIndependent (2 * k) Q →
      (∑ x, (Q x).toReal * f_β x) + (α * β) ^ k / 2 ≤
        ∑ x, (distAlpha n k hk1 h2kn α hα_pos.le (hα_small.trans (by
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by linarith [Real.exp_pos 1]))) x).toReal *
          f_β x := by
  classical
  have hα_le5e : α ≤ 1 / (5 * Real.exp 1) :=
    hα_small.trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [Real.exp_pos 1]))
  set L : ℝ := Real.log (1 / α)
  have h1α_ge : 100 * Real.exp 1 ≤ 1 / α := by
    rwa [le_div_iff₀ hα_pos, ← le_div_iff₀' (show (0 : ℝ) < 100 * Real.exp 1 by positivity)]
  have hL_ge : 5 ≤ L := by
    have h1 : Real.log (100 * Real.exp 1) ≤ L := Real.log_le_log (by positivity) h1α_ge
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at h1
    have h100 : (4 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have hlt : Real.exp 1 ^ 4 < (100 : ℝ) := by
        calc Real.exp 1 ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
          _ ≤ 100 := by norm_num
      exact hlt.le
    linarith
  have hL_pos : 0 < L := by linarith
  set β : ℝ := 1 / (100 * L)
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ 1 / 500 := by
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hβ_le5e : β ≤ 1 / (5 * Real.exp 1) := by
    refine hβ_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
    linarith [Real.exp_one_lt_d9]
  let p_β : BitString n → ℝ := fun x =>
    β ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * Real.krawtchoukEval 2 n (2 * k) (weight x)
  let f_β : BitString n → ℝ := fun x => min 1 (p_β x)
  have hf_sym : IsSymmetricFun f_β := fun x y hxy => by simp [f_β, p_β, hxy]
  have hf_bd : ∀ x, |f_β x| ≤ 1 := by
    intro x
    rw [abs_le]
    refine ⟨?_, min_le_left _ _⟩
    refine le_min (by norm_num) ?_
    have hnn := distAlphaWeight_nonneg hk1 h2kn hβ_pos.le hβ_le5e x
    rw [distAlphaWeight_eq] at hnn
    have h1 := nonneg_of_mul_nonneg_right hnn (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n)
    linarith
  refine ⟨hβ_pos, hf_sym, hf_bd, fun Q hQ => ?_⟩
  set D := distAlpha n k hk1 h2kn α hα_pos.le hα_le5e
  have hc_pos : (0 : ℝ) < (n.choose (2 * k) : ℝ) := Nat.cast_pos.2 (Nat.choose_pos h2kn)
  -- Step 1: `𝔼[f_β(Q)] ≤ 𝔼[p_β(Q)] = 𝔼[p_β(U)] = 0`
  have hp_deg : p_β ∈ lowDegree ℝ (Fin n) (2 * k) := by
    have hp_eq : p_β = (β ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹) •
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard (2 * k), chi ℝ S := by
      funext x
      simp only [p_β, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        sum_powersetCard_chi_eq_krawtchoukEval]
    rw [hp_eq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S hS => ?_)
    rw [← (mem_powersetCard.1 hS).2]
    exact chi_mem_lowDegree S
  have hp_expect_zero : 𝔼 x : BitString n, p_β x = 0 := by
    simp only [p_β, ← mul_expect]
    have h0 : 𝔼 x : BitString n, Real.krawtchoukEval 2 n (2 * k) (weight x) = 0 := by
      simp_rw [← sum_powersetCard_chi_eq_krawtchoukEval]
      rw [expect_sum_comm]
      refine sum_eq_zero fun S hS => ?_
      have hne : S ≠ ∅ := by
        intro h; have hc := (mem_powersetCard.1 hS).2; rw [h, card_empty] at hc; omega
      simp only [expect_chi, hne, ↓reduceIte]
    rw [h0, mul_zero]
  have hEQ_le0 : ∑ x, (Q x).toReal * f_β x ≤ 0 := by
    calc ∑ x, (Q x).toReal * f_β x
        ≤ ∑ x, (Q x).toReal * p_β x :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (min_le_right _ _) ENNReal.toReal_nonneg
      _ = 𝔼 x, p_β x := IsKWiseIndependent.sum_mul_eq_expect_of_mem_lowDegree hQ hp_deg
      _ = 0 := hp_expect_zero
  -- Step 2: `𝔼[p_β(D)] = (α * β)^k`
  have hED_p : ∑ x, (D x).toReal * p_β x = (α * β) ^ k := by
    have h1 : ∑ x, (D x).toReal * p_β x =
        𝔼 x : BitString n,
          (1 + α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
            Real.krawtchoukEval 2 n (2 * k) (weight x)) * p_β x := by
      simp only [D, distAlpha_apply_toReal, distAlphaWeight_eq]
      rw [Fintype.expect_eq_sum_div_card, sum_div]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat, inv_pow, div_eq_inv_mul, mul_assoc]
    rw [h1]
    simp_rw [add_mul, one_mul]
    rw [expect_add_distrib, hp_expect_zero, zero_add]
    have hprod (x : BitString n) :
        α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * Real.krawtchoukEval 2 n (2 * k) (weight x) *
          p_β x =
        (α * β) ^ k * (n.choose (2 * k) : ℝ)⁻¹ * Real.krawtchoukEval 2 n (2 * k)
          (weight x) ^ 2 := by
      simp only [p_β]
      have hsq : (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ =
          (n.choose (2 * k) : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hc_pos.le]
      rw [mul_pow]
      linear_combination α ^ k * β ^ k * Real.krawtchoukEval 2 n (2 * k) (weight x) ^ 2 * hsq
    simp_rw [hprod]
    rw [← mul_expect, expect_krawtchoukEval_two_sq, mul_assoc, inv_mul_cancel₀ hc_pos.ne', mul_one]
  -- Step 3: `𝔼[p_β(D)^2] ≤ 1`
  have hED_p2 : ∑ x, (D x).toReal * p_β x ^ 2 ≤ 1 := by
    have h1 : ∑ x, (D x).toReal * p_β x ^ 2 =
        𝔼 x : BitString n,
          (1 + α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
            Real.krawtchoukEval 2 n (2 * k) (weight x)) * p_β x ^ 2 := by
      simp only [D, distAlpha_apply_toReal, distAlphaWeight_eq]
      rw [Fintype.expect_eq_sum_div_card, sum_div]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat, inv_pow, div_eq_inv_mul, mul_assoc]
    rw [h1]
    simp_rw [add_mul, one_mul]
    rw [expect_add_distrib]
    have hsq_inv : ((Real.sqrt (n.choose (2 * k) : ℝ))⁻¹) ^ 2 = (n.choose (2 * k) : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hc_pos.le]
    have htermA : 𝔼 x : BitString n, p_β x ^ 2 = β ^ (2 * k) := by
      have hp2 (x : BitString n) : p_β x ^ 2 =
          β ^ (2 * k) * (n.choose (2 * k) : ℝ)⁻¹ * Real.krawtchoukEval 2 n (2 * k)
            (weight x) ^ 2 := by
        simp only [p_β, mul_pow, hsq_inv, ← pow_mul, mul_comm k 2]
      simp_rw [hp2]
      rw [← mul_expect, expect_krawtchoukEval_two_sq, mul_assoc, inv_mul_cancel₀ hc_pos.ne',
        mul_one]
    have htermB : 𝔼 x : BitString n,
        α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * Real.krawtchoukEval 2 n (2 * k) (weight x) *
          p_β x ^ 2 ≤ (8 * α * β ^ 2) ^ k := by
      have hp3 (x : BitString n) :
          α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * Real.krawtchoukEval 2 n (2 * k)
            (weight x) *
            p_β x ^ 2 =
          (α * β ^ 2) ^ k * ((Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * (n.choose (2 * k) : ℝ)⁻¹) *
            Real.krawtchoukEval 2 n (2 * k) (weight x) ^ 3 := by
        simp only [p_β, mul_pow, hsq_inv]
        rw [← pow_mul, ← pow_mul, mul_comm k 2]
        ring
      simp_rw [hp3]
      rw [← mul_expect, expect_krawtchoukEval_two_cube n k h2kn]
      have hcancel : (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * (n.choose (2 * k) : ℝ)⁻¹ *
          ((n.choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) * ((n - 2 * k).choose k : ℝ)) =
          (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * ((2 * k).choose k : ℝ) *
            ((n - 2 * k).choose k : ℝ) := by
        field_simp [hc_pos.ne']
      rw [mul_assoc, hcancel]
      -- `C(n - 2k, k)^2 ≤ C(n, 2k) * C(2k, k)`
      have hbin : ((n - 2 * k).choose k : ℝ) ^ 2 ≤
        (n.choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) := by
        have htri : n.choose (2 * k) * (2 * k).choose k = n.choose k * (n - k).choose k := by
          have h1 := Nat.choose_mul (n := n) (k := 2 * k) (s := k) (by omega)
          have h2 : 2 * k - k = k := by omega
          have h3 : n - (2 * k - k) = n - k := by omega
          -- Use `choose_mul` with `k` and `2k`: `C(n, 2k) * C(2k, k) = C(n, k) * C(n - k, k)`
          have h4 := Nat.choose_mul (n := n) (k := 2 * k) (s := k) (by omega)
          simpa [h2, h3] using h4
        have hm1 : (n - 2 * k).choose k ≤ n.choose k := Nat.choose_le_choose k (by omega)
        have hm2 : (n - 2 * k).choose k ≤ (n - k).choose k := Nat.choose_le_choose k (by omega)
        have hnat : (n - 2 * k).choose k ^ 2 ≤ n.choose (2 * k) * (2 * k).choose k := by
          rw [htri, sq]; exact Nat.mul_le_mul hm1 hm2
        exact_mod_cast hnat
      have hbin_sqrt : ((n - 2 * k).choose k : ℝ) ≤
          Real.sqrt (n.choose (2 * k) : ℝ) * Real.sqrt ((2 * k).choose k : ℝ) := by
        rw [← Real.sqrt_mul hc_pos.le, Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
        exact hbin
      have h2k_le : ((2 * k).choose k : ℝ) ≤ 4 ^ k := by
        have hsum : (2 * k).choose k ≤ ∑ j ∈ range (2 * k + 1), (2 * k).choose j :=
          single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
        rw [Nat.sum_range_choose] at hsum
        have hcast : ((2 * k).choose k : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by exact_mod_cast hsum
        rwa [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at hcast
      have hcomb : (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * ((2 * k).choose k : ℝ) *
          ((n - 2 * k).choose k : ℝ) ≤ 8 ^ k := by
        calc _ ≤ (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * ((2 * k).choose k : ℝ) *
                (Real.sqrt (n.choose (2 * k) : ℝ) * Real.sqrt ((2 * k).choose k : ℝ)) :=
              mul_le_mul_of_nonneg_left hbin_sqrt (by positivity)
          _ = ((2 * k).choose k : ℝ) * Real.sqrt ((2 * k).choose k : ℝ) := by
              have hs : Real.sqrt (n.choose (2 * k) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hc_pos).ne'
              field_simp [hs]
          _ ≤ 4 ^ k * (2 ^ k) := by
              refine mul_le_mul h2k_le ?_ (Real.sqrt_nonneg _) (by positivity)
              rw [Real.sqrt_le_iff]
              refine ⟨by positivity, ?_⟩
              rw [← pow_mul, mul_comm k 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
              exact h2k_le
          _ = 8 ^ k := by rw [← mul_pow]; norm_num
      calc (α * β ^ 2) ^ k * ((Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * ((2 * k).choose k : ℝ) *
              ((n - 2 * k).choose k : ℝ))
          ≤ (α * β ^ 2) ^ k * 8 ^ k := mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = (8 * α * β ^ 2) ^ k := by rw [← mul_pow]; congr 1; ring
    rw [htermA]
    have hA : β ^ (2 * k) ≤ 1 / 2 := by
      calc β ^ (2 * k) ≤ (1 / 500 : ℝ) ^ (2 * k) := pow_le_pow_left₀ hβ_pos.le hβ_le _
        _ ≤ (1 / 500 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ 1 / 2 := by norm_num
    have hB : (8 * α * β ^ 2) ^ k ≤ 1 / 2 := by
      have hbase : 8 * α * β ^ 2 ≤ 1 / 2 := by
        have hα1 : α ≤ 1 := hα_le5e.trans (by
          rw [div_le_one (by positivity)]; linarith [Real.exp_one_gt_d9])
        nlinarith
      calc (8 * α * β ^ 2) ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hbase k
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
        _ = 1 / 2 := pow_one _
    linarith
  -- Step 4: Bound truncation loss `𝔼[(p_β(D) - 1) 1_{p_β > 1}] ≤ √(Pr[D ∈ E_β]) ≤ (α β)^k / 2`
  set γ : ℝ := 1 / (Real.exp 1 * β) - 1
  have hγ_ge : 30 * L ≤ γ := by
    have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have h1 : 1 / (Real.exp 1 * β) = 100 * L / Real.exp 1 := by
      simp only [β]; field_simp [(Real.exp_pos 1).ne', hL_pos.ne']
    have h2 : 36 * L ≤ 100 * L / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1)]; nlinarith
    linarith
  have hγ_pos : 0 < γ := by linarith
  let E_β : Set (BitString n) := {x | γ * (2 * (k : ℝ) * n) ≤ signSum x ^ 2}
  have hp_gt1_mem : ∀ x : BitString n, 1 < p_β x → x ∈ E_β := by
    intro x hpx
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
    have hbij := abs_normKrawtchouk_le (n := n) (ℓ := 2 * k) (w := weight x)
      (by omega) h2kn (weight_le_length x)
    rw [normKrawtchouk_eq_div, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos,
      mul_comm _ (n.choose (2 * k) : ℝ), ← signSum_fin x,
      show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring,
      Real.rpow_natCast] at hbij
    have hchoose_sqrt : Real.sqrt (n.choose (2 * k) : ℝ) ≤
      (Real.exp 1 * (n : ℝ) / (2 * k)) ^ k := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [← pow_mul, mul_comm k 2]
      simpa [Nat.cast_mul, Nat.cast_ofNat] using choose_le_exp_div_pow (n := n) (k := 2 * k)
        (by omega)
    have hinv_cancel : (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * (n.choose (2 * k) : ℝ) =
        Real.sqrt (n.choose (2 * k) : ℝ) := by
      rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.2 hc_pos).ne', Real.mul_self_sqrt hc_pos.le]
    have h1 : 1 ≤ (Real.exp 1 * β * (1 + signSum x ^ 2 / (2 * (k : ℝ) * n))) ^ k := by
      calc (1 : ℝ) ≤ |p_β x| := hpx.le.trans (le_abs_self _)
        _ = β ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
              |Real.krawtchoukEval 2 n (2 * k) (weight x)| := by
            simp only [p_β, abs_mul, abs_of_nonneg (pow_nonneg hβ_pos.le k),
              abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
        _ ≤ β ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
              ((n.choose (2 * k) : ℝ) * (((2 * k : ℕ) : ℝ) / n +
                signSum x ^ 2 / (n : ℝ) ^ 2) ^ k) :=
            mul_le_mul_of_nonneg_left hbij (by positivity)
        _ = β ^ k * Real.sqrt (n.choose (2 * k) : ℝ) *
              (((2 * k : ℕ) : ℝ) / n + signSum x ^ 2 / (n : ℝ) ^ 2) ^ k := by
            linear_combination β ^ k * (((2 * k : ℕ) : ℝ) / n + signSum x ^ 2 / (n : ℝ) ^ 2) ^ k *
              hinv_cancel
        _ ≤ β ^ k * (Real.exp 1 * (n : ℝ) / (2 * k)) ^ k *
              (((2 * k : ℕ) : ℝ) / n + signSum x ^ 2 / (n : ℝ) ^ 2) ^ k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hchoose_sqrt (by positivity)) (by positivity)
        _ = (Real.exp 1 * β * (1 + signSum x ^ 2 / (2 * (k : ℝ) * n))) ^ k := by
            rw [← mul_pow, ← mul_pow]
            congr 1; push_cast; field_simp [hn_pos.ne', hk_pos.ne']
    have hbase : 1 ≤ Real.exp 1 * β * (1 + signSum x ^ 2 / (2 * (k : ℝ) * n)) := by
      by_contra hlt
      have hpow_lt : (Real.exp 1 * β * (1 + signSum x ^ 2 / (2 * (k : ℝ) * n))) ^ k < 1 ^ k :=
        pow_lt_pow_left₀ (not_le.1 hlt) (by positivity) (by omega)
      rw [one_pow] at hpow_lt
      linarith
    have hdiv : 1 / (Real.exp 1 * β) ≤ 1 + signSum x ^ 2 / (2 * (k : ℝ) * n) := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact hbase
    have hsub : γ ≤ signSum x ^ 2 / (2 * (k : ℝ) * n) := by simp only [γ]; linarith
    exact (le_div_iff₀ (by positivity)).1 hsub
  -- Hoeffding bound: `Pr[U ∈ E_β] ≤ 2 * exp (-k * γ) ≤ α^(20 * k)`
  have hU_tail : ((uniformOfFintype (BitString n)).toOuterMeasure E_β).toReal ≤
    α ^ (20 * k) := by
    have hhoeff := card_filter_le_abs_sum_mul_signVal_le (fun _ : Fin n => (1 : ℝ))
      (t := Real.sqrt (γ * (2 * (k : ℝ) * n))) (Real.sqrt_nonneg _)
    have hsum1 : ∑ _i : Fin n, (1 : ℝ) ^ 2 = n := by simp
    have hEq_filt : (univ.filter fun x : BitString n => x ∈ E_β) =
        univ.filter fun x : BitString n =>
          Real.sqrt (γ * (2 * (k : ℝ) * n)) ≤ |∑ i : Fin n, (1 : ℝ) * signVal (x i)| := by
      ext x
      simp only [mem_filter, mem_univ, true_and, one_mul, E_β, Set.mem_ofPred_eq]
      change γ * (2 * (k : ℝ) * n) ≤ signSum x ^ 2 ↔
        Real.sqrt (γ * (2 * (k : ℝ) * n)) ≤ |signSum x|
      rw [Real.sqrt_le_iff, sq_abs]
      exact ⟨fun h => ⟨abs_nonneg _, h⟩, fun h => h.2⟩
    have hU_eq : ((uniformOfFintype (BitString n)).toOuterMeasure E_β).toReal =
        (#(univ.filter fun x : BitString n => x ∈ E_β) : ℝ) / (2 : ℝ) ^ n := by
      rw [toOuterMeasure_apply_toReal, ← sum_filter]
      simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hU_eq, hEq_filt, div_le_iff₀ (by positivity)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    rw [hsum1, Real.sq_sqrt (by positivity), Fintype.card_fin] at hhoeff
    have hexp_simp : γ * (2 * (k : ℝ) * n) / (2 * (n : ℝ)) = (k : ℝ) * γ := by
      field_simp [hn_pos.ne']
    rw [hexp_simp] at hhoeff
    refine hhoeff.trans ?_
    have h2exp : 2 * Real.exp (-((k : ℝ) * γ)) ≤ α ^ (20 * k) := by
      have hα_exp : α = Real.exp (-L) := by
        simp only [L, one_div, Real.log_inv, neg_neg, Real.exp_log hα_pos]
      have hα20 : α ^ (20 * k) = Real.exp (-(20 * (k : ℝ) * L)) := by
        rw [hα_exp, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hα20]
      have h2le : (2 : ℝ) ≤ Real.exp (10 * (k : ℝ) * L) := by
        have hk1' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk1
        have : (2 : ℝ) ≤ 1 + 10 * (k : ℝ) * L := by nlinarith
        linarith [Real.add_one_le_exp (10 * (k : ℝ) * L)]
      calc 2 * Real.exp (-((k : ℝ) * γ))
          ≤ Real.exp (10 * (k : ℝ) * L) * Real.exp (-((k : ℝ) * γ)) :=
            mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le
        _ = Real.exp (10 * (k : ℝ) * L - (k : ℝ) * γ) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(20 * (k : ℝ) * L)) := Real.exp_le_exp.2 (by nlinarith)
    have h2n : 0 ≤ (2 : ℝ) ^ n := by positivity
    calc 2 * (2 : ℝ) ^ n * Real.exp (-((k : ℝ) * γ))
        = (2 * Real.exp (-((k : ℝ) * γ))) * (2 : ℝ) ^ n := by ring
      _ ≤ α ^ (20 * k) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h2exp h2n
  -- Bound `Pr[D ∈ E_β] ≤ 2 * α^(11 * k)` via Cauchy–Schwarz on `D = U * (1 + α^k C^(-1/2) K)`
  have hD_tail : (D.toOuterMeasure E_β).toReal ≤ 2 * α ^ (11 * k) := by
    rw [toOuterMeasure_apply_toReal]
    have hsplit : ∑ x : BitString n, (if x ∈ E_β then (D x).toReal else 0) =
        ((uniformOfFintype (BitString n)).toOuterMeasure E_β).toReal +
        α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
          𝔼 x : BitString n,
            (if x ∈ E_β then Real.krawtchoukEval 2 n (2 * k) (weight x) else 0) := by
      rw [toOuterMeasure_apply_toReal, Fintype.expect_eq_sum_div_card,
        mul_div_assoc', mul_sum, sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [D, distAlpha_apply_toReal, distAlphaWeight_eq, uniformOfFintype_apply,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, inv_pow]
      by_cases hx : x ∈ E_β
      · simp only [hx, ↓reduceIte, div_eq_inv_mul]; ring
      · simp only [hx, ↓reduceIte, mul_zero, zero_div, add_zero]
    rw [hsplit]
    have hcs_K : 𝔼 x : BitString n,
        (if x ∈ E_β then Real.krawtchoukEval 2 n (2 * k) (weight x) else 0) ≤
        Real.sqrt (n.choose (2 * k) : ℝ) *
          Real.sqrt ((uniformOfFintype (BitString n)).toOuterMeasure E_β).toReal := by
      have h := Real.expect_mul_le_sqrt_mul_sqrt (univ : Finset (BitString n))
        (fun x => Real.krawtchoukEval 2 n (2 * k) (weight x))
        (fun x => if x ∈ E_β then (1 : ℝ) else 0)
      have hleft : 𝔼 x : BitString n,
          (if x ∈ E_β then Real.krawtchoukEval 2 n (2 * k) (weight x) else 0) =
          𝔼 x : BitString n, Real.krawtchoukEval 2 n (2 * k) (weight x) *
            (if x ∈ E_β then (1 : ℝ) else 0) :=
        expect_congr rfl fun x _ => by split_ifs <;> ring
      have hE_ind : 𝔼 x : BitString n, (if x ∈ E_β then (1 : ℝ) else 0) ^ 2 =
          ((uniformOfFintype (BitString n)).toOuterMeasure E_β).toReal := by
        rw [toOuterMeasure_apply_toReal, Fintype.expect_eq_sum_div_card, sum_div]
        refine sum_congr rfl fun x _ => ?_
        simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow,
          ENNReal.toReal_ofNat]
        split_ifs <;> simp [div_eq_inv_mul]
      rw [← hleft, expect_krawtchoukEval_two_sq, hE_ind] at h
      exact h
    have hsqrt_U : Real.sqrt ((uniformOfFintype (BitString n)).toOuterMeasure E_β).toReal ≤
        α ^ (10 * k) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [← pow_mul, show 10 * k * 2 = 20 * k by omega]
      exact hU_tail
    have hα_le1 : α ≤ 1 := hα_le5e.trans (by
      rw [div_le_one (by positivity)]; linarith [Real.exp_one_gt_d9])
    have hterm2 : α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
        𝔼 x : BitString n, (if x ∈ E_β then Real.krawtchoukEval 2 n (2 * k) (weight x) else 0) ≤
        α ^ (11 * k) := by
      calc _ ≤ α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
              (Real.sqrt (n.choose (2 * k) : ℝ) *
                Real.sqrt ((uniformOfFintype (BitString n)).toOuterMeasure E_β).toReal) :=
            mul_le_mul_of_nonneg_left hcs_K (by positivity)
        _ = α ^ k * Real.sqrt ((uniformOfFintype (BitString n)).toOuterMeasure E_β).toReal := by
            have hs : Real.sqrt (n.choose (2 * k) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hc_pos).ne'
            field_simp [hs]
        _ ≤ α ^ k * α ^ (10 * k) := mul_le_mul_of_nonneg_left hsqrt_U (by positivity)
        _ = α ^ (11 * k) := by rw [← pow_add]; congr 1; omega
    have hU_le11 : α ^ (20 * k) ≤ α ^ (11 * k) :=
      pow_le_pow_of_le_one hα_pos.le hα_le1 (by omega)
    linarith
  -- Step 5: Truncation loss `∑ D(x) * (p_β x - f_β x) ≤ √(2 * α^(11 k)) ≤ (α β)^k / 2`
  have htrunc : ∑ x, (D x).toReal * (p_β x - f_β x) ≤ (α * β) ^ k / 2 := by
    have h1 : ∑ x, (D x).toReal * (p_β x - f_β x) ≤
        ∑ x, (Real.sqrt (D x).toReal * |p_β x|) * (if x ∈ E_β then Real.sqrt (D x).toReal else 0)
          := by
      refine sum_le_sum fun x _ => ?_
      by_cases hpx : 1 < p_β x
      · have hxE : x ∈ E_β := hp_gt1_mem x hpx
        simp only [hxE, ↓reduceIte]
        rw [show f_β x = 1 from min_eq_left hpx.le, mul_right_comm,
          Real.mul_self_sqrt ENNReal.toReal_nonneg, abs_of_pos (zero_lt_one.trans hpx)]
        nlinarith [ENNReal.toReal_nonneg (a := D x)]
      · have hle : p_β x ≤ 1 := not_lt.1 hpx
        rw [show f_β x = p_β x from min_eq_right hle, sub_self, mul_zero]
        split_ifs <;> positivity
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (BitString n))
      (fun x => Real.sqrt (D x).toReal * |p_β x|)
      (fun x => if x ∈ E_β then Real.sqrt (D x).toReal else 0)
    have h2 : ∑ x, (Real.sqrt (D x).toReal * |p_β x|) ^ 2 = ∑ x, (D x).toReal * p_β x ^ 2 :=
      sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs]
    have h3 : ∑ x, (if x ∈ E_β then Real.sqrt (D x).toReal else 0) ^ 2 =
      (D.toOuterMeasure E_β).toReal := by
      rw [toOuterMeasure_apply_toReal]
      refine sum_congr rfl fun x _ => by split_ifs <;> simp [Real.sq_sqrt ENNReal.toReal_nonneg]
    have hstep : ∑ x, (D x).toReal * (p_β x - f_β x) ≤ Real.sqrt (2 * α ^ (11 * k)) := by
      calc _ ≤ Real.sqrt (∑ x,
        (D x).toReal * p_β x ^ 2) * Real.sqrt (D.toOuterMeasure E_β).toReal := by
            rw [← h2, ← h3]; exact h1.trans hcs
        _ ≤ 1 * Real.sqrt (2 * α ^ (11 * k)) :=
            mul_le_mul (Real.sqrt_le_one.2 hED_p2) (Real.sqrt_le_sqrt hD_tail)
              (Real.sqrt_nonneg _) zero_le_one
        _ = Real.sqrt (2 * α ^ (11 * k)) := one_mul _
    refine hstep.trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    -- Need `2 * α^(11 k) ≤ (α β)^(2 k) / 4`, i.e., `8 * (100 L)^2 * α^9 ≤ 1` raised to `k`!
    have hL_le : L ≤ 1 / α := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / α by positivity)]
    have hα_le : α ≤ 1 / 200 :=
      hα_small.trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by linarith [Real.exp_one_gt_d9]))
    have hbase : 8 * (100 * L) ^ 2 * α ^ 9 ≤ 1 := by
      have h1 : (100 * L) ^ 2 * α ^ 2 ≤ 10000 := by
        have hLa : L * α ≤ 1 := (le_div_iff₀ hα_pos).1 hL_le
        have : 100 * L * α ≤ 100 := by linarith
        nlinarith [mul_nonneg hL_pos.le hα_pos.le]
      have hα7 : α ^ 7 ≤ (1 / 200 : ℝ) ^ 7 := pow_le_pow_left₀ hα_pos.le hα_le 7
      have h7 : (8 : ℝ) * 10000 * (1 / 200 : ℝ) ^ 7 ≤ 1 := by norm_num
      calc 8 * (100 * L) ^ 2 * α ^ 9 = 8 * ((100 * L) ^ 2 * α ^ 2) * α ^ 7 := by ring
        _ ≤ 8 * 10000 * (1 / 200 : ℝ) ^ 7 := by
            refine mul_le_mul (by linarith) hα7 (by positivity) (by positivity)
        _ ≤ 1 := h7
    have hpow : (8 * (100 * L) ^ 2 * α ^ 9) ^ k ≤ 1 := pow_le_one₀ (by positivity) hbase
    have h8le : (8 : ℝ) ≤ 8 ^ k := by
      calc (8 : ℝ) = 8 ^ 1 := (pow_one 8).symm
        _ ≤ 8 ^ k := pow_le_pow_right₀ (by norm_num) hk1
    have hmul_eq : ((α * β) ^ k / 2) ^ 2 = α ^ (2 * k) / (4 * (100 * L) ^ (2 * k)) := by
      rw [div_pow, ← pow_mul, mul_comm k 2, mul_pow]
      simp only [β, one_div, inv_pow]; ring
    rw [hmul_eq, le_div_iff₀ (by positivity)]
    calc 2 * α ^ (11 * k) * (4 * (100 * L) ^ (2 * k))
        = 8 * ((100 * L) ^ 2 * α ^ 9) ^ k * α ^ (2 * k) := by
          rw [mul_pow ((100 * L) ^ 2) (α ^ 9) k, ← pow_mul, ← pow_mul]
          have h11 : α ^ (9 * k) * α ^ (2 * k) = α ^ (11 * k) := by
            rw [← pow_add]; congr 1; omega
          linear_combination 8 * (100 * L) ^ (2 * k) * h11.symm
      _ ≤ 8 ^ k * ((100 * L) ^ 2 * α ^ 9) ^ k * α ^ (2 * k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8le (by positivity))
            (by positivity)
      _ = (8 * (100 * L) ^ 2 * α ^ 9) ^ k * α ^ (2 * k) := by rw [← mul_pow]; ring
      _ ≤ 1 * α ^ (2 * k) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = α ^ (2 * k) := one_mul _
  have hED_f : (α * β) ^ k / 2 ≤ ∑ x, (D x).toReal * f_β x := by
    have hsub : (∑ x, (D x).toReal * p_β x) - (∑ x, (D x).toReal * f_β x) =
        ∑ x, (D x).toReal * (p_β x - f_β x) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun x _ => by ring
    linarith [hED_p, htrunc]
  linarith

/-- **Counterexample to literal `claim:OZ-distinguish` for `k`-wise uniform distributions (L554)**:
at `n = 2, k = 1`, `D_α` itself is `1`-wise uniform (`k`-wise uniform), so taking `Q = D_α` gives
advantage `0 < (α * β)^1 / 2`. -/
theorem claim_OZ_distinguish_kwise_counterexample :
    ∃ (α : ℝ) (hα_pos : 0 < α) (hα_small : α ≤ 1 / (100 * Real.exp 1))
      (Q : PMF (BitString 2)),
      IsKWiseIndependent 1 Q ∧
      let β := 1 / (100 * Real.log (1 / α))
      let f_β : BitString 2 → ℝ := fun x =>
        min 1 (β ^ 1 * (Real.sqrt ((2 : ℕ).choose 2 : ℝ))⁻¹ *
          Real.krawtchoukEval 2 2 2 (weight x))
      (∑ x, (distAlpha 2 1 le_rfl le_rfl α hα_pos.le (hα_small.trans (by
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by linarith [Real.exp_pos 1]))) x).toReal * f_β x) -
      (∑ x, (Q x).toReal * f_β x) < (α * β) ^ 1 / 2 := by
  set α : ℝ := 1 / (100 * Real.exp 1)
  have hα_pos : 0 < α := by positivity
  have hα5e : α ≤ 1 / (5 * Real.exp 1) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [Real.exp_pos 1])
  let D := distAlpha 2 1 le_rfl le_rfl α hα_pos.le hα5e
  refine ⟨α, hα_pos, le_rfl, D, (distAlpha_properties (n := 2) (k :=
    1) le_rfl le_rfl hα_pos.le hα5e).1, ?_⟩
  dsimp only
  rw [sub_self]
  have hL : 0 < Real.log (1 / α) := by
    refine Real.log_pos ?_
    simp only [α, one_div, inv_inv]
    linarith [Real.exp_one_gt_d9]
  positivity

/-- Helper lower bound converting `(α * β)^k / 4` into `(ρ / (10000 * √(log (2 / ρ))))^(2 * k)`. -/
private theorem sbpn_vs_kwise_adv_lb {k : ℕ} {ρ : ℝ} (hk1 : 1 ≤ k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    let α := (1 / (100 * Real.exp 1)) * ρ ^ 2
    let β := 1 / (100 * Real.log (1 / α))
    (ρ / (10000 * Real.sqrt (Real.log (2 / ρ)))) ^ (2 * k) ≤ (α * β) ^ k / 4 := by
  set α : ℝ := (1 / (100 * Real.exp 1)) * ρ ^ 2
  set β : ℝ := 1 / (100 * Real.log (1 / α))
  have h2ρ_ge2 : (2 : ℝ) ≤ 2 / ρ := by
    rw [le_div_iff₀ hρ0]; linarith
  have hlog2ρ_pos : 0 < Real.log (2 / ρ) := Real.log_pos (by linarith)
  have hα_pos : 0 < α := by positivity
  have hinv_α : 1 / α = 25 * Real.exp 1 * (2 / ρ) ^ 2 := by
    simp only [α]; field_simp [(Real.exp_pos 1).ne', hρ0.ne']; ring
  have hinv_α_le : 1 / α ≤ (2 / ρ) ^ 9 := by
    rw [hinv_α]
    have h25e : 25 * Real.exp 1 ≤ (2 : ℝ) ^ 7 := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith [show (2 : ℝ) ^ 7 = 128 by norm_num]
    calc 25 * Real.exp 1 * (2 / ρ) ^ 2
        ≤ (2 : ℝ) ^ 7 * (2 / ρ) ^ 2 := mul_le_mul_of_nonneg_right h25e (by positivity)
      _ ≤ (2 / ρ) ^ 7 * (2 / ρ) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two h2ρ_ge2 7) (by positivity)
      _ = (2 / ρ) ^ 9 := by rw [← pow_add]
  have hlog_α_le : Real.log (1 / α) ≤ 9 * Real.log (2 / ρ) := by
    calc Real.log (1 / α) ≤ Real.log ((2 / ρ) ^ 9) := Real.log_le_log (by positivity) hinv_α_le
      _ = 9 * Real.log (2 / ρ) := by rw [Real.log_pow]; norm_num
  have hlog_α_pos : 0 < Real.log (1 / α) := by
    refine Real.log_pos ?_
    rw [hinv_α]
    have : (1 : ℝ) ≤ (2 / ρ) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith [Real.exp_one_gt_d9]
  have hβ_ge : 1 / (900 * Real.log (2 / ρ)) ≤ β := by
    simp only [β]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hbase : ρ ^ 2 / (10000 * Real.sqrt (Real.log (2 / ρ))) ^ 2 ≤ α * β / 4 := by
    have hden_sq : (10000 * Real.sqrt (Real.log (2 / ρ))) ^ 2 =
        100000000 * Real.log (2 / ρ) := by
      rw [mul_pow, Real.sq_sqrt hlog2ρ_pos.le]; norm_num
    rw [hden_sq]
    have h1 : α * (1 / (900 * Real.log (2 / ρ))) / 4 ≤ α * β / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_ge hα_pos.le) (by norm_num)
    refine le_trans ?_ h1
    have hrewrite : α * (1 / (900 * Real.log (2 / ρ))) / 4 =
        ρ ^ 2 / (360000 * Real.exp 1 * Real.log (2 / ρ)) := by
      simp only [α]; field_simp [(Real.exp_pos 1).ne', hlog2ρ_pos.ne']; ring
    rw [hrewrite]
    refine div_le_div_of_nonneg_left (sq_nonneg ρ) (by positivity) ?_
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith
  have h4pow : (1 / 4 : ℝ) ^ k ≤ 1 / 4 := by
    calc (1 / 4 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
      _ = 1 / 4 := pow_one _
  calc (ρ / (10000 * Real.sqrt (Real.log (2 / ρ)))) ^ (2 * k)
      = (ρ ^ 2 / (10000 * Real.sqrt (Real.log (2 / ρ))) ^ 2) ^ k := by rw [pow_mul, div_pow]
    _ ≤ (α * β / 4) ^ k := pow_le_pow_left₀ (by positivity) hbase k
    _ = (α * β) ^ k * (1 / 4 : ℝ) ^ k := by rw [div_eq_mul_one_div, mul_pow]
    _ ≤ (α * β) ^ k * (1 / 4) := mul_le_mul_of_nonneg_left h4pow (by positivity)
    _ = (α * β) ^ k / 4 := by ring

/-- **Theorem (`thm:sbpn-vs-k-wise`, `[0, 1]`-valued uniform test, repaired with `log (2 / ρ)`)**:
for all `1 ≤ k` and `2 k ≤ n`, there exists a symmetric, `(2k - 1)`-wise uniform,
`((2 k) / (100 e n))^k`-biased distribution `D` on `BitString n` such that for every `ρ ∈ (0, 1]`,
there exists a single symmetric `[0, 1]`-valued test `f : BitString n → ℝ` distinguishing `D · N_ρ`
from every `(2k)`-wise uniform distribution `Q` simultaneously with advantage at least
`(ρ / (10000 * √(log (2 / ρ))))^(2 k)`. -/
theorem sbpn_vs_kwise_real {n k : ℕ} (hk1 : 1 ≤ k) (h2kn : 2 * k ≤ n) :
    ∃ D : PMF (BitString n),
      IsSymmetricDist D ∧ IsKWiseIndependent (2 * k - 1) D ∧
      IsSmallBias ((2 * (k : ℝ) / (100 * Real.exp 1 * n)) ^ k) D ∧
      ∀ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1),
        ∃ f : BitString n → ℝ, IsSymmetricFun f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
          ∀ Q : PMF (BitString n), IsKWiseIndependent (2 * k) Q →
            (∑ x, (Q x).toReal * f x) +
              (ρ / (10000 * Real.sqrt (Real.log (2 / ρ)))) ^ (2 * k) ≤
            ∑ x, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) x).toReal * f x := by
  set α₀ : ℝ := 1 / (100 * Real.exp 1)
  have hα₀_pos : 0 < α₀ := by positivity
  have hα₀_5e : α₀ ≤ 1 / (5 * Real.exp 1) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [Real.exp_pos 1])
  let D := distAlpha n k hk1 h2kn α₀ hα₀_pos.le hα₀_5e
  refine ⟨D, isSymmetricDist_distAlpha hk1 h2kn hα₀_pos.le hα₀_5e,
    (distAlpha_properties hk1 h2kn hα₀_pos.le hα₀_5e).1, ?_, ?_⟩
  · have hsb := distAlpha_isSmallBias_pow hk1 h2kn hα₀_pos.le hα₀_5e
    have heq : 2 * (k : ℝ) * α₀ / n = 2 * (k : ℝ) / (100 * Real.exp 1 * n) := by
      simp only [α₀]; field_simp [(Real.exp_pos 1).ne']
    rwa [heq] at hsb
  · intro ρ hρ0 hρ1
    set α : ℝ := α₀ * ρ ^ 2
    have hα_pos : 0 < α := by positivity
    have hα_small : α ≤ 1 / (100 * Real.exp 1) :=
      mul_le_of_le_one_right hα₀_pos.le (pow_le_one₀ hρ0.le hρ1)
    obtain ⟨_, _, hf_bd, hdist⟩ := distAlpha_oz_distinguish hk1 h2kn hα_pos hα_small
    set β : ℝ := 1 / (100 * Real.log (1 / α))
    let f_β : BitString n → ℝ := fun x =>
      min 1 (β ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
        Real.krawtchoukEval 2 n (2 * k) (weight x))
    let f : BitString n → ℝ := fun x => (1 + f_β x) / 2
    refine ⟨f, fun x y hxy => by dsimp only [f, f_β]; rw [hxy], fun x => ?_,
      fun Q hQ => ?_⟩
    · have hb := abs_le.1 (hf_bd x)
      dsimp only [f, f_β]
      constructor <;> linarith
    · rw [convolve_distAlpha_noiseDist hk1 h2kn hα₀_pos.le hα₀_5e hρ0.le hρ1]
      have hconv (P : PMF (BitString n)) :
          ∑ x, (P x).toReal * f x = (1 + ∑ x, (P x).toReal * f_β x) / 2 := by
        simp only [f]
        have h1 : ∑ x, (P x).toReal * ((1 + f_β x) / 2) =
            ((∑ x, (P x).toReal) + ∑ x, (P x).toReal * f_β x) / 2 := by
          rw [← sum_add_distrib, sum_div]
          refine sum_congr rfl fun x _ => by ring
        rw [h1, sum_toReal]
      rw [hconv, hconv]
      have hQ' := hdist Q hQ
      have hlb := sbpn_vs_kwise_adv_lb hk1 hρ0 hρ1
      linarith

/-- **Theorem (`thm:sbpn-vs-k-wise`, Boolean test per `Q`, repaired with `log (2 / ρ)`)**:
for all `1 ≤ k` and `2 k ≤ n`, there exists a symmetric, `(2k - 1)`-wise uniform,
`((2 k) / (100 e n))^k`-biased distribution `D` on `BitString n` such that for every `ρ ∈ (0, 1]`
and every `(2k)`-wise uniform distribution `Q`, there exists a symmetric Boolean function
`f : BooleanFunction n` distinguishing `D · N_ρ` from `Q` with advantage at least
`(ρ / (10000 * √(log (2 / ρ))))^(2 k)`. -/
theorem sbpn_vs_kwise_bool {n k : ℕ} (hk1 : 1 ≤ k) (h2kn : 2 * k ≤ n) :
    ∃ D : PMF (BitString n),
      IsSymmetricDist D ∧ IsKWiseIndependent (2 * k - 1) D ∧
      IsSmallBias ((2 * (k : ℝ) / (100 * Real.exp 1 * n)) ^ k) D ∧
      ∀ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
        (Q : PMF (BitString n)), IsKWiseIndependent (2 * k) Q →
          ∃ f : BooleanFunction n, f.IsSymmetric ∧
            (∑ x, (Q x).toReal * bitVal ℝ (f x)) +
              (ρ / (10000 * Real.sqrt (Real.log (2 / ρ)))) ^ (2 * k) ≤
            ∑ x, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) x).toReal *
              bitVal ℝ (f x) := by
  set α₀ : ℝ := 1 / (100 * Real.exp 1)
  have hα₀_pos : 0 < α₀ := by positivity
  have hα₀_5e : α₀ ≤ 1 / (5 * Real.exp 1) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [Real.exp_pos 1])
  let D := distAlpha n k hk1 h2kn α₀ hα₀_pos.le hα₀_5e
  refine ⟨D, isSymmetricDist_distAlpha hk1 h2kn hα₀_pos.le hα₀_5e,
    (distAlpha_properties hk1 h2kn hα₀_pos.le hα₀_5e).1, ?_, ?_⟩
  · have hsb := distAlpha_isSmallBias_pow hk1 h2kn hα₀_pos.le hα₀_5e
    have heq : 2 * (k : ℝ) * α₀ / n = 2 * (k : ℝ) / (100 * Real.exp 1 * n) := by
      simp only [α₀]; field_simp [(Real.exp_pos 1).ne']
    rwa [heq] at hsb
  · intro ρ hρ0 hρ1 Q hQ
    set α : ℝ := α₀ * ρ ^ 2
    have hα_pos : 0 < α := by positivity
    have hα_small : α ≤ 1 / (100 * Real.exp 1) :=
      mul_le_of_le_one_right hα₀_pos.le (pow_le_one₀ hρ0.le hρ1)
    obtain ⟨_, hf_sym, hf_bd, hdist⟩ := distAlpha_oz_distinguish hk1 h2kn hα_pos hα_small
    rw [convolve_distAlpha_noiseDist hk1 h2kn hα₀_pos.le hα₀_5e hρ0.le hρ1]
    obtain ⟨f, hf_sym', hf_adv⟩ :=
      exists_symmetric_bool_bitVal_advantage_ge _ Q hf_sym hf_bd (hdist Q hQ)
    refine ⟨f, hf_sym', ?_⟩
    have hlb := sbpn_vs_kwise_adv_lb hk1 hρ0 hρ1
    linarith

/-- **Counterexample to the literal Boolean-test quantifier order in `thm:sbpn-vs-k-wise` (L250)**:
at `n = 4, k = 1, ρ = 1 / 256`, for EVERY distribution `D` on `BitString 4` and EVERY symmetric
Boolean function `f : BooleanFunction 4`, there exists a `2`-wise uniform distribution `Q` on
`BitString 4` (one of uniform, even-parity, or odd-parity) such that
`𝔼[f(D · N_ρ)] ≤ 𝔼[f(Q)]`, so NO symmetric Boolean test can simultaneously beat all `2`-wise
uniform distributions by any positive margin. -/
theorem sbpn_vs_kwise_bool_uniform_counterexample :
    ∀ (D : PMF (BitString 4)) (f : BooleanFunction 4), f.IsSymmetric →
      ∃ Q : PMF (BitString 4), IsKWiseIndependent 2 Q ∧
        ∑ x, (convolve D (noiseDist (Fin 4) (1 / 256) (by norm_num) (by norm_num)) x).toReal *
            bitVal ℝ (f x) ≤
          ∑ x, (Q x).toReal * bitVal ℝ (f x) := by
  classical
  have hchi_pm (x : BitString 4) :
      chi ℝ (univ : Finset (Fin 4)) x = 1 ∨ chi ℝ (univ : Finset (Fin 4)) x = -1 := by
    apply sq_eq_one_iff.1
    rw [sq, chi_mul_chi, symmDiff_self, bot_eq_empty, chi_empty]
  -- Construct even-parity (`Qeven`) and odd-parity (`Qodd`) distributions on `BitString 4`
  have hsum_even : ∑ x : BitString 4, (if chi ℝ (univ : Finset (Fin 4)) x =
    1 then (1 / 8 : ℝ) else 0) = 1 := by
    have h1 : ∀ x : BitString 4,
        (if chi ℝ (univ : Finset (Fin 4)) x = 1 then (1 / 8 : ℝ) else 0) =
        (1 + chi ℝ (univ : Finset (Fin 4)) x) / 16 := by
      intro x
      rcases hchi_pm x with h | h <;> simp [h] <;> norm_num
    simp_rw [h1, ← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, sum_chi]
    simp only [univ_nonempty.ne_empty, ↓reduceIte]
    norm_num
  have hsum_odd : ∑ x : BitString 4, (if chi ℝ (univ : Finset (Fin 4)) x =
    -1 then (1 / 8 : ℝ) else 0) = 1 := by
    have h1 : ∀ x : BitString 4,
        (if chi ℝ (univ : Finset (Fin 4)) x = -1 then (1 / 8 : ℝ) else 0) =
        (1 - chi ℝ (univ : Finset (Fin 4)) x) / 16 := by
      intro x
      rcases hchi_pm x with h | h <;> simp [h] <;> norm_num
    simp_rw [h1, ← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, sum_chi]
    simp only [univ_nonempty.ne_empty, ↓reduceIte]
    norm_num
  let Qeven : PMF (BitString 4) :=
    PMF.ofFintype (fun x => ENNReal.ofReal ((1 + chi ℝ (univ : Finset (Fin 4)) x) / 16)) (by
      have hnn : ∀ x : BitString 4, 0 ≤ (1 + chi ℝ (univ : Finset (Fin 4)) x) / 16 := fun x => by
        rcases hchi_pm x with h | h <;> (rw [h]; norm_num)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hnn x)]
      have heq : ∑ x : BitString 4, (1 + chi ℝ (univ : Finset (Fin 4)) x) / 16 = 1 :=
        (sum_congr rfl fun x _ => by
          rcases hchi_pm x with h | h <;> simp [h] <;> norm_num).trans hsum_even
      rw [heq, ENNReal.ofReal_one])
  let Qodd : PMF (BitString 4) :=
    PMF.ofFintype (fun x => ENNReal.ofReal ((1 - chi ℝ (univ : Finset (Fin 4)) x) / 16)) (by
      have hnn : ∀ x : BitString 4, 0 ≤ (1 - chi ℝ (univ : Finset (Fin 4)) x) / 16 := fun x => by
        rcases hchi_pm x with h | h <;> (rw [h]; norm_num)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hnn x)]
      have heq : ∑ x : BitString 4, (1 - chi ℝ (univ : Finset (Fin 4)) x) / 16 = 1 :=
        (sum_congr rfl fun x _ => by
          rcases hchi_pm x with h | h <;> simp [h] <;> norm_num).trans hsum_odd
      rw [heq, ENNReal.ofReal_one])
  have hQeven_apply (x : BitString 4) : (Qeven x).toReal =
    (1 + chi ℝ (univ : Finset (Fin 4)) x) / 16 := by
    have hnn : 0 ≤ (1 + chi ℝ (univ : Finset (Fin 4)) x) / 16 := by
      rcases hchi_pm x with h | h <;> (rw [h]; norm_num)
    simp [Qeven, ENNReal.toReal_ofReal hnn]
  have hQodd_apply (x : BitString 4) : (Qodd x).toReal =
    (1 - chi ℝ (univ : Finset (Fin 4)) x) / 16 := by
    have hnn : 0 ≤ (1 - chi ℝ (univ : Finset (Fin 4)) x) / 16 := by
      rcases hchi_pm x with h | h <;> (rw [h]; norm_num)
    simp [Qodd, ENNReal.toReal_ofReal hnn]
  have hQeven_2 : IsKWiseIndependent 2 Qeven := by
    intro S hS hS2
    rw [bias]
    simp_rw [hQeven_apply]
    have hne_univ : S ≠ univ := by
      intro h; rw [h, card_univ, Fintype.card_fin] at hS2; omega
    have hsymm_ne : symmDiff (univ : Finset (Fin 4)) S ≠ ∅ := by
      intro h; exact hne_univ ((symmDiff_eq_bot.1 (by simpa [bot_eq_empty] using h)).symm)
    have h1 : ∑ x : BitString 4, (1 + chi ℝ (univ : Finset (Fin 4)) x) / 16 * chi ℝ S x =
        ((∑ x : BitString 4, chi ℝ S x) +
          ∑ x : BitString 4, chi ℝ (symmDiff (univ : Finset (Fin 4)) S) x) / 16 := by
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun x _ => by rw [← chi_mul_chi]; ring
    simp only [h1, sum_chi, hS.ne_empty, hsymm_ne, ↓reduceIte]
    norm_num
  have hQodd_2 : IsKWiseIndependent 2 Qodd := by
    intro S hS hS2
    rw [bias]
    simp_rw [hQodd_apply]
    have hne_univ : S ≠ univ := by
      intro h; rw [h, card_univ, Fintype.card_fin] at hS2; omega
    have hsymm_ne : symmDiff (univ : Finset (Fin 4)) S ≠ ∅ := by
      intro h; exact hne_univ ((symmDiff_eq_bot.1 (by simpa [bot_eq_empty] using h)).symm)
    have h1 : ∑ x : BitString 4, (1 - chi ℝ (univ : Finset (Fin 4)) x) / 16 * chi ℝ S x =
        ((∑ x : BitString 4, chi ℝ S x) -
          ∑ x : BitString 4, chi ℝ (symmDiff (univ : Finset (Fin 4)) S) x) / 16 := by
      rw [← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun x _ => by rw [← chi_mul_chi]; ring
    simp only [h1, sum_chi, hS.ne_empty, hsymm_ne, ↓reduceIte]
    norm_num
  have hU_2 : IsKWiseIndependent 2 (uniformOfFintype (BitString 4)) := by
    intro S hS _
    simp only [bias_uniformOfFintype, hS.ne_empty, ↓reduceIte, abs_zero]
    exact le_rfl
  intro D f hf_sym
  let g : BitString 4 → ℝ := fun x => bitVal ℝ (f x)
  have hg_sym : IsSymmetricFun g := fun x y hxy => by simp [g, hf_sym x y hxy]
  -- If `f` is constant, `Q = uniform` achieves equality
  by_cases hconst : ∀ x y : BitString 4, f x = f y
  · refine ⟨uniformOfFintype (BitString 4), hU_2, ?_⟩
    set x₀ : BitString 4 := fun _ => false
    have hfx : ∀ x : BitString 4, bitVal ℝ (f x) = bitVal ℝ (f x₀) := fun x => by rw [hconst x x₀]
    simp_rw [hfx, ← sum_mul, sum_toReal]
    exact le_rfl
  · -- Otherwise `|𝔼[g(Qeven)] - 𝔼[g(Qodd)]| ≥ 1/8`, so
    -- `max(𝔼[g(Qeven)], 𝔼[g(Qodd)]) ≥ 𝔼[g(U)] + 1/16`
    have hU_mid : (∑ x, (Qeven x).toReal * g x + ∑ x, (Qodd x).toReal * g x) / 2 =
        𝔼 x : BitString 4, g x := by
      rw [← sum_add_distrib, Fintype.expect_eq_sum_div_card]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat]
      rw [sum_div, sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [hQeven_apply, hQodd_apply]; ring
    have hdiff_eq : ∑ x, (Qeven x).toReal * g x - ∑ x, (Qodd x).toReal * g x =
        (∑ x : BitString 4, chi ℝ (univ : Finset (Fin 4)) x * g x) / 8 := by
      rw [← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [hQeven_apply, hQodd_apply]; ring
    -- Express `∑ x, chi univ x * g x` in terms of the 5 weight-layer Boolean values `b 0, ..., b 4`
    obtain ⟨bv, hbv⟩ : ∃ bv : Fin 5 → Bool, ∀ x : BitString 4, f x = bv (weightFin x) := by
      refine ⟨fun w => f (Classical.choose (weightLayer_nonempty (Nat.lt_succ_iff.1 w.2))),
        fun x => ?_⟩
      have hx := Classical.choose_spec (weightLayer_nonempty (Nat.lt_succ_iff.1 (weightFin x).2))
      exact hf_sym x _ (mem_weightLayer.1 hx).symm
    have hchi_wt' (x : BitString 4) : chi ℝ (univ : Finset (Fin 4)) x = (-1 : ℝ) ^ (weight x) := by
      rw [chi_eq_prod_signVal]
      have h1 : ∏ i : Fin 4, signVal (x i) = ∏ i ∈ univ.filter (fun i => x i = true), (-1 : ℝ) := by
        rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin 4 => x i = true)]
        have htrue : ∏ i ∈ univ.filter (fun i => x i = true), signVal (x i) =
            ∏ i ∈ univ.filter (fun i => x i = true), (-1 : ℝ) :=
          prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]; rfl
        have hfalse : ∏ i ∈ univ.filter (fun i => ¬x i = true), signVal (x i) = 1 :=
          prod_eq_one fun i hi => by
            have h := (mem_filter.1 hi).2
            cases hx : x i <;> simp_all [signVal]
        rw [htrue, hfalse, mul_one]
      rw [h1, prod_const]
      rfl
    have hsum_chi_g :
        ∑ x : BitString 4, chi ℝ (univ : Finset (Fin 4)) x * g x =
        ((if bv 0 then (1 : ℤ) else 0) + (if bv 4 then 1 else 0) + 6 * (if bv 2 then 1 else 0) -
          4 * ((if bv 1 then 1 else 0) + (if bv 3 then 1 else 0)) : ℤ) := by
      have hfib : ∑ x : BitString 4, chi ℝ (univ : Finset (Fin 4)) x * g x =
          ∑ w ∈ range 5, ∑ x ∈ weightLayer 4 w, (-1 : ℝ) ^ w * bitVal ℝ (f x) := by
        rw [← sum_fiberwise_of_maps_to (g := weight) (t := range 5)
          (fun x _ => mem_range.2 (Nat.lt_succ_of_le (weight_le_length x)))]
        refine sum_congr rfl fun w _ => ?_
        have hfilt : (univ.filter fun x : BitString 4 => weight x = w) = weightLayer 4 w := rfl
        rw [hfilt]
        refine sum_congr rfl fun x hx => ?_
        rw [hchi_wt' x, mem_weightLayer.1 hx]
      rw [hfib]
      have hlayer (w : Fin 5) :
          ∑ x ∈ weightLayer 4 w.1, (-1 : ℝ) ^ w.1 * bitVal ℝ (f x) =
          ((4 : ℕ).choose w.1 : ℝ) * (-1 : ℝ) ^ w.1 * (if bv w then 1 else 0) := by
        have hconst_w : ∀ x ∈ weightLayer 4 w.1,
            (-1 : ℝ) ^ w.1 * bitVal ℝ (f x) = (-1 : ℝ) ^ w.1 * (if bv w then 1 else 0) := by
          intro x hx
          have hwf : weightFin x = w := Fin.ext (mem_weightLayer.1 hx)
          rw [hbv x, hwf]
          cases bv w <;> simp [bitVal]
        rw [sum_congr rfl hconst_w, sum_const, card_weightLayer, nsmul_eq_mul, mul_assoc]
      have h0 := hlayer 0
      have h1 := hlayer 1
      have h2 := hlayer 2
      have h3 := hlayer 3
      have h4 := hlayer 4
      dsimp at h0 h1 h2 h3 h4
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [h0, h1, h2, h3, h4]
      norm_num [Nat.choose]
      cases bv 0 <;> cases bv 1 <;> cases bv 2 <;> cases bv 3 <;> cases bv 4 <;> norm_num
    set N : ℤ := (if bv 0 then 1 else 0) + (if bv 4 then 1 else 0) + 6 * (if bv 2 then 1 else 0) -
      4 * ((if bv 1 then 1 else 0) + (if bv 3 then 1 else 0))
    have hN_ne0 : N ≠ 0 := by
      intro hN0
      apply hconst
      have hall_eq : bv 0 = bv 1 ∧ bv 1 = bv 2 ∧ bv 2 = bv 3 ∧ bv 3 = bv 4 := by
        simp only [N] at hN0
        cases h0 : bv 0 <;> cases h1 : bv 1 <;> cases h2 : bv 2 <;>
          cases h3 : bv 3 <;> cases h4 : bv 4 <;> simp_all
      intro x y
      rw [hbv x, hbv y]
      have hb_eq : ∀ w : Fin 5, bv w = bv 0 := fun w => by
        fin_cases w <;> simp [hall_eq.1, hall_eq.2.1, hall_eq.2.2.1, hall_eq.2.2.2]
      rw [hb_eq (weightFin x), hb_eq (weightFin y)]
    have habsN : (1 : ℝ) ≤ |(N : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne0
      exact_mod_cast h1
    have hgap : (1 / 8 : ℝ) ≤ |∑ x, (Qeven x).toReal * g x - ∑ x, (Qodd x).toReal * g x| := by
      rw [hdiff_eq, hsum_chi_g, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    -- Upper bound `|𝔼[g(D · N_{1/256})] - 𝔼[g(U)]| ≤ 15 / 256 < 1 / 16`
    have hnoise_err : |∑ x,
      (convolve D (noiseDist (Fin 4) (1 / 256) (by norm_num) (by norm_num)) x).toReal * g x -
        𝔼 x : BitString 4, g x| ≤ 15 / 256 := by
      have hexp : ∑ x,
        (convolve D (noiseDist (Fin 4) (1 / 256) (by norm_num) (by norm_num)) x).toReal * g x -
          𝔼 x : BitString 4, g x =
          ∑ S ∈ (univ : Finset (Finset (Fin 4))).erase ∅,
            fourierCoeff g S * (bias D S * (1 / 256 : ℝ) ^ #S) := by
        have hfour : ∑ x, (convolve D
            (noiseDist (Fin 4) (1 / 256) (by norm_num) (by norm_num)) x).toReal * g x =
            ∑ S : Finset (Fin 4), fourierCoeff g S * (bias D S * (1 / 256 : ℝ) ^ #S) := by
          have hg_exp : ∀ x, g x = ∑ S : Finset (Fin 4), fourierCoeff g S * chi ℝ S x :=
            fun x => (sum_fourierCoeff_mul_chi g x).symm
          simp_rw [hg_exp, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun S _ => ?_
          rw [mul_comm (bias D S), ← bias_convolve_noiseDist D (1 / 256) (by norm_num)
            (by norm_num) S, bias, mul_sum]
          refine sum_congr rfl fun x _ => by ring
        rw [hfour, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin 4))),
          fourierCoeff_empty, bias_empty, card_empty, pow_zero, mul_one, mul_one,
          add_sub_cancel_left]
      rw [hexp]
      calc |∑ S ∈ (univ : Finset (Finset (Fin 4))).erase ∅,
              fourierCoeff g S * (bias D S * (1 / 256 : ℝ) ^ #S)|
          ≤ ∑ S ∈ (univ : Finset (Finset (Fin 4))).erase ∅,
              |fourierCoeff g S * (bias D S * (1 / 256 : ℝ) ^ #S)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _S ∈ (univ : Finset (Finset (Fin 4))).erase ∅, (1 / 256 : ℝ) := by
            refine sum_le_sum fun S hS => ?_
            have hS_pos : 1 ≤ #S := card_pos.2 (nonempty_iff_ne_empty.2 (ne_of_mem_erase hS))
            rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 256)]
            have hfS : |fourierCoeff g S| ≤ 1 := by
              rw [fourierCoeff]
              calc |𝔼 x : BitString 4, g x * chi ℝ S x|
                  ≤ 𝔼 x : BitString 4, |g x * chi ℝ S x| := abs_expect_le _ _
                _ ≤ 𝔼 _x : BitString 4, (1 : ℝ) := by
                    refine expect_le_expect fun x _ => ?_
                    rw [abs_mul, abs_chi, mul_one]
                    simp only [g]; cases f x <;> norm_num [bitVal]
                _ = 1 := expect_const univ_nonempty 1
            have hbS : |bias D S| ≤ 1 := abs_bias_le_one D S
            have hρS : (1 / 256 : ℝ) ^ #S ≤ 1 / 256 := by
              calc (1 / 256 : ℝ) ^ #S ≤ (1 / 256 : ℝ) ^ 1 :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) hS_pos
                _ = 1 / 256 := pow_one _
            calc |fourierCoeff g S| * (|bias D S| * (1 / 256 : ℝ) ^ #S)
                ≤ 1 * (1 * (1 / 256 : ℝ)) := by
                  refine mul_le_mul hfS (mul_le_mul hbS hρS (by positivity) zero_le_one)
                    (by positivity) zero_le_one
              _ = 1 / 256 := by ring
        _ = 15 / 256 := by
            rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset,
              Fintype.card_fin]
            norm_num
    have hupper := (abs_le.1 hnoise_err).2
    by_cases hEO : ∑ x, (Qodd x).toReal * g x ≤ ∑ x, (Qeven x).toReal * g x
    · refine ⟨Qeven, hQeven_2, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.2 hEO)] at hgap
      linarith
    · refine ⟨Qodd, hQodd_2, ?_⟩
      rw [abs_of_neg (sub_neg.2 (not_le.1 hEO))] at hgap
      linarith

end Papers.arxiv_2405_13143
