module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu Popescu, "Noncommutative domains,
   universal operator models, and operator algebras, II", arXiv:2404.09073,
   https://arxiv.org/abs/2404.09073. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09073.InvariantSubspaces

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact

/-!
# Regular Envelopes and General Beurling-Type Characterization

Formalization of Proposition 2.6 (`proposition_regular_domain_inclusions`) and Theorem 2.7
(`theorem_beurling_general`) of Gelu Popescu, *Noncommutative domains, universal operator models,
and operator algebras, II* (`arXiv:2404.09073`), verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_09073

open Filter Topology
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder ENNReal NNReal

universe u

section RegularEnvelopes

variable {n : ℕ}

private theorem re_inner_self_sq_env {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- The formal inverse $g_1^{-1} = 1 - \sum_{|\alpha|\ge 1} \frac{|a_\alpha|}{c} Z_\alpha$ of
the inner regular envelope $g_1$ in Proposition 2.6. -/
noncomputable def lowerRegInv (b : FreeMonoid (Fin n) → ℝ) (c : ℝ) (α : FreeMonoid (Fin n)) : ℝ :=
  if α = 1 then 1 else -(|formalInv b α| / c)

/-- The inner regular envelope weights $g_1 = (g_1^{-1})^{-1}$ in Proposition 2.6. -/
noncomputable def lowerRegWeights (b : FreeMonoid (Fin n) → ℝ) (c : ℝ) : FreeMonoid (Fin n) → ℝ :=
  formalInv (lowerRegInv b c)

/-- The supremum step ratio $d = \sup_{i, \alpha} b_\alpha / b_{g_i \alpha}$ in Proposition 2.6
and Theorem 2.7. -/
noncomputable def maxWeightRatio (b : FreeMonoid (Fin n) → ℝ) : ℝ :=
  ⨆ i : Fin n, sSup (Set.range fun α : FreeMonoid (Fin n) ↦ b α / b (FreeMonoid.of i * α))

/-- The outer regular envelope weights $g_2(\alpha) = d^{-|\alpha|}$ in Proposition 2.6. -/
noncomputable def upperRegWeights (b : FreeMonoid (Fin n) → ℝ) (α : FreeMonoid (Fin n)) : ℝ :=
  (maxWeightRatio b)⁻¹ ^ α.toList.length

private theorem isFreeHolomorphic_formalInv {b : FreeMonoid (Fin n) → ℝ}
    (hhol : IsFreeHolomorphic b) : IsFreeHolomorphic (formalInv b) := by
  obtain ⟨R, hR, hRb⟩ := (isFreeHolomorphic_iff b).mp hhol
  let M : ℝ := max R 1
  have hM1 : 1 ≤ M := le_max_right R 1
  have hMR : R ≤ M := le_max_left R 1
  have hMpos : 0 < M := by positivity
  let A : ℕ → ℝ := fun k ↦ Real.sqrt (∑ α ∈ wordsOfLength n k, (formalInv b α) ^ 2)
  have hA0 : A 0 = 1 := by simp [A]
  have hMb : ∀ m, 1 ≤ m → Real.sqrt (∑ β ∈ wordsOfLength n m, (b β) ^ 2) ≤ M ^ m := fun m hm ↦ by
    refine Real.sqrt_le_iff.mpr ⟨pow_nonneg hMpos.le m, (hRb m hm).trans ?_⟩
    rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by gcongr) 2
  have hsplit_sum : ∀ (k j : ℕ), j < k →
      ∑ γ ∈ wordsOfLength n k,
        (formalInv b (FreeMonoid.ofList (γ.toList.take j)) *
          b (FreeMonoid.ofList (γ.toList.drop j))) ^ 2 =
        (∑ α ∈ wordsOfLength n j, (formalInv b α) ^ 2) *
          (∑ β ∈ wordsOfLength n (k - j), (b β) ^ 2) := fun k j hjk ↦ by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_nbij' (fun γ ↦ (FreeMonoid.ofList (γ.toList.take j),
        FreeMonoid.ofList (γ.toList.drop j))) (fun p ↦ p.1 * p.2)
      (fun γ hγ ↦ Finset.mem_product.mpr ⟨mem_wordsOfLength_iff.mpr (by
          simp only [List.length_take, mem_wordsOfLength_iff.mp hγ]
          exact Nat.min_eq_left hjk.le),
        mem_wordsOfLength_iff.mpr (by simp [mem_wordsOfLength_iff.mp hγ])⟩)
      (fun p hp ↦ mem_wordsOfLength_iff.mpr <| by
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        simp only [FreeMonoid.toList_mul, List.length_append, mem_wordsOfLength_iff.mp h1,
          mem_wordsOfLength_iff.mp h2]; omega)
      (fun γ _ ↦ FreeMonoid.ext_iff.mpr (by simp))
      (fun p hp ↦ Prod.ext (FreeMonoid.ext_iff.mpr (by
          simp [mem_wordsOfLength_iff.mp (Finset.mem_product.mp hp).1]))
        (FreeMonoid.ext_iff.mpr (by
          simp [mem_wordsOfLength_iff.mp (Finset.mem_product.mp hp).1])))
      (fun _ _ ↦ by ring)
  have hArec : ∀ k, 1 ≤ k → A k ≤ ∑ j ∈ Finset.range k, A j * M ^ (k - j) := fun k hk ↦ by
    have hsq : (A k) ^ 2 ≤ (∑ j ∈ Finset.range k, A j * M ^ (k - j)) ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hterm : ∀ γ ∈ wordsOfLength n k,
          (formalInv b γ) ^ 2 = (∑ j ∈ Finset.range k,
            formalInv b (FreeMonoid.ofList (γ.toList.take j)) *
              b (FreeMonoid.ofList (γ.toList.drop j))) ^ 2 := fun γ hγ ↦ by
        have hlen := mem_wordsOfLength_iff.mp hγ
        have hne : γ ≠ 1 := fun h ↦ by simp [h] at hlen; omega
        rw [formalInv_eq_neg_sum b hne, neg_sq, hlen]
      rw [Finset.sum_congr rfl hterm]
      have hsq_exp : ∀ γ ∈ wordsOfLength n k,
          (∑ j ∈ Finset.range k,
            formalInv b (FreeMonoid.ofList (γ.toList.take j)) *
              b (FreeMonoid.ofList (γ.toList.drop j))) ^ 2 =
          ∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k,
            (formalInv b (FreeMonoid.ofList (γ.toList.take j₁)) *
              b (FreeMonoid.ofList (γ.toList.drop j₁))) *
            (formalInv b (FreeMonoid.ofList (γ.toList.take j₂)) *
              b (FreeMonoid.ofList (γ.toList.drop j₂))) :=
        fun _ _ ↦ by rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_congr rfl hsq_exp, Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := wordsOfLength n k)]
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun j₁ hj₁ ↦ Finset.sum_le_sum fun j₂ hj₂ ↦ ?_
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      rw [hsplit_sum k j₁ (Finset.mem_range.mp hj₁), hsplit_sum k j₂ (Finset.mem_range.mp hj₂),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hMb _ (by
          have := Finset.mem_range.mp hj₁; omega)) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left (hMb _ (by
          have := Finset.mem_range.mp hj₂; omega)) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hMpos.le _))
    have hrhs_nn : 0 ≤ ∑ j ∈ Finset.range k, A j * M ^ (k - j) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hMpos.le _)
    nlinarith [Real.sqrt_nonneg (∑ α ∈ wordsOfLength n k, (formalInv b α) ^ 2)]
  have hAbound : ∀ k, A k ≤ (2 * M) ^ k := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [hA0, pow_zero]
      · refine (hArec k hk).trans ?_
        have h1 : ∑ j ∈ Finset.range k, A j * M ^ (k - j) ≤
            ∑ j ∈ Finset.range k, (2 : ℝ) ^ j * M ^ k :=
          Finset.sum_le_sum fun j hj ↦ by
            have hjk : j < k := Finset.mem_range.mp hj
            calc A j * M ^ (k - j) ≤ (2 * M) ^ j * M ^ (k - j) :=
                  mul_le_mul_of_nonneg_right (ih j hjk) (pow_nonneg hMpos.le _)
              _ = 2 ^ j * (M ^ j * M ^ (k - j)) := by rw [mul_pow]; ring
              _ = 2 ^ j * M ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk.le]
        refine h1.trans ?_
        rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        have : ((2 : ℝ) ^ k - 1) / (2 - 1) ≤ (2 : ℝ) ^ k := by linarith
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right this (pow_nonneg hMpos.le _)
  refine (isFreeHolomorphic_iff _).mpr ⟨2 * M, by positivity, fun k _ ↦ ?_⟩
  have h1 := hAbound k
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (pow_nonneg (by positivity) k)).mpr h1
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← pow_mul, mul_comm k 2] at hsq

theorem maxWeightRatio_pos [NeZero n] {b : FreeMonoid (Fin n) → ℝ}
    (hb : HasPositiveBoundedWeights b) : 0 < maxWeightRatio b := by
  have h0 : 0 < b 1 / b (FreeMonoid.of (0 : Fin n) * 1) := div_pos (hb.pos _) (hb.pos _)
  have hle : b 1 / b (FreeMonoid.of (0 : Fin n) * 1) ≤ maxWeightRatio b := by
    rw [maxWeightRatio]
    exact (le_csSup (((hasPositiveBoundedWeights_iff b).mp hb).2.2 0) ⟨1, rfl⟩).trans
      (le_ciSup (f := fun i : Fin n ↦
        sSup (Set.range fun α : FreeMonoid (Fin n) ↦ b α / b (FreeMonoid.of i * α)))
        (Finite.bddAbove_range _) (0 : Fin n))
  exact h0.trans_le hle

theorem weightRatio_le_maxWeightRatio {b : FreeMonoid (Fin n) → ℝ}
    (hb : HasPositiveBoundedWeights b) (i : Fin n) (α : FreeMonoid (Fin n)) :
    b α / b (FreeMonoid.of i * α) ≤ maxWeightRatio b := by
  rw [maxWeightRatio]
  exact (le_csSup (((hasPositiveBoundedWeights_iff b).mp hb).2.2 i) ⟨α, rfl⟩).trans
    (le_ciSup (f := fun j : Fin n ↦
      sSup (Set.range fun β : FreeMonoid (Fin n) ↦ b β / b (FreeMonoid.of j * β)))
      (Finite.bddAbove_range _) i)

theorem weightedLeftCreation_upperRegWeights [NeZero n] {b : FreeMonoid (Fin n) → ℝ}
    (hb : HasPositiveBoundedWeights b)
    (hup : HasPositiveBoundedWeights (upperRegWeights b)) (i : Fin n) :
    weightedLeftCreation (upperRegWeights b) hup i =
      ((Real.sqrt (maxWeightRatio b) : ℝ) : ℂ) • leftCreation n i := by
  have hd : 0 < maxWeightRatio b := maxWeightRatio_pos hb
  refine HilbertBasis.ext_inner_apply (fockHilbertBasis n) (fockHilbertBasis n) fun α β ↦ ?_
  simp only [fockHilbertBasis_apply, weightedLeftCreation_apply_basis, smul_apply,
    leftCreation_apply_basis, upperRegWeights, FreeMonoid.toList_mul, FreeMonoid.toList_of,
    List.length_append, List.length_singleton]
  rw [add_comm 1, pow_succ, div_mul_eq_div_div, div_self (pow_pos (inv_pos.mpr hd) _).ne',
    one_div, inv_inv]

private theorem isRegular_lowerRegWeights {bg : FreeMonoid (Fin n) → ℝ}
    (hg : IsAdmissible bg) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    IsRegular (lowerRegWeights bg c) := by
  have hbg := hg.hasPositiveBoundedWeights
  have hbg_hol : IsFreeHolomorphic bg := ((isAdmissible_iff bg).mp hg).choose_spec.1
  have hlower_inv : ∀ α, formalInv (lowerRegWeights bg c) α = lowerRegInv bg c α := fun α ↦
    formalInv_formalInv (show lowerRegInv bg c 1 = 1 by simp [lowerRegInv]) α
  have hlower_hol : IsFreeHolomorphic (lowerRegWeights bg c) := by
    refine isFreeHolomorphic_formalInv ?_
    obtain ⟨R, hR, hRb⟩ := (isFreeHolomorphic_iff _).mp (isFreeHolomorphic_formalInv hbg_hol)
    refine (isFreeHolomorphic_iff _).mpr ⟨R / c, by positivity, fun k hk ↦ ?_⟩
    have hcongr : ∑ α ∈ wordsOfLength n k, (lowerRegInv bg c α) ^ 2 =
        (∑ α ∈ wordsOfLength n k, (formalInv bg α) ^ 2) / c ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hne : α ≠ 1 := fun h ↦ by have := mem_wordsOfLength_iff.mp hα; simp [h] at this; omega
      simp [lowerRegInv, hne, div_pow]
    rw [hcongr, div_pow, div_le_iff₀ (pow_pos hc0 2)]
    have hcpow : c ^ (2 * k) ≤ c ^ 2 := by
      rw [pow_mul]
      exact (pow_le_pow_of_le_one (sq_nonneg c) (by nlinarith) hk).trans_eq (pow_one _)
    calc ∑ α ∈ wordsOfLength n k, (formalInv bg α) ^ 2
        ≤ R ^ (2 * k) := hRb k hk
      _ = R ^ (2 * k) / c ^ (2 * k) * c ^ (2 * k) := by
          rw [div_mul_cancel₀ _ (pow_pos hc0 _).ne']
      _ ≤ R ^ (2 * k) / c ^ (2 * k) * c ^ 2 :=
          mul_le_mul_of_nonneg_left hcpow (by positivity)
  have hlower_wt : HasPositiveBoundedWeights (lowerRegWeights bg c) := by
    let p : FreeMonoid (Fin n) → ℝ := fun α ↦ if α = 1 then 0 else |formalInv bg α| / c
    have hp0 : ∀ α, 0 ≤ p α := fun α ↦ by
      dsimp [p]; split_ifs
      · exact le_rfl
      · exact div_nonneg (abs_nonneg _) hc0.le
    have hpeq : ∀ α, (if α = 1 then (0 : ℝ) else -formalInv (lowerRegWeights bg c) α) = p α :=
      fun α ↦ by rw [hlower_inv]; dsimp [lowerRegInv, p]; split_ifs <;> ring
    have hser : ∀ γ, lowerRegWeights bg c γ =
        ∑ k ∈ Finset.range (γ.toList.length + 1), seriesPow p k γ := fun γ ↦ by
      have h1 := regular_series_coeff_eq (b := lowerRegWeights bg c)
        (show lowerRegWeights bg c 1 = 1 from formalInv_one _) γ
      have hfun : (fun α ↦ if α = 1 then (0 : ℝ) else -formalInv (lowerRegWeights bg c) α) = p :=
        funext hpeq
      rwa [hfun] at h1
    have hp_of : ∀ i : Fin n, 0 < p (FreeMonoid.of i) := fun i ↦ by
      simp only [p, FreeMonoid.of_ne_one, ↓reduceIte, formalInv_of, abs_neg,
        abs_of_pos (hbg.pos _)]
      exact div_pos (hbg.pos _) hc0
    have hpow_step : ∀ (i : Fin n) (k : ℕ) (α : FreeMonoid (Fin n)),
        p (FreeMonoid.of i) * seriesPow p k α ≤ seriesPow p (k + 1) (FreeMonoid.of i * α) :=
      fun i k α ↦ by
        rw [seriesPow_succ, seriesMul_def]
        have h1mem : 1 ∈ Finset.range ((FreeMonoid.of i * α).toList.length + 1) :=
          Finset.mem_range.mpr (by simp)
        refine (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hp0 _) (seriesPow_nonneg hp0 k _))
          h1mem).trans_eq' ?_
        have ht : FreeMonoid.ofList ((FreeMonoid.of i * α).toList.take 1) = FreeMonoid.of i :=
          FreeMonoid.ext_iff.mpr (by simp)
        have hd' : FreeMonoid.ofList ((FreeMonoid.of i * α).toList.drop 1) = α :=
          FreeMonoid.ext_iff.mpr (by simp)
        rw [ht, hd']
    have hstep_le : ∀ (i : Fin n) (α : FreeMonoid (Fin n)),
        p (FreeMonoid.of i) * lowerRegWeights bg c α ≤
          lowerRegWeights bg c (FreeMonoid.of i * α) := fun i α ↦ by
      rw [hser α, hser (FreeMonoid.of i * α), Finset.mul_sum]
      have hlen : (FreeMonoid.of i * α).toList.length = α.toList.length + 1 := by simp
      rw [hlen, Finset.sum_range_succ' (f := fun k ↦ seriesPow p k (FreeMonoid.of i * α))]
      refine (Finset.sum_le_sum fun k _ ↦ hpow_step i k α).trans ?_
      linarith [seriesPow_nonneg hp0 0 (FreeMonoid.of i * α)]
    have hpos : ∀ α, 0 < lowerRegWeights bg c α := fun α ↦ by
      induction α using FreeMonoid.mulRecOn with
      | one => rw [lowerRegWeights, formalInv_one]; exact zero_lt_one
      | of_mul i α ih => exact (mul_pos (hp_of i) ih).trans_le (hstep_le i α)
    refine (hasPositiveBoundedWeights_iff _).mpr ⟨formalInv_one _, hpos, fun i ↦
      ⟨(p (FreeMonoid.of i))⁻¹, ?_⟩⟩
    rintro _ ⟨α, rfl⟩
    rw [div_le_iff₀ (hpos _), inv_mul_eq_div, le_div_iff₀ (hp_of i), mul_comm]
    exact hstep_le i α
  refine (isRegular_iff _).mpr ⟨hlower_wt, hlower_hol, fun α hα ↦ ?_, fun i ↦ ?_⟩
  · rw [hlower_inv, lowerRegInv, ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    exact neg_nonpos.mpr (div_nonneg (abs_nonneg _) hc0.le)
  · rw [hlower_inv, lowerRegInv, ite_eq_right_iff.mpr fun h ↦ absurd h (FreeMonoid.of_ne_one i),
      formalInv_of, abs_neg, abs_of_pos (hbg.pos _)]
    exact neg_lt_zero.mpr (div_pos (hbg.pos _) hc0)

private theorem lowerReg_prod_eq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : Fin n → (H →L[ℂ] H)) {wabs : FreeMonoid (Fin n) → ℝ}
    (hwabs_nn : ∀ α, 0 ≤ wabs α) (m : ℕ) (z : H) :
    ∑' γ : FreeMonoid (Fin n),
      ENNReal.ofReal (seriesPow wabs (m + 1) γ * ‖(wordOp T γ).adjoint z‖ ^ 2) =
    ∑' p : FreeMonoid (Fin n) × FreeMonoid (Fin n),
      ENNReal.ofReal (wabs p.1 *
        (seriesPow wabs m p.2 * ‖(wordOp T (p.1 * p.2)).adjoint z‖ ^ 2)) := by
  let term : FreeMonoid (Fin n) × FreeMonoid (Fin n) → ℝ := fun p ↦
    wabs p.1 * (seriesPow wabs m p.2 * ‖(wordOp T (p.1 * p.2)).adjoint z‖ ^ 2)
  have hterm_nn : ∀ p, 0 ≤ term p := fun p ↦
    mul_nonneg (hwabs_nn p.1) (mul_nonneg (seriesPow_nonneg hwabs_nn m p.2) (sq_nonneg _))
  rw [← (wordSplitEquiv n).tsum_eq, tsum_sigma']
  refine tsum_congr fun γ ↦ ?_
  rw [tsum_fintype,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hterm_nn (wordSplitEquiv n ⟨γ, j⟩)]
  congr 1; rw [seriesPow_succ, seriesMul_def, Finset.sum_mul,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ wabs (FreeMonoid.ofList (γ.toList.take j)) *
      seriesPow wabs m (FreeMonoid.ofList (γ.toList.drop j)) *
      ‖(wordOp T γ).adjoint z‖ ^ 2)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : FreeMonoid.ofList (γ.toList.take j.1) *
      FreeMonoid.ofList (γ.toList.drop j.1) = γ := FreeMonoid.ext_iff.mpr (by simp)
  rw [wordSplitEquiv_apply]; dsimp only [term]; rw [hmul, mul_assoc]

private theorem lowerReg_dom_abs {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : Fin n → (H →L[ℂ] H)) {wabs : FreeMonoid (Fin n) → ℝ}
    (hwabs_nn : ∀ α, 0 ≤ wabs α) {c : ℝ} (hc0 : 0 < c)
    (hT_wabs : ∀ z : H, ∑' α : FreeMonoid (Fin n),
      ENNReal.ofReal (wabs α * ‖(wordOp T α).adjoint z‖ ^ 2) ≤ ENNReal.ofReal (c * ‖z‖ ^ 2)) :
    ∀ (m : ℕ) (z : H),
      Summable (fun γ : FreeMonoid (Fin n) ↦
        seriesPow wabs m γ * ‖(wordOp T γ).adjoint z‖ ^ 2) ∧
      ∑' γ : FreeMonoid (Fin n),
        seriesPow wabs m γ * ‖(wordOp T γ).adjoint z‖ ^ 2 ≤ c ^ m * ‖z‖ ^ 2 := fun m ↦ by
  induction m with
  | zero =>
    intro z
    have hs : HasSum (fun γ : FreeMonoid (Fin n) ↦
        seriesPow wabs 0 γ * ‖(wordOp T γ).adjoint z‖ ^ 2) (‖z‖ ^ 2) := by
      have h1 : seriesPow wabs 0 1 * ‖(wordOp T 1).adjoint z‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [seriesPow_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, wordOp_one,
          ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
      rw [← h1]
      exact hasSum_single (1 : FreeMonoid (Fin n)) fun γ hγ ↦ by
        rw [seriesPow_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hγ, zero_mul]
    exact ⟨hs.summable, by rw [hs.tsum_eq, pow_zero, one_mul]⟩
  | succ m ih =>
    intro z
    let term : FreeMonoid (Fin n) × FreeMonoid (Fin n) → ℝ := fun p ↦
      wabs p.1 * (seriesPow wabs m p.2 * ‖(wordOp T (p.1 * p.2)).adjoint z‖ ^ 2)
    have hterm_nn : ∀ p, 0 ≤ term p := fun p ↦
      mul_nonneg (hwabs_nn p.1) (mul_nonneg (seriesPow_nonneg hwabs_nn m p.2) (sq_nonneg _))
    have hprod_le : ∑' p : FreeMonoid (Fin n) × FreeMonoid (Fin n),
        ENNReal.ofReal (term p) ≤ ENNReal.ofReal (c ^ (m + 1) * ‖z‖ ^ 2) := by
      rw [tsum_prod']
      have hstep : ∀ α, ∑' β, ENNReal.ofReal (term (α, β)) ≤
          ENNReal.ofReal (c ^ m) *
            ENNReal.ofReal (wabs α * ‖(wordOp T α).adjoint z‖ ^ 2) := fun α ↦ by
        obtain ⟨hsα, hleα⟩ := ih ((wordOp T α).adjoint z)
        have hsumα : HasSum (fun β ↦ term (α, β))
            (wabs α * ∑' β, seriesPow wabs m β *
              ‖(wordOp T β).adjoint ((wordOp T α).adjoint z)‖ ^ 2) :=
          (hsα.hasSum.mul_left (wabs α)).congr_fun fun β ↦ by
            simp only [term, wordOp_adjoint_mul, mul_apply_eq_comp]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun β ↦ hterm_nn (α, β)) hsumα.summable,
          hsumα.tsum_eq, ← ENNReal.ofReal_mul (pow_nonneg hc0.le m)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := mul_le_mul_of_nonneg_left hleα (hwabs_nn α)
        linarith
      calc ∑' α, ∑' β, ENNReal.ofReal (term (α, β))
          ≤ ∑' α, ENNReal.ofReal (c ^ m) *
              ENNReal.ofReal (wabs α * ‖(wordOp T α).adjoint z‖ ^ 2) :=
            tsum_le_tsum hstep
        _ = ENNReal.ofReal (c ^ m) *
              ∑' α, ENNReal.ofReal (wabs α * ‖(wordOp T α).adjoint z‖ ^ 2) :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (c ^ m) * ENNReal.ofReal (c * ‖z‖ ^ 2) := by
            gcongr; exact hT_wabs z
        _ = ENNReal.ofReal (c ^ (m + 1) * ‖z‖ ^ 2) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hc0.le m), pow_succ]; ring_nf
    exact summable_of_tsum_ofReal_le
      (fun γ ↦ mul_nonneg (seriesPow_nonneg hwabs_nn (m + 1) γ) (sq_nonneg _))
      (mul_nonneg (pow_nonneg hc0.le _) (sq_nonneg _))
      ((lowerReg_prod_eq T hwabs_nn m z).trans_le hprod_le)

private theorem lowerReg_exists_map {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : Fin n → (H →L[ℂ] H)) {w wabs : FreeMonoid (Fin n) → ℝ}
    (hwabs_nn : ∀ α, 0 ≤ wabs α) (hw_abs : ∀ α, |w α| = wabs α) {c : ℝ} (hc0 : 0 < c)
    (hT_wabs_fin : ∀ (x : H) (s : Finset (FreeMonoid (Fin n))),
      ∑ α ∈ s, wabs α * ‖(wordOp T α).adjoint x‖ ^ 2 ≤ c * ‖x‖ ^ 2) (Y : H →L[ℂ] H) :
    ∃ L : H →L[ℂ] H, ‖L‖ ≤ c * ‖Y‖ ∧
      HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM
        ((w α : ℂ) • (wordOp T α * Y * (wordOp T α)†)))
        (ContinuousLinearMapWOT.ofCLM L) := by
  have hfinset_bound : ∀ (x y : H) (s : Finset (FreeMonoid (Fin n))),
      ∑ α ∈ s, ‖(w α : ℂ) * ⟪(wordOp T α).adjoint y, Y ((wordOp T α).adjoint x)⟫_ℂ‖ ≤
        c * ‖Y‖ * ‖y‖ * ‖x‖ := fun x y s ↦ by
    have h1 : ∀ α ∈ s, ‖(w α : ℂ) * ⟪(wordOp T α).adjoint y, Y ((wordOp T α).adjoint x)⟫_ℂ‖ ≤
        ‖Y‖ * (Real.sqrt (wabs α * ‖(wordOp T α).adjoint y‖ ^ 2) *
          Real.sqrt (wabs α * ‖(wordOp T α).adjoint x‖ ^ 2)) := fun α _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_abs]
      have hcs := (norm_inner_le_norm (𝕜 := ℂ) ((wordOp T α).adjoint y)
        (Y ((wordOp T α).adjoint x))).trans
        (mul_le_mul_of_nonneg_left (Y.le_opNorm _) (norm_nonneg _))
      have hsq : wabs α * (‖(wordOp T α).adjoint y‖ * ‖(wordOp T α).adjoint x‖) =
          Real.sqrt (wabs α * ‖(wordOp T α).adjoint y‖ ^ 2) *
            Real.sqrt (wabs α * ‖(wordOp T α).adjoint x‖ ^ 2) := by
        rw [Real.sqrt_mul (hwabs_nn α), Real.sqrt_mul (hwabs_nn α),
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        calc wabs α * (‖(wordOp T α).adjoint y‖ * ‖(wordOp T α).adjoint x‖)
            = (Real.sqrt (wabs α) * Real.sqrt (wabs α)) *
                (‖(wordOp T α).adjoint y‖ * ‖(wordOp T α).adjoint x‖) := by
                rw [Real.mul_self_sqrt (hwabs_nn α)]
          _ = Real.sqrt (wabs α) * ‖(wordOp T α).adjoint y‖ *
                (Real.sqrt (wabs α) * ‖(wordOp T α).adjoint x‖) := by ring
      calc wabs α * ‖⟪(wordOp T α).adjoint y, Y ((wordOp T α).adjoint x)⟫_ℂ‖
          ≤ wabs α * (‖(wordOp T α).adjoint y‖ * (‖Y‖ * ‖(wordOp T α).adjoint x‖)) :=
            mul_le_mul_of_nonneg_left hcs (hwabs_nn α)
        _ = ‖Y‖ * (wabs α * (‖(wordOp T α).adjoint y‖ * ‖(wordOp T α).adjoint x‖)) := by ring
        _ = _ := by rw [hsq]
    have hbd : ∀ z : H, ∑ α ∈ s,
        (Real.sqrt (wabs α * ‖(wordOp T α).adjoint z‖ ^ 2)) ^ 2 ≤ c * ‖z‖ ^ 2 := fun z ↦ by
      have hcongr : ∑ α ∈ s, (Real.sqrt (wabs α * ‖(wordOp T α).adjoint z‖ ^ 2)) ^ 2 =
          ∑ α ∈ s, wabs α * ‖(wordOp T α).adjoint z‖ ^ 2 :=
        Finset.sum_congr rfl fun α _ ↦ Real.sq_sqrt (mul_nonneg (hwabs_nn α) (sq_nonneg _))
      rw [hcongr]; exact hT_wabs_fin z s
    calc ∑ α ∈ s, ‖(w α : ℂ) * ⟪(wordOp T α).adjoint y, Y ((wordOp T α).adjoint x)⟫_ℂ‖
        ≤ ∑ α ∈ s, ‖Y‖ * (Real.sqrt (wabs α * ‖(wordOp T α).adjoint y‖ ^ 2) *
            Real.sqrt (wabs α * ‖(wordOp T α).adjoint x‖ ^ 2)) := Finset.sum_le_sum h1
      _ = ‖Y‖ * ∑ α ∈ s, Real.sqrt (wabs α * ‖(wordOp T α).adjoint y‖ ^ 2) *
            Real.sqrt (wabs α * ‖(wordOp T α).adjoint x‖ ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖Y‖ * (Real.sqrt (∑ α ∈ s, (Real.sqrt (wabs α * ‖(wordOp T α).adjoint y‖ ^ 2)) ^ 2) *
            Real.sqrt (∑ α ∈ s, (Real.sqrt (wabs α * ‖(wordOp T α).adjoint x‖ ^ 2)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (norm_nonneg Y)
      _ ≤ ‖Y‖ * (Real.sqrt (c * ‖y‖ ^ 2) * Real.sqrt (c * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.sqrt_le_sqrt (hbd y)) (Real.sqrt_le_sqrt (hbd x))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg Y)
      _ = c * ‖Y‖ * ‖y‖ * ‖x‖ := by
          rw [Real.sqrt_mul hc0.le, Real.sqrt_mul hc0.le, Real.sqrt_sq (norm_nonneg _),
            Real.sqrt_sq (norm_nonneg _)]
          calc ‖Y‖ * (Real.sqrt c * ‖y‖ * (Real.sqrt c * ‖x‖))
              = (Real.sqrt c * Real.sqrt c) * ‖Y‖ * ‖y‖ * ‖x‖ := by ring
            _ = c * ‖Y‖ * ‖y‖ * ‖x‖ := by rw [Real.mul_self_sqrt hc0.le]
  have hsumm_xy : ∀ x y : H, Summable fun α ↦
      ‖(w α : ℂ) * ⟪(wordOp T α).adjoint y, Y ((wordOp T α).adjoint x)⟫_ℂ‖ := fun x y ↦
    summable_of_sum_le (fun _ ↦ norm_nonneg _) (hfinset_bound x y)
  have hAnorm : ∀ s : Finset (FreeMonoid (Fin n)),
      ‖∑ α ∈ s, (w α : ℂ) • (wordOp T α * Y * (wordOp T α)†)‖ ≤ c * ‖Y‖ := fun s ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc0.le (norm_nonneg Y)) fun x ↦ ?_
    by_cases h0 : (∑ α ∈ s, (w α : ℂ) • (wordOp T α * Y * (wordOp T α)†)) x = 0
    · rw [h0, norm_zero]; positivity
    · let y := (∑ α ∈ s, (w α : ℂ) • (wordOp T α * Y * (wordOp T α)†)) x
      have hsq : ‖y‖ ^ 2 ≤ c * ‖Y‖ * ‖x‖ * ‖y‖ := by
        rw [← re_inner_self_sq_env]
        refine (Complex.re_le_norm _).trans ?_
        have h1 : ⟪y, (∑ α ∈ s, (w α : ℂ) • (wordOp T α * Y * (wordOp T α)†)) x⟫_ℂ =
            ∑ α ∈ s, (w α : ℂ) * ⟪(wordOp T α).adjoint y, Y ((wordOp T α).adjoint x)⟫_ℂ := by
          rw [sum_apply, inner_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [smul_apply, inner_smul_right, mul_apply_eq_comp, mul_apply_eq_comp,
            ← ContinuousLinearMap.adjoint_inner_left]
        change ‖⟪y, (∑ α ∈ s, (w α : ℂ) • (wordOp T α * Y * (wordOp T α)†)) x⟫_ℂ‖ ≤ _
        rw [h1]
        exact (norm_sum_le _ _).trans ((hfinset_bound x y s).trans_eq (by ring))
      have hpos : 0 < ‖y‖ := norm_pos_iff.mpr h0
      nlinarith
  have hlim : ∀ x y : H, ∃ z : ℂ, Tendsto (fun s ↦ ⟪y,
      (∑ α ∈ s, (w α : ℂ) • (wordOp T α * Y * (wordOp T α)†)) x⟫_ℂ) atTop (𝓝 z) :=
    fun x y ↦ ⟨∑' α, (w α : ℂ) * ⟪(wordOp T α).adjoint y, Y ((wordOp T α).adjoint x)⟫_ℂ,
      (hsumm_xy x y).of_norm.hasSum.congr fun s ↦ by
        rw [sum_apply, inner_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [smul_apply, inner_smul_right, mul_apply_eq_comp, mul_apply_eq_comp,
          ← ContinuousLinearMap.adjoint_inner_left]⟩
  obtain ⟨L, hLnorm, hLtend⟩ := ContinuousLinearMapWOT.exists_norm_le_tendsto_of_tendsto_inner
    (Eventually.of_forall hAnorm) hlim
  exact ⟨L, hLnorm, hLtend.congr fun s ↦ ofCLM_sum' s _⟩

private theorem lowerReg_pow_series {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : Fin n → (H →L[ℂ] H)) {w wabs : FreeMonoid (Fin n) → ℝ}
    (hwabs_nn : ∀ α, 0 ≤ wabs α) (hw_abs : ∀ α, |w α| = wabs α) {c : ℝ} (hc0 : 0 < c)
    (Ψ : (H →L[ℂ] H) → (H →L[ℂ] H)) (Δ : H →L[ℂ] H)
    (hΨ_hasSum : ∀ Y, HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM
      ((w α : ℂ) • (wordOp T α * Y * (wordOp T α)†))) (ContinuousLinearMapWOT.ofCLM (Ψ Y)))
    (hsp_abs : ∀ k γ, |seriesPow w k γ| ≤ seriesPow wabs k γ)
    (hdom_abs : ∀ (m : ℕ) (z : H),
      Summable (fun γ : FreeMonoid (Fin n) ↦
        seriesPow wabs m γ * ‖(wordOp T γ).adjoint z‖ ^ 2) ∧
      ∑' γ : FreeMonoid (Fin n),
        seriesPow wabs m γ * ‖(wordOp T γ).adjoint z‖ ^ 2 ≤ c ^ m * ‖z‖ ^ 2) :
    ∀ (k : ℕ) (x y : H),
      HasSum (fun γ : FreeMonoid (Fin n) ↦
        (seriesPow w k γ : ℂ) * ⟪(wordOp T γ).adjoint y, Δ ((wordOp T γ).adjoint x)⟫_ℂ)
        ⟪y, Ψ^[k] Δ x⟫_ℂ := fun k ↦ by
  induction k with
  | zero =>
    intro x y; rw [Function.iterate_zero_apply]
    have h1 : (seriesPow w 0 1 : ℂ) *
        ⟪(wordOp T 1).adjoint y, Δ ((wordOp T 1).adjoint x)⟫_ℂ = ⟪y, Δ x⟫_ℂ := by
      simp only [seriesPow_zero, ↓reduceIte, Complex.ofReal_one, one_mul, wordOp_one,
        ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    rw [← h1]
    exact hasSum_single (1 : FreeMonoid (Fin n)) fun γ hγ ↦ by
      rw [seriesPow_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hγ, Complex.ofReal_zero, zero_mul]
  | succ k ih =>
    intro x y
    let f : FreeMonoid (Fin n) × FreeMonoid (Fin n) → ℂ := fun p ↦
      (w p.1 : ℂ) * ((seriesPow w k p.2 : ℂ) *
        ⟪(wordOp T (p.1 * p.2)).adjoint y, Δ ((wordOp T (p.1 * p.2)).adjoint x)⟫_ℂ)
    have hprod_summ : ∀ z : H, Summable fun p : FreeMonoid (Fin n) × FreeMonoid (Fin n) ↦
        wabs p.1 * (seriesPow wabs k p.2 * ‖(wordOp T (p.1 * p.2)).adjoint z‖ ^ 2) := fun z ↦ by
      obtain ⟨hs, hle⟩ := hdom_abs (k + 1) z
      have henn : ∑' p : FreeMonoid (Fin n) × FreeMonoid (Fin n),
          ENNReal.ofReal (wabs p.1 *
            (seriesPow wabs k p.2 * ‖(wordOp T (p.1 * p.2)).adjoint z‖ ^ 2)) ≤
          ENNReal.ofReal (c ^ (k + 1) * ‖z‖ ^ 2) := by
        rw [← lowerReg_prod_eq T hwabs_nn k z, ← ENNReal.ofReal_tsum_of_nonneg
          (fun γ ↦ mul_nonneg (seriesPow_nonneg hwabs_nn (k + 1) γ) (sq_nonneg _)) hs]
        exact ENNReal.ofReal_le_ofReal hle
      exact (summable_of_tsum_ofReal_le
        (fun p : FreeMonoid (Fin n) × FreeMonoid (Fin n) ↦ mul_nonneg (hwabs_nn p.1)
          (mul_nonneg (seriesPow_nonneg hwabs_nn k p.2) (sq_nonneg _)))
        (mul_nonneg (pow_nonneg hc0.le _) (sq_nonneg _)) henn).1
    have hf_summ : Summable f := by
      refine Summable.of_norm_bounded (((hprod_summ y).add (hprod_summ x)).mul_left ‖Δ‖)
        fun p ↦ ?_
      dsimp only [f]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, hw_abs]
      have hcs := (norm_inner_le_norm (𝕜 := ℂ) ((wordOp T (p.1 * p.2)).adjoint y)
        (Δ ((wordOp T (p.1 * p.2)).adjoint x))).trans
        (mul_le_mul_of_nonneg_left (Δ.le_opNorm _) (norm_nonneg _))
      have ham : ‖(wordOp T (p.1 * p.2)).adjoint y‖ * ‖(wordOp T (p.1 * p.2)).adjoint x‖ ≤
          ‖(wordOp T (p.1 * p.2)).adjoint y‖ ^ 2 + ‖(wordOp T (p.1 * p.2)).adjoint x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖(wordOp T (p.1 * p.2)).adjoint y‖ -
          ‖(wordOp T (p.1 * p.2)).adjoint x‖)]
      have h1 : |seriesPow w k p.2| *
          ‖⟪(wordOp T (p.1 * p.2)).adjoint y, Δ ((wordOp T (p.1 * p.2)).adjoint x)⟫_ℂ‖ ≤
          seriesPow wabs k p.2 * (‖Δ‖ * (‖(wordOp T (p.1 * p.2)).adjoint y‖ ^ 2 +
            ‖(wordOp T (p.1 * p.2)).adjoint x‖ ^ 2)) :=
        mul_le_mul (hsp_abs k p.2) (hcs.trans (by
          calc ‖(wordOp T (p.1 * p.2)).adjoint y‖ * (‖Δ‖ * ‖(wordOp T (p.1 * p.2)).adjoint x‖)
              = ‖Δ‖ * (‖(wordOp T (p.1 * p.2)).adjoint y‖ *
                  ‖(wordOp T (p.1 * p.2)).adjoint x‖) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left ham (norm_nonneg Δ)))
          (norm_nonneg _) (seriesPow_nonneg hwabs_nn k p.2)
      exact (mul_le_mul_of_nonneg_left h1 (hwabs_nn p.1)).trans_eq (by ring)
    have hfib : ∀ α, HasSum (fun β ↦ f (α, β))
        ((w α : ℂ) * ⟪(wordOp T α).adjoint y, Ψ^[k] Δ ((wordOp T α).adjoint x)⟫_ℂ) :=
      fun α ↦ ((ih ((wordOp T α).adjoint x) ((wordOp T α).adjoint y)).mul_left
        (w α : ℂ)).congr_fun fun β ↦ by
          simp only [f, wordOp_adjoint_mul, mul_apply_eq_comp]
    have houter : HasSum (fun α ↦
        (w α : ℂ) * ⟪(wordOp T α).adjoint y, Ψ^[k] Δ ((wordOp T α).adjoint x)⟫_ℂ)
        ⟪y, Ψ^[k + 1] Δ x⟫_ℂ := by
      rw [Function.iterate_succ_apply']
      refine (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
        (hΨ_hasSum (Ψ^[k] Δ)) x y).congr fun s ↦ ?_
      rw [← ofCLM_sum', ContinuousLinearMapWOT.ofCLM_apply, sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [smul_apply, inner_smul_right, mul_apply_eq_comp, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_left]
    have hf_hasSum : HasSum f ⟪y, Ψ^[k + 1] Δ x⟫_ℂ := by
      have h1 := hf_summ.hasSum.prod_fiberwise hfib
      exact h1.unique houter ▸ hf_summ.hasSum
    have hsig : HasSum (fun q ↦ f (wordSplitEquiv n q)) ⟪y, Ψ^[k + 1] Δ x⟫_ℂ :=
      (wordSplitEquiv n).hasSum_iff.mpr hf_hasSum
    refine hsig.sigma fun γ ↦ ?_
    have hfin : ∑ j : Fin (γ.toList.length + 1), f (wordSplitEquiv n ⟨γ, j⟩) =
        (seriesPow w (k + 1) γ : ℂ) *
          ⟪(wordOp T γ).adjoint y, Δ ((wordOp T γ).adjoint x)⟫_ℂ := by
      rw [seriesPow_succ, seriesMul_def, Complex.ofReal_sum, Finset.sum_mul,
        ← Fin.sum_univ_eq_sum_range (fun j ↦
          ((w (FreeMonoid.ofList (γ.toList.take j)) *
            seriesPow w k (FreeMonoid.ofList (γ.toList.drop j)) : ℝ) : ℂ) *
          ⟪(wordOp T γ).adjoint y, Δ ((wordOp T γ).adjoint x)⟫_ℂ)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : FreeMonoid.ofList (γ.toList.take j.1) *
          FreeMonoid.ofList (γ.toList.drop j.1) = γ := FreeMonoid.ext_iff.mpr (by simp)
      rw [wordSplitEquiv_apply]; dsimp only [f]
      rw [hmul, Complex.ofReal_mul, mul_assoc]
    exact hfin ▸ hasSum_fintype _

private theorem pureDomainSubset_lowerRegWeights {bg : FreeMonoid (Fin n) → ℝ}
    (hg : IsAdmissible bg) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hlower_reg : IsRegular (lowerRegWeights bg c)) :
    PureDomainSubset.{u} (lowerRegWeights bg c) bg := by
  have hbg := hg.hasPositiveBoundedWeights
  have hlower_inv : ∀ α, formalInv (lowerRegWeights bg c) α = lowerRegInv bg c α := fun α ↦
    formalInv_formalInv (show lowerRegInv bg c 1 = 1 by simp [lowerRegInv]) α
  rw [pureDomainSubset_iff]
  intro H _ _ _ T hT
  have hTb := regular_sum_le_of_inNoncommDomain hlower_reg hT.inNoncommDomain
  let w : FreeMonoid (Fin n) → ℝ := fun α ↦ if α = 1 then 0 else -formalInv bg α
  let wabs : FreeMonoid (Fin n) → ℝ := fun α ↦ if α = 1 then 0 else |formalInv bg α|
  have hwabs_nn : ∀ α, 0 ≤ wabs α := fun α ↦ by dsimp [wabs]; split_ifs <;> positivity
  have hw_abs : ∀ α, |w α| = wabs α := fun α ↦ by dsimp [w, wabs]; split_ifs <;> simp
  have hT_wabs_fin : ∀ (x : H) (s : Finset (FreeMonoid (Fin n))),
      ∑ α ∈ s, wabs α * ‖(wordOp T α).adjoint x‖ ^ 2 ≤ c * ‖x‖ ^ 2 := fun x s ↦ by
    have hcongr : ∑ α ∈ s, wabs α * ‖(wordOp T α).adjoint x‖ ^ 2 =
        ∑ α ∈ s.filter (· ≠ 1), |formalInv bg α| * ‖(wordOp T α).adjoint x‖ ^ 2 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      dsimp [wabs]; split_ifs <;> simp
    rw [hcongr]
    have h1 := mul_le_mul_of_nonneg_left (hTb x s) hc0.le
    rw [Finset.mul_sum] at h1
    refine (Finset.sum_congr rfl fun α hα ↦ ?_).trans_le h1
    rw [hlower_inv α, lowerRegInv, ite_eq_right_iff.mpr fun h ↦ absurd h
      (Finset.mem_filter.mp hα).2, neg_neg, ← mul_assoc, mul_div_cancel₀ _ hc0.ne']
  have hnorm_series := fun Y ↦ lowerReg_exists_map T hwabs_nn hw_abs hc0 hT_wabs_fin Y
  let Ψ : (H →L[ℂ] H) → (H →L[ℂ] H) := fun Y ↦ (hnorm_series Y).choose
  have hΨ_spec : ∀ Y, ‖Ψ Y‖ ≤ c * ‖Y‖ ∧
      HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM
        ((w α : ℂ) • (wordOp T α * Y * (wordOp T α)†)))
        (ContinuousLinearMapWOT.ofCLM (Ψ Y)) := fun Y ↦ (hnorm_series Y).choose_spec
  have hΨ_sub : ∀ Y₁ Y₂, Ψ (Y₁ - Y₂) = Ψ Y₁ - Ψ Y₂ := fun Y₁ Y₂ ↦ by
    have h := (hΨ_spec Y₁).2.sub (hΨ_spec Y₂).2
    rw [← ContinuousLinearMapWOT.ofCLM_sub] at h
    have h' : HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM
        ((w α : ℂ) • (wordOp T α * (Y₁ - Y₂) * (wordOp T α)†)))
        (ContinuousLinearMapWOT.ofCLM (Ψ Y₁ - Ψ Y₂)) := h.congr_fun fun α ↦ by
      rw [← ContinuousLinearMapWOT.ofCLM_sub, ← smul_sub, mul_sub, sub_mul]
    exact ContinuousLinearMapWOT.ofCLM_injective ((hΨ_spec (Y₁ - Y₂)).2.unique h')
  have hΨ_norm_iter : ∀ Y k, ‖Ψ^[k] Y‖ ≤ c ^ k * ‖Y‖ := fun Y k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      exact (hΨ_spec _).1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih hc0.le)
  let Δ := 1 - Ψ 1
  have hΔ_def : HasDefectOp bg T Δ := (hasDefectOp_iff_inner bg T Δ).mpr fun x y ↦ by
    have hStend : Tendsto (fun k ↦ (Finset.range (k + 1)).biUnion (wordsOfLength n))
        atTop atTop :=
      Filter.tendsto_atTop.mpr fun t ↦ Filter.eventually_atTop.mpr
        ⟨t.sup (fun α ↦ α.toList.length), fun k hk α hα ↦ Finset.mem_biUnion.mpr
          ⟨α.toList.length, Finset.mem_range.mpr (Nat.lt_succ_of_le
            ((Finset.le_sup (f := fun z : FreeMonoid (Fin n) ↦ z.toList.length) hα).trans hk)),
            mem_wordsOfLength_iff.mpr rfl⟩⟩
    have hsub := ((tendsto_const_nhds (x := ContinuousLinearMapWOT.ofCLM (1 : H →L[ℂ] H))).sub
      ((hΨ_spec 1).2.comp hStend))
    rw [← ContinuousLinearMapWOT.ofCLM_sub] at hsub
    refine (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hsub y x).congr
      fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← ofCLM_sum', ← ContinuousLinearMapWOT.ofCLM_sub, ContinuousLinearMapWOT.ofCLM_apply]
    congr 2; rw [defectPartialSum_eq_one_sub_regularPhiPartialSum, regularPhiPartialSum_def]
    congr 1; rw [sum_range_wordsOfLength _ (by simp [w]) k]
    refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun α hα ↦ ?_
    have hne : α ≠ 1 := fun h1 ↦ by
      have hlen := mem_wordsOfLength_iff.mp hα
      rw [h1, FreeMonoid.toList_one, List.length_nil] at hlen
      have := (Finset.mem_Icc.mp hp).1; omega
    simp [w, hne]
  have hΔ_sa : IsSelfAdjoint Δ := hΔ_def.isSelfAdjoint
  have hΔ0 : 0 ≤ Δ := by
    refine le_of_re_inner_le (IsSelfAdjoint.zero _) hΔ_sa fun x ↦ ?_
    rw [zero_apply, inner_zero_right, Complex.zero_re, sub_apply, one_apply_eq_self,
      inner_sub_right, Complex.sub_re, re_inner_self_sq_env, sub_nonneg]
    have h1 : (⟪x, Ψ 1 x⟫_ℂ).re ≤ ‖x‖ * ‖Ψ 1 x‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x (Ψ 1 x))
    have h2 : ‖Ψ 1‖ ≤ c := (hΨ_spec 1).1.trans (mul_le_of_le_one_right hc0.le
      ContinuousLinearMap.norm_id_le)
    have h3 : ‖Ψ 1 x‖ ≤ c * ‖x‖ := ((Ψ 1).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
    nlinarith [norm_nonneg x]
  have hsp_abs : ∀ k γ, |seriesPow w k γ| ≤ seriesPow wabs k γ := fun k ↦ by
    induction k with
    | zero => intro γ; rw [seriesPow_zero, seriesPow_zero]; split_ifs <;> simp
    | succ k ih =>
      intro γ; rw [seriesPow_succ, seriesPow_succ, seriesMul_def, seriesMul_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, hw_abs]
      exact mul_le_mul_of_nonneg_left (ih _) (hwabs_nn _)
  have hT_wabs : ∀ z : H,
      ∑' α : FreeMonoid (Fin n), ENNReal.ofReal (wabs α * ‖(wordOp T α).adjoint z‖ ^ 2) ≤
        ENNReal.ofReal (c * ‖z‖ ^ 2) := fun z ↦ by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun α _ ↦ mul_nonneg (hwabs_nn α) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hT_wabs_fin z s)
  have hdom_abs := lowerReg_dom_abs T hwabs_nn hc0 hT_wabs
  have hpow_series := lowerReg_pow_series T hwabs_nn hw_abs hc0 Ψ Δ (fun Y ↦ (hΨ_spec Y).2)
    hsp_abs hdom_abs
  have hΨ_tele : ∀ m : ℕ, ∑ k ∈ Finset.range m, Ψ^[k] Δ = 1 - Ψ^[m] 1 := fun m ↦ by
    have hsub : ∀ k, Ψ^[k] Δ = Ψ^[k] 1 - Ψ^[k + 1] 1 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hΨ_sub,
          ← Function.iterate_succ_apply' Ψ k 1, ← Function.iterate_succ_apply' Ψ (k + 1) 1]
    simp_rw [hsub]
    simpa only [Function.iterate_zero_apply] using Finset.sum_range_sub' (fun k ↦ Ψ^[k] 1) m
  have hsum_wot : HasSum (fun γ : FreeMonoid (Fin n) ↦
      ContinuousLinearMapWOT.ofCLM ((bg γ : ℂ) • (wordOp T γ * Δ * (wordOp T γ)†)))
      (ContinuousLinearMapWOT.ofCLM (1 : H →L[ℂ] H)) := by
    refine (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun x y ↦ ?_).congr
      fun s ↦ ofCLM_sum' s _
    have htarget : HasSum (fun γ : FreeMonoid (Fin n) ↦
        (bg γ : ℂ) * ⟪(wordOp T γ).adjoint y, Δ ((wordOp T γ).adjoint x)⟫_ℂ) ⟪y, x⟫_ℂ := by
      let F : ℕ × FreeMonoid (Fin n) → ℂ := fun p ↦
        (seriesPow w p.1 p.2 : ℂ) * ⟪(wordOp T p.2).adjoint y, Δ ((wordOp T p.2).adjoint x)⟫_ℂ
      have hF_dom : ∀ z : H, Summable fun p : ℕ × FreeMonoid (Fin n) ↦
          seriesPow wabs p.1 p.2 * ‖(wordOp T p.2).adjoint z‖ ^ 2 := fun z ↦ by
        have hgeom : Summable fun k : ℕ ↦ c ^ k * ‖z‖ ^ 2 :=
          (summable_geometric_of_lt_one hc0.le hc1).mul_right _
        have henn : ∑' p : ℕ × FreeMonoid (Fin n),
            ENNReal.ofReal (seriesPow wabs p.1 p.2 * ‖(wordOp T p.2).adjoint z‖ ^ 2) ≤
            ENNReal.ofReal (∑' k : ℕ, c ^ k * ‖z‖ ^ 2) := by
          rw [tsum_prod', ENNReal.ofReal_tsum_of_nonneg
            (fun k ↦ mul_nonneg (pow_nonneg hc0.le k) (sq_nonneg _)) hgeom]
          refine tsum_le_tsum fun k ↦ ?_
          obtain ⟨hsk, hlek⟩ := hdom_abs k z
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun γ ↦ mul_nonneg (seriesPow_nonneg hwabs_nn k γ) (sq_nonneg _)) hsk]
          exact ENNReal.ofReal_le_ofReal hlek
        exact (summable_of_tsum_ofReal_le
          (fun p : ℕ × FreeMonoid (Fin n) ↦
            mul_nonneg (seriesPow_nonneg hwabs_nn p.1 p.2) (sq_nonneg _))
          (tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hc0.le k) (sq_nonneg _)) henn).1
      have hF_summ : Summable F := by
        refine Summable.of_norm_bounded (((hF_dom y).add (hF_dom x)).mul_left ‖Δ‖) fun p ↦ ?_
        dsimp only [F]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hcs := (norm_inner_le_norm (𝕜 := ℂ) ((wordOp T p.2).adjoint y)
          (Δ ((wordOp T p.2).adjoint x))).trans
          (mul_le_mul_of_nonneg_left (Δ.le_opNorm _) (norm_nonneg _))
        have ham : ‖(wordOp T p.2).adjoint y‖ * ‖(wordOp T p.2).adjoint x‖ ≤
            ‖(wordOp T p.2).adjoint y‖ ^ 2 + ‖(wordOp T p.2).adjoint x‖ ^ 2 := by
          nlinarith [sq_nonneg (‖(wordOp T p.2).adjoint y‖ - ‖(wordOp T p.2).adjoint x‖)]
        refine (mul_le_mul (hsp_abs p.1 p.2) (hcs.trans (by
            calc ‖(wordOp T p.2).adjoint y‖ * (‖Δ‖ * ‖(wordOp T p.2).adjoint x‖)
                = ‖Δ‖ * (‖(wordOp T p.2).adjoint y‖ * ‖(wordOp T p.2).adjoint x‖) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left ham (norm_nonneg Δ)))
          (norm_nonneg _) (seriesPow_nonneg hwabs_nn p.1 p.2)).trans_eq (by ring)
      have hsum_k : HasSum (fun k ↦ ⟪y, Ψ^[k] Δ x⟫_ℂ) (∑' p, F p) :=
        hF_summ.hasSum.prod_fiberwise fun k ↦ hpow_series k x y
      have htend_yx : Tendsto (fun m ↦ ∑ k ∈ Finset.range m, ⟪y, Ψ^[k] Δ x⟫_ℂ)
          atTop (𝓝 ⟪y, x⟫_ℂ) := by
        have hzero : Tendsto (fun m ↦ ⟪y, Ψ^[m] 1 x⟫_ℂ) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hpow0 : Tendsto (fun m ↦ ‖y‖ * (c ^ m * ‖(1 : H →L[ℂ] H)‖ * ‖x‖))
              atTop (𝓝 0) := by
            have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const
              ‖(1 : H →L[ℂ] H)‖).mul_const ‖x‖ |>.const_mul ‖y‖
            simpa only [zero_mul, mul_zero] using h1
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hpow0
          refine (norm_inner_le_norm (𝕜 := ℂ) y (Ψ^[m] 1 x)).trans
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg y))
          exact ((Ψ^[m] 1).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hΨ_norm_iter 1 m) (norm_nonneg x))
        have ht : Tendsto (fun m ↦ ⟪y, x⟫_ℂ - ⟪y, Ψ^[m] 1 x⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := ⟪y, x⟫_ℂ)).sub hzero
        refine ht.congr fun m ↦ ?_
        rw [← inner_sum, ← sum_apply, hΨ_tele m, sub_apply, one_apply_eq_self, inner_sub_right]
      have hF_eq : ∑' p, F p = ⟪y, x⟫_ℂ := tendsto_nhds_unique hsum_k.tendsto_sum_nat htend_yx
      have hF_swap : HasSum (fun p : FreeMonoid (Fin n) × ℕ ↦ F (p.2, p.1)) ⟪y, x⟫_ℂ :=
        ((Equiv.prodComm (FreeMonoid (Fin n)) ℕ).hasSum_iff (f := F)).mpr (hF_eq ▸ hF_summ.hasSum)
      refine hF_swap.prod_fiberwise fun γ ↦ ?_
      have hfin : ∑ k ∈ Finset.range (γ.toList.length + 1), F (k, γ) =
          (bg γ : ℂ) * ⟪(wordOp T γ).adjoint y, Δ ((wordOp T γ).adjoint x)⟫_ℂ := by
        rw [regular_series_coeff_eq hbg.one γ, Complex.ofReal_sum, Finset.sum_mul]
      rw [← hfin]
      exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        dsimp only [F]
        rw [seriesPow_eq_zero_of_lt (show w 1 = 0 from by simp [w]) (by omega),
          Complex.ofReal_zero, zero_mul]
    refine (htarget.congr fun s ↦ ?_).trans_eq (by
      simp only [ContinuousLinearMapWOT.ofCLM_apply, one_apply_eq_self])
    rw [ContinuousLinearMapWOT.ofCLM_apply, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [smul_apply, inner_smul_right, mul_apply_eq_comp, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_left]
  have hTbg : InNoncommDomain bg T :=
    (inNoncommDomain_iff bg T).mpr ⟨Δ, hΔ_def, hΔ0, 1, le_rfl, hsum_wot⟩
  exact (isPureTuple_iff bg T).mpr ⟨hTbg, by rwa [defectOp_eq_of_hasDefectOp hΔ_def]⟩

/-- **Proposition 2.6** (`\label{inclusions}`, `main.tex:798-822`):
every admissible free holomorphic function $g$ admits regular envelopes $g_1$ (`lowerRegWeights`)
and $g_2$ (`upperRegWeights`) satisfying
$\mathcal{D}_{g_1^{-1}}^{\mathrm{pure}} \subset \mathcal{D}_{g^{-1}}^{\mathrm{pure}} \subset
\mathcal{D}_{g_2^{-1}}^{\mathrm{pure}}$. -/
theorem proposition_regular_domain_inclusions [NeZero n] {bg : FreeMonoid (Fin n) → ℝ}
    (hg : IsAdmissible bg) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    IsRegular (lowerRegWeights bg c) ∧ IsRegular (upperRegWeights bg) ∧
      PureDomainSubset.{u} (lowerRegWeights bg c) bg ∧
      PureDomainSubset.{u} bg (upperRegWeights bg) := by
  have hbg := hg.hasPositiveBoundedWeights
  have hd : 0 < maxWeightRatio bg := maxWeightRatio_pos hbg
  have hlower_reg : IsRegular (lowerRegWeights bg c) := isRegular_lowerRegWeights hg hc0 hc1
  have hupper_reg : IsRegular (upperRegWeights bg) := isRegular_scaled_szego n hd
  have hsub2 : PureDomainSubset.{u} bg (upperRegWeights bg) :=
    ((theorem_domain_inclusion_tfae.{u} hg hupper_reg.isAdmissible hbg
      ((isRegular_iff _).mp hupper_reg).1).out 1 2).mpr
      (isPureTuple_weightedLeftCreation_of_scaled_szego hbg hd (weightRatio_le_maxWeightRatio hbg))
  exact ⟨hlower_reg, hupper_reg, pureDomainSubset_lowerRegWeights hg hc0 hc1 hlower_reg, hsub2⟩

/-- **Theorem 2.7** (`\label{Be-gen}`, `main.tex:827-846`):
for any admissible free holomorphic function $f$ (`[NeZero n]`) with $d = \sup_{i,\alpha}
b_\alpha / b_{g_i\alpha}$, a subspace $\mathcal{M} \subseteq F^2(H_n) \widehat{\otimes}
\mathcal{K}$ is jointly invariant under $\mathbf{W}^{(f)} \otimes I_{\mathcal{K}}$ if and only if
$\mathcal{M}$ is the range of a partial isometry
$\Psi : F^2(H_n) \widehat{\otimes} \mathcal{D} \to F^2(H_n) \widehat{\otimes} \mathcal{K}$
satisfying $\sqrt{d}\,\Psi (S_i \otimes I_{\mathcal{D}}) =
(W_i^{(f)} \otimes I_{\mathcal{K}})\Psi$. -/
theorem theorem_beurling_general [NeZero n] {bf : FreeMonoid (Fin n) → ℝ}
    (hf : IsAdmissible bf)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K)) :
    IsJointInvariant (tensorModel bf hf.hasPositiveBoundedWeights K) M ↔
      ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℂ D) (_ : CompleteSpace D)
        (Ψ : HilbertTensor ℂ (FullFockSpace n) D →L[ℂ] HilbertTensor ℂ (FullFockSpace n) K),
        Ψ.IsPartialIsometry ∧ LinearMap.range Ψ.toLinearMap = M ∧
        ∀ i : Fin n,
          ((Real.sqrt (maxWeightRatio bf) : ℝ) : ℂ) •
              (Ψ ∘L HilbertTensor.mapL (leftCreation n i) (.id ℂ D)) =
            tensorModel bf hf.hasPositiveBoundedWeights K i ∘L Ψ := by
  obtain ⟨-, hupper_reg, -, hsub⟩ :=
    proposition_regular_domain_inclusions.{0} hf (c := 1 / 2) (by norm_num) (by norm_num)
  rw [theorem_inv_subspace_beurling hf hupper_reg hsub M]
  refine exists_congr fun D ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun Ψ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall_congr' fun i ↦ ?_
  rw [show tensorModel (upperRegWeights bf) ((isRegular_iff _).mp hupper_reg).1 D i =
      HilbertTensor.mapL (weightedLeftCreation (upperRegWeights bf)
        ((isRegular_iff _).mp hupper_reg).1 i) (.id ℂ D) from rfl,
    weightedLeftCreation_upperRegWeights hf.hasPositiveBoundedWeights
      ((isRegular_iff _).mp hupper_reg).1 i, HilbertTensor.mapL_smul_left,
    ContinuousLinearMap.comp_smul]

end RegularEnvelopes

end Papers.arxiv_2404_09073
