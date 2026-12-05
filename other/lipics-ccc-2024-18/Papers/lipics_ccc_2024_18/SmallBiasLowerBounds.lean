module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, Symmetry, Smoothing: I", lipics-ccc-2024-18, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2024.18. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2024_18.Defs
public import Papers.lipics_ccc_2024_18.CircuitGadgets

import Papers.lipics_ccc_2024_18.DistAlpha
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Bias Lower Bounds for Read-Once Branching Programs and `AC⁰` (Corollaries 11 & 12)

Formalizes the block-product reductions and Corollaries 11 and 12 of Derksen, Ivanov, Lee, and
Viola (LIPIcs CCC 2024, `doi:10.4230/LIPIcs.CCC.2024.18`):

- **Block product properties**: `isEpsBiased_blockProductPMF` and `xorPMF_blockProductPMF_noisePMF`.
- **Corollary 11**: Read-once branching program separations
  (`exists_smallBias_readOnceBP_separation` and
  `exists_smallBias_readOnceBP_separation_of_le_half`).
- **Corollary 12**: Constant-depth `AC⁰` circuit separation (`exists_smallBias_ac0_separation`).

All results are proved under standard Lean axioms with zero `sorry`.
-/

public section

namespace Papers.lipics_ccc_2024_18

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset
open PaperLib.BooleanCircuit PaperLib.BooleanFunction
open scoped BigOperators ENNReal

/-! ### Private Rewrites -/

private lemma expect_eq {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    expect D f = ∑ x : Fin n → Bool, (D x).toReal * f x := rfl

private lemma prob_eq_expect {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] : prob D P = expect D (fun x ↦ if P x then 1 else 0) := rfl

private lemma prob_eq_sum {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] :
    prob D P = ∑ x : Fin n → Bool, (D x).toReal * (if P x then 1 else 0) := rfl

private lemma blockSlice_apply {n B m : ℕ} (hBm : B * m ≤ n) (x : Fin n → Bool)
    (j : Fin B) (i : Fin m) :
    blockSlice hBm x j i = x ⟨j.val * m + i.val, by have := j.isLt; have := i.isLt; nlinarith⟩ :=
  rfl

/-! ### Section 5: Block Product Helpers and Corollaries 11 & 12 -/

private def blockDecomp {n B m : ℕ} (hBm : B * m ≤ n) :
    (Fin n → Bool) ≃ (Fin B → Fin m → Bool) × (Fin (n - B * m) → Bool) where
  toFun x := (blockSlice hBm x, fun i ↦ x ⟨B * m + i.val, by omega⟩)
  invFun p i :=
    if h : i.val < B * m then
      have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at h
      p.1 ⟨i.val / m, (Nat.div_lt_iff_lt_mul hm).mpr h⟩ ⟨i.val % m, Nat.mod_lt _ hm⟩
    else p.2 ⟨i.val - B * m, by omega⟩
  left_inv x := by
    ext i; dsimp only; split_ifs
    · rw [blockSlice_apply]; congr 1; exact Fin.ext (Nat.div_add_mod' i.val m)
    · congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv p := Prod.ext (funext fun j ↦ funext fun i ↦ by
    have hlt : j.val * m + i.val < B * m := by have := j.isLt; have := i.isLt; nlinarith
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
    dsimp only; rw [blockSlice_apply]; dsimp only; rw [dite_eq_left hlt]
    rw [show (⟨(j.val * m + i.val) / m, (Nat.div_lt_iff_lt_mul hm).mpr hlt⟩ : Fin B) = j from
        Fin.ext (by dsimp only; rw [mul_comm j.val m, Nat.mul_add_div hm,
          Nat.div_eq_of_lt i.isLt, add_zero]),
      show (⟨(j.val * m + i.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = i from
        Fin.ext (by dsimp only; rw [mul_comm j.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt])])
    (funext fun i ↦ by
      dsimp only; rw [dite_eq_right (by omega),
        show (⟨B * m + i.val - B * m, by omega⟩ : Fin (n - B * m)) = i from
          Fin.ext (Nat.add_sub_cancel_left _ _)])

private lemma expect_blockProductPMF_chi {n B m : ℕ} (hBm : B * m ≤ n)
    (D₀ : PMF (Fin m → Bool)) (S : Finset (Fin n)) :
    let Sb : Fin B → Finset (Fin m) := fun j ↦
      univ.filter fun i : Fin m ↦ (⟨j.val * m + i.val, by
        have := j.isLt; have := i.isLt; nlinarith⟩ : Fin n) ∈ S
    let Sp : Finset (Fin (n - B * m)) :=
      univ.filter fun i : Fin (n - B * m) ↦ (⟨B * m + i.val, by omega⟩ : Fin n) ∈ S
    expect (blockProductPMF n B m hBm D₀) (chi ℝ S) =
      (∏ j : Fin B, expect D₀ (chi ℝ (Sb j))) * (if Sp = ∅ then 1 else 0) := by
  classical
  intro Sb Sp
  have hchi_split : ∀ (y : Fin B → Fin m → Bool) (z : Fin (n - B * m) → Bool),
      chi ℝ S ((blockDecomp hBm).symm (y, z)) =
        (∏ j : Fin B, chi ℝ (Sb j) (y j)) * chi ℝ Sp z := fun y z ↦ by
    set x := (blockDecomp hBm).symm (y, z)
    have hbx : ∀ j : Fin B, blockSlice hBm x j = y j := fun j ↦
      congrFun (congrArg Prod.fst ((blockDecomp hBm).apply_symm_apply (y, z))) j
    have hzx : ∀ i : Fin (n - B * m), x ⟨B * m + i.val, by omega⟩ = z i := fun i ↦
      congrFun (congrArg Prod.snd ((blockDecomp hBm).apply_symm_apply (y, z))) i
    simp only [chi_eq_prod_signVal]
    let eIdx : Fin n ≃ (Fin B × Fin m) ⊕ Fin (n - B * m) :=
      { toFun := fun t ↦
          if h : t.val < B * m then
            have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at h
            Sum.inl (⟨t.val / m, (Nat.div_lt_iff_lt_mul hm).mpr h⟩, ⟨t.val % m, Nat.mod_lt _ hm⟩)
          else Sum.inr ⟨t.val - B * m, by omega⟩
        invFun := fun s ↦ match s with
          | Sum.inl (j, i) => ⟨j.val * m + i.val, by have := j.isLt; have := i.isLt; nlinarith⟩
          | Sum.inr i => ⟨B * m + i.val, by omega⟩
        left_inv := fun t ↦ by
          dsimp only; split_ifs with h
          · exact Fin.ext (Nat.div_add_mod' t.val m)
          · exact Fin.ext (by dsimp only; omega)
        right_inv := fun s ↦ by
          rcases s with ⟨j, i⟩ | i
          · have hlt : j.val * m + i.val < B * m := by have := j.isLt; have := i.isLt; nlinarith
            have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
            dsimp only; rw [dite_eq_left hlt]; congr 1
            refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
            · dsimp only; rw [mul_comm j.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt i.isLt,
              add_zero]
            · dsimp only; rw [mul_comm j.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
          · dsimp only; rw [dite_eq_right (by omega)]; congr 1
            exact Fin.ext (Nat.add_sub_cancel_left _ _) }
    have hprod_S : ∏ t ∈ S, signVal (x t) = ∏ t : Fin n, if t ∈ S then signVal (x t) else 1 := by
      rw [← Finset.prod_filter]; exact Finset.prod_congr (by ext t; simp) fun _ _ ↦ rfl
    rw [hprod_S, ← Fintype.prod_equiv eIdx.symm _ _ fun _ ↦ rfl, Fintype.prod_sum_type,
      Fintype.prod_prod_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext i; simp [Sb, eIdx]) fun i _ ↦ ?_; rw [← hbx j]; rfl
    · rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext i; simp [Sp, eIdx]) fun i _ ↦ ?_; rw [← hzx i]; rfl
  rw [expect_eq]; simp_rw [blockProductPMF_apply_toReal]
  rw [← (blockDecomp hBm).symm.sum_comp, Fintype.sum_prod_type]
  have hbx : ∀ (y : Fin B → Fin m → Bool) (z : Fin (n - B * m) → Bool) (j : Fin B),
      blockSlice hBm ((blockDecomp hBm).symm (y, z)) j = y j := fun y z j ↦
    congrFun (congrArg Prod.fst ((blockDecomp hBm).apply_symm_apply (y, z))) j
  simp_rw [hbx, hchi_split]
  have hinner : ∀ y : Fin B → Fin m → Bool,
      ∑ z : Fin (n - B * m) → Bool,
          ((∏ j : Fin B, (D₀ (y j)).toReal) * ((2 : ℝ) ^ (n - B * m))⁻¹) *
            ((∏ j : Fin B, chi ℝ (Sb j) (y j)) * chi ℝ Sp z) =
        (∏ j : Fin B, (D₀ (y j)).toReal * chi ℝ (Sb j) (y j)) *
          (if Sp = ∅ then 1 else 0) := fun y ↦ by
    rw [← expect_chi Sp, Fintype.expect_eq_sum_div_card, card_hypercube,
      div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
    exact sum_congr rfl fun z _ ↦ by rw [Finset.prod_mul_distrib]; ring
  simp_rw [hinner, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (f := fun j (y : Fin m → Bool) ↦ (D₀ y).toReal * chi ℝ (Sb j) y)]
  rfl

/-- `blockProductPMF` preserves `ε`-bias: if `D₀` is `ε`-biased (`0 ≤ ε`), then
`blockProductPMF n B m hBm D₀` is `ε`-biased. -/
theorem isEpsBiased_blockProductPMF {n B m : ℕ} (hBm : B * m ≤ n) {D₀ : PMF (Fin m → Bool)}
    {ε : ℝ} (hε : 0 ≤ ε) (hD₀ : IsEpsBiased D₀ ε) :
    IsEpsBiased (blockProductPMF n B m hBm D₀) ε := by
  classical
  intro S hS1 _
  rw [expect_blockProductPMF_chi]
  set Sb : Fin B → Finset (Fin m) := fun j ↦
    univ.filter fun i : Fin m ↦ (⟨j.val * m + i.val, by
      have := j.isLt; have := i.isLt; nlinarith⟩ : Fin n) ∈ S
  set Sp : Finset (Fin (n - B * m)) :=
    univ.filter fun i : Fin (n - B * m) ↦ (⟨B * m + i.val, by omega⟩ : Fin n) ∈ S
  by_cases hSp : Sp = ∅
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hSp h, mul_one, Finset.abs_prod]
    have hex : ∃ j₀ : Fin B, 0 < (Sb j₀).card := by
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hS1
      by_cases hlt : t.val < B * m
      · have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hlt
        refine ⟨⟨t.val / m, (Nat.div_lt_iff_lt_mul hm).mpr hlt⟩, Finset.card_pos.mpr ⟨⟨t.val % m,
          Nat.mod_lt _ hm⟩, ?_⟩⟩
        simp only [Sb, mem_filter, mem_univ, true_and]
        have heq : (⟨t.val / m * m + t.val % m, by
            have := (Nat.div_lt_iff_lt_mul hm).mpr hlt; have := Nat.mod_lt t.val hm; nlinarith⟩ :
            Fin n) = t := Fin.ext (Nat.div_add_mod' t.val m)
        simpa only [heq] using ht
      · exfalso
        have heq : (⟨B * m + (t.val - B * m), by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
        have hmem : (⟨t.val - B * m, by omega⟩ : Fin (n - B * m)) ∈ Sp := by
          simp only [Sp, mem_filter, mem_univ, true_and]; simpa only [heq] using ht
        rw [hSp] at hmem; exact notMem_empty _ hmem
    obtain ⟨j₀, hj₀⟩ := hex
    rw [← Finset.mul_prod_erase univ (fun j ↦ |expect D₀ (chi ℝ (Sb j))|) (mem_univ j₀)]
    have h1 : |expect D₀ (chi ℝ (Sb j₀))| ≤ ε :=
      hD₀ (Sb j₀) hj₀ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
    have hrest : ∏ j ∈ univ.erase j₀, |expect D₀ (chi ℝ (Sb j))| ≤ 1 := by
      calc ∏ j ∈ univ.erase j₀, |expect D₀ (chi ℝ (Sb j))|
          ≤ ∏ _j ∈ univ.erase j₀, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
              rw [expect_eq]
              calc |∑ y : Fin m → Bool, (D₀ y).toReal * chi ℝ (Sb j) y|
                  ≤ ∑ y : Fin m → Bool, |(D₀ y).toReal * chi ℝ (Sb j) y| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ = ∑ y : Fin m → Bool, (D₀ y).toReal := sum_congr rfl fun y _ ↦ by
                    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_chi, mul_one]
                _ = 1 := sum_pmf_toReal D₀
        _ = 1 := by simp
    calc |expect D₀ (chi ℝ (Sb j₀))| * ∏ j ∈ univ.erase j₀, |expect D₀ (chi ℝ (Sb j))|
        ≤ ε * 1 := mul_le_mul h1 hrest (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hε
      _ = ε := mul_one ε
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hSp, mul_zero, abs_zero]; exact hε

/-- Noise `noisePMF n ρ` commutes with `blockProductPMF`. -/
theorem xorPMF_blockProductPMF_noisePMF {n B m : ℕ} (hBm : B * m ≤ n)
    (D₀ : PMF (Fin m → Bool)) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    xorPMF (blockProductPMF n B m hBm D₀) (noisePMF n ρ hρ) =
      blockProductPMF n B m hBm (xorPMF D₀ (noisePMF m ρ hρ)) := by
  classical
  refine pmf_eq_of_expect_chi_eq fun S ↦ ?_
  rw [expect_xorPMF_chi, expect_noisePMF_chi, expect_blockProductPMF_chi,
    expect_blockProductPMF_chi]
  set Sb : Fin B → Finset (Fin m) := fun j ↦
    univ.filter fun i : Fin m ↦ (⟨j.val * m + i.val, by
      have := j.isLt; have := i.isLt; nlinarith⟩ : Fin n) ∈ S
  set Sp : Finset (Fin (n - B * m)) :=
    univ.filter fun i : Fin (n - B * m) ↦ (⟨B * m + i.val, by omega⟩ : Fin n) ∈ S
  by_cases hSp : Sp = ∅
  · simp only [hSp, ↓reduceIte, mul_one, expect_xorPMF_chi, expect_noisePMF_chi,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    have hdisj : S = univ.biUnion fun j : Fin B ↦
        (Sb j).map (⟨fun i : Fin m ↦ (⟨j.val * m + i.val, by
          have := j.isLt; have := i.isLt; nlinarith⟩ : Fin n), fun a b h ↦ by
            have h1 := congrArg Fin.val h; dsimp only at h1
            exact Fin.ext (Nat.add_left_cancel h1)⟩ : Fin m ↪ Fin n) := by
      ext t; simp only [mem_biUnion, mem_univ, true_and, mem_map, Sb, mem_filter]
      constructor
      · intro ht
        by_cases hlt : t.val < B * m
        · have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hlt
          have heq : (⟨t.val / m * m + t.val % m, by
              have := (Nat.div_lt_iff_lt_mul hm).mpr hlt; have := Nat.mod_lt t.val hm; nlinarith⟩ :
              Fin n) = t := Fin.ext (Nat.div_add_mod' t.val m)
          exact ⟨⟨t.val / m, (Nat.div_lt_iff_lt_mul hm).mpr hlt⟩, ⟨t.val % m, Nat.mod_lt _ hm⟩,
            by simpa only [heq] using ht, heq⟩
        · exfalso
          have heq : (⟨B * m + (t.val - B * m), by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
          have hmem : (⟨t.val - B * m, by omega⟩ : Fin (n - B * m)) ∈ Sp := by
            simp only [Sp, mem_filter, mem_univ, true_and]; simpa only [heq] using ht
          rw [hSp] at hmem; exact notMem_empty _ hmem
      · rintro ⟨_, _, hi, rfl⟩; exact hi
    conv_lhs => rw [hdisj]
    rw [Finset.card_biUnion]
    · exact sum_congr rfl fun _ _ ↦ Finset.card_map _
    · intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro t ht1 ht2
      rcases mem_map.mp ht1 with ⟨i₁, _, rfl⟩; rcases mem_map.mp ht2 with ⟨i₂, _, heq⟩
      have hv := congrArg Fin.val heq
      change j₂.val * m + i₂.val = j₁.val * m + i₁.val at hv
      have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i₁
      have hdiv := congrArg (· / m) hv
      rw [mul_comm j₁.val m, mul_comm j₂.val m, Nat.mul_add_div hm, Nat.mul_add_div hm,
        Nat.div_eq_of_lt i₁.isLt, Nat.div_eq_of_lt i₂.isLt, add_zero, add_zero] at hdiv
      exact hne (Fin.ext hdiv.symm)
  · simp [hSp]

private lemma prob_false_sub_eq_true_sub {n : ℕ} (D₁ D₂ : PMF (Fin n → Bool))
    (g : (Fin n → Bool) → Bool) :
    prob D₁ (fun x ↦ g x = false) - prob D₂ (fun x ↦ g x = false) =
      prob D₂ (fun x ↦ g x = true) - prob D₁ (fun x ↦ g x = true) := by
  have h1 : ∀ D : PMF (Fin n → Bool),
      prob D (fun x ↦ g x = false) + prob D (fun x ↦ g x = true) = 1 := fun D ↦ by
    rw [prob_eq_expect, prob_eq_expect, ← expect_add,
      show (fun x : Fin n → Bool ↦
        (if g x = false then (1 : ℝ) else 0) + (if g x = true then (1 : ℝ) else 0)) =
        fun _ ↦ 1 from funext fun x ↦ by cases g x <;> simp, expect_const]
  linarith [h1 D₁, h1 D₂]

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h; linarith

private lemma block_threshold_chebyshev_of_thm9 {n m k : ℕ} (hBm : m * m ≤ n)
    {c₁' c₂' c₂ ρ : ℝ} (hc₂_pos : 0 < c₂) (hc₂_le' : c₂ ≤ c₂')
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1)
    {D₀ : PMF (Fin m → Bool)} (hD₀_bias : IsEpsBiased D₀ ((c₁' * (k : ℝ) / (m : ℝ)) ^ k))
    (hD₀_sep : prob (xorPMF D₀ (noisePMF m ρ ⟨le_of_lt hρ.1, hρ.2⟩))
        (fun y ↦ 2 * Real.sqrt (2 * (k : ℝ) * m) ≤ signSum y) ≥
      prob (uniformPMF m)
        (fun y ↦ 2 * Real.sqrt (2 * (k : ℝ) * m) ≤ signSum y) + (c₂' * ρ) ^ (2 * k))
    (hc₁' : 0 ≤ c₁') (hcheb : (m : ℝ) * ((c₂ * ρ) ^ (2 * k)) ^ 2 ≥ 12) :
    ∃ (τ_in τ_out : ℕ),
      IsEpsBiased (blockProductPMF n m m hBm D₀) ((c₁' * (k : ℝ) / (m : ℝ)) ^ k) ∧
      prob (uniformPMF n)
          (fun x ↦ blockThresholdOfThresholds n m m hBm τ_in τ_out x = false) -
        prob (xorPMF (blockProductPMF n m m hBm D₀) (noisePMF n ρ ⟨le_of_lt hρ.1, hρ.2⟩))
          (fun x ↦ blockThresholdOfThresholds n m m hBm τ_in τ_out x = false) ≥ 1 / 3 := by
  set τ_in : ℕ := Nat.ceil ((m : ℝ) / 2 + Real.sqrt (2 * (k : ℝ) * (m : ℝ)))
  have hpeq : ∀ μ : PMF (Fin m → Bool),
      prob μ (fun y ↦ τ_in ≤ falseCount y) =
        prob μ (fun y ↦ 2 * Real.sqrt (2 * (k : ℝ) * (m : ℝ)) ≤ signSum y) := fun μ ↦ by
    rw [prob_eq_sum, prob_eq_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    have hiff : (τ_in ≤ falseCount y) ↔ (2 * Real.sqrt (2 * (k : ℝ) * (m : ℝ)) ≤ signSum y) := by
      rw [signSum_eq_two_mul_falseCount_sub]; dsimp only [τ_in]; rw [Nat.ceil_le]
      constructor <;> intro h <;> linarith
    simp [hiff]
  have hgap :
      prob (xorPMF D₀ (noisePMF m ρ ⟨le_of_lt hρ.1, hρ.2⟩)) (fun y ↦ τ_in ≤ falseCount y) -
        prob (uniformPMF m) (fun y ↦ τ_in ≤ falseCount y) ≥ (c₂ * ρ) ^ (2 * k) := by
    rw [hpeq, hpeq]
    have hc2_pow : (c₂ * ρ) ^ (2 * k) ≤ (c₂' * ρ) ^ (2 * k) :=
      pow_le_pow_left₀ (mul_nonneg hc₂_pos.le hρ.1.le)
        (mul_le_mul_of_nonneg_right hc₂_le' hρ.1.le) (2 * k)
    linarith
  obtain ⟨τ_out, hsep⟩ := blockThresholdOfThresholds_chebyshev hBm τ_in
    (xorPMF D₀ (noisePMF m ρ ⟨le_of_lt hρ.1, hρ.2⟩))
    (pow_pos (mul_pos hc₂_pos hρ.1) (2 * k)) hgap hcheb
  refine ⟨τ_in, τ_out, isEpsBiased_blockProductPMF hBm (by positivity) hD₀_bias, ?_⟩
  rw [xorPMF_blockProductPMF_noisePMF hBm D₀ ⟨le_of_lt hρ.1, hρ.2⟩, prob_false_sub_eq_true_sub]
  exact hsep

/-- **Corollary 11**: There exists a universal constant `c₁ > 0` such that for every
`ρ ∈ (0, 1]`, for all sufficiently large `n`, there is a
`n^(-(c₁ log n / log(2 / ρ)))`-biased distribution `D` and a threshold-of-thresholds computable
by a read-once branching program of width `n^2` distinguishing `uniformPMF n` from `D · N_ρ`
by at least `1 / 3`. -/
theorem exists_smallBias_readOnceBP_separation :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ ρ : ℝ, (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) →
        ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          ∃ (D : PMF (Fin n → Bool)) (B m τ_in τ_out : ℕ) (hBm : B * m ≤ n),
            IsEpsBiased D ((n : ℝ) ^ (-(c₁ * Real.log n / Real.log (2 / ρ)))) ∧
            ComputableByReadOnceBP (n ^ 2)
              (fun x ↦ signVal (blockThresholdOfThresholds n B m hBm τ_in τ_out x)) ∧
            (prob (uniformPMF n)
                (fun x ↦ blockThresholdOfThresholds n B m hBm τ_in τ_out x = false) -
              prob (xorPMF D (noisePMF n ρ ⟨le_of_lt hρ.1, hρ.2⟩))
                (fun x ↦ blockThresholdOfThresholds n B m hBm τ_in τ_out x = false) ≥ 1 / 3) := by
  obtain ⟨c₁', c₂', hc₁', hc₂', hthm9⟩ := exists_smallBias_threshold_separation
  set c₂ : ℝ := min c₂' (1 / 2)
  have hc₂_pos : 0 < c₂ := lt_min hc₂' (by norm_num)
  have hc₂_le : c₂ ≤ 1 / 2 := min_le_right _ _
  have hc₂_le' : c₂ ≤ c₂' := min_le_left _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K₀ : ℝ := 1 + Real.log (1 / c₂) / Real.log 2
  have hlog_c2_pos : 0 < Real.log (1 / c₂) := Real.log_pos (by rw [one_lt_div hc₂_pos]; linarith)
  have hK₀_pos : 0 < K₀ := by positivity
  refine ⟨1 / (128 * K₀), by positivity, fun ρ hρ ↦ ?_⟩
  set Lρ : ℝ := Real.log (1 / (c₂ * ρ))
  have hρ_pos : 0 < ρ := hρ.1
  have hc2ρ_pos : 0 < c₂ * ρ := mul_pos hc₂_pos hρ.1
  have hLρ_pos : 0 < Lρ := Real.log_pos (by rw [one_lt_div hc2ρ_pos]; nlinarith [hρ.1, hρ.2])
  have hLρ_le : Lρ ≤ K₀ * Real.log (2 / ρ) := by
    have hlog2ρ : Real.log 2 ≤ Real.log (2 / ρ) :=
      Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hρ.1]; linarith [hρ.2])
    have hlog1ρ : Real.log (1 / ρ) ≤ Real.log (2 / ρ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hρ.1.le)
    have hsplit : Lρ = Real.log (1 / c₂) + Real.log (1 / ρ) := by
      dsimp only [Lρ]; rw [show 1 / (c₂ * ρ) = (1 / c₂) * (1 / ρ) by ring,
        Real.log_mul (by positivity) (by positivity)]
    rw [hsplit]; dsimp only [K₀]
    nlinarith [show Real.log (1 / c₂) = (Real.log (1 / c₂) / Real.log 2) * Real.log 2 by
      field_simp [hlog2_pos.ne']]
  set M_req : ℝ := max (Real.exp (32 * Lρ)) (max (331776 : ℝ) ((32 * max c₁' 1 / Lρ) ^ 8))
  refine ⟨Nat.ceil M_req + 100, fun n hn ↦ ?_⟩
  have hn_R : M_req ≤ (n : ℝ) :=
    (Nat.le_ceil M_req).trans (by exact_mod_cast (by omega : Nat.ceil M_req ≤ n))
  have hn_ge : (331776 : ℝ) ≤ (n : ℝ) := (le_max_of_le_right (le_max_left _ _)).trans hn_R
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_ge : 32 * Lρ ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp (32 * Lρ)]; exact Real.log_le_log (Real.exp_pos _)
      ((le_max_left _ _).trans hn_R)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn18_ge : 32 * max c₁' 1 / Lρ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hr := Real.rpow_le_rpow (by positivity)
      ((le_max_of_le_right (le_max_right _ _)).trans hn_R) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      show (8 : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
  have hn14_ge24 : (24 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h24 : (24 : ℝ) ^ 4 ≤ (n : ℝ) := by
      linarith
    have hr := Real.rpow_le_rpow (by norm_num) h24 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat,
      show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
  set m : ℕ := Nat.sqrt n
  have hBm : m * m ≤ n := Nat.sqrt_le n
  have hm_ge_half : Real.sqrt (n : ℝ) / 2 ≤ (m : ℝ) := by
    have hsq100 : (100 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]; linarith
    have hm1 : Real.sqrt (n : ℝ) < (m : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      have : (n : ℝ) < ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_sqrt n
      push_cast at this; linarith
    linarith
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le]
    exact_mod_cast (by simpa [sq] using hBm : m ^ 2 ≤ n)
  set k : ℕ := Nat.floor (Real.log (n : ℝ) / (16 * Lρ))
  have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hlt : Real.log (n : ℝ) / (16 * Lρ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [h0, Nat.cast_zero, zero_add, div_lt_iff₀ (by positivity)] at hlt; linarith
  have hk_le : (k : ℝ) ≤ Real.log (n : ℝ) / (16 * Lρ) := Nat.floor_le (by positivity)
  have hk_ge : Real.log (n : ℝ) / (32 * Lρ) ≤ (k : ℝ) := by
    have hlt : Real.log (n : ℝ) / (16 * Lρ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) / (32 * Lρ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : Real.log (n : ℝ) / (16 * Lρ) = 2 * (Real.log (n : ℝ) / (32 * Lρ)) := by
      field_simp [hLρ_pos.ne']; ring
    linarith
  have hlogn_le_n18 : Real.log (n : ℝ) ≤ 16 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 := log_le_two_sqrt (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hn_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le] at h1
    norm_num at h1; linarith
  have hn18_sq : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hn14_sq : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; norm_num
  have h16k_le_m : 16 * k ≤ m := by
    have hR : 16 * (k : ℝ) ≤ (m : ℝ) := by
      calc 16 * (k : ℝ) ≤ Real.log (n : ℝ) / Lρ := by
            have := mul_le_mul_of_nonneg_left hk_le (by norm_num : (0 : ℝ) ≤ 16)
            linarith [show 16 * (Real.log (n : ℝ) / (16 * Lρ)) = Real.log (n : ℝ) / Lρ by
              field_simp [hLρ_pos.ne']]
        _ ≤ (16 / Lρ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
            have := div_le_div_of_nonneg_right hlogn_le_n18 hLρ_pos.le
            linarith [show 16 * (n : ℝ) ^ (1 / 8 : ℝ) / Lρ =
              (16 / Lρ) * (n : ℝ) ^ (1 / 8 : ℝ) by ring]
        _ ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 8 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
            have hmax : (1 : ℝ) ≤ max c₁' 1 := le_max_right _ _
            have : 16 / Lρ ≤ (1 / 2 : ℝ) * (32 * max c₁' 1 / Lρ) := by
              rw [show (1 / 2 : ℝ) * (32 * max c₁' 1 / Lρ) = 16 * max c₁' 1 / Lρ by ring]
              exact div_le_div_of_nonneg_right (by linarith) hLρ_pos.le
            linarith
        _ = (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [mul_assoc, hn18_sq]
        _ ≤ Real.sqrt (n : ℝ) / 2 := by
            have : (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
              rw [← hn14_sq]; exact le_mul_of_one_le_right (Real.rpow_nonneg hn_pos.le _)
                (by linarith)
            linarith
        _ ≤ (m : ℝ) := hm_ge_half
    exact_mod_cast hR
  obtain ⟨D₀, _, _, hD₀_bias, hD₀_sep⟩ := hthm9 m k hk_ge1 h16k_le_m
  have hδ_lb : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (c₂ * ρ) ^ (2 * k) := by
    rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log (pow_pos hc2ρ_pos (2 * k)), Real.log_pow]
    apply Real.exp_le_exp.mpr
    rw [show Real.log (c₂ * ρ) = -Lρ by dsimp only [Lρ]; rw [one_div, Real.log_inv, neg_neg]]
    push_cast
    have := mul_le_mul_of_nonneg_right hk_le hLρ_pos.le
    linarith [show Real.log (n : ℝ) / (16 * Lρ) * Lρ = Real.log (n : ℝ) / 16 by
      field_simp [hLρ_pos.ne']]
  have hcheb : (m : ℝ) * ((c₂ * ρ) ^ (2 * k)) ^ 2 ≥ 12 := by
    have hδ2 : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ((c₂ * ρ) ^ (2 * k)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hδ_lb 2
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat,
        show -(1 / 8 : ℝ) * 2 = -(1 / 4 : ℝ) by norm_num] at hsq
    have hm_δ2 : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) * ((c₂ * ρ) ^ (2 * k)) ^ 2 := by
      calc (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
          = (Real.sqrt (n : ℝ) / 2) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
              rw [Real.sqrt_eq_rpow,
                show (n : ℝ) ^ (1 / 2 : ℝ) / 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) =
                  ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) / 2 by ring,
                ← Real.rpow_add hn_pos]
              norm_num; ring
        _ ≤ (m : ℝ) * ((c₂ * ρ) ^ (2 * k)) ^ 2 :=
            mul_le_mul hm_ge_half hδ2 (Real.rpow_nonneg hn_pos.le _) (Nat.cast_nonneg _)
    linarith
  obtain ⟨τ_in, τ_out, hD_bias, hsep⟩ := block_threshold_chebyshev_of_thm9 hBm hc₂_pos hc₂_le' hρ
    hD₀_bias (hD₀_sep ρ ⟨le_of_lt hρ.1, hρ.2⟩) hc₁'.le hcheb
  refine ⟨blockProductPMF n m m hBm D₀, m, m, τ_in, τ_out, hBm, ?_, ?_, hsep⟩
  · have hbase : c₁' * (k : ℝ) / (m : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge_half
      rw [div_le_iff₀ hm_pos]
      have hmul_m : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) * (m : ℝ) := by
        calc (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
            = (n : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.sqrt (n : ℝ) / 2) := by
                rw [Real.sqrt_eq_rpow, mul_div_assoc', ← Real.rpow_add hn_pos]; norm_num; ring
          _ ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) * (m : ℝ) :=
                mul_le_mul_of_nonneg_left hm_ge_half (Real.rpow_nonneg hn_pos.le _)
      have hc1k : c₁' * (k : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        calc c₁' * (k : ℝ) ≤ max c₁' 1 * (Real.log (n : ℝ) / (16 * Lρ)) :=
              mul_le_mul (le_max_left _ _) hk_le (Nat.cast_nonneg _) (by positivity)
          _ ≤ max c₁' 1 * (16 * (n : ℝ) ^ (1 / 8 : ℝ) / (16 * Lρ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogn_le_n18 (by positivity))
                (by positivity)
          _ = (max c₁' 1 / Lρ) * (n : ℝ) ^ (1 / 8 : ℝ) := by field_simp [hLρ_pos.ne']
          _ ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 8 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
              linarith [show (1 / 2 : ℝ) * (32 * max c₁' 1 / Lρ) = 16 * (max c₁' 1 / Lρ) by ring]
          _ = (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [mul_assoc, hn18_sq]
      linarith
    have hbias_le : (c₁' * (k : ℝ) / (m : ℝ)) ^ k ≤
        (n : ℝ) ^ (-(1 / (128 * K₀) * Real.log (n : ℝ) / Real.log (2 / ρ))) := by
      have h1 : (c₁' * (k : ℝ) / (m : ℝ)) ^ k ≤ (n : ℝ) ^ (-((k : ℝ) / 4)) := by
        calc (c₁' * (k : ℝ) / (m : ℝ)) ^ k ≤ ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ k :=
              pow_le_pow_left₀ (by positivity) hbase k
          _ = (n : ℝ) ^ (-((k : ℝ) / 4)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
      have hlog2ρ_pos : 0 < Real.log (2 / ρ) :=
        Real.log_pos (by rw [one_lt_div hρ.1]; linarith [hρ.2])
      have hdiv := div_le_div_of_nonneg_left hlogn_pos.le (by positivity)
        (mul_le_mul_of_nonneg_left hLρ_le (by norm_num : (0 : ℝ) ≤ 32))
      linarith [show 1 / (128 * K₀) * Real.log (n : ℝ) / Real.log (2 / ρ) =
        (Real.log (n : ℝ) / (32 * (K₀ * Real.log (2 / ρ)))) / 4 by
        field_simp [hK₀_pos.ne', hlog2ρ_pos.ne']; ring]
    exact fun S hS1 hSn ↦ (hD_bias S hS1 hSn).trans hbias_le
  · refine (computableByReadOnceBP_blockThresholdOfThresholds n m m hBm τ_in τ_out).mono ?_
    have hm1_le : m + 1 ≤ n := by
      have : (m : ℝ) + 1 ≤ (n : ℝ) := by
        have : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
        linarith
      exact_mod_cast this
    nlinarith

/-- **Corollary 11 (literal `log(1 / ρ)` regime `ρ ∈ (0, 1 / 2]`)**: Specializing
`exists_smallBias_readOnceBP_separation` to `ρ ∈ (0, 1 / 2]` yields bias
`n^(-(c₁ * log n / log(1 / ρ)))`. -/
theorem exists_smallBias_readOnceBP_separation_of_le_half :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ ρ : ℝ, (hρ : ρ ∈ Set.Ioc (0 : ℝ) (1 / 2)) →
        ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          ∃ (D : PMF (Fin n → Bool)) (B m τ_in τ_out : ℕ) (hBm : B * m ≤ n),
            IsEpsBiased D ((n : ℝ) ^ (-(c₁ * Real.log n / Real.log (1 / ρ)))) ∧
            ComputableByReadOnceBP (n ^ 2)
              (fun x ↦ signVal (blockThresholdOfThresholds n B m hBm τ_in τ_out x)) ∧
            (prob (uniformPMF n)
                (fun x ↦ blockThresholdOfThresholds n B m hBm τ_in τ_out x = false) -
              prob (xorPMF D (noisePMF n ρ ⟨le_of_lt hρ.1, by linarith [hρ.2]⟩))
                (fun x ↦ blockThresholdOfThresholds n B m hBm τ_in τ_out x = false) ≥ 1 / 3) := by
  obtain ⟨c₁, hc₁, hmain⟩ := exists_smallBias_readOnceBP_separation
  refine ⟨c₁ / 2, by positivity, fun ρ hρ ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hmain ρ ⟨hρ.1, by linarith [hρ.2]⟩
  refine ⟨max N₀ 2, fun n hn ↦ ?_⟩
  obtain ⟨D, B, m, τ_in, τ_out, hBm, hbias, hbp, hsep⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
  refine ⟨D, B, m, τ_in, τ_out, hBm, ?_, hbp, hsep⟩
  have hρ_pos : 0 < ρ := hρ.1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hlog2_le : Real.log 2 ≤ Real.log (1 / ρ) :=
    Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hρ.1]; linarith [hρ.2])
  have hlog2ρ : Real.log (2 / ρ) ≤ 2 * Real.log (1 / ρ) := by
    rw [show (2 : ℝ) / ρ = 2 * (1 / ρ) by ring, Real.log_mul two_ne_zero (by positivity)]; linarith
  have hlog2ρ_pos : 0 < Real.log (2 / ρ) := by
    rw [show (2 : ℝ) / ρ = 2 * (1 / ρ) by ring, Real.log_mul two_ne_zero (by positivity)]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hexp_le : -(c₁ * Real.log (n : ℝ) / Real.log (2 / ρ)) ≤
      -(c₁ / 2 * Real.log (n : ℝ) / Real.log (1 / ρ)) := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤
      c₁ * Real.log (n : ℝ)) hlog2ρ_pos hlog2ρ
    linarith [show c₁ / 2 * Real.log (n : ℝ) / Real.log (1 / ρ) =
      c₁ * Real.log (n : ℝ) / (2 * Real.log (1 / ρ)) by ring]
  exact fun S hS1 hSn ↦
    (hbias S hS1 hSn).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le)

private lemma two_mul_add_two_le_two_pow {m : ℕ} (hm : 5 ≤ m) : 2 * m + 2 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ r ih =>
    by_cases hr : 5 ≤ r
    · have := ih hr; rw [pow_succ]; omega
    · obtain rfl : r = 4 := by omega
      norm_num

/-- **Corollary 12 (sharp repaired statement matching the polylog-block proof)**: For every
`ρ ∈ (0, 1]`, there exist `c_ρ > 0` and `N₀` such that for all `n ≥ N₀`, there is a
`(log n)^(-(c_ρ log log n))`-biased distribution `D` and an unbounded-fan-in `AC⁰` circuit of
depth `≤ 6` and size `≤ 16 * n` distinguishing `uniformPMF n` from `D · N_ρ` by at least `1 / 3`. -/
theorem exists_smallBias_ac0_separation :
    ∀ ρ : ℝ, (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) →
      ∃ (c_ρ : ℝ) (N₀ : ℕ), 0 < c_ρ ∧ ∀ n : ℕ, N₀ ≤ n →
        ∃ (D : PMF (Fin n → Bool))
          (cir : Circuit Unbounded.signature n 1),
          IsEpsBiased D ((Real.log n) ^ (-(c_ρ * Real.log (Real.log n)))) ∧
          cir.depth ≤ 6 ∧
          cir.size ≤ 16 * n ∧
          prob (uniformPMF n)
              (fun x ↦ cir.eval Unbounded.interpretation x 0 = false) -
            prob (xorPMF D (noisePMF n ρ ⟨le_of_lt hρ.1, hρ.2⟩))
              (fun x ↦ cir.eval Unbounded.interpretation x 0 = false) ≥ 1 / 3 := by
  obtain ⟨c₁', c₂', hc₁', hc₂', hthm9⟩ := exists_smallBias_threshold_separation
  set c₂ : ℝ := min c₂' (1 / 2)
  have hc₂_pos : 0 < c₂ := lt_min hc₂' (by norm_num)
  have hc₂_le : c₂ ≤ 1 / 2 := min_le_right _ _
  have hc₂_le' : c₂ ≤ c₂' := min_le_left _ _
  intro ρ hρ
  set Lρ : ℝ := Real.log (1 / (c₂ * ρ))
  have hc2ρ_pos : 0 < c₂ * ρ := mul_pos hc₂_pos hρ.1
  have hLρ_pos : 0 < Lρ := Real.log_pos (by rw [one_lt_div hc2ρ_pos]; nlinarith [hρ.1, hρ.2])
  set c_ρ : ℝ := 1 / (32 * Lρ)
  set Y_req : ℝ := max (Real.exp (16 * Lρ)) (max (1296 : ℝ) ((12 * max c₁' 1 / Lρ) ^ 4))
  refine ⟨c_ρ, max 1024 (Nat.ceil (Real.exp Y_req) + 1), by positivity, fun n hn ↦ ?_⟩
  have hn1024 : 1024 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_ge_Y : Y_req ≤ Real.log (n : ℝ) := by
    have hn_exp : Real.exp Y_req ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans
        (by exact_mod_cast (le_trans (le_trans (Nat.le_succ _) (le_max_right _ _)) hn))
    rw [← Real.log_exp Y_req]; exact Real.log_le_log (Real.exp_pos _) hn_exp
  have hlogn_ge1296 : (1296 : ℝ) ≤ Real.log (n : ℝ) :=
    (le_max_of_le_right (le_max_left _ _)).trans hlogn_ge_Y
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hllogn_ge : 16 * Lρ ≤ Real.log (Real.log (n : ℝ)) := by
    rw [← Real.log_exp (16 * Lρ)]; exact Real.log_le_log (Real.exp_pos _)
      ((le_max_left _ _).trans hlogn_ge_Y)
  have hlogn14_ge : 12 * max c₁' 1 / Lρ ≤ (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by
    have hr := Real.rpow_le_rpow (by positivity)
      ((le_max_of_le_right (le_max_right _ _)).trans hlogn_ge_Y) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
  have hlogn14_sq :
      (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) =
        Real.sqrt (Real.log (n : ℝ)) := by
          rw [← Real.rpow_add hlogn_pos, Real.sqrt_eq_rpow]; norm_num
  have hsqrt_logn_ge36 : (36 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) hlogn_pos.le]; norm_num; linarith
  have hsqrt_logn_ge : 12 * max c₁' 1 / Lρ ≤ Real.sqrt (Real.log (n : ℝ)) := by
    have hge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by
      have hr := Real.rpow_le_rpow (by norm_num) (show (1 : ℝ) ≤ Real.log (n : ℝ) by linarith)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [Real.one_rpow] at hr
    calc 12 * max c₁' 1 / Lρ ≤ (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := hlogn14_ge
      _ ≤ (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hlogn_pos.le _) hge1
      _ = Real.sqrt (Real.log (n : ℝ)) := hlogn14_sq
  set m : ℕ := Nat.log 2 n / 2
  have hlog2n_ge10 : 10 ≤ Nat.log 2 n := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; omega
  have hm5 : 5 ≤ m := by dsimp only [m]; omega
  have h2_2m_le : 2 ^ (2 * m) ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) (by dsimp only [m]; omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hm_le_2m : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hBm : m * m ≤ n := by
    calc m * m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hm_le_2m hm_le_2m
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
      _ ≤ n := h2_2m_le
  have hm_ge_logn : Real.log (n : ℝ) / 3 ≤ (m : ℝ) := by
    have hn_lt : n < 2 ^ (2 * m + 2) :=
      (Nat.lt_pow_succ_log_self (by norm_num) n).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by dsimp only [m]; omega))
    have hlog_lt :=
      Real.log_lt_log hn_pos (by exact_mod_cast hn_lt : (n : ℝ) < (2 : ℝ) ^ (2 * m + 2))
    rw [Real.log_pow] at hlog_lt
    have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    push_cast at hlog_lt; nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hllogn_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  set k : ℕ := Nat.floor (Real.log (Real.log (n : ℝ)) / (8 * Lρ))
  have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hlt : Real.log (Real.log (n : ℝ)) / (8 * Lρ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [h0, Nat.cast_zero, zero_add, div_lt_iff₀ (by positivity)] at hlt; linarith
  have hk_le : (k : ℝ) ≤ Real.log (Real.log (n : ℝ)) / (8 * Lρ) := Nat.floor_le (by positivity)
  have hk_ge : Real.log (Real.log (n : ℝ)) / (16 * Lρ) ≤ (k : ℝ) := by
    have hlt : Real.log (Real.log (n : ℝ)) / (8 * Lρ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) / (16 * Lρ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : Real.log (Real.log (n : ℝ)) / (8 * Lρ) =
        2 * (Real.log (Real.log (n : ℝ)) / (16 * Lρ)) := by
      field_simp [hLρ_pos.ne']; ring
    linarith
  have h16k_le_m : 16 * k ≤ m := by
    have hR : 16 * (k : ℝ) ≤ (m : ℝ) := by
      calc 16 * (k : ℝ) ≤ 2 * Real.log (Real.log (n : ℝ)) / Lρ := by
            have := mul_le_mul_of_nonneg_left hk_le (by norm_num : (0 : ℝ) ≤ 16)
            linarith [show 16 * (Real.log (Real.log (n : ℝ)) / (8 * Lρ)) =
              2 * Real.log (Real.log (n : ℝ)) / Lρ by field_simp [hLρ_pos.ne']; ring]
        _ ≤ (4 / Lρ) * Real.sqrt (Real.log (n : ℝ)) := by
            have := log_le_two_sqrt hlogn_pos
            rw [show (4 / Lρ) * Real.sqrt (Real.log (n : ℝ)) = 4 * Real.sqrt (Real.log (n : ℝ)) / Lρ
              by ring, div_le_div_iff_of_pos_right hLρ_pos]; linarith
        _ ≤ ((1 / 3 : ℝ) * Real.sqrt (Real.log (n : ℝ))) * Real.sqrt (Real.log (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            have hmax : (1 : ℝ) ≤ max c₁' 1 := le_max_right _ _
            have h4 : 4 / Lρ ≤ (1 / 3 : ℝ) * (12 * max c₁' 1 / Lρ) := by
              rw [show (1 / 3 : ℝ) * (12 * max c₁' 1 / Lρ) = 4 * max c₁' 1 / Lρ by ring]
              exact div_le_div_of_nonneg_right (by linarith) hLρ_pos.le
            linarith
        _ = Real.log (n : ℝ) / 3 := by rw [mul_assoc, Real.mul_self_sqrt hlogn_pos.le]; ring
        _ ≤ (m : ℝ) := hm_ge_logn
    exact_mod_cast hR
  obtain ⟨D₀, _, _, hD₀_bias, hD₀_sep⟩ := hthm9 m k hk_ge1 h16k_le_m
  have hδ_lb : (Real.log (n : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ (c₂ * ρ) ^ (2 * k) := by
    rw [Real.rpow_def_of_pos hlogn_pos, ← Real.exp_log (pow_pos hc2ρ_pos (2 * k)), Real.log_pow]
    apply Real.exp_le_exp.mpr
    rw [show Real.log (c₂ * ρ) = -Lρ by dsimp only [Lρ]; rw [one_div, Real.log_inv, neg_neg]]
    push_cast
    have := mul_le_mul_of_nonneg_right hk_le hLρ_pos.le
    linarith [show Real.log (Real.log (n : ℝ)) / (8 * Lρ) * Lρ =
      Real.log (Real.log (n : ℝ)) / 8 by field_simp [hLρ_pos.ne']]
  have hcheb : (m : ℝ) * ((c₂ * ρ) ^ (2 * k)) ^ 2 ≥ 12 := by
    have hδ2 : (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ ((c₂ * ρ) ^ (2 * k)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hlogn_pos.le _) hδ_lb 2
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hlogn_pos.le, Nat.cast_ofNat,
        show -(1 / 4 : ℝ) * 2 = -(1 / 2 : ℝ) by norm_num] at hsq
    have hm_δ2 : Real.sqrt (Real.log (n : ℝ)) / 3 ≤ (m : ℝ) * ((c₂ * ρ) ^ (2 * k)) ^ 2 := by
      calc Real.sqrt (Real.log (n : ℝ)) / 3
          = (Real.log (n : ℝ) / 3) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, div_mul_eq_mul_div]
              conv_rhs => arg 1; arg 1; rw [← Real.rpow_one (Real.log (n : ℝ))]
              rw [← Real.rpow_add hlogn_pos]; norm_num
        _ ≤ (m : ℝ) * ((c₂ * ρ) ^ (2 * k)) ^ 2 :=
            mul_le_mul hm_ge_logn hδ2 (Real.rpow_nonneg hlogn_pos.le _) (Nat.cast_nonneg _)
    linarith
  obtain ⟨τ_in, τ_out, hD_bias, hsep⟩ := block_threshold_chebyshev_of_thm9 hBm hc₂_pos hc₂_le' hρ
    hD₀_bias (hD₀_sep ρ ⟨le_of_lt hρ.1, hρ.2⟩) hc₁'.le hcheb
  obtain ⟨cir, hcir_comp, hcir_depth, hcir_size⟩ :=
    exists_ac0_circuit_blockThresholdOfThresholds n m m hBm τ_in τ_out
  refine ⟨blockProductPMF n m m hBm D₀, cir, ?_, hcir_depth, ?_, ?_⟩
  · have hbase : c₁' * (k : ℝ) / (m : ℝ) ≤ (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge_logn
      rw [div_le_iff₀ hm_pos]
      have hmul_m : Real.sqrt (Real.log (n : ℝ)) / 3 ≤
        (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)) * (m : ℝ) := by
        calc Real.sqrt (Real.log (n : ℝ)) / 3
            = (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ) / 3) := by
                rw [Real.sqrt_eq_rpow, mul_div_assoc']
                conv_rhs => arg 1; arg 2; rw [← Real.rpow_one (Real.log (n : ℝ))]
                rw [← Real.rpow_add hlogn_pos]; norm_num
          _ ≤ (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)) * (m : ℝ) :=
                mul_le_mul_of_nonneg_left hm_ge_logn (Real.rpow_nonneg hlogn_pos.le _)
      have hll4 : Real.log (Real.log (n : ℝ)) ≤ 4 * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by
        have h1 := log_le_two_sqrt (Real.rpow_pos_of_pos hlogn_pos (1 / 2 : ℝ))
        rw [Real.log_rpow hlogn_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul hlogn_pos.le] at h1
        norm_num at h1; linarith
      have hc1k : c₁' * (k : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) / 3 := by
        calc c₁' * (k : ℝ) ≤ max c₁' 1 * (Real.log (Real.log (n : ℝ)) / (8 * Lρ)) :=
              mul_le_mul (le_max_left _ _) hk_le (Nat.cast_nonneg _) (by positivity)
          _ ≤ max c₁' 1 * (4 * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) / (8 * Lρ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hll4 (by positivity))
                (by positivity)
          _ = (max c₁' 1 / (2 * Lρ)) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by ring
          _ ≤ ((1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)
            := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlogn_pos.le _)
              linarith [show max c₁' 1 / (2 * Lρ) = (1 / 2 : ℝ) * (max c₁' 1 / Lρ) by ring,
                show (1 / 3 : ℝ) * (12 * max c₁' 1 / Lρ) = 4 * (max c₁' 1 / Lρ) by ring]
          _ = Real.sqrt (Real.log (n : ℝ)) / 3 := by rw [mul_assoc, hlogn14_sq]; ring
      linarith
    have hbias_le : (c₁' * (k : ℝ) / (m : ℝ)) ^ k ≤
        (Real.log (n : ℝ)) ^ (-(c_ρ * Real.log (Real.log (n : ℝ)))) := by
      have h1 : (c₁' * (k : ℝ) / (m : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (-((k : ℝ) / 2)) := by
        calc (c₁' * (k : ℝ) / (m : ℝ)) ^ k ≤ ((Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) ^ k :=
              pow_le_pow_left₀ (by positivity) hbase k
          _ = (Real.log (n : ℝ)) ^ (-((k : ℝ) / 2)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlogn_pos.le]; congr 1; ring
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
      linarith [show c_ρ * Real.log (Real.log (n : ℝ)) = Real.log (Real.log (n : ℝ)) / (16 * Lρ) / 2
        by dsimp only [c_ρ]; field_simp [hLρ_pos.ne']; ring]
    exact fun S hS1 hSn ↦ (hD_bias S hS1 hSn).trans hbias_le
  · have hprod : m * (2 ^ m + m) + 2 ^ m + m ≤ 2 ^ (2 * m) := by
      calc m * (2 ^ m + m) + 2 ^ m + m ≤ (2 * m + 2) * 2 ^ m := by nlinarith [hm_le_2m]
        _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ (two_mul_add_two_le_two_pow hm5)
        _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
    calc cir.size ≤ 3 * (m * (2 ^ m + m) + 2 ^ m + m) := hcir_size
      _ ≤ 3 * 2 ^ (2 * m) := Nat.mul_le_mul_left 3 hprod
      _ ≤ 3 * n := Nat.mul_le_mul_left 3 h2_2m_le
      _ ≤ 16 * n := by omega
  · have heval : ∀ x : Fin n → Bool,
        cir.eval Unbounded.interpretation x 0 =
          blockThresholdOfThresholds n m m hBm τ_in τ_out x := fun x ↦ by
      simpa [single_apply] using congrFun (hcir_comp x) 0
    simp_rw [heval]; exact hsep

end Papers.lipics_ccc_2024_18
