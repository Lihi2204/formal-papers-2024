module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Flin, Parth Mittal, "$(\Delta + 1)$
   Vertex Coloring in $O(n)$ Communication", arXiv:2404.19081, https://arxiv.org/abs/2404.19081.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19081.Defs
public import CslibFrontier.Foundations.Data.Nat.IterLog
public import Mathlib.Data.Set.Card
import Papers.arxiv_2404_19081.Prelims
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.Distributions.Uniform.Finite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Iterated-Logarithm Batching & Hypergeometric Concentration (Section 4.4)

This module provides the combinatorial and probabilistic batching machinery for Theorem 4.7
(`main.tex:1319-1375`) of Flin and Mittal (2024):

* Iterated-logarithm bounds (`iterLog_ge_four`, `iterLog_top_le_fifteen`,
  `sum_inv_iterLog_sq_le`, `log_sixteen_mul_iterLog_prev_sq_le`).
* Exact conditional hypergeometric distribution of a permutation batch $V_i(\pi)$ given the
  preceding suffix $V_{< i}(\pi)$ (`card_perm_filter_suffix_band`, `perm_band_inter_tail_le`),
  bridged via `Finset.map_card_inter_uniformOn_powersetCard` (`TauCeti`) and
  `hypergeometric_lower_tail`.
* Property $\mathcal{P}$ (`goodPerm`), the deterministic $O(n \log^* \Delta)$ slack-cost bound
  under $\mathcal{P}$ (`slackLogSqSum_le_of_goodPerm`), and the union-bound tail estimate
  `prob_not_goodPerm_le`.
-/

public section

namespace Papers.arxiv_2404_19081

open Finset MeasureTheory ProbabilityTheory

/-! ### Elementary Logarithm and Iterated-Logarithm Bounds -/

private theorem four_mul_le_two_pow {m : ℕ} (hm : 4 ≤ m) : 4 * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [pow_succ']
      omega

/-- Every iterated logarithm `Nat.iterLog i Δ` for `i ≤ floorLogStar Δ - 2` is at least `4`. -/
theorem iterLog_ge_four {Δ i : ℕ} (h3 : 3 ≤ Nat.floorLogStar Δ)
    (hir : i ≤ Nat.floorLogStar Δ - 2) :
    4 ≤ Nat.iterLog i Δ := by
  have hlt : i + 1 < Nat.floorLogStar Δ := by omega
  have hgt1 : 1 < Nat.iterLog (i + 1) Δ := Nat.lt_floorLogStar_iff.mp hlt
  rw [Nat.iterLog_succ] at hgt1
  have hne : Nat.iterLog i Δ ≠ 0 := by
    intro h0
    rw [h0, Nat.log_zero_right] at hgt1
    omega
  have hpow : 2 ^ Nat.log 2 (Nat.iterLog i Δ) ≤ Nat.iterLog i Δ :=
    Nat.pow_log_le_self 2 hne
  have h2le : 2 ^ 2 ≤ 2 ^ Nat.log 2 (Nat.iterLog i Δ) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The top layer iterated logarithm `Nat.iterLog (floorLogStar Δ - 2) Δ` is at most `15`. -/
theorem iterLog_top_le_fifteen {Δ : ℕ} (h3 : 3 ≤ Nat.floorLogStar Δ) :
    Nat.iterLog (Nat.floorLogStar Δ - 2) Δ ≤ 15 := by
  have h1 : Nat.iterLog (Nat.floorLogStar Δ) Δ ≤ 1 := Nat.iterLog_floorLogStar_le_one Δ
  have heq : 2 + (Nat.floorLogStar Δ - 2) = Nat.floorLogStar Δ := by omega
  rw [← heq, Nat.iterLog_add] at h1
  have hlt : Nat.iterLog (Nat.floorLogStar Δ - 2) Δ < Nat.twoTower 3 :=
    Nat.iterLog_le_one_iff_lt_twoTower.mp h1
  have ht3 : Nat.twoTower 3 = 16 := by decide
  omega

private theorem iterLog_ge_four_pow {Δ i : ℕ} (h3 : 3 ≤ Nat.floorLogStar Δ)
    (hi1 : 1 ≤ i) (hir : i ≤ Nat.floorLogStar Δ - 2) :
    4 ^ (Nat.floorLogStar Δ - 2 - i + 1) ≤ Nat.iterLog i Δ := by
  set r := Nat.floorLogStar Δ - 2
  have haux : ∀ d : ℕ, d ≤ r - 1 → 4 ^ (d + 1) ≤ Nat.iterLog (r - d) Δ := by
    intro d
    induction d with
    | zero =>
        intro _
        simpa using iterLog_ge_four h3 (le_refl r)
    | succ d ih =>
        intro hd
        have hprev : 4 ^ (d + 1) ≤ Nat.iterLog (r - d) Δ := ih (by omega)
        have hge4 : 4 ≤ Nat.iterLog (r - d) Δ := iterLog_ge_four h3 (by omega)
        have hstep : r - (d + 1) + 1 = r - d := by omega
        have hlog : Nat.iterLog (r - d) Δ = Nat.log 2 (Nat.iterLog (r - (d + 1)) Δ) := by
          rw [← hstep, Nat.iterLog_succ]
        have hne : Nat.iterLog (r - (d + 1)) Δ ≠ 0 := by
          have := iterLog_ge_four h3 (i := r - (d + 1)) (by omega)
          omega
        have hpow : 2 ^ Nat.iterLog (r - d) Δ ≤ Nat.iterLog (r - (d + 1)) Δ := by
          rw [hlog]
          exact Nat.pow_log_le_self 2 hne
        have h4m : 4 * Nat.iterLog (r - d) Δ ≤ 2 ^ Nat.iterLog (r - d) Δ :=
          four_mul_le_two_pow hge4
        calc 4 ^ (d + 1 + 1) = 4 * 4 ^ (d + 1) := by rw [pow_succ']
          _ ≤ 4 * Nat.iterLog (r - d) Δ := Nat.mul_le_mul_left 4 hprev
          _ ≤ 2 ^ Nat.iterLog (r - d) Δ := h4m
          _ ≤ Nat.iterLog (r - (d + 1)) Δ := hpow
  have hsub : r - (r - i) = i := by omega
  have := haux (r - i) (by omega)
  rwa [hsub] at this

private theorem sum_inv_iterLog_sq_le {Δ : ℕ} (h3 : 3 ≤ Nat.floorLogStar Δ) :
    ∑ i ∈ Finset.Icc 1 (Nat.floorLogStar Δ - 2),
      (1 : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2 ≤ 1 / 12 := by
  set r := Nat.floorLogStar Δ - 2
  have hterm (i : ℕ) (hi : i ∈ Finset.Icc 1 r) :
      (1 : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2 ≤ (1 / 16 : ℝ) ^ (r - i + 1) := by
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hir : i ≤ r := (mem_Icc.mp hi).2
    have hge : ((4 ^ (r - i + 1) : ℕ) : ℝ) ≤ (Nat.iterLog i Δ : ℝ) := by
      exact_mod_cast iterLog_ge_four_pow h3 hi1 hir
    have hpos : (0 : ℝ) < (4 ^ (r - i + 1) : ℕ) := by positivity
    have hsq : ((4 ^ (r - i + 1) : ℕ) : ℝ) ^ 2 ≤ (Nat.iterLog i Δ : ℝ) ^ 2 :=
      pow_le_pow_left₀ hpos.le hge 2
    calc (1 : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2
        ≤ (1 : ℝ) / (((4 ^ (r - i + 1) : ℕ) : ℝ) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) hsq
      _ = (1 / 16 : ℝ) ^ (r - i + 1) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm, pow_mul]
          have h42 : (4 : ℝ) ^ 2 = 16 := by norm_num
          rw [h42, one_div, one_div, inv_pow]
  calc ∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2
      ≤ ∑ i ∈ Finset.Icc 1 r, (1 / 16 : ℝ) ^ (r - i + 1) := sum_le_sum hterm
    _ = ∑ j ∈ range r, (1 / 16 : ℝ) * (1 / 16 : ℝ) ^ j := by
        refine sum_bij (fun i _ => r - i)
          (fun i hi => mem_range.mpr (by have := mem_Icc.mp hi; omega))
          (fun i₁ hi₁ i₂ hi₂ heq => by
            have := mem_Icc.mp hi₁; have := mem_Icc.mp hi₂; omega)
          (fun j hj => ⟨r - j, mem_Icc.mpr (by have := mem_range.mp hj; omega),
            by have := mem_range.mp hj; omega⟩)
          (fun i _ => by rw [pow_succ'])
    _ = (1 / 16 : ℝ) * ∑ j ∈ range r, (1 / 16 : ℝ) ^ j := (mul_sum _ _ _).symm
    _ = (1 / 16 : ℝ) * (((1 / 16 : ℝ) ^ r - 1) / ((1 / 16 : ℝ) - 1)) := by
        rw [geom_sum_eq (by norm_num)]
    _ ≤ 1 / 12 := by
        have hpow_nn : 0 ≤ (1 / 16 : ℝ) ^ r := by positivity
        have hden : (1 / 16 : ℝ) - 1 = -(15 / 16) := by norm_num
        rw [hden]
        linarith

private theorem log_sixteen_mul_iterLog_prev_sq_le {Δ i : ℕ}
    (h3 : 3 ≤ Nat.floorLogStar Δ) (hi2 : 2 ≤ i) (hir : i ≤ Nat.floorLogStar Δ - 2) :
    Real.log (16 * ((Nat.iterLog (i - 1) Δ : ℕ) : ℝ) ^ 2) ≤
      4 * (Nat.iterLog i Δ : ℝ) := by
  have hge4 : 4 ≤ Nat.iterLog i Δ := iterLog_ge_four h3 hir
  have hprev_pos : 0 < Nat.iterLog (i - 1) Δ := by
    have := iterLog_ge_four h3 (i := i - 1) (by omega)
    omega
  have hstep : i - 1 + 1 = i := by omega
  have hlt_pow : Nat.iterLog (i - 1) Δ < 2 ^ (Nat.iterLog i Δ + 1) := by
    have := Nat.lt_pow_succ_log_self one_lt_two (Nat.iterLog (i - 1) Δ)
    rwa [← Nat.iterLog_succ, hstep] at this
  have hltR : ((Nat.iterLog (i - 1) Δ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.iterLog i Δ + 1) := by
    exact_mod_cast hlt_pow.le
  have hprod : 16 * ((Nat.iterLog (i - 1) Δ : ℕ) : ℝ) ^ 2 ≤
      (2 : ℝ) ^ (2 * Nat.iterLog i Δ + 6) := by
    calc 16 * ((Nat.iterLog (i - 1) Δ : ℕ) : ℝ) ^ 2
        ≤ 16 * ((2 : ℝ) ^ (Nat.iterLog i Δ + 1)) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ (2 * Nat.iterLog i Δ + 6) := by
          rw [← pow_mul]
          have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          rw [this, ← pow_add]
          congr 1
          omega
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  calc Real.log (16 * ((Nat.iterLog (i - 1) Δ : ℕ) : ℝ) ^ 2)
      ≤ Real.log ((2 : ℝ) ^ (2 * Nat.iterLog i Δ + 6)) :=
        Real.log_le_log (by positivity) hprod
    _ = ((2 * Nat.iterLog i Δ + 6 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ ((2 * Nat.iterLog i Δ + 6 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg _)
    _ ≤ 4 * (Nat.iterLog i Δ : ℝ) := by
        have h4R : (4 : ℝ) ≤ Nat.iterLog i Δ := by exact_mod_cast hge4
        push_cast
        linarith

/-- Binary floor logarithm satisfies `Nat.log 2 n ≤ 2 * Real.log n` for `n ≥ 1`. -/
theorem nat_log_two_le_two_mul_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ Nat.log 2 n : ℕ)) hpow
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

/-! ### Exact Conditional Hypergeometric Distribution of Permutation Batches -/

/-- The last `s` vertices under permutation `π : Equiv.Perm (Fin n)`. -/
def permSuffix (n s : ℕ) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun v : Fin n => n - s ≤ (π v).1

/-- The band of vertices ranked in `[n - s₂, n - s₁)` under `π : Equiv.Perm (Fin n)`. -/
def permBand (n s₁ s₂ : ℕ) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun v : Fin n => n - s₂ ≤ (π v).1 ∧ (π v).1 < n - s₁

private theorem card_fin_filter_ge (n s : ℕ) (hs : s ≤ n) :
    (univ.filter fun k : Fin n => n - s ≤ k.1).card = s := by
  have hbij : (univ.filter fun k : Fin n => n - s ≤ k.1).card = (Finset.Ico (n - s) n).card := by
    refine card_bij (fun k _ => k.1)
      (fun k hk => mem_Ico.mpr ⟨(mem_filter.mp hk).2, k.2⟩)
      (fun k₁ _ k₂ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, (mem_Ico.mp hj).2⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hj).1⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]
  omega

private theorem card_fin_filter_Ico (n s₁ s₂ : ℕ) (h12 : s₁ ≤ s₂) (h2n : s₂ ≤ n) :
    (univ.filter fun k : Fin n => n - s₂ ≤ k.1 ∧ k.1 < n - s₁).card = s₂ - s₁ := by
  have hbij : (univ.filter fun k : Fin n => n - s₂ ≤ k.1 ∧ k.1 < n - s₁).card =
      (Finset.Ico (n - s₂) (n - s₁)).card := by
    refine card_bij (fun k _ => k.1)
      (fun k hk => mem_Ico.mpr (mem_filter.mp hk).2)
      (fun k₁ _ k₂ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, lt_of_lt_of_le (mem_Ico.mp hj).2 (Nat.sub_le n s₁)⟩,
        mem_filter.mpr ⟨mem_univ _, mem_Ico.mp hj⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]
  omega

private theorem card_fin_filter_lt (n s : ℕ) :
    (univ.filter fun k : Fin n => k.1 < n - s).card = n - s := by
  have hbij : (univ.filter fun k : Fin n => k.1 < n - s).card = (range (n - s)).card := by
    refine card_bij (fun k _ => k.1)
      (fun k hk => mem_range.mpr (mem_filter.mp hk).2)
      (fun k₁ _ k₂ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, lt_of_lt_of_le (mem_range.mp hj) (Nat.sub_le n s)⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hj⟩, rfl⟩)
  rw [hbij, card_range]

private theorem card_permSuffix {n s : ℕ} (hs : s ≤ n) (π : Equiv.Perm (Fin n)) :
    (permSuffix n s π).card = s := by
  conv_rhs => rw [← card_fin_filter_ge n s hs]
  refine card_bij (fun v _ => π v)
    (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)
    (fun v₁ _ v₂ _ h => π.injective h)
    (fun k hk => ⟨π.symm k, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hk).2⟩,
      by simp⟩)

private theorem card_permBand {n s₁ s₂ : ℕ} (h12 : s₁ ≤ s₂) (h2n : s₂ ≤ n)
    (π : Equiv.Perm (Fin n)) :
    (permBand n s₁ s₂ π).card = s₂ - s₁ := by
  conv_rhs => rw [← card_fin_filter_Ico n s₁ s₂ h12 h2n]
  refine card_bij (fun v _ => π v)
    (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)
    (fun v₁ _ v₂ _ h => π.injective h)
    (fun k hk => ⟨π.symm k, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hk).2⟩,
      by simp⟩)

private theorem permSuffix_eq_union_band {n s₁ s₂ : ℕ} (h12 : s₁ ≤ s₂)
    (π : Equiv.Perm (Fin n)) :
    permSuffix n s₂ π = permSuffix n s₁ π ∪ permBand n s₁ s₂ π := by
  ext v
  simp only [permSuffix, permBand, mem_union, mem_filter, mem_univ, true_and]
  omega

private theorem card_equiv_of_card_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (h : Fintype.card α = Fintype.card β) :
    Fintype.card (α ≃ β) = (Fintype.card α).factorial := by
  let e₀ : α ≃ β := Fintype.equivOfCardEq h
  rw [← Fintype.card_perm]
  exact Fintype.card_congr
    { toFun := fun e => e.trans e₀.symm
      invFun := fun p => p.trans e₀
      left_inv := fun e => by ext x; simp
      right_inv := fun p => by ext x; simp }

/-- Exact fiber count: for any fixed `s`-subset `U₀` and disjoint `m`-subset `W₀`, the number of
permutations `π : Equiv.Perm (Fin n)` with `permSuffix n s π = U₀` and
`permBand n s (s + m) π = W₀` is `s! * m! * (n - (s + m))!`, independent of `U₀` and `W₀`. -/
private theorem card_perm_filter_suffix_band {n s m : ℕ} (hsm : s + m ≤ n)
    {U₀ W₀ : Finset (Fin n)} (hU : U₀.card = s) (hW_sub : W₀ ⊆ univ \ U₀) (hW : W₀.card = m) :
    (univ.filter fun π : Equiv.Perm (Fin n) =>
      permSuffix n s π = U₀ ∧ permBand n s (s + m) π = W₀).card =
      s.factorial * m.factorial * (n - (s + m)).factorial := by
  classical
  let R₀ : Finset (Fin n) := (univ \ U₀) \ W₀
  let IU : Finset (Fin n) := univ.filter fun k : Fin n => n - s ≤ k.1
  let IW : Finset (Fin n) := univ.filter fun k : Fin n => n - (s + m) ≤ k.1 ∧ k.1 < n - s
  let IR : Finset (Fin n) := univ.filter fun k : Fin n => k.1 < n - (s + m)
  have hdisj_UW : Disjoint U₀ W₀ :=
    disjoint_left.mpr fun v hvU hvW => (mem_sdiff.mp (hW_sub hvW)).2 hvU
  have hIU_card : IU.card = s := card_fin_filter_ge n s (by omega)
  have hIW_card : IW.card = m := by
    have h1 := card_fin_filter_Ico n s (s + m) (by omega) hsm
    rw [Nat.add_sub_cancel_left] at h1
    exact h1
  have hIR_card : IR.card = n - (s + m) := card_fin_filter_lt n (s + m)
  have hR₀_card : R₀.card = n - (s + m) := by
    have h1 : (univ \ U₀).card = n - s := by
      rw [card_sdiff_of_subset (subset_univ U₀), card_univ, Fintype.card_fin, hU]
    rw [card_sdiff_of_subset hW_sub, h1, hW]
    omega
  let P := {π : Equiv.Perm (Fin n) // permSuffix n s π = U₀ ∧ permBand n s (s + m) π = W₀}
  let Q := ({v : Fin n // v ∈ U₀} ≃ {k : Fin n // k ∈ IU}) ×
    ({v : Fin n // v ∈ W₀} ≃ {k : Fin n // k ∈ IW}) ×
    ({v : Fin n // v ∈ R₀} ≃ {k : Fin n // k ∈ IR})
  have hmemU (π : Equiv.Perm (Fin n)) (h : permSuffix n s π = U₀) (v : Fin n) :
      v ∈ U₀ ↔ π v ∈ IU := by
    rw [← h]; simp [permSuffix, IU]
  have hmemW (π : Equiv.Perm (Fin n)) (h : permBand n s (s + m) π = W₀) (v : Fin n) :
      v ∈ W₀ ↔ π v ∈ IW := by
    rw [← h]; simp [permBand, IW]
  have hmemR (π : Equiv.Perm (Fin n)) (h1 : permSuffix n s π = U₀)
      (h2 : permBand n s (s + m) π = W₀) (v : Fin n) :
      v ∈ R₀ ↔ π v ∈ IR := by
    have hU' := hmemU π h1 v
    have hW' := hmemW π h2 v
    simp only [R₀, mem_sdiff, mem_univ, true_and, IR, mem_filter]
    rw [hU', hW']
    simp only [IU, IW, mem_filter, mem_univ, true_and]
    omega
  let toQ : P → Q := fun ⟨π, h1, h2⟩ =>
    ( { toFun := fun ⟨v, hv⟩ => ⟨π v, (hmemU π h1 v).mp hv⟩
        invFun := fun ⟨k, hk⟩ => ⟨π.symm k, (hmemU π h1 (π.symm k)).mpr (by simpa using hk)⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (π.symm_apply_apply v)
        right_inv := fun ⟨k, _⟩ => Subtype.ext (π.apply_symm_apply k) },
      { toFun := fun ⟨v, hv⟩ => ⟨π v, (hmemW π h2 v).mp hv⟩
        invFun := fun ⟨k, hk⟩ => ⟨π.symm k, (hmemW π h2 (π.symm k)).mpr (by simpa using hk)⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (π.symm_apply_apply v)
        right_inv := fun ⟨k, _⟩ => Subtype.ext (π.apply_symm_apply k) },
      { toFun := fun ⟨v, hv⟩ => ⟨π v, (hmemR π h1 h2 v).mp hv⟩
        invFun := fun ⟨k, hk⟩ => ⟨π.symm k, (hmemR π h1 h2 (π.symm k)).mpr (by simpa using hk)⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (π.symm_apply_apply v)
        right_inv := fun ⟨k, _⟩ => Subtype.ext (π.apply_symm_apply k) } )
  let fromQ : Q → P := fun ⟨eU, eW, eR⟩ =>
    let f : Fin n → Fin n := fun v =>
      if hvU : v ∈ U₀ then (eU ⟨v, hvU⟩).1
      else if hvW : v ∈ W₀ then (eW ⟨v, hvW⟩).1
      else (eR ⟨v, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvU⟩, hvW⟩⟩).1
    let g : Fin n → Fin n := fun k =>
      if hkU : k ∈ IU then (eU.symm ⟨k, hkU⟩).1
      else if hkW : k ∈ IW then (eW.symm ⟨k, hkW⟩).1
      else (eR.symm ⟨k, by
        simp only [IU, IW, IR, mem_filter, mem_univ, true_and] at hkU hkW ⊢; omega⟩).1
    have hfg : Function.LeftInverse g f := fun v => by
      by_cases hvU : v ∈ U₀
      · have hfv : f v = (eU ⟨v, hvU⟩).1 := by simp only [f, hvU, ↓reduceDIte]
        have hkU : f v ∈ IU := hfv ▸ (eU ⟨v, hvU⟩).2
        have hgv : g (f v) = (eU.symm ⟨f v, hkU⟩).1 := by simp only [g, hkU, ↓reduceDIte]
        rw [hgv]
        have heq : (⟨f v, hkU⟩ : {k : Fin n // k ∈ IU}) = eU ⟨v, hvU⟩ := Subtype.ext hfv
        rw [heq, eU.symm_apply_apply]
      · by_cases hvW : v ∈ W₀
        · have hfv : f v = (eW ⟨v, hvW⟩).1 := by simp only [f, hvU, hvW, ↓reduceDIte]
          have hkW : f v ∈ IW := hfv ▸ (eW ⟨v, hvW⟩).2
          have hkU : f v ∉ IU := by
            simp only [IU, IW, mem_filter, mem_univ, true_and] at hkW ⊢; omega
          have hgv : g (f v) = (eW.symm ⟨f v, hkW⟩).1 := by
            simp only [g, hkU, hkW, ↓reduceDIte]
          rw [hgv]
          have heq : (⟨f v, hkW⟩ : {k : Fin n // k ∈ IW}) = eW ⟨v, hvW⟩ := Subtype.ext hfv
          rw [heq, eW.symm_apply_apply]
        · have hvR : v ∈ R₀ := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvU⟩, hvW⟩
          have hfv : f v = (eR ⟨v, hvR⟩).1 := by simp only [f, hvU, hvW, ↓reduceDIte]
          have hkR : f v ∈ IR := hfv ▸ (eR ⟨v, hvR⟩).2
          have hkU : f v ∉ IU := by
            simp only [IU, IR, mem_filter, mem_univ, true_and] at hkR ⊢; omega
          have hkW : f v ∉ IW := by
            simp only [IW, IR, mem_filter, mem_univ, true_and] at hkR ⊢; omega
          have hgv : g (f v) = (eR.symm ⟨f v, hkR⟩).1 := by
            simp only [g, hkU, hkW, ↓reduceDIte]
          rw [hgv]
          have heq : (⟨f v, hkR⟩ : {k : Fin n // k ∈ IR}) = eR ⟨v, hvR⟩ := Subtype.ext hfv
          rw [heq, eR.symm_apply_apply]
    have hgf : Function.RightInverse g f := fun k => by
      by_cases hkU : k ∈ IU
      · have hgk : g k = (eU.symm ⟨k, hkU⟩).1 := by simp only [g, hkU, ↓reduceDIte]
        have hvU : g k ∈ U₀ := hgk ▸ (eU.symm ⟨k, hkU⟩).2
        have hfk : f (g k) = (eU ⟨g k, hvU⟩).1 := by simp only [f, hvU, ↓reduceDIte]
        rw [hfk]
        have heq : (⟨g k, hvU⟩ : {v : Fin n // v ∈ U₀}) = eU.symm ⟨k, hkU⟩ := Subtype.ext hgk
        rw [heq, eU.apply_symm_apply]
      · by_cases hkW : k ∈ IW
        · have hgk : g k = (eW.symm ⟨k, hkW⟩).1 := by simp only [g, hkU, hkW, ↓reduceDIte]
          have hvW : g k ∈ W₀ := hgk ▸ (eW.symm ⟨k, hkW⟩).2
          have hvU : g k ∉ U₀ := fun h => disjoint_left.mp hdisj_UW h hvW
          have hfk : f (g k) = (eW ⟨g k, hvW⟩).1 := by simp only [f, hvU, hvW, ↓reduceDIte]
          rw [hfk]
          have heq : (⟨g k, hvW⟩ : {v : Fin n // v ∈ W₀}) = eW.symm ⟨k, hkW⟩ := Subtype.ext hgk
          rw [heq, eW.apply_symm_apply]
        · have hkR : k ∈ IR := by
            simp only [IU, IW, IR, mem_filter, mem_univ, true_and] at hkU hkW ⊢; omega
          have hgk : g k = (eR.symm ⟨k, hkR⟩).1 := by simp only [g, hkU, hkW, ↓reduceDIte]
          have hvR : g k ∈ R₀ := hgk ▸ (eR.symm ⟨k, hkR⟩).2
          have hvU : g k ∉ U₀ := (mem_sdiff.mp (mem_sdiff.mp hvR).1).2
          have hvW : g k ∉ W₀ := (mem_sdiff.mp hvR).2
          have hfk : f (g k) = (eR ⟨g k, hvR⟩).1 := by simp only [f, hvU, hvW, ↓reduceDIte]
          rw [hfk]
          have heq : (⟨g k, hvR⟩ : {v : Fin n // v ∈ R₀}) = eR.symm ⟨k, hkR⟩ := Subtype.ext hgk
          rw [heq, eR.apply_symm_apply]
    let π : Equiv.Perm (Fin n) := ⟨f, g, hfg, hgf⟩
    ⟨π, by
      ext v
      simp only [permSuffix, mem_filter, mem_univ, true_and]
      change n - s ≤ (f v).1 ↔ v ∈ U₀
      by_cases hvU : v ∈ U₀
      · have hfv : f v = (eU ⟨v, hvU⟩).1 := by simp only [f, hvU, ↓reduceDIte]
        have h1 := (mem_filter.mp (eU ⟨v, hvU⟩).2).2
        rw [hfv]; exact ⟨fun _ => hvU, fun _ => h1⟩
      · by_cases hvW : v ∈ W₀
        · have hfv : f v = (eW ⟨v, hvW⟩).1 := by simp only [f, hvU, hvW, ↓reduceDIte]
          have h2 := (mem_filter.mp (eW ⟨v, hvW⟩).2).2
          rw [hfv]; exact ⟨fun h => absurd h (by omega), fun h => absurd h hvU⟩
        · have hvR : v ∈ R₀ := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvU⟩, hvW⟩
          have hfv : f v = (eR ⟨v, hvR⟩).1 := by simp only [f, hvU, hvW, ↓reduceDIte]
          have h3 := (mem_filter.mp (eR ⟨v, hvR⟩).2).2
          rw [hfv]; exact ⟨fun h => absurd h (by omega), fun h => absurd h hvU⟩,
      by
      ext v
      simp only [permBand, mem_filter, mem_univ, true_and]
      change (n - (s + m) ≤ (f v).1 ∧ (f v).1 < n - s) ↔ v ∈ W₀
      by_cases hvU : v ∈ U₀
      · have hfv : f v = (eU ⟨v, hvU⟩).1 := by simp only [f, hvU, ↓reduceDIte]
        have h1 := (mem_filter.mp (eU ⟨v, hvU⟩).2).2
        have hnotW : v ∉ W₀ := fun h => disjoint_left.mp hdisj_UW hvU h
        rw [hfv]; exact ⟨fun h => absurd h (by omega), fun h => absurd h hnotW⟩
      · by_cases hvW : v ∈ W₀
        · have hfv : f v = (eW ⟨v, hvW⟩).1 := by simp only [f, hvU, hvW, ↓reduceDIte]
          have h2 := (mem_filter.mp (eW ⟨v, hvW⟩).2).2
          rw [hfv]; exact ⟨fun _ => hvW, fun _ => h2⟩
        · have hvR : v ∈ R₀ := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvU⟩, hvW⟩
          have hfv : f v = (eR ⟨v, hvR⟩).1 := by simp only [f, hvU, hvW, ↓reduceDIte]
          have h3 := (mem_filter.mp (eR ⟨v, hvR⟩).2).2
          rw [hfv]; exact ⟨fun h => absurd h (by omega), fun h => absurd h hvW⟩⟩
  have hbij : Fintype.card P = Fintype.card Q := Fintype.card_congr
    { toFun := toQ
      invFun := fromQ
      left_inv := fun ⟨π, h1, h2⟩ => by
        apply Subtype.ext
        apply Equiv.ext
        intro v
        change (if hvU : v ∈ U₀ then π v else if hvW : v ∈ W₀ then π v else π v) = π v
        split_ifs <;> rfl
      right_inv := fun ⟨eU, eW, eR⟩ => by
        refine Prod.ext (Equiv.ext fun ⟨v, hv⟩ => Subtype.ext ?_)
          (Prod.ext (Equiv.ext fun ⟨v, hv⟩ => Subtype.ext ?_)
            (Equiv.ext fun ⟨v, hv⟩ => Subtype.ext ?_))
        · change (if hvU : v ∈ U₀ then (eU ⟨v, hvU⟩).1 else _) = (eU ⟨v, hv⟩).1
          simp [hv]
        · have hnotU : v ∉ U₀ := fun h => disjoint_left.mp hdisj_UW h hv
          change (if hvU : v ∈ U₀ then _ else if hvW : v ∈ W₀ then (eW ⟨v, hvW⟩).1 else _) =
            (eW ⟨v, hv⟩).1
          simp [hnotU, hv]
        · have hnotU : v ∉ U₀ := (mem_sdiff.mp (mem_sdiff.mp hv).1).2
          have hnotW : v ∉ W₀ := (mem_sdiff.mp hv).2
          change (if hvU : v ∈ U₀ then _ else if hvW : v ∈ W₀ then _ else
            (eR ⟨v, _⟩).1) = (eR ⟨v, hv⟩).1
          simp [hnotU, hnotW] }
  have hP_card : (univ.filter fun π : Equiv.Perm (Fin n) =>
      permSuffix n s π = U₀ ∧ permBand n s (s + m) π = W₀).card = Fintype.card P := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨π, hπ⟩ => ⟨π, (mem_filter.mp hπ).2⟩
        invFun := fun ⟨π, hπ⟩ => ⟨π, mem_filter.mpr ⟨mem_univ π, hπ⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hP_card, hbij]
  simp only [Q, Fintype.card_prod]
  rw [card_equiv_of_card_eq (by simp [hU, hIU_card]),
    card_equiv_of_card_eq (by simp [hW, hIW_card]),
    card_equiv_of_card_eq (by simp [hR₀_card, hIR_card])]
  simp [hU, hW, hR₀_card, mul_assoc]

private theorem powersetCard_inter_tail_aux {n : ℕ}
    (s A : Finset (Fin n)) (hA : A ⊆ s) (m : ℕ) (t : ℝ) :
    (((s.powersetCard m).filter fun W => ((W ∩ A).card : ℝ) ≤ t).card : ℝ) /
      ((s.powersetCard m).card : ℝ) =
      (TauCeti.Probability.hypergeometricMeasure s.card A.card m).real {k : ℕ | (k : ℝ) ≤ t} := by
  have hmap := Finset.map_card_inter_uniformOn_powersetCard s A m
  have hmeas : MeasurableSet ({k : ℕ | (k : ℝ) ≤ t}) := MeasurableSet.of_discrete
  have hreal := Finset.measureReal_map_uniformOn_finset_apply (s.powersetCard m)
    (fun W => (W ∩ A).card) hmeas
  rw [hmap, inter_eq_right.mpr hA] at hreal
  simpa only [Set.mem_ofPred_eq] using hreal.symm

/-- Conditional hypergeometric lower-tail bound for a single vertex `v` and batch `(s, m)`
(`main.tex:1352-1374`). -/
private theorem perm_band_inter_tail_le {n s m : ℕ} (hsm : s + m ≤ n) (hsn : s < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) {threshold : ℝ}
    (hmean : ∀ U₀ ∈ (univ : Finset (Fin n)).powersetCard s,
      v ∉ U₀ → ((G.neighborFinset v ∩ U₀).card : ℝ) < threshold →
      2 * threshold ≤
        (m : ℝ) * (((G.neighborFinset v \ U₀).card : ℝ) / ((n - s : ℕ) : ℝ))) :
    ((univ.filter fun π : Equiv.Perm (Fin n) =>
      v ∉ permSuffix n (s + m) π ∧
        ((G.neighborFinset v ∩ permSuffix n (s + m) π).card : ℝ) < threshold).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      Real.exp (-threshold / 4) := by
  classical
  let bad (π : Equiv.Perm (Fin n)) : Prop :=
    v ∉ permSuffix n (s + m) π ∧
      ((G.neighborFinset v ∩ permSuffix n (s + m) π).card : ℝ) < threshold
  have hpart_bad : (univ.filter bad).card =
      ∑ U₀ ∈ (univ : Finset (Fin n)).powersetCard s,
        (univ.filter fun π : Equiv.Perm (Fin n) => permSuffix n s π = U₀ ∧ bad π).card := by
    rw [← card_biUnion]
    · congr 1
      ext π
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ]
      constructor
      · intro hb
        exact ⟨permSuffix n s π, card_permSuffix (by omega) π, rfl, hb⟩
      · rintro ⟨_, _, _, hb⟩
        exact hb
    · intro U₁ _ U₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
  have hpart_all : Fintype.card (Equiv.Perm (Fin n)) =
      ∑ U₀ ∈ (univ : Finset (Fin n)).powersetCard s,
        (univ.filter fun π : Equiv.Perm (Fin n) => permSuffix n s π = U₀).card := by
    rw [← card_univ, ← card_biUnion]
    · congr 1
      ext π
      simp only [mem_univ, mem_biUnion, mem_powersetCard, subset_univ, true_and, mem_filter,
        true_iff]
      exact ⟨permSuffix n s π, card_permSuffix (by omega) π, rfl⟩
    · intro U₁ _ U₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hfiber (U₀ : Finset (Fin n)) (hU₀ : U₀ ∈ (univ : Finset (Fin n)).powersetCard s) :
      ((univ.filter fun π : Equiv.Perm (Fin n) => permSuffix n s π = U₀ ∧ bad π).card : ℝ) ≤
        ((univ.filter fun π : Equiv.Perm (Fin n) => permSuffix n s π = U₀).card : ℝ) *
          Real.exp (-threshold / 4) := by
    have hU_card : U₀.card = s := (mem_powersetCard.mp hU₀).2
    by_cases hskip : v ∈ U₀ ∨ threshold ≤ ((G.neighborFinset v ∩ U₀).card : ℝ)
    · have hempty : (univ.filter fun π : Equiv.Perm (Fin n) =>
          permSuffix n s π = U₀ ∧ bad π).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro π _ ⟨hU_eq, hv_not, hlt⟩
        have hsub : U₀ ⊆ permSuffix n (s + m) π := by
          rw [← hU_eq, permSuffix_eq_union_band (Nat.le_add_right s m) π]
          exact subset_union_left
        rcases hskip with hvU | hge
        · exact hv_not (hsub hvU)
        · have hle : ((G.neighborFinset v ∩ U₀).card : ℝ) ≤
              ((G.neighborFinset v ∩ permSuffix n (s + m) π).card : ℝ) := by
            exact_mod_cast card_le_card (Finset.inter_subset_inter subset_rfl hsub)
          linarith
      rw [hempty, Nat.cast_zero]
      positivity
    · push Not at hskip
      obtain ⟨hv_notU, hU_lt⟩ := hskip
      let rem : Finset (Fin n) := univ \ U₀
      let A : Finset (Fin n) := G.neighborFinset v \ U₀
      have hA_sub : A ⊆ rem := sdiff_subset_sdiff (subset_univ _) subset_rfl
      have hrem_card : rem.card = n - s := by
        rw [card_sdiff_of_subset (subset_univ U₀), card_univ, Fintype.card_fin, hU_card]
      let K : ℕ := s.factorial * m.factorial * (n - (s + m)).factorial
      have htotal_fiber :
          (univ.filter fun π : Equiv.Perm (Fin n) => permSuffix n s π = U₀).card =
            (rem.powersetCard m).card * K := by
        have hbi : (univ.filter fun π : Equiv.Perm (Fin n) => permSuffix n s π = U₀) =
            (rem.powersetCard m).biUnion fun W₀ =>
              univ.filter fun π : Equiv.Perm (Fin n) =>
                permSuffix n s π = U₀ ∧ permBand n s (s + m) π = W₀ := by
          ext π
          simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard]
          constructor
          · intro hU_eq
            refine ⟨permBand n s (s + m) π, ⟨?_, ?_⟩, hU_eq, rfl⟩
            · intro w hw
              rw [mem_sdiff]
              refine ⟨mem_univ w, ?_⟩
              rw [← hU_eq]
              simp only [permSuffix, permBand, mem_filter, mem_univ, true_and] at hw ⊢
              omega
            · have := card_permBand (Nat.le_add_right s m) hsm π
              simpa [Nat.add_sub_cancel_left] using this
          · rintro ⟨_, _, hU_eq, _⟩
            exact hU_eq
        rw [hbi, card_biUnion]
        · rw [sum_congr rfl fun W₀ hW₀ =>
              card_perm_filter_suffix_band hsm hU_card
                (mem_powersetCard.mp hW₀).1 (mem_powersetCard.mp hW₀).2]
          rw [sum_const, smul_eq_mul]
        · intro W₁ _ W₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro π h1 h2
          exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
      have hbad_fiber :
          (univ.filter fun π : Equiv.Perm (Fin n) => permSuffix n s π = U₀ ∧ bad π).card ≤
            ((rem.powersetCard m).filter fun W₀ => ((W₀ ∩ A).card : ℝ) ≤ threshold).card * K := by
        have hsub : (univ.filter fun π : Equiv.Perm (Fin n) => permSuffix n s π = U₀ ∧ bad π) ⊆
            ((rem.powersetCard m).filter fun W₀ => ((W₀ ∩ A).card : ℝ) ≤ threshold).biUnion
              fun W₀ => univ.filter fun π : Equiv.Perm (Fin n) =>
                permSuffix n s π = U₀ ∧ permBand n s (s + m) π = W₀ := by
          intro π hπ
          obtain ⟨hU_eq, _, hlt⟩ := (mem_filter.mp hπ).2
          rw [mem_biUnion]
          refine ⟨permBand n s (s + m) π, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩,
            mem_filter.mpr ⟨mem_univ _, hU_eq, rfl⟩⟩
          · intro w hw
            rw [mem_sdiff]
            refine ⟨mem_univ w, ?_⟩
            rw [← hU_eq]
            simp only [permSuffix, permBand, mem_filter, mem_univ, true_and] at hw ⊢
            omega
          · have := card_permBand (Nat.le_add_right s m) hsm π
            simpa [Nat.add_sub_cancel_left] using this
          · have hsub_inter : permBand n s (s + m) π ∩ A ⊆
                G.neighborFinset v ∩ permSuffix n (s + m) π := by
              intro w hw
              rw [mem_inter] at hw ⊢
              refine ⟨(mem_sdiff.mp hw.2).1, ?_⟩
              rw [permSuffix_eq_union_band (Nat.le_add_right s m) π]
              exact mem_union_right _ hw.1
            have hle : ((permBand n s (s + m) π ∩ A).card : ℝ) ≤
                ((G.neighborFinset v ∩ permSuffix n (s + m) π).card : ℝ) := by
              exact_mod_cast card_le_card hsub_inter
            linarith
        refine (card_le_card hsub).trans ?_
        rw [card_biUnion]
        · rw [sum_congr rfl fun W₀ hW₀ =>
              card_perm_filter_suffix_band hsm hU_card
                (mem_powersetCard.mp (mem_filter.mp hW₀).1).1
                (mem_powersetCard.mp (mem_filter.mp hW₀).1).2]
          rw [sum_const, smul_eq_mul]
        · intro W₁ _ W₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro π h1 h2
          exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
      have hratio :
          (((rem.powersetCard m).filter fun W₀ => ((W₀ ∩ A).card : ℝ) ≤ threshold).card : ℝ) /
            ((rem.powersetCard m).card : ℝ) ≤
            Real.exp (-threshold / 4) := by
        rw [powersetCard_inter_tail_aux rem A hA_sub m threshold]
        have hA_le : A.card ≤ rem.card := card_le_card hA_sub
        have hm_le : m ≤ rem.card := by omega
        have hrem_pos : 0 < rem.card := by omega
        have hhyp := hypergeometric_lower_tail hA_le hm_le hrem_pos (δ := 1 / 2) (by norm_num)
        dsimp only at hhyp
        set μ : ℝ := (m : ℝ) * (A.card : ℝ) / (rem.card : ℝ)
        have hμ_ge : 2 * threshold ≤ μ := by
          have := hmean U₀ hU₀ hv_notU hU_lt
          simpa only [μ, hrem_card, A, mul_div_assoc] using this
        have hsub_ev : {k : ℕ | (k : ℝ) ≤ threshold} ⊆ {k : ℕ | (k : ℝ) ≤ (1 - 1 / 2) * μ} := by
          intro k hk
          simp only [Set.mem_ofPred_eq] at hk ⊢
          linarith
        have hprob_hyp :=
          TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hA_le hm_le
        refine (measureReal_mono hsub_ev (measure_ne_top _ _)).trans
          (hhyp.trans (Real.exp_le_exp.mpr ?_))
        linarith
      have hcard_pos : (0 : ℝ) < (rem.powersetCard m).card := by
        rw [card_powersetCard]
        exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hnum_le :
          (((rem.powersetCard m).filter fun W₀ => ((W₀ ∩ A).card : ℝ) ≤ threshold).card : ℝ) ≤
            ((rem.powersetCard m).card : ℝ) * Real.exp (-threshold / 4) := by
        rwa [div_le_iff₀ hcard_pos, mul_comm] at hratio
      have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      calc ((univ.filter fun π : Equiv.Perm (Fin n) =>
              permSuffix n s π = U₀ ∧ bad π).card : ℝ)
          ≤ (((rem.powersetCard m).filter fun W₀ =>
              ((W₀ ∩ A).card : ℝ) ≤ threshold).card : ℝ) * (K : ℝ) := by
            exact_mod_cast hbad_fiber
        _ ≤ (((rem.powersetCard m).card : ℝ) * Real.exp (-threshold / 4)) * (K : ℝ) :=
            mul_le_mul_of_nonneg_right hnum_le hK_nn
        _ = ((univ.filter fun π : Equiv.Perm (Fin n) => permSuffix n s π = U₀).card : ℝ) *
              Real.exp (-threshold / 4) := by
            conv_rhs => rw [htotal_fiber, Nat.cast_mul]
            ring
  have hsum_le : ((univ.filter bad).card : ℝ) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * Real.exp (-threshold / 4) := by
    rw [hpart_bad, hpart_all, Nat.cast_sum, Nat.cast_sum, sum_mul]
    exact sum_le_sum hfiber
  have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_iff₀ hperm_pos]
  linarith

/-! ### Batch Schedule and Property $\mathcal{P}$ (`main.tex:1325-1375`) -/

/-- Batch size $n_i = \lceil n / (\log^{(i)} \Delta)^2 \rceil$ for layer $i$ (`main.tex:1325`). -/
noncomputable def batchSize (n Δ i : ℕ) : ℕ :=
  ⌈(n : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2⌉₊

/-- Cumulative batch size $S_i = \sum_{j = 1}^i n_j$ (`main.tex:1325`). -/
noncomputable def cumSize (n Δ i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 i, batchSize n Δ j

private theorem cumSize_zero (n Δ : ℕ) : cumSize n Δ 0 = 0 := by
  simp [cumSize]

private theorem cumSize_succ (n Δ i : ℕ) :
    cumSize n Δ (i + 1) = cumSize n Δ i + batchSize n Δ (i + 1) := by
  simp only [cumSize]
  have h : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  rw [h, sum_insert (by simp), add_comm]

private theorem cumSize_mono (n Δ : ℕ) : Monotone (cumSize n Δ) := by
  intro a b hab
  simp only [cumSize]
  exact sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)

private theorem delta_ge_sixteen_of_floorLogStar {Δ : ℕ} (h3 : 3 ≤ Nat.floorLogStar Δ) :
    16 ≤ Δ := by
  have hlt : 2 < Nat.floorLogStar Δ := by omega
  have h2 := Nat.lt_floorLogStar_iff.mp hlt
  have hnot : ¬Δ < Nat.twoTower 3 := fun hc => by
    have := Nat.iterLog_le_one_iff_lt_twoTower.mpr hc
    omega
  have ht3 : Nat.twoTower 3 = 16 := by decide
  omega

private theorem batchSize_bounds {n Δ i : ℕ} (hn_big : (2 * Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ))
    (hΔ_le : Δ ≤ n) (h3 : 3 ≤ Nat.floorLogStar Δ)
    (hi1 : 1 ≤ i) (hir : i ≤ Nat.floorLogStar Δ - 2) :
    (n : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2 ≤ (batchSize n Δ i : ℝ) ∧
      (batchSize n Δ i : ℝ) ≤ 2 * ((n : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2) := by
  have hge4 : 4 ≤ Nat.iterLog i Δ := iterLog_ge_four h3 hir
  have hL_pos : (0 : ℝ) < (Nat.iterLog i Δ : ℕ) := by
    exact_mod_cast (by omega : 0 < Nat.iterLog i Δ)
  have hL_le1 : Nat.iterLog i Δ ≤ Nat.iterLog 1 Δ := Nat.iterLog_anti_left Δ hi1
  have hL1_le : Nat.iterLog 1 Δ ≤ Nat.log 2 n := by
    rw [Nat.iterLog_succ, Nat.iterLog_zero]
    exact Nat.log_mono_right hΔ_le
  have hΔ_ge16 : 16 ≤ Δ := delta_ge_sixteen_of_floorLogStar h3
  have hL_le_log : ((Nat.iterLog i Δ : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    calc ((Nat.iterLog i Δ : ℕ) : ℝ)
        ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hL_le1.trans hL1_le
      _ ≤ 2 * Real.log (n : ℝ) := nat_log_two_le_two_mul_log (by omega)
  have hratio_ge1 : (1 : ℝ) ≤ (n : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2 := by
    rw [one_le_div (by positivity)]
    have hsq : ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2 ≤ (2 * Real.log (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hL_pos.le hL_le_log 2
    linarith
  refine ⟨Nat.le_ceil _, ?_⟩
  have hlt := Nat.ceil_lt_add_one
    (by linarith : (0 : ℝ) ≤ (n : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2)
  change (batchSize n Δ i : ℝ) < _ at hlt
  linarith

private theorem cumSize_top_lt {n Δ : ℕ} (hn_big : (2 * Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ))
    (hΔ_le : Δ ≤ n) (h3 : 3 ≤ Nat.floorLogStar Δ) :
    cumSize n Δ (Nat.floorLogStar Δ - 2) < n := by
  set r := Nat.floorLogStar Δ - 2
  have hΔ_ge16 : 16 ≤ Δ := delta_ge_sixteen_of_floorLogStar h3
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hR : (cumSize n Δ r : ℝ) < (n : ℝ) := by
    calc (cumSize n Δ r : ℝ)
        = ∑ i ∈ Finset.Icc 1 r, (batchSize n Δ i : ℝ) := by simp [cumSize]
      _ ≤ ∑ i ∈ Finset.Icc 1 r, 2 * ((n : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2) :=
          sum_le_sum fun i hi =>
            (batchSize_bounds hn_big hΔ_le h3 (mem_Icc.mp hi).1 (mem_Icc.mp hi).2).2
      _ = 2 * (n : ℝ) * ∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => by ring
      _ ≤ 2 * (n : ℝ) * (1 / 12) :=
          mul_le_mul_of_nonneg_left (sum_inv_iterLog_sq_le h3) (by positivity)
      _ < (n : ℝ) := by linarith
  exact_mod_cast hR

/-- Property $\mathcal{P}$ (`main.tex:1333-1339`) for a permutation `π : Equiv.Perm (Fin n)`:
every high-degree vertex outside suffix $V_{\le i}(\pi)$ has at least
$\Delta / (8 (\log^{(i)} \Delta)^2)$ neighbors in $V_{\le i}(\pi)$. -/
def goodPerm {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i ∈ Finset.Icc 1 (Nat.floorLogStar Δ - 2), ∀ v : Fin n,
    v ∉ permSuffix n (cumSize n Δ i) π →
    (Δ : ℝ) / 2 ≤ (vertexDegree G v : ℝ) →
    (Δ : ℝ) / (8 * ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2) ≤
      ((G.neighborSet v ∩ (permSuffix n (cumSize n Δ i) π : Set (Fin n))).ncard : ℝ)

private theorem ncard_neighborSet_inter_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) (S : Finset (Fin n)) :
    (G.neighborSet v ∩ (S : Set (Fin n))).ncard = (G.neighborFinset v ∩ S).card := by
  have heq : G.neighborSet v ∩ (S : Set (Fin n)) = ((G.neighborFinset v ∩ S : Finset (Fin n)) :
      Set (Fin n)) := by
    ext u
    simp [SimpleGraph.mem_neighborSet]
  rw [heq, Set.ncard_coe_finset]

/-- Under property $\mathcal{P}$ (`goodPerm`), the slack sum
$\sum_v \log^2((\Delta + 1)/k_v^\pi)$ is bounded by $160 n (r + 1)$ (`main.tex:1341-1349`). -/
theorem slackLogSqSum_le_of_goodPerm {n Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ v, vertexDegree G v ≤ Δ)
    (hn_big : (2 * Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ))
    (hΔ_le : Δ ≤ n) (h3 : 3 ≤ Nat.floorLogStar Δ)
    {π : Equiv.Perm (Fin n)} (hP : goodPerm G Δ π) :
    ∑ v : Fin n, (Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ))) ^ 2 ≤
      160 * (n : ℝ) * (((Nat.floorLogStar Δ - 2) + 1 : ℕ) : ℝ) := by
  classical
  set r := Nat.floorLogStar Δ - 2
  have hr1 : 1 ≤ r := by omega
  have hS_lt : cumSize n Δ r < n := cumSize_top_lt hn_big hΔ_le h3
  have hΔ_ge16 : 16 ≤ Δ := delta_ge_sixteen_of_floorLogStar h3
  let cost (v : Fin n) : ℝ :=
    (Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ))) ^ 2
  have hcost_nn (v : Fin n) : 0 ≤ cost v := sq_nonneg _
  have hslack_le (v : Fin n) : availSlack G Δ π v ≤ Δ + 1 := by
    have := predDegree_add_availSlack (hdeg v) π; omega
  let Vlow : Finset (Fin n) := univ.filter fun v => (vertexDegree G v : ℝ) < (Δ : ℝ) / 2
  let Vhigh : Finset (Fin n) := univ.filter fun v => (Δ : ℝ) / 2 ≤ (vertexDegree G v : ℝ)
  have hsplit_deg : ∑ v : Fin n, cost v = (∑ v ∈ Vlow, cost v) + ∑ v ∈ Vhigh, cost v := by
    rw [← sum_filter_add_sum_filter_not univ (fun v => (vertexDegree G v : ℝ) < (Δ : ℝ) / 2)]
    congr 2
    ext v
    simp [Vhigh, not_lt]
  have hlow_le : ∑ v ∈ Vlow, cost v ≤ (n : ℝ) := by
    have hterm (v : Fin n) (hv : v ∈ Vlow) : cost v ≤ 1 := by
      have hlt : (vertexDegree G v : ℝ) < (Δ : ℝ) / 2 := (mem_filter.mp hv).2
      have hpred : (predDegree G π v : ℝ) ≤ (vertexDegree G v : ℝ) :=
        Nat.cast_le.mpr (predDegree_le_vertexDegree G π v)
      have hsum := predDegree_add_availSlack (hdeg v) π
      have hslack_ge : ((Δ + 1 : ℕ) : ℝ) / 2 ≤ (availSlack G Δ π v : ℝ) := by
        have hsumR : (predDegree G π v : ℝ) + (availSlack G Δ π v : ℝ) = ((Δ + 1 : ℕ) : ℝ) := by
          exact_mod_cast hsum
        push_cast at hsumR ⊢
        linarith
      have hslack_pos : (0 : ℝ) < availSlack G Δ π v :=
        Nat.cast_pos.mpr (one_le_availSlack (hdeg v) π)
      have hdiv_ge1 : (1 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ) := by
        rw [one_le_div hslack_pos]
        exact_mod_cast hslack_le v
      have hdiv_le2 : ((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hslack_pos]; linarith
      have hlog_le : Real.log (((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ)) ≤ 1 :=
        (Real.log_le_log (by positivity) hdiv_le2).trans (by linarith [Real.log_two_lt_d9])
      have hlog_nn : 0 ≤ Real.log (((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ)) :=
        Real.log_nonneg hdiv_ge1
      dsimp only [cost]
      nlinarith
    calc ∑ v ∈ Vlow, cost v ≤ ∑ _v ∈ Vlow, (1 : ℝ) := sum_le_sum hterm
      _ = (Vlow.card : ℝ) := by simp
      _ ≤ (n : ℝ) := by
          have : Vlow.card ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
          simpa using (Nat.cast_le (α := ℝ).mpr this)
  have hslack_of_before {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) {v : Fin n}
      (hv_hi : v ∈ Vhigh) (hbefore : (π v).1 < n - cumSize n Δ j) :
      ((Δ + 1 : ℕ) : ℝ) / (16 * ((Nat.iterLog j Δ : ℕ) : ℝ) ^ 2) ≤ (availSlack G Δ π v : ℝ) := by
    have hv_not : v ∉ permSuffix n (cumSize n Δ j) π := by
      simp only [permSuffix, mem_filter, mem_univ, true_and, not_le]
      exact hbefore
    have hP_v := hP j (mem_Icc.mpr ⟨hj1, hjr⟩) v hv_not (mem_filter.mp hv_hi).2
    rw [ncard_neighborSet_inter_eq] at hP_v
    let Sbefore := (G.neighborFinset v).filter fun u => π u < π v
    let Safter := G.neighborFinset v ∩ permSuffix n (cumSize n Δ j) π
    have hdisj : Disjoint Sbefore Safter := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have hlt : (π u).1 < (π v).1 := (mem_filter.mp hu1).2
      have hge : n - cumSize n Δ j ≤ (π u).1 := (mem_filter.mp (mem_inter.mp hu2).2).2
      omega
    have hcard_le : Sbefore.card + Safter.card ≤ Δ := by
      rw [← card_union_of_disjoint hdisj]
      calc (Sbefore ∪ Safter).card
          ≤ (G.neighborFinset v).card :=
            card_le_card (union_subset (filter_subset _ _) inter_subset_left)
        _ = G.degree v := G.card_neighborFinset_eq_degree v
        _ = vertexDegree G v := (vertexDegree_eq_degree G v).symm
        _ ≤ Δ := hdeg v
    have hslack_ge_nat : Safter.card ≤ availSlack G Δ π v := by
      have hsum := predDegree_add_availSlack (hdeg v) π
      rw [predDegree_eq_card_filter] at hsum
      change Sbefore.card + availSlack G Δ π v = Δ + 1 at hsum
      omega
    have hslack_ge : (Δ : ℝ) / (8 * ((Nat.iterLog j Δ : ℕ) : ℝ) ^ 2) ≤
        (availSlack G Δ π v : ℝ) := hP_v.trans (by exact_mod_cast hslack_ge_nat)
    have hLj_pos : (0 : ℝ) < (Nat.iterLog j Δ : ℕ) := by
      have := iterLog_ge_four h3 hjr
      exact_mod_cast (by omega : 0 < Nat.iterLog j Δ)
    have hhalf : ((Δ + 1 : ℕ) : ℝ) / (16 * ((Nat.iterLog j Δ : ℕ) : ℝ) ^ 2) ≤
        (Δ : ℝ) / (8 * ((Nat.iterLog j Δ : ℕ) : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast (by omega : 1 ≤ Δ)
      push_cast
      nlinarith [sq_nonneg ((Nat.iterLog j Δ : ℕ) : ℝ)]
    exact hhalf.trans hslack_ge
  let Vtop : Finset (Fin n) := univ.filter fun v => (π v).1 < n - cumSize n Δ r
  have hcover_high :
      ∑ v ∈ Vhigh, cost v ≤
        (∑ v ∈ Vhigh ∩ Vtop, cost v) +
        ∑ i ∈ Finset.Icc 1 r, ∑ v ∈ Vhigh ∩ permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π,
          cost v := by
    let Bset : Finset (Fin n) :=
      (Finset.Icc 1 r).biUnion fun i =>
        Vhigh ∩ permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π
    have hsub : Vhigh ⊆ (Vhigh ∩ Vtop) ∪ Bset := by
      intro v hv
      by_cases hlt : (π v).1 < n - cumSize n Δ r
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩)
      · rw [not_lt] at hlt
        let S_v := (Finset.Icc 1 r).filter fun i => n - cumSize n Δ i ≤ (π v).1
        have hS_ne : S_v.Nonempty := ⟨r, mem_filter.mpr ⟨mem_Icc.mpr ⟨hr1, le_rfl⟩, hlt⟩⟩
        let i₀ := S_v.min' hS_ne
        have hi₀_mem : i₀ ∈ S_v := min'_mem S_v hS_ne
        have hi₀_Icc : i₀ ∈ Finset.Icc 1 r := (mem_filter.mp hi₀_mem).1
        have hi₀_ge : n - cumSize n Δ i₀ ≤ (π v).1 := (mem_filter.mp hi₀_mem).2
        have hi₀_lt : (π v).1 < n - cumSize n Δ (i₀ - 1) := by
          by_cases h1 : i₀ = 1
          · rw [h1, Nat.sub_self, cumSize_zero, Nat.sub_zero]
            exact (π v).2
          · by_contra hge
            rw [not_lt] at hge
            have hprev_mem : i₀ - 1 ∈ S_v :=
              mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := mem_Icc.mp hi₀_Icc; omega,
                by have := mem_Icc.mp hi₀_Icc; omega⟩, hge⟩
            have hle := min'_le S_v (i₀ - 1) hprev_mem
            have := (mem_Icc.mp hi₀_Icc).1
            omega
        exact mem_union_right _ (mem_biUnion.mpr ⟨i₀, hi₀_Icc,
          mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ _, hi₀_ge, hi₀_lt⟩⟩⟩)
    have hunion_le : ∑ v ∈ (Vhigh ∩ Vtop) ∪ Bset, cost v ≤
        (∑ v ∈ Vhigh ∩ Vtop, cost v) + ∑ v ∈ Bset, cost v := by
      have h := Finset.sum_union_inter (s₁ := Vhigh ∩ Vtop) (s₂ := Bset) (f := cost)
      have hnn : 0 ≤ ∑ v ∈ (Vhigh ∩ Vtop) ∩ Bset, cost v := sum_nonneg fun v _ => hcost_nn v
      linarith
    have hbi_le : ∑ v ∈ Bset, cost v ≤
        ∑ i ∈ Finset.Icc 1 r,
          ∑ v ∈ Vhigh ∩ permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π, cost v := by
      dsimp only [Bset]
      refine Finset.induction_on (Finset.Icc 1 r) (by simp) fun a s ha ih => ?_
      rw [biUnion_insert, sum_insert ha]
      have hstep := Finset.sum_union_inter
        (s₁ := Vhigh ∩ permBand n (cumSize n Δ (a - 1)) (cumSize n Δ a) π)
        (s₂ := s.biUnion fun i => Vhigh ∩ permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π)
        (f := cost)
      have hnn : 0 ≤ ∑ v ∈ (Vhigh ∩ permBand n (cumSize n Δ (a - 1)) (cumSize n Δ a) π) ∩
          (s.biUnion fun i => Vhigh ∩ permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π),
          cost v := sum_nonneg fun v _ => hcost_nn v
      linarith
    have hsub_le : ∑ v ∈ Vhigh, cost v ≤ ∑ v ∈ (Vhigh ∩ Vtop) ∪ Bset, cost v :=
      sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hcost_nn v
    linarith
  have htop_le : ∑ v ∈ Vhigh ∩ Vtop, cost v ≤ 144 * (n : ℝ) := by
    have hterm (v : Fin n) (hv : v ∈ Vhigh ∩ Vtop) : cost v ≤ 144 := by
      have hslack := hslack_of_before hr1 le_rfl (mem_inter.mp hv).1
        (mem_filter.mp (mem_inter.mp hv).2).2
      have hslack_pos : (0 : ℝ) < availSlack G Δ π v :=
        Nat.cast_pos.mpr (one_le_availSlack (hdeg v) π)
      have hdiv_ge1 : (1 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ) := by
        rw [one_le_div hslack_pos]
        exact_mod_cast hslack_le v
      have hLr_le : ((Nat.iterLog r Δ : ℕ) : ℝ) ≤ 15 := by
        exact_mod_cast iterLog_top_le_fifteen h3
      have hLr_pos : (0 : ℝ) < (Nat.iterLog r Δ : ℕ) := by
        have h4 : 4 ≤ Nat.iterLog r Δ := iterLog_ge_four h3 le_rfl
        exact_mod_cast (by omega : 0 < Nat.iterLog r Δ)
      have hdiv_le : ((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ) ≤ (2 : ℝ) ^ 12 := by
        have h1 : ((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ) ≤
            16 * ((Nat.iterLog r Δ : ℕ) : ℝ) ^ 2 := by
          rw [div_le_iff₀ hslack_pos]
          have := (div_le_iff₀ (by positivity :
            (0 : ℝ) < 16 * ((Nat.iterLog r Δ : ℕ) : ℝ) ^ 2)).mp hslack
          linarith
        have h2 : 16 * ((Nat.iterLog r Δ : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ 12 := by
          have hsq : ((Nat.iterLog r Δ : ℕ) : ℝ) ^ 2 ≤ 15 ^ 2 :=
            pow_le_pow_left₀ hLr_pos.le hLr_le 2
          norm_num at hsq ⊢
          linarith
        exact h1.trans h2
      have hlog_le : Real.log (((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ)) ≤ 12 := by
        have h1 := Real.log_le_log (by positivity) hdiv_le
        rw [Real.log_pow] at h1
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have h12 : ((12 : ℕ) : ℝ) = 12 := by norm_num
        rw [h12] at h1
        linarith
      have hlog_nn : 0 ≤ Real.log (((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ)) :=
        Real.log_nonneg hdiv_ge1
      dsimp only [cost]
      nlinarith
    calc ∑ v ∈ Vhigh ∩ Vtop, cost v
        ≤ ∑ _v ∈ Vhigh ∩ Vtop, (144 : ℝ) := sum_le_sum hterm
      _ = ((Vhigh ∩ Vtop).card : ℝ) * 144 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * 144 := by
          have : (Vhigh ∩ Vtop).card ≤ (univ : Finset (Fin n)).card :=
            card_le_card (subset_univ _)
          have hR : ((Vhigh ∩ Vtop).card : ℝ) ≤ (n : ℝ) := by
            simpa using (Nat.cast_le (α := ℝ).mpr this)
          linarith
      _ = 144 * (n : ℝ) := by ring
  have hlayer_le (i : ℕ) (hi : i ∈ Finset.Icc 1 r) :
      ∑ v ∈ Vhigh ∩ permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π, cost v ≤
        32 * (n : ℝ) := by
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hir : i ≤ r := (mem_Icc.mp hi).2
    have hLi_ge4 : 4 ≤ Nat.iterLog i Δ := iterLog_ge_four h3 hir
    have hLi_pos : (0 : ℝ) < (Nat.iterLog i Δ : ℕ) := by
      exact_mod_cast (by omega : 0 < Nat.iterLog i Δ)
    have hcard_band : (permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π).card =
        batchSize n Δ i := by
      have hsucc : i - 1 + 1 = i := by omega
      have hcum : cumSize n Δ i = cumSize n Δ (i - 1) + batchSize n Δ i := by
        conv_lhs => rw [← hsucc]
        rw [cumSize_succ, hsucc]
      have hle_n : cumSize n Δ i ≤ n := (cumSize_mono n Δ hir).trans hS_lt.le
      have := card_permBand (by omega : cumSize n Δ (i - 1) ≤ cumSize n Δ i) hle_n π
      omega
    have hcard_le : ((Vhigh ∩ permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π).card : ℝ) ≤
        2 * ((n : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2) := by
      have h1 : (Vhigh ∩ permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π).card ≤
          batchSize n Δ i := by
        rw [← hcard_band]
        exact card_le_card inter_subset_right
      exact (Nat.cast_le.mpr h1).trans (batchSize_bounds hn_big hΔ_le h3 hi1 hir).2
    have hterm (v : Fin n) (hv : v ∈ Vhigh ∩ permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π) :
        cost v ≤ 16 * ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2 := by
      have hslack_pos : (0 : ℝ) < availSlack G Δ π v :=
        Nat.cast_pos.mpr (one_le_availSlack (hdeg v) π)
      have hdiv_ge1 : (1 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ) := by
        rw [one_le_div hslack_pos]
        exact_mod_cast hslack_le v
      have hlog_nn : 0 ≤ Real.log (((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ)) :=
        Real.log_nonneg hdiv_ge1
      have hlog_le : Real.log (((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ)) ≤
          4 * ((Nat.iterLog i Δ : ℕ) : ℝ) := by
        rcases eq_or_lt_of_le hi1 with rfl | hi2
        · have hdiv_le : ((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) :=
            div_le_self (by positivity) (by exact_mod_cast one_le_availSlack (hdeg v) π)
          have hΔ_lt : Δ < 2 ^ (Nat.iterLog 1 Δ + 1) := by
            rw [Nat.iterLog_succ, Nat.iterLog_zero]
            exact Nat.lt_pow_succ_log_self one_lt_two Δ
          have hΔ1_le : ((Δ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.iterLog 1 Δ + 1) := by
            exact_mod_cast hΔ_lt
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          calc Real.log (((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ))
              ≤ Real.log ((Δ + 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) hdiv_le
            _ ≤ Real.log ((2 : ℝ) ^ (Nat.iterLog 1 Δ + 1)) :=
                Real.log_le_log (by positivity) hΔ1_le
            _ = ((Nat.iterLog 1 Δ + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
            _ ≤ ((Nat.iterLog 1 Δ + 1 : ℕ) : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
            _ ≤ 4 * ((Nat.iterLog 1 Δ : ℕ) : ℝ) := by
                have h4R : (4 : ℝ) ≤ Nat.iterLog 1 Δ := by exact_mod_cast hLi_ge4
                push_cast; linarith
        · have hbefore : (π v).1 < n - cumSize n Δ (i - 1) :=
            (mem_filter.mp (mem_inter.mp hv).2).2.2
          have hslack := hslack_of_before (by omega : 1 ≤ i - 1) (by omega)
            (mem_inter.mp hv).1 hbefore
          have hprev_pos : (0 : ℝ) < (Nat.iterLog (i - 1) Δ : ℕ) := by
            have := iterLog_ge_four h3 (i := i - 1) (by omega)
            exact_mod_cast (by omega : 0 < Nat.iterLog (i - 1) Δ)
          have hdiv_le : ((Δ + 1 : ℕ) : ℝ) / (availSlack G Δ π v : ℝ) ≤
              16 * ((Nat.iterLog (i - 1) Δ : ℕ) : ℝ) ^ 2 := by
            rw [div_le_iff₀ hslack_pos]
            have := (div_le_iff₀ (by positivity :
              (0 : ℝ) < 16 * ((Nat.iterLog (i - 1) Δ : ℕ) : ℝ) ^ 2)).mp hslack
            linarith
          exact (Real.log_le_log (by positivity) hdiv_le).trans
            (log_sixteen_mul_iterLog_prev_sq_le h3 hi2 hir)
      dsimp only [cost]
      nlinarith
    calc ∑ v ∈ Vhigh ∩ permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π, cost v
        ≤ ∑ _v ∈ Vhigh ∩ permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π,
            (16 * ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2) := sum_le_sum hterm
      _ = ((Vhigh ∩ permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π).card : ℝ) *
            (16 * ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * ((n : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2)) *
            (16 * ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 32 * (n : ℝ) := by field_simp; ring
  have hsum_layers :
      ∑ i ∈ Finset.Icc 1 r,
        ∑ v ∈ Vhigh ∩ permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π, cost v ≤
        32 * (n : ℝ) * (r : ℝ) := by
    calc ∑ i ∈ Finset.Icc 1 r,
            ∑ v ∈ Vhigh ∩ permBand n (cumSize n Δ (i - 1)) (cumSize n Δ i) π, cost v
        ≤ ∑ _i ∈ Finset.Icc 1 r, (32 * (n : ℝ)) := sum_le_sum hlayer_le
      _ = ((Finset.Icc 1 r).card : ℝ) * (32 * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ = 32 * (n : ℝ) * (r : ℝ) := by
          rw [Nat.card_Icc]
          have : r + 1 - 1 = r := by omega
          rw [this]; ring
  have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcomb : ∑ v : Fin n, cost v ≤ (n : ℝ) + 144 * (n : ℝ) + 32 * (n : ℝ) * (r : ℝ) := by
    linarith [hsplit_deg, hlow_le, hcover_high, htop_le, hsum_layers]
  calc ∑ v : Fin n, cost v
      ≤ (n : ℝ) + 144 * (n : ℝ) + 32 * (n : ℝ) * (r : ℝ) := hcomb
    _ ≤ 160 * (n : ℝ) * ((r + 1 : ℕ) : ℝ) := by
        push_cast
        nlinarith

/-- Fraction of permutations `π : Equiv.Perm (Fin n)` violating property $\mathcal{P}$
(`goodPerm`) is at most $n^2 \exp(-\Delta / (32 (\log^{(1)} \Delta)^2))$ (`main.tex:1351-1374`). -/
theorem frac_not_goodPerm_le {n Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hn_big : (2 * Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ))
    (hΔ_le : Δ ≤ n) (h3 : 3 ≤ Nat.floorLogStar Δ) :
    ((Set.ncard {π : Equiv.Perm (Fin n) | ¬goodPerm G Δ π} : ℕ) : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      (n : ℝ) ^ 2 * Real.exp (-(Δ : ℝ) / (32 * ((Nat.iterLog 1 Δ : ℕ) : ℝ) ^ 2)) := by
  classical
  have hncard : Set.ncard {π : Equiv.Perm (Fin n) | ¬goodPerm G Δ π} =
      (univ.filter fun π : Equiv.Perm (Fin n) => ¬goodPerm G Δ π).card := by
    have heq : {π : Equiv.Perm (Fin n) | ¬goodPerm G Δ π} =
        ((univ.filter fun π : Equiv.Perm (Fin n) => ¬goodPerm G Δ π : Finset _) :
          Set (Equiv.Perm (Fin n))) := by
      ext π; simp
    rw [heq, Set.ncard_coe_finset]
  rw [hncard]
  set r := Nat.floorLogStar Δ - 2
  have hS_lt : cumSize n Δ r < n := cumSize_top_lt hn_big hΔ_le h3
  have hΔ_ge16 : 16 ≤ Δ := delta_ge_sixteen_of_floorLogStar h3
  have hr_le_n : r ≤ n := (Nat.sub_le _ _).trans ((Nat.floorLogStar_le_self Δ).trans hΔ_le)
  let badPair (i : ℕ) (v : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun π =>
      (Δ : ℝ) / 2 ≤ (vertexDegree G v : ℝ) ∧
        v ∉ permSuffix n (cumSize n Δ i) π ∧
        ((G.neighborFinset v ∩ permSuffix n (cumSize n Δ i) π).card : ℝ) <
          (Δ : ℝ) / (8 * ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2)
  have hsub : (univ.filter fun π : Equiv.Perm (Fin n) => ¬goodPerm G Δ π) ⊆
      (Finset.Icc 1 r).biUnion fun i => (univ : Finset (Fin n)).biUnion fun v => badPair i v := by
    intro π hπ
    have hnot : ¬goodPerm G Δ π := (mem_filter.mp hπ).2
    unfold goodPerm at hnot
    push Not at hnot
    obtain ⟨i, hi, v, hv_not, hdeg_v, hlt⟩ := hnot
    rw [ncard_neighborSet_inter_eq] at hlt
    exact mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨v, mem_univ v,
      mem_filter.mpr ⟨mem_univ π, hdeg_v, hv_not, hlt⟩⟩⟩
  have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpair_le (i : ℕ) (hi : i ∈ Finset.Icc 1 r) (v : Fin n) :
      ((badPair i v).card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        Real.exp (-(Δ : ℝ) / (32 * ((Nat.iterLog 1 Δ : ℕ) : ℝ) ^ 2)) := by
    by_cases hdeg_v : (Δ : ℝ) / 2 ≤ (vertexDegree G v : ℝ)
    · have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
      have hir : i ≤ r := (mem_Icc.mp hi).2
      have hLi_ge4 : 4 ≤ Nat.iterLog i Δ := iterLog_ge_four h3 hir
      have hLi_pos : (0 : ℝ) < (Nat.iterLog i Δ : ℕ) := by
        exact_mod_cast (by omega : 0 < Nat.iterLog i Δ)
      have hL1_pos : (0 : ℝ) < (Nat.iterLog 1 Δ : ℕ) := by
        have := iterLog_ge_four h3 (i := 1) (by omega)
        exact_mod_cast (by omega : 0 < Nat.iterLog 1 Δ)
      set s := cumSize n Δ (i - 1)
      set m := batchSize n Δ i
      have hsm_eq : s + m = cumSize n Δ i := by
        have hsucc : i - 1 + 1 = i := by omega
        dsimp only [s, m]
        conv_rhs => rw [← hsucc]
        rw [cumSize_succ, hsucc]
      have hsm_le : s + m ≤ n := by
        rw [hsm_eq]
        exact (cumSize_mono n Δ hir).trans hS_lt.le
      have hsn : s < n := lt_of_le_of_lt (cumSize_mono n Δ (by omega : i - 1 ≤ r)) hS_lt
      let th : ℝ := (Δ : ℝ) / (8 * ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2)
      have hmean : ∀ U₀ ∈ (univ : Finset (Fin n)).powersetCard s,
          v ∉ U₀ → ((G.neighborFinset v ∩ U₀).card : ℝ) < th →
          2 * th ≤ (m : ℝ) * (((G.neighborFinset v \ U₀).card : ℝ) / ((n - s : ℕ) : ℝ)) := by
        intro U₀ _ _ hU_lt
        have hcard_sdiff : (G.neighborFinset v \ U₀).card + (G.neighborFinset v ∩ U₀).card =
            vertexDegree G v := by
          rw [card_sdiff_add_card_inter, G.card_neighborFinset_eq_degree, vertexDegree_eq_degree]
        have hrem_ge : (Δ : ℝ) / 4 ≤ ((G.neighborFinset v \ U₀).card : ℝ) := by
          have hsumR : ((G.neighborFinset v \ U₀).card : ℝ) +
              ((G.neighborFinset v ∩ U₀).card : ℝ) = (vertexDegree G v : ℝ) := by
            exact_mod_cast hcard_sdiff
          have hth_le : th ≤ (Δ : ℝ) / 4 := by
            dsimp only [th]
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h16 : (16 : ℝ) ≤ ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2 := by
              have h4 : (4 : ℝ) ≤ (Nat.iterLog i Δ : ℕ) := by exact_mod_cast hLi_ge4
              nlinarith
            nlinarith [Nat.cast_nonneg (α := ℝ) Δ]
          linarith
        have hm_ge : (n : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) :=
          (batchSize_bounds hn_big hΔ_le h3 hi1 hir).1
        have hns_pos : (0 : ℝ) < (n - s : ℕ) := by exact_mod_cast (by omega : 0 < n - s)
        have hns_le : ((n - s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n s
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hfrac : (Δ : ℝ) / (4 * (n : ℝ)) ≤
            ((G.neighborFinset v \ U₀).card : ℝ) / ((n - s : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hns_pos]
          nlinarith
        calc 2 * th = ((n : ℝ) / ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2) * ((Δ : ℝ) / (4 * (n : ℝ))) := by
              dsimp only [th]; field_simp; ring
          _ ≤ (m : ℝ) * (((G.neighborFinset v \ U₀).card : ℝ) / ((n - s : ℕ) : ℝ)) :=
              mul_le_mul hm_ge hfrac (by positivity) (Nat.cast_nonneg m)
      have htail := perm_band_inter_tail_le hsm_le hsn G v hmean
      have hbad_eq : badPair i v = univ.filter fun π : Equiv.Perm (Fin n) =>
          v ∉ permSuffix n (s + m) π ∧
            ((G.neighborFinset v ∩ permSuffix n (s + m) π).card : ℝ) < th := by
        ext π
        simp only [badPair, mem_filter, mem_univ, true_and, hsm_eq, th, hdeg_v]
      rw [hbad_eq]
      refine htail.trans (Real.exp_le_exp.mpr ?_)
      have hLi_le : ((Nat.iterLog i Δ : ℕ) : ℝ) ≤ ((Nat.iterLog 1 Δ : ℕ) : ℝ) := by
        exact_mod_cast Nat.iterLog_anti_left Δ hi1
      have hsq : ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2 ≤ ((Nat.iterLog 1 Δ : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ hLi_pos.le hLi_le 2
      have hdiv_le : (Δ : ℝ) / (32 * ((Nat.iterLog 1 Δ : ℕ) : ℝ) ^ 2) ≤ th / 4 := by
        have hth4 : th / 4 = (Δ : ℝ) / (32 * ((Nat.iterLog i Δ : ℕ) : ℝ) ^ 2) := by
          dsimp only [th]; ring
        rw [hth4]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg Δ) (by positivity) (by nlinarith)
      rw [neg_div, neg_div]
      linarith
    · have hempty : (badPair i v).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro π _ h
        exact hdeg_v h.1
      rw [hempty, Nat.cast_zero, zero_div]
      positivity
  have hcard_union :
      ((univ.filter fun π : Equiv.Perm (Fin n) => ¬goodPerm G Δ π).card : ℝ) ≤
        ∑ i ∈ Finset.Icc 1 r, ∑ v : Fin n, ((badPair i v).card : ℝ) := by
    have h1 : (univ.filter fun π : Equiv.Perm (Fin n) => ¬goodPerm G Δ π).card ≤
        ∑ i ∈ Finset.Icc 1 r, ∑ v : Fin n, (badPair i v).card := by
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      exact sum_le_sum fun i _ => card_biUnion_le
    exact_mod_cast h1
  calc ((univ.filter fun π : Equiv.Perm (Fin n) => ¬goodPerm G Δ π).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
      ≤ (∑ i ∈ Finset.Icc 1 r, ∑ v : Fin n, ((badPair i v).card : ℝ)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
        div_le_div_of_nonneg_right hcard_union hperm_pos.le
    _ = ∑ i ∈ Finset.Icc 1 r, ∑ v : Fin n,
          ((badPair i v).card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        simp_rw [sum_div]
    _ ≤ ∑ _i ∈ Finset.Icc 1 r, ∑ _v : Fin n,
          Real.exp (-(Δ : ℝ) / (32 * ((Nat.iterLog 1 Δ : ℕ) : ℝ) ^ 2)) :=
        sum_le_sum fun i hi => sum_le_sum fun v _ => hpair_le i hi v
    _ = ((r * n : ℕ) : ℝ) *
          Real.exp (-(Δ : ℝ) / (32 * ((Nat.iterLog 1 Δ : ℕ) : ℝ) ^ 2)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, Nat.card_Icc, nsmul_eq_mul,
          Nat.cast_mul]
        have : r + 1 - 1 = r := by omega
        rw [this]; ring
    _ ≤ (n : ℝ) ^ 2 * Real.exp (-(Δ : ℝ) / (32 * ((Nat.iterLog 1 Δ : ℕ) : ℝ) ^ 2)) := by
        have hrn : ((r * n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : r * n ≤ n * n := Nat.mul_le_mul_right n hr_le_n
          rw [sq]; exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hrn (Real.exp_pos _).le

end Papers.arxiv_2404_19081
