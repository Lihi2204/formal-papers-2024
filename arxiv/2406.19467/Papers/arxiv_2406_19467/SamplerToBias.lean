module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Emanuele Viola, "Resilient
   functions: Optimized, simplified, and generalized", arXiv:2406.19467,
   https://arxiv.org/abs/2406.19467. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19467.Defs
public import Papers.arxiv_2406_19467.JansonBonferroni
public import Papers.arxiv_2406_19467.Resilience
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampler and Design to Small Bias (`sec:sampler-to-bias`, Section 5)

Formalizes Section 5 (`AL_june26.tex`, `arXiv:2406.19467`): Proposition 26 (`prop_small_to_all`),
Remark 27 (`remark_strict_order_necessary`), Propositions 25 & 24 (`prop_expect_Y_le`,
`prop_powers_to_sampler`), Lemmas 22 & 23 (`lem_post_janson`, `lem_max_power_exact`), and
Lemma 20 (`lem_sampler_to_bias_core`, `lem_sampler_to_bias`).
-/

public section

namespace Papers.arxiv_2406_19467

open Finset
open Cslib.BitString
open Cslib.Circuits
open Cslib.Circuits.Boolean
open Cslib.Probability.PMF
open scoped BigOperators

/-! ### Section 5: Sampler and Design to Small Bias (`sec:sampler-to-bias`) -/

/-- The overlap score `Y(i', j', i, j) = σ^(-|S(G(i'), j') ∩ S(G(i), j)|) · 1_{|...| ≠ 0}`
(`AL_june26.tex:921`). -/
noncomputable def overlapScore {u v w : ℕ} (G : Fin u → Fin w → Fin v) (σ : ℝ)
    (i' : Fin u) (j' : Fin v) (i : Fin u) (j : Fin v) : ℝ :=
  if #(shiftedSet (G i') j' ∩ shiftedSet (G i) j) ≠ 0 then
    (σ⁻¹) ^ #(shiftedSet (G i') j' ∩ shiftedSet (G i) j)
  else 0

/-- **Proposition 26 (`prop:small-to-all-new-2`, `AL_june26.tex:1018-1047`)**: for any `1 ≤ k ≤ u`
and any nonnegative `X : Fin u → Fin u → ℝ` with column averages `𝔼 i', X i' i ≤ μ`, the expected
strict-pair sum over a uniform `k`-subset `T ⊆ Fin u` is at most `k^2 · μ`. -/
theorem prop_small_to_all {u k : ℕ} (hk1 : 1 ≤ k) (hku : k ≤ u)
    {X : Fin u → Fin u → ℝ} (hX0 : ∀ i' i, 0 ≤ X i' i)
    {μ : ℝ} (hXmean : ∀ i : Fin u, 𝔼 i' : Fin u, X i' i ≤ μ) :
    𝔼 T ∈ (Finset.univ : Finset (Fin u)).powersetCard k,
        (∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i), X i' i) ≤
      (k : ℝ) ^ 2 * μ := by
  have hu_pos : 0 < u := by omega
  have hμ0 : 0 ≤ μ := (expect_nonneg fun i' _ => hX0 i' ⟨0, hu_pos⟩).trans (hXmean ⟨0, hu_pos⟩)
  rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
  · have hzero : ∀ T ∈ (Finset.univ : Finset (Fin u)).powersetCard 1,
        (∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i), X i' i) = 0 := by
      intro T hT
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT).2
      simp only [Finset.sum_singleton, Finset.filter_singleton, lt_irrefl, ↓reduceIte,
        Finset.sum_empty]
    rw [Finset.expect_congr rfl hzero, Finset.expect_const_zero]
    positivity
  -- Now `2 ≤ k ≤ u`
  set P := (Finset.univ : Finset (Fin u)).powersetCard k
  have hP_card : #P = Nat.choose u k := by simp [P]
  have hP_pos : (0 : ℝ) < #P := by
    rw [hP_card]; exact_mod_cast Nat.choose_pos hku
  let pairs := (Finset.univ : Finset (Fin u × Fin u)).filter fun p => p.1 < p.2
  have hswap :
      ∑ T ∈ P, (∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i), X i' i) =
        ∑ p ∈ pairs, (#(P.filter fun T => p.1 ∈ T ∧ p.2 ∈ T) : ℝ) * X p.1 p.2 := by
    have hT_eq : ∀ T ∈ P,
        (∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i), X i' i) =
          ∑ p ∈ pairs, if p.1 ∈ T ∧ p.2 ∈ T then X p.1 p.2 else 0 := by
      intro T _
      rw [← Finset.sum_filter]
      have hfilt : pairs.filter (fun p => p.1 ∈ T ∧ p.2 ∈ T) =
          (T.sigma fun i => T.filter fun i' => i' < i).map
            ⟨fun q => (q.2, q.1), fun a b h => by
              cases a; cases b; simp only [Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; rfl⟩ := by
        ext ⟨i', i⟩
        simp only [pairs, mem_filter, mem_univ, true_and, mem_map, mem_sigma, Sigma.exists]
        constructor
        · rintro ⟨hlt, hi', hi⟩; exact ⟨i, i', ⟨hi, hi', hlt⟩, rfl⟩
        · rintro ⟨i1, i2, ⟨hi1, hi2, hlt⟩, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨hlt, hi2, hi1⟩
      rw [hfilt, Finset.sum_map, Finset.sum_sigma']
      rfl
    rw [Finset.sum_congr rfl hT_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hpair_card : ∀ p ∈ pairs,
      #(P.filter fun T => p.1 ∈ T ∧ p.2 ∈ T) = Nat.choose (u - 2) (k - 2) := by
    intro ⟨i', i⟩ hp
    have hlt : i' < i := (Finset.mem_filter.mp hp).2
    have hne : i' ≠ i := ne_of_lt hlt
    let rest : Finset (Fin u) := (Finset.univ.erase i').erase i
    have hrest_card : #rest = u - 2 := by
      have hi_mem : i ∈ (Finset.univ : Finset (Fin u)).erase i' :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ i'),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hbij : #(P.filter fun T => i' ∈ T ∧ i ∈ T) = #(rest.powersetCard (k - 2)) := by
      refine Finset.card_bij (fun T _ => (T.erase i').erase i) ?_ ?_ ?_
      · intro T hT
        simp only [P, mem_filter, mem_powersetCard, subset_univ, true_and] at hT
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [rest, mem_erase, mem_univ, and_true] at hx ⊢
          exact ⟨hx.1, hx.2.1⟩
        · have hi_mem : i ∈ T.erase i' := Finset.mem_erase.mpr ⟨hne.symm, hT.2.2⟩
          rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem hT.2.1, hT.1]; omega
      · intro T1 hT1 T2 hT2 hEq
        simp only [P, mem_filter, mem_powersetCard, subset_univ, true_and] at hT1 hT2
        ext x
        by_cases h1 : x = i'
        · subst h1; simp [hT1.2.1, hT2.2.1]
        · by_cases h2 : x = i
          · subst h2; simp [hT1.2.2, hT2.2.2]
          · have : x ∈ (T1.erase i').erase i ↔ x ∈ (T2.erase i').erase i := by rw [hEq]
            simpa [h1, h2] using this
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        have hi'_not : i' ∉ S := fun h => by
          have := hS.1 h; simp [rest] at this
        have hi_not : i ∉ S := fun h => by
          have := hS.1 h; simp [rest] at this
        refine ⟨insert i' (insert i S), ?_, ?_⟩
        · simp only [P, mem_filter, mem_powersetCard, subset_univ, true_and, mem_insert,
            true_or, or_true, and_true]
          rw [Finset.card_insert_of_notMem (by simp [hne, hi'_not]),
            Finset.card_insert_of_notMem hi_not, hS.2]
          omega
        · ext x
          by_cases h1 : x = i'
          · subst h1; simp [hi'_not]
          · by_cases h2 : x = i
            · subst h2; simp [hi_not]
            · simp [h1, h2]
    rw [hbij, Finset.card_powersetCard, hrest_card]
  rw [Finset.expect_eq_sum_div_card, hswap]
  have hsum_eq :
      ∑ p ∈ pairs, (#(P.filter fun T => p.1 ∈ T ∧ p.2 ∈ T) : ℝ) * X p.1 p.2 =
        (Nat.choose (u - 2) (k - 2) : ℝ) * ∑ p ∈ pairs, X p.1 p.2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [hpair_card p hp]
  rw [hsum_eq, hP_card]
  have hsum_pairs_le : ∑ p ∈ pairs, X p.1 p.2 ≤ (u : ℝ) ^ 2 * μ := by
    calc ∑ p ∈ pairs, X p.1 p.2
        ≤ ∑ p : Fin u × Fin u, X p.1 p.2 :=
          Finset.sum_le_univ_sum_of_nonneg fun p => hX0 p.1 p.2
      _ = ∑ i : Fin u, ∑ i' : Fin u, X i' i := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ ≤ ∑ _i : Fin u, ((u : ℝ) * μ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := hXmean i
          rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ (by positivity)] at h
          linarith
      _ = (u : ℝ) ^ 2 * μ := by simp [sq]; ring
  -- Exact identity `C(u - 2, k - 2) * u * (u - 1) = C(u, k) * k * (k - 1)`
  have hchoose_id :
      (Nat.choose (u - 2) (k - 2) : ℝ) * (u : ℝ) * ((u : ℝ) - 1) =
        (Nat.choose u k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) := by
    have hnat : Nat.choose (u - 2) (k - 2) * u * (u - 1) = Nat.choose u k * k * (k - 1) := by
      have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : k - 2 ≤ u - 2)
      have hf2 := Nat.choose_mul_factorial_mul_factorial hku
      have hsub_eq : (u - 2) - (k - 2) = u - k := by omega
      rw [hsub_eq] at hf1
      have huf : Nat.factorial u = u * (u - 1) * Nat.factorial (u - 2) := by
        have h1 : u = (u - 1) + 1 := by omega
        have h2 : u - 1 = (u - 2) + 1 := by omega
        conv_lhs => rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
        rw [← h2, ← h1]; ring
      have hkf : Nat.factorial k = k * (k - 1) * Nat.factorial (k - 2) := by
        have h1 : k = (k - 1) + 1 := by omega
        have h2 : k - 1 = (k - 2) + 1 := by omega
        conv_lhs => rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
        rw [← h2, ← h1]; ring
      have hpos : 0 < Nat.factorial (k - 2) * Nat.factorial (u - k) :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc Nat.choose (u - 2) (k - 2) * u * (u - 1) *
              (Nat.factorial (k - 2) * Nat.factorial (u - k))
          = u * (u - 1) * (Nat.choose (u - 2) (k - 2) * Nat.factorial (k - 2) *
              Nat.factorial (u - k)) := by ring
        _ = u * (u - 1) * Nat.factorial (u - 2) := by rw [hf1]
        _ = Nat.factorial u := huf.symm
        _ = Nat.choose u k * Nat.factorial k * Nat.factorial (u - k) := hf2.symm
        _ = Nat.choose u k * (k * (k - 1) * Nat.factorial (k - 2)) * Nat.factorial (u - k) := by
            rw [hkf]
        _ = Nat.choose u k * k * (k - 1) *
              (Nat.factorial (k - 2) * Nat.factorial (u - k)) := by ring
    have hreal : (Nat.choose (u - 2) (k - 2) : ℝ) * (u : ℝ) * ((u - 1 : ℕ) : ℝ) =
        (Nat.choose u k : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_one] at hreal
  have hratio : (Nat.choose (u - 2) (k - 2) : ℝ) / (Nat.choose u k : ℝ) * (u : ℝ) ^ 2 ≤
      (k : ℝ) ^ 2 := by
    have hch_pos : (0 : ℝ) < Nat.choose u k := by exact_mod_cast Nat.choose_pos hku
    have hu1_pos : (0 : ℝ) < (u : ℝ) - 1 := by
      have : (2 : ℝ) ≤ u := by exact_mod_cast (by omega : 2 ≤ u)
      linarith
    have hku_real : (k : ℝ) ≤ (u : ℝ) := by exact_mod_cast hku
    have hstep : (Nat.choose (u - 2) (k - 2) : ℝ) / (Nat.choose u k : ℝ) * (u : ℝ) ^ 2 =
        (k : ℝ) * ((u : ℝ) * ((k : ℝ) - 1)) / ((u : ℝ) - 1) := by
      field_simp [hch_pos.ne', hu1_pos.ne']
      linarith [hchoose_id]
    rw [hstep, div_le_iff₀ hu1_pos]
    nlinarith
  calc (Nat.choose (u - 2) (k - 2) : ℝ) * (∑ p ∈ pairs, X p.1 p.2) / (Nat.choose u k : ℝ)
      ≤ (Nat.choose (u - 2) (k - 2) : ℝ) * ((u : ℝ) ^ 2 * μ) / (Nat.choose u k : ℝ) := by gcongr
    _ = ((Nat.choose (u - 2) (k - 2) : ℝ) / (Nat.choose u k : ℝ) * (u : ℝ) ^ 2) * μ := by ring
    _ ≤ (k : ℝ) ^ 2 * μ := mul_le_mul_of_nonneg_right hratio hμ0

/-- **Remark 27 (`AL_june26.tex:1048-1058`)**: the strict ordering condition `i' < i` in
Proposition 26 is necessary: for `X(i', i) = u · μ` on the diagonal `i' = i` and `0` elsewhere,
every column has average `μ`, yet the full pair sum over a `k`-subset equals `k · u · μ`. -/
theorem remark_strict_order_necessary {u k : ℕ} (hk1 : 1 ≤ k) (hku : k ≤ u) (μ : ℝ) :
    let X : Fin u → Fin u → ℝ := fun i' i => if i' = i then (u : ℝ) * μ else 0
    (∀ i : Fin u, 𝔼 i' : Fin u, X i' i = μ) ∧
      𝔼 T ∈ (Finset.univ : Finset (Fin u)).powersetCard k,
        (∑ i ∈ T, ∑ i' ∈ T, X i' i) = (k : ℝ) * (u : ℝ) * μ := by
  intro X
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  constructor
  · intro i
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    have hsum : ∑ i' : Fin u, X i' i = (u : ℝ) * μ := by
      rw [Finset.sum_eq_single i]
      · simp [X]
      · intro b _ hb; simp [X, hb]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum, mul_div_cancel_left₀ _ hu_pos.ne']
  · have hconst : ∀ T ∈ (Finset.univ : Finset (Fin u)).powersetCard k,
        (∑ i ∈ T, ∑ i' ∈ T, X i' i) = (k : ℝ) * (u : ℝ) * μ := by
      intro T hT
      have hcard : #T = k := (Finset.mem_powersetCard.mp hT).2
      have hinner : ∀ i ∈ T, ∑ i' ∈ T, X i' i = (u : ℝ) * μ := fun i hi => by
        rw [Finset.sum_eq_single i]
        · simp [X]
        · intro b _ hb; simp [X, hb]
        · intro h; exact absurd hi h
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hcard]
      ring
    rw [Finset.expect_congr rfl hconst]
    have hne : ((Finset.univ : Finset (Fin u)).powersetCard k).Nonempty :=
      Finset.card_pos.mp (by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact Nat.choose_pos hku)
    exact Finset.expect_const hne _

/-- **Proposition 25 (`AL_june26.tex:998-1017`)**: if `G` satisfies `IsSamplerNonzero G σ⁻¹ β c_s`
and `w / v ≤ 1 / (σ⁻¹ · β · ln u)`, then for all `j', j : Fin v` and `i : Fin u`,
`𝔼_{i' ∈ [u]}[overlapScore G σ i' j' i j] ≤ c_s · β · σ⁻¹ · (w / v)`. -/
theorem prop_expect_Y_le {u v w : ℕ} [NeZero v] {G : Fin u → Fin w → Fin v} {σ β c_s : ℝ}
    (hG : IsSamplerNonzero G σ⁻¹ β c_s)
    (hwv : (w : ℝ) / (v : ℝ) ≤ 1 / (σ⁻¹ * β * Real.log (u : ℝ)))
    (j' j : Fin v) (i : Fin u) :
    𝔼 i' : Fin u, overlapScore G σ i' j' i j ≤ c_s * β * σ⁻¹ * ((w : ℝ) / (v : ℝ)) := by
  let f : Fin w → Fin v → Bool := fun k r => decide (shiftedRow r j' = shiftedRow (G i k) j)
  have hcs : ∀ i' : Fin u, coordSum f (G i') = #(shiftedSet (G i') j' ∩ shiftedSet (G i) j) := by
    intro i'
    rw [card_inter_shiftedSet_shiftedSet, coordSum_eq_sum]
    dsimp only [f]
    refine Finset.sum_congr rfl fun k _ => by
      by_cases h : shiftedRow (G i' k) j' = shiftedRow (G i k) j <;> simp [h]
  have hmean : coordMean f = (w : ℝ) / (v : ℝ) := by
    rw [coordMean_eq_sum_card_div]
    congr 1
    have hcol : ∀ k : Fin w, #(Finset.univ.filter fun r : Fin v => f k r = true) = 1 := by
      intro k
      let r0 : Fin v := unshiftedRow j' (shiftedRow (G i k) j)
      have heq : (Finset.univ.filter fun r : Fin v => f k r = true) = {r0} := by
        ext r
        simp only [mem_filter, mem_univ, true_and, mem_singleton, f, decide_eq_true_eq]
        constructor
        · intro h
          have h1 : shiftedRow j' r = shiftedRow (G i k) j := by
            rw [shiftedRow_comm, h]
          have h2 := congrArg (unshiftedRow j') h1
          rwa [unshiftedRow_shiftedRow] at h2
        · intro h
          rw [h]
          have h1 : shiftedRow j' r0 = shiftedRow (G i k) j := shiftedRow_unshiftedRow j' _
          rw [shiftedRow_comm, h1]
      rw [heq, Finset.card_singleton]
    simp [hcol]
  have hsamp := hG f (by rwa [hmean])
  rw [hmean] at hsamp
  have heq : (𝔼 i' : Fin u, overlapScore G σ i' j' i j) =
      𝔼 i' : Fin u, if coordSum f (G i') ≠ 0 then (σ⁻¹) ^ coordSum f (G i') else 0 :=
    expect_congr rfl fun i' _ => by simp only [overlapScore, hcs]
  rwa [heq]

/-- **Proposition 24 (`prop:powers-to-sampler`, `AL_june26.tex:954-966`)**: sharp bound on the
expected pair sum of `overlapScore` over uniform `k`-subsets `T ⊆ [u]`. -/
theorem prop_powers_to_sampler {u v w k : ℕ} [NeZero v] {G : Fin u → Fin w → Fin v} {σ β c_s : ℝ}
    (hσ0 : 0 < σ) (hk1 : 1 ≤ k) (hku : k ≤ u)
    (hG : IsSamplerNonzero G σ⁻¹ β c_s)
    (hwv : (w : ℝ) / (v : ℝ) ≤ 1 / (σ⁻¹ * β * Real.log (u : ℝ)))
    (j' j : Fin v) :
    𝔼 T ∈ (Finset.univ : Finset (Fin u)).powersetCard k,
        (∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i), overlapScore G σ i' j' i j) ≤
      (k : ℝ) ^ 2 * (c_s * β * σ⁻¹ * ((w : ℝ) / (v : ℝ))) :=
  prop_small_to_all hk1 hku
    (fun i' i => by unfold overlapScore; split_ifs <;> positivity)
    (fun i => prop_expect_Y_le hG hwv j' j i)

/-- The Janson dependency parameter `Δ(C_{G(T)})` of the OR of clauses in `T ⊆ Fin u` under `B_σ`,
expressed cleanly via `jansonDelta` on the order-preserving enumeration `T.orderEmbOfFin`. -/
noncomputable def subsetClauses {u v w k : ℕ} (G : Fin u → Fin w → Fin v)
    (T : Finset (Fin u)) (hT : #T = k) : Fin (k * v) → (Fin (v * w) → Bool) → Bool :=
  fun m x =>
    let p := finProdFinEquiv.symm m
    (andTermCircuit (G (T.orderEmbOfFin hT p.1)) p.2).eval Unbounded.interpretation x 0

/-- Variable support of each clause of `subsetClauses`. -/
def subsetClauseSupp {u v w k : ℕ} (G : Fin u → Fin w → Fin v)
    (T : Finset (Fin u)) (hT : #T = k) : Fin (k * v) → Finset (Fin (v * w)) :=
  fun m =>
    let p := finProdFinEquiv.symm m
    shiftedSet (G (T.orderEmbOfFin hT p.1)) p.2

/-- Exact formula for `jansonDelta` of `subsetClauses G T hT` under `bernoulliDist`
(`AL_june26.tex:923-934`). -/
theorem jansonDelta_subsetClauses_eq {u v w k : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (G : Fin u → Fin w → Fin v) (T : Finset (Fin u)) (hT : #T = k) :
    jansonDelta (fun _ : Fin (v * w) => bernoulliBitPMF σ hσ0.le hσ1)
        (subsetClauses G T hT) (subsetClauseSupp G T hT) =
      σ ^ (2 * w) * ∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i),
        ∑ j : Fin v, ∑ j' : Fin v, overlapScore G σ i' j' i j := by
  let emb : Fin k ↪o Fin u := T.orderEmbOfFin hT
  have hemb_mem : ∀ a : Fin k, emb a ∈ T := fun a => Finset.orderEmbOfFin_mem T hT a
  -- Step 1: For any `m', m : Fin (k * v)`, the joint probability `P[C_{m'} ∧ C_m]` equals
  -- `σ ^ #(supp m' ∪ supp m) = σ ^ (2 * w) * σ⁻¹ ^ #(supp m' ∩ supp m)`.
  have hjoint : ∀ m' m : Fin (k * v),
      (∑ x : Fin (v * w) → Bool,
          (bernoulliDist (v * w) σ hσ0.le hσ1 x).toReal *
            if subsetClauses G T hT m' x = true ∧ subsetClauses G T hT m x = true
              then (1 : ℝ) else 0) =
        σ ^ (2 * w) * (σ⁻¹) ^ #(subsetClauseSupp G T hT m' ∩ subsetClauseSupp G T hT m) := by
    intro m' m
    have hiff : ∀ x : Fin (v * w) → Bool,
        (subsetClauses G T hT m' x = true ∧ subsetClauses G T hT m x = true) ↔
          ∀ a ∈ subsetClauseSupp G T hT m' ∪ subsetClauseSupp G T hT m, x a = true := by
      intro x
      simp only [subsetClauses, subsetClauseSupp, eval_andTermCircuit_eq_true_iff,
        Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ a (ha | ha)
        · exact h1 a ha
        · exact h2 a ha
      · intro h
        exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
    have heq :
        (∑ x : Fin (v * w) → Bool,
            (bernoulliDist (v * w) σ hσ0.le hσ1 x).toReal *
              if subsetClauses G T hT m' x = true ∧ subsetClauses G T hT m x = true
                then (1 : ℝ) else 0) =
          ∑ x : Fin (v * w) → Bool,
            (bernoulliDist (v * w) σ hσ0.le hσ1 x).toReal *
              if ∀ a ∈ subsetClauseSupp G T hT m' ∪ subsetClauseSupp G T hT m, x a = true
                then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun x _ => by simp only [hiff x]
    rw [heq, sum_bernoulliDist_all_true hσ0.le hσ1]
    have hcard :
        #(subsetClauseSupp G T hT m' ∪ subsetClauseSupp G T hT m) +
          #(subsetClauseSupp G T hT m' ∩ subsetClauseSupp G T hT m) = 2 * w := by
      rw [Finset.card_union_add_card_inter]
      simp only [subsetClauseSupp, card_shiftedSet]
      omega
    rw [← hcard, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hσ0.ne', one_pow, mul_one]
  -- Step 2: Reindex `Fin (k * v)` by `Fin k × Fin v` via `finProdFinEquiv`
  have hlt_iff : ∀ (a' a : Fin k) (j' j : Fin v),
      finProdFinEquiv (a', j') < finProdFinEquiv (a, j) ↔ a' < a ∨ (a' = a ∧ j' < j) := by
    intro a' a j' j
    simp only [Fin.lt_def, finProdFinEquiv, Equiv.coe_fn_mk]
    have hj' : j'.val < v := j'.isLt
    have hj : j.val < v := j.isLt
    constructor
    · intro h
      by_cases ha : a'.val < a.val
      · exact Or.inl ha
      · have heq : a'.val = a.val := by nlinarith
        refine Or.inr ⟨Fin.ext heq, ?_⟩
        rw [heq] at h; omega
    · rintro (ha | ⟨rfl, hjlt⟩)
      · nlinarith
      · omega
  rw [jansonDelta_eq_sum]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin k × Fin v =>
      ∑ q ∈ (Finset.univ : Finset (Fin k × Fin v)).filter
          (fun q => (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)) ∧
            ¬Disjoint (shiftedSet (G (emb q.1)) q.2) (shiftedSet (G (emb p.1)) p.2)),
        σ ^ (2 * w) * (σ⁻¹) ^ #(shiftedSet (G (emb q.1)) q.2 ∩ shiftedSet (G (emb p.1)) p.2))
    (fun m => by
      have hm_eq : finProdFinEquiv (finProdFinEquiv.symm m) = m :=
        finProdFinEquiv.apply_symm_apply m
      refine Finset.sum_nbij (fun m' => finProdFinEquiv.symm m') ?_ ?_ ?_ ?_
      · intro m' hm'
        simp only [mem_filter, mem_univ, true_and] at hm' ⊢
        obtain ⟨hlt, hnd⟩ := hm'
        rw [← finProdFinEquiv.apply_symm_apply m', ← hm_eq, hlt_iff] at hlt
        exact ⟨hlt, hnd⟩
      · intro m1 _ m2 _ h; exact finProdFinEquiv.symm.injective h
      · intro q hq
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hq
        refine ⟨finProdFinEquiv q, ?_, finProdFinEquiv.symm_apply_apply q⟩
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rw [← hm_eq, hlt_iff]; exact hq.1
        · simpa only [subsetClauseSupp, Equiv.symm_apply_apply] using hq.2
      · intro m' _
        have h := hjoint m' m
        simp only [subsetClauseSupp] at h
        exact h)]
  -- Step 3: When `q.1 = p.1` and `q.2 < p.2`, the two shifted sets are disjoint, so `q.1 < p.1`!
  have hdrop_eq : ∀ p : Fin k × Fin v,
      ((Finset.univ : Finset (Fin k × Fin v)).filter
          (fun q => (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)) ∧
            ¬Disjoint (shiftedSet (G (emb q.1)) q.2) (shiftedSet (G (emb p.1)) p.2))) =
        (Finset.univ : Finset (Fin k × Fin v)).filter
          (fun q => q.1 < p.1 ∧
            ¬Disjoint (shiftedSet (G (emb q.1)) q.2) (shiftedSet (G (emb p.1)) p.2)) := by
    intro p
    ext q
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1 | ⟨hq1, hlt⟩, hnd⟩
      · exact ⟨h1, hnd⟩
      · rw [hq1] at hnd
        exact absurd (disjoint_shiftedSet (G (emb p.1)) (ne_of_lt hlt)) hnd
    · rintro ⟨hlt, hnd⟩
      exact ⟨Or.inl hlt, hnd⟩
  have hrew_lhs :
      (∑ p : Fin k × Fin v, ∑ q ∈ (Finset.univ : Finset (Fin k × Fin v)).filter
          (fun q => (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)) ∧
            ¬Disjoint (shiftedSet (G (emb q.1)) q.2) (shiftedSet (G (emb p.1)) p.2)),
        σ ^ (2 * w) * (σ⁻¹) ^ #(shiftedSet (G (emb q.1)) q.2 ∩ shiftedSet (G (emb p.1)) p.2)) =
      σ ^ (2 * w) * ∑ p : Fin k × Fin v, ∑ q : Fin k × Fin v,
        if q.1 < p.1 ∧ #(shiftedSet (G (emb q.1)) q.2 ∩ shiftedSet (G (emb p.1)) p.2) ≠ 0 then
          (σ⁻¹) ^ #(shiftedSet (G (emb q.1)) q.2 ∩ shiftedSet (G (emb p.1)) p.2) else 0 := by
    simp_rw [hdrop_eq, ← Finset.mul_sum, Finset.sum_filter,
      Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  rw [hrew_lhs]
  congr 1
  -- Rewrite sum over `Fin k × Fin v` to sum over `T` using `emb : Fin k ↪o Fin u`
  have hinner : ∀ p : Fin k × Fin v,
      (∑ q : Fin k × Fin v,
        if q.1 < p.1 ∧ #(shiftedSet (G (emb q.1)) q.2 ∩ shiftedSet (G (emb p.1)) p.2) ≠ 0 then
          (σ⁻¹) ^ #(shiftedSet (G (emb q.1)) q.2 ∩ shiftedSet (G (emb p.1)) p.2) else 0) =
      ∑ a' ∈ (Finset.univ : Finset (Fin k)).filter (fun a' => a' < p.1),
        ∑ j' : Fin v, overlapScore G σ (emb a') j' (emb p.1) p.2 := by
    intro p
    rw [Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a' _ => ?_
    by_cases ha : a' < p.1
    · rw [ite_eq_left ha]
      refine Finset.sum_congr rfl fun j' _ => by simp [overlapScore, ha]
    · rw [ite_eq_right ha]
      exact Finset.sum_eq_zero fun j' _ => by simp [ha]
  simp_rw [hinner, Fintype.sum_prod_type]
  have hswap_j : ∀ a : Fin k,
      (∑ j : Fin v, ∑ a' ∈ (Finset.univ : Finset (Fin k)).filter (fun a' => a' < a),
        ∑ j' : Fin v, overlapScore G σ (emb a') j' (emb a) j) =
      ∑ a' ∈ (Finset.univ : Finset (Fin k)).filter (fun a' => a' < a),
        ∑ j : Fin v, ∑ j' : Fin v, overlapScore G σ (emb a') j' (emb a) j := by
    intro a; exact Finset.sum_comm
  simp_rw [hswap_j]
  -- Transport `Fin k` sums to `T` via the order embedding `emb = T.orderEmbOfFin hT`
  refine Finset.sum_nbij (fun a => emb a) (fun a _ => hemb_mem a)
    (fun _ _ _ _ h => emb.injective h) ?_ ?_
  · intro i hi
    have hrange : Set.range emb = (T : Set (Fin u)) := Finset.range_orderEmbOfFin T hT
    have : i ∈ Set.range emb := hrange.symm ▸ Finset.mem_coe.mpr hi
    obtain ⟨a, rfl⟩ := this
    exact ⟨a, Finset.mem_univ _, rfl⟩
  · intro a _
    refine Finset.sum_nbij (fun a' => emb a') ?_
      (fun _ _ _ _ h => emb.injective h) ?_ (fun _ _ => rfl)
    · intro a' ha'
      simp only [mem_filter, mem_univ, true_and] at ha' ⊢
      exact ⟨hemb_mem a', emb.strictMono ha'⟩
    · intro i' hi'
      simp only [Finset.mem_coe, mem_filter] at hi'
      have hrange : Set.range emb = (T : Set (Fin u)) := Finset.range_orderEmbOfFin T hT
      have : i' ∈ Set.range emb := hrange.symm ▸ Finset.mem_coe.mpr hi'.1
      obtain ⟨a', rfl⟩ := this
      exact ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, emb.lt_iff_lt.mp hi'.2⟩, rfl⟩

/-- **Lemma 22 (`lem:post-janson-1`, `AL_june26.tex:843-853`, `968-991`)**: exact expectation bound
for `Δ(C_{G(T)})` over uniform `k`-subsets `T ⊆ Fin u`. -/
theorem lem_post_janson {u v w k : ℕ} [NeZero v] {G : Fin u → Fin w → Fin v} {σ β c_s : ℝ}
    (hσ0 : 0 < σ) (hk1 : 1 ≤ k) (hku : k ≤ u)
    (hG : IsSamplerNonzero G σ⁻¹ β c_s)
    (hwv : (w : ℝ) / (v : ℝ) ≤ 1 / (σ⁻¹ * β * Real.log (u : ℝ))) :
    𝔼 T ∈ (Finset.univ : Finset (Fin u)).powersetCard k,
        (σ ^ (2 * w) * ∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i),
          ∑ j : Fin v, ∑ j' : Fin v, overlapScore G σ i' j' i j) ≤
      c_s * β * σ⁻¹ * (k : ℝ) ^ 2 * (w : ℝ) * ((v : ℝ) * σ ^ (2 * w)) := by
  have hpull :
      (𝔼 T ∈ (Finset.univ : Finset (Fin u)).powersetCard k,
          (σ ^ (2 * w) * ∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i),
            ∑ j : Fin v, ∑ j' : Fin v, overlapScore G σ i' j' i j)) =
        σ ^ (2 * w) * ∑ j : Fin v, ∑ j' : Fin v,
          𝔼 T ∈ (Finset.univ : Finset (Fin u)).powersetCard k,
            ∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i), overlapScore G σ i' j' i j := by
    rw [← Finset.mul_expect]
    congr 1
    have hinner : ∀ T : Finset (Fin u),
        (∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i),
            ∑ j : Fin v, ∑ j' : Fin v, overlapScore G σ i' j' i j) =
          ∑ j : Fin v, ∑ j' : Fin v,
            ∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i), overlapScore G σ i' j' i j := by
      intro T
      calc _ = ∑ i ∈ T, ∑ j : Fin v, ∑ i' ∈ T.filter (fun i' => i' < i),
                ∑ j' : Fin v, overlapScore G σ i' j' i j :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ j : Fin v, ∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i),
              ∑ j' : Fin v, overlapScore G σ i' j' i j := Finset.sum_comm
        _ = ∑ j : Fin v, ∑ i ∈ T, ∑ j' : Fin v,
              ∑ i' ∈ T.filter (fun i' => i' < i), overlapScore G σ i' j' i j :=
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ j : Fin v, ∑ j' : Fin v, ∑ i ∈ T,
              ∑ i' ∈ T.filter (fun i' => i' < i), overlapScore G σ i' j' i j :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
    simp_rw [hinner, Finset.expect_sum_comm]
  rw [hpull]
  have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_le_sum fun j' (_ : j' ∈ Finset.univ) =>
      prop_powers_to_sampler hσ0 hk1 hku hG hwv j' j
  calc σ ^ (2 * w) * _ ≤ σ ^ (2 * w) *
          ∑ _j : Fin v, ∑ _j' : Fin v, ((k : ℝ) ^ 2 * (c_s * β * σ⁻¹ * ((w : ℝ) / (v : ℝ)))) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg hσ0.le _)
    _ = c_s * β * σ⁻¹ * (k : ℝ) ^ 2 * (w : ℝ) * ((v : ℝ) * σ ^ (2 * w)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
        field_simp [hv_ne]

/-- **Lemma 23 (`cor:max-power`, `AL_june26.tex:855-865`, `941-950`)**, exact non-asymptotic form:
if `G` is a `d`-design (`0 ≤ d ≤ w`), then for every `k`-subset `T ⊆ Fin u`,
`Δ(C_{G(T)}) ≤ (1 / 2) * k^2 * (v * σ^w) * w * σ ^ d` (where `σ ^ d` is real power `Real.rpow`). -/
theorem lem_max_power_exact {u v w k : ℕ} {G : Fin u → Fin w → Fin v} {σ d : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hdes : IsDesign G d)
    (T : Finset (Fin u)) (hT : #T = k) :
    σ ^ (2 * w) * ∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i),
        ∑ j : Fin v, ∑ j' : Fin v, overlapScore G σ i' j' i j ≤
      (1 / 2 : ℝ) * (k : ℝ) ^ 2 * ((v : ℝ) * σ ^ w) * (w : ℝ) * σ ^ d := by
  -- For fixed `i' ≠ i` and `j : Fin v`, at most `w` values of `j'` have non-empty intersection,
  -- and each contributes at most `(σ⁻¹) ^ (w - d) = σ⁻¹ ^ w * σ ^ d`.
  have hinv_ge1 : 1 ≤ σ⁻¹ := one_le_inv₀ hσ0 |>.mpr hσ1
  have hinner_j : ∀ (i' i : Fin u), i' ≠ i → ∀ j : Fin v,
      ∑ j' : Fin v, overlapScore G σ i' j' i j ≤ (w : ℝ) * (σ⁻¹ ^ w * σ ^ d) := by
    intro i' i hne j
    let hit : Finset (Fin v) :=
      Finset.univ.filter fun j' => #(shiftedSet (G i') j' ∩ shiftedSet (G i) j) ≠ 0
    have hsum_hit : ∑ j' : Fin v, overlapScore G σ i' j' i j =
        ∑ j' ∈ hit, (σ⁻¹) ^ #(shiftedSet (G i') j' ∩ shiftedSet (G i) j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j' _ => rfl
    rw [hsum_hit]
    have hhit_card : #hit ≤ w := by
      have hsub : hit ⊆ (shiftedSet (G i) j).image (fun a =>
          unshiftedRow (G i' (finProdFinEquiv.symm a).2) (finProdFinEquiv.symm a).1) := by
        intro j' hj'
        have hpos : 0 < #(shiftedSet (G i') j' ∩ shiftedSet (G i) j) :=
          Nat.pos_of_ne_zero (Finset.mem_filter.mp hj').2
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
        rw [Finset.mem_image]
        refine ⟨a, ha2, ?_⟩
        obtain ⟨⟨r, col⟩, rfl⟩ := finProdFinEquiv.surjective a
        rw [mem_shiftedSet_iff] at ha1
        simp [ha1, unshiftedRow_shiftedRow]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [card_shiftedSet]))
    have hterm : ∀ j' ∈ hit,
        (σ⁻¹) ^ #(shiftedSet (G i') j' ∩ shiftedSet (G i) j) ≤ σ⁻¹ ^ w * σ ^ d := by
      intro j' _
      have hle := hdes i' i j' j (fun h => hne (congrArg Prod.fst h))
      have hpow_eq : (σ⁻¹) ^ #(shiftedSet (G i') j' ∩ shiftedSet (G i) j) =
          (σ⁻¹) ^ (#(shiftedSet (G i') j' ∩ shiftedSet (G i) j) : ℝ) :=
        (Real.rpow_natCast _ _).symm
      rw [hpow_eq]
      calc (σ⁻¹) ^ (#(shiftedSet (G i') j' ∩ shiftedSet (G i) j) : ℝ)
          ≤ (σ⁻¹) ^ ((w : ℝ) - d) := Real.rpow_le_rpow_of_exponent_le hinv_ge1 hle
        _ = (σ⁻¹) ^ (w : ℝ) * (σ⁻¹) ^ (-d) := by
            rw [sub_eq_add_neg, Real.rpow_add (by positivity)]
        _ = σ⁻¹ ^ w * σ ^ d := by
            rw [Real.rpow_natCast, Real.rpow_neg (by positivity), Real.inv_rpow hσ0.le, inv_inv]
    calc ∑ j' ∈ hit, (σ⁻¹) ^ #(shiftedSet (G i') j' ∩ shiftedSet (G i) j)
        ≤ ∑ _j' ∈ hit, (σ⁻¹ ^ w * σ ^ d) := Finset.sum_le_sum hterm
      _ = (#hit : ℝ) * (σ⁻¹ ^ w * σ ^ d) := by simp
      _ ≤ (w : ℝ) * (σ⁻¹ ^ w * σ ^ d) := by gcongr
  -- Count ordered pairs `i' < i` in `T`: exactly `k * (k - 1) / 2 ≤ k^2 / 2`
  have hpairs_le :
      (∑ i ∈ T, ∑ _i' ∈ T.filter (fun i' => i' < i), (1 : ℝ)) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 := by
    have h2 : 2 * (∑ i ∈ T, ∑ _i' ∈ T.filter (fun i' => i' < i), (1 : ℝ)) ≤ (k : ℝ) ^ 2 := by
      have hnat : 2 * ∑ i ∈ T, #(T.filter fun i' => i' < i) ≤ k * k := by
        have hdiag : (∑ i ∈ T, #(T.filter fun i' => i' < i)) +
            (∑ i ∈ T, #(T.filter fun i' => i < i')) ≤ k * k := by
          rw [← Finset.sum_add_distrib]
          calc ∑ i ∈ T, (#(T.filter fun i' => i' < i) + #(T.filter fun i' => i < i'))
              ≤ ∑ _i ∈ T, #T := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hdisj : Disjoint (T.filter fun i' => i' < i) (T.filter fun i' => i < i') :=
                  Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
                rw [← Finset.card_union_of_disjoint hdisj]
                exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
                  (Finset.filter_subset _ _))
            _ = k * k := by simp [hT]
        have hsymm : ∑ i ∈ T, #(T.filter fun i' => i < i') =
            ∑ i ∈ T, #(T.filter fun i' => i' < i) := by
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
        omega
      have hreal : (2 * ∑ i ∈ T, #(T.filter fun i' => i' < i) : ℝ) ≤ (k : ℝ) * (k : ℝ) := by
        exact_mod_cast hnat
      simpa [sq] using hreal
    linarith
  have hsum_le :
      (∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i),
          ∑ j : Fin v, ∑ j' : Fin v, overlapScore G σ i' j' i j) ≤
        ((1 / 2 : ℝ) * (k : ℝ) ^ 2) * ((v : ℝ) * ((w : ℝ) * (σ⁻¹ ^ w * σ ^ d))) := by
    calc _ ≤ ∑ i ∈ T, ∑ _i' ∈ T.filter (fun i' => i' < i),
              ∑ _j : Fin v, ((w : ℝ) * (σ⁻¹ ^ w * σ ^ d)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' hi' =>
              Finset.sum_le_sum fun j _ => hinner_j i' i (ne_of_lt (Finset.mem_filter.mp hi').2) j
      _ = (∑ i ∈ T, ∑ _i' ∈ T.filter (fun i' => i' < i), (1 : ℝ)) *
            ((v : ℝ) * ((w : ℝ) * (σ⁻¹ ^ w * σ ^ d))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.sum_mul, mul_one]
      _ ≤ ((1 / 2 : ℝ) * (k : ℝ) ^ 2) * ((v : ℝ) * ((w : ℝ) * (σ⁻¹ ^ w * σ ^ d))) := by
            refine mul_le_mul_of_nonneg_right hpairs_le ?_
            have : 0 ≤ σ ^ d := Real.rpow_nonneg hσ0.le d
            positivity
  have hσ_cancel : σ ^ (2 * w) * σ⁻¹ ^ w = σ ^ w := by
    rw [two_mul, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hσ0.ne', one_pow, mul_one]
  calc σ ^ (2 * w) * _
      ≤ σ ^ (2 * w) * (((1 / 2 : ℝ) * (k : ℝ) ^ 2) * ((v : ℝ) * ((w : ℝ) * (σ⁻¹ ^ w * σ ^ d)))) :=
        mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hσ0.le _)
    _ = (1 / 2 : ℝ) * (k : ℝ) ^ 2 * ((v : ℝ) * (σ ^ (2 * w) * σ⁻¹ ^ w)) * (w : ℝ) * σ ^ d := by
        ring
    _ = (1 / 2 : ℝ) * (k : ℝ) ^ 2 * ((v : ℝ) * σ ^ w) * (w : ℝ) * σ ^ d := by rw [hσ_cancel]

/-- **Lemma 20 (`lem:sampler-to-bias-1`, `AL_june26.tex:470-476`, `869-917`)**, exact non-asymptotic
core form: given uniform expectation bound `μ_Δ` and uniform maximum bound `M_Δ` on `Δ(C_{G(T)})`
for all `1 ≤ k ≤ K` (with `K` odd, `1 ≤ K ≤ u`) and `σ^w ≤ 1/2`,
`|𝔼[C_G(B_σ)] - targetBias u v w σ| ≤ δ · exp (u p) + (1 + δ) · (u p)^K / K!`
where `p = tribeZeroProb v w σ` and `δ = 2 · μ_Δ · exp (2 · M_Δ)`. -/
theorem lem_sampler_to_bias_core {u v w K : ℕ} {G : Fin u → Fin w → Fin v} {σ μ_Δ M_Δ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hσw_half : σ ^ w ≤ 1 / 2)
    (hKodd : Odd K) (hKu : K ≤ u) (hμ0 : 0 ≤ μ_Δ) (hM0 : 0 ≤ M_Δ)
    (hmean_Δ : ∀ k : ℕ, 1 ≤ k → k ≤ K →
      𝔼 T ∈ (Finset.univ : Finset (Fin u)).powersetCard k,
          (σ ^ (2 * w) * ∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i),
            ∑ j : Fin v, ∑ j' : Fin v, overlapScore G σ i' j' i j) ≤ μ_Δ)
    (hmax_Δ : ∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ T ∈ (Finset.univ : Finset (Fin u)).powersetCard k,
      σ ^ (2 * w) * ∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i),
        ∑ j : Fin v, ∑ j' : Fin v, overlapScore G σ i' j' i j ≤ M_Δ) :
    let p := tribeZeroProb v w σ
    let δ := 2 * μ_Δ * Real.exp (2 * M_Δ)
    |bernoulliAverage σ (fun x => if alFun G x = true then (1 : ℝ) else 0) -
        targetBias u v w σ| ≤
      δ * Real.exp ((u : ℝ) * p) + (1 + δ) * ((u : ℝ) * p) ^ K / (Nat.factorial K : ℝ) := by
  intro p δ
  have hp0 : 0 ≤ p := pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hσ0.le hσ1)) v
  have hp1 : p ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ hσ0.le hσ1)) (by linarith [pow_nonneg hσ0.le w])
  have hδ0 : 0 ≤ δ := by positivity
  let D := bernoulliDist (v * w) σ hσ0.le hσ1
  let Z : Fin u → (Fin (v * w) → Bool) → Bool := fun i x => !(subFun (G i) x)
  -- Step 1: Relate `1 - 𝔼[C_G]` to `P[⋁_i Z_i = true]`
  have h1sub_CG :
      1 - bernoulliAverage σ (fun x => if alFun G x = true then (1 : ℝ) else 0) =
        ∑ x : Fin (v * w) → Bool, (D x).toReal *
          if ∃ i : Fin u, Z i x = true then (1 : ℝ) else 0 := by
    rw [← sum_bernoulliDist_mul hσ0.le hσ1]
    have hadd :
        (∑ x, (D x).toReal * if alFun G x = true then (1 : ℝ) else 0) +
        (∑ x, (D x).toReal * if ∃ i : Fin u, Z i x = true then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ x,
          (D x).toReal * (if alFun G x = true then (1 : ℝ) else 0) +
          (D x).toReal * (if ∃ i : Fin u, Z i x = true then (1 : ℝ) else 0) = (D x).toReal := by
        intro x
        have hiff : alFun G x = true ↔ ¬∃ i : Fin u, Z i x = true := by
          rw [alFun_eq_true_iff]
          simp only [Z, Bool.not_eq_true', not_exists]
          refine forall_congr' fun i => by cases subFun (G i) x <;> simp
        by_cases h : alFun G x = true
        · rw [ite_eq_left h, ite_eq_right (hiff.mp h)]; ring
        · have h' : ∃ i : Fin u, Z i x = true := by tauto
          rw [ite_eq_right h, ite_eq_left h']; ring
      simp_rw [hpt]
      exact Cslib.Probability.PMF.sum_toReal D
    linarith
  -- Step 2: Apply `prop_bonferroni` to `Z` under `D` AND to independent `Ber(p)` variables
  have hbonf_G := prop_bonferroni D Z hKodd
  rw [← h1sub_CG] at hbonf_G
  let D_ind := bernoulliDist u p hp0 hp1
  let Z_ind : Fin u → (Fin u → Bool) → Bool := fun i x => x i
  have hbonf_ind := prop_bonferroni D_ind Z_ind hKodd
  have hind_or :
      (∑ x : Fin u → Bool, (D_ind x).toReal *
          if ∃ i : Fin u, Z_ind i x = true then (1 : ℝ) else 0) = 1 - targetBias u v w σ := by
    have hadd :
        (∑ x : Fin u → Bool, (D_ind x).toReal *
            if ∃ i : Fin u, Z_ind i x = true then (1 : ℝ) else 0) +
        (∑ x : Fin u → Bool, (D_ind x).toReal *
            if ∀ i : Fin u, x i = false then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ x : Fin u → Bool,
          (D_ind x).toReal * (if ∃ i : Fin u, Z_ind i x = true then (1 : ℝ) else 0) +
          (D_ind x).toReal * (if ∀ i : Fin u, x i = false then (1 : ℝ) else 0) =
            (D_ind x).toReal := by
        intro x
        have hiff : (∃ i : Fin u, Z_ind i x = true) ↔ ¬∀ i : Fin u, x i = false := by
          simp only [Z_ind, not_forall, Bool.eq_false_iff, not_not]
        by_cases h : ∀ i : Fin u, x i = false
        · rw [ite_eq_left h, ite_eq_right (by tauto)]; ring
        · rw [ite_eq_right h, ite_eq_left (hiff.mpr h)]; ring
      simp_rw [hpt]
      exact Cslib.Probability.PMF.sum_toReal D_ind
    have hall_false :
        (∑ x : Fin u → Bool, (D_ind x).toReal *
            if ∀ i : Fin u, x i = false then (1 : ℝ) else 0) = targetBias u v w σ := by
      rw [Finset.sum_eq_single (fun _ => false)]
      · rw [targetBias_eq_pow]
        simp only [implies_true, ↓reduceIte, mul_one, D_ind, bernoulliDist_apply_toReal,
          bernoulliWeight, Bool.false_eq_true, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, p]
      · intro x _ hx
        have hnot : ¬∀ i : Fin u, x i = false := fun h => hx (funext h)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  have hind_Sk : ∀ k : ℕ, bonferroniSum D_ind Z_ind k = (Nat.choose u k : ℝ) * p ^ k := by
    intro k
    rw [bonferroniSum_eq_sum]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin u)).powersetCard k,
        (∑ x : Fin u → Bool, (D_ind x).toReal *
            if ∀ i ∈ S, Z_ind i x = true then (1 : ℝ) else 0) = p ^ k := by
      intro S hS
      have hcard : #S = k := (Finset.mem_powersetCard.mp hS).2
      have h := sum_bernoulliDist_all_true hp0 hp1 S
      rwa [hcard] at h
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hind_or] at hbonf_ind
  simp_rw [hind_Sk] at hbonf_ind
  -- Step 3: For every `1 ≤ k ≤ K`, sandwich `bonferroniSum D Z k` using `prop_janson`!
  have hSk_sandwich : ∀ k : ℕ, 1 ≤ k → k ≤ K →
      (Nat.choose u k : ℝ) * p ^ k ≤ bonferroniSum D Z k ∧
      bonferroniSum D Z k ≤ (Nat.choose u k : ℝ) * p ^ k * (1 + δ) := by
    intro k hk1 hkK
    -- Apply `prop_janson` to every `T` of size `k`
    have hperT : ∀ T ∈ (Finset.univ : Finset (Fin u)).powersetCard k,
        p ^ k ≤ (∑ x, (D x).toReal * if ∀ i ∈ T, Z i x = true then (1 : ℝ) else 0) ∧
        (∑ x, (D x).toReal * if ∀ i ∈ T, Z i x = true then (1 : ℝ) else 0) ≤
          p ^ k * (1 + 2 * Real.exp (2 * M_Δ) *
            (σ ^ (2 * w) * ∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i),
              ∑ j : Fin v, ∑ j' : Fin v, overlapScore G σ i' j' i j)) := by
      intro T hT
      have hTcard : #T = k := (Finset.mem_powersetCard.mp hT).2
      let C := subsetClauses G T hTcard
      let supp := subsetClauseSupp G T hTcard
      have hmono : ∀ m : Fin (k * v), Monotone (C m) := fun m => by
        exact (isMonotoneUnbounded_oneGate (Unbounded.Op.and w) _ (by simp)).monotone 0
      have hdep : ∀ m : Fin (k * v), DependsOn (C m) (supp m : Set (Fin (v * w))) := by
        intro m x1 x2 hxy
        have hiff : C m x1 = true ↔ C m x2 = true := by
          simp only [C, subsetClauses, eval_andTermCircuit_eq_true_iff]
          exact forall₂_congr fun a ha => by rw [hxy a ha]
        cases h1 : C m x1 <;> cases h2 : C m x2 <;> simp_all
      have hclause_prob : ∀ m : Fin (k * v),
          (∑ x, (D x).toReal * if C m x = false then (1 : ℝ) else 0) = 1 - σ ^ w := by
        intro m
        have hadd :
            (∑ x, (D x).toReal * if C m x = false then (1 : ℝ) else 0) +
            (∑ x, (D x).toReal * if C m x = true then (1 : ℝ) else 0) = 1 := by
          rw [← Finset.sum_add_distrib]
          have hpt : ∀ x, (D x).toReal * (if C m x = false then (1 : ℝ) else 0) +
              (D x).toReal * (if C m x = true then (1 : ℝ) else 0) = (D x).toReal := fun x => by
            cases C m x <;> simp
          simp_rw [hpt]
          exact Cslib.Probability.PMF.sum_toReal D
        have htrue : (∑ x, (D x).toReal * if C m x = true then (1 : ℝ) else 0) = σ ^ w := by
          have heq : (∑ x, (D x).toReal * if C m x = true then (1 : ℝ) else 0) =
              ∑ x, (D x).toReal * if ∀ a ∈ supp m, x a = true then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun x _ => by
              simp only [C, supp, subsetClauses, subsetClauseSupp, eval_andTermCircuit_eq_true_iff]
          rw [heq, sum_bernoulliDist_all_true hσ0.le hσ1]
          simp only [supp, subsetClauseSupp, card_shiftedSet]
        linarith
      have hhalf : ∀ m : Fin (k * v),
          (1 / 2 : ℝ) ≤ ∑ x, (D x).toReal * if C m x = false then (1 : ℝ) else 0 := fun m => by
        rw [hclause_prob m]; linarith
      have hjanson := prop_janson (fun _ : Fin (v * w) => bernoulliBitPMF σ hσ0.le hσ1)
        C supp hmono hdep hhalf
      have hprod_eq :
          (∏ m : Fin (k * v), ∑ x, (D x).toReal * if C m x = false then (1 : ℝ) else 0) =
            p ^ k := by
        simp_rw [hclause_prob]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul']
        rfl
      have hevent_eq :
          (∑ x, (D x).toReal * if ∀ m : Fin (k * v), C m x = false then (1 : ℝ) else 0) =
            ∑ x, (D x).toReal * if ∀ i ∈ T, Z i x = true then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        have hiff : (∀ m : Fin (k * v), C m x = false) ↔ ∀ i ∈ T, Z i x = true := by
          constructor
          · intro hall i hi
            have hrange : Set.range (T.orderEmbOfFin hTcard) = (T : Set (Fin u)) :=
              Finset.range_orderEmbOfFin T hTcard
            obtain ⟨a, rfl⟩ : i ∈ Set.range (T.orderEmbOfFin hTcard) :=
              hrange.symm ▸ Finset.mem_coe.mpr hi
            simp only [Z, Bool.not_eq_true', subFun_eq_false_iff]
            intro j
            have hm := hall (finProdFinEquiv (a, j))
            simp only [C, subsetClauses, Equiv.symm_apply_apply, eval_andTermCircuit,
              decide_eq_false_iff_not] at hm
            exact hm
          · intro hall m
            set q := finProdFinEquiv.symm m
            have hi := hall _ (Finset.orderEmbOfFin_mem T hTcard q.1)
            simp only [Z, Bool.not_eq_true', subFun_eq_false_iff] at hi
            simp only [C, subsetClauses, eval_andTermCircuit, decide_eq_false_iff_not]
            exact hi q.2
        simp only [hiff]
      change ((∏ m : Fin (k * v), ∑ x, (D x).toReal * if C m x = false then (1 : ℝ) else 0) ≤
          ∑ x, (D x).toReal * if ∀ m : Fin (k * v), C m x = false then (1 : ℝ) else 0) ∧
        (∑ x, (D x).toReal * if ∀ m : Fin (k * v), C m x = false then (1 : ℝ) else 0) ≤
          (∏ m : Fin (k * v), ∑ x, (D x).toReal * if C m x = false then (1 : ℝ) else 0) * _
        at hjanson
      rw [hprod_eq, hevent_eq] at hjanson
      refine ⟨hjanson.1, hjanson.2.trans ?_⟩
      set Δ := jansonDelta (fun _ : Fin (v * w) => bernoulliBitPMF σ hσ0.le hσ1) C supp
      have hΔ_eq : Δ = σ ^ (2 * w) * ∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i),
          ∑ j : Fin v, ∑ j' : Fin v, overlapScore G σ i' j' i j :=
        jansonDelta_subsetClauses_eq hσ0 hσ1 G T hTcard
      have hΔ_nn : 0 ≤ Δ := jansonDelta_nonneg _ C supp
      have hΔ_le : Δ ≤ M_Δ := hΔ_eq ▸ hmax_Δ k hk1 hkK T hT
      have hseries :
          ∑ ℓ ∈ Finset.Icc 1 (k * v), (2 : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) * Δ ^ ℓ ≤
            2 * Real.exp (2 * M_Δ) * Δ := by
        have hterm_le : ∀ ℓ ∈ Finset.Icc 1 (k * v),
            (2 : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) * Δ ^ ℓ ≤
              (2 * Δ) * ((2 * M_Δ) ^ (ℓ - 1) / (Nat.factorial (ℓ - 1) : ℝ)) := by
          intro ℓ hℓ
          have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
          have hpow2 : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hℓ1, pow_succ']
          have hpowΔ : Δ ^ ℓ = Δ * Δ ^ (ℓ - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hℓ1, pow_succ']
          have hfac_ge : (Nat.factorial (ℓ - 1) : ℝ) ≤ (Nat.factorial ℓ : ℝ) := by
            have : Nat.factorial (ℓ - 1) ≤ Nat.factorial ℓ :=
              Nat.factorial_le (Nat.sub_le ℓ 1)
            exact_mod_cast this
          have hfac_pos : (0 : ℝ) < Nat.factorial (ℓ - 1) :=
            Nat.cast_pos.mpr (Nat.factorial_pos _)
          calc (2 : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) * Δ ^ ℓ
              = (2 * Δ) * ((2 : ℝ) ^ (ℓ - 1) * Δ ^ (ℓ - 1) / (Nat.factorial ℓ : ℝ)) := by
                rw [hpow2, hpowΔ]; ring
            _ ≤ (2 * Δ) * ((2 : ℝ) ^ (ℓ - 1) * M_Δ ^ (ℓ - 1) / (Nat.factorial (ℓ - 1) : ℝ)) := by
                gcongr
            _ = (2 * Δ) * ((2 * M_Δ) ^ (ℓ - 1) / (Nat.factorial (ℓ - 1) : ℝ)) := by
                rw [mul_pow]
        calc ∑ ℓ ∈ Finset.Icc 1 (k * v), (2 : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) * Δ ^ ℓ
            ≤ ∑ ℓ ∈ Finset.Icc 1 (k * v),
                (2 * Δ) * ((2 * M_Δ) ^ (ℓ - 1) / (Nat.factorial (ℓ - 1) : ℝ)) :=
              Finset.sum_le_sum hterm_le
          _ = (2 * Δ) * ∑ ℓ ∈ Finset.Icc 1 (k * v),
                (2 * M_Δ) ^ (ℓ - 1) / (Nat.factorial (ℓ - 1) : ℝ) := (Finset.mul_sum _ _ _).symm
          _ = (2 * Δ) * ∑ m ∈ Finset.range (k * v),
                (2 * M_Δ) ^ m / (Nat.factorial m : ℝ) := by
              congr 1
              refine Finset.sum_nbij (fun ℓ => ℓ - 1) ?_ ?_ ?_ ?_
              · intro ℓ hℓ; simp only [mem_Icc, mem_range] at hℓ ⊢; omega
              · intro a ha b hb h
                dsimp only at h; simp only [Finset.mem_coe, mem_Icc] at ha hb; omega
              · intro m hm; simp only [Finset.mem_coe, mem_range] at hm
                exact ⟨m + 1, by simp only [Finset.mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
              · intro _ _; rfl
          _ ≤ (2 * Δ) * Real.exp (2 * M_Δ) :=
              mul_le_mul_of_nonneg_left
                (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)
          _ = 2 * Real.exp (2 * M_Δ) * Δ := by ring
      rw [← hΔ_eq]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hseries 1) (pow_nonneg hp0 k)
    -- Sum `hperT` over `T ∈ univ.powersetCard k`
    constructor
    · calc (Nat.choose u k : ℝ) * p ^ k
          = ∑ _T ∈ (Finset.univ : Finset (Fin u)).powersetCard k, p ^ k := by simp
        _ ≤ bonferroniSum D Z k := Finset.sum_le_sum fun T hT => (hperT T hT).1
    · set P := (Finset.univ : Finset (Fin u)).powersetCard k
      have hP_card : (#P : ℝ) = (Nat.choose u k : ℝ) := by simp [P]
      have hsum_Δ :
          (∑ T ∈ P, σ ^ (2 * w) * ∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i),
              ∑ j : Fin v, ∑ j' : Fin v, overlapScore G σ i' j' i j) ≤
            (Nat.choose u k : ℝ) * μ_Δ := by
        have h := hmean_Δ k hk1 hkK
        rw [Finset.expect_eq_sum_div_card] at h
        have hP_pos : (0 : ℝ) < #P := by
          rw [hP_card]; exact_mod_cast Nat.choose_pos (hkK.trans hKu)
        rw [div_le_iff₀ hP_pos, hP_card] at h
        linarith
      calc bonferroniSum D Z k
          ≤ ∑ T ∈ P, p ^ k * (1 + 2 * Real.exp (2 * M_Δ) *
              (σ ^ (2 * w) * ∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i),
                ∑ j : Fin v, ∑ j' : Fin v, overlapScore G σ i' j' i j)) :=
            Finset.sum_le_sum fun T hT => (hperT T hT).2
        _ = p ^ k * (#P + 2 * Real.exp (2 * M_Δ) *
              ∑ T ∈ P, σ ^ (2 * w) * ∑ i ∈ T, ∑ i' ∈ T.filter (fun i' => i' < i),
                ∑ j : Fin v, ∑ j' : Fin v, overlapScore G σ i' j' i j) := by
            simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              mul_one]
        _ ≤ p ^ k * ((Nat.choose u k : ℝ) +
              2 * Real.exp (2 * M_Δ) * ((Nat.choose u k : ℝ) * μ_Δ)) := by
            rw [hP_card]
            gcongr
        _ = (Nat.choose u k : ℝ) * p ^ k * (1 + δ) := by simp only [δ]; ring
  -- Step 4: Triangle inequality between `hbonf_G` and `hbonf_ind`
  set A : ℝ := ∑ k ∈ Finset.Ico 1 K, (-1 : ℝ) ^ (k - 1) * bonferroniSum D Z k
  set B : ℝ := ∑ k ∈ Finset.Ico 1 K, (-1 : ℝ) ^ (k - 1) * ((Nat.choose u k : ℝ) * p ^ k)
  have hAB : |A - B| ≤ δ * Real.exp ((u : ℝ) * p) := by
    have hdiff_eq : A - B = ∑ k ∈ Finset.Ico 1 K,
        (-1 : ℝ) ^ (k - 1) * (bonferroniSum D Z k - (Nat.choose u k : ℝ) * p ^ k) := by
      simp only [A, B, ← Finset.sum_sub_distrib, ← mul_sub]
    have habs :
        |∑ k ∈ Finset.Ico 1 K,
            (-1 : ℝ) ^ (k - 1) * (bonferroniSum D Z k - (Nat.choose u k : ℝ) * p ^ k)| ≤
          ∑ k ∈ Finset.Ico 1 K, δ * ((Nat.choose u k : ℝ) * p ^ k) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkK : k ≤ K := le_of_lt (Finset.mem_Ico.mp hk).2
      obtain ⟨hlo, hhi⟩ := hSk_sandwich k hk1 hkK
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith
    have hsum_binom : ∑ k ∈ Finset.Ico 1 K, (Nat.choose u k : ℝ) * p ^ k ≤ (1 + p) ^ u := by
      have hsub : Finset.Ico 1 K ⊆ Finset.range (u + 1) := fun k hk =>
        Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega)
      calc ∑ k ∈ Finset.Ico 1 K, (Nat.choose u k : ℝ) * p ^ k
          ≤ ∑ k ∈ Finset.range (u + 1), (Nat.choose u k : ℝ) * p ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (1 + p) ^ u := by
            rw [add_comm 1 p, add_pow]
            refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
    have h1p_exp : (1 + p) ^ u ≤ Real.exp ((u : ℝ) * p) := by
      calc (1 + p) ^ u ≤ (Real.exp p) ^ u :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp p]) u
        _ = Real.exp ((u : ℝ) * p) := by rw [← Real.exp_nat_mul]
    calc |A - B| = |∑ k ∈ Finset.Ico 1 K,
            (-1 : ℝ) ^ (k - 1) * (bonferroniSum D Z k - (Nat.choose u k : ℝ) * p ^ k)| := by
          rw [hdiff_eq]
      _ ≤ ∑ k ∈ Finset.Ico 1 K, δ * ((Nat.choose u k : ℝ) * p ^ k) := habs
      _ = δ * ∑ k ∈ Finset.Ico 1 K, (Nat.choose u k : ℝ) * p ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ δ * Real.exp ((u : ℝ) * p) := mul_le_mul_of_nonneg_left (hsum_binom.trans h1p_exp) hδ0
  have hK1 : 1 ≤ K := by obtain ⟨r, rfl⟩ := hKodd; omega
  have hSK_ub : bonferroniSum D Z K ≤ (1 + δ) * ((u : ℝ) * p) ^ K / (Nat.factorial K : ℝ) := by
    obtain ⟨_, hhi⟩ := hSk_sandwich K hK1 le_rfl
    have hchoose : (Nat.choose u K : ℝ) * (Nat.factorial K : ℝ) ≤ (u : ℝ) ^ K := by
      have hnat : Nat.factorial K * Nat.choose u K = Nat.descFactorial u K :=
        (Nat.descFactorial_eq_factorial_mul_choose u K).symm
      rw [mul_comm]
      exact_mod_cast hnat.symm ▸ Nat.descFactorial_le_pow u K
    have hfac_pos : (0 : ℝ) < Nat.factorial K := Nat.cast_pos.mpr (Nat.factorial_pos K)
    have hch_div : (Nat.choose u K : ℝ) ≤ (u : ℝ) ^ K / (Nat.factorial K : ℝ) := by
      rw [le_div_iff₀ hfac_pos]; exact hchoose
    calc bonferroniSum D Z K ≤ (Nat.choose u K : ℝ) * p ^ K * (1 + δ) := hhi
      _ ≤ ((u : ℝ) ^ K / (Nat.factorial K : ℝ)) * p ^ K * (1 + δ) := by gcongr
      _ = (1 + δ) * ((u : ℝ) * p) ^ K / (Nat.factorial K : ℝ) := by rw [mul_pow]; ring
  have hindK_ub :
      (Nat.choose u K : ℝ) * p ^ K ≤ (1 + δ) * ((u : ℝ) * p) ^ K / (Nat.factorial K : ℝ) :=
    (hSk_sandwich K hK1 le_rfl).1.trans hSK_ub
  have hdiff_abs :
      |bernoulliAverage σ (fun x => if alFun G x = true then (1 : ℝ) else 0) - targetBias u v w σ| =
        |(1 - bernoulliAverage σ (fun x => if alFun G x = true then (1 : ℝ) else 0)) -
          (1 - targetBias u v w σ)| := by
    rw [show (1 - bernoulliAverage σ (fun x => if alFun G x = true then (1 : ℝ) else 0)) -
        (1 - targetBias u v w σ) =
        -(bernoulliAverage σ (fun x => if alFun G x = true then (1 : ℝ) else 0) -
          targetBias u v w σ) by ring, abs_neg]
  rw [hdiff_abs, abs_le]
  have hAB' := abs_le.mp hAB
  constructor <;>
    linarith [hbonf_G.1, hbonf_G.2, hbonf_ind.1, hbonf_ind.2, hSK_ub, hindK_ub, hAB'.1, hAB'.2]

/-- **Lemma 20 (`lem:sampler-to-bias-1`, `AL_june26.tex:470-476`, `869-917`)**: combining
Bonferroni, tightened Janson, Lemma 22 (`lem_post_janson`), and Lemma 23 (`lem_max_power_exact`):
if `G : [u] → [v]^w` satisfies `IsSamplerNonzero G σ⁻¹ β c_s` and `IsDesign G d`, then for any
odd `K` (`1 ≤ K ≤ u`) with `σ^w ≤ 1/2` and `w / v ≤ 1 / (σ⁻¹ β ln u)`, letting
`μ_Δ = c_s β σ⁻¹ K^2 w (v σ^(2w))` and `M_Δ = (1/2) K^2 (v σ^w) w σ^d`, we have
`|𝔼[C_G(B_σ)] - targetBias u v w σ| ≤ δ · exp(u p) + (1 + δ) · (u p)^K / K!`
where `δ = 2 μ_Δ exp (2 M_Δ)`. -/
theorem lem_sampler_to_bias {u v w K : ℕ} [NeZero v] {G : Fin u → Fin w → Fin v}
    {σ β c_s d : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hσw_half : σ ^ w ≤ 1 / 2)
    (hβ0 : 0 ≤ β) (hcs0 : 0 ≤ c_s)
    (hKodd : Odd K) (hKu : K ≤ u)
    (hG : IsSamplerNonzero G σ⁻¹ β c_s) (hdes : IsDesign G d)
    (hwv : (w : ℝ) / (v : ℝ) ≤ 1 / (σ⁻¹ * β * Real.log (u : ℝ))) :
    let p := tribeZeroProb v w σ
    let μ_Δ := c_s * β * σ⁻¹ * (K : ℝ) ^ 2 * (w : ℝ) * ((v : ℝ) * σ ^ (2 * w))
    let M_Δ := (1 / 2 : ℝ) * (K : ℝ) ^ 2 * ((v : ℝ) * σ ^ w) * (w : ℝ) * σ ^ d
    let δ := 2 * μ_Δ * Real.exp (2 * M_Δ)
    |bernoulliAverage σ (fun x => if alFun G x = true then (1 : ℝ) else 0) -
        targetBias u v w σ| ≤
      δ * Real.exp ((u : ℝ) * p) + (1 + δ) * ((u : ℝ) * p) ^ K / (Nat.factorial K : ℝ) := by
  intro p μ_Δ M_Δ δ
  refine lem_sampler_to_bias_core hσ0 hσ1 hσw_half hKodd hKu (by positivity)
    (by have := Real.rpow_nonneg hσ0.le d; positivity) ?_ ?_
  · intro k hk1 hkK
    refine (lem_post_janson hσ0 hk1 (hkK.trans hKu) hG hwv).trans ?_
    have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
    dsimp only [μ_Δ]
    gcongr
  · intro k _ hkK T hT
    have hTcard : #T = k := (Finset.mem_powersetCard.mp hT).2
    refine (lem_max_power_exact hσ0 hσ1 hdes T hTcard).trans ?_
    have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
    have hσd_nn : 0 ≤ σ ^ d := Real.rpow_nonneg hσ0.le d
    dsimp only [M_Δ]
    gcongr

end Papers.arxiv_2406_19467
