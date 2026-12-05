module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hesam Nikpey, Saswati Sarkar, Shirin Saeedi
   Bidokhti, "Group Testing with General Correlation Using Hypergraphs", arXiv:2412.17751 (v1),
   https://arxiv.org/abs/2412.17751. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17751.Defs
public import Papers.arxiv_2412_17751.Prelims
public import Papers.arxiv_2412_17751.Part1_Sec5
public import Papers.arxiv_2412_17751.Part2_AppendixA

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Appendix B for `arXiv:2412.17751v1`

Formalizes Appendix B (`app:provecoms`, `main.tex:1453-1463`) of Hesam Nikpey, Saswati Sarkar, and
Shirin Saeedi Bidokhti, *"Group Testing with General Correlation Using Hypergraphs"*
(`arXiv:2412.17751v1`):

1. **SBIM Concentration and Unconditional `ahn2023adaptive` Optimality (`app:provecoms`)**:
   - Exact expected number of infected communities (`appB_infected_communities_mean`) and explicit
     counterexample showing $k p = o(m^{-\beta})$ alone does not yield $\Pr(|e^*| > 2\mu) \to 0$
     (`appB_missing_mkp_counterexample`).
   - Sharp Chebyshev tail bound $\Pr(|e^*| > 2\mu) \le 48 / (m k p)$ (`appB_sbim_chebyshev_bound`),
     sparse-regime zero-infection bound (`appB_sbim_sparse_zero_bound`), and unconditional
     order-optimality of Algorithm 1 in the SBIM regime (`appB_sbim_unconditional_optimal`).
2. **Non-vacuity witness**: `part2_appendix_nonvacuity_witness`.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2412_17751

open Filter ProbabilityTheory InformationTheory QueryComplexity SimpleGraph
open scoped Topology

/-! ### Finite-Product Expectation and Algebraic Helpers -/

private lemma pi_const_expect_coord {m : ℕ} {α : Type*} [Fintype α]
    (ν : PMF α) (φ : α → ℝ) (i₀ : Fin m) :
    ∑ f : Fin m → α, (PMF.pi (fun _ : Fin m ↦ ν) f).toReal * φ (f i₀) =
      ∑ a : α, (ν a).toReal * φ a := by
  let F : Fin m → α → ℝ := fun i a ↦ if i = i₀ then (ν a).toReal * φ a else (ν a).toReal
  have hterm : ∀ f : Fin m → α,
      (PMF.pi (fun _ : Fin m ↦ ν) f).toReal * φ (f i₀) = ∏ i : Fin m, F i (f i) := fun f ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ F i (f i)) (Finset.mem_univ i₀)]
    rw [Finset.prod_congr rfl (g := fun i ↦ F i (f i)) fun i hi ↦ by
      simp [F, (Finset.mem_erase.mp hi).1]]
    simp only [F, ↓reduceIte]; ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum F, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have htail : ∏ i ∈ Finset.univ.erase i₀, ∑ a : α, F i a = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    rw [Finset.sum_congr rfl (g := fun a ↦ (ν a).toReal) fun a _ ↦ by simp [F, hne],
      ν.sum_toReal_eq_one]
  rw [htail, mul_one]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [F]

private lemma pi_const_expect_two_coords {m : ℕ} {α : Type*} [Fintype α]
    (ν : PMF α) (φ : α → ℝ) {i₀ j₀ : Fin m} (hne : i₀ ≠ j₀) :
    ∑ f : Fin m → α, (PMF.pi (fun _ : Fin m ↦ ν) f).toReal * (φ (f i₀) * φ (f j₀)) =
      (∑ a : α, (ν a).toReal * φ a) * (∑ a : α, (ν a).toReal * φ a) := by
  let F : Fin m → α → ℝ := fun i a ↦
    if i = i₀ ∨ i = j₀ then (ν a).toReal * φ a else (ν a).toReal
  have hj_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₀⟩
  have hterm : ∀ f : Fin m → α,
      (PMF.pi (fun _ : Fin m ↦ ν) f).toReal * (φ (f i₀) * φ (f j₀)) =
        ∏ i : Fin m, F i (f i) := fun f ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hj_mem,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ F i (f i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i ↦ F i (f i)) hj_mem]
    rw [Finset.prod_congr rfl (g := fun i ↦ F i (f i)) fun i hi ↦ by
      have hij : i ≠ j₀ := (Finset.mem_erase.mp hi).1
      have hii : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [F, hii, hij]]
    simp only [F, true_or, or_true, ↓reduceIte]; ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum F, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hj_mem]
  have htail : ∏ i ∈ (Finset.univ.erase i₀).erase j₀, ∑ a : α, F i a = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hij : i ≠ j₀ := (Finset.mem_erase.mp hi).1
    have hii : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [Finset.sum_congr rfl (g := fun a ↦ (ν a).toReal) fun a _ ↦ by simp [F, hii, hij],
      ν.sum_toReal_eq_one]
  rw [htail, mul_one]
  exact congrArg₂ (· * ·) (Finset.sum_congr rfl fun a _ ↦ by simp [F])
    (Finset.sum_congr rfl fun a _ ↦ by simp [F])

private lemma one_sub_one_sub_pow_le_nat_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    1 - (1 - q) ^ n ≤ (n : ℝ) * q := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle1 : (1 - q) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc
      1 - (1 - q) ^ (n + 1) = (1 - (1 - q) ^ n) + q * (1 - q) ^ n := by ring
      _ ≤ (n : ℝ) * q + q * 1 := add_le_add ih (mul_le_mul_of_nonneg_left hle1 hq0)
      _ = ((n + 1 : ℕ) : ℝ) * q := by push_cast; ring

private lemma one_sub_nat_mul_le_one_sub_pow {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * p ≤ (1 - p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      1 - ((n + 1 : ℕ) : ℝ) * p ≤ (1 - (n : ℝ) * p) * (1 - p) := by
        push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg p)]
      _ ≤ (1 - p) ^ n * (1 - p) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 - p) ^ (n + 1) := (pow_succ (1 - p) n).symm

/-! ### Appendix B: SBIM Concentration and Unconditional Optimality (`app:provecoms`,
`main.tex:1453-1463`) -/

private lemma sbimSingleCommunityPMF_empty_toReal (k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    (sbimSingleCommunityPMF k p q hp hq ∅).toReal = (1 - p) ^ k := by
  rw [sbimSingleCommunityPMF_toReal_formula]; simp

private lemma sbimZeroInterPrior_empty_toReal (m k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    (sbimZeroInterPrior m k p q hp hq ∅).toReal = (1 - p) ^ (m * k) := by
  rw [sbimZeroInterPrior_toReal_eq_prod]
  have hsl : ∀ i : Fin m, sbimSlice (∅ : Finset (Fin m × Fin k)) i = ∅ := fun i ↦ by
    ext j; simp
  simp_rw [hsl, sbimSingleCommunityPMF_empty_toReal]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

private lemma sbimZeroInterPrior_sum_eq_pi {m k : ℕ} (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (ψ : Finset (Fin m × Fin k) → ℝ) :
    ∑ e : Finset (Fin m × Fin k), (sbimZeroInterPrior m k p q hp hq e).toReal * ψ e =
      ∑ f : Fin m → Finset (Fin k),
        (PMF.pi (fun _ : Fin m ↦ sbimSingleCommunityPMF k p q hp hq) f).toReal *
          ψ (sbimGlue f) := by
  let eqv : (Fin m → Finset (Fin k)) ≃ Finset (Fin m × Fin k) :=
    ⟨sbimGlue, sbimSlice, sbimSlice_glue, sbimGlue_slice⟩
  symm
  refine Fintype.sum_equiv eqv _ _ fun f ↦ ?_
  dsimp only [eqv, Equiv.coe_fn_mk]
  rw [sbimZeroInterPrior_toReal_eq_prod, sbimSlice_glue, PMF.pi_apply, ENNReal.toReal_prod]

private lemma sbimZeroInterPrior_expectedInfected_eq (m k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    expectedInfected (sbimZeroInterPrior m k p q hp hq) =
      (m : ℝ) * expectedInfected (sbimSingleCommunityPMF k p q hp hq) := by
  rw [eq_mu_double_counting, sbimZeroInterPrior_sum_eq_pi, eq_mu_double_counting]
  have hcard : ∀ f : Fin m → Finset (Fin k),
      ((sbimGlue f).card : ℝ) = ∑ i : Fin m, ((f i).card : ℝ) := fun f ↦ by
    rw [sbimGlue_card, Nat.cast_sum]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [pi_const_expect_coord (sbimSingleCommunityPMF k p q hp hq) (fun A ↦ (A.card : ℝ))]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

/-- Exact expected number of infected (equivalently seeded) communities in Appendix B
(`main.tex:1455`): under `sbimZeroInterPrior m k p q`, the expected number of communities with at
least one infected node is $m (1 - (1 - p)^k)$, contradicting the printed formula $m (1 - p)^k$
whenever $m \ge 1$ and $(1 - p)^k \ne 1/2$. -/
theorem appB_infected_communities_mean (m k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    let 𝒟 := sbimZeroInterPrior m k p q hp hq
    (∑ e : Finset (Fin m × Fin k),
      (𝒟 e).toReal * ((Finset.univ.filter fun i : Fin m ↦ ∃ j : Fin k, (i, j) ∈ e).card : ℝ)) =
      (m : ℝ) * (1 - (1 - p) ^ k) ∧
    (1 ≤ m → (1 - p) ^ k ≠ 1 / 2 →
      (m : ℝ) * (1 - (1 - p) ^ k) ≠ (m : ℝ) * (1 - p) ^ k) := by
  intro 𝒟
  refine ⟨?_, fun hm hne heq ↦ ?_⟩
  · rw [sbimZeroInterPrior_sum_eq_pi]
    have hcard : ∀ f : Fin m → Finset (Fin k),
        ((Finset.univ.filter fun i : Fin m ↦ ∃ j : Fin k, (i, j) ∈ sbimGlue f).card : ℝ) =
          ∑ i : Fin m, if (f i).Nonempty then (1 : ℝ) else 0 := fun f ↦ by
      have hfilt : (Finset.univ.filter fun i : Fin m ↦ ∃ j : Fin k, (i, j) ∈ sbimGlue f) =
          Finset.univ.filter fun i : Fin m ↦ (f i).Nonempty := by
        ext i
        rw [Finset.mem_filter, Finset.mem_filter]
        exact and_congr_right fun _ ↦ exists_congr fun j ↦ mem_sbimGlue f (i, j)
      rw [hfilt, Finset.sum_boole]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin m,
        ∑ f : Fin m → Finset (Fin k),
          (PMF.pi (fun _ : Fin m ↦ sbimSingleCommunityPMF k p q hp hq) f).toReal *
            (if (f i).Nonempty then (1 : ℝ) else 0) =
          1 - (1 - p) ^ k := fun i ↦ by
      rw [pi_const_expect_coord (sbimSingleCommunityPMF k p q hp hq)
        (fun A ↦ if A.Nonempty then (1 : ℝ) else 0) i]
      have hsum := (sbimSingleCommunityPMF k p q hp hq).sum_toReal_eq_one
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k)))] at hsum
      have hpart : ∑ A : Finset (Fin k),
          (sbimSingleCommunityPMF k p q hp hq A).toReal * (if A.Nonempty then (1 : ℝ) else 0) =
          ∑ A ∈ Finset.univ.erase (∅ : Finset (Fin k)),
            (sbimSingleCommunityPMF k p q hp hq A).toReal := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
        simp only [Finset.not_nonempty_empty, ↓reduceIte, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1
        simp [hne]
      rw [hpart, ← sbimSingleCommunityPMF_empty_toReal k p q hp hq]
      linarith
    simp_rw [hcoord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    apply hne
    rcases mul_eq_zero.mp (by linarith : (m : ℝ) * (1 - 2 * (1 - p) ^ k) = 0) with h0 | h0 <;>
      linarith

private lemma sbimSingleCommunityPMF_q_one_toReal (k : ℕ) (p : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (S : Finset (Fin k)) :
    (sbimSingleCommunityPMF k p 1 hp ⟨zero_le_one, le_rfl⟩ S).toReal =
      if S = ∅ then (1 - p) ^ k else if S = Finset.univ then 1 - (1 - p) ^ k else 0 := by
  let ν := sbimSingleCommunityPMF k p 1 hp ⟨zero_le_one, le_rfl⟩
  have hzero : ∀ A : Finset (Fin k), A ≠ ∅ → A ≠ Finset.univ → (ν A).toReal = 0 := by
    intro A hne hnu
    rw [sbimSingleCommunityPMF_toReal_formula]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    by_cases hT0 : T = ∅
    · subst hT0
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hp0 : ∏ _v ∈ A \ ∅, (1 - (1 - (1 : ℝ)) ^ (∅ : Finset (Fin k)).card) = 0 :=
        Finset.prod_eq_zero (by simpa using hu) (by norm_num)
      rw [hp0, mul_zero, zero_mul]
    · have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
      have hne_compl : (Finset.univ \ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have hsub := Finset.sdiff_eq_empty_iff_subset.mp h
        exact hnu (Finset.eq_univ_iff_forall.mpr fun v ↦ hsub (Finset.mem_univ v))
      obtain ⟨v, hv⟩ := hne_compl
      have hp0 : ∏ _v ∈ Finset.univ \ A, (1 - (1 : ℝ)) ^ T.card = 0 :=
        Finset.prod_eq_zero hv (by simp [zero_pow hpos.ne'])
      rw [hp0, mul_zero]
  by_cases hS0 : S = ∅
  · subst hS0; simp [sbimSingleCommunityPMF_empty_toReal]
  · simp only [hS0, ↓reduceIte]
    by_cases hSu : S = Finset.univ
    · subst hSu
      simp only [↓reduceIte]
      have hsum := ν.sum_toReal_eq_one
      have hsub : ({∅, Finset.univ} : Finset (Finset (Fin k))) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub] at hsum
      · rw [Finset.sum_pair (Ne.symm hS0), sbimSingleCommunityPMF_empty_toReal] at hsum
        linarith
      · intro A _ hA
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hA
        exact hzero A hA.1 hA.2
    · simp only [hSu, ↓reduceIte]
      exact hzero S hS0 hSu

private lemma one_sub_one_div_pow_ge_quarter (m : ℕ) (hm : 3 ≤ m) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ (m - 3) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let a : ℕ := (m - 3) / 2
  let b : ℕ := (m - 3) - a
  have hab : a + b = m - 3 := Nat.add_sub_of_le (Nat.div_le_self _ _)
  have h1m : (1 / (m : ℝ)) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : 1 ≤ m))
  have ha_ge : (1 / 2 : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ a := by
    have hbern := one_sub_nat_mul_le_one_sub_pow h1m a
    have hle : (a : ℝ) * (1 / (m : ℝ)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ hm_pos (by norm_num)]
      exact_mod_cast (by omega : a * 2 ≤ 1 * m)
    linarith
  have hb_ge : (1 / 2 : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ b := by
    have hbern := one_sub_nat_mul_le_one_sub_pow h1m b
    have hle : (b : ℝ) * (1 / (m : ℝ)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ hm_pos (by norm_num)]
      exact_mod_cast (by omega : b * 2 ≤ 1 * m)
    linarith
  rw [← hab, pow_add]; nlinarith

private lemma appB_counterexample_tail_lb (m k : ℕ) (hm : 6 ≤ m) (hk : 2 ≤ k) :
    let p : ℝ := 1 / ((m : ℝ) * (k : ℝ))
    let hp : 0 ≤ p ∧ p ≤ 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast (by nlinarith : 1 ≤
        m * k))⟩
    let 𝒟 := sbimZeroInterPrior m k p 1 hp ⟨zero_le_one, le_rfl⟩
    (k : ℝ) * p = 1 / (m : ℝ) ∧
    (1 / 384 : ℝ) ≤
      ∑ e : Finset (Fin m × Fin k),
        if 2 * expectedInfected 𝒟 < (e.card : ℝ) then (𝒟 e).toReal else 0 := by
  intro p hp 𝒟
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkp : (k : ℝ) * p = 1 / (m : ℝ) := by dsimp only [p]; field_simp [hm_pos.ne', hk_pos.ne']
  refine ⟨hkp, ?_⟩
  let r : ℝ := 1 - (1 - p) ^ k
  have hr_le : r ≤ 1 / (m : ℝ) := by linarith [one_sub_one_sub_pow_le_nat_mul hp.1 hp.2 k]
  have hr_ge : 1 / (2 * (m : ℝ)) ≤ r := by
    have h1p_pos : 0 < 1 + p := by linarith [hp.1]
    have hle_div : 1 - p ≤ 1 / (1 + p) := (le_div_iff₀ h1p_pos).mpr (by nlinarith [sq_nonneg p])
    have hpow_le : (1 - p) ^ k ≤ 1 / (1 + p) ^ k := by
      simpa [one_div_pow] using pow_le_pow_left₀ (by linarith [hp.2]) hle_div k
    have hbern : 1 + (k : ℝ) * p ≤ (1 + p) ^ k := by
      simpa [add_comm] using one_add_mul_le_pow (by linarith [hp.1] : (-2 : ℝ) ≤ p) k
    have h1kp_pos : 0 < 1 + (k : ℝ) * p := by linarith [mul_nonneg hk_pos.le hp.1]
    have hdiv_le : 1 / (1 + p) ^ k ≤ 1 / (1 + (k : ℝ) * p) :=
      one_div_le_one_div_of_le h1kp_pos hbern
    have hkp_le1 : (k : ℝ) * p ≤ 1 := by
      rw [hkp]; exact (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : 1 ≤ m))
    have hsub : 1 - 1 / (1 + (k : ℝ) * p) = (k : ℝ) * p / (1 + (k : ℝ) * p) := by
      field_simp [h1kp_pos.ne']; ring
    have hr_lb : (k : ℝ) * p / (1 + (k : ℝ) * p) ≤ r := by linarith [hpow_le.trans hdiv_le]
    have hhalf : (k : ℝ) * p / 2 ≤ (k : ℝ) * p / (1 + (k : ℝ) * p) :=
      div_le_div_of_nonneg_left (mul_nonneg hk_pos.le hp.1) h1kp_pos (by linarith)
    have h2m : 1 / (2 * (m : ℝ)) = (k : ℝ) * p / 2 := by rw [hkp]; ring
    linarith
  have hr_nn : 0 ≤ r := le_trans (by positivity) hr_ge
  have h1r_ge : (1 / 4 : ℝ) ≤ (1 - r) ^ (m - 3) := by
    have h1m_nn : 0 ≤ 1 - 1 / (m : ℝ) := by
      have : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : 1 ≤ m))
      linarith
    exact (one_sub_one_div_pow_ge_quarter m (by omega)).trans
      (pow_le_pow_left₀ h1m_nn (by linarith) (m - 3))
  have hne_eu : (∅ : Finset (Fin k)) ≠ Finset.univ := fun h ↦ by
    have := congrArg Finset.card h; simp at this; omega
  have hμ1 : expectedInfected (sbimSingleCommunityPMF k p 1 hp ⟨zero_le_one, le_rfl⟩) =
      (k : ℝ) * r := by
    rw [eq_mu_double_counting]
    rw [← Finset.sum_subset (Finset.subset_univ ({∅, Finset.univ} : Finset (Finset (Fin k))))]
    · rw [Finset.sum_pair hne_eu, sbimSingleCommunityPMF_q_one_toReal,
        sbimSingleCommunityPMF_q_one_toReal]
      simp only [↓reduceIte, hne_eu.symm, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add,
        Finset.card_univ, Fintype.card_fin]
      dsimp only [r]; ring
    · intro A _ hA
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hA
      rw [sbimSingleCommunityPMF_q_one_toReal]; simp [hA.1, hA.2]
  have hμ_le : expectedInfected 𝒟 ≤ (k : ℝ) := by
    rw [sbimZeroInterPrior_expectedInfected_eq, hμ1]
    calc
      (m : ℝ) * ((k : ℝ) * r) ≤ (m : ℝ) * ((k : ℝ) * (1 / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_le hk_pos.le) hm_pos.le
      _ = (k : ℝ) := by field_simp [hm_pos.ne']
  let fOf : Finset (Fin m) → (Fin m → Finset (Fin k)) := fun I i ↦
    if i ∈ I then Finset.univ else ∅
  have hfOf_inj : Function.Injective fOf := fun I₁ I₂ hEq ↦ by
    ext i
    have hi := congrFun hEq i
    by_cases h1 : i ∈ I₁ <;> by_cases h2 : i ∈ I₂ <;>
      simp [fOf, h1, h2, hne_eu, hne_eu.symm] at hi ⊢
  have htail_eq :
      ∑ e : Finset (Fin m × Fin k),
        (if 2 * expectedInfected 𝒟 < (e.card : ℝ) then (𝒟 e).toReal else 0) =
      ∑ f : Fin m → Finset (Fin k),
        (PMF.pi (fun _ : Fin m ↦ sbimSingleCommunityPMF k p 1 hp ⟨zero_le_one, le_rfl⟩) f).toReal *
          (if 2 * expectedInfected 𝒟 < ((sbimGlue f).card : ℝ) then (1 : ℝ) else 0) := by
    rw [← sbimZeroInterPrior_sum_eq_pi p 1 hp ⟨zero_le_one, le_rfl⟩
      (fun e ↦ if 2 * expectedInfected 𝒟 < (e.card : ℝ) then (1 : ℝ) else 0)]
    exact Finset.sum_congr rfl fun e _ ↦ by dsimp only [𝒟]; split_ifs <;> ring
  rw [htail_eq]
  let img3 : Finset (Fin m → Finset (Fin k)) := (Finset.powersetCard 3 Finset.univ).image fOf
  have hsub : ∑ f ∈ img3,
      (PMF.pi (fun _ : Fin m ↦ sbimSingleCommunityPMF k p 1 hp ⟨zero_le_one, le_rfl⟩) f).toReal *
        (if 2 * expectedInfected 𝒟 < ((sbimGlue f).card : ℝ) then (1 : ℝ) else 0) ≤
      ∑ f : Fin m → Finset (Fin k),
        (PMF.pi (fun _ : Fin m ↦ sbimSingleCommunityPMF k p 1 hp ⟨zero_le_one, le_rfl⟩) f).toReal *
          (if 2 * expectedInfected 𝒟 < ((sbimGlue f).card : ℝ) then (1 : ℝ) else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ img3) fun _ _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  have himg3_eq : ∑ f ∈ img3,
      (PMF.pi (fun _ : Fin m ↦ sbimSingleCommunityPMF k p 1 hp ⟨zero_le_one, le_rfl⟩) f).toReal *
        (if 2 * expectedInfected 𝒟 < ((sbimGlue f).card : ℝ) then (1 : ℝ) else 0) =
      ((m.choose 3 : ℕ) : ℝ) * (r ^ 3 * (1 - r) ^ (m - 3)) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hfOf_inj h)]
    have hterm : ∀ I ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin m)),
        (PMF.pi (fun _ : Fin m ↦ sbimSingleCommunityPMF k p 1 hp ⟨zero_le_one, le_rfl⟩)
          (fOf I)).toReal *
          (if 2 * expectedInfected 𝒟 < ((sbimGlue (fOf I)).card : ℝ) then (1 : ℝ) else 0) =
        r ^ 3 * (1 - r) ^ (m - 3) := fun I hI ↦ by
      have hI3 : I.card = 3 := (Finset.mem_powersetCard.mp hI).2
      have hcard_g : (sbimGlue (fOf I)).card = 3 * k := by
        rw [sbimGlue_card]
        have h1 : ∀ i : Fin m, (fOf I i).card = if i ∈ I then k else 0 := fun i ↦ by
          by_cases hi : i ∈ I <;> simp [fOf, hi]
        simp [h1, hI3]
      have hgt : 2 * expectedInfected 𝒟 < ((sbimGlue (fOf I)).card : ℝ) := by
        rw [hcard_g]; push_cast; linarith
      simp only [hgt, ↓reduceIte, mul_one, PMF.pi_apply, ENNReal.toReal_prod]
      have hprod_eq : ∏ i : Fin m,
          (sbimSingleCommunityPMF k p 1 hp ⟨zero_le_one, le_rfl⟩ (fOf I i)).toReal =
          ∏ i : Fin m, if i ∈ I then r else 1 - r := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [sbimSingleCommunityPMF_q_one_toReal]
        by_cases hi : i ∈ I
        · simp [fOf, hi, hne_eu.symm, r]
        · simp [fOf, hi, r]
      rw [hprod_eq, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ I)]
      have hf1 : Finset.univ.filter (· ∈ I) = I := by ext i; simp
      have hf2 : Finset.univ.filter (· ∉ I) = Finset.univ \ I := by ext i; simp
      rw [hf1, hf2,
        Finset.prod_congr rfl (g := fun _ ↦ r) (fun i hi ↦ by simp [hi]), Finset.prod_const,
        Finset.prod_congr rfl (g :=
          fun _ ↦ 1 - r) (fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]),
        Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
        Fintype.card_fin, hI3]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hchoose : (m : ℝ) ^ 3 / 12 ≤ (m.choose 3 : ℝ) := by
    have hnat : m ^ 3 ≤ 12 * m.choose 3 := by
      have h6 := Nat.descFactorial_eq_factorial_mul_choose m 3
      have hdesc : m.descFactorial 3 = m * (m - 1) * (m - 2) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      rw [hdesc, show Nat.factorial 3 = 6 by decide] at h6
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 6 := ⟨m - 6, by omega⟩
      have h2 : (t + 6) ^ 2 ≤ 2 * (((t + 6) - 1) * ((t + 6) - 2)) := by
        have hsub1 : (t + 6) - 1 = t + 5 := by omega
        have hsub2 : (t + 6) - 2 = t + 4 := by omega
        rw [hsub1, hsub2]; nlinarith
      have h3 : (t + 6) ^ 3 ≤ 2 * ((t + 6) * ((t + 6) - 1) * ((t + 6) - 2)) := by nlinarith
      omega
    have hcast : (m : ℝ) ^ 3 ≤ 12 * (m.choose 3 : ℝ) := by exact_mod_cast hnat
    linarith
  have hr3 : (1 / (2 * (m : ℝ))) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hr_ge 3
  have hstep : ((m : ℝ) ^ 3 / 12) * ((1 / (2 * (m : ℝ))) ^ 3 * (1 / 4)) ≤
      ((m.choose 3 : ℕ) : ℝ) * (r ^ 3 * (1 - r) ^ (m - 3)) :=
    mul_le_mul hchoose (mul_le_mul hr3 h1r_ge (by positivity) (pow_nonneg hr_nn 3))
      (by positivity) (Nat.cast_nonneg _)
  have heq384 : ((m : ℝ) ^ 3 / 12) * ((1 / (2 * (m : ℝ))) ^ 3 * (1 / 4)) = 1 / 384 := by
    field_simp [hm_pos.ne']; ring
  exact (by linarith : (1 / 384 : ℝ) ≤ _).trans (himg3_eq.symm.trans_le hsub)

/-- Case-1 disproof showing that the condition $k p = o(m^{-\beta})$ alone (without
$m k p \to \infty$) in Appendix B (`main.tex:1461-1462`) does NOT imply
$\Pr(|e^*| > 2 \mu) \to 0$: taking $k \ge 2$, $p = 1 / (m k)$, and $q = 1$ satisfies
$k p = 1 / m = o(m^{-\beta})$ for every $\beta \in (0, 1)$, yet
$\Pr(|e^*| > 2 \mu) \ge 1 / 384$ for every $m \ge 6$. -/
theorem appB_missing_mkp_counterexample :
    (∀ (m k : ℕ) (_hm : 6 ≤ m) (_hk : 2 ≤ k),
      let p : ℝ := 1 / ((m : ℝ) * (k : ℝ))
      let hp : 0 ≤ p ∧ p ≤ 1 :=
        ⟨by positivity,
          (div_le_one (by positivity)).mpr (by exact_mod_cast (by nlinarith : 1 ≤ m * k))⟩
      let 𝒟 := sbimZeroInterPrior m k p 1 hp ⟨zero_le_one, le_rfl⟩
      (k : ℝ) * p = 1 / (m : ℝ) ∧
      (1 / 384 : ℝ) ≤
        ∑ e : Finset (Fin m × Fin k),
          if 2 * expectedInfected 𝒟 < (e.card : ℝ) then (𝒟 e).toReal else 0) ∧
    (∀ (k : ℕ) (_hk : 2 ≤ k),
      (∀ {β : ℝ}, β < 1 →
        Tendsto (fun m : ℕ ↦ (k : ℝ) * (1 / ((m : ℝ) * (k : ℝ))) * (m : ℝ) ^ β) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun m : ℕ ↦
        let p : ℝ := if m = 0 then 0 else 1 / ((m : ℝ) * (k : ℝ))
        let hp : 0 ≤ p ∧ p ≤ 1 := by
          dsimp only [p]
          split_ifs with h0
          · exact ⟨le_rfl, zero_le_one⟩
          · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero h0
            exact ⟨by positivity,
              (div_le_one (by positivity)).mpr (by exact_mod_cast (by nlinarith : 1 ≤ m * k))⟩
        let 𝒟 := sbimZeroInterPrior m k p 1 hp ⟨zero_le_one, le_rfl⟩
        ∑ e : Finset (Fin m × Fin k),
          if 2 * expectedInfected 𝒟 < (e.card : ℝ) then (𝒟 e).toReal else 0) atTop (𝓝 0)) := by
  refine ⟨appB_counterexample_tail_lb, fun k hk ↦ ⟨fun {β} hβ ↦ ?_, fun hlim ↦ ?_⟩⟩
  · have hpow : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ (-(1 - β)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - β)).comp tendsto_natCast_atTop_atTop
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hsimp : (k : ℝ) * (1 / ((m : ℝ) * (k : ℝ))) = (m : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]; field_simp [hm_pos.ne', hk_pos.ne']
    rw [hsimp, ← Real.rpow_add hm_pos]; congr 1; ring
  · have hev : ∀ᶠ m : ℕ in atTop,
        (1 / 384 : ℝ) ≤
          let p : ℝ := if m = 0 then 0 else 1 / ((m : ℝ) * (k : ℝ))
          let hp : 0 ≤ p ∧ p ≤ 1 := by
            dsimp only [p]
            split_ifs with h0
            · exact ⟨le_rfl, zero_le_one⟩
            · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero h0
              exact ⟨by positivity,
                (div_le_one (by positivity)).mpr (by exact_mod_cast (by nlinarith : 1 ≤ m * k))⟩
          let 𝒟 := sbimZeroInterPrior m k p 1 hp ⟨zero_le_one, le_rfl⟩
          ∑ e : Finset (Fin m × Fin k),
            if 2 * expectedInfected 𝒟 < (e.card : ℝ) then (𝒟 e).toReal else 0 := by
      filter_upwards [eventually_ge_atTop 6] with m hm
      have hne0 : m ≠ 0 := by omega
      simpa [hne0] using (appB_counterexample_tail_lb m k hm hk).2
    have hle0 : (1 / 384 : ℝ) ≤ 0 := ge_of_tendsto hlim hev
    norm_num at hle0

private lemma secondMoment_eq_variance_add_sq {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) :
    (∑ e : Finset V, (𝒟 e).toReal * (e.card : ℝ) ^ 2) =
      (∑ e : Finset V, (𝒟 e).toReal * ((e.card : ℝ) - expectedInfected 𝒟) ^ 2) +
        (expectedInfected 𝒟) ^ 2 := by
  have h1 : ∑ e : Finset V, (𝒟 e).toReal * ((e.card : ℝ) - expectedInfected 𝒟) ^ 2 =
      (∑ e : Finset V, (𝒟 e).toReal * (e.card : ℝ) ^ 2) -
        2 * expectedInfected 𝒟 * (∑ e : Finset V, (𝒟 e).toReal * (e.card : ℝ)) +
        (expectedInfected 𝒟) ^ 2 * (∑ e : Finset V, (𝒟 e).toReal) := by
    have hexp : ∀ e : Finset V,
        (𝒟 e).toReal * ((e.card : ℝ) - expectedInfected 𝒟) ^ 2 =
          (𝒟 e).toReal * (e.card : ℝ) ^ 2 -
            2 * expectedInfected 𝒟 * ((𝒟 e).toReal * (e.card : ℝ)) +
            (expectedInfected 𝒟) ^ 2 * (𝒟 e).toReal := fun e ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, ← eq_mu_double_counting 𝒟, 𝒟.sum_toReal_eq_one]; ring

private lemma variance_sbimZeroInterPrior_eq (m k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    let 𝒟 := sbimZeroInterPrior m k p q hp hq
    let ν := sbimSingleCommunityPMF k p q hp hq
    (∑ e : Finset (Fin m × Fin k), (𝒟 e).toReal * ((e.card : ℝ) - expectedInfected 𝒟) ^ 2) =
      (m : ℝ) * ∑ A : Finset (Fin k), (ν A).toReal * ((A.card : ℝ) - expectedInfected ν) ^ 2 := by
  intro 𝒟 ν
  rw [sbimZeroInterPrior_sum_eq_pi, sbimZeroInterPrior_expectedInfected_eq]
  let φ : Finset (Fin k) → ℝ := fun A ↦ (A.card : ℝ) - expectedInfected ν
  have hmean0 : ∑ A : Finset (Fin k), (ν A).toReal * φ A = 0 := by
    have hsub : ∀ A : Finset (Fin k),
        (ν A).toReal * φ A = (ν A).toReal * (A.card : ℝ) - expectedInfected ν * (ν A).toReal :=
      fun A ↦ by dsimp [φ]; ring
    simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← eq_mu_double_counting ν, ν.sum_toReal_eq_one]; ring
  have hdiff : ∀ f : Fin m → Finset (Fin k),
      (((sbimGlue f).card : ℝ) - (m : ℝ) * expectedInfected ν) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, φ (f i) * φ (f j) := fun f ↦ by
    have hsub : ((sbimGlue f).card : ℝ) - (m : ℝ) * expectedInfected ν = ∑ i : Fin m, φ (f i) := by
      dsimp only [φ]
      rw [sbimGlue_card, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsub, sq, Finset.sum_mul_sum]
  change ∑ f : Fin m → Finset (Fin k),
      (PMF.pi (fun _ : Fin m ↦ ν) f).toReal *
        (((sbimGlue f).card : ℝ) - (m : ℝ) * expectedInfected ν) ^ 2 = _
  simp_rw [hdiff, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin m,
      (∑ f : Fin m → Finset (Fin k),
          ∑ j : Fin m, (PMF.pi (fun _ : Fin m ↦ ν) f).toReal * (φ (f i) * φ (f j))) =
        ∑ A : Finset (Fin k), (ν A).toReal * (φ A) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp_rw [← sq]; exact pi_const_expect_coord ν (fun A ↦ (φ A) ^ 2) i
    · intro j _ hij; rw [pi_const_expect_two_coords ν φ hij.symm, hmean0, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

private noncomputable def sbimSingleKernel (k : ℕ) (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1)
    (S : Finset (Fin k)) : HypergraphPrior (Fin k) :=
  independentPrior (fun v : Fin k ↦ if v ∈ S then (1 : ℝ) else 1 - (1 - q) ^ S.card)
    (fun v ↦ by
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · have h1 : (1 - q) ^ S.card ≤ 1 := pow_le_one₀ (by linarith [hq.2]) (by linarith [hq.1])
        have h2 : 0 ≤ (1 - q) ^ S.card := pow_nonneg (by linarith [hq.2]) S.card
        exact ⟨by linarith, by linarith⟩)

private lemma sbimSingleCommunityPMF_eq_bind (k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    sbimSingleCommunityPMF k p q hp hq =
      (independentPrior (fun _ : Fin k ↦ p) (fun _ ↦ hp)).bind (sbimSingleKernel k q hq) := by
  rw [sbimSingleCommunityPMF_def]; rfl

private lemma sbimSingleCommunityPMF_expectedInfected_ge (k : ℕ) (hk : 2 ≤ k) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (hkp : (k : ℝ) * p ≤ 1 / 2) :
    (1 / 4 : ℝ) * (k : ℝ) * p * (1 + (k : ℝ) * q) ≤
      expectedInfected (sbimSingleCommunityPMF k p q hp hq) := by
  let ν₀ := independentPrior (fun _ : Fin k ↦ p) (fun _ ↦ hp)
  have hexp : expectedInfected (sbimSingleCommunityPMF k p q hp hq) =
      ∑ S : Finset (Fin k), (ν₀ S).toReal * expectedInfected (sbimSingleKernel k q hq S) := by
    rw [eq_mu_double_counting, sbimSingleCommunityPMF_eq_bind]
    simp_rw [pmf_bind_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, ← eq_mu_double_counting]; rfl
  rw [hexp]
  let singletons : Finset (Finset (Fin k)) :=
    Finset.univ.image fun v₀ : Fin k ↦ ({v₀} : Finset (Fin k))
  have hsub : ∑ S ∈ singletons, (ν₀ S).toReal * expectedInfected (sbimSingleKernel k q hq S) ≤
      ∑ S : Finset (Fin k), (ν₀ S).toReal * expectedInfected (sbimSingleKernel k q hq S) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ singletons) fun S _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (ProbabilityTheory.expectedInfections_nonneg _)
  have hsing : ∑ S ∈ singletons, (ν₀ S).toReal * expectedInfected (sbimSingleKernel k q hq S) =
      (k : ℝ) * p * (1 - p) ^ (k - 1) * (1 + ((k : ℝ) - 1) * q) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
    have hterm : ∀ v₀ : Fin k,
        (ν₀ {v₀}).toReal * expectedInfected (sbimSingleKernel k q hq {v₀}) =
          p * (1 - p) ^ (k - 1) * (1 + ((k : ℝ) - 1) * q) := fun v₀ ↦ by
      have hν : (ν₀ {v₀}).toReal = p * (1 - p) ^ (k - 1) := by
        rw [indepPrior_const_toReal, Finset.card_singleton, pow_one, Fintype.card_fin]
      have hK : expectedInfected (sbimSingleKernel k q hq {v₀}) = 1 + ((k : ℝ) - 1) * q := by
        rw [sbimSingleKernel, independentPrior_expectedInfected,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
        simp only [Finset.mem_singleton, ↓reduceIte]
        rw [Finset.sum_congr rfl (g := fun _ ↦ q) fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1],
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hν, hK]
    rw [Finset.sum_congr rfl fun v₀ _ ↦ hterm v₀, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hpow_ge : (1 / 2 : ℝ) ≤ (1 - p) ^ (k - 1) := by
    have hbern := one_sub_nat_mul_le_one_sub_pow hp.2 (k - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hbern
    nlinarith [hp.1]
  have hk_ge : (1 / 2 : ℝ) * (1 + (k : ℝ) * q) ≤ 1 + ((k : ℝ) - 1) * q := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [hq.1]
  have h1kq_nn : 0 ≤ 1 + (k : ℝ) * q := by linarith [mul_nonneg (Nat.cast_nonneg k) hq.1]
  have hprod : (1 / 4 : ℝ) * (1 + (k : ℝ) * q) ≤
      (1 - p) ^ (k - 1) * (1 + ((k : ℝ) - 1) * q) := by
    have h1 := mul_le_mul hpow_ge hk_ge (by linarith) (pow_nonneg (by linarith [hp.2]) _)
    linarith
  have hlb := mul_le_mul_of_nonneg_left hprod (mul_nonneg (Nat.cast_nonneg k) hp.1)
  exact (by linarith : (1 / 4 : ℝ) * (k : ℝ) * p * (1 + (k : ℝ) * q) ≤ _).trans
    (hsing.symm.trans_le hsub)

private lemma sbimSingleCommunityPMF_secondMoment_le (k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (hkp : (k : ℝ) * p ≤ 1 / 2) :
    (∑ A : Finset (Fin k), (sbimSingleCommunityPMF k p q hp hq A).toReal * (A.card : ℝ) ^ 2) ≤
      3 * (k : ℝ) * p * (1 + (k : ℝ) * q) ^ 2 := by
  let ν₀ := independentPrior (fun _ : Fin k ↦ p) (fun _ ↦ hp)
  have hM2 : (∑ A : Finset (Fin k),
      (sbimSingleCommunityPMF k p q hp hq A).toReal * (A.card : ℝ) ^ 2) =
      ∑ S : Finset (Fin k), (ν₀ S).toReal *
        ∑ A : Finset (Fin k), (sbimSingleKernel k q hq S A).toReal * (A.card : ℝ) ^ 2 := by
    rw [sbimSingleCommunityPMF_eq_bind]
    simp_rw [pmf_bind_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
  rw [hM2]
  have hKS_le : ∀ S : Finset (Fin k),
      (∑ A : Finset (Fin k), (sbimSingleKernel k q hq S A).toReal * (A.card : ℝ) ^ 2) ≤
        2 * (S.card : ℝ) ^ 2 * (1 + (k : ℝ) * q) ^ 2 := fun S ↦ by
    rw [secondMoment_eq_variance_add_sq (sbimSingleKernel k q hq S)]
    have hvar_le :
        (∑ A : Finset (Fin k), (sbimSingleKernel k q hq S A).toReal *
          ((A.card : ℝ) - expectedInfected (sbimSingleKernel k q hq S)) ^ 2) ≤
        expectedInfected (sbimSingleKernel k q hq S) :=
      ProbabilityTheory.variance_card_indepInfectionPMF_le _ _
    have hmean_le : expectedInfected (sbimSingleKernel k q hq S) ≤
        (S.card : ℝ) * (1 + (k : ℝ) * q) := by
      rw [sbimSingleKernel, independentPrior_expectedInfected]
      have hsplit : ∑ v : Fin k, (if v ∈ S then (1 : ℝ) else 1 - (1 - q) ^ S.card) =
          (S.card : ℝ) + ((k - S.card : ℕ) : ℝ) * (1 - (1 - q) ^ S.card) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
        have hf1 : Finset.univ.filter (· ∈ S) = S := by ext v; simp
        have hf2 : Finset.univ.filter (· ∉ S) = Finset.univ \ S := by ext v; simp
        rw [hf1, hf2,
          Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) (fun v hv ↦ by simp [hv]), Finset.sum_const,
          nsmul_eq_mul, mul_one,
          Finset.sum_congr rfl (g := fun _ ↦ 1 - (1 - q) ^ S.card)
            (fun v hv ↦ by simp [(Finset.mem_sdiff.mp hv).2]),
          Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hsplit]
      have hsub_le : ((k - S.card : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k S.card
      have hbern := one_sub_one_sub_pow_le_nat_mul hq.1 hq.2 S.card
      have hnn : 0 ≤ 1 - (1 - q) ^ S.card := by
        have h1 : (1 - q) ^ S.card ≤ 1 := pow_le_one₀ (by linarith [hq.2]) (by linarith [hq.1])
        linarith
      linarith [mul_le_mul hsub_le hbern hnn (Nat.cast_nonneg k)]
    have hmean_nn : 0 ≤ expectedInfected (sbimSingleKernel k q hq S) :=
      ProbabilityTheory.expectedInfections_nonneg _
    by_cases hS0 : S.card = 0
    · have h0 : expectedInfected (sbimSingleKernel k q hq S) = 0 := by
        linarith [show expectedInfected (sbimSingleKernel k q hq S) ≤ 0 by
          simpa [hS0] using hmean_le]
      simp only [h0, hS0, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
        add_zero] at hvar_le ⊢
      exact hvar_le
    · have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
      have h1kq : (1 : ℝ) ≤ 1 + (k : ℝ) * q := by linarith [mul_nonneg (Nat.cast_nonneg k) hq.1]
      let x : ℝ := (S.card : ℝ) * (1 + (k : ℝ) * q)
      have hx1 : 1 ≤ x := by dsimp [x]; nlinarith
      have hx_sq : x ≤ x ^ 2 := by nlinarith
      have hsq_le : (expectedInfected (sbimSingleKernel k q hq S)) ^ 2 ≤ x ^ 2 :=
        pow_le_pow_left₀ hmean_nn hmean_le 2
      have hx2 : x ^ 2 = (S.card : ℝ) ^ 2 * (1 + (k : ℝ) * q) ^ 2 := by dsimp [x]; ring
      linarith
  have hseed_M2 : (∑ S : Finset (Fin k), (ν₀ S).toReal * (S.card : ℝ) ^ 2) ≤
      (3 / 2 : ℝ) * (k : ℝ) * p := by
    rw [secondMoment_eq_variance_add_sq ν₀]
    have hvar : (∑ S : Finset (Fin k), (ν₀ S).toReal * ((S.card : ℝ) - expectedInfected ν₀) ^ 2) ≤
        expectedInfected ν₀ :=
      ProbabilityTheory.variance_card_indepInfectionPMF_le (fun _ : Fin k ↦ p) (fun _ ↦ hp)
    have hmean : expectedInfected ν₀ = (k : ℝ) * p := by
      rw [independentPrior_expectedInfected]; simp
    rw [hmean] at hvar ⊢
    nlinarith [mul_nonneg (Nat.cast_nonneg k) hp.1]
  calc
    ∑ S : Finset (Fin k), (ν₀ S).toReal *
        ∑ A : Finset (Fin k), (sbimSingleKernel k q hq S A).toReal * (A.card : ℝ) ^ 2
        ≤ ∑ S : Finset (Fin k), (ν₀ S).toReal *
            (2 * (S.card : ℝ) ^ 2 * (1 + (k : ℝ) * q) ^ 2) :=
          Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (hKS_le S) ENNReal.toReal_nonneg
    _ = (2 * (1 + (k : ℝ) * q) ^ 2) * ∑ S : Finset (Fin k), (ν₀ S).toReal * (S.card : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by ring
    _ ≤ (2 * (1 + (k : ℝ) * q) ^ 2) * ((3 / 2 : ℝ) * (k : ℝ) * p) :=
          mul_le_mul_of_nonneg_left hseed_M2 (by positivity)
    _ = 3 * (k : ℝ) * p * (1 + (k : ℝ) * q) ^ 2 := by ring

/-- Sharp repaired Chebyshev concentration bound for Appendix B (`app:provecoms`,
`main.tex:1453-1463`): for `sbimZeroInterPrior m k p q` with $m \ge 1$, $k \ge 2$, $0 < p \le 1$,
and $k p \le 1/2$, the upper tail satisfies
$$\Pr(|e^*| > 2 \mu) \le \frac{48}{m k p}.$$ -/
theorem appB_sbim_chebyshev_bound (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) (p q : ℝ)
    (hp : 0 < p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (hkp : (k : ℝ) * p ≤ 1 / 2) :
    let 𝒟 := sbimZeroInterPrior m k p q ⟨hp.1.le, hp.2⟩ hq
    ∑ e : Finset (Fin m × Fin k),
      (if 2 * expectedInfected 𝒟 < (e.card : ℝ) then (𝒟 e).toReal else 0) ≤
      48 / ((m : ℝ) * (k : ℝ) * p) := by
  intro 𝒟
  have hp' : 0 ≤ p ∧ p ≤ 1 := ⟨hp.1.le, hp.2⟩
  have hp_pos : 0 < p := hp.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let ν := sbimSingleCommunityPMF k p q hp' hq
  have hμ1_ge := sbimSingleCommunityPMF_expectedInfected_ge k hk p q hp' hq hkp
  have h1kq_pos : 0 < 1 + (k : ℝ) * q := by linarith [mul_nonneg hk_pos.le hq.1]
  have hμ1_pos : 0 < expectedInfected ν := lt_of_lt_of_le (by positivity) hμ1_ge
  have hμ_eq : expectedInfected 𝒟 = (m : ℝ) * expectedInfected ν :=
    sbimZeroInterPrior_expectedInfected_eq m k p q hp' hq
  have hμ_pos : 0 < expectedInfected 𝒟 := by rw [hμ_eq]; exact mul_pos hm_pos hμ1_pos
  have hvar1_le : (∑ A : Finset (Fin k), (ν A).toReal * ((A.card : ℝ) - expectedInfected ν) ^ 2) ≤
      3 * (k : ℝ) * p * (1 + (k : ℝ) * q) ^ 2 := by
    linarith [secondMoment_eq_variance_add_sq ν,
      sbimSingleCommunityPMF_secondMoment_le k p q hp' hq hkp, sq_nonneg (expectedInfected ν)]
  have hnum_le :
      (∑ e : Finset (Fin m × Fin k), (𝒟 e).toReal * ((e.card : ℝ) - expectedInfected 𝒟) ^ 2) ≤
      (m : ℝ) * (3 * (k : ℝ) * p * (1 + (k : ℝ) * q) ^ 2) := by
    rw [variance_sbimZeroInterPrior_eq]; exact mul_le_mul_of_nonneg_left hvar1_le hm_pos.le
  have hden_ge : ((m : ℝ) * ((1 / 4 : ℝ) * (k : ℝ) * p * (1 + (k : ℝ) * q))) ^ 2 ≤
      (expectedInfected 𝒟) ^ 2 := by
    rw [hμ_eq]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hμ1_ge hm_pos.le) 2
  calc
    ∑ e : Finset (Fin m × Fin k),
        (if 2 * expectedInfected 𝒟 < (e.card : ℝ) then (𝒟 e).toReal else 0)
        ≤ (∑ e : Finset (Fin m × Fin k), (𝒟 e).toReal * ((e.card : ℝ) - expectedInfected 𝒟) ^ 2) /
            (expectedInfected 𝒟) ^ 2 :=
              ProbabilityTheory.prob_card_gt_two_mul_le_chebyshev 𝒟 hμ_pos
    _ ≤ ((m : ℝ) * (3 * (k : ℝ) * p * (1 + (k : ℝ) * q) ^ 2)) /
          ((m : ℝ) * ((1 / 4 : ℝ) * (k : ℝ) * p * (1 + (k : ℝ) * q))) ^ 2 :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 48 / ((m : ℝ) * (k : ℝ) * p) := by
        field_simp [hm_pos.ne', hk_pos.ne', hp_pos.ne', h1kq_pos.ne']; ring

/-- Sparse-regime zero-infection bound for SBIM (`app:provecoms`): the probability that at least
one node is infected under `sbimZeroInterPrior m k p q` is at most $m k p$ (so when $m k p \to 0$,
$|e^*| = 0 \le 2\mu$ with high probability). -/
theorem appB_sbim_sparse_zero_bound (m k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    let 𝒟 := sbimZeroInterPrior m k p q hp hq
    ∑ e : Finset (Fin m × Fin k), (if 0 < e.card then (𝒟 e).toReal else 0) ≤
      (m : ℝ) * (k : ℝ) * p := by
  intro 𝒟
  have hpart : ∑ e : Finset (Fin m × Fin k), (if 0 < e.card then (𝒟 e).toReal else 0) =
      1 - (𝒟 ∅).toReal := by
    have hsum := 𝒟.sum_toReal_eq_one
    have h0 : (∅ : Finset (Fin m × Fin k)) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ _ h0] at hsum ⊢
    simp only [Finset.card_empty, lt_self_iff_false, ↓reduceIte, zero_add]
    have hcongr : ∑ e ∈ Finset.univ.erase (∅ : Finset (Fin m × Fin k)),
        (if 0 < e.card then (𝒟 e).toReal else 0) =
        ∑ e ∈ Finset.univ.erase (∅ : Finset (Fin m × Fin k)), (𝒟 e).toReal :=
      Finset.sum_congr rfl fun e he ↦ by
        simp [Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp he).1)]
    rw [hcongr]; linarith
  rw [hpart]
  dsimp only [𝒟]
  rw [sbimZeroInterPrior_empty_toReal]
  simpa [Nat.cast_mul] using one_sub_one_sub_pow_le_nat_mul hp.1 hp.2 (m * k)

/-- Unconditional order-optimality of truncated Algorithm 1 in the `ahn2023adaptive` SBIM regime
(`app:provecoms`, `main.tex:735-736, 1453-1463`): combining `appB_sbim_chebyshev_bound` with
`sec5_sbim_optimal_of_concentration_regime` removes the external concentration assumption, yielding
adaptive algorithms with `adaptiveErrorProb → 0` and
`adaptiveExpectedTests ≤ (2 / log₂(3/2) + 4) * priorEntropy 𝒟_i` whenever $k_i \ge 4$,
$k_i p_i \le 1/4$, $1 / k_i \le q_i \le 1 / 16$, and $m_i k_i p_i \to \infty$. -/
theorem appB_sbim_unconditional_optimal {ι : Type*} {l : Filter ι}
    (m k : ι → ℕ) (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hk : ∀ᶠ i in l, 4 ≤ k i)
    (hkp : ∀ᶠ i in l, (k i : ℝ) * p i ≤ 1 / 4)
    (hqk : ∀ᶠ i in l, 1 / (k i : ℝ) ≤ q i)
    (hq16 : ∀ᶠ i in l, q i ≤ 1 / 16)
    (hmkp : Tendsto (fun i ↦ (m i : ℝ) * (k i : ℝ) * p i) l atTop) :
    let 𝒟 : ∀ i, HypergraphPrior (Fin (m i) × Fin (k i)) := fun i ↦
      sbimZeroInterPrior (m i) (k i) (p i) (q i) (hp i) (hq i)
    ∃ T : ∀ i, AdaptiveAlgorithm (Fin (m i) × Fin (k i)),
      Tendsto (fun i ↦ adaptiveErrorProb (𝒟 i) (T i)) l (𝓝 0) ∧
      (∀ᶠ i in l,
        adaptiveExpectedTests (𝒟 i) (T i) ≤
          (2 / Real.logb 2 (3 / 2) + 4) * priorEntropy (𝒟 i)) := by
  classical
  intro 𝒟
  have hgood : ∀ᶠ i in l,
      1 ≤ m i ∧ 4 ≤ k i ∧ 0 < p i ∧ (k i : ℝ) * p i ≤ 1 / 4 ∧
        1 / (k i : ℝ) ≤ q i ∧ q i ≤ 1 / 16 := by
    filter_upwards [hmkp.eventually_gt_atTop 0, hk, hkp, hqk, hq16] with i hpos hki hkpi hqki hq16i
    have hm1 : 1 ≤ m i := by
      by_contra h0
      have hm0 : m i = 0 := by omega
      simp [hm0] at hpos
    have hp_pos : 0 < p i := by
      by_contra h0
      have hp0 : p i = 0 := le_antisymm (not_lt.mp h0) (hp i).1
      simp [hp0] at hpos
    exact ⟨hm1, hki, hp_pos, hkpi, hqki, hq16i⟩
  have hex : ∀ i,
      (1 ≤ m i ∧ 4 ≤ k i ∧ 0 < p i ∧ (k i : ℝ) * p i ≤ 1 / 4 ∧
        1 / (k i : ℝ) ≤ q i ∧ q i ≤ 1 / 16) →
      ∃ T : AdaptiveAlgorithm (Fin (m i) × Fin (k i)),
        adaptiveErrorProb (𝒟 i) T ≤ 48 / ((m i : ℝ) * (k i : ℝ) * p i) ∧
        adaptiveExpectedTests (𝒟 i) T ≤ (2 / Real.logb 2 (3 / 2) + 4) * priorEntropy (𝒟 i) := by
    intro i ⟨hm1, hk4, hp_pos, hkp4, hqk1, hq16_1⟩
    have hconc := appB_sbim_chebyshev_bound (m i) (k i) hm1 (by omega) (p i) (q i)
      ⟨hp_pos, (hp i).2⟩ (hq i) (by linarith)
    obtain ⟨T, hsucc, hcost⟩ := sec5_sbim_optimal_of_concentration_regime (m i) (k i) hk4
      (p i) (q i) (hp i) (hq i) hkp4 hqk1 hq16_1 (C := 2) (by norm_num) hconc
    refine ⟨T, ?_, by simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hcost⟩
    have hsum := ProbabilityTheory.hypergraphSuccessProb_add_errorProb (𝒟 i) T
    change adaptiveSuccessProb (𝒟 i) T + adaptiveErrorProb (𝒟 i) T = 1 at hsum
    linarith
  let T : ∀ i, AdaptiveAlgorithm (Fin (m i) × Fin (k i)) := fun i ↦
    if h : 1 ≤ m i ∧ 4 ≤ k i ∧ 0 < p i ∧ (k i : ℝ) * p i ≤ 1 / 4 ∧
        1 / (k i : ℝ) ≤ q i ∧ q i ≤ 1 / 16 then
      Classical.choose (hex i h)
    else .leaf ∅
  refine ⟨T, ?_, ?_⟩
  · have hupper : Tendsto (fun i ↦ 48 / ((m i : ℝ) * (k i : ℝ) * p i)) l (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hmkp).const_mul (48 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun i ↦ ProbabilityTheory.hypergraphErrorProb_nonneg (𝒟 i) (T i))
      ?_
    filter_upwards [hgood] with i hi
    dsimp only [T]; rw [dite_eq_left hi]
    exact (Classical.choose_spec (hex i hi)).1
  · filter_upwards [hgood] with i hi
    dsimp only [T]; rw [dite_eq_left hi]
    exact (Classical.choose_spec (hex i hi)).2

/-! ### Non-Vacuity Witness -/

/-- Concrete non-degenerate joint witness instantiating `appA_nikpey2022_formula` and
`appA_arasli2023_formula` on the complete graph $K_2$ on `Fin 2`, `appA_ahn2021_repaired_formula`
with non-zero inter-community transmission $q_2 = 1/2$, and `appB_sbim_chebyshev_bound` in a
non-trivial concentration regime ($\Pr(|e^*| > 2 \mu) \le 12/25$). -/
theorem part2_appendix_nonvacuity_witness :
    let K₂ : SimpleGraph (Fin 2) := ⊤
    let half : 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
    (nikpeyEdgeFaultyPrior K₂ (1 / 2) (1 / 2) half half ({0} : Finset (Fin 2))).toReal = 1 / 8 ∧
    (arasliSingleCompPrior K₂ (1 / 2) half ({0} : Finset (Fin 2))).toReal = 1 / 4 ∧
    (sbimGeneralPrior (id : Fin 2 → Fin 2) (1 / 2) (1 / 2) (1 / 2) half half half
      ({0} : Finset (Fin 2))).toReal = 1 / 8 ∧
    (let hp : 0 ≤ (1 / 8 : ℝ) ∧ (1 / 8 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
     let hq : 0 ≤ (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
     let 𝒟 := sbimZeroInterPrior 200 4 (1 / 8) (1 / 4) hp hq
     ∑ e : Finset (Fin 200 × Fin 4),
       (if 2 * expectedInfected 𝒟 < (e.card : ℝ) then (𝒟 e).toReal else 0) ≤ 12 / 25) := by
  classical
  intro K₂ half
  have hK₂_edges : K₂.edgeFinset = {s((0 : Fin 2), (1 : Fin 2))} := by
    ext e
    induction e using Sym2.ind with
    | _ u v => fin_cases u <;> fin_cases v <;> simp [K₂, Sym2.eq_swap]
  have hpow : K₂.edgeFinset.powerset = {∅, {s((0 : Fin 2), (1 : Fin 2))}} := by
    rw [hK₂_edges]; decide
  have hbot : subgraphOfEdges K₂ ∅ = ⊥ := by ext u v; simp [subgraphOfEdges_def]
  have hbot_eq : ∀ {u v : Fin 2}, (⊥ : SimpleGraph (Fin 2)).Reachable u v → u = v := fun h ↦ by
    rcases h with ⟨p⟩
    cases p with
    | nil => rfl
    | cons hadj _ => simp at hadj
  have hcut_empty : IsCutDisconnected (subgraphOfEdges K₂ ∅) ({0} : Finset (Fin 2)) := by
    rw [hbot, isCutDisconnected_def]; intro u _ v _; simp
  have hcut_edge : ¬ IsCutDisconnected (subgraphOfEdges K₂ {s((0 : Fin 2), (1 : Fin 2))})
      ({0} : Finset (Fin 2)) := by
    rw [isCutDisconnected_def]
    intro h
    exact h 0 (by simp) 1 (by decide) (by simp [subgraphOfEdges_def, K₂])
  have hfilt_cut : @Finset.filter _
      (fun A ↦ IsCutDisconnected (subgraphOfEdges K₂ A) ({0} : Finset (Fin 2)))
      (Classical.decPred _) K₂.edgeFinset.powerset = {∅} := by
    rw [hpow]; ext A; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hA, hcut⟩ ↦ hA.elim id fun h ↦ (hcut_edge (h ▸ hcut)).elim,
      fun h ↦ ⟨Or.inl h, h ▸ hcut_empty⟩⟩
  have hsc_empty : IsSingleComponent (subgraphOfEdges K₂ ∅) ({0} : Finset (Fin 2)) := by
    rw [isSingleComponent_iff_exists_comp, hbot]
    refine ⟨(⊥ : SimpleGraph (Fin 2)).connectedComponentMk 0, fun v ↦ ?_⟩
    fin_cases v
    · simp
    · constructor
      · intro h; exact ((by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))) h).elim
      · intro h; exact ((by decide : (1 : Fin 2) ≠ 0) (hbot_eq (ConnectedComponent.exact h))).elim
  have hfilt_sc : @Finset.filter _
      (fun A ↦ IsSingleComponent (subgraphOfEdges K₂ A) ({0} : Finset (Fin 2)))
      (Classical.decPred _) K₂.edgeFinset.powerset = {∅} := by
    rw [hpow]; ext A; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hA, hsc⟩ ↦ hA.elim id fun h ↦
        (hcut_edge (h ▸ ((isSingleComponent_def _ _).mp hsc).2.1)).elim,
      fun h ↦ ⟨Or.inl h, h ▸ hsc_empty⟩⟩
  have hbot_comp_card : Nat.card (⊥ : SimpleGraph (Fin 2)).ConnectedComponent = 2 := by
    let heqv : (⊥ : SimpleGraph (Fin 2)).ConnectedComponent ≃ Fin 2 :=
      { toFun := SimpleGraph.ConnectedComponent.lift id fun _ _ p _ ↦ hbot_eq ⟨p⟩
        invFun := (⊥ : SimpleGraph (Fin 2)).connectedComponentMk
        left_inv := fun c ↦ by induction c using ConnectedComponent.ind with | h _ => rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_eq_fintype_card, Fintype.card_congr heqv, Fintype.card_fin]
  have hcomp_sing : ∀ x : Fin 2, inducedCompCount (⊥ : SimpleGraph (Fin 2)) {x} = 1 := fun x ↦ by
    rw [inducedCompCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
    refine ⟨SimpleGraph.connectedComponentMk _ ⟨x, by simp⟩, fun c ↦ ?_⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h u =>
      have hu : u = ⟨x, by simp⟩ := Subtype.ext (by simpa using u.2)
      rw [hu]
  have hedge_bot : ∀ S : Finset (Fin 2), inducedEdgeCount (⊥ : SimpleGraph (Fin 2)) S = 0 :=
    fun S ↦ by
      rw [inducedEdgeCount_def, Nat.card_eq_zero]
      left
      refine ⟨fun ⟨e, he⟩ ↦ ?_⟩
      induction e using Sym2.ind with
      | _ u v => exact he
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [appA_nikpey2022_formula, hfilt_cut, Finset.sum_singleton, hbot,
      show ({0} : Finset (Fin 2))ᶜ = {1} by decide, hcomp_sing 0, hcomp_sing 1,
      hedge_bot, hedge_bot, hK₂_edges, Finset.card_singleton]
    norm_num
  · rw [appA_arasli2023_formula, hfilt_sc, Finset.sum_singleton, hbot, hbot_comp_card,
      hedge_bot, hedge_bot, hK₂_edges, Finset.card_singleton]
    norm_num
  · rw [appA_ahn2021_repaired_formula,
      show ({0} : Finset (Fin 2)).powerset = {∅, {0}} by decide,
      Finset.sum_pair (by decide),
      show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide]
    simp only [Finset.card_empty, Finset.card_singleton, Fintype.card_fin,
      Finset.sdiff_empty, Finset.sdiff_self, Finset.prod_singleton, Finset.prod_empty,
      sameCommCount_def, id_eq, Finset.filter_empty]
    rw [show ({x ∈ ({0} : Finset (Fin 2)) | x = (1 : Fin 2)}).card = 0 by decide]
    norm_num
  · intro hp hq 𝒟
    exact (appB_sbim_chebyshev_bound 200 4 (by decide) (by decide) (1 / 8) (1 / 4)
      ⟨by norm_num, hp.2⟩ hq (by norm_num)).trans (by norm_num)

end Papers.arxiv_2412_17751
