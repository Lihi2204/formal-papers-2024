module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Gao, "Lower bounds for negative
   moments of Dirichlet $L$-functions to a fixed modulus", arXiv:2412.02080,
   https://arxiv.org/abs/2412.02080v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Papers.arxiv_2412_02080.BlockProd
public import Papers.arxiv_2412_02080.Setup

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Proposition 4: Lower Bound for the Mean Square of $\mathcal{N}(\chi, k)$

Formalizes Proposition \ref{Prop4} of Peng Gao's preprint `arXiv:2412.02080v1`
(*Lower bounds for negative moments of Dirichlet $L$-functions to a fixed modulus*) under standard
Lean axioms:
$$\sum_{\chi \pmod q}^{\star} |\mathcal{N}(\chi, k)|^2 \gg_k \phi^\star(q) (\log q)^{k^2}$$
for any real $k$ (in particular any $k < 0$) and sufficiently large prime $q$.

Also provides reusable prime-block Mertens reciprocal-sum estimates, Dirichlet-polynomial length
bounds, and diagonal Euler-product bounds shared with Propositions 5 and 6.

## Main declarations

- `Papers.arxiv_2412_02080.mertensBlockErr`: explicit Mertens block reciprocal-sum error bound.
- `Papers.arxiv_2412_02080.sum_primeSet_one_div_le`: upper bound
  $\sum_{p \in P_j} 1/p \le \ell_j / N + \mathrm{mertensBlockErr}$ for $1 \le j \le R$.
- `Papers.arxiv_2412_02080.sum_biUnion_primeSet_one_div_ge`: Mertens lower bound
  $\sum_{j=1}^R \sum_{p \in P_j} 1/p \ge \log \log q - (10^M / N + \mathrm{mertensBlockErr})$.
- `Papers.arxiv_2412_02080.sum_biUnion_primeSet_one_div_le`: Mertens upper bound
  $\sum_{j=1}^R \sum_{p \in P_j} 1/p \le \log \log q + \mathrm{mertensBlockErr}$.
- `Papers.arxiv_2412_02080.prod_one_add_exp_neg_le`,
  `Papers.arxiv_2412_02080.prod_one_sub_exp_neg_ge`: uniform Euler-factor product bounds over
  strictly decreasing $\ell_j$.
- `Papers.arxiv_2412_02080.prod_blockSupport_sup_lt_rpow`: Dirichlet polynomial length bound
  $< q^{2 K / 10^M}$.
- `Papers.arxiv_2412_02080.prop4_of_params` and `Papers.arxiv_2412_02080.prop4`:
  Proposition \ref{Prop4} of `arXiv:2412.02080v1` (proved for all $k \in \mathbb{R}$,
  generalizing $k < 0$).

## Source correspondence

- `LowerBoundsNMDirichletLfcnsmodq_020.tex` (`arXiv:2412.02080v1`),
  Section 2.2 (`Proof of Proposition \ref{Prop4}`, `\eqref{5.1}`–`\eqref{orthrel}`):
  `Papers.arxiv_2412_02080.prop4_of_params`, `Papers.arxiv_2412_02080.prop4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_02080

/-! ### Prime-Block Reciprocal Estimates via Mertens's Second Theorem -/

/-- Universal error constant arising from the quantitative Mertens second theorem on prime blocks:
`|meisselMertensConstant| + 30 / log 2 + 1`. -/
noncomputable def mertensBlockErr : ℝ :=
  |EulerProduct.meisselMertensConstant| + 30 / Real.log 2 + 1

/-- Strict positivity of `mertensBlockErr`. -/
lemma mertensBlockErr_pos : 0 < mertensBlockErr := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  dsimp [mertensBlockErr]
  positivity

private lemma primesBelow_succ_eq_primesLE (n : ℕ) :
    Nat.primesBelow (n + 1) = Nat.primesLE n := by
  ext p
  rw [Nat.mem_primesBelow, Nat.lt_succ_iff, Nat.mem_primesLE]

/-- Sum of `1 / p` over `primeSet q N 1` in terms of `EulerProduct.mertensSecondSum`. -/
theorem sum_primeSet_one_one_div_eq {q N : ℕ} (hcut : 2 ≤ primeCutoff q N 1) :
    ∑ p ∈ primeSet q N 1, (1 / (p : ℝ)) =
      EulerProduct.mertensSecondSum (primeCutoff q N 1) - 1 / 2 := by
  rw [primeSet_one, primesBelow_succ_eq_primesLE, EulerProduct.mertensSecondSum_eq]
  have h2_mem : 2 ∈ Nat.primesLE ⌊primeCutoff q N 1⌋₊ := by
    rw [Nat.mem_primesLE]
    exact ⟨Nat.le_floor hcut, Nat.prime_two⟩
  have hfilt : (Nat.primesLE ⌊primeCutoff q N 1⌋₊).filter (2 < ·) =
      (Nat.primesLE ⌊primeCutoff q N 1⌋₊).erase 2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hp_le, hp_pr⟩, hp2⟩
      exact ⟨by omega, hp_le, hp_pr⟩
    · rintro ⟨hne, hp_le, hp_pr⟩
      have hp2 := hp_pr.two_le
      exact ⟨⟨hp_le, hp_pr⟩, by omega⟩
  rw [hfilt]
  have hadd : (1 / (2 : ℝ)) +
      ∑ x ∈ (Nat.primesLE ⌊primeCutoff q N 1⌋₊).erase 2, (1 / (x : ℝ)) =
      ∑ x ∈ Nat.primesLE ⌊primeCutoff q N 1⌋₊, (1 / (x : ℝ)) := by
    simpa [one_div] using Finset.add_sum_erase (Nat.primesLE ⌊primeCutoff q N 1⌋₊)
      (fun p : ℕ ↦ (1 / (p : ℝ))) h2_mem
  linarith

/-- Sum of `1 / p` over `primeSet q N j` (`2 ≤ j`) as a difference of `mertensSecondSum`. -/
theorem sum_primeSet_two_le_one_div_eq {q N j : ℕ} (hj : 2 ≤ j)
    (hmono : primeCutoff q N (j - 1) ≤ primeCutoff q N j) :
    ∑ p ∈ primeSet q N j, (1 / (p : ℝ)) =
      EulerProduct.mertensSecondSum (primeCutoff q N j) -
        EulerProduct.mertensSecondSum (primeCutoff q N (j - 1)) := by
  have hj_eq : j = (j - 2) + 2 := by omega
  have hmono' : primeCutoff q N (j - 2 + 1) ≤ primeCutoff q N (j - 2 + 2) := by
    have h1 : j - 2 + 1 = j - 1 := by omega
    have h2 : j - 2 + 2 = j := by omega
    rwa [h1, h2]
  rw [hj_eq, primeSet_succ_succ, show j - 2 + 2 - 1 = j - 2 + 1 by omega,
    primesBelow_succ_eq_primesLE, EulerProduct.mertensSecondSum_eq,
    EulerProduct.mertensSecondSum_eq]
  have hsub : Nat.primesLE ⌊primeCutoff q N (j - 2 + 1)⌋₊ ⊆
      Nat.primesLE ⌊primeCutoff q N (j - 2 + 2)⌋₊ := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hmono'), hp.2⟩
  have hsdiff :
      (Nat.primesLE ⌊primeCutoff q N (j - 2 + 2)⌋₊).filter
          (fun p : ℕ ↦ primeCutoff q N (j - 2 + 1) < (p : ℝ)) =
        Nat.primesLE ⌊primeCutoff q N (j - 2 + 2)⌋₊ \
          Nat.primesLE ⌊primeCutoff q N (j - 2 + 1)⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
    have hnn : 0 ≤ primeCutoff q N (j - 2 + 1) := primeCutoff_nonneg q N (j - 2 + 1)
    constructor
    · rintro ⟨⟨hp_le, hp_pr⟩, hgt⟩
      refine ⟨⟨hp_le, hp_pr⟩, fun ⟨hp_le', _⟩ ↦ ?_⟩
      linarith [(Nat.cast_le.mpr hp_le').trans (Nat.floor_le hnn)]
    · rintro ⟨⟨hp_le, hp_pr⟩, hnot⟩
      refine ⟨⟨hp_le, hp_pr⟩, ?_⟩
      by_contra! hle
      exact hnot ⟨Nat.le_floor hle, hp_pr⟩
  rw [hsdiff]
  exact eq_sub_of_add_eq (Finset.sum_sdiff hsub)

/-- Sum of `1 / p` over the full union $\bigcup_{j=1}^R P_j$ in terms of `mertensSecondSum`. -/
theorem sum_biUnion_primeSet_one_div_eq {q N R : ℕ} (hR1 : 1 ≤ R) (hq : 1 ≤ q)
    (hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i) (hR_pos : 0 < ell q N R)
    (hcut : 2 ≤ primeCutoff q N 1) :
    ∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ)) =
      EulerProduct.mertensSecondSum (primeCutoff q N R) - 1 / 2 := by
  have hsum_disj := (Finset.sum_biUnion (s := Finset.Icc 1 R)
    (t := primeSet q N) (f := fun p : ℕ ↦ (1 / (p : ℝ)))
    (primeSet_pairwiseDisjoint hq hanti hR_pos)).symm
  rw [hsum_disj, biUnion_primeSet_eq hR1 hq hanti hR_pos hcut,
    primesBelow_succ_eq_primesLE, EulerProduct.mertensSecondSum_eq]
  have hcutR : 2 ≤ primeCutoff q N R := by
    have hmono := primeCutoff_monoOn hq hanti hR_pos
    exact hcut.trans (hmono (Finset.mem_Icc.mpr ⟨by omega, hR1⟩)
      (Finset.mem_Icc.mpr ⟨hR1, le_rfl⟩) hR1)
  have h2_mem : 2 ∈ Nat.primesLE ⌊primeCutoff q N R⌋₊ := by
    rw [Nat.mem_primesLE]
    exact ⟨Nat.le_floor hcutR, Nat.prime_two⟩
  have hfilt : (Nat.primesLE ⌊primeCutoff q N R⌋₊).filter (2 < ·) =
      (Nat.primesLE ⌊primeCutoff q N R⌋₊).erase 2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hp_le, hp_pr⟩, hp2⟩
      exact ⟨by omega, hp_le, hp_pr⟩
    · rintro ⟨hne, hp_le, hp_pr⟩
      have hp2 := hp_pr.two_le
      exact ⟨⟨hp_le, hp_pr⟩, by omega⟩
  rw [hfilt]
  have hadd : (1 / (2 : ℝ)) +
      ∑ x ∈ (Nat.primesLE ⌊primeCutoff q N R⌋₊).erase 2, (1 / (x : ℝ)) =
      ∑ x ∈ Nat.primesLE ⌊primeCutoff q N R⌋₊, (1 / (x : ℝ)) := by
    simpa [one_div] using Finset.add_sum_erase (Nat.primesLE ⌊primeCutoff q N R⌋₊)
      (fun p : ℕ ↦ (1 / (p : ℝ))) h2_mem
  linarith

private lemma log_log_primeCutoff_eq {q N j : ℕ} (hq : 3 ≤ q) (hj : 0 < ell q N j) :
    Real.log (Real.log (primeCutoff q N j)) =
      Real.log (Real.log (q : ℝ)) - 2 * Real.log (ell q N j : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hell_pos : 0 < (ell q N j : ℝ) := by exact_mod_cast hj
  have hlog_cut : Real.log (primeCutoff q N j) = Real.log (q : ℝ) / (ell q N j : ℝ) ^ 2 := by
    rw [primeCutoff_def, Real.log_rpow hq_pos, one_div, mul_comm, div_eq_mul_inv]
  rw [hlog_cut, Real.log_div hlogq_pos.ne' (sq_pos_of_pos hell_pos).ne', Real.log_pow]
  push_cast
  ring

private lemma log_ell_prev_le_ell_div {q N j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j)
    (hj_pos : 0 < ell q N j) :
    2 * Real.log (ell q N j : ℝ) ≤ (ell q N (j + 1) : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ (ell q N j : ℝ) := by exact_mod_cast hj_pos
  have harg_nn : 0 ≤ (N : ℝ) * Real.log (ell q N j : ℝ) :=
    mul_nonneg hN_pos.le (Real.log_nonneg h1)
  have hle_ceil : (N : ℝ) * Real.log (ell q N j : ℝ) ≤
      (⌈(N : ℝ) * Real.log (ell q N j : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hstep : 2 * (N : ℝ) * Real.log (ell q N j : ℝ) ≤ (ell q N (j + 1) : ℝ) := by
    rw [ell_succ_of_one_le q N hj]
    push_cast
    linarith
  exact (le_div_iff₀ hN_pos).mpr (by linarith)

/-- Blockwise Mertens upper bound: for every `j ∈ Finset.Icc 1 R`,
`∑ p ∈ primeSet q N j, 1 / p ≤ ell q N j / N + mertensBlockErr`. -/
theorem sum_primeSet_one_div_le {q N R j : ℕ} (hN : 1 ≤ N) (hq : 3 ≤ q) (hR1 : 1 ≤ R)
    (hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i) (hR_pos : 0 < ell q N R)
    (hcut : 2 ≤ primeCutoff q N 1) (hj : j ∈ Finset.Icc 1 R) :
    ∑ p ∈ primeSet q N j, (1 / (p : ℝ)) ≤ (ell q N j : ℝ) / (N : ℝ) + mertensBlockErr := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmono := primeCutoff_monoOn (by omega : 1 ≤ q) hanti hR_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjR : j ≤ R := (Finset.mem_Icc.mp hj).2
  have hj_pos : 0 < ell q N j := ell_pos_of_pos_top hj1 hjR hR_pos
  have hcut_j : 2 ≤ primeCutoff q N j :=
    hcut.trans (hmono (Finset.mem_Icc.mpr ⟨by omega, hR1⟩) hj hj1)
  have herr_j :
      |EulerProduct.mertensSecondSum (primeCutoff q N j) -
          Real.log (Real.log (primeCutoff q N j)) - EulerProduct.meisselMertensConstant| ≤
        15 / Real.log 2 := by
    refine (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      hcut_j).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hlog2_pos (Real.log_le_log (by norm_num) hcut_j)
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · rw [sum_primeSet_one_one_div_eq hcut]
    have hm1 : EulerProduct.mertensSecondSum (primeCutoff q N 1) ≤
        Real.log (Real.log (primeCutoff q N 1)) + EulerProduct.meisselMertensConstant +
          15 / Real.log 2 := by
      linarith [(abs_le.mp herr_j).2]
    rw [log_log_primeCutoff_eq hq hj_pos] at hm1
    have hell1_ge1 : (1 : ℝ) ≤ (ell q N 1 : ℝ) := by exact_mod_cast hj_pos
    have hlog_ell1 : 0 ≤ Real.log (ell q N 1 : ℝ) := Real.log_nonneg hell1_ge1
    have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hlogq_ge1 : 1 ≤ Real.log (q : ℝ) := by
      have he : Real.exp 1 < (q : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hq_ge3
      rw [← Real.log_exp 1]
      exact (Real.log_lt_log (Real.exp_pos 1) he).le
    have harg_nn : 0 ≤ (N : ℝ) * Real.log (Real.log (q : ℝ)) :=
      mul_nonneg hN_pos.le (Real.log_nonneg hlogq_ge1)
    have hceil : (N : ℝ) * Real.log (Real.log (q : ℝ)) ≤
        (⌈(N : ℝ) * Real.log (Real.log (q : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have hloglog_le : Real.log (Real.log (q : ℝ)) ≤ (ell q N 1 : ℝ) / (N : ℝ) := by
      rw [ell_one, le_div_iff₀ hN_pos]
      push_cast
      linarith
    have hB_le : EulerProduct.meisselMertensConstant ≤ |EulerProduct.meisselMertensConstant| :=
      le_abs_self _
    have h15_pos : 0 < 15 / Real.log 2 := div_pos (by norm_num) hlog2_pos
    have h30 : (30 : ℝ) / Real.log 2 = 2 * (15 / Real.log 2) := by ring
    refine (sub_le_sub_right hm1 (1 / 2 : ℝ)).trans ?_
    dsimp only [mertensBlockErr]
    linarith [hlog_ell1, hloglog_le, hB_le, h15_pos, h30]
  · have hj_prev_mem : j - 1 ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj_prev_pos : 0 < ell q N (j - 1) :=
      ell_pos_of_pos_top (by omega) (by omega) hR_pos
    have hcut_prev : 2 ≤ primeCutoff q N (j - 1) :=
      hcut.trans (hmono (Finset.mem_Icc.mpr ⟨by omega, hR1⟩) hj_prev_mem (by omega))
    have hcut_mono : primeCutoff q N (j - 1) ≤ primeCutoff q N j :=
      hmono hj_prev_mem hj (by omega)
    rw [sum_primeSet_two_le_one_div_eq hj2 hcut_mono]
    have herr_prev :
        |EulerProduct.mertensSecondSum (primeCutoff q N (j - 1)) -
            Real.log (Real.log (primeCutoff q N (j - 1))) -
            EulerProduct.meisselMertensConstant| ≤
          15 / Real.log 2 := by
      refine (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
        hcut_prev).trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) hlog2_pos
        (Real.log_le_log (by norm_num) hcut_prev)
    have hm_j : EulerProduct.mertensSecondSum (primeCutoff q N j) ≤
        Real.log (Real.log (primeCutoff q N j)) + EulerProduct.meisselMertensConstant +
          15 / Real.log 2 := by
      linarith [(abs_le.mp herr_j).2]
    have hm_prev : Real.log (Real.log (primeCutoff q N (j - 1))) +
          EulerProduct.meisselMertensConstant - 15 / Real.log 2 ≤
        EulerProduct.mertensSecondSum (primeCutoff q N (j - 1)) := by
      linarith [(abs_le.mp herr_prev).1]
    rw [log_log_primeCutoff_eq hq hj_pos] at hm_j
    rw [log_log_primeCutoff_eq hq hj_prev_pos] at hm_prev
    have hellj_ge1 : (1 : ℝ) ≤ (ell q N j : ℝ) := by exact_mod_cast hj_pos
    have hlog_ellj : 0 ≤ Real.log (ell q N j : ℝ) := Real.log_nonneg hellj_ge1
    have hprev_le : 2 * Real.log (ell q N (j - 1) : ℝ) ≤ (ell q N j : ℝ) / (N : ℝ) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using
        log_ell_prev_le_ell_div hN (j := j - 1) (by omega) hj_prev_pos
    have hB_nn : 0 ≤ |EulerProduct.meisselMertensConstant| := abs_nonneg _
    have h30 : (30 : ℝ) / Real.log 2 = 2 * (15 / Real.log 2) := by ring
    refine (sub_le_sub hm_j hm_prev).trans ?_
    dsimp only [mertensBlockErr]
    linarith [hlog_ellj, hprev_le, hB_nn, h30]

/-- Lower bound for the full block sum $\sum_{j=1}^R \sum_{p \in P_j} 1/p$ in terms of
$\log \log q - (10^M / N + \mathrm{mertensBlockErr})$. -/
theorem sum_biUnion_primeSet_one_div_ge {q N M : ℕ} (hN : 1 ≤ N) (hq : 3 ≤ q)
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (h1 : 10 ^ M < ell q N 1) (hcut : 2 ≤ primeCutoff q N 1) :
    Real.log (Real.log (q : ℝ)) - ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr) ≤
      ∑ j ∈ Finset.Icc 1 (Rparam q N M), ∑ p ∈ primeSet q N j, (1 / (p : ℝ)) := by
  set R : ℕ := Rparam q N M
  have hR1 : 1 ≤ R := one_le_Rparam hN hq hM_bound h1
  have hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i := fun i hi ↦
    (lt_of_le_of_lt (Nat.le_self_pow (by norm_num) _)
      (ell_succ_sq_lt_of_mem_Ico hN hq hM_bound h1 hi)).le
  have hR_gt : 10 ^ M < ell q N R :=
    pow_ten_lt_ell_of_mem_Icc hN hq hM_bound h1 (Finset.mem_Icc.mpr ⟨hR1, le_rfl⟩)
  have hR_pos : 0 < ell q N R := lt_of_le_of_lt (Nat.zero_le _) hR_gt
  have hmono := primeCutoff_monoOn (by omega : 1 ≤ q) hanti hR_pos
  have hcutR : 2 ≤ primeCutoff q N R :=
    hcut.trans (hmono (Finset.mem_Icc.mpr ⟨by omega, hR1⟩)
      (Finset.mem_Icc.mpr ⟨hR1, le_rfl⟩) hR1)
  rw [sum_biUnion_primeSet_one_div_eq hR1 (by omega) hanti hR_pos hcut]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have herr :
      |EulerProduct.mertensSecondSum (primeCutoff q N R) -
          Real.log (Real.log (primeCutoff q N R)) - EulerProduct.meisselMertensConstant| ≤
        15 / Real.log 2 := by
    refine (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      hcutR).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hlog2_pos (Real.log_le_log (by norm_num) hcutR)
  have hm_ge : Real.log (Real.log (primeCutoff q N R)) +
        EulerProduct.meisselMertensConstant - 15 / Real.log 2 ≤
      EulerProduct.mertensSecondSum (primeCutoff q N R) := by
    linarith [(abs_le.mp herr).1]
  rw [log_log_primeCutoff_eq hq hR_pos] at hm_ge
  have hellR1_le : ell q N (R + 1) ≤ 10 ^ M :=
    ell_le_pow_ten_of_Rparam_lt hN hq hM_bound h1 (Nat.lt_succ_self R)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlog_ellR : 2 * Real.log (ell q N R : ℝ) ≤ (10 ^ M : ℝ) / (N : ℝ) := by
    refine (log_ell_prev_le_ell_div hN hR1 hR_pos).trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hellR1_le) hN_pos.le
  have hB_abs : -|EulerProduct.meisselMertensConstant| ≤ EulerProduct.meisselMertensConstant :=
    neg_abs_le _
  have h15_pos : 0 < 15 / Real.log 2 := div_pos (by norm_num) hlog2_pos
  have h30 : (30 : ℝ) / Real.log 2 = 2 * (15 / Real.log 2) := by ring
  refine le_trans ?_ (sub_le_sub_right hm_ge (1 / 2 : ℝ))
  dsimp only [mertensBlockErr]
  linarith [hlog_ellR, hB_abs, h15_pos, h30]

/-- Upper bound for the full block sum $\sum_{j=1}^R \sum_{p \in P_j} 1/p$ in terms of
$\log \log q + \mathrm{mertensBlockErr}$. -/
theorem sum_biUnion_primeSet_one_div_le {q N R : ℕ} (hR1 : 1 ≤ R) (hq : 3 ≤ q)
    (hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i) (hR_pos : 0 < ell q N R)
    (hcut : 2 ≤ primeCutoff q N 1) :
    ∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ)) ≤
      Real.log (Real.log (q : ℝ)) + mertensBlockErr := by
  have hmono := primeCutoff_monoOn (by omega : 1 ≤ q) hanti hR_pos
  have hcutR : 2 ≤ primeCutoff q N R :=
    hcut.trans (hmono (Finset.mem_Icc.mpr ⟨by omega, hR1⟩)
      (Finset.mem_Icc.mpr ⟨hR1, le_rfl⟩) hR1)
  rw [sum_biUnion_primeSet_one_div_eq hR1 (by omega) hanti hR_pos hcut]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have herr :
      |EulerProduct.mertensSecondSum (primeCutoff q N R) -
          Real.log (Real.log (primeCutoff q N R)) - EulerProduct.meisselMertensConstant| ≤
        15 / Real.log 2 := by
    refine (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      hcutR).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hlog2_pos (Real.log_le_log (by norm_num) hcutR)
  have hm_le : EulerProduct.mertensSecondSum (primeCutoff q N R) ≤
      Real.log (Real.log (primeCutoff q N R)) + EulerProduct.meisselMertensConstant +
        15 / Real.log 2 := by
    linarith [(abs_le.mp herr).2]
  rw [log_log_primeCutoff_eq hq hR_pos] at hm_le
  have hellR_ge1 : (1 : ℝ) ≤ (ell q N R : ℝ) := by exact_mod_cast hR_pos
  have hlog_ellR_nn : 0 ≤ Real.log (ell q N R : ℝ) := Real.log_nonneg hellR_ge1
  have hB_le : EulerProduct.meisselMertensConstant ≤ |EulerProduct.meisselMertensConstant| :=
    le_abs_self _
  have h15_pos : 0 < 15 / Real.log 2 := div_pos (by norm_num) hlog2_pos
  have h30 : (30 : ℝ) / Real.log 2 = 2 * (15 / Real.log 2) := by ring
  refine (sub_le_sub_right hm_le (1 / 2 : ℝ)).trans ?_
  dsimp only [mertensBlockErr]
  linarith [hlog_ellR_nn, hB_le, h15_pos, h30]

/-! ### Euler-Factor Product Bounds over Strictly Decreasing `ell` -/

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + 2 * t
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (2 - 1 / (1 - t)) t := fun t ht ↦ by
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hd2 := hd1.log ht1
    have hd3 := hd2.fun_add ((hasDerivAt_id t).const_mul 2)
    refine hd3.congr_deriv ?_
    field_simp [ht1]; ring
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have ht1 : t ≤ 1 / 2 := (interior_subset ht).2
        have h1t : 1 / 2 ≤ 1 - t := by linarith
        have hdiv : 1 / (1 - t) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        linarith)
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : 0 ≤ g x := hg0 ▸ hmono (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
    (Set.mem_Icc.mpr ⟨hx0, hx1⟩) hx0
  have hlog : -2 * x ≤ Real.log (1 - x) := by dsimp [g] at hgx; linarith
  calc Real.exp (-2 * x) ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.mpr hlog
    _ = 1 - x := Real.exp_log (by linarith)

/-- Sum bound $\sum_{j=1}^R \exp(-c \ell_j) \le (1 - e^{-c})^{-1}$ whenever $c > 0$ and
$\ell$ is strictly decreasing on `Finset.Icc 1 R`. -/
theorem sum_exp_neg_mul_ell_le {q N R : ℕ} {c : ℝ} (hc : 0 < c)
    (hanti : StrictAntiOn (ell q N) (Finset.Icc 1 R)) :
    ∑ j ∈ Finset.Icc 1 R, Real.exp (-c * (ell q N j : ℝ)) ≤ (1 - Real.exp (-c))⁻¹ := by
  have hinj : Set.InjOn (ell q N) (Finset.Icc 1 R) := hanti.injOn
  have himg :
      ∑ j ∈ Finset.Icc 1 R, Real.exp (-c * (ell q N j : ℝ)) =
        ∑ m ∈ (Finset.Icc 1 R).image (ell q N), Real.exp (-c * (m : ℝ)) := by
    refine (Finset.sum_image (f := fun m : ℕ ↦ Real.exp (-c * (m : ℝ)))
      fun a ha b hb hab ↦ hinj ha hb hab).symm
  rw [himg]
  have hsum_geom : Summable (fun m : ℕ ↦ (Real.exp (-c)) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hrewrite : ∀ m : ℕ, Real.exp (-c * (m : ℝ)) = (Real.exp (-c)) ^ m := fun m ↦ by
    rw [← Real.exp_nat_mul, mul_comm (m : ℝ) (-c)]
  simp_rw [hrewrite]
  calc ∑ m ∈ (Finset.Icc 1 R).image (ell q N), (Real.exp (-c)) ^ m
      ≤ ∑' m : ℕ, (Real.exp (-c)) ^ m :=
        hsum_geom.sum_le_tsum _ (fun _ _ ↦ pow_nonneg (Real.exp_pos _).le _)
    _ = (1 - Real.exp (-c))⁻¹ :=
        tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))

/-- Uniform upper bound $\prod_{j=1}^R (1 + C \exp(-c \ell_j)) \le \exp(C / (1 - e^{-c}))$ for
$C \ge 0$, $c > 0$, and strictly decreasing $\ell$ on `Finset.Icc 1 R`. -/
theorem prod_one_add_exp_neg_le {q N R : ℕ} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hanti : StrictAntiOn (ell q N) (Finset.Icc 1 R)) :
    ∏ j ∈ Finset.Icc 1 R, (1 + C * Real.exp (-c * (ell q N j : ℝ))) ≤
      Real.exp (C * (1 - Real.exp (-c))⁻¹) := by
  have hfac : ∀ j ∈ Finset.Icc 1 R,
      1 + C * Real.exp (-c * (ell q N j : ℝ)) ≤
        Real.exp (C * Real.exp (-c * (ell q N j : ℝ))) := fun j _ ↦ by
    linarith [Real.add_one_le_exp (C * Real.exp (-c * (ell q N j : ℝ)))]
  calc ∏ j ∈ Finset.Icc 1 R, (1 + C * Real.exp (-c * (ell q N j : ℝ)))
      ≤ ∏ j ∈ Finset.Icc 1 R, Real.exp (C * Real.exp (-c * (ell q N j : ℝ))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac
    _ = Real.exp (∑ j ∈ Finset.Icc 1 R, C * Real.exp (-c * (ell q N j : ℝ))) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (C * ∑ j ∈ Finset.Icc 1 R, Real.exp (-c * (ell q N j : ℝ))) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.exp (C * (1 - Real.exp (-c))⁻¹) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_exp_neg_mul_ell_le hc hanti) hC)

/-- Uniform positive lower bound
$\exp(-2 / (1 - e^{-1/2})) \le \prod_{j=1}^R (1 - \exp(-\ell_j / 2))$ whenever
`2 ≤ ell q N j` and `ell q N` is strictly decreasing on `Finset.Icc 1 R`. -/
theorem prod_one_sub_exp_neg_ge {q N R : ℕ}
    (hge2 : ∀ j ∈ Finset.Icc 1 R, 2 ≤ ell q N j)
    (hanti : StrictAntiOn (ell q N) (Finset.Icc 1 R)) :
    Real.exp (-2 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) ≤
      ∏ j ∈ Finset.Icc 1 R, (1 - Real.exp (-(ell q N j : ℝ) / 2)) := by
  have hfac : ∀ j ∈ Finset.Icc 1 R,
      Real.exp (-2 * Real.exp (-(1 / 2 : ℝ) * (ell q N j : ℝ))) ≤
        1 - Real.exp (-(ell q N j : ℝ) / 2) := fun j hj ↦ by
    have h2 : (2 : ℝ) ≤ (ell q N j : ℝ) := by exact_mod_cast hge2 j hj
    have hexp_le : Real.exp (-(1 / 2 : ℝ) * (ell q N j : ℝ)) ≤ 1 / 2 := by
      have hle1 : -(1 / 2 : ℝ) * (ell q N j : ℝ) ≤ -1 := by linarith
      calc Real.exp (-(1 / 2 : ℝ) * (ell q N j : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr hle1
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
        _ = 1 / 2 := by norm_num
    have hlow := exp_neg_two_mul_le_one_sub (Real.exp_pos _).le hexp_le
    simpa [neg_div, div_eq_mul_inv, mul_comm] using hlow
  calc Real.exp (-2 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)
      ≤ Real.exp (-2 * ∑ j ∈ Finset.Icc 1 R, Real.exp (-(1 / 2 : ℝ) * (ell q N j : ℝ))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (sum_exp_neg_mul_ell_le (by norm_num : (0 : ℝ) < 1 / 2) hanti) (by norm_num))
    _ = Real.exp (∑ j ∈ Finset.Icc 1 R, -2 * Real.exp (-(1 / 2 : ℝ) * (ell q N j : ℝ))) := by
        rw [← Finset.mul_sum]
    _ = ∏ j ∈ Finset.Icc 1 R, Real.exp (-2 * Real.exp (-(1 / 2 : ℝ) * (ell q N j : ℝ))) :=
        Real.exp_sum _ _
    _ ≤ ∏ j ∈ Finset.Icc 1 R, (1 - Real.exp (-(ell q N j : ℝ) / 2)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hfac

/-- Helper deriving `StrictAntiOn (ell q N) (Finset.Icc 1 R)` from the square-decay condition. -/
lemma strictAntiOn_ell_of_sq_lt {q N R : ℕ}
    (hsq : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ^ 2 < ell q N j) :
    StrictAntiOn (ell q N) (Finset.Icc 1 R) := by
  have hstep : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) < ell q N j := fun j hj ↦
    lt_of_le_of_lt (Nat.le_self_pow (by norm_num) _) (hsq j hj)
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  have hchain : ∀ n : ℕ, 1 ≤ n → a + n ≤ R → ell q N (a + n) < ell q N a := by
    intro n hn hle
    induction n, hn using Nat.le_induction with
    | base => exact hstep a (Finset.mem_Ico.mpr ⟨ha.1, by omega⟩)
    | succ m hm ih =>
      have h1 := ih (by omega)
      have h2 := hstep (a + m) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      exact h2.trans h1
  simpa [Nat.add_sub_cancel' hab.le] using hchain (b - a) (by omega) (by omega)

/-! ### Dirichlet Polynomial Length Bounds -/

/-- Upper bound `max 1 ((blockSupport (primeSet q N j) m).sup id) ≤ primeCutoff q N j ^ m`. -/
theorem blockSupport_sup_le_primeCutoff_pow {q N j : ℕ}
    (hcut : 1 ≤ primeCutoff q N j) (m : ℕ) :
    ((max 1 ((blockSupport (primeSet q N j) m).sup id) : ℕ) : ℝ) ≤ primeCutoff q N j ^ m := by
  have hmax_le : max 1 ((blockSupport (primeSet q N j) m).sup id) ≤
      (max 1 ((primeSet q N j).sup id)) ^ m := by
    refine max_le (one_le_pow₀ (le_max_left 1 _)) ?_
    refine Finset.sup_le fun n hn ↦ ?_
    exact (le_max_one_sup_pow_of_mem_factoredNumbers (mem_blockSupport.mp hn).1
      (mem_blockSupport.mp hn).2).2
  have hbase : ((max 1 ((primeSet q N j).sup id) : ℕ) : ℝ) ≤ primeCutoff q N j := by
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le hcut ?_
    by_cases hne : (primeSet q N j).Nonempty
    · obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
      rw [hsup]
      exact le_primeCutoff_of_mem_primeSet hp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [primeCutoff_nonneg]
  calc ((max 1 ((blockSupport (primeSet q N j) m).sup id) : ℕ) : ℝ)
      ≤ (((max 1 ((primeSet q N j).sup id)) ^ m : ℕ) : ℝ) := by exact_mod_cast hmax_le
    _ = ((max 1 ((primeSet q N j).sup id) : ℕ) : ℝ) ^ m := by push_cast; rfl
    _ ≤ primeCutoff q N j ^ m := pow_le_pow_left₀ (by positivity) hbase m

/-- Product length bound for arbitrary block degree profile `m j ≤ K * ell q N j` (`1 ≤ K`):
`∏ j ∈ Icc 1 R, max 1 ((blockSupport (primeSet q N j) (m j)).sup id) < q ^ (2 * K / 10^M)`. -/
theorem prod_blockSupport_sup_lt_rpow {q N M R K : ℕ} (hR1 : 1 ≤ R) (hq : 3 ≤ q) (hK : 1 ≤ K)
    (hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i) (hR_pos : 0 < ell q N R)
    (hcut : 2 ≤ primeCutoff q N 1)
    (hsum_ell : ∑ j ∈ Finset.Icc 1 R, (1 / (ell q N j : ℝ)) < 2 / (10 ^ M : ℝ))
    {m : ℕ → ℕ} (hm : ∀ j ∈ Finset.Icc 1 R, m j ≤ K * ell q N j) :
    ((∏ j ∈ Finset.Icc 1 R, max 1 ((blockSupport (primeSet q N j) (m j)).sup id) : ℕ) : ℝ) <
      (q : ℝ) ^ ((2 * (K : ℝ)) / (10 ^ M : ℝ)) := by
  have hmono := primeCutoff_monoOn (by omega : 1 ≤ q) hanti hR_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hfac : ∀ j ∈ Finset.Icc 1 R,
      ((max 1 ((blockSupport (primeSet q N j) (m j)).sup id) : ℕ) : ℝ) ≤
        (q : ℝ) ^ ((K : ℝ) / (ell q N j : ℝ)) := fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjR : j ≤ R := (Finset.mem_Icc.mp hj).2
    have hj_pos : 0 < ell q N j := ell_pos_of_pos_top hj1 hjR hR_pos
    have hell_pos : (0 : ℝ) < (ell q N j : ℝ) := by exact_mod_cast hj_pos
    have hcut_j : 1 ≤ primeCutoff q N j := by
      have h2 := hcut.trans (hmono (Finset.mem_Icc.mpr ⟨by omega, hR1⟩) hj hj1)
      linarith
    have hpow_le : primeCutoff q N j ^ m j ≤ primeCutoff q N j ^ (K * ell q N j) :=
      pow_le_pow_right₀ hcut_j (hm j hj)
    have hcut_pow : primeCutoff q N j ^ (K * ell q N j) =
        (q : ℝ) ^ ((K : ℝ) / (ell q N j : ℝ)) := by
      rw [primeCutoff_def, ← Real.rpow_natCast _ (K * ell q N j),
        ← Real.rpow_mul hq_pos.le]
      congr 1
      push_cast
      field_simp [hell_pos.ne']
    exact (blockSupport_sup_le_primeCutoff_pow hcut_j (m j)).trans
      (hpow_le.trans_eq hcut_pow)
  have hexp_lt : (K : ℝ) * ∑ j ∈ Finset.Icc 1 R, (1 / (ell q N j : ℝ)) <
      (2 * (K : ℝ)) / (10 ^ M : ℝ) := by
    calc (K : ℝ) * ∑ j ∈ Finset.Icc 1 R, (1 / (ell q N j : ℝ))
        < (K : ℝ) * (2 / (10 ^ M : ℝ)) := mul_lt_mul_of_pos_left hsum_ell hK_pos
      _ = (2 * (K : ℝ)) / (10 ^ M : ℝ) := by ring
  calc ((∏ j ∈ Finset.Icc 1 R, max 1 ((blockSupport (primeSet q N j) (m j)).sup id) : ℕ) : ℝ)
      = ∏ j ∈ Finset.Icc 1 R,
          ((max 1 ((blockSupport (primeSet q N j) (m j)).sup id) : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∏ j ∈ Finset.Icc 1 R, (q : ℝ) ^ ((K : ℝ) / (ell q N j : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac
    _ = (q : ℝ) ^ (∑ j ∈ Finset.Icc 1 R, ((K : ℝ) / (ell q N j : ℝ))) := by
        rw [← Real.rpow_sum_of_pos hq_pos]
    _ = (q : ℝ) ^ ((K : ℝ) * ∑ j ∈ Finset.Icc 1 R, (1 / (ell q N j : ℝ))) := by
        congr 1; simp only [div_eq_mul_inv, ← Finset.mul_sum, one_mul]
    _ < (q : ℝ) ^ ((2 * (K : ℝ)) / (10 ^ M : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt hq_gt1 hexp_lt

/-- Specialization of `prod_blockSupport_sup_lt_rpow` giving length `< q` whenever
`2 * K ≤ 10 ^ M`. -/
theorem prod_blockSupport_sup_lt_q {q N M R K : ℕ} (hR1 : 1 ≤ R) (hq : 3 ≤ q) (hK : 1 ≤ K)
    (hKM : 2 * K ≤ 10 ^ M)
    (hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i) (hR_pos : 0 < ell q N R)
    (hcut : 2 ≤ primeCutoff q N 1)
    (hsum_ell : ∑ j ∈ Finset.Icc 1 R, (1 / (ell q N j : ℝ)) < 2 / (10 ^ M : ℝ))
    {m : ℕ → ℕ} (hm : ∀ j ∈ Finset.Icc 1 R, m j ≤ K * ell q N j) :
    ∏ j ∈ Finset.Icc 1 R, max 1 ((blockSupport (primeSet q N j) (m j)).sup id) < q := by
  have hlt := prod_blockSupport_sup_lt_rpow hR1 hq hK hanti hR_pos hcut hsum_ell hm
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hexp_le : (2 * (K : ℝ)) / (10 ^ M : ℝ) ≤ 1 := by
    refine (div_le_one (by positivity)).mpr ?_
    exact_mod_cast hKM
  have hreal : ((∏ j ∈ Finset.Icc 1 R,
      max 1 ((blockSupport (primeSet q N j) (m j)).sup id) : ℕ) : ℝ) < (q : ℝ) :=
    lt_of_lt_of_le hlt ((Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp_le).trans_eq
      (Real.rpow_one _))
  exact_mod_cast hreal

/-! ### Proof of Proposition 4 -/

private lemma totient_sub_rpow_fifth_ge {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    (1 / 2 : ℝ) * (DirichletCharacter.primitiveCard ℂ q : ℝ) ≤
      (q.totient : ℝ) - (q : ℝ) ^ (1 / 5 : ℝ) := by
  rw [Nat.totient_prime hq, DirichletCharacter.primitiveCard_complex_prime hq]
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have h5 : ((q : ℝ) ^ (1 / 5 : ℝ)) ^ 5 ≤ ((q : ℝ) / 2) ^ 5 := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul hq_pos.le,
      show (1 / 5 : ℝ) * (5 : ℕ) = 1 by norm_num, Real.rpow_one, div_pow]
    have hq4 : (32 : ℝ) ≤ (q : ℝ) ^ 4 := by
      have : (3 : ℝ) ^ 4 ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hq_real 4
      linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
    rw [le_div_iff₀ (by norm_num)]
    calc (q : ℝ) * 2 ^ 5 = (q : ℝ) * 32 := by ring
      _ ≤ (q : ℝ) * (q : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hq4 hq_pos.le
      _ = (q : ℝ) ^ 5 := by ring
  have hrpow_le : (q : ℝ) ^ (1 / 5 : ℝ) ≤ (q : ℝ) / 2 :=
    (pow_le_pow_iff_left₀ (Real.rpow_nonneg hq_pos.le _) (by positivity)
      (by norm_num : 5 ≠ 0)).mp h5
  have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hq2_cast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_two]
  rw [hq1_cast, hq2_cast]
  linarith

private lemma prop4_block_lower_bound {k : ℝ} {q N M R : ℕ} (hN : Nat.ceil (10 * k ^ 2) + 1 ≤ N)
    (hM_k : 10 * (2 * k ^ 2 * mertensBlockErr + k ^ 4 / 2) ≤ (10 ^ M : ℝ))
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (hq3 : 3 ≤ q) (h1 : 10 ^ M < ell q N 1) (hcut2 : 2 ≤ primeCutoff q N 1)
    (hR : R = Rparam q N M)
    (hanti_le : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ≤ ell q N j) (hR1 : 1 ≤ R)
    (hR_pos : 0 < ell q N R) {j : ℕ} (hj : j ∈ Finset.Icc 1 R) :
    (1 - Real.exp (-(ell q N j : ℝ) / 2)) *
        Real.exp (k ^ 2 * (∑ p ∈ primeSet q N j, (1 / (p : ℝ))) -
          (k ^ 4 / 2) * (∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2))) ≤
      ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight (k ^ 2) n := by
  subst hR
  have hN1 : 1 ≤ N := by omega
  have hj_gt : 10 ^ M < ell q N j :=
    pow_ten_lt_ell_of_mem_Icc hN1 hq3 hM_bound h1 hj
  have hj_pos : 0 < ell q N j := lt_of_le_of_lt (Nat.zero_le _) hj_gt
  have hP_j : ∀ p ∈ primeSet q N j, p.Prime := fun p hp ↦ prime_of_mem_primeSet hp
  set Dj : ℝ := ∏ p ∈ primeSet q N j, ∑ a ∈ Finset.range (ell q N j + 1),
    (k ^ 2 / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2
  set Sj : ℝ := ∑ p ∈ primeSet q N j, (1 / (p : ℝ))
  set Tj : ℝ := ∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2)
  have hDj_ge : Real.exp (k ^ 2 * Sj - (k ^ 4 / 2) * Tj) ≤ Dj := by
    simpa [Dj, Sj, Tj, show (k ^ 2) ^ 2 = k ^ 4 by ring] using
      exp_sub_le_prod_diagWeight hP_j (sq_nonneg k) hj_pos
  have htail_ge := sum_blockSupport_diagWeight_ge hP_j (sq_nonneg k) (r := 3) (by norm_num)
    (ell q N j)
  change Dj - (3 : ℝ) ^ (-(ell q N j : ℝ)) * Real.exp ((3 * k ^ 2) * Sj) ≤
    ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight (k ^ 2) n at htail_ge
  have hTj_le : Tj ≤ 1 := sum_prime_one_div_sq_le_one hP_j
  have hDj_ge_exp : Real.exp (k ^ 2 * Sj - k ^ 4 / 2) ≤ Dj := by
    refine (Real.exp_le_exp.mpr ?_).trans hDj_ge
    nlinarith [sq_nonneg (k ^ 2)]
  have hSj_le : Sj ≤ (ell q N j : ℝ) / (N : ℝ) + mertensBlockErr :=
    sum_primeSet_one_div_le hN1 hq3 hR1 hanti_le hR_pos hcut2 hj
  have hlog3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hellj_real : (10 ^ M : ℝ) < (ell q N j : ℝ) := by exact_mod_cast hj_gt
  have hN_ge : 10 * k ^ 2 ≤ (N : ℝ) := by
    have hceil_le : 10 * k ^ 2 ≤ (Nat.ceil (10 * k ^ 2) : ℝ) := Nat.le_ceil _
    have hN_cast : ((Nat.ceil (10 * k ^ 2) : ℝ)) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (10 * k ^ 2) ≤ N)
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hterm1 : 2 * k ^ 2 * ((ell q N j : ℝ) / (N : ℝ)) ≤ (ell q N j : ℝ) / 5 := by
    rw [mul_div_assoc', div_le_div_iff₀ hN_pos (by norm_num)]
    nlinarith
  have hterm2 : 2 * k ^ 2 * mertensBlockErr + k ^ 4 / 2 ≤ (ell q N j : ℝ) / 10 := by
    linarith
  have hexp_cmp : -(ell q N j : ℝ) * Real.log 3 + (3 * k ^ 2) * Sj ≤
      -(ell q N j : ℝ) / 2 + (k ^ 2 * Sj - k ^ 4 / 2) := by
    have hdiff : 2 * k ^ 2 * Sj + k ^ 4 / 2 ≤ (3 / 10 : ℝ) * (ell q N j : ℝ) := by
      calc 2 * k ^ 2 * Sj + k ^ 4 / 2
          ≤ 2 * k ^ 2 * ((ell q N j : ℝ) / (N : ℝ) + mertensBlockErr) + k ^ 4 / 2 := by
            gcongr
        _ = 2 * k ^ 2 * ((ell q N j : ℝ) / (N : ℝ)) +
              (2 * k ^ 2 * mertensBlockErr + k ^ 4 / 2) := by ring
        _ ≤ (ell q N j : ℝ) / 5 + (ell q N j : ℝ) / 10 := add_le_add hterm1 hterm2
        _ = (3 / 10 : ℝ) * (ell q N j : ℝ) := by ring
    nlinarith
  have htail_le : (3 : ℝ) ^ (-(ell q N j : ℝ)) * Real.exp ((3 * k ^ 2) * Sj) ≤
      Real.exp (-(ell q N j : ℝ) / 2) * Dj := by
    calc (3 : ℝ) ^ (-(ell q N j : ℝ)) * Real.exp ((3 * k ^ 2) * Sj)
        = Real.exp (-(ell q N j : ℝ) * Real.log 3) * Real.exp ((3 * k ^ 2) * Sj) := by
          rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
      _ = Real.exp (-(ell q N j : ℝ) * Real.log 3 + (3 * k ^ 2) * Sj) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(ell q N j : ℝ) / 2 + (k ^ 2 * Sj - k ^ 4 / 2)) :=
          Real.exp_le_exp.mpr hexp_cmp
      _ = Real.exp (-(ell q N j : ℝ) / 2) * Real.exp (k ^ 2 * Sj - k ^ 4 / 2) :=
          Real.exp_add _ _
      _ ≤ Real.exp (-(ell q N j : ℝ) / 2) * Dj :=
          mul_le_mul_of_nonneg_left hDj_ge_exp (Real.exp_pos _).le
  have hsub_ge : (1 - Real.exp (-(ell q N j : ℝ) / 2)) * Dj ≤
      Dj - (3 : ℝ) ^ (-(ell q N j : ℝ)) * Real.exp ((3 * k ^ 2) * Sj) := by
    linarith
  have hexp_lt1 : Real.exp (-(ell q N j : ℝ) / 2) < 1 := by
    have : (0 : ℝ) < (ell q N j : ℝ) := by positivity
    exact Real.exp_lt_one_iff.mpr (by linarith)
  calc (1 - Real.exp (-(ell q N j : ℝ) / 2)) *
        Real.exp (k ^ 2 * Sj - (k ^ 4 / 2) * Tj)
      ≤ (1 - Real.exp (-(ell q N j : ℝ) / 2)) * Dj :=
        mul_le_mul_of_nonneg_left hDj_ge (by linarith)
    _ ≤ Dj - (3 : ℝ) ^ (-(ell q N j : ℝ)) * Real.exp ((3 * k ^ 2) * Sj) := hsub_ge
    _ ≤ ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight (k ^ 2) n := htail_ge

/-- Explicit parameter-form lower bound for the primitive mean square of `curlyN`: for any
`k : ℝ`, large `N, M`, and prime `q` satisfying the setup conditions,
$\sum_{\chi \pmod q}^\star |\mathcal{N}(\chi, k)|^2$ is bounded below by
`C4 * primitiveCard ℂ q * (log q) ^ (k ^ 2)`. -/
theorem prop4_of_params {k : ℝ} {N M q : ℕ}
    (hN : Nat.ceil (10 * k ^ 2) + 1 ≤ N) (hM2 : 2 ≤ M)
    (hM_k : 10 * (2 * k ^ 2 * mertensBlockErr + k ^ 4 / 2) ≤ (10 ^ M : ℝ))
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (hq : q.Prime) (hq3 : 3 ≤ q) (h1 : 10 ^ M < ell q N 1) (hcut : 3 ≤ primeCutoff q N 1) :
    let R := Rparam q N M
    let C4 : ℝ := (1 / 2 : ℝ) *
      Real.exp (-2 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ -
        k ^ 2 * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr) - k ^ 4 / 2)
    0 < C4 ∧
      C4 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) ≤
        ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖curlyN q N R χ k‖ ^ 2 := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  have hN1 : 1 ≤ N := by omega
  have hcut2 : 2 ≤ primeCutoff q N 1 := by linarith
  set R : ℕ := Rparam q N M
  set C4 : ℝ := (1 / 2 : ℝ) *
    Real.exp (-2 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ -
      k ^ 2 * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr) - k ^ 4 / 2)
  refine ⟨by positivity, ?_⟩
  have hR1 : 1 ≤ R := one_le_Rparam hN1 hq3 hM_bound h1
  have hsq : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ^ 2 < ell q N j :=
    fun j hj ↦ ell_succ_sq_lt_of_mem_Ico hN1 hq3 hM_bound h1 hj
  have hanti_le : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ≤ ell q N j := fun j hj ↦
    (lt_of_le_of_lt (Nat.le_self_pow (by norm_num) _) (hsq j hj)).le
  have hanti_strict : StrictAntiOn (ell q N) (Finset.Icc 1 R) :=
    strictAntiOn_ell_of_sq_lt hsq
  have hR_gt : 10 ^ M < ell q N R :=
    pow_ten_lt_ell_of_mem_Icc hN1 hq3 hM_bound h1 (Finset.mem_Icc.mpr ⟨hR1, le_rfl⟩)
  have hR_pos : 0 < ell q N R := lt_of_le_of_lt (Nat.zero_le _) hR_gt
  have hdisj : (Finset.Icc 1 R : Set ℕ).PairwiseDisjoint (primeSet q N) :=
    primeSet_pairwiseDisjoint (by omega) hanti_le hR_pos
  have hdisj' : ∀ i ∈ Finset.Icc 1 R, ∀ j ∈ Finset.Icc 1 R, i ≠ j →
      Disjoint (primeSet q N i) (primeSet q N j) := fun i hi j hj hij ↦ hdisj hi hj hij
  have hP_prime : ∀ j ∈ Finset.Icc 1 R, ∀ p ∈ primeSet q N j, p.Prime :=
    fun _ _ _ hp ↦ prime_of_mem_primeSet hp
  have hsum_ell : ∑ j ∈ Finset.Icc 1 R, (1 / (ell q N j : ℝ)) < 2 / (10 ^ M : ℝ) :=
    sum_one_div_ell_Rparam_lt hN1 hq3 hM_bound h1
  let S : ℕ → Finset ℕ := fun j ↦ blockSupport (primeSet q N j) (ell q N j)
  let c_coeff : ℕ → ℂ := fun n ↦
    (((k ^ ArithmeticFunction.cardFactors n / (wWeight n : ℝ)) *
      (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hS_fact : ∀ j ∈ Finset.Icc 1 R, ∀ n ∈ S j, n ∈ Nat.factoredNumbers (primeSet q N j) :=
    fun j _ n hn ↦ (mem_blockSupport.mp hn).1
  have hN_j_eq : ∀ (χ : DirichletCharacter ℂ q) (j : ℕ), j ∈ Finset.Icc 1 R →
      curlyN_j q N j χ k = ∑ n ∈ S j, c_coeff n * χ n := fun χ j hj ↦ by
    rw [curlyN_j_def, polyP_def]
    exact truncExp_primeSum_dirichletCharacter_eq_sum_blockSupport χ
      (fun p hp ↦ prime_of_mem_primeSet hp) k (ell q N j)
  have hN_prod_eq : ∀ χ : DirichletCharacter ℂ q,
      curlyN q N R χ k = ∏ j ∈ Finset.Icc 1 R, ∑ n ∈ S j, c_coeff n * χ n := fun χ ↦ by
    rw [curlyN_def]
    exact Finset.prod_congr rfl fun j hj ↦ hN_j_eq χ j hj
  have hN_sum_eq : ∀ χ : DirichletCharacter ℂ q,
      curlyN q N R χ k =
        ∑ n ∈ multiBlockSupport (Finset.Icc 1 R) (primeSet q N) (ell q N),
          c_coeff n * χ n := fun χ ↦ by
    rw [curlyN_def]
    simp_rw [curlyN_j_def, polyP_def]
    exact prod_truncExp_primeSum_const_dirichletCharacter_eq_sum χ hP_prime hdisj' k (ell q N)
  let N_len : ℕ := ∏ j ∈ Finset.Icc 1 R, max 1 ((S j).sup id)
  have hlen_rpow : (N_len : ℝ) < (q : ℝ) ^ (2 / (10 ^ M : ℝ)) := by
    simpa [N_len, S, Nat.cast_one, mul_one] using
      prod_blockSupport_sup_lt_rpow hR1 hq3 (K := 1) le_rfl hanti_le hR_pos hcut2 hsum_ell
        (fun j _ ↦ by rw [one_mul])
  have h10M_ge10 : (10 : ℝ) ≤ (10 ^ M : ℝ) := by
    have : 10 ≤ 10 ^ M := calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hlen_fifth : (N_len : ℝ) ≤ (q : ℝ) ^ (1 / 5 : ℝ) := by
    refine hlen_rpow.le.trans (Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hlen_lt_q : N_len < q := by
    refine prod_blockSupport_sup_lt_q hR1 hq3 (K := 1) le_rfl (by
      calc 2 * 1 = 2 := by norm_num
        _ ≤ 10 ^ 2 := by norm_num
        _ ≤ 10 ^ M := Nat.pow_le_pow_right (by norm_num) hM2)
      hanti_le hR_pos hcut2 hsum_ell (fun j _ ↦ by rw [one_mul])
  let D_prod : ℝ := ∏ j ∈ Finset.Icc 1 R,
    ∑ n ∈ S j, diagWeight (k ^ 2) n
  have hD_prod_eq : ∏ j ∈ Finset.Icc 1 R, ∑ n ∈ S j, ‖c_coeff n‖ ^ 2 = D_prod := by
    refine Finset.prod_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers (mem_blockSupport.mp hn).1
    exact norm_sq_blockCoeff_eq_diagWeight k hn0
  have hD_sum_eq : ∑ n ∈ multiBlockSupport (Finset.Icc 1 R) (primeSet q N) (ell q N),
      ‖c_coeff n‖ ^ 2 = D_prod := by
    have h1 : ∀ n ∈ multiBlockSupport (Finset.Icc 1 R) (primeSet q N) (ell q N),
        ‖c_coeff n‖ ^ 2 = diagWeight (k ^ 2) n := fun n hn ↦ by
      have hn0 : n ≠ 0 :=
        Nat.ne_zero_of_mem_factoredNumbers ((mem_multiBlockSupport hdisj').mp hn).1
      exact norm_sq_blockCoeff_eq_diagWeight k hn0
    rw [Finset.sum_congr rfl h1, sum_multiBlockSupport_diagWeight_eq_prod hdisj' (k ^ 2) (ell q N)]
  have hD_nn : 0 ≤ D_prod := Finset.prod_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ diagWeight_nonneg (sq_nonneg k) _
  have horth : ∑ χ : DirichletCharacter ℂ q, ‖curlyN q N R χ k‖ ^ 2 =
      (q.totient : ℝ) * D_prod := by
    simp_rw [hN_prod_eq]
    rw [sum_dirichletCharacter_norm_sq_prod_of_prime hq hdisj' hS_fact hlen_lt_q, hD_prod_eq]
  have htriv_le : ‖curlyN q N R (1 : DirichletCharacter ℂ q) k‖ ^ 2 ≤
      (q : ℝ) ^ (1 / 5 : ℝ) * D_prod := by
    rw [hN_sum_eq]
    have hsub_len : multiBlockSupport (Finset.Icc 1 R) (primeSet q N) (ell q N) ⊆
        Finset.Icc 1 N_len := fun n hn ↦ by
      rw [← factoredProdFinset_blockSupport_eq_multiBlockSupport hdisj'] at hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩
    refine (norm_sum_dirichletCharacter_sq_le (1 : DirichletCharacter ℂ q) hsub_len _).trans ?_
    rw [hD_sum_eq]
    exact mul_le_mul_of_nonneg_right hlen_fifth hD_nn
  have hprim_eq :
      ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖curlyN q N R χ k‖ ^ 2 =
        (∑ χ : DirichletCharacter ℂ q, ‖curlyN q N R χ k‖ ^ 2) -
          ‖curlyN q N R (1 : DirichletCharacter ℂ q) k‖ ^ 2 := by
    rw [DirichletCharacter.primitiveFinset_def]
    exact sum_dirichletCharacter_isPrimitive_eq_sub hq (fun χ ↦ ‖curlyN q N R χ k‖ ^ 2)
  have hstep_prim :
      (1 / 2 : ℝ) * (DirichletCharacter.primitiveCard ℂ q : ℝ) * D_prod ≤
        ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖curlyN q N R χ k‖ ^ 2 := by
    rw [hprim_eq, horth]
    have htot := mul_le_mul_of_nonneg_right (totient_sub_rpow_fifth_ge hq hq3) hD_nn
    linarith
  have hblock_ge : ∀ j ∈ Finset.Icc 1 R,
      (1 - Real.exp (-(ell q N j : ℝ) / 2)) *
          Real.exp (k ^ 2 * (∑ p ∈ primeSet q N j, (1 / (p : ℝ))) -
            (k ^ 4 / 2) * (∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2))) ≤
        ∑ n ∈ S j, diagWeight (k ^ 2) n := fun j hj ↦
    prop4_block_lower_bound hN hM_k hM_bound hq3 h1 hcut2 rfl hanti_le hR1 hR_pos hj
  have hD_ge : Real.exp (-2 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ -
        k ^ 2 * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr) - k ^ 4 / 2) *
      Real.log (q : ℝ) ^ (k ^ 2) ≤ D_prod := by
    have hfac_nn : ∀ j ∈ Finset.Icc 1 R,
        0 ≤ (1 - Real.exp (-(ell q N j : ℝ) / 2)) *
          Real.exp (k ^ 2 * (∑ p ∈ primeSet q N j, (1 / (p : ℝ))) -
            (k ^ 4 / 2) * (∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2))) := fun j hj ↦ by
      have hj_gt : 10 ^ M < ell q N j :=
        pow_ten_lt_ell_of_mem_Icc hN1 hq3 hM_bound h1 hj
      have hj_pos : (0 : ℝ) < (ell q N j : ℝ) := by
        exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hj_gt
      have hexp_le1 : Real.exp (-(ell q N j : ℝ) / 2) ≤ 1 :=
        (Real.exp_lt_one_iff.mpr (by linarith)).le
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have hprod_ge := Finset.prod_le_prod₀ hfac_nn hblock_ge
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hprod_ge
    have hdisj_sq :
        ∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2) ≤ 1 := by
      rw [← Finset.sum_biUnion (s := Finset.Icc 1 R) (t := primeSet q N)
        (f := fun p : ℕ ↦ (1 / (p : ℝ) ^ 2)) hdisj]
      refine sum_prime_one_div_sq_le_one fun p hp ↦ ?_
      rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
      exact prime_of_mem_primeSet hpj
    have hS_ge := sum_biUnion_primeSet_one_div_ge hN1 hq3 hM_bound h1 hcut2
    have hge2 : ∀ j ∈ Finset.Icc 1 R, 2 ≤ ell q N j := fun j hj ↦
      two_le_ell_of_one_le hN1 hq3 (Finset.mem_Icc.mp hj).1
    have hpref_ge := prod_one_sub_exp_neg_ge hge2 hanti_strict
    have hmain_ge :
        Real.exp (k ^ 2 * (Real.log (Real.log (q : ℝ)) -
          ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr)) - k ^ 4 / 2) ≤
        Real.exp (k ^ 2 * (∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) -
          k ^ 4 / 2 * ∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
      have hk4 : 0 ≤ k ^ 4 / 2 := by positivity
      nlinarith
    have hlogq_gt1 : 1 < Real.log (q : ℝ) := by
      have hq3' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have he : Real.exp 1 < (q : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hq3'
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) he
    have hlogq_pos : 0 < Real.log (q : ℝ) := zero_lt_one.trans hlogq_gt1
    have hrpow_log : Real.exp (k ^ 2 * Real.log (Real.log (q : ℝ))) =
        Real.log (q : ℝ) ^ (k ^ 2) := by
      rw [Real.rpow_def_of_pos hlogq_pos, mul_comm]
    calc Real.exp (-2 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ -
            k ^ 2 * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr) - k ^ 4 / 2) *
          Real.log (q : ℝ) ^ (k ^ 2)
        = Real.exp (-2 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) *
            Real.exp (k ^ 2 * (Real.log (Real.log (q : ℝ)) -
              ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr)) - k ^ 4 / 2) := by
          rw [← hrpow_log, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
      _ ≤ (∏ j ∈ Finset.Icc 1 R, (1 - Real.exp (-(ell q N j : ℝ) / 2))) *
            Real.exp (k ^ 2 * (∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) -
              k ^ 4 / 2 * ∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2)) :=
          mul_le_mul hpref_ge hmain_ge (Real.exp_pos _).le
            (Finset.prod_nonneg fun j hj ↦ by
              have hj_gt : 10 ^ M < ell q N j :=
                pow_ten_lt_ell_of_mem_Icc hN1 hq3 hM_bound h1 hj
              have hj_pos : (0 : ℝ) < (ell q N j : ℝ) := by
                exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hj_gt
              have : Real.exp (-(ell q N j : ℝ) / 2) ≤ 1 :=
                (Real.exp_lt_one_iff.mpr (by linarith)).le
              linarith)
      _ ≤ D_prod := hprod_ge
  have hprim_nn : 0 ≤ (1 / 2 : ℝ) * (DirichletCharacter.primitiveCard ℂ q : ℝ) := by positivity
  calc C4 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2)
      = (1 / 2 : ℝ) * (DirichletCharacter.primitiveCard ℂ q : ℝ) *
          (Real.exp (-2 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ -
            k ^ 2 * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr) - k ^ 4 / 2) *
            Real.log (q : ℝ) ^ (k ^ 2)) := by dsimp [C4]; ring
    _ ≤ (1 / 2 : ℝ) * (DirichletCharacter.primitiveCard ℂ q : ℝ) * D_prod :=
        mul_le_mul_of_nonneg_left hD_ge hprim_nn
    _ ≤ ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖curlyN q N R χ k‖ ^ 2 := hstep_prim

/-- Mean-square lower bound for `curlyN`: for any `k : ℝ`, there exist parameters `(N, M)` and
thresholds `(C4, Q₀)` depending only on `k` such that for every prime `q ≥ Q₀`,
$\sum_{\chi \pmod q}^\star |\mathcal{N}(\chi, k)|^2 \ge C_4 \phi^\star(q) (\log q)^{k^2}$. -/
theorem prop4 (k : ℝ) :
    ∃ N M : ℕ, ∃ C4 > 0, ∃ Q₀ : ℕ, ∀ {q : ℕ}, q.Prime → Q₀ ≤ q →
      let R := Rparam q N M
      C4 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) ≤
        ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖curlyN q N R χ k‖ ^ 2 := by
  let N : ℕ := Nat.ceil (10 * k ^ 2) + 1
  obtain ⟨M₀, _, hM₀⟩ := exists_M_large_for_N N
  let M_req : ℕ := max M₀ (max 2 (Nat.ceil (10 * (2 * k ^ 2 * mertensBlockErr + k ^ 4 / 2)) + 1))
  have hM_bound : ∀ x : ℝ, (10 ^ M_req : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x :=
    hM₀ M_req (le_max_left _ _)
  have hM_k : 10 * (2 * k ^ 2 * mertensBlockErr + k ^ 4 / 2) ≤ (10 ^ M_req : ℝ) := by
    have h1 : Nat.ceil (10 * (2 * k ^ 2 * mertensBlockErr + k ^ 4 / 2)) + 1 ≤ M_req :=
      (le_max_right 2 _).trans (le_max_right M₀ _)
    have hpow : M_req ≤ 10 ^ M_req := by
      have : ∀ m : ℕ, m ≤ 10 ^ m := fun m ↦ by
        induction m with
        | zero => norm_num
        | succ m ih =>
          have h10m : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
          rw [pow_succ']
          nlinarith
      exact this M_req
    have hceil : 10 * (2 * k ^ 2 * mertensBlockErr + k ^ 4 / 2) ≤
        (Nat.ceil (10 * (2 * k ^ 2 * mertensBlockErr + k ^ 4 / 2)) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (10 * (2 * k ^ 2 * mertensBlockErr + k ^ 4 / 2)) : ℝ) ≤
        (10 ^ M_req : ℝ) := by
      exact_mod_cast (by
        omega : Nat.ceil (10 * (2 * k ^ 2 * mertensBlockErr + k ^ 4 / 2)) ≤ 10 ^ M_req)
    linarith
  let B : ℝ := max (Real.exp (10 ^ M_req : ℝ)) (((8 * (N : ℝ) + 2) ^ 2 * 2) ^ 2)
  let Q₀ : ℕ := ⌈Real.exp B⌉₊ + 3
  let C4 : ℝ := (1 / 2 : ℝ) *
    Real.exp (-2 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ -
      k ^ 2 * ((10 ^ M_req : ℝ) / (N : ℝ) + mertensBlockErr) - k ^ 4 / 2)
  refine ⟨N, M_req, C4, by positivity, Q₀, fun {q} hq hqQ ↦ ?_⟩
  have hq3 : 3 ≤ q := by omega
  have hq_exp : Real.exp B < (q : ℝ) := by
    have hlt : Real.exp B ≤ (⌈Real.exp B⌉₊ : ℝ) := Nat.le_ceil _
    have hq0 : (⌈Real.exp B⌉₊ : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp B⌉₊ < q)
    linarith
  have hu_gt : B < Real.log (q : ℝ) := by
    rw [← Real.log_exp B]
    exact Real.log_lt_log (Real.exp_pos B) hq_exp
  have hu_exp : Real.exp (10 ^ M_req : ℝ) < Real.log (q : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hu_gt
  have hu_pos : 0 < Real.log (q : ℝ) := lt_trans (Real.exp_pos _) hu_exp
  have hloglog : (10 ^ M_req : ℝ) < Real.log (Real.log (q : ℝ)) := by
    rw [← Real.log_exp (10 ^ M_req : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hu_exp
  have h1 : 10 ^ M_req < ell q N 1 := by
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have h10_pos : (0 : ℝ) < (10 ^ M_req : ℝ) := by positivity
    have h10_lt : (10 ^ M_req : ℝ) < (N : ℝ) * Real.log (Real.log (q : ℝ)) := by
      have hmul : 1 * (10 ^ M_req : ℝ) < (N : ℝ) * Real.log (Real.log (q : ℝ)) :=
        mul_lt_mul' hN_real hloglog h10_pos.le (by positivity)
      linarith
    have hceil : (N : ℝ) * Real.log (Real.log (q : ℝ)) ≤
        (⌈(N : ℝ) * Real.log (Real.log (q : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : ((10 ^ M_req : ℕ) : ℝ) < (ell q N 1 : ℝ) := by
      rw [ell_one]; push_cast; linarith
    exact_mod_cast hcast
  have hcut : 3 ≤ primeCutoff q N 1 := by
    have hu_ge1 : 1 ≤ Real.log (q : ℝ) := by
      have : (1 : ℝ) ≤ Real.exp (10 ^ M_req : ℝ) := Real.one_le_exp (by positivity)
      linarith
    have hlog3_le : (ell q N 1 : ℝ) ^ 2 * Real.log 3 ≤ Real.log (q : ℝ) := by
      have hlog_u : Real.log (Real.log (q : ℝ)) <
          4 * Real.sqrt (Real.sqrt (Real.log (q : ℝ))) := by
        set y := Real.sqrt (Real.sqrt (Real.log (q : ℝ)))
        have hy : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hu_pos)
        have hy4 : y ^ 4 = Real.log (q : ℝ) := by
          calc y ^ 4 = (Real.sqrt (Real.sqrt (Real.log (q : ℝ))) ^ 2) ^ 2 := by ring
            _ = Real.sqrt (Real.log (q : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
            _ = Real.log (q : ℝ) := Real.sq_sqrt hu_pos.le
        have hlog : Real.log (Real.log (q : ℝ)) = 4 * Real.log y := by
          rw [← hy4, Real.log_pow]; norm_num
        linarith [Real.log_le_sub_one_of_pos hy]
      have harg_nn : 0 ≤ (N : ℝ) * Real.log (Real.log (q : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg hu_ge1)
      have hell1_lt : (ell q N 1 : ℝ) <
          (8 * (N : ℝ) + 2) * Real.sqrt (Real.sqrt (Real.log (q : ℝ))) := by
        rw [ell_one]; push_cast
        have hceil_lt := Nat.ceil_lt_add_one harg_nn
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity,
          show (1 : ℝ) ≤ Real.sqrt (Real.sqrt (Real.log (q : ℝ))) from
            Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hu_ge1)]
      have hell1_sq : (ell q N 1 : ℝ) ^ 2 <
          (8 * (N : ℝ) + 2) ^ 2 * Real.sqrt (Real.log (q : ℝ)) := by
        have hsq' := pow_lt_pow_left₀ hell1_lt (Nat.cast_nonneg (ell q N 1)) (by norm_num : 2 ≠ 0)
        rwa [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)] at hsq'
      have hu_sq_bound : ((8 * (N : ℝ) + 2) ^ 2 * 2) ^ 2 < Real.log (q : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hu_gt
      have hsqrt_bound : (8 * (N : ℝ) + 2) ^ 2 * 2 ≤ Real.sqrt (Real.log (q : ℝ)) :=
        Real.le_sqrt_of_sq_le hu_sq_bound.le
      have hlog3_lt2 : Real.log 3 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq' : (27 / 10 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
          pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hsq'
        norm_num at hsq'
        linarith
      calc (ell q N 1 : ℝ) ^ 2 * Real.log 3
          ≤ ((8 * (N : ℝ) + 2) ^ 2 * Real.sqrt (Real.log (q : ℝ))) * 2 :=
            mul_le_mul hell1_sq.le hlog3_lt2.le (Real.log_nonneg (by norm_num)) (by positivity)
        _ = ((8 * (N : ℝ) + 2) ^ 2 * 2) * Real.sqrt (Real.log (q : ℝ)) := by ring
        _ ≤ Real.sqrt (Real.log (q : ℝ)) * Real.sqrt (Real.log (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hsqrt_bound (Real.sqrt_nonneg _)
        _ = Real.log (q : ℝ) := Real.mul_self_sqrt hu_pos.le
    have hell1_pos : 0 < (ell q N 1 : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h1
    have hdiv : Real.log 3 ≤ Real.log (q : ℝ) / (ell q N 1 : ℝ) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hell1_pos)).mpr (by linarith)
    have hcut_pos : 0 < primeCutoff q N 1 :=
      Real.rpow_pos_of_pos (by exact_mod_cast hq.pos) _
    rw [← Real.log_le_log_iff (by norm_num) hcut_pos, primeCutoff_def,
      Real.log_rpow (by exact_mod_cast hq.pos)]
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  exact (prop4_of_params (k := k) le_rfl ((le_max_left 2 _).trans (le_max_right M₀ _))
    hM_k hM_bound hq hq3 h1 hcut).2

end Papers.arxiv_2412_02080
