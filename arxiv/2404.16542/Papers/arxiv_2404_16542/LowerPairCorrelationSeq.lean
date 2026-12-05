module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos, "On
   inhomogeneous Poissonian pair correlations", arXiv:2404.16542v1,
   https://arxiv.org/abs/2404.16542v1, DOI: https://doi.org/10.1017/s0305004125000301. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.InhomPairCorrelation.Basic

import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Block-Recursive Sequence and Empirical Distribution Bounds

Constructs the dyadic block-interleaving sequence `counterexampleSeq γ ε` from the binary van
der Corput sequence and establishes its range, block-index structure, finite-prefix empirical
distribution error bounds, and limiting density integral on $[0, 1]$.

## Main declarations

- `dyadicShell`
- `dyadicShell_def`
- `dyadicShell_zero`
- `dyadicShell_one`
- `dyadicShell_pos`
- `lt_two_pow_dyadicShell_sub_one`
- `le_two_pow_dyadicShell`
- `dyadicShell_eq_of_Ioc`
- `dyadicShell_le_of_le_pow`
- `auxSeqY`
- `auxSeqY_def`
- `auxSeqZ`
- `auxSeqZ_def`
- `auxSeqY_mem_Icc_eps`
- `auxSeqY_mem_Icc`
- `vanDerCorputSeq_le_one_sub_inv_two_pow`
- `auxSeqZ_mem_Icc`
- `auxSeqZ_ge_add_shell_bound`
- `blockLen`
- `blockLen_def`
- `blockLen_zero`
- `blockLen_one`
- `blockLen_succ`
- `strictMono_blockLen`
- `lt_blockLen_succ`
- `blockIndex`
- `blockIndex_def`
- `blockLen_lt_self`
- `le_blockLen_succ`
- `blockIndex_eq_of_Ioc`
- `blockIndex_mono`
- `blockIndex_Ioc_of_gt`
- `seqSource`
- `seqSource_def`
- `evalPair`
- `evalPair_def`
- `evalPair_false`
- `evalPair_true`
- `counterexampleSeq`
- `counterexampleSeq_def`
- `seqSource_snd_mem_Icc`
- `counterexampleSeq_mem_Icc`
- `subBlockBStart`
- `subBlockBStart_def`
- `subBlockBStart_succ`
- `subBlockBStart_add_one`
- `card_filter_seqSource_subBlockA`
- `card_filter_seqSource_subBlockB`
- `card_filter_seqSource_blockLen`
- `card_filter_seqSource_eq_le`
- `counterexampleDensityB`
- `counterexampleDensityB_def`
- `measurable_counterexampleDensityB`
- `counterexampleDensityB_nonneg`
- `integrableOn_counterexampleDensityB`
- `integral_counterexampleDensityB_eq`
- `tendsto_const_div_two_pow_atTop`
- `tendsto_natCast_div_two_pow_atTop`
- `tendsto_blockIndex_atTop`
- `abs_card_filter_counterexampleSeq_sub_mul_le`

## Source correspondence

- `main.tex` (`\label{inhom_thmB}`, Section 3).
-/

@[expose] public section

namespace Papers.arxiv_2404_16542

private lemma ite_true_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private lemma ite_false_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by split_ifs; rfl

/-! ### Dyadic shell index and auxiliary sequences -/

/-- Dyadic shell index of $n \in \mathbb{N}$, equal to $0$ for $n \le 1$ and the unique $k \ge 1$
with $2^{k - 1} < n \le 2^k$ for $n \ge 2$. -/
def dyadicShell (n : ℕ) : ℕ := Nat.clog 2 n

/-- Definitional equality for `dyadicShell`. -/
theorem dyadicShell_def (n : ℕ) : dyadicShell n = Nat.clog 2 n := rfl

/-- At $n = 0$, `dyadicShell` equals $0$. -/
@[simp, grind =]
theorem dyadicShell_zero : dyadicShell 0 = 0 := by simp [dyadicShell]

/-- At $n = 1$, `dyadicShell` equals $0$. -/
@[simp, grind =]
theorem dyadicShell_one : dyadicShell 1 = 0 := by simp [dyadicShell]

/-- For $n \ge 2$, `dyadicShell n` is strictly positive. -/
theorem dyadicShell_pos {n : ℕ} (hn : 2 ≤ n) : 0 < dyadicShell n := Nat.clog_pos one_lt_two hn

/-- Lower shell bound $2^{\mathrm{dyadicShell}(n) - 1} < n$ for $n \ge 2$. -/
theorem lt_two_pow_dyadicShell_sub_one {n : ℕ} (hn : 2 ≤ n) : 2 ^ (dyadicShell n - 1) < n := by
  simpa [dyadicShell, Nat.pred_eq_sub_one] using
    Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < n)

/-- Upper shell bound $n \le 2^{\mathrm{dyadicShell}(n)}$ for all $n \in \mathbb{N}$. -/
theorem le_two_pow_dyadicShell (n : ℕ) : n ≤ 2 ^ dyadicShell n := Nat.le_pow_clog one_lt_two n

/-- Exact evaluation of `dyadicShell n` on the dyadic shell $(2^K, 2^{K+1}]$. -/
theorem dyadicShell_eq_of_Ioc {K n : ℕ} (hlo : 2 ^ K < n) (hhi : n ≤ 2 ^ (K + 1)) :
    dyadicShell n = K + 1 := by
  rw [dyadicShell_def]
  have hle : Nat.clog 2 n ≤ K + 1 := (Nat.clog_le_iff_le_pow one_lt_two).mpr hhi
  have hgt : K < Nat.clog 2 n := by
    by_contra hle'; push Not at hle'
    have hpow := (Nat.le_pow_clog one_lt_two n).trans (Nat.pow_le_pow_right two_pos hle')
    omega
  omega

/-- Upper bound `dyadicShell n ≤ K` whenever $n \le 2^K$. -/
theorem dyadicShell_le_of_le_pow {K n : ℕ} (hn : n ≤ 2 ^ K) : dyadicShell n ≤ K :=
  (Nat.clog_le_iff_le_pow one_lt_two).mpr hn

/-- First auxiliary sequence $y_n = \varepsilon c_n$ scaled from the $1$-indexed binary van der
Corput sequence. -/
noncomputable def auxSeqY (ε : ℝ) (n : ℕ) : ℝ := ε * Real.vanDerCorputSeq n

/-- Definitional equality for `auxSeqY`. -/
theorem auxSeqY_def (ε : ℝ) (n : ℕ) : auxSeqY ε n = ε * Real.vanDerCorputSeq n := rfl

/-- Second auxiliary sequence
$z_n = \gamma + y_n + \frac{1}{3 \cdot 2^{\mathrm{dyadicShell}(n)}}$. -/
noncomputable def auxSeqZ (γ ε : ℝ) (n : ℕ) : ℝ :=
  γ + auxSeqY ε n + 1 / (3 * (2 : ℝ) ^ dyadicShell n)

/-- Definitional equality for `auxSeqZ`. -/
theorem auxSeqZ_def (γ ε : ℝ) (n : ℕ) :
    auxSeqZ γ ε n = γ + auxSeqY ε n + 1 / (3 * (2 : ℝ) ^ dyadicShell n) := rfl

/-- Pointwise bounds $0 \le y_n \le \varepsilon$ for `auxSeqY`. -/
theorem auxSeqY_mem_Icc_eps {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    0 ≤ auxSeqY ε n ∧ auxSeqY ε n ≤ ε := by
  rw [auxSeqY_def]
  exact ⟨mul_nonneg hε (Real.vanDerCorputSeq_nonneg n),
    mul_le_of_le_one_right hε (Real.vanDerCorputSeq_lt_one n).le⟩

/-- For $0 \le \varepsilon \le 1$, every term of `auxSeqY ε` lies in $[0, 1]$. -/
theorem auxSeqY_mem_Icc {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    auxSeqY ε n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(auxSeqY_mem_Icc_eps hε0 n).1, (auxSeqY_mem_Icc_eps hε0 n).2.trans hε1⟩

/-- On $\{1, \dots, 2^K\}$, `Real.vanDerCorputSeq n` is bounded above by $1 - 2^{-K}$. -/
theorem vanDerCorputSeq_le_one_sub_inv_two_pow {K n : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ 2 ^ K) :
    Real.vanDerCorputSeq n ≤ 1 - 1 / (2 : ℝ) ^ K := by
  obtain ⟨j, hj, hval⟩ := Real.vanDerCorputSeq_eq_div_two_pow hn1 hnK
  have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ K - 1 := by
    have hreal : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast (hj : j + 1 ≤ 2 ^ K)
    push_cast at hreal; linarith
  have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  rw [hval, div_le_iff₀ h2K, sub_mul, one_mul, one_div, inv_mul_cancel₀ h2K.ne']
  exact hj_le

/-- For $0 \le \gamma \le 1/2$, $0 \le \varepsilon \le 1/2$, and $n \ge 1$, every term of
`auxSeqZ γ ε` lies in $[0, 1]$. -/
theorem auxSeqZ_mem_Icc {γ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    auxSeqZ γ ε n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [auxSeqZ_def, auxSeqY_def, Set.mem_Icc]
  set d : ℕ := dyadicShell n
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hy_nonneg := mul_nonneg hε0 (Real.vanDerCorputSeq_nonneg n)
  have hshell_pos : 0 < 1 / (3 * (2 : ℝ) ^ d) := by positivity
  refine ⟨by linarith only [hγ0, hy_nonneg, hshell_pos], ?_⟩
  have hle := vanDerCorputSeq_le_one_sub_inv_two_pow hn (le_two_pow_dyadicShell n)
  have hmul : ε * Real.vanDerCorputSeq n ≤ 1 / 2 - 1 / (2 * (2 : ℝ) ^ d) :=
    (mul_le_mul hε1 hle (Real.vanDerCorputSeq_nonneg n) (by norm_num)).trans_eq (by ring)
  have hrem : 1 / (3 * (2 : ℝ) ^ d) ≤ 1 / (2 * (2 : ℝ) ^ d) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [h2d_pos])
  linarith only [hγ1, hmul, hrem]

/-- Lower bound on `auxSeqZ γ ε n` for $n \le 2^{N + 1}$. -/
theorem auxSeqZ_ge_add_shell_bound {γ ε : ℝ} (hε0 : 0 ≤ ε) {N n : ℕ}
    (hnN : n ≤ 2 ^ (N + 1)) :
    γ + 1 / (3 * (2 : ℝ) ^ (N + 1)) ≤ auxSeqZ γ ε n := by
  rw [auxSeqZ_def, auxSeqY_def]
  have hpow : (2 : ℝ) ^ dyadicShell n ≤ (2 : ℝ) ^ (N + 1) :=
    pow_le_pow_right₀ (by norm_num) (dyadicShell_le_of_le_pow hnN)
  have hshell : 1 / (3 * (2 : ℝ) ^ (N + 1)) ≤ 1 / (3 * (2 : ℝ) ^ dyadicShell n) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hpow])
  have hy := mul_nonneg hε0 (Real.vanDerCorputSeq_nonneg n)
  linarith only [hshell, hy]

/-! ### Block-recursive sequence and combinatorial structure -/

/-- Cumulative length $2 N \cdot 2^N$ of the first $N$ stages of the block construction. -/
def blockLen (N : ℕ) : ℕ := 2 * N * 2 ^ N

/-- Definitional equality for `blockLen`. -/
theorem blockLen_def (N : ℕ) : blockLen N = 2 * N * 2 ^ N := rfl

/-- At stage $N = 0$, `blockLen 0 = 0`. -/
@[simp, grind =]
theorem blockLen_zero : blockLen 0 = 0 := by simp [blockLen]

/-- At stage $N = 1$, `blockLen 1 = 4`. -/
@[simp, grind =]
theorem blockLen_one : blockLen 1 = 4 := by simp [blockLen]

/-- Recursive decomposition of `blockLen (N + 1)`. -/
theorem blockLen_succ (N : ℕ) :
    blockLen (N + 1) = blockLen N + 2 * 2 ^ N + (N + 1) * 2 ^ (N + 1) := by
  rw [blockLen, blockLen, pow_succ']; ring

/-- Strict monotonicity of `blockLen`. -/
theorem strictMono_blockLen : StrictMono blockLen := by
  refine strictMono_nat_of_lt_succ fun N ↦ ?_
  have hpow : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  rw [blockLen, blockLen, pow_succ']; nlinarith

/-- Every natural number $n$ lies strictly below `blockLen (n + 1)`. -/
theorem lt_blockLen_succ (n : ℕ) : n < blockLen (n + 1) := by
  have hpow : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  rw [blockLen]; nlinarith

/-- Stage index $N$ such that `blockLen N < n ≤ blockLen (N + 1)` for $n \ge 1$. -/
noncomputable def blockIndex (n : ℕ) : ℕ :=
  Nat.find (⟨n + 1, (lt_blockLen_succ n).le⟩ : ∃ k, n ≤ blockLen k) - 1

/-- Definitional equality for `blockIndex`. -/
theorem blockIndex_def (n : ℕ) :
    blockIndex n = Nat.find (⟨n + 1, (lt_blockLen_succ n).le⟩ : ∃ k, n ≤ blockLen k) - 1 :=
  rfl

/-- Lower block bound `blockLen (blockIndex n) < n` for $n \ge 1$. -/
theorem blockLen_lt_self {n : ℕ} (hn : 1 ≤ n) : blockLen (blockIndex n) < n := by
  classical
  let h : ∃ k, n ≤ blockLen k := ⟨n + 1, (lt_blockLen_succ n).le⟩
  have hk0 : Nat.find h ≠ 0 := fun h0 ↦ by
    have hs := Nat.find_spec h; rw [h0, blockLen_zero] at hs; omega
  exact lt_of_not_ge (Nat.find_min h (by rw [blockIndex]; omega))

/-- Upper block bound `n ≤ blockLen (blockIndex n + 1)` for all $n \in \mathbb{N}$. -/
theorem le_blockLen_succ (n : ℕ) : n ≤ blockLen (blockIndex n + 1) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · let h : ∃ k, n ≤ blockLen k := ⟨n + 1, (lt_blockLen_succ n).le⟩
    have hk0 : Nat.find h ≠ 0 := fun h0 ↦ by
      have hs := Nat.find_spec h; rw [h0, blockLen_zero] at hs; omega
    rw [show blockIndex n + 1 = Nat.find h by rw [blockIndex]; omega]
    exact Nat.find_spec h

/-- Uniqueness of `blockIndex n` on `(blockLen N, blockLen (N + 1)]`. -/
theorem blockIndex_eq_of_Ioc {N n : ℕ} (hlo : blockLen N < n) (hhi : n ≤ blockLen (N + 1)) :
    blockIndex n = N := by
  have h1 := blockLen_lt_self (lt_of_le_of_lt (Nat.zero_le _) hlo)
  have h2 := le_blockLen_succ n
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hle := strictMono_blockLen.monotone (by omega : blockIndex n + 1 ≤ N); omega
  · have hle := strictMono_blockLen.monotone (by omega : N + 1 ≤ blockIndex n); omega

/-- Monotonicity of `blockIndex`. -/
theorem blockIndex_mono : Monotone blockIndex := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hfind : Nat.find (⟨0 + 1, (lt_blockLen_succ 0).le⟩ : ∃ k, 0 ≤ blockLen k) = 0 :=
      Nat.le_zero.mp (Nat.find_min' _ (by simp))
    rw [show blockIndex 0 = 0 by rw [blockIndex, hfind]]
    exact Nat.zero_le _
  · have h1 := blockLen_lt_self hm; have h2 := le_blockLen_succ n
    exact Nat.lt_succ_iff.mp (strictMono_blockLen.lt_iff_lt.mp
      (by omega : blockLen (blockIndex m) < blockLen (blockIndex n + 1)))

/-- Block index enclosure `blockLen N < M ≤ blockLen (N + 1)` when `blockLen N₀ < M`. -/
theorem blockIndex_Ioc_of_gt {N₀ M : ℕ} (hM : blockLen N₀ < M) :
    N₀ ≤ blockIndex M ∧ blockLen (blockIndex M) < M ∧ M ≤ blockLen (blockIndex M + 1) := by
  have hlo := blockLen_lt_self (by omega : 1 ≤ M)
  have hhi := le_blockLen_succ M
  exact ⟨Nat.lt_succ_iff.mp (strictMono_blockLen.lt_iff_lt.mp
    (by omega : blockLen N₀ < blockLen (blockIndex M + 1))), hlo, hhi⟩

/-- Closed-form source tag `(isZ, k)` assigning to each index $n \ge 1$ either `auxSeqY ε k`
(`isZ = false`) or `auxSeqZ γ ε k` (`isZ = true`). -/
noncomputable def seqSource (n : ℕ) : Bool × ℕ :=
  let N := blockIndex n
  let r := n - blockLen N - 1
  if r < 2 * 2 ^ N then (decide (r % 2 = 1), r / 2 + 1)
  else let r' := (r - 2 * 2 ^ N) % (2 * 2 ^ N); (decide (r' % 2 = 1), 2 ^ N + r' / 2 + 1)

/-- Definitional equality for `seqSource`. -/
theorem seqSource_def (n : ℕ) :
    seqSource n =
      let N := blockIndex n
      let r := n - blockLen N - 1
      if r < 2 * 2 ^ N then (decide (r % 2 = 1), r / 2 + 1)
      else let r' := (r - 2 * 2 ^ N) % (2 * 2 ^ N); (decide (r' % 2 = 1), 2 ^ N + r' / 2 + 1) :=
  rfl

/-- Evaluation of a source tag `(isZ, k)` on the pair of auxiliary sequences `(auxSeqY, auxSeqZ)`.
-/
noncomputable def evalPair (γ ε : ℝ) (p : Bool × ℕ) : ℝ :=
  if p.1 then auxSeqZ γ ε p.2 else auxSeqY ε p.2

/-- Definitional equality for `evalPair`. -/
theorem evalPair_def (γ ε : ℝ) (p : Bool × ℕ) :
    evalPair γ ε p = if p.1 then auxSeqZ γ ε p.2 else auxSeqY ε p.2 := rfl

/-- Evaluation of `evalPair` on the `false` branch (`auxSeqY`). -/
theorem evalPair_false (γ ε : ℝ) (n : ℕ) :
    evalPair γ ε (false, n) = auxSeqY ε n := rfl

/-- Evaluation of `evalPair` on the `true` branch (`auxSeqZ`). -/
theorem evalPair_true (γ ε : ℝ) (n : ℕ) :
    evalPair γ ε (true, n) = auxSeqZ γ ε n := rfl

/-- Block-recursive interleaving sequence $x_n$ built from `auxSeqY ε` and `auxSeqZ γ ε`. -/
noncomputable def counterexampleSeq (γ ε : ℝ) (n : ℕ) : ℝ :=
  evalPair γ ε (seqSource n)

/-- Definitional equality for `counterexampleSeq`. -/
theorem counterexampleSeq_def (γ ε : ℝ) (n : ℕ) :
    counterexampleSeq γ ε n = evalPair γ ε (seqSource n) := rfl

/-- Every index $1 \le n \le M$ with $M \le \mathrm{blockLen}(N + 1)$ maps via `seqSource` to a
tag with index $1 \le k \le 2^{N + 1}$. -/
theorem seqSource_snd_mem_Icc {N M n : ℕ} (hM : M ≤ blockLen (N + 1))
    (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    (seqSource n).2 ∈ Finset.Icc 1 (2 ^ (N + 1)) := by
  set K : ℕ := blockIndex n
  have hlo : blockLen K < n := blockLen_lt_self hn1
  have hhi : n ≤ blockLen (K + 1) := le_blockLen_succ n
  have hKN : K ≤ N := Nat.lt_succ_iff.mp
    (strictMono_blockLen.lt_iff_lt.mp (by omega : blockLen K < blockLen (N + 1)))
  have hpow_le := Nat.pow_le_pow_right two_pos (by omega : K ≤ N + 1)
  have hpow_succ_le := Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hKN)
  have hpow_eq : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ']; ring
  set r : ℕ := n - blockLen K - 1
  rw [seqSource]; dsimp only
  split_ifs with hr
  · have hdiv : r / 2 + 1 ≤ 2 ^ K := Nat.div_lt_of_lt_mul (by omega)
    exact Finset.mem_Icc.mpr ⟨by omega, hdiv.trans hpow_le⟩
  · set r' : ℕ := (r - 2 * 2 ^ K) % (2 * 2 ^ K)
    have hr' : r' < 2 * 2 ^ K := Nat.mod_lt _ (by positivity)
    have hdiv : r' / 2 < 2 ^ K := Nat.div_lt_of_lt_mul (by omega)
    exact Finset.mem_Icc.mpr ⟨by omega, (by omega : 2 ^ K + r' / 2 + 1 ≤ 2 ^ (K + 1)).trans
      hpow_succ_le⟩

/-- Every term `counterexampleSeq γ ε n` ($n \ge 1$) lies in $[0, 1]$ whenever
$0 \le \gamma \le 1/2$ and $0 \le \varepsilon \le 1/2$. -/
theorem counterexampleSeq_mem_Icc {γ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    counterexampleSeq γ ε n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [counterexampleSeq_def, evalPair_def]
  have hk := (Finset.mem_Icc.mp (seqSource_snd_mem_Icc (le_blockLen_succ n) hn le_rfl)).1
  split_ifs
  · exact auxSeqZ_mem_Icc hγ0 hγ1 hε0 hε1 hk
  · exact auxSeqY_mem_Icc hε0 (hε1.trans (by norm_num)) _

/-- Starting index of copy $q$ of the second sub-block inside stage $N$. -/
def subBlockBStart (N q : ℕ) : ℕ := blockLen N + 2 * 2 ^ N + q * 2 ^ (N + 1)

/-- Definitional equality for `subBlockBStart`. -/
theorem subBlockBStart_def (N q : ℕ) :
    subBlockBStart N q = blockLen N + 2 * 2 ^ N + q * 2 ^ (N + 1) :=
  rfl

/-- At $q = N + 1$, `subBlockBStart` reaches `blockLen (N + 1)`. -/
theorem subBlockBStart_succ (N : ℕ) : subBlockBStart N (N + 1) = blockLen (N + 1) := by
  rw [subBlockBStart, blockLen_succ]

/-- Step identity `subBlockBStart N (q + 1) = subBlockBStart N q + 2 ^ (N + 1)`. -/
theorem subBlockBStart_add_one (N q : ℕ) :
    subBlockBStart N (q + 1) = subBlockBStart N q + 2 ^ (N + 1) := by
  rw [subBlockBStart, subBlockBStart]; ring

private lemma seqSource_subBlockA {N n : ℕ} (hlo : blockLen N < n)
    (hhi : n ≤ blockLen N + 2 * 2 ^ N) :
    seqSource n = (decide ((n - blockLen N - 1) % 2 = 1), (n - blockLen N - 1) / 2 + 1) := by
  have hN : blockIndex n = N := blockIndex_eq_of_Ioc hlo (by rw [blockLen_succ]; omega)
  rw [seqSource]; dsimp only; rw [hN, ite_true_eq (by omega : n - blockLen N - 1 < 2 * 2 ^ N)]

private lemma seqSource_subBlockB {N q n : ℕ} (hq : q < N + 1)
    (hlo : subBlockBStart N q < n) (hhi : n ≤ subBlockBStart N q + 2 ^ (N + 1)) :
    seqSource n =
      (decide ((n - subBlockBStart N q - 1) % 2 = 1),
        2 ^ N + (n - subBlockBStart N q - 1) / 2 + 1) := by
  have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ']
  have hloN : blockLen N < n := by rw [subBlockBStart] at hlo; omega
  have hhiN : n ≤ blockLen (N + 1) := by
    rw [blockLen_succ]; rw [subBlockBStart] at hhi
    have hmul : (q + 1) * 2 ^ (N + 1) ≤ (N + 1) * 2 ^ (N + 1) := Nat.mul_le_mul_right _ hq
    have hadd : q * 2 ^ (N + 1) + 2 ^ (N + 1) = (q + 1) * 2 ^ (N + 1) := by ring
    omega
  have hN : blockIndex n = N := blockIndex_eq_of_Ioc hloN hhiN
  rw [subBlockBStart, hpow] at hlo hhi
  set u : ℕ := n - (blockLen N + 2 * 2 ^ N + q * (2 * 2 ^ N)) - 1
  have hu : u < 2 * 2 ^ N := by omega
  have hr_ge : ¬ (n - blockLen N - 1 < 2 * 2 ^ N) := by omega
  have hr' : (n - blockLen N - 1 - 2 * 2 ^ N) % (2 * 2 ^ N) = u := by
    rw [show n - blockLen N - 1 - 2 * 2 ^ N = u + q * (2 * 2 ^ N) by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  have hB : subBlockBStart N q = blockLen N + 2 * 2 ^ N + q * (2 * 2 ^ N) := by
    rw [subBlockBStart, hpow]
  rw [seqSource]; dsimp only; rw [hN, ite_false_eq hr_ge, hr', hB]

private lemma card_filter_Icc_one_eq_add_Ioc (b c : ℕ) (hbc : b ≤ c)
    (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Icc 1 c).filter P).card =
      ((Finset.Icc 1 b).filter P).card + ((Finset.Ioc b c).filter P).card := by
  have hunion : Finset.Icc 1 c = Finset.Icc 1 b ∪ Finset.Ioc b c := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj : Disjoint ((Finset.Icc 1 b).filter P) ((Finset.Ioc b c).filter P) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

private lemma card_filter_Ioc_eq_add_Ioc {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ioc a c).filter P).card =
      ((Finset.Ioc a b).filter P).card + ((Finset.Ioc b c).filter P).card := by
  have hunion : Finset.Ioc a c = Finset.Ioc a b ∪ Finset.Ioc b c := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint ((Finset.Ioc a b).filter P) ((Finset.Ioc b c).filter P) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

private lemma card_filter_bool_product (S : Finset ℕ) (Q : Bool × ℕ → Prop) [DecidablePred Q] :
    (((Finset.univ : Finset Bool) ×ˢ S).filter Q).card =
      (S.filter fun k ↦ Q (false, k)).card + (S.filter fun k ↦ Q (true, k)).card := by
  have hdisj : Disjoint (({false} ×ˢ S).filter Q) (({true} ×ˢ S).filter Q) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact Bool.false_ne_true (h1.1.1.symm.trans h2.1.1)
  have hprod : (Finset.univ : Finset Bool) ×ˢ S = ({false} ×ˢ S) ∪ ({true} ×ˢ S) := by
    ext ⟨b, k⟩; cases b <;> simp
  have hbij : ∀ b : Bool, (({b} ×ˢ S).filter Q).card = (S.filter fun k ↦ Q (b, k)).card :=
    fun b ↦ Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp
        exact Finset.mem_filter.mpr ⟨hp.1.2, hp.1.1 ▸ hp.2⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
        exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) heq)
      (fun k hk ↦ by
        rw [Finset.mem_filter] at hk
        exact ⟨(b, k), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self b, hk.1⟩, hk.2⟩, rfl⟩)
  rw [hprod, Finset.filter_union, Finset.card_union_of_disjoint hdisj, hbij false, hbij true]

private lemma card_filter_seqSource_Ioc_shift (a b₀ N : ℕ) (Q : Bool × ℕ → Prop) [DecidablePred Q]
    (hseq : ∀ n ∈ Finset.Ioc a (a + 2 * 2 ^ N),
      seqSource n = (decide ((n - a - 1) % 2 = 1), b₀ + (n - a - 1) / 2 + 1)) :
    ((Finset.Ioc a (a + 2 * 2 ^ N)).filter fun n ↦ Q (seqSource n)).card =
      ((Finset.Ioc b₀ (b₀ + 2 ^ N)).filter fun k ↦ Q (false, k)).card +
        ((Finset.Ioc b₀ (b₀ + 2 ^ N)).filter fun k ↦ Q (true, k)).card := by
  rw [← card_filter_bool_product]
  refine Finset.card_bij (fun n _ ↦ seqSource n) ?_ ?_ ?_
  · intro n hn; rw [Finset.mem_filter] at hn; rw [hseq n hn.1] at hn ⊢; rw [Finset.mem_Ioc] at hn
    have hdiv : (n - a - 1) / 2 < 2 ^ N := Nat.div_lt_of_lt_mul (by omega)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩, hn.2⟩
  · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_filter] at hn₁ hn₂
    rw [hseq n₁ hn₁.1, hseq n₂ hn₂.1, Prod.ext_iff] at heq; rw [Finset.mem_Ioc] at hn₁ hn₂
    dsimp only at heq
    have hmod : (n₁ - a - 1) % 2 = (n₂ - a - 1) % 2 := by
      by_cases h1 : (n₁ - a - 1) % 2 = 1 <;>
        by_cases h2 : (n₂ - a - 1) % 2 = 1 <;> simp_all
    omega
  · rintro ⟨b, k⟩ hk; rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hk
    set r : ℕ := 2 * (k - b₀ - 1) + if b then 1 else 0
    have hr : r < 2 * 2 ^ N := by
      cases b
      · dsimp only [r]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
      · dsimp only [r]; simp only [↓reduceIte]; omega
    set n : ℕ := a + r + 1
    have hn_mem : n ∈ Finset.Ioc a (a + 2 * 2 ^ N) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hsn : seqSource n = (b, k) := by
      rw [hseq n hn_mem, show n - a - 1 = r by omega]
      cases b
      · dsimp only [r]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Prod.ext (decide_eq_false_iff_not.mpr (by omega)) (by omega)
      · dsimp only [r]; simp only [↓reduceIte]
        exact Prod.ext (decide_eq_true_iff.mpr (by omega)) (by omega)
    exact ⟨n, Finset.mem_filter.mpr ⟨hn_mem, hsn ▸ hk.2⟩, hsn⟩

/-- Exact count of elements satisfying `Q (seqSource n)` on the first sub-block
`(blockLen N, blockLen N + 2 * 2^N]` of stage $N$. -/
theorem card_filter_seqSource_subBlockA (N : ℕ) (Q : Bool × ℕ → Prop) [DecidablePred Q] :
    ((Finset.Ioc (blockLen N) (blockLen N + 2 * 2 ^ N)).filter fun n ↦ Q (seqSource n)).card =
      ((Finset.Icc 1 (2 ^ N)).filter fun k ↦ Q (false, k)).card +
        ((Finset.Icc 1 (2 ^ N)).filter fun k ↦ Q (true, k)).card := by
  have hIcc : Finset.Icc 1 (2 ^ N) = Finset.Ioc 0 (2 ^ N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc]
  have h := card_filter_seqSource_Ioc_shift (blockLen N) 0 N Q fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn; simpa using seqSource_subBlockA hn.1 hn.2
  simpa only [zero_add] using h

/-- Exact count of elements satisfying `Q (seqSource n)` on copy $q < N + 1$ of the second
sub-block of stage $N$. -/
theorem card_filter_seqSource_subBlockB (N q : ℕ) (hq : q < N + 1)
    (Q : Bool × ℕ → Prop) [DecidablePred Q] :
    ((Finset.Ioc (subBlockBStart N q) (subBlockBStart N q + 2 ^ (N + 1))).filter
        fun n ↦ Q (seqSource n)).card =
      ((Finset.Ioc (2 ^ N) (2 ^ (N + 1))).filter fun k ↦ Q (false, k)).card +
        ((Finset.Ioc (2 ^ N) (2 ^ (N + 1))).filter fun k ↦ Q (true, k)).card := by
  have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ']
  have hadd : 2 ^ N + 2 ^ N = 2 ^ (N + 1) := by rw [hpow]; ring
  rw [show Finset.Ioc (subBlockBStart N q) (subBlockBStart N q + 2 ^ (N + 1)) =
      Finset.Ioc (subBlockBStart N q) (subBlockBStart N q + 2 * 2 ^ N) by rw [hpow],
    ← hadd]
  exact card_filter_seqSource_Ioc_shift (subBlockBStart N q) (2 ^ N) N Q fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn; exact seqSource_subBlockB hq hn.1 (by omega)

private lemma card_filter_seqSource_subBlockB_prefix (N m : ℕ) (hm : m ≤ N + 1)
    (Q : Bool × ℕ → Prop) [DecidablePred Q] :
    ((Finset.Ioc (subBlockBStart N 0) (subBlockBStart N m)).filter
        fun n ↦ Q (seqSource n)).card =
      m * (((Finset.Ioc (2 ^ N) (2 ^ (N + 1))).filter fun k ↦ Q (false, k)).card +
        ((Finset.Ioc (2 ^ N) (2 ^ (N + 1))).filter fun k ↦ Q (true, k)).card) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : subBlockBStart N 0 ≤ subBlockBStart N m := by
      simp only [subBlockBStart, zero_mul, add_zero, Nat.le_add_right]
    have h2 : subBlockBStart N m ≤ subBlockBStart N (m + 1) := by
      rw [subBlockBStart_add_one]; exact Nat.le_add_right _ _
    rw [card_filter_Ioc_eq_add_Ioc h1 h2, ih (Nat.le_of_succ_le hm), subBlockBStart_add_one,
      card_filter_seqSource_subBlockB N m hm]
    ring

/-- Exact multiplicity formula on `{1, ..., blockLen N}`: every tag `(isZ, k)` with
$1 \le k \le 2^N$ appears $N$ times. -/
theorem card_filter_seqSource_blockLen (N : ℕ) (Q : Bool × ℕ → Prop) [DecidablePred Q] :
    ((Finset.Icc 1 (blockLen N)).filter fun n ↦ Q (seqSource n)).card =
      N * (((Finset.Icc 1 (2 ^ N)).filter fun k ↦ Q (false, k)).card +
        ((Finset.Icc 1 (2 ^ N)).filter fun k ↦ Q (true, k)).card) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : blockLen N ≤ blockLen N + 2 * 2 ^ N := Nat.le_add_right _ _
    have h2 : blockLen N + 2 * 2 ^ N ≤ blockLen (N + 1) := by
      rw [blockLen_succ]; exact Nat.le_add_right _ _
    have hpow := Nat.pow_le_pow_right two_pos (Nat.le_succ N)
    have hB0 : subBlockBStart N 0 = blockLen N + 2 * 2 ^ N := by rw [subBlockBStart]; simp
    have hsplit : ((Finset.Icc 1 (blockLen (N + 1))).filter fun n ↦ Q (seqSource n)).card =
        ((Finset.Icc 1 (blockLen N)).filter fun n ↦ Q (seqSource n)).card +
          ((Finset.Ioc (blockLen N) (blockLen N + 2 * 2 ^ N)).filter
            fun n ↦ Q (seqSource n)).card +
          ((Finset.Ioc (subBlockBStart N 0) (subBlockBStart N (N + 1))).filter
            fun n ↦ Q (seqSource n)).card := by
      rw [card_filter_Icc_one_eq_add_Ioc (blockLen N + 2 * 2 ^ N) (blockLen (N + 1)) h2,
        card_filter_Icc_one_eq_add_Ioc (blockLen N) (blockLen N + 2 * 2 ^ N) h1,
        hB0, subBlockBStart_succ]
    rw [hsplit, ih, card_filter_seqSource_subBlockA,
      card_filter_seqSource_subBlockB_prefix N (N + 1) le_rfl,
      card_filter_Icc_one_eq_add_Ioc (2 ^ N) (2 ^ (N + 1)) hpow,
      card_filter_Icc_one_eq_add_Ioc (2 ^ N) (2 ^ (N + 1)) hpow]
    ring

/-- On `{1, ..., M}` with $M \le \mathrm{blockLen}(N + 1)$, each tag `p : Bool × ℕ` appears at most
$N + 1$ times under `seqSource`. -/
theorem card_filter_seqSource_eq_le {N M : ℕ} (hM : M ≤ blockLen (N + 1)) (p : Bool × ℕ) :
    ((Finset.Icc 1 M).filter fun n ↦ seqSource n = p).card ≤ N + 1 := by
  classical
  have hsub : (Finset.Icc 1 M).filter (fun n ↦ seqSource n = p) ⊆
      (Finset.Icc 1 (blockLen (N + 1))).filter (fun n ↦ seqSource n = p) := fun n hn ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨⟨hn.1.1, hn.1.2.trans hM⟩, hn.2⟩
  have hcard := (Finset.card_le_card hsub).trans_eq
    (card_filter_seqSource_blockLen (N + 1) (fun q ↦ q = p))
  have h1 : ((Finset.Icc 1 (2 ^ (N + 1))).filter fun k ↦ (false, k) = p).card +
      ((Finset.Icc 1 (2 ^ (N + 1))).filter fun k ↦ (true, k) = p).card ≤ (1 : ℕ) := by
    rcases p with ⟨b, k₀⟩; cases b
    · have hT : ((Finset.Icc 1 (2 ^ (N + 1))).filter fun k ↦ (true, k) = (false, k₀)) = ∅ := by
        ext k; simp
      have hF : ((Finset.Icc 1 (2 ^ (N + 1))).filter fun k ↦ (false, k) = (false, k₀)) ⊆
          {k₀} := fun k hk ↦ by
        rw [Finset.mem_filter] at hk; exact Finset.mem_singleton.mpr (Prod.ext_iff.mp hk.2).2
      rw [hT, Finset.card_empty, add_zero]
      exact (Finset.card_le_card hF).trans_eq (Finset.card_singleton k₀)
    · have hF : ((Finset.Icc 1 (2 ^ (N + 1))).filter fun k ↦ (false, k) = (true, k₀)) = ∅ := by
        ext k; simp
      have hT : ((Finset.Icc 1 (2 ^ (N + 1))).filter fun k ↦ (true, k) = (true, k₀)) ⊆
          {k₀} := fun k hk ↦ by
        rw [Finset.mem_filter] at hk; exact Finset.mem_singleton.mpr (Prod.ext_iff.mp hk.2).2
      rw [hF, Finset.card_empty, zero_add]
      exact (Finset.card_le_card hT).trans_eq (Finset.card_singleton k₀)
  exact hcard.trans ((Nat.mul_le_mul_left (N + 1) h1).trans_eq (mul_one _))

/-! ### Asymptotic density and correlation integral -/

/-- Asymptotic density function $g(x) = \frac{1}{2\varepsilon} \mathbf{1}_{[0, \varepsilon] \cup
[\gamma, \gamma + \varepsilon]}(x)$ of `counterexampleSeq γ ε`. -/
noncomputable def counterexampleDensityB (γ ε : ℝ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) ε ∨ x ∈ Set.Icc γ (γ + ε) then 1 / (2 * ε) else 0

/-- Definitional equality for `counterexampleDensityB`. -/
theorem counterexampleDensityB_def (γ ε : ℝ) (x : ℝ) :
    counterexampleDensityB γ ε x =
      if x ∈ Set.Icc (0 : ℝ) ε ∨ x ∈ Set.Icc γ (γ + ε) then 1 / (2 * ε) else 0 := rfl

private lemma counterexampleDensityB_eq_indicator (γ ε : ℝ) :
    counterexampleDensityB γ ε =
      (Set.Icc (0 : ℝ) ε ∪ Set.Icc γ (γ + ε)).indicator (fun _ ↦ 1 / (2 * ε)) := by
  ext x; simp [counterexampleDensityB_def, Set.indicator]

/-- Measurability of `counterexampleDensityB γ ε`. -/
theorem measurable_counterexampleDensityB (γ ε : ℝ) : Measurable (counterexampleDensityB γ ε) := by
  rw [counterexampleDensityB_eq_indicator]
  exact measurable_const.indicator (measurableSet_Icc.union measurableSet_Icc)

/-- Nonnegativity of `counterexampleDensityB γ ε` for $0 \le \varepsilon$. -/
theorem counterexampleDensityB_nonneg {γ ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    0 ≤ counterexampleDensityB γ ε x := by
  rw [counterexampleDensityB_def]; split_ifs <;> positivity

/-- Integrability of `counterexampleDensityB γ ε` on $[0, 1]$ for $0 \le \varepsilon$. -/
theorem integrableOn_counterexampleDensityB {γ ε : ℝ} (hε : 0 ≤ ε) :
    MeasureTheory.IntegrableOn (counterexampleDensityB γ ε) (Set.Icc (0 : ℝ) 1) := by
  have hlt : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  refine MeasureTheory.IntegrableOn.of_bound hlt
    (measurable_counterexampleDensityB γ ε).aestronglyMeasurable (1 / (2 * ε))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (counterexampleDensityB_nonneg hε x), counterexampleDensityB_def]
  split_ifs
  · exact le_rfl
  · positivity

private lemma integral_Ioc_indicator_const {a b c t : ℝ} (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, (Set.Ioc a b).indicator (fun _ ↦ c) u =
      max (min t b - max 0 a) 0 * c := by
  rw [intervalIntegral.integral_of_le ht, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    MeasureTheory.setIntegral_const, smul_eq_mul, Set.Ioc_inter_Ioc, Real.volume_real_Ioc]

/-- Exact indefinite integral of `counterexampleDensityB γ ε` on $[0, t]$ for $t \in [0, 1]$,
$0 < \varepsilon \le \gamma$, and $\gamma + \varepsilon \le 1$. -/
theorem integral_counterexampleDensityB_eq {γ ε t : ℝ} (hε : 0 < ε) (hεγ : ε ≤ γ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u in (0 : ℝ)..t, counterexampleDensityB γ ε u =
      (min t ε / ε + max (min t (γ + ε) - γ) 0 / ε) / 2 := by
  let f₁ : ℝ → ℝ := (Set.Ioc (0 : ℝ) ε).indicator (fun _ ↦ 1 / (2 * ε))
  let f₂ : ℝ → ℝ := (Set.Ioc γ (γ + ε)).indicator (fun _ ↦ 1 / (2 * ε))
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) ε) (Set.Ioc γ (γ + ε)) :=
    Set.Ioc_disjoint_Ioc_of_le hεγ
  have hae : counterexampleDensityB γ ε =ᵐ[MeasureTheory.volume] fun u ↦ f₁ u + f₂ u := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    have hsub : {u : ℝ | counterexampleDensityB γ ε u ≠ f₁ u + f₂ u} ⊆ ({0, γ} : Set ℝ) := by
      intro u hu; rw [Set.mem_ofPred_eq] at hu; by_contra hnot
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot; apply hu
      have hu_eq : (Set.Ioc (0 : ℝ) ε ∪ Set.Ioc γ (γ + ε)).indicator (fun _ ↦ 1 / (2 * ε)) u =
          f₁ u + f₂ u := by
        rw [Set.indicator_union_of_disjoint hdisj]
      rw [← hu_eq, counterexampleDensityB_def]
      have heq : (u ∈ Set.Icc (0 : ℝ) ε ∨ u ∈ Set.Icc γ (γ + ε)) ↔
          u ∈ Set.Ioc (0 : ℝ) ε ∪ Set.Ioc γ (γ + ε) := by
        simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
        have h0 : u ≠ 0 := hnot.1; have hγ : u ≠ γ := hnot.2
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨lt_of_le_of_ne h1 h0.symm, h2⟩
          · exact Or.inr ⟨lt_of_le_of_ne h1 hγ.symm, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨h1.le, h2⟩
          · exact Or.inr ⟨h1.le, h2⟩
      split_ifs with hmem
      · exact (Set.indicator_of_mem (heq.mp hmem) (fun _ ↦ 1 / (2 * ε))).symm
      · exact (Set.indicator_of_notMem (fun h ↦ hmem (heq.mpr h)) (fun _ ↦ 1 / (2 * ε))).symm
    refine MeasureTheory.measure_mono_null hsub ?_
    rw [Set.insert_eq, MeasureTheory.measure_union_null_iff]
    exact ⟨MeasureTheory.measure_singleton 0, MeasureTheory.measure_singleton γ⟩
  have hlt1 : MeasureTheory.volume (Set.Ioc (0 : ℝ) ε) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hlt2 : MeasureTheory.volume (Set.Ioc γ (γ + ε)) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hf₁ : IntervalIntegrable f₁ MeasureTheory.volume 0 t :=
    ((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
      (MeasureTheory.integrableOn_const (hs := hlt1.ne))).intervalIntegrable
  have hf₂ : IntervalIntegrable f₂ MeasureTheory.volume 0 t :=
    ((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
      (MeasureTheory.integrableOn_const (hs := hlt2.ne))).intervalIntegrable
  rw [intervalIntegral.integral_congr_ae (hae.mono fun _ h _ ↦ h),
    intervalIntegral.integral_add hf₁ hf₂]
  dsimp only [f₁, f₂]
  rw [integral_Ioc_indicator_const ht.1, integral_Ioc_indicator_const ht.1,
    max_eq_right (hε.le.trans hεγ), max_self, sub_zero, max_eq_left (le_min ht.1 hε.le)]
  ring

private lemma abs_clamp_sub_clamp_le (x y : ℝ) :
    |max (min x 1) 0 - max (min y 1) 0| ≤ |x - y| := by
  have hmin : |min x 1 - min y 1| ≤ |x - y| := by
    rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy, abs_le] <;>
      constructor <;> linarith only [hx, hy, le_abs_self (x - y), neg_le_abs (x - y)]
  have hmax : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b ↦ by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
      simp only [max_eq_left, max_eq_right, ha, hb, abs_le] <;>
      constructor <;> linarith only [ha, hb, le_abs_self (a - b), neg_le_abs (a - b)]
  exact (hmax _ _).trans hmin

private lemma abs_card_filter_auxSeqY_sub_le (A : Finset ℕ) (ε t : ℝ) (hε : 0 < ε) (ht : 0 ≤ t)
    {M E : ℝ}
    (hvan : |(((A.filter fun n ↦ 0 ≤ Real.vanDerCorputSeq n ∧
      Real.vanDerCorputSeq n ≤ t / ε).card : ℝ) -
      M * max (min (t / ε) 1 - max (0 : ℝ) 0) 0)| ≤ E) :
    |(((A.filter fun n ↦ 0 ≤ auxSeqY ε n ∧ auxSeqY ε n ≤ t).card : ℝ) -
      M * (min t ε / ε))| ≤ E := by
  have hfilt : (A.filter fun n ↦ 0 ≤ auxSeqY ε n ∧ auxSeqY ε n ≤ t) =
      A.filter fun n ↦ 0 ≤ Real.vanDerCorputSeq n ∧ Real.vanDerCorputSeq n ≤ t / ε :=
    Finset.filter_congr fun n _ ↦ by
      rw [auxSeqY_def]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨nonneg_of_mul_nonneg_right h1 hε, (le_div_iff₀' hε).mpr h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨mul_nonneg hε.le h1, (le_div_iff₀' hε).mp h2⟩⟩
  have hmax : max (min (t / ε) 1 - max (0 : ℝ) 0) 0 = min t ε / ε := by
    rw [max_self, sub_zero, max_eq_left (le_min (div_nonneg ht hε.le) zero_le_one),
      ← div_self hε.ne', min_div_div_right hε.le]
  rwa [hfilt, ← hmax]

private lemma abs_card_filter_auxSeqZ_Ioc_sub_le (γ ε t : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (K : ℕ) :
    |(((Finset.Ioc (2 ^ K) (2 ^ (K + 1))).filter
        fun n ↦ 0 ≤ auxSeqZ γ ε n ∧ auxSeqZ γ ε n ≤ t).card : ℝ) -
      (2 : ℝ) ^ K * (max (min t (γ + ε) - γ) 0 / ε)| ≤ 3 + 1 / (6 * ε) := by
  let δ : ℝ := 1 / (3 * (2 : ℝ) ^ (K + 1))
  have hδ : 0 < δ := by positivity
  have hfilt : ((Finset.Ioc (2 ^ K) (2 ^ (K + 1))).filter
      fun n ↦ 0 ≤ auxSeqZ γ ε n ∧ auxSeqZ γ ε n ≤ t) =
      (Finset.Ioc (2 ^ K) (2 ^ (K + 1))).filter fun n ↦
        (-γ - δ) / ε ≤ Real.vanDerCorputSeq n ∧ Real.vanDerCorputSeq n ≤ (t - γ - δ) / ε :=
    Finset.filter_congr fun n hn ↦ by
      rw [Finset.mem_Ioc] at hn; rw [auxSeqZ_def, auxSeqY_def, dyadicShell_eq_of_Ioc hn.1 hn.2]
      change 0 ≤ γ + ε * Real.vanDerCorputSeq n + δ ∧
          γ + ε * Real.vanDerCorputSeq n + δ ≤ t ↔
        (-γ - δ) / ε ≤ Real.vanDerCorputSeq n ∧ Real.vanDerCorputSeq n ≤ (t - γ - δ) / ε
      rw [div_le_iff₀' hε, le_div_iff₀' hε]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have hmax_neg : max ((-γ - δ) / ε) 0 = 0 :=
    max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith only [hγ, hδ]) hε.le)
  have hbase := Real.abs_card_filter_vanDerCorputSeq_Ioc_sub_le K ((-γ - δ) / ε) ((t - γ - δ) / ε)
  rw [← hfilt, hmax_neg, sub_zero] at hbase
  have htarget : max (min ((t - γ) / ε) 1) 0 = max (min t (γ + ε) - γ) 0 / ε := by
    rcases le_total t γ with htγ | htγ
    · rw [max_eq_right (min_le_iff.mpr (Or.inl (div_nonpos_of_nonpos_of_nonneg
        (by linarith only [htγ]) hε.le))),
        max_eq_right (by linarith only [htγ, min_le_left t (γ + ε)]), zero_div]
    · rw [max_eq_left (le_min (div_nonneg (by linarith only [htγ]) hε.le) zero_le_one),
        max_eq_left (sub_nonneg.mpr (le_min htγ (by linarith only [hε])))]
      rcases le_total t (γ + ε) with htγε | htγε
      · rw [min_eq_left ((div_le_one hε).mpr (by linarith only [htγε])), min_eq_left htγε]
      · rw [min_eq_right ((one_le_div hε).mpr (by linarith only [htγε])), min_eq_right htγε,
          add_sub_cancel_left, div_self hε.ne']
  have hclamp : |max (min ((t - γ - δ) / ε) 1) 0 - max (min ((t - γ) / ε) 1) 0| ≤ δ / ε :=
    (abs_clamp_sub_clamp_le _ _).trans_eq
      (by rw [show (t - γ - δ) / ε - (t - γ) / ε = -(δ / ε) by ring, abs_neg,
        abs_of_pos (div_pos hδ hε)])
  have h2K_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ K := by positivity
  have hmul_le : (2 : ℝ) ^ K * |max (min ((t - γ - δ) / ε) 1) 0 - max (min ((t - γ) / ε) 1) 0| ≤
      1 / (6 * ε) := by
    refine (mul_le_mul_of_nonneg_left hclamp h2K_nonneg).trans_eq ?_
    dsimp only [δ]; rw [pow_succ']
    field_simp [pow_ne_zero K two_ne_zero, hε.ne']; ring
  rw [← htarget]
  calc
    |(((Finset.Ioc (2 ^ K) (2 ^ (K + 1))).filter
        fun n ↦ 0 ≤ auxSeqZ γ ε n ∧ auxSeqZ γ ε n ≤ t).card : ℝ) -
      (2 : ℝ) ^ K * max (min ((t - γ) / ε) 1) 0|
      ≤ |(((Finset.Ioc (2 ^ K) (2 ^ (K + 1))).filter
          fun n ↦ 0 ≤ auxSeqZ γ ε n ∧ auxSeqZ γ ε n ≤ t).card : ℝ) -
        (2 : ℝ) ^ K * max (min ((t - γ - δ) / ε) 1) 0| +
        |(2 : ℝ) ^ K * max (min ((t - γ - δ) / ε) 1) 0 -
          (2 : ℝ) ^ K * max (min ((t - γ) / ε) 1) 0| := abs_sub_le _ _ _
    _ = |(((Finset.Ioc (2 ^ K) (2 ^ (K + 1))).filter
          fun n ↦ 0 ≤ auxSeqZ γ ε n ∧ auxSeqZ γ ε n ≤ t).card : ℝ) -
        (2 : ℝ) ^ K * max (min ((t - γ - δ) / ε) 1) 0| +
        (2 : ℝ) ^ K * |max (min ((t - γ - δ) / ε) 1) 0 - max (min ((t - γ) / ε) 1) 0| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg h2K_nonneg]
    _ ≤ 3 + 1 / (6 * ε) := add_le_add hbase hmul_le

private lemma abs_card_filter_auxSeqZ_Icc_sub_le (γ ε t : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (N : ℕ) :
    |(((Finset.Icc 1 (2 ^ N)).filter fun n ↦ 0 ≤ auxSeqZ γ ε n ∧ auxSeqZ γ ε n ≤ t).card : ℝ) -
      (2 : ℝ) ^ N * (max (min t (γ + ε) - γ) 0 / ε)| ≤
      1 + (N : ℝ) * (3 + 1 / (6 * ε)) := by
  let μZ : ℝ := max (min t (γ + ε) - γ) 0 / ε
  induction N with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, one_mul]
    have hcard_le : (((Finset.Icc 1 1).filter
        fun n ↦ 0 ≤ auxSeqZ γ ε n ∧ auxSeqZ γ ε n ≤ t).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    have hcard_nonneg : (0 : ℝ) ≤ (((Finset.Icc 1 1).filter
        fun n ↦ 0 ≤ auxSeqZ γ ε n ∧ auxSeqZ γ ε n ≤ t).card : ℝ) := Nat.cast_nonneg _
    have hμZ0 : 0 ≤ μZ := div_nonneg (le_max_right _ _) hε.le
    have hμZ1 : μZ ≤ 1 := (div_le_one hε).mpr
      (max_le (by linarith only [min_le_right t (γ + ε)]) hε.le)
    exact abs_le.mpr ⟨by linarith only [hcard_nonneg, hμZ1], by linarith only [hcard_le, hμZ0]⟩
  | succ N ih =>
    rw [card_filter_Icc_one_eq_add_Ioc (2 ^ N) (2 ^ (N + 1))
      (Nat.pow_le_pow_right two_pos (Nat.le_succ N)), Nat.cast_add]
    have hpow : (2 : ℝ) ^ (N + 1) * μZ = (2 : ℝ) ^ N * μZ + (2 : ℝ) ^ N * μZ := by
      rw [pow_succ']; ring
    have hIoc := abs_card_filter_auxSeqZ_Ioc_sub_le γ ε t hγ hε N
    have hsucc : 1 + ((N + 1 : ℕ) : ℝ) * (3 + 1 / (6 * ε)) =
        (1 + (N : ℝ) * (3 + 1 / (6 * ε))) + (3 + 1 / (6 * ε)) := by push_cast; ring
    rw [hpow, hsucc, show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) from
      fun _ _ _ _ ↦ by ring]
    exact (abs_add_le _ _).trans (add_le_add ih hIoc)

private lemma abs_card_filter_Ioc_sub_mul_le (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    {μ L : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hA : (A.card : ℝ) ≤ L) :
    |((A.filter P).card : ℝ) - (A.card : ℝ) * μ| ≤ L := by
  have h0 : (0 : ℝ) ≤ ((A.filter P).card : ℝ) := Nat.cast_nonneg _
  have h1 : ((A.filter P).card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hm0 : 0 ≤ (A.card : ℝ) * μ := mul_nonneg hA0 hμ0
  have hm1 : (A.card : ℝ) * μ ≤ (A.card : ℝ) := mul_le_of_le_one_right hA0 hμ1
  exact abs_le.mpr ⟨by linarith only [h0, hm1, hA], by linarith only [h1, hm0, hA]⟩

/-- Convergence $c / 2^N \to 0$ as $N \to \infty$. -/
theorem tendsto_const_div_two_pow_atTop (c : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ c / (2 : ℝ) ^ N) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ N) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  rw [show (fun N : ℕ ↦ c / (2 : ℝ) ^ N) = fun N : ℕ ↦ c * ((2 : ℝ) ^ N)⁻¹ by ext N; ring,
    show (0 : ℝ) = c * 0 by ring]
  exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hpow)

/-- Convergence $N / 2^N \to 0$ as $N \to \infty$. -/
theorem tendsto_natCast_div_two_pow_atTop :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / (2 : ℝ) ^ N) Filter.atTop (nhds 0) := by
  refine squeeze_zero (g := fun N : ℕ ↦ (3 : ℝ) / (2 : ℝ) ^ (N / 2))
    (fun N ↦ by positivity) (fun N ↦ ?_) ?_
  · rcases lt_or_ge N 2 with hN | hN
    · interval_cases N <;> norm_num
    · set m : ℕ := N / 2
      have hm_r : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
      have hN_le : (N : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : N ≤ 3 * m)
      have hpow_le : (2 : ℝ) ^ (2 * m) ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le N 2)
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hdiv_eq : (3 * (m : ℝ)) / (2 : ℝ) ^ (2 * m) =
          (3 / (2 : ℝ) ^ m) * ((m : ℝ) / (2 : ℝ) ^ m) := by
        rw [mul_comm 2 m, pow_mul]; ring
      calc
        (N : ℝ) / (2 : ℝ) ^ N ≤ (3 * (m : ℝ)) / (2 : ℝ) ^ (2 * m) :=
          div_le_div₀ (by positivity) hN_le (by positivity) hpow_le
        _ = (3 / (2 : ℝ) ^ m) * ((m : ℝ) / (2 : ℝ) ^ m) := hdiv_eq
        _ ≤ (3 / (2 : ℝ) ^ m) * 1 := by gcongr; exact div_le_one_of_le₀ hm_r h2m_pos.le
        _ = 3 / (2 : ℝ) ^ m := mul_one _
  · have hdiv : Filter.Tendsto (fun N : ℕ ↦ N / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun N hN ↦
        (Nat.le_div_iff_mul_le two_pos).mpr (by omega)⟩
    exact (tendsto_const_div_two_pow_atTop 3).comp hdiv

/-- Divergence `blockIndex M → ∞` as `M → ∞`. -/
theorem tendsto_blockIndex_atTop : Filter.Tendsto blockIndex Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  exact fun K ↦ ⟨blockLen K + 1, fun _ hM ↦ (blockIndex_Ioc_of_gt hM).1⟩

/-- Finite-prefix empirical distribution error bound for `counterexampleSeq γ ε`. -/
theorem abs_card_filter_counterexampleSeq_sub_mul_le {γ ε t : ℝ}
    (hγ0 : 0 < γ) (hε0 : 0 < ε) (ht : t ∈ Set.Icc (0 : ℝ) 1) {N M : ℕ}
    (hlo : blockLen N < M) (hhi : M ≤ blockLen (N + 1)) :
    |(((Finset.Icc 1 M).filter fun n ↦
        0 ≤ counterexampleSeq γ ε n ∧ counterexampleSeq γ ε n ≤ t).card : ℝ) -
      (M : ℝ) * ((min t ε / ε + max (min t (γ + ε) - γ) 0 / ε) / 2)| ≤
      (N : ℝ) * (3 + (N : ℝ) * (3 + 1 / (6 * ε))) +
        ((N + 1 : ℕ) : ℝ) * (6 + 1 / (6 * ε)) + 4 * (2 : ℝ) ^ N := by
  let μY : ℝ := min t ε / ε
  let μZ : ℝ := max (min t (γ + ε) - γ) 0 / ε
  let μ : ℝ := (μY + μZ) / 2
  have hμY0 : 0 ≤ μY := div_nonneg (le_min ht.1 hε0.le) hε0.le
  have hμY1 : μY ≤ 1 := (div_le_one hε0).mpr (min_le_right t ε)
  have hμZ0 : 0 ≤ μZ := div_nonneg (le_max_right _ _) hε0.le
  have hμZ1 : μZ ≤ 1 := (div_le_one hε0).mpr
    (max_le (by linarith only [min_le_right t (γ + ε)]) hε0.le)
  have hμ0 : 0 ≤ μ := by dsimp [μ]; linarith only [hμY0, hμZ0]
  have hμ1 : μ ≤ 1 := by dsimp [μ]; linarith only [hμY1, hμZ1]
  let C : ℝ := 3 + 1 / (6 * ε)
  have hC : 0 < C := by positivity
  let Q : Bool × ℕ → Prop := fun p ↦ 0 ≤ evalPair γ ε p ∧ evalPair γ ε p ≤ t
  have hfilt_eq : ((Finset.Icc 1 M).filter fun n ↦
      0 ≤ counterexampleSeq γ ε n ∧ counterexampleSeq γ ε n ≤ t) =
      (Finset.Icc 1 M).filter fun n ↦ Q (seqSource n) :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [hfilt_eq]
  have hY_Icc : |(((Finset.Icc 1 (2 ^ N)).filter fun k ↦ Q (false, k)).card : ℝ) -
      (2 : ℝ) ^ N * μY| ≤ 2 :=
    abs_card_filter_auxSeqY_sub_le (Finset.Icc 1 (2 ^ N)) ε t hε0 ht.1
      (Real.abs_card_filter_vanDerCorputSeq_Icc_sub_le N 0 (t / ε))
  have hY_Ioc : |(((Finset.Ioc (2 ^ N) (2 ^ (N + 1))).filter fun k ↦ Q (false, k)).card : ℝ) -
      (2 : ℝ) ^ N * μY| ≤ 3 :=
    abs_card_filter_auxSeqY_sub_le (Finset.Ioc (2 ^ N) (2 ^ (N + 1))) ε t hε0 ht.1
      (Real.abs_card_filter_vanDerCorputSeq_Ioc_sub_le N 0 (t / ε))
  have hZ_Icc : |(((Finset.Icc 1 (2 ^ N)).filter fun k ↦ Q (true, k)).card : ℝ) -
      (2 : ℝ) ^ N * μZ| ≤ 1 + (N : ℝ) * C :=
    abs_card_filter_auxSeqZ_Icc_sub_le γ ε t hγ0 hε0 N
  have hZ_Ioc : |(((Finset.Ioc (2 ^ N) (2 ^ (N + 1))).filter fun k ↦ Q (true, k)).card : ℝ) -
      (2 : ℝ) ^ N * μZ| ≤ C :=
    abs_card_filter_auxSeqZ_Ioc_sub_le γ ε t hγ0 hε0 N
  have hblockN : |(((Finset.Icc 1 (blockLen N)).filter fun n ↦ Q (seqSource n)).card : ℝ) -
      (blockLen N : ℝ) * μ| ≤ (N : ℝ) * (3 + (N : ℝ) * C) := by
    rw [card_filter_seqSource_blockLen N Q]
    have hmul : (blockLen N : ℝ) * μ = (N : ℝ) * ((2 : ℝ) ^ N * μY + (2 : ℝ) ^ N * μZ) := by
      rw [blockLen_def]; dsimp [μ]; push_cast; ring
    rw [Nat.cast_mul, Nat.cast_add, hmul, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N),
      show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ ↦ by ring]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (by linarith only [hY_Icc, hZ_Icc])) (Nat.cast_nonneg N)
  rcases le_or_gt M (blockLen N + 2 * 2 ^ N) with hMA | hMA
  · rw [card_filter_Icc_one_eq_add_Ioc (blockLen N) M hlo.le, Nat.cast_add]
    have hcard_Ioc : ((Finset.Ioc (blockLen N) M).card : ℝ) ≤ 2 * (2 : ℝ) ^ N := by
      rw [Nat.card_Ioc]; exact_mod_cast (by omega : M - blockLen N ≤ 2 * 2 ^ N)
    have hM_eq : (M : ℝ) * μ = (blockLen N : ℝ) * μ +
        ((Finset.Ioc (blockLen N) M).card : ℝ) * μ := by
      rw [Nat.card_Ioc, ← add_mul]; congr 1
      exact_mod_cast (by omega : blockLen N + (M - blockLen N) = M).symm
    have hIoc := abs_card_filter_Ioc_sub_mul_le (Finset.Ioc (blockLen N) M)
      (fun n ↦ Q (seqSource n)) hμ0 hμ1 hcard_Ioc
    rw [hM_eq, show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) from
      fun _ _ _ _ ↦ by ring]
    have hnonneg1 : 0 ≤ ((N + 1 : ℕ) : ℝ) * (C + 3) := by positivity
    have hnonneg2 : 0 ≤ (2 : ℝ) ^ N := by positivity
    exact (abs_add_le _ _).trans (by linarith only [hblockN, hIoc, hnonneg1, hnonneg2])
  · set s : ℕ := M - (blockLen N + 2 * 2 ^ N)
    set q : ℕ := s / 2 ^ (N + 1)
    set rem : ℕ := s % 2 ^ (N + 1)
    have hrem_lt : rem < 2 ^ (N + 1) := Nat.mod_lt s (by positivity)
    have hs_eq : s = q * 2 ^ (N + 1) + rem := (Nat.div_add_mod s (2 ^ (N + 1))).symm.trans (by ring)
    have hq_le : q ≤ N + 1 := by
      have hs_le : s ≤ (N + 1) * 2 ^ (N + 1) := by rw [blockLen_succ] at hhi; omega
      exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact hs_le)
    have hB0 : subBlockBStart N 0 = blockLen N + 2 * 2 ^ N := by rw [subBlockBStart]; simp
    have hle_B0 : blockLen N + 2 * 2 ^ N ≤ subBlockBStart N q := by rw [subBlockBStart]; omega
    have hle_Bq : subBlockBStart N q ≤ M := by rw [subBlockBStart]; omega
    have hM_eq_nat : M = subBlockBStart N q + rem := by rw [subBlockBStart]; omega
    rw [card_filter_Icc_one_eq_add_Ioc (blockLen N) M hlo.le,
      card_filter_Ioc_eq_add_Ioc (Nat.le_add_right (blockLen N) (2 * 2 ^ N)) hMA.le,
      card_filter_Ioc_eq_add_Ioc hle_B0 hle_Bq]
    push_cast
    let A₁ : Finset ℕ := Finset.Ioc (blockLen N) (blockLen N + 2 * 2 ^ N)
    let A₂ : Finset ℕ := Finset.Ioc (subBlockBStart N q) M
    have hcard_A : (A₁.card : ℝ) ≤ 2 * (2 : ℝ) ^ N := by
      dsimp [A₁]; rw [Nat.card_Ioc, show blockLen N + 2 * 2 ^ N - blockLen N = 2 * 2 ^ N by omega]
      push_cast; exact le_rfl
    have hcard_rem : (A₂.card : ℝ) ≤ 2 * (2 : ℝ) ^ N := by
      dsimp [A₂]; rw [Nat.card_Ioc, hM_eq_nat, Nat.add_sub_cancel_left]
      rw [pow_succ'] at hrem_lt; exact_mod_cast (by omega : rem ≤ 2 * 2 ^ N)
    have hA_err := abs_card_filter_Ioc_sub_mul_le A₁ (fun n ↦ Q (seqSource n)) hμ0 hμ1 hcard_A
    have hrem_err := abs_card_filter_Ioc_sub_mul_le A₂ (fun n ↦ Q (seqSource n)) hμ0 hμ1 hcard_rem
    have hBq_err : |(((Finset.Ioc (blockLen N + 2 * 2 ^ N) (subBlockBStart N q)).filter
        fun n ↦ Q (seqSource n)).card : ℝ) -
        (q : ℝ) * (2 ^ (N + 1) * μ)| ≤ ((N + 1 : ℕ) : ℝ) * (C + 3) := by
      have hpre := card_filter_seqSource_subBlockB_prefix N q hq_le Q
      rw [hB0] at hpre; rw [hpre]
      have hmul : (q : ℝ) * (2 ^ (N + 1) * μ) =
          (q : ℝ) * ((2 : ℝ) ^ N * μY + (2 : ℝ) ^ N * μZ) := by
        dsimp [μ]; rw [pow_succ']; ring
      rw [Nat.cast_mul, Nat.cast_add, hmul, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg q),
        show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ ↦ by ring]
      have hadd : |((((Finset.Ioc (2 ^ N) (2 ^ (N + 1))).filter fun k ↦ Q (false, k)).card : ℝ) -
            (2 : ℝ) ^ N * μY) +
          ((((Finset.Ioc (2 ^ N) (2 ^ (N + 1))).filter fun k ↦ Q (true, k)).card : ℝ) -
            (2 : ℝ) ^ N * μZ)| ≤ C + 3 :=
        (abs_add_le _ _).trans (by dsimp [C]; linarith only [hY_Ioc, hZ_Ioc])
      exact (mul_le_mul_of_nonneg_left hadd (Nat.cast_nonneg q)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hq_le) (by positivity))
    have hM_decomp : (M : ℝ) * μ = (blockLen N : ℝ) * μ + (A₁.card : ℝ) * μ +
        (q : ℝ) * (2 ^ (N + 1) * μ) + (A₂.card : ℝ) * μ := by
      dsimp [A₁, A₂]; rw [Nat.card_Ioc, Nat.card_Ioc,
        show blockLen N + 2 * 2 ^ N - blockLen N = 2 * 2 ^ N by omega,
        show M - subBlockBStart N q = rem by rw [hM_eq_nat, Nat.add_sub_cancel_left]]
      have hrealM : (blockLen N : ℝ) + ((2 * 2 ^ N : ℕ) : ℝ) +
          (q : ℝ) * (2 : ℝ) ^ (N + 1) + (rem : ℝ) = (M : ℝ) := by
        exact_mod_cast (by rw [hM_eq_nat, subBlockBStart] :
          blockLen N + 2 * 2 ^ N + q * 2 ^ (N + 1) + rem = M)
      rw [← hrealM]; ring
    rw [hM_decomp, ← add_assoc, ← add_assoc,
      show ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ,
        (a₁ + a₂ + a₃ + a₄) - (b₁ + b₂ + b₃ + b₄) =
          (a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) + (a₄ - b₄) from fun _ _ _ _ _ _ _ _ ↦ by ring]
    have htri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
      linarith only [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
    have hC3 : C + 3 = 6 + 1 / (6 * ε) := by dsimp [C]; ring
    rw [hC3, Nat.cast_add, Nat.cast_one] at hBq_err
    dsimp only [C] at hblockN ⊢
    exact (htri _ _ _ _).trans (by linarith only [hblockN, hA_err, hBq_err, hrem_err])


end Papers.arxiv_2404_16542
