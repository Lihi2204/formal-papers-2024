module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, V. Lalitha, "An
   Analysis of RPA Decoding of Reed-Muller Codes Over the BSC", arXiv:2412.08129 (v2),
   https://arxiv.org/abs/2412.08129v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Papers.arxiv_2412_08129.Defs

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.Probability.Concentration.BernoulliBoundedDifferences
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Subspace Enumeration, Raginsky–Sason Concentration, and Exponent Bounds for Higher-Dimensional RPA

Subspace-counting identities, Raginsky–Sason concentration inequalities for correlated coset-parity
sums, majority-vote recovery criteria, and Kearns–Saul log-odds ratio bounds for Recursive
Projection-Aggregation (RPA) decoding with $k$-dimensional subspaces over the binary symmetric
channel (V. Arvind Rameshwar and V. Lalitha, *An Analysis of RPA Decoding of Reed-Muller Codes Over
the BSC*, `arXiv:2412.08129v2`), proved under standard Lean axioms.

## Main declarations

* `natCard_kSubspaces_containing_vec`, `card_kSubspaces_containing_vec`,
  `nSubspaces_mul_pow_sub_one`, `nSubspaces_div_containing_eq`, `nSubspaces_div_containing_ge`,
  `nSubspaces_mono`, `nSubspaces_strictMono`, `nSubspaces_le_pow`: subspace counts and bounds.
* `pHat`, `cosetPuncturedParity`, `puncturedParitySum`, `phiBarHigh`, `phiBarInftyHigh`,
  `aggCount_zero_eq_ite`, `abs_phiBarHigh_sub_phiBarInftyHigh`: aggregation observables.
* `IsHammingLipschitz`, `isHammingLipschitz_iff_hasBoundedDifferences`, `thm_rag`,
  `integral_puncturedParitySum`, `hasBoundedDifferences_puncturedParitySum`,
  `isHammingLipschitz_puncturedParitySum`, `exists_abs_puncturedParitySum_sub_eq`,
  `lem_conc_general`, `lem_conc`, `measureReal_phiBarHigh_sub_gt_le`,
  `aggFlip_eq_of_phiBarHigh_close`, `aggStep_eq_zero_of_forall_phiBarHigh_close`: concentration and
  majority-vote recovery.
* `two_mul_log_div_sq_ge`, `pow_two_mul_log_div_pow_ge`, `pow_two_mul_log_div_pow_ge_two_mul`,
  `fht_raginskySason_exp_ge`, `fht_raginskySason_exp_ge_two_mul`: Kearns–Saul exponent comparisons.

## Source correspondence

* `higher-subspaces.tex`: lines 52 (`nSubspaces_strictMono`),
  58–64 (`\label{eq:newphi}`, `pHat`, `phiBarHigh`, `phiBarInftyHigh`, `aggCount_zero_eq_ite`),
  66–78, 80–112 (`\label{lem:conc}`,
  `natCard_kSubspaces_containing_vec`, `nSubspaces_div_containing_ge`, `lem_conc`,
  `aggFlip_eq_of_phiBarHigh_close`), and 121–123, 194–198 (`\label{eq:surr}`, `nSubspaces_le_pow`,
  `fht_raginskySason_exp_ge`, `fht_raginskySason_exp_ge_two_mul`).

## Formalization Notes

None in the results formalized in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators unitInterval

namespace Papers.arxiv_2412_08129

private lemma zmodTwo_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]

/-! ### 1. Subspace-containing-vector enumeration and Gaussian binomial bounds -/

/-- The number of $k$-dimensional subspaces of $\mathbb{F}_2^n$ containing a nonzero vector `v` is
$n_{k-1, n-1} = \binom{n-1}{k-1}_2$. -/
theorem natCard_kSubspaces_containing_vec {n k : ℕ} (hk : 1 ≤ k) {v : Fin n → ZMod 2} (hv : v ≠ 0) :
    Nat.card {B : kSubspaces n k // v ∈ B.1} = nSubspaces (k - 1) (n - 1) := by
  let u : Submodule (ZMod 2) (Fin n → ZMod 2) := ZMod 2 ∙ v
  have hfu : Module.finrank (ZMod 2) u = 1 := finrank_span_singleton hv
  have htop : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) = n := by
    rw [finrank_top, Module.finrank_fin_fun]
  let e : {B : kSubspaces n k // v ∈ B.1} ≃ {b : Submodule (ZMod 2) (Fin n → ZMod 2) //
      u ≤ b ∧ b ≤ ⊤ ∧ Module.finrank (ZMod 2) b = Module.finrank (ZMod 2) u + (k - 1)} :=
    ⟨fun ⟨⟨b, hb⟩, hvb⟩ ↦ ⟨b, (Submodule.span_singleton_le_iff_mem v b).mpr hvb, le_top,
        by rw [hb, hfu]; omega⟩,
      fun ⟨b, hub, _, hb⟩ ↦ ⟨⟨b, by rw [hb, hfu]; omega⟩,
        (Submodule.span_singleton_le_iff_mem v b).mp hub⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Submodule.natCard_le_and_le_and_finrank_eq (le_top : u ≤ ⊤) (k - 1),
    Nat.card_zmod, htop, hfu, nSubspaces_def]

/-- `Finset.filter` version of `natCard_kSubspaces_containing_vec`. -/
theorem card_kSubspaces_containing_vec {n k : ℕ} (hk : 1 ≤ k) {v : Fin n → ZMod 2} (hv : v ≠ 0)
    [Fintype (kSubspaces n k)] [DecidablePred fun B : kSubspaces n k ↦ v ∈ B.1] :
    (Finset.univ.filter fun B : kSubspaces n k ↦ v ∈ B.1).card = nSubspaces (k - 1) (n - 1) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_kSubspaces_containing_vec hk hv]

/-- Double-counting identity $n_{k, n} (2^k - 1) = n_{k-1, n-1} (2^n - 1)$ for $1 \le k \le n$. -/
theorem nSubspaces_mul_pow_sub_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    nSubspaces k n * (2 ^ k - 1) = nSubspaces (k - 1) (n - 1) * (2 ^ n - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk'n' : k' ≤ n' := Nat.le_of_succ_le_succ hkn
  simp only [nSubspaces_def]
  have h1 : 1 ≤ 2 ^ (n' - k') := Nat.one_le_pow _ 2 (by norm_num)
  have h2 : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow _ 2 (by norm_num)
  have hle : 2 ^ (k' + 1) ≤ 2 ^ (n' + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hk'n')
  calc qBinom 2 (n' + 1) (k' + 1) * (2 ^ (k' + 1) - 1)
      = 2 ^ (k' + 1) * (qBinom 2 n' (k' + 1) * (2 ^ (k' + 1) - 1)) +
          qBinom 2 n' k' * (2 ^ (k' + 1) - 1) := by rw [qBinom_succ_succ]; ring
    _ = qBinom 2 n' k' * (2 ^ (k' + 1) * (2 ^ (n' - k') - 1) + (2 ^ (k' + 1) - 1)) := by
          rw [qBinom_mul_pow_sub_one]; ring
    _ = qBinom 2 n' k' * (2 ^ (n' + 1) - 1) := by
          congr 1; rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add,
            show k' + 1 + (n' - k') = n' + 1 by omega]; omega

/-- Exact real ratio $n_{k, n} / n_{k-1, n-1} = (2^n - 1) / (2^k - 1)$ for $1 \le k \le n$. -/
theorem nSubspaces_div_containing_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (nSubspaces k n : ℝ) / (nSubspaces (k - 1) (n - 1) : ℝ) =
      ((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ k - 1) := by
  have hsub_pos : (0 : ℝ) < (nSubspaces (k - 1) (n - 1) : ℝ) :=
    Nat.cast_pos.mpr (nSubspaces_pos (by omega))
  have h2k : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have h2n : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have h2k_ge : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have hid : (nSubspaces k n : ℝ) * ((2 : ℝ) ^ k - 1) =
      (nSubspaces (k - 1) (n - 1) : ℝ) * ((2 : ℝ) ^ n - 1) := by
    simpa [Nat.cast_mul, Nat.cast_sub h2k, Nat.cast_sub h2n] using
      congrArg (Nat.cast (R := ℝ)) (nSubspaces_mul_pow_sub_one hk hkn)
  rw [div_eq_div_iff hsub_pos.ne' (by linarith)]; linarith

/-- Lower bound $2^n / 2^{k+1} \le n_{k, n} / n_{k-1, n-1}$ for $1 \le k \le n$. -/
theorem nSubspaces_div_containing_ge {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (2 ^ n : ℝ) / (2 ^ (k + 1) : ℝ) ≤ (nSubspaces k n : ℝ) / (nSubspaces (k - 1) (n - 1) : ℝ) := by
  rw [nSubspaces_div_containing_eq hk hkn]
  have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hk.trans hkn)
  rw [div_le_div_iff₀ (by positivity) (by linarith), pow_succ]; nlinarith

/-- Weak monotonicity of the Gaussian binomial count $n_{k, m}$ in the ambient dimension $m$. -/
theorem nSubspaces_mono (k : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    nSubspaces k m₁ ≤ nSubspaces k m₂ := by
  induction hm with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_; rw [nSubspaces_def, nSubspaces_def]
    cases k with
    | zero => simp
    | succ k' =>
      rw [qBinom_succ_succ]
      exact (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ 2 (by norm_num))).trans
        (Nat.le_add_right _ _)

/-- Strict monotonicity of $n_{k, m}$ in $m$ for $1 \le k \le m_2$ and $m_1 < m_2$. -/
theorem nSubspaces_strictMono {k m₁ m₂ : ℕ} (hk : 1 ≤ k) (hkm₂ : k ≤ m₂) (hm : m₁ < m₂) :
    nSubspaces k m₁ < nSubspaces k m₂ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨m₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0)
  refine (nSubspaces_mono (k' + 1) (Nat.le_of_lt_succ hm)).trans_lt ?_
  rw [nSubspaces_def, nSubspaces_def, qBinom_succ_succ]
  have := Nat.qBinom_pos 2 (Nat.le_of_succ_le_succ hkm₂)
  have := Nat.le_mul_of_pos_left (qBinom 2 m₂' (k' + 1)) (Nat.one_le_pow (k' + 1) 2 (by norm_num))
  omega

/-- Exponential upper bound $n_{k, m} \le 2^{(m - k + 1) k}$ for $k \le m$. -/
theorem nSubspaces_le_pow {k m : ℕ} (hkm : k ≤ m) :
    nSubspaces k m ≤ 2 ^ ((m - k + 1) * k) := by
  rw [← Nat.cast_le (α := ℝ), nSubspaces_def, qBinom_natCast, Nat.cast_ofNat,
    qBinom_eq_prod_div_prod (by norm_num : (1 : ℝ) < 2) hkm]
  have hrefl : ∏ j ∈ Finset.range k, ((2 : ℝ) ^ (m - j) - 1) =
      ∏ j ∈ Finset.range k, ((2 : ℝ) ^ (m - k + 1 + j) - 1) := by
    rw [← Finset.prod_range_reflect (fun j ↦ (2 : ℝ) ^ (m - j) - 1) k]
    exact Finset.prod_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; congr 2; omega
  rw [hrefl, ← Finset.prod_div_distrib]
  refine (Finset.prod_le_prod₀ (g := fun _ ↦ (2 : ℝ) ^ (m - k + 1)) (fun j _ ↦ ?_)
    fun j _ ↦ ?_).trans_eq ?_
  · have hj1 : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos j)
    have hm1 : (2 : ℝ) ≤ (2 : ℝ) ^ (m - k + 1 + j) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ m - k + 1 + j)
    exact div_nonneg (by linarith) (by linarith)
  · have hj1 : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos j)
    rw [div_le_iff₀ (by linarith)]
    have hpow : (2 : ℝ) ^ (m - k + 1) ≤ (2 : ℝ) ^ (m - k + 1 + j) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
    have hexp : (2 : ℝ) ^ (m - k + 1) * ((2 : ℝ) ^ (j + 1) - 1) =
        2 * (2 : ℝ) ^ (m - k + 1 + j) - (2 : ℝ) ^ (m - k + 1) := by
      rw [mul_sub, mul_one, ← pow_add, show m - k + 1 + (j + 1) = m - k + 1 + j + 1 by omega,
        pow_succ']
    linarith
  · rw [Finset.prod_const, Finset.card_range, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]

/-! ### 2. Higher-dimensional aggregation observables and Raginsky–Sason concentration -/

/-- Punctured-coset parity crossover probability $\widehat{p} = \frac{1}{2}(1 - (1-2q)^{2^k-1})$. -/
def pHat (q : ℝ) (k : ℕ) : ℝ := (1 - (1 - 2 * q) ^ (2 ^ k - 1)) / 2
lemma pHat_def (q : ℝ) (k : ℕ) : pHat q k = (1 - (1 - 2 * q) ^ (2 ^ k - 1)) / 2 := by rfl

/-- Bias identity $1 - 2 \widehat{p} = (1 - 2 q)^{2^k - 1}$ for `pHat`. -/
theorem one_sub_two_mul_pHat (q : ℝ) (k : ℕ) :
    1 - 2 * pHat q k = (1 - 2 * q) ^ (2 ^ k - 1) := by rw [pHat_def]; ring

/-- For $q \in (0, 1 / 2)$ and $1 \le k$, `pHat q k` lies in $(0, 1 / 2)$. -/
theorem pHat_mem_Ioo {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) {k : ℕ} (hk : 1 ≤ k) :
    pHat q k ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have h1 : 0 < 1 - 2 * q := by linarith [hq.2]
  have h2k : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
  have := pow_pos h1 (2 ^ k - 1)
  have := pow_lt_one₀ h1.le (by linarith [hq.1]) (by omega : 2 ^ k - 1 ≠ 0)
  rw [Set.mem_Ioo, pHat_def]; constructor <;> linarith

/-- Bridge inequality $\overline{\eta}(p^{(n)}) \le 1 / 2 - \widehat{p}(p^{(s)}, k)$ for
$p \in [0, 1 / 2]$ and $s + k \le n$. -/
theorem etaBar_pIter_le_half_sub_pHat {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    {s k n : ℕ} (hsk : s + k ≤ n) : etaBar (pIter p n) ≤ 1 / 2 - pHat (pIter p s) k :=
  pHat_def (pIter p s) k ▸ etaBar_pIter_le_half_sub_pIter hp0 hp1 hsk

/-- Modulo-$2$ sum $Z_B(\mathbf{x})$ over the punctured coset
$(\mathbf{x} + B) \setminus \{\mathbf{x}\}$. -/
def cosetPuncturedParity {n k : ℕ} (B : kSubspaces n k) (y : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) : ZMod 2 := ∑ᶠ b : {b : B.1 // b.1 ≠ 0}, y (x + b.1)
lemma cosetPuncturedParity_def {n k : ℕ} (B : kSubspaces n k) (y : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    cosetPuncturedParity B y x = ∑ᶠ b : {b : B.1 // b.1 ≠ 0}, y (x + b.1) := by rfl

/-- `Finset.filter` characterization of `cosetPuncturedParity` over nonzero vectors in `B`. -/
theorem cosetPuncturedParity_eq_sum {n k : ℕ} (B : kSubspaces n k) [DecidablePred (· ∈ B.1)]
    (y : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    cosetPuncturedParity B y x =
      ∑ b ∈ Finset.univ.filter (fun b ↦ b ∈ B.1 ∧ b ≠ 0), y (x + b) := by
  rw [cosetPuncturedParity_def, finsum_eq_sum_of_fintype]
  exact Finset.sum_bij (fun b _ ↦ b.1.1) (fun b _ ↦ mem_filter.mpr ⟨mem_univ _, b.1.2, b.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
    (fun b hb ↦ ⟨⟨⟨b, (mem_filter.mp hb).2.1⟩, (mem_filter.mp hb).2.2⟩, mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Splitting `subspaceProj B y [x + B]` into `y x + cosetPuncturedParity B y x`. -/
theorem subspaceProj_quotEquiv_mk_eq_add_cosetPuncturedParity {n k : ℕ} (B : kSubspaces n k)
    (y : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    subspaceProj B y (quotEquiv B (Submodule.Quotient.mk x)) =
      y x + cosetPuncturedParity B y x := by
  classical
  rw [subspaceProj_quotEquiv_mk, cosetPuncturedParity_eq_sum]
  rw [← add_sum_erase _ _ (mem_filter.mpr ⟨mem_univ _, B.1.zero_mem⟩ :
    (0 : Fin n → ZMod 2) ∈ univ.filter (· ∈ B.1)), add_zero]
  congr 2; ext b; simp [and_comm]

/-- Real sum $\sum_B \mathbf{1}\{Z_B(\mathbf{x}) = 1\}$ across all $k$-dimensional subspaces $B$. -/
def puncturedParitySum {n : ℕ} (k : ℕ) (y : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) : ℝ :=
  ∑ᶠ B : kSubspaces n k, if cosetPuncturedParity B y x = 1 then 1 else 0
lemma puncturedParitySum_def {n : ℕ} (k : ℕ) (y : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) : puncturedParitySum k y x =
      ∑ᶠ B : kSubspaces n k, if cosetPuncturedParity B y x = 1 then 1 else 0 := by rfl

/-- Normalized disagreement fraction $\overline{\phi}(\mathbf{x}) = \phi(\mathbf{x}) / n_{k, n}$. -/
def phiBarHigh {n k : ℕ} (y : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) : ℝ :=
  (aggCount y (0 : kSubspaces n k → (Fin (n - k) → ZMod 2) → ZMod 2) x : ℝ) / (nSubspaces k n : ℝ)
lemma phiBarHigh_def {n k : ℕ} (y : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    phiBarHigh (k := k) y x =
      (aggCount y (0 : kSubspaces n k → (Fin (n - k) → ZMod 2) → ZMod 2) x : ℝ) /
        (nSubspaces k n : ℝ) := by rfl

/-- Asymptotic disagreement fraction $\overline{\phi}_\infty(\mathbf{x})$ (`pHat q k` if `y x = 0`,
`1 - pHat q k` if `y x = 1`). -/
def phiBarInftyHigh {n : ℕ} (k : ℕ) (q : ℝ) (y : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) : ℝ := if y x = 0 then pHat q k else 1 - pHat q k
lemma phiBarInftyHigh_def {n : ℕ} (k : ℕ) (q : ℝ) (y : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    phiBarInftyHigh k q y x = if y x = 0 then pHat q k else 1 - pHat q k := by rfl

/-- Convex-combination identity
$\overline{\phi}_\infty(\mathbf{x}) = \widehat{p}(1 - Y_{\mathbf{x}}) +
(1 - \widehat{p}) Y_{\mathbf{x}}$. -/
theorem phiBarInftyHigh_eq {n : ℕ} (k : ℕ) (q : ℝ) (y : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) : phiBarInftyHigh k q y x =
      pHat q k * (1 - if y x = 1 then (1 : ℝ) else 0) +
        (1 - pHat q k) * (if y x = 1 then (1 : ℝ) else 0) := by
  rw [phiBarInftyHigh_def]; rcases zmodTwo_cases (y x) with h | h <;> simp [h]

/-- Decomposition of $\phi(\mathbf{x})$ against zero estimates into `puncturedParitySum k y x` when
`y x = 0` and `nSubspaces k n - puncturedParitySum k y x` when `y x = 1`. -/
theorem aggCount_zero_eq_ite {n k : ℕ} (y : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    (aggCount y (0 : kSubspaces n k → (Fin (n - k) → ZMod 2) → ZMod 2) x : ℝ) =
      if y x = 0 then puncturedParitySum k y x
      else (nSubspaces k n : ℝ) - puncturedParitySum k y x := by
  classical
  cases nonempty_fintype (kSubspaces n k)
  rw [aggCount_eq_card, puncturedParitySum_def, finsum_eq_sum_of_fintype, ← Finset.sum_boole]
  rcases zmodTwo_cases (y x) with hx | hx
  · simp only [hx, ↓reduceIte, Pi.zero_apply]; refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [subspaceProj_quotEquiv_mk_eq_add_cosetPuncturedParity, hx, zero_add]
    rcases zmodTwo_cases (cosetPuncturedParity B y x) with hB | hB <;> simp [hB]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp only [hx, h10, ↓reduceIte, Pi.zero_apply]
    have hterm : ∀ B : kSubspaces n k,
        (if subspaceProj B y (quotEquiv B (Submodule.Quotient.mk x)) ≠ 0 then (1 : ℝ) else 0) =
          1 - if cosetPuncturedParity B y x = 1 then 1 else 0 := fun B ↦ by
      rw [subspaceProj_quotEquiv_mk_eq_add_cosetPuncturedParity, hx]
      rcases zmodTwo_cases (cosetPuncturedParity B y x) with hB | hB
      · simp [hB, h10, h01]
      · rw [hB, show (1 + 1 : ZMod 2) = 0 from rfl]; simp
    simp_rw [hterm, sum_sub_distrib, sum_const, card_univ, card_kSubspaces, nsmul_eq_mul, mul_one]

/-- Pointwise identity `|phiBarHigh y x - phiBarInftyHigh k q y x| =
|puncturedParitySum k y x / nSubspaces k n - pHat q k|` for $k \le n$. -/
theorem abs_phiBarHigh_sub_phiBarInftyHigh {n k : ℕ} (hkn : k ≤ n) (q : ℝ)
    (y : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    |phiBarHigh (k := k) y x - phiBarInftyHigh k q y x| =
      |puncturedParitySum k y x / (nSubspaces k n : ℝ) - pHat q k| := by
  have hN : (nSubspaces k n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (nSubspaces_pos hkn)).ne'
  rw [phiBarHigh_def, phiBarInftyHigh_def, aggCount_zero_eq_ite]; split_ifs with hx
  · rfl
  · rw [sub_div, div_self hN,
      show 1 - puncturedParitySum k y x / (nSubspaces k n : ℝ) - (1 - pHat q k) =
        -(puncturedParitySum k y x / (nSubspaces k n : ℝ) - pHat q k) by ring, abs_neg]

/-- A real-valued observable `f` on `(Fin n → ZMod 2) → ZMod 2` is Hamming-Lipschitz with constant
`c_f` if `|f u - f v| ≤ c_f * hammingDist u v` for all `u, v`. -/
def IsHammingLipschitz {n : ℕ} (f : ((Fin n → ZMod 2) → ZMod 2) → ℝ) (c_f : ℝ) : Prop :=
  ∀ u v, |f u - f v| ≤ c_f * (hammingDist u v : ℝ)
@[simp] theorem isHammingLipschitz_iff {n : ℕ} {f : ((Fin n → ZMod 2) → ZMod 2) → ℝ} {c_f : ℝ} :
    IsHammingLipschitz f c_f ↔ ∀ u v, |f u - f v| ≤ c_f * (hammingDist u v : ℝ) := Iff.rfl

/-- Every Hamming-Lipschitz constant `c_f` on `(Fin n → ZMod 2) → ZMod 2` is nonnegative. -/
theorem IsHammingLipschitz.nonneg {n : ℕ} {f : ((Fin n → ZMod 2) → ZMod 2) → ℝ} {c_f : ℝ}
    (hf : IsHammingLipschitz f c_f) : 0 ≤ c_f := by
  let u : (Fin n → ZMod 2) → ZMod 2 := 0; let v := Function.update u 0 1
  have hdist : hammingDist u v = 1 := by
    change (univ.filter fun x : Fin n → ZMod 2 ↦ u x ≠ v x).card = 1
    rw [show (univ.filter fun x : Fin n → ZMod 2 ↦ u x ≠ v x) = {0} from by
      ext x; by_cases hx : x = 0 <;> simp [u, v, hx], card_singleton]
  have h := hf u v; rw [hdist, Nat.cast_one, mul_one] at h; exact (abs_nonneg _).trans h

/-- Equivalence between `IsHammingLipschitz f c_f` and `HasBoundedDifferences f (fun _ ↦ c_f)`. -/
theorem isHammingLipschitz_iff_hasBoundedDifferences {n : ℕ}
    {f : ((Fin n → ZMod 2) → ZMod 2) → ℝ} {c_f : ℝ} :
    IsHammingLipschitz f c_f ↔ HasBoundedDifferences f (fun _ ↦ c_f) := by
  rw [hasBoundedDifferences_iff]; refine ⟨fun hf i u v huv ↦ ?_, fun hbd u v ↦ ?_⟩
  · have hc : 0 ≤ c_f := hf.nonneg
    have hle1 : hammingDist u v ≤ 1 := by
      change (univ.filter fun j ↦ u j ≠ v j).card ≤ 1
      refine (card_le_card (t := {i}) fun j hj ↦ ?_).trans (by simp)
      rw [mem_singleton]; by_contra hji; exact (mem_filter.mp hj).2 (huv j hji)
    have hcast : (hammingDist u v : ℝ) ≤ 1 := by exact_mod_cast hle1
    exact (hf u v).trans (by nlinarith)
  · suffices ∀ d : ℕ, ∀ u v : (Fin n → ZMod 2) → ZMod 2, hammingDist u v = d →
        |f u - f v| ≤ c_f * (d : ℝ) from this (hammingDist u v) u v rfl
    intro d; induction d with
    | zero => intro u v hd; rw [hammingDist_eq_zero.mp hd]; simp
    | succ d ih =>
      intro u v hd
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (hammingDist_pos.mp (by rw [hd]; exact Nat.succ_pos d))
      let w : (Fin n → ZMod 2) → ZMod 2 := Function.update u i (v i)
      have huw : |f u - f w| ≤ c_f :=
        hbd i u w fun j hj ↦ (Function.update_of_ne hj (v i) u).symm
      have hwd : hammingDist w v = d := by
        have hins : (univ.filter fun j ↦ u j ≠ v j) = insert i (univ.filter fun j ↦ w j ≠ v j) := by
          ext j; by_cases hji : j = i
          · subst hji; simp [hi]
          · simp only [mem_filter, mem_univ, true_and, mem_insert, hji, false_or, w]
            rw [Function.update_of_ne hji]
        have hcard : hammingDist u v = hammingDist w v + 1 := by
          change (univ.filter fun j ↦ u j ≠ v j).card = (univ.filter fun j ↦ w j ≠ v j).card + 1
          rw [hins, card_insert_of_notMem (by simp [w])]
        omega
      calc |f u - f v| = |(f u - f w) + (f w - f v)| := by ring_nf
        _ ≤ |f u - f w| + |f w - f v| := abs_add_le _ _
        _ ≤ c_f + c_f * (d : ℝ) := add_le_add huw (ih w v hwd)
        _ = c_f * ((d + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Raginsky–Sason concentration inequality on the binary symmetric channel noise space: for
$q \in (0, 1 / 2)$, any Hamming-Lipschitz function $f$ with constant $c_f$, and any $\alpha > 0$,
$\Pr[f(\mathbf{Y}) - \mathbb{E}[f(\mathbf{Y})] > \alpha] \le
\exp\bigl(-\ln((1 - q)/q) \cdot \alpha^2 / (2^n c_f^2 (1 - 2q))\bigr)$. -/
theorem thm_rag {n : ℕ} {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {f : ((Fin n → ZMod 2) → ZMod 2) → ℝ} {c_f : ℝ} (hf : IsHammingLipschitz f c_f)
    {α : ℝ} (hα : 0 < α) :
    (bscMeasure n q).real {y | α < f y - ∫ z, f z ∂(bscMeasure n q)} ≤
      Real.exp (-Real.log ((1 - (q : ℝ)) / (q : ℝ)) * α ^ 2 /
        ((2 ^ n : ℝ) * c_f ^ 2 * (1 - 2 * (q : ℝ)))) := by
  have hbd : HasBoundedDifferences f (fun _ ↦ c_f) :=
    isHammingLipschitz_iff_hasBoundedDifferences.mp hf
  let μ := Measure.pi fun _ : Fin n → ZMod 2 ↦ bernoulliMeasure (1 : ZMod 2) 0 q
  have hsub : {y | α < f y - ∫ z, f z ∂μ} ⊆ {y | α ≤ f y - ∫ z, f z ∂μ} :=
    fun _ (hy : α < _) ↦ hy.le
  rw [bscMeasure_def]; refine (measureReal_mono hsub).trans ?_
  simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
    hbd.measureReal_sub_integral_ge_le_raginskySason (1 : ZMod 2) 0 hq
      (measurable_of_finite f) hα.le

private lemma bitToSign_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod 2) :
    bitToSign (∑ i ∈ s, g i) = ∏ i ∈ s, bitToSign (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, bitToSign_add, ih, prod_insert ha]

private lemma integral_sum_of_finite {α ι : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset ι)
    (g : ι → α → ℝ) : ∫ y, (∑ i ∈ s, g i y) ∂μ = ∑ i ∈ s, ∫ y, g i y ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [sum_insert ha]; rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

private lemma integral_prod_bitToSign_bscMeasure {n : ℕ} (q : unitInterval)
    (S : Finset (Fin n → ZMod 2)) :
    ∫ y, (∏ u ∈ S, bitToSign (y u)) ∂(bscMeasure n q) = (1 - 2 * (q : ℝ)) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    let μ : (Fin n → ZMod 2) → Measure (ZMod 2) := fun _ ↦ bernoulliMeasure (1 : ZMod 2) 0 q
    rw [bscMeasure_def] at ih ⊢
    rw [← TauCeti.integral_integral_update_pi μ a Integrable.of_finite]
    have hinner (y : (Fin n → ZMod 2) → ZMod 2) :
        (∫ z, (∏ u ∈ insert a S, bitToSign (Function.update y a z u)) ∂μ a) =
          (1 - 2 * (q : ℝ)) * ∏ u ∈ S, bitToSign (y u) := by
      have hprod (z : ZMod 2) : (∏ u ∈ insert a S, bitToSign (Function.update y a z u)) =
          bitToSign z * ∏ u ∈ S, bitToSign (y u) := by
        rw [prod_insert ha, Function.update_self]; congr 1
        exact prod_congr rfl fun u hu ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hu ha)]
      simp_rw [hprod]; rw [integral_mul_const, show μ a = bernoulliMeasure (1 : ZMod 2) 0 q from
        rfl, integral_bernoulliMeasure]
      simp only [bitToSign_one, bitToSign_zero, smul_eq_mul]; ring
    simp_rw [hinner]; rw [integral_const_mul, ih, card_insert_of_notMem ha, pow_succ']

/-- Expectation formula $\mathbb{E}[\sum_B Z_B(\mathbf{x})] = n_{k, n} \widehat{p}$ under
$\mathrm{BSC}(q)$. -/
theorem integral_puncturedParitySum {n : ℕ} (k : ℕ) (q : unitInterval) (x : Fin n → ZMod 2) :
    ∫ y, puncturedParitySum k y x ∂(bscMeasure n q) = (nSubspaces k n : ℝ) * pHat (q : ℝ) k := by
  classical
  cases nonempty_fintype (kSubspaces n k)
  rw [show (fun y ↦ puncturedParitySum k y x) =
      fun y ↦ ∑ B : kSubspaces n k, if cosetPuncturedParity B y x = 1 then (1 : ℝ) else 0 from by
    ext y; rw [puncturedParitySum_def, finsum_eq_sum_of_fintype], integral_sum_of_finite]
  have hterm (B : kSubspaces n k) :
      (∫ y, (if cosetPuncturedParity B y x = 1 then (1 : ℝ) else 0) ∂(bscMeasure n q)) =
        pHat (q : ℝ) k := by
    let S : Finset (Fin n → ZMod 2) := univ.filter fun b ↦ b ∈ B.1 ∧ b ≠ 0
    let T : Finset (Fin n → ZMod 2) := S.image (x + ·)
    have hcardT : T.card = 2 ^ k - 1 := by
      have h0 : (0 : Fin n → ZMod 2) ∈ univ.filter (· ∈ B.1) :=
        mem_filter.mpr ⟨mem_univ _, B.1.zero_mem⟩
      have heq : S = (univ.filter (· ∈ B.1)).erase 0 := by ext b; simp [S, and_comm]
      rw [card_image_of_injective S (add_right_injective x), heq, card_erase_of_mem h0,
        ← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2) (V := B.1), ZMod.card, B.2]
    have hind : (fun y : (Fin n → ZMod 2) → ZMod 2 ↦
        if cosetPuncturedParity B y x = 1 then (1 : ℝ) else 0) =
        fun y ↦ (1 - ∏ u ∈ T, bitToSign (y u)) / 2 := by
      ext y; rw [show (if cosetPuncturedParity B y x = 1 then (1 : ℝ) else 0) =
          (1 - bitToSign (cosetPuncturedParity B y x)) / 2 from by
        rcases zmodTwo_cases (cosetPuncturedParity B y x) with h | h <;> simp [h],
        cosetPuncturedParity_eq_sum, bitToSign_sum]; congr 2
      exact (Finset.prod_image (f := fun u ↦ bitToSign (y u)) (s := S) (g := (x + ·))
        fun _ _ _ _ h ↦ add_left_cancel h).symm
    rw [hind, integral_div, integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const, probReal_univ, one_smul, integral_prod_bitToSign_bscMeasure, hcardT, pHat_def]
  simp_rw [hterm, sum_const, card_univ, card_kSubspaces, nsmul_eq_mul]

/-- Coordinatewise bounded-differences bound $n_{k-1, n-1}$ for `puncturedParitySum`. -/
theorem hasBoundedDifferences_puncturedParitySum {n k : ℕ} (hk : 1 ≤ k) (x : Fin n → ZMod 2) :
    HasBoundedDifferences (fun y ↦ puncturedParitySum k y x)
      (fun _ ↦ (nSubspaces (k - 1) (n - 1) : ℝ)) := by
  classical
  cases nonempty_fintype (kSubspaces n k)
  rw [hasBoundedDifferences_iff]; intro z u v huv
  by_cases hzx : z = x
  · have heq : puncturedParitySum k u x = puncturedParitySum k v x := by
      rw [puncturedParitySum_def, puncturedParitySum_def, finsum_eq_sum_of_fintype,
        finsum_eq_sum_of_fintype]
      refine sum_congr rfl fun B _ ↦ ?_
      rw [cosetPuncturedParity_eq_sum, cosetPuncturedParity_eq_sum,
        show ∑ b ∈ univ.filter (fun b ↦ b ∈ B.1 ∧ b ≠ 0), u (x + b) =
          ∑ b ∈ univ.filter (fun b ↦ b ∈ B.1 ∧ b ≠ 0), v (x + b) from
        sum_congr rfl fun b hb ↦ huv (x + b) fun h ↦
          (mem_filter.mp hb).2.2 (add_left_cancel (h.trans (hzx.trans (add_zero x).symm)))]
    rw [heq, sub_self, abs_zero]; exact Nat.cast_nonneg _
  · have hv0 : z - x ≠ 0 := sub_ne_zero.mpr hzx
    rw [puncturedParitySum_def, puncturedParitySum_def, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun B : kSubspaces n k ↦
      if z - x ∈ B.1 then (1 : ℝ) else 0) fun B _ ↦ ?_).trans_eq ?_)
    · by_cases hmem : z - x ∈ B.1
      · simp only [hmem, ↓reduceIte]; split_ifs <;> norm_num
      · have heq : cosetPuncturedParity B u x = cosetPuncturedParity B v x := by
          rw [cosetPuncturedParity_eq_sum, cosetPuncturedParity_eq_sum]
          refine sum_congr rfl fun b hb ↦ huv (x + b) fun hxb ↦ hmem ?_
          rw [show z - x = b by rw [← hxb, add_sub_cancel_left]]; exact (mem_filter.mp hb).2.1
        simp [hmem, heq]
    · rw [Finset.sum_boole, card_kSubspaces_containing_vec hk hv0]

/-- `puncturedParitySum k · x` is Hamming-Lipschitz with constant $n_{k-1, n-1}$ for $1 \le k$. -/
theorem isHammingLipschitz_puncturedParitySum {n k : ℕ} (hk : 1 ≤ k) (x : Fin n → ZMod 2) :
    IsHammingLipschitz (fun y ↦ puncturedParitySum k y x) (nSubspaces (k - 1) (n - 1) : ℝ) :=
  isHammingLipschitz_iff_hasBoundedDifferences.mpr (hasBoundedDifferences_puncturedParitySum hk x)

/-- Sharpness of the Lipschitz constant $n_{k-1, n-1}$ for `puncturedParitySum` at distance $1$. -/
theorem exists_abs_puncturedParitySum_sub_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → ZMod 2) : ∃ u v : (Fin n → ZMod 2) → ZMod 2, hammingDist u v = 1 ∧
      |puncturedParitySum k u x - puncturedParitySum k v x| =
        (nSubspaces (k - 1) (n - 1) : ℝ) := by
  classical
  cases nonempty_fintype (kSubspaces n k)
  let b₀ : Fin n → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  have hb₀ : b₀ ≠ 0 := fun h ↦ by simpa [b₀] using congrFun h ⟨0, by omega⟩
  let z₀ : (Fin n → ZMod 2) → ZMod 2 := 0; let v := Function.update z₀ (x + b₀) 1
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  refine ⟨z₀, v, ?_, ?_⟩
  · change (univ.filter fun w ↦ z₀ w ≠ v w).card = 1
    rw [show (univ.filter fun w ↦ z₀ w ≠ v w) = {x + b₀} from by
      ext w; by_cases hw : w = x + b₀ <;> simp [z₀, v, hw], card_singleton]
  · have hu0 : puncturedParitySum k z₀ x = 0 := by
      rw [puncturedParitySum_def, finsum_eq_sum_of_fintype]
      exact sum_eq_zero fun B _ ↦ by rw [cosetPuncturedParity_eq_sum]; simp [z₀, h01]
    have hv_eq : puncturedParitySum k v x = (nSubspaces (k - 1) (n - 1) : ℝ) := by
      rw [puncturedParitySum_def, finsum_eq_sum_of_fintype]
      have hB (B : kSubspaces n k) : (if cosetPuncturedParity B v x = 1 then (1 : ℝ) else 0) =
          if b₀ ∈ B.1 then 1 else 0 := by
        rw [cosetPuncturedParity_eq_sum]; dsimp only [v]
        by_cases hmem : b₀ ∈ B.1
        · have hb₀_in : b₀ ∈ univ.filter (fun b ↦ b ∈ B.1 ∧ b ≠ 0) :=
            mem_filter.mpr ⟨mem_univ _, hmem, hb₀⟩
          rw [sum_eq_single b₀
            (fun b _ hbb₀ ↦ Function.update_of_ne (fun h ↦ hbb₀ (add_left_cancel h)) 1 z₀)
            (fun h ↦ absurd hb₀_in h), Function.update_self]; simp [hmem]
        · rw [sum_eq_zero fun b hb ↦ Function.update_of_ne
            (fun h ↦ hmem (by rw [← add_left_cancel h]; exact (mem_filter.mp hb).2.1)) 1 z₀]
          simp [hmem, h01]
      simp_rw [hB]; rw [Finset.sum_boole, card_kSubspaces_containing_vec hk hb₀]
    rw [hu0, hv_eq, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

/-- General Raginsky–Sason concentration inequality for `puncturedParitySum` on $\mathrm{BSC}(q)$
with $1 \le k \le n$, $q \in (0, 1 / 2)$, and $\varepsilon > 0$. -/
theorem lem_conc_general {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {q : unitInterval}
    (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) (x : Fin n → ZMod 2) {ε : ℝ} (hε : 0 < ε) :
    (bscMeasure n q).real {y | (nSubspaces k n : ℝ) * ε <
        |puncturedParitySum k y x - (nSubspaces k n : ℝ) * pHat (q : ℝ) k|} ≤
      2 * Real.exp (-Real.log ((1 - (q : ℝ)) / (q : ℝ)) *
        ((2 ^ n : ℝ) * ε ^ 2 * (2 : ℝ) ^ (-2 * (k : ℤ) - 2)) / (1 - 2 * (q : ℝ))) := by
  let f : ((Fin n → ZMod 2) → ZMod 2) → ℝ := fun y ↦ puncturedParitySum k y x
  let α : ℝ := (nSubspaces k n : ℝ) * ε
  have hα : 0 < α := mul_pos (Nat.cast_pos.mpr (nSubspaces_pos hkn)) hε
  have hlip : IsHammingLipschitz f (nSubspaces (k - 1) (n - 1) : ℝ) :=
    isHammingLipschitz_puncturedParitySum hk x
  have hlip_neg : IsHammingLipschitz (-f) (nSubspaces (k - 1) (n - 1) : ℝ) := fun u v ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hlip u v
  have hsub_set : {y | α < |f y - ∫ z, f z ∂(bscMeasure n q)|} ⊆
      {y | α < f y - ∫ z, f z ∂(bscMeasure n q)} ∪
        {y | α < (-f) y - ∫ z, (-f) z ∂(bscMeasure n q)} := fun y hy ↦ by
    rw [Set.mem_ofPred_eq, lt_abs] at hy; rcases hy with h1 | h2
    · exact Or.inl h1
    · refine Or.inr ?_; rw [Set.mem_ofPred_eq, Pi.neg_apply, show (∫ z, (-f) z ∂bscMeasure n q) =
        -∫ z, f z ∂bscMeasure n q from integral_neg f]; linarith
  have hstep1 : (bscMeasure n q).real {y | α < |f y - (nSubspaces k n : ℝ) * pHat (q : ℝ) k|} ≤
      2 * Real.exp (-Real.log ((1 - (q : ℝ)) / (q : ℝ)) * α ^ 2 /
        ((2 ^ n : ℝ) * (nSubspaces (k - 1) (n - 1) : ℝ) ^ 2 * (1 - 2 * (q : ℝ)))) := by
    rw [← integral_puncturedParitySum k q x]
    exact (measureReal_mono hsub_set).trans ((measureReal_union_le _ _).trans
      (by linarith [thm_rag hq hlip hα, thm_rag hq hlip_neg hα]))
  refine hstep1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le)
  have hlog_pos : 0 < Real.log ((1 - (q : ℝ)) / (q : ℝ)) :=
    Real.log_pos ((one_lt_div hq.1).mpr (by linarith [hq.2]))
  have h12q : 0 < 1 - 2 * (q : ℝ) := by linarith [hq.2]
  have hsub_pos : (0 : ℝ) < (nSubspaces (k - 1) (n - 1) : ℝ) :=
    Nat.cast_pos.mpr (nSubspaces_pos (by omega))
  have hsq : ((2 ^ n : ℝ) / (2 ^ (k + 1) : ℝ)) ^ 2 ≤
      ((nSubspaces k n : ℝ) / (nSubspaces (k - 1) (n - 1) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (nSubspaces_div_containing_ge hk hkn) 2
  have hzpow : (2 : ℝ) ^ (-2 * (k : ℤ) - 2) = 1 / ((2 ^ (k + 1) : ℝ) ^ 2) := by
    rw [show (-2 * (k : ℤ) - 2) = -(((2 * (k + 1) : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast,
      pow_mul', one_div]
  have hkey : (2 ^ n : ℝ) * ε ^ 2 * (2 : ℝ) ^ (-2 * (k : ℤ) - 2) ≤
      α ^ 2 / ((2 ^ n : ℝ) * (nSubspaces (k - 1) (n - 1) : ℝ) ^ 2) := by
    have h2n_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
    rw [show (2 ^ n : ℝ) * ε ^ 2 * (2 : ℝ) ^ (-2 * (k : ℤ) - 2) =
        (((2 ^ n : ℝ) / (2 ^ (k + 1) : ℝ)) ^ 2) * (ε ^ 2 / (2 ^ n : ℝ)) by
          rw [hzpow]; field_simp [h2n_ne],
      show α ^ 2 / ((2 ^ n : ℝ) * (nSubspaces (k - 1) (n - 1) : ℝ) ^ 2) =
        (((nSubspaces k n : ℝ) / (nSubspaces (k - 1) (n - 1) : ℝ)) ^ 2) * (ε ^ 2 / (2 ^ n : ℝ)) by
          dsimp [α]; field_simp [h2n_ne, hsub_pos.ne']]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkey hlog_pos.le) h12q.le
  have heq1 : -Real.log ((1 - (q : ℝ)) / (q : ℝ)) * α ^ 2 /
      ((2 ^ n : ℝ) * (nSubspaces (k - 1) (n - 1) : ℝ) ^ 2 * (1 - 2 * (q : ℝ))) =
    -(Real.log ((1 - (q : ℝ)) / (q : ℝ)) *
      (α ^ 2 / ((2 ^ n : ℝ) * (nSubspaces (k - 1) (n - 1) : ℝ) ^ 2)) / (1 - 2 * (q : ℝ))) := by
    field_simp [h12q.ne', hsub_pos.ne']
  linarith [show -Real.log ((1 - (q : ℝ)) / (q : ℝ)) *
      ((2 ^ n : ℝ) * ε ^ 2 * (2 : ℝ) ^ (-2 * (k : ℤ) - 2)) / (1 - 2 * (q : ℝ)) =
    -(Real.log ((1 - (q : ℝ)) / (q : ℝ)) *
      ((2 ^ n : ℝ) * ε ^ 2 * (2 : ℝ) ^ (-2 * (k : ℤ) - 2)) / (1 - 2 * (q : ℝ))) by ring]

/-- Concentration of `puncturedParitySum` at the parent of leaf nodes ($n = m - (r - k - 1)$,
$q = p^{(r - k - 1)}$). -/
theorem lem_conc {m r k : ℕ} (hrm : r ≤ m) (hk : 1 ≤ k) (hkr : k ≤ r - 1)
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (x : Fin (m - (r - k - 1)) → ZMod 2) {ε : ℝ} (hε : 0 < ε) :
    (bscMeasure (m - (r - k - 1))
        ⟨pIter (p : ℝ) (r - k - 1), pIter_mem_unitInterval p.2.1 p.2.2 (r - k - 1)⟩).real
        {y | (nSubspaces k (m - (r - k - 1)) : ℝ) * ε < |puncturedParitySum k y x -
            (nSubspaces k (m - (r - k - 1)) : ℝ) * pHat (pIter (p : ℝ) (r - k - 1)) k|} ≤
      2 * Real.exp (-Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
        ((2 ^ (m - (r - k - 1)) : ℝ) * ε ^ 2 * (2 : ℝ) ^ (-2 * (k : ℤ) - 2)) /
        (1 - 2 * pIter (p : ℝ) (r - k - 1))) :=
  lem_conc_general hk (by omega)
    (show pIter (p : ℝ) (r - k - 1) ∈ Set.Ioo (0 : ℝ) (1 / 2) from
      pIter_mem_Ioo hp.1 hp.2 (r - k - 1)) x hε

/-- Exponential tail bound for `|phiBarHigh y x - phiBarInftyHigh k q y x| > ε`. -/
theorem measureReal_phiBarHigh_sub_gt_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) (x : Fin n → ZMod 2)
    {ε : ℝ} (hε : 0 < ε) :
    (bscMeasure n q).real {y | ε < |phiBarHigh (k := k) y x - phiBarInftyHigh k (q : ℝ) y x|} ≤
      2 * Real.exp (-Real.log ((1 - (q : ℝ)) / (q : ℝ)) *
        ((2 ^ n : ℝ) * ε ^ 2 * (2 : ℝ) ^ (-2 * (k : ℤ) - 2)) / (1 - 2 * (q : ℝ))) := by
  have hN_pos : (0 : ℝ) < (nSubspaces k n : ℝ) := Nat.cast_pos.mpr (nSubspaces_pos hkn)
  have hset : {y | ε < |phiBarHigh (k := k) y x - phiBarInftyHigh k (q : ℝ) y x|} =
      {y | (nSubspaces k n : ℝ) * ε <
        |puncturedParitySum k y x - (nSubspaces k n : ℝ) * pHat (q : ℝ) k|} := by
    ext y; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, abs_phiBarHigh_sub_phiBarInftyHigh hkn]
    have hmul : (nSubspaces k n : ℝ) *
        |puncturedParitySum k y x / (nSubspaces k n : ℝ) - pHat (q : ℝ) k| =
        |puncturedParitySum k y x - (nSubspaces k n : ℝ) * pHat (q : ℝ) k| := by
      have h1 : |(nSubspaces k n : ℝ)| *
          |puncturedParitySum k y x / (nSubspaces k n : ℝ) - pHat (q : ℝ) k| =
          |(nSubspaces k n : ℝ) *
            (puncturedParitySum k y x / (nSubspaces k n : ℝ) - pHat (q : ℝ) k)| :=
        (abs_mul _ _).symm
      rwa [abs_of_pos hN_pos, mul_sub, mul_div_cancel₀ _ hN_pos.ne'] at h1
    rw [← hmul, mul_lt_mul_iff_right₀ hN_pos]
  rw [hset]; exact lem_conc_general hk hkn hq x hε

/-- Deterministic majority-vote recovery at `x`: if `projEst = 0` and
`|phiBarHigh y x - phiBarInftyHigh k q y x| ≤ ε < 1 / 2 - pHat q k`, then
`aggFlip y projEst x = y x`. -/
theorem aggFlip_eq_of_phiBarHigh_close {n k : ℕ} (hkn : k ≤ n) {q ε : ℝ}
    {y : (Fin n → ZMod 2) → ZMod 2}
    {projEst : kSubspaces n k → (Fin (n - k) → ZMod 2) → ZMod 2} (hproj : projEst = 0)
    {x : Fin n → ZMod 2} (hclose : |phiBarHigh (k := k) y x - phiBarInftyHigh k q y x| ≤ ε)
    (hε : ε < 1 / 2 - pHat q k) : aggFlip y projEst x = y x := by
  subst hproj
  have hN_pos : (0 : ℝ) < (nSubspaces k n : ℝ) := Nat.cast_pos.mpr (nSubspaces_pos hkn)
  have hagg : (aggCount y (0 : kSubspaces n k → (Fin (n - k) → ZMod 2) → ZMod 2) x : ℝ) =
      (nSubspaces k n : ℝ) * phiBarHigh (k := k) y x := by
    rw [phiBarHigh_def, mul_div_cancel₀ _ hN_pos.ne']
  rw [aggFlip_def]; rw [phiBarInftyHigh_def] at hclose
  rcases zmodTwo_cases (y x) with hx | hx
  · simp only [hx, ↓reduceIte] at hclose
    have hlt : phiBarHigh (k := k) y x < 1 / 2 := by linarith [(abs_le.mp hclose).2]
    have hnot : ¬ (nSubspaces k n <
        2 * aggCount y (0 : kSubspaces n k → (Fin (n - k) → ZMod 2) → ZMod 2) x) := by
      rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_ofNat, hagg]; nlinarith
    simp [hx, hnot]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [hx, h10, ↓reduceIte] at hclose
    have hgt : 1 / 2 < phiBarHigh (k := k) y x := by linarith [(abs_le.mp hclose).1]
    have hyes : nSubspaces k n <
        2 * aggCount y (0 : kSubspaces n k → (Fin (n - k) → ZMod 2) → ZMod 2) x := by
      rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_ofNat, hagg]; nlinarith
    simp [hx, hyes]

/-- Full-word majority-vote recovery: if `projEst = 0` and
`|phiBarHigh y x - phiBarInftyHigh k q y x| ≤ ε < 1 / 2 - pHat q k` for all `x`, then
`aggStep y projEst = 0`. -/
theorem aggStep_eq_zero_of_forall_phiBarHigh_close {n k : ℕ} (hkn : k ≤ n) {q ε : ℝ}
    {y : (Fin n → ZMod 2) → ZMod 2}
    {projEst : kSubspaces n k → (Fin (n - k) → ZMod 2) → ZMod 2} (hproj : projEst = 0)
    (hclose : ∀ x, |phiBarHigh (k := k) y x - phiBarInftyHigh k q y x| ≤ ε)
    (hε : ε < 1 / 2 - pHat q k) : aggStep y projEst = 0 := by
  ext x; rw [aggStep_def, Pi.add_apply, aggFlip_eq_of_phiBarHigh_close hkn hproj (hclose x) hε,
    CharTwo.add_self_eq_zero, Pi.zero_apply]

/-! ### 3. Analytic Kearns–Saul vs. aggregation exponent ratio -/

private lemma two_mul_le_log_one_add_div_one_sub {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    2 * x ≤ Real.log ((1 + x) / (1 - x)) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt g (2 * t ^ 2 / ((1 + t) * (1 - t))) t := fun t ht ↦ by
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2, hx.2]
    refine ((((Real.hasDerivAt_log h1).comp t ((hasDerivAt_id t).const_add 1)).sub
      ((Real.hasDerivAt_log h2).comp t ((hasDerivAt_id t).const_sub 1))).sub
      ((hasDerivAt_id t).const_mul 2)).congr_deriv (by field_simp [h1, h2]; ring)
  have hmono : MonotoneOn g (Set.Icc 0 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ div_nonneg (by positivity) (mul_nonneg
        (by linarith [(interior_subset ht).1]) (by linarith [(interior_subset ht).2, hx.2])))
  have h0x : g 0 ≤ g x := hmono ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
  have hgx : g x = Real.log ((1 + x) / (1 - x)) - 2 * x := by
    dsimp [g]; rw [Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  linarith [show g 0 = 0 by simp [g]]

/-- Single-step Kearns–Saul log-odds doubling inequality: for every $v \in (0, 1)$,
$\frac{1}{v} \ln\frac{1 + v}{1 - v} \le \frac{2}{v^2} \ln\frac{1 + v^2}{1 - v^2}$. -/
theorem two_mul_log_div_sq_ge {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log ((1 + v) / (1 - v)) / v ≤ 2 * (Real.log ((1 + v ^ 2) / (1 - v ^ 2)) / v ^ 2) := by
  have hv2_lt : v ^ 2 < 1 := pow_lt_one₀ hv.1.le hv.2 (by norm_num)
  rcases le_total v (3 / 5) with hle | hge
  · have hlow := two_mul_le_log_one_add_div_one_sub ⟨sq_nonneg v, hv2_lt⟩
    have hrhs : 4 ≤ 2 * (Real.log ((1 + v ^ 2) / (1 - v ^ 2)) / v ^ 2) := by
      linarith [(le_div_iff₀ (sq_pos_of_pos hv.1)).mpr hlow]
    have h1v : 0 < 1 - v := by linarith [hv.2]
    have hlhs : Real.log ((1 + v) / (1 - v)) / v ≤ 4 := by
      rw [div_le_iff₀ hv.1, div_eq_mul_inv, Real.log_mul (by linarith [hv.1]) (inv_ne_zero h1v.ne')]
      have hinv : (1 - v)⁻¹ - 1 ≤ 3 * v := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1v]; nlinarith [hv.1]
      linarith [Real.log_le_sub_one_of_pos (by linarith [hv.1] : 0 < 1 + v),
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1v)]
    exact hlhs.trans hrhs
  · have h1v : 0 < 1 - v := by linarith [hv.2]
    have h1v2 : 0 < 1 - v ^ 2 := by linarith
    have hlog_pos : 0 < Real.log ((1 + v) / (1 - v)) :=
      Real.log_pos ((one_lt_div h1v).mpr (by linarith [hv.1]))
    have hpoly_le : (1 + v) / (1 - v) ≤ ((1 + v ^ 2) / (1 - v ^ 2)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ h1v (sq_pos_of_pos h1v2)]
      have hid : (1 + v ^ 2) ^ 2 * (1 - v) - (1 + v) * (1 - v ^ 2) ^ 2 =
          2 * v * (1 - v) * ((v - 3 / 5) * (v ^ 2 + 8 / 5 * v + 49 / 25) + 22 / 125) := by ring
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * v * (1 - v))
        (add_nonneg (mul_nonneg (by linarith : 0 ≤ v - 3 / 5)
          (by positivity : 0 ≤ v ^ 2 + 8 / 5 * v + 49 / 25)) (by norm_num : (0 : ℝ) ≤ 22 / 125))]
    have hlog_le : Real.log ((1 + v) / (1 - v)) ≤ 2 * Real.log ((1 + v ^ 2) / (1 - v ^ 2)) := by
      simpa [Real.log_pow] using Real.log_le_log (div_pos (by linarith [hv.1]) h1v) hpoly_le
    calc Real.log ((1 + v) / (1 - v)) / v
        ≤ (2 * Real.log ((1 + v ^ 2) / (1 - v ^ 2))) / v :=
          div_le_div_of_nonneg_right hlog_le hv.1.le
      _ ≤ (2 * Real.log ((1 + v ^ 2) / (1 - v ^ 2))) / v ^ 2 :=
          div_le_div_of_nonneg_left (hlog_pos.le.trans hlog_le) (sq_pos_of_pos hv.1)
            (by nlinarith [hv.1, hv.2])
      _ = 2 * (Real.log ((1 + v ^ 2) / (1 - v ^ 2)) / v ^ 2) := by ring

private lemma log_div_le_pow_two_mul_log_div_pow (k : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log ((1 + u) / (1 - u)) / u ≤
      (2 : ℝ) ^ k * Real.log ((1 + u ^ (2 ^ k)) / (1 - u ^ (2 ^ k))) / u ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := two_mul_log_div_sq_ge
      (v := u ^ (2 ^ k)) ⟨pow_pos hu.1 _, pow_lt_one₀ hu.1.le hu.2 (by positivity)⟩
    rw [← pow_mul, ← pow_succ] at hstep
    calc Real.log ((1 + u) / (1 - u)) / u
        ≤ (2 : ℝ) ^ k * (Real.log ((1 + u ^ (2 ^ k)) / (1 - u ^ (2 ^ k))) / u ^ (2 ^ k)) := by
          simpa [mul_div_assoc] using ih
      _ ≤ (2 : ℝ) ^ k * (2 * (Real.log ((1 + u ^ (2 ^ (k + 1))) / (1 - u ^ (2 ^ (k + 1)))) /
            u ^ (2 ^ (k + 1)))) := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (2 : ℝ) ^ (k + 1) * Real.log ((1 + u ^ (2 ^ (k + 1))) / (1 - u ^ (2 ^ (k + 1)))) /
            u ^ (2 ^ (k + 1)) := by rw [pow_succ]; ring

/-- Iterated Kearns–Saul log-odds inequality for all $k \in \mathbb{N}$ and $u \in (0, 1)$. -/
theorem pow_two_mul_log_div_pow_ge (k : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      (2 : ℝ) ^ k * Real.log ((1 + u ^ (2 ^ k)) / (1 - u ^ (2 ^ k))) / u ^ (2 ^ k) := by
  have h1u : 1 - u < 1 + u := by linarith [hu.1]
  have := Real.log_pos ((one_lt_div (by linarith [hu.2] : 0 < 1 - u)).mpr h1u)
  exact ((le_div_iff₀ hu.1).mpr (by nlinarith [hu.2])).trans
    (log_div_le_pow_two_mul_log_div_pow k hu)

/-- Strengthened iterated Kearns–Saul log-odds inequality for $k \ge 2$ and $u \in (0, 1)$. -/
theorem pow_two_mul_log_div_pow_ge_two_mul {k : ℕ} (hk : 2 ≤ k) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 2 * Real.log ((1 + u) / (1 - u)) ≤
      (2 : ℝ) ^ k * Real.log ((1 + u ^ (2 ^ k)) / (1 - u ^ (2 ^ k))) / u ^ (2 ^ k) := by
  have hu4_pos : 0 < u ^ 4 := pow_pos hu.1 4
  have hu4_lt : u ^ 4 < 1 := pow_lt_one₀ hu.1.le hu.2 (by norm_num)
  have hbase : 2 * Real.log ((1 + u) / (1 - u)) ≤
      4 * Real.log ((1 + u ^ 4) / (1 - u ^ 4)) / u ^ 4 := by
    rw [le_div_iff₀ hu4_pos]; rcases le_total u (19 / 20) with hle | hge
    · have hfrac_le : (1 + u) / (1 - u) ≤ 39 := by rw [div_le_iff₀ (by linarith [hu.2])]; linarith
      have hexp4 : (39 : ℝ) ≤ Real.exp 4 := by
        have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he4 : (27 / 10 : ℝ) ^ 4 ≤ Real.exp 4 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) he1.le 4
        exact (by norm_num : (39 : ℝ) ≤ (27 / 10) ^ 4).trans he4
      have hlog_le4 : Real.log ((1 + u) / (1 - u)) ≤ 4 :=
        (Real.log_le_iff_le_exp (div_pos (by linarith [hu.1]) (by linarith [hu.2]))).mpr
          (hfrac_le.trans hexp4)
      nlinarith [two_mul_le_log_one_add_div_one_sub ⟨hu4_pos.le, hu4_lt⟩]
    · let t : ℝ := 1 - u
      have ht_pos : 0 < t := by dsimp [t]; linarith [hu.2]
      have ht_le : t ≤ 1 / 20 := by dsimp [t]; linarith
      have h1u4_ge : (8 / 5 : ℝ) ≤ 1 + u ^ 4 := by
        linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19 / 20) hge 4,
          show (8 / 5 : ℝ) ≤ 1 + (19 / 20 : ℝ) ^ 4 by norm_num]
      have h1_sub_u4_le : 1 - u ^ 4 ≤ 4 * t := by
        rw [show 1 - u ^ 4 = t * ((1 + u) * (1 + u ^ 2)) by dsimp [t]; ring]
        nlinarith [hu.1, hu.2, pow_lt_one₀ hu.1.le hu.2 (by norm_num : 2 ≠ 0)]
      have hdiv_ge : 2 / (5 * t) ≤ (1 + u ^ 4) / (1 - u ^ 4) := by
        calc 2 / (5 * t) = (8 / 5) / (4 * t) := by field_simp [ht_pos.ne']; ring
          _ ≤ (1 + u ^ 4) / (4 * t) := div_le_div_of_nonneg_right h1u4_ge (by positivity)
          _ ≤ (1 + u ^ 4) / (1 - u ^ 4) :=
              div_le_div_of_nonneg_left (by positivity) (by linarith) h1_sub_u4_le
      have hsq_ge : (1 + u) / (1 - u) ≤ ((1 + u ^ 4) / (1 - u ^ 4)) ^ 2 := by
        have h1 : (1 + u) / t ≤ (2 / (5 * t)) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ ht_pos (by positivity)]; nlinarith [hu.2, ht_le]
        exact h1.trans (pow_le_pow_left₀ (by positivity) hdiv_ge 2)
      have hlog_le : Real.log ((1 + u) / (1 - u)) ≤ 2 * Real.log ((1 + u ^ 4) / (1 - u ^ 4)) := by
        simpa [Real.log_pow] using Real.log_le_log (div_pos (by linarith [hu.1]) ht_pos) hsq_ge
      have hlog_pos : 0 < Real.log ((1 + u) / (1 - u)) :=
        Real.log_pos ((one_lt_div (by linarith [hu.2] : 0 < 1 - u)).mpr (by linarith [hu.1]))
      nlinarith
  have hstep := log_div_le_pow_two_mul_log_div_pow (k - 2) ⟨hu4_pos, hu4_lt⟩
  rw [show (u ^ 4) ^ (2 ^ (k - 2)) = u ^ (2 ^ k) by
    rw [← pow_mul, show 4 * 2 ^ (k - 2) = 2 ^ 2 * 2 ^ (k - 2) by norm_num, ← pow_add,
      show 2 + (k - 2) = k by omega]] at hstep
  calc 2 * Real.log ((1 + u) / (1 - u))
      ≤ 4 * (Real.log ((1 + u ^ 4) / (1 - u ^ 4)) / u ^ 4) := by simpa [mul_div_assoc] using hbase
    _ ≤ 4 * ((2 : ℝ) ^ (k - 2) * Real.log ((1 + u ^ (2 ^ k)) / (1 - u ^ (2 ^ k))) /
          u ^ (2 ^ k)) := mul_le_mul_of_nonneg_left hstep (by norm_num)
    _ = (2 : ℝ) ^ k * Real.log ((1 + u ^ (2 ^ k)) / (1 - u ^ (2 ^ k))) / u ^ (2 ^ k) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← mul_div_assoc, ← mul_assoc, ← pow_add,
          show 2 + (k - 2) = k by omega]

private lemma fht_raginskySason_exp_ident {n k : ℕ} (hkn : k ≤ n) (s : ℕ) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ε : ℝ) :
    let u := 1 - 2 * pIter p s
    Real.log ((1 - pIter p s) / pIter p s) = Real.log ((1 + u) / (1 - u)) ∧
      ((2 : ℝ) ^ k * Real.log ((1 + u ^ (2 ^ k)) / (1 - u ^ (2 ^ k))) / u ^ (2 ^ k)) *
          ((2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ n : ℝ) * ε ^ 2) =
        Real.log ((1 - pIter p (s + k)) / pIter p (s + k)) *
          (2 ^ (n - k) : ℝ) * ε ^ 2 / (4 * (1 - 2 * pIter p (s + k))) := by
  intro u
  have hqs := pIter_mem_Ioo hp.1 hp.2 s; have hqsk := pIter_mem_Ioo hp.1 hp.2 (s + k)
  have hu_pow : u ^ (2 ^ k) = 1 - 2 * pIter p (s + k) := by
    rw [← pIter_add, one_sub_two_mul_pIter (pIter p s) k]
  have hlog1 : (1 - pIter p s) / pIter p s = (1 + u) / (1 - u) := by
    dsimp [u]; field_simp [hqs.1.ne']; ring
  have hlog2 : (1 + u ^ (2 ^ k)) / (1 - u ^ (2 ^ k)) =
      (1 - pIter p (s + k)) / pIter p (s + k) := by rw [hu_pow]; field_simp [hqsk.1.ne']; ring
  refine ⟨by rw [hlog1], ?_⟩
  rw [hlog2, hu_pow, show (2 ^ n : ℝ) = (2 ^ (n - k) : ℝ) * (2 ^ k : ℝ) by
      rw [← pow_add, Nat.sub_add_cancel hkn],
    show (2 : ℝ) ^ (-2 * (k : ℤ) - 2) = 1 / (4 * ((2 : ℝ) ^ k) ^ 2) by
      rw [show (-2 * (k : ℤ) - 2) = -(((2 * k + 2 : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast,
        pow_add, pow_mul', one_div]; ring]
  have h12 : 1 - 2 * pIter p (s + k) ≠ 0 := by linarith [hqsk.2]
  have h2k_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
  field_simp [h12, h2k_ne]

/-- Comparison between the parent aggregation exponent at level `s` and the leaf FHT Raginsky–Sason
exponent at level `s + k` for $k \le n$ and $p \in (0, 1 / 2)$. -/
theorem fht_raginskySason_exp_ge {n k : ℕ} (hkn : k ≤ n) (s : ℕ) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ε : ℝ) :
    Real.log ((1 - pIter p s) / pIter p s) *
        (2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ n : ℝ) * ε ^ 2 ≤
      Real.log ((1 - pIter p (s + k)) / pIter p (s + k)) *
        (2 ^ (n - k) : ℝ) * ε ^ 2 / (4 * (1 - 2 * pIter p (s + k))) := by
  have hqs := pIter_mem_Ioo hp.1 hp.2 s
  have hu : 1 - 2 * pIter p s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hqs.2], by linarith [hqs.1]⟩
  obtain ⟨hlog, hrhs⟩ := fht_raginskySason_exp_ident hkn s hp ε
  rw [hlog, ← hrhs, mul_assoc (Real.log _), mul_assoc (Real.log _)]
  exact mul_le_mul_of_nonneg_right (pow_two_mul_log_div_pow_ge k hu) (by positivity)

/-- Strengthened exponent comparison for $2 \le k \le n$ and $p \in (0, 1 / 2)$. -/
theorem fht_raginskySason_exp_ge_two_mul {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (s : ℕ) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ε : ℝ) :
    2 * (Real.log ((1 - pIter p s) / pIter p s) *
        (2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ n : ℝ) * ε ^ 2) ≤
      Real.log ((1 - pIter p (s + k)) / pIter p (s + k)) *
        (2 ^ (n - k) : ℝ) * ε ^ 2 / (4 * (1 - 2 * pIter p (s + k))) := by
  have hqs := pIter_mem_Ioo hp.1 hp.2 s
  have hu : 1 - 2 * pIter p s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hqs.2], by linarith [hqs.1]⟩
  obtain ⟨hlog, hrhs⟩ := fht_raginskySason_exp_ident hkn s hp ε
  rw [hlog, ← hrhs,
    show 2 * (Real.log ((1 + (1 - 2 * pIter p s)) / (1 - (1 - 2 * pIter p s))) *
      (2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ n : ℝ) * ε ^ 2) =
      (2 * Real.log ((1 + (1 - 2 * pIter p s)) / (1 - (1 - 2 * pIter p s)))) *
        ((2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ n : ℝ) * ε ^ 2) by ring]
  exact mul_le_mul_of_nonneg_right (pow_two_mul_log_div_pow_ge_two_mul hk hu) (by positivity)

end Papers.arxiv_2412_08129

end
