module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v1),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12286.GeneralizedAngleBase

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Generalized Angle Operators: Logarithmic Action, CCR-Domains, and Ultra-Weak Time Operators

Formalization of Lemma 4.13 (`\label{log_gf}`) and Theorems 4.14–4.16 of Section 4.3 of
Fumio Hiroshima and Noriaki Teranishi,
*Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v1`),
re-exporting the core operators and Lemmas 4.10–4.12 from `GeneralizedAngleBase`.

## Main declarations

- `angleLogCoeff`, `angleDomain`, `lemma_4_12_log`: Lemma 4.13 (`\label{log_gf}`) for the action
  of `log(g_{N+2} L²)` on `(f_N (L*)²)^n ξ_{α, f}`.
- `angleK0Span`, `theorem_4_13`: Theorem 4.14 (`\label{T1}`), establishing the even CCR-domain
  `K_0` for `(i/2) log(g_{N+2} L²)`.
- `hR1Op`, `angleConjG`, `angleDomainOdd`, `mem_hR1Op_domain_of_angleDomainOdd`, `angleK1Span`,
  `theorem_4_14_eigenvec`, `theorem_4_14_ccr`: Theorem 4.15 (`\label{T2}`), establishing the odd
  CCR-domain `K_1`.
- `angleUltraWeakForm`, `theorem_4_15_ultraWeakOn`, `theorem_4_15_ultraWeak`, `theorem_4_15_dense`,
  `theorem_4_16`: Theorem 4.16, constructing the ultra-weak time operator
  `T_{g, g'} = T_{0g} ⊕ T_{1g'}` with explicit symmetric and ultra-weak CCR-domain `K_0 ⊔ K_1`,
  and proving density of `K_0 ⊔ K_1`.

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v1`),
Section 4.3 (lines 1170–1326).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

/-! ### 1. Lemma 4.13 (`\label{log_gf}`) and Theorem 4.14 (`\label{T1}`) -/

/-- The scalar `r`-th derivative coefficient `d^r/dα^r (log(α β))`. -/
@[expose]
def angleLogCoeff (α β : ℂ) (r : ℕ) : ℂ :=
  if r = 0 then Complex.log (α * β)
  else (-1 : ℂ) ^ (r - 1) * ((r - 1).factorial : ℂ) * α⁻¹ ^ r

/-- The domain `D_{f, β} = {α ∈ ℂ | |1 - α β| < 1 ∧ |α| < M_f}` of Section 4.3. -/
@[expose]
def angleDomain (Mf : ℝ≥0∞) (β : ℂ) : Set ℂ :=
  {α : ℂ | ‖1 - α * β‖ < 1 ∧ ENNReal.ofReal ‖α‖ < Mf}

private lemma hasSum_choose_mul_pow {z : ℂ} (hz : ‖z‖ < 1) (s : ℕ) :
    Summable (fun j : ℕ ↦ ‖((j + s).choose s : ℂ) * z ^ j‖) ∧
      HasSum (fun j : ℕ ↦ ((j + s).choose s : ℂ) * z ^ j) ((1 - z)⁻¹ ^ (s + 1)) := by
  induction s with
  | zero =>
    exact ⟨(summable_geometric_of_lt_one (norm_nonneg z) hz).congr fun j ↦ by simp,
      by simpa using hasSum_geometric_of_norm_lt_one hz⟩
  | succ s ih =>
    have hg_norm : Summable fun j : ℕ ↦ ‖z ^ j‖ :=
      (summable_geometric_of_lt_one (norm_nonneg z) hz).congr fun j ↦ (norm_pow z j).symm
    have hanti : ∀ m : ℕ,
        (∑ kl ∈ Finset.antidiagonal m, (((kl.1 + s).choose s : ℂ) * z ^ kl.1) * z ^ kl.2) =
          ((m + (s + 1)).choose (s + 1) : ℂ) * z ^ m := fun m ↦ by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        (((a + s).choose s : ℂ) * z ^ a) * z ^ b)]
      have hterm : ∀ i ∈ Finset.range (m + 1),
          (((i + s).choose s : ℂ) * z ^ i) * z ^ (m - i) = ((i + s).choose s : ℂ) * z ^ m :=
        fun i hi ↦ by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]; congr 1
      have hhs : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (i + s).choose s =
          (n + (s + 1)).choose (s + 1) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, ihn, show n + 1 + (s + 1) = (n + (s + 1)) + 1 by omega,
            Nat.choose_succ_succ, add_comm]; congr 2; omega
      exact_mod_cast hhs m
    have hnorm := (summable_norm_sum_mul_antidiagonal_of_summable_norm ih.1 hg_norm).congr
      fun m ↦ by rw [hanti m]
    have hts := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih.1 hg_norm
    rw [ih.2.tsum_eq, (hasSum_geometric_of_norm_lt_one hz).tsum_eq, ← pow_succ] at hts
    have hts' : (1 - z)⁻¹ ^ (s + 1 + 1) = ∑' m : ℕ, ((m + (s + 1)).choose (s + 1) : ℂ) * z ^ m :=
      hts.trans (tsum_congr hanti)
    exact ⟨hnorm, hts' ▸ hnorm.of_norm.hasSum⟩

private lemma hasSum_angleLogCoeff {α β : ℂ} (h1 : ‖1 - α * β‖ < 1) (r : ℕ) :
    HasSum (fun k : ℕ ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹)) *
      ((-β) ^ r * ((k + 1).descFactorial r : ℂ) * (1 - α * β) ^ (k + 1 - r)))
      (angleLogCoeff α β r) := by
  have hβ : β ≠ 0 := right_ne_zero_of_mul fun hz ↦ by
    rw [hz, sub_zero, norm_one] at h1; exact lt_irrefl _ h1
  cases r with
  | zero =>
    have hlog := (Complex.hasSum_taylorSeries_neg_log' h1).neg
    simp only [sub_sub_cancel, neg_neg] at hlog
    refine hlog.congr_fun fun k ↦ ?_
    simp only [pow_zero, Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero,
      div_eq_inv_mul]; push_cast; ring
  | succ s =>
    rw [← hasSum_nat_add_iff' s]
    have hzero : ∑ k ∈ Finset.range s, (-(((k + 1 : ℕ) : ℂ)⁻¹)) *
        ((-β) ^ (s + 1) * ((k + 1).descFactorial (s + 1) : ℂ) *
          (1 - α * β) ^ (k + 1 - (s + 1))) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hk))]; simp
    rw [hzero, sub_zero]
    have hgeom := ((hasSum_choose_mul_pow h1 s).2).mul_left ((-(-β) ^ (s + 1)) * (s.factorial : ℂ))
    have hval : (-(-β) ^ (s + 1)) * (s.factorial : ℂ) * (1 - (1 - α * β))⁻¹ ^ (s + 1) =
        angleLogCoeff α β (s + 1) := by
      simp only [angleLogCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sub_sub_cancel,
        mul_inv, mul_pow]
      rw [neg_pow β (s + 1)]
      have hpow : β ^ (s + 1) * β⁻¹ ^ (s + 1) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hβ, one_pow]
      calc -((-1 : ℂ) ^ (s + 1) * β ^ (s + 1)) * (s.factorial : ℂ) * (α⁻¹ ^ (s + 1) * β⁻¹ ^ (s + 1))
          = (-(-1 : ℂ) ^ (s + 1)) * (s.factorial : ℂ) * α⁻¹ ^ (s + 1) *
              (β ^ (s + 1) * β⁻¹ ^ (s + 1)) := by ring
        _ = (-1 : ℂ) ^ s * (s.factorial : ℂ) * α⁻¹ ^ (s + 1) := by
            rw [hpow, mul_one, pow_succ]; ring
    rw [hval] at hgeom
    refine hgeom.congr_fun fun j ↦ ?_
    have hdesc : ((j + s + 1).descFactorial (s + 1) : ℂ) =
        ((j + s + 1 : ℕ) : ℂ) * ((s.factorial : ℂ) * ((j + s).choose s : ℂ)) := by
      exact_mod_cast (Nat.succ_descFactorial_succ (j + s) s).trans
        (by rw [Nat.descFactorial_eq_factorial_mul_choose])
    rw [hdesc, show j + s + 1 - (s + 1) = j by omega]
    have hne : ((j + s + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]

private lemma oneSubOp_pow_of_tri {Y : ell2 →ₗ.[ℂ] ell2} {v : ℕ → ell2} {α β : ℂ}
    (hY : ∀ n : ℕ, ∃ h : v n ∈ Y.domain, Y ⟨v n, h⟩ = (α * β) • v n + ((n : ℂ) * β) • v (n - 1))
    (m n : ℕ) :
    ∃ h : v n ∈ ((oneSubOp Y).pow m).domain,
      (oneSubOp Y).pow m ⟨v n, h⟩ =
        ∑ r ∈ Finset.range (n + 1),
          ((n.choose r : ℂ) * ((-β) ^ r * (m.descFactorial r : ℂ) *
            (1 - α * β) ^ (m - r))) • v (n - r) := by
  have h1 : ∀ k : ℕ, ∃ h : v k ∈ (oneSubOp Y).domain,
      oneSubOp Y ⟨v k, h⟩ = (1 - α * β) • v k - ((k : ℂ) * β) • v (k - 1) := fun k ↦ by
    obtain ⟨hk, hkeq⟩ := hY k
    refine ⟨by simpa using hk, ?_⟩
    change v k - Y ⟨v k, hk⟩ = _; rw [hkeq, sub_smul, one_smul]; abel
  induction m generalizing n with
  | zero =>
    refine ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top, ?_⟩
    rw [LinearPMap.pow_zero_apply, Finset.sum_eq_single 0]
    · simp
    · intro r _ hr; obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr; simp
    · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim
  | succ m ih =>
    obtain ⟨hstep, hstepeq⟩ := h1 n
    obtain ⟨hm_n, hm_neq⟩ := ih n
    obtain ⟨hm_p, hm_peq⟩ := ih (n - 1)
    have hnext : oneSubOp Y ⟨v n, hstep⟩ ∈ (oneSubOp Y).domainPow m := by
      rw [hstepeq]; exact ((oneSubOp Y).domainPow m).sub_mem
        (((oneSubOp Y).domainPow m).smul_mem _ hm_n) (((oneSubOp Y).domainPow m).smul_mem _ hm_p)
    have hmem : v n ∈ (oneSubOp Y).domainPow (m + 1) := by
      rw [LinearPMap.mem_domainPow_succ]; exact ⟨hstep, hnext⟩
    refine ⟨hmem, ?_⟩
    rw [LinearPMap.pow_succ_apply]
    have harg : (⟨oneSubOp Y ⟨v n, hstep⟩, LinearPMap.apply_mem_domainPow hmem⟩ :
        ((oneSubOp Y).pow m).domain) =
        (1 - α * β) • ⟨v n, hm_n⟩ - ((n : ℂ) * β) • ⟨v (n - 1), hm_p⟩ := Subtype.ext hstepeq
    rw [harg, ((oneSubOp Y).pow m).map_sub, ((oneSubOp Y).pow m).map_smul,
      ((oneSubOp Y).pow m).map_smul, hm_neq, hm_peq, Finset.smul_sum, Finset.smul_sum]
    cases n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul,
        zero_smul, Finset.sum_const_zero, sub_zero, Nat.choose_self, Nat.cast_one, pow_zero,
        Nat.descFactorial_zero, one_mul, Nat.sub_zero, smul_smul, pow_succ']
    | succ k =>
      have hterm1 : ∀ r ∈ Finset.range (k + 2),
          (1 - α * β) • (((k + 1).choose r : ℂ) * ((-β) ^ r * (m.descFactorial r : ℂ) *
            (1 - α * β) ^ (m - r))) • v (k + 1 - r) =
          (((k + 1).choose r : ℂ) * ((-β) ^ r * (m.descFactorial r : ℂ) *
            (1 - α * β) ^ (m + 1 - r))) • v (k + 1 - r) := fun r _ ↦ by
        rw [smul_smul]; congr 1
        by_cases hrm : r ≤ m
        · rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ]; ring
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
      rw [Finset.sum_congr rfl hterm1, Nat.add_sub_cancel, Finset.sum_range_succ',
        Finset.sum_range_succ' (fun r ↦ (((k + 1).choose r : ℂ) * ((-β) ^ r *
          ((m + 1).descFactorial r : ℂ) * (1 - α * β) ^ (m + 1 - r))) • v (k + 1 - r))]
      rw [add_comm (∑ r ∈ Finset.range (k + 1), _), add_comm (∑ r ∈ Finset.range (k + 1), _),
        add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [show m + 1 - (r + 1) = m - r by omega, show k + 1 - (r + 1) = k - r by omega]
      rw [smul_smul, ← sub_smul]; congr 1
      have hch : (((k + 1 : ℕ) : ℂ) * (k.choose r : ℂ)) =
          (((r + 1 : ℕ) : ℂ) * ((k + 1).choose (r + 1) : ℂ)) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq k r).trans (mul_comm _ _)
      have hdesc : ((m + 1).descFactorial (r + 1) : ℂ) =
          (m.descFactorial (r + 1) : ℂ) + ((r + 1 : ℕ) : ℂ) * (m.descFactorial r : ℂ) := by
        have hd : (m + 1).descFactorial (r + 1) =
            m.descFactorial (r + 1) + (r + 1) * m.descFactorial r := by
          rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
          by_cases hrm : r ≤ m
          · zify [hrm]; ring
          · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
        exact_mod_cast hd
      rw [hdesc, pow_succ]
      linear_combination -((-β) ^ r * (m.descFactorial r : ℂ) * (1 - α * β) ^ (m - r) * β) * hch

private lemma opLog_of_tri {Y : ell2 →ₗ.[ℂ] ell2} {v : ℕ → ell2} {α β : ℂ}
    (hY : ∀ n : ℕ, ∃ h : v n ∈ Y.domain, Y ⟨v n, h⟩ = (α * β) • v n + ((n : ℂ) * β) • v (n - 1))
    (h1 : ‖1 - α * β‖ < 1) (n : ℕ) :
    ∃ h : v n ∈ (opLog Y).domain,
      opLog Y ⟨v n, h⟩ =
        ∑ r ∈ Finset.range (n + 1), ((n.choose r : ℂ) * angleLogCoeff α β r) • v (n - r) := by
  have hdom : ∀ k : ℕ, v n ∈ ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Y).pow (k + 1)).domain :=
    fun k ↦ (oneSubOp_pow_of_tri hY (k + 1) n).1
  have htend : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Y).pow (k + 1)) ⟨v n, hdom k⟩) atTop
      (𝓝 (∑ r ∈ Finset.range (n + 1), ((n.choose r : ℂ) * angleLogCoeff α β r) • v (n - r))) := by
    have hswap : ∀ K : ℕ,
        (∑ k ∈ Finset.range K,
          ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Y).pow (k + 1)) ⟨v n, hdom k⟩) =
        ∑ r ∈ Finset.range (n + 1),
          ((n.choose r : ℂ) * ∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) *
            ((-β) ^ r * ((k + 1).descFactorial r : ℂ) * (1 - α * β) ^ (k + 1 - r))) •
            v (n - r) := fun K ↦ by
      have hterm : ∀ k ∈ Finset.range K,
          ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Y).pow (k + 1)) ⟨v n, hdom k⟩ =
          ∑ r ∈ Finset.range (n + 1),
            ((n.choose r : ℂ) * ((-(((k + 1 : ℕ) : ℂ)⁻¹)) *
              ((-β) ^ r * ((k + 1).descFactorial r : ℂ) * (1 - α * β) ^ (k + 1 - r)))) •
              v (n - r) := fun k _ ↦ by
        change (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Y).pow (k + 1) ⟨v n, hdom k⟩ = _
        rw [(oneSubOp_pow_of_tri hY (k + 1) n).2, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul]; congr 1; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_smul, ← Finset.mul_sum]
    simp_rw [hswap]
    exact tendsto_finset_sum_ell2 _ _ _ fun r _ ↦
      ((hasSum_angleLogCoeff h1 r).tendsto_sum_nat.const_mul (n.choose r : ℂ)).smul_const _
  exact ⟨⟨hdom, _, htend⟩, opSeries_apply_eq hdom htend⟩

private lemma opComm_numberOp_opLog_of_tri {Y : ell2 →ₗ.[ℂ] ell2} {v : ℕ → ell2} {α β c₀ : ℂ}
    (hY : ∀ n : ℕ, ∃ h : v n ∈ Y.domain, Y ⟨v n, h⟩ = (α * β) • v n + ((n : ℂ) * β) • v (n - 1))
    (hN : ∀ n : ℕ, ∃ h : v n ∈ numberOp.domain,
      numberOp ⟨v n, h⟩ = (2 * (n : ℂ) + c₀) • v n + (2 * α) • v (n + 1))
    (h1 : ‖1 - α * β‖ < 1) (n : ℕ) :
    ∃ h : v n ∈ (opComm numberOp ((Complex.I / 2) • opLog Y)).domain,
      opComm numberOp ((Complex.I / 2) • opLog Y) ⟨v n, h⟩ = (-Complex.I) • v n := by
  have hα : α ≠ 0 := left_ne_zero_of_mul fun hz ↦ by
    rw [hz, sub_zero, norm_one] at h1; exact lt_irrefl _ h1
  set S : ell2 →ₗ.[ℂ] ell2 := (Complex.I / 2) • opLog Y
  obtain ⟨hln, hlneq⟩ := opLog_of_tri hY h1 n
  obtain ⟨hln1, hln1eq⟩ := opLog_of_tri hY h1 (n + 1)
  obtain ⟨hNn, hNneq⟩ := hN n
  have hlnS : v n ∈ S.domain := hln
  have hNlog : S ⟨v n, hlnS⟩ ∈ numberOp.domain := by
    change (Complex.I / 2) • opLog Y ⟨v n, hln⟩ ∈ numberOp.domain
    rw [hlneq]; exact numberOp.domain.smul_mem _ <|
      Submodule.sum_mem _ fun r _ ↦ numberOp.domain.smul_mem _ (hN (n - r)).1
  have hlogN : numberOp ⟨v n, hNn⟩ ∈ S.domain := by
    change numberOp ⟨v n, hNn⟩ ∈ (opLog Y).domain
    rw [hNneq]; exact (opLog Y).domain.add_mem ((opLog Y).domain.smul_mem _ hln)
      ((opLog Y).domain.smul_mem _ hln1)
  refine ⟨mem_opComm_domain_iff.mpr ⟨⟨hlnS, hNlog⟩, ⟨hNn, hlogN⟩⟩, ?_⟩
  rw [opComm_apply hlnS hNlog hNn hlogN]
  have harg1 : (⟨S ⟨v n, hlnS⟩, hNlog⟩ : numberOp.domain) = (Complex.I / 2) •
      ∑ r ∈ Finset.range (n + 1), ((n.choose r : ℂ) * angleLogCoeff α β r) •
        ⟨v (n - r), (hN (n - r)).1⟩ := by
    apply Subtype.ext; change (Complex.I / 2) • opLog Y ⟨v n, hln⟩ = _; rw [hlneq]; simp
  have harg2 : (⟨numberOp ⟨v n, hNn⟩, hlogN⟩ : S.domain) =
      (2 * (n : ℂ) + c₀) • ⟨v n, hlnS⟩ + (2 * α) • ⟨v (n + 1), hln1⟩ := Subtype.ext hNneq
  have hT1 : numberOp ⟨S ⟨v n, hlnS⟩, hNlog⟩ = (Complex.I / 2) • ∑ r ∈ Finset.range (n + 1),
      ((n.choose r : ℂ) * angleLogCoeff α β r) •
        ((2 * ((n - r : ℕ) : ℂ) + c₀) • v (n - r) + (2 * α) • v (n - r + 1)) := by
    rw [harg1, numberOp.map_smul]
    change (Complex.I / 2) • numberOp.toFun (∑ r ∈ Finset.range (n + 1),
      ((n.choose r : ℂ) * angleLogCoeff α β r) • ⟨v (n - r), (hN (n - r)).1⟩) = _
    rw [map_sum]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by
      change numberOp (((n.choose r : ℂ) * angleLogCoeff α β r) • ⟨v (n - r), (hN (n - r)).1⟩) = _
      rw [numberOp.map_smul, (hN (n - r)).2]
  have hT2 : S ⟨numberOp ⟨v n, hNn⟩, hlogN⟩ = (Complex.I / 2) • ((2 * (n : ℂ) + c₀) •
      ∑ r ∈ Finset.range (n + 1), ((n.choose r : ℂ) * angleLogCoeff α β r) • v (n - r) +
      (2 * α) • ∑ r ∈ Finset.range (n + 2),
        (((n + 1).choose r : ℂ) * angleLogCoeff α β r) • v (n + 1 - r)) := by
    rw [harg2, S.map_add, S.map_smul, S.map_smul]
    change (2 * (n : ℂ) + c₀) • ((Complex.I / 2) • opLog Y ⟨v n, hln⟩) +
      (2 * α) • ((Complex.I / 2) • opLog Y ⟨v (n + 1), hln1⟩) = _
    rw [hlneq, hln1eq, smul_add, smul_comm (Complex.I / 2), smul_comm (Complex.I / 2)]
  rw [hT1, hT2, ← smul_sub]
  have hdiff : (∑ r ∈ Finset.range (n + 1), ((n.choose r : ℂ) * angleLogCoeff α β r) •
        ((2 * ((n - r : ℕ) : ℂ) + c₀) • v (n - r) + (2 * α) • v (n - r + 1))) -
      ((2 * (n : ℂ) + c₀) • ∑ r ∈ Finset.range (n + 1),
          ((n.choose r : ℂ) * angleLogCoeff α β r) • v (n - r) +
        (2 * α) • ∑ r ∈ Finset.range (n + 2),
          (((n + 1).choose r : ℂ) * angleLogCoeff α β r) • v (n + 1 - r)) = (-2 : ℂ) • v n := by
    simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    have hsp1 : (∑ r ∈ Finset.range (n + 1),
          ((n.choose r : ℂ) * angleLogCoeff α β r * (2 * α)) • v (n - r + 1)) =
        (2 * α * angleLogCoeff α β 0) • v (n + 1) +
        ∑ s ∈ Finset.range (n + 1),
          ((n.choose (s + 1) : ℂ) * angleLogCoeff α β (s + 1) * (2 * α)) • v (n - s) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ (fun s ↦
        ((n.choose (s + 1) : ℂ) * angleLogCoeff α β (s + 1) * (2 * α)) • v (n - s)),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.cast_zero,
        zero_mul, zero_smul, add_zero]
      rw [add_comm]
      congr 1
      · congr 1; ring
      · exact Finset.sum_congr rfl fun s hs ↦ by
          rw [show n - (s + 1) + 1 = n - s by have := Finset.mem_range.mp hs; omega]
    have hsp2 : (∑ r ∈ Finset.range (n + 2),
          (2 * α * (((n + 1).choose r : ℂ) * angleLogCoeff α β r)) • v (n + 1 - r)) =
        (2 * α * angleLogCoeff α β 0) • v (n + 1) +
        ∑ s ∈ Finset.range (n + 1),
          (((n + 1).choose (s + 1) : ℂ) * angleLogCoeff α β (s + 1) * (2 * α)) • v (n - s) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        show ∀ s, n + 1 - (s + 1) = n - s from fun _ ↦ by omega]
      rw [add_comm]
      congr 1; exact Finset.sum_congr rfl fun s _ ↦ by congr 1; ring
    rw [hsp1, hsp2, show ∀ a b c d e : ell2, a + (e + b) - (c + (e + d)) = (a - c) + (b - d) by
      intros; abel, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hcomb : ∀ s ∈ Finset.range (n + 1),
        (((n.choose s : ℂ) * angleLogCoeff α β s * (2 * ((n - s : ℕ) : ℂ) + c₀)) • v (n - s) -
          ((2 * (n : ℂ) + c₀) * ((n.choose s : ℂ) * angleLogCoeff α β s)) • v (n - s)) +
        (((n.choose (s + 1) : ℂ) * angleLogCoeff α β (s + 1) * (2 * α)) • v (n - s) -
          (((n + 1).choose (s + 1) : ℂ) * angleLogCoeff α β (s + 1) * (2 * α)) • v (n - s)) =
        (-2 * (n.choose s : ℂ) *
          ((s : ℂ) * angleLogCoeff α β s + α * angleLogCoeff α β (s + 1))) • v (n - s) :=
      fun s hs ↦ by
        rw [← sub_smul, ← sub_smul, ← add_smul]; congr 1
        have hcast : ((n - s : ℕ) : ℂ) = (n : ℂ) - (s : ℂ) :=
          Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
        have hpas : ((n + 1).choose (s + 1) : ℂ) = (n.choose s : ℂ) + (n.choose (s + 1) : ℂ) := by
          exact_mod_cast Nat.choose_succ_succ n s
        rw [hcast, hpas]; ring
    rw [Finset.sum_congr rfl hcomb, Finset.sum_eq_single 0]
    · simp [angleLogCoeff, mul_inv_cancel₀ hα]
    · intro s _ hs0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
      have hcancel : ((m + 1 : ℕ) : ℂ) * angleLogCoeff α β (m + 1) +
          α * angleLogCoeff α β (m + 2) = 0 := by
        simp only [angleLogCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ,
          pow_succ]
        have hα1 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
        calc _ = ((m + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ m * (m.factorial : ℂ) * (α⁻¹ ^ m * α⁻¹) *
              (1 - α * α⁻¹) := by ring
          _ = 0 := by rw [hα1, sub_self, mul_zero]
      rw [Nat.succ_eq_add_one, hcancel, mul_zero, zero_smul]
    · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim
  rw [hdiff, smul_smul]; congr 1; ring

/-- **Lemma 4.13 (`\label{log_gf}`)**: For all `n ∈ ℕ` and `α ∈ D_{f, β}`,
`(f_N (L*)²)^n ξ_{α, f} ∈ D(log(g_{N+2} L²))` and
`log(g_{N+2} L²) (f_N (L*)²)^n ξ_{α, f} = ((f_N (L*)² + d/dα)^n (log(α β))) ξ_{α, f}`. -/
theorem lemma_4_12_log {f g : ℕ → ℂ} {β : ℂ} (hfg : SatisfiesAngleComm f g β)
    (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    {α : ℂ} (hα : α ∈ angleDomain Mf β) (n : ℕ) :
    let X : ℕ → ell2 := fun k ↦ (fR2Op f).pow k
      ⟨genSuperCoherent f hf0 hMf α hα.2,
        (genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα.2 k).1⟩
    ∃ h : X n ∈ (opLog (gL2Op g)).domain,
      opLog (gL2Op g) ⟨X n, h⟩ =
        ∑ r ∈ Finset.range (n + 1), ((n.choose r : ℂ) * angleLogCoeff α β r) • X (n - r) :=
  opLog_of_tri (gL2Op_fR2Op_pow_genSuperCoherent hfg hf0 hMf hα.2) hα.1 n

/-- The even CCR-domain `K_0 = span {(f_N (L*)²)^n ξ_{α, f} | n ∈ ℕ, α ∈ D_{f, β}}`. -/
@[expose]
def angleK0Span {f : ℕ → ℂ} (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    (β : ℂ) : Submodule ℂ ell2 :=
  Submodule.span ℂ {v : ell2 | ∃ (n : ℕ) (α : ℂ) (hα : α ∈ angleDomain Mf β),
    v = (fR2Op f).pow n ⟨genSuperCoherent f hf0 hMf α hα.2,
      (genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα.2 n).1⟩}

/-- **Theorem 4.14 (`\label{T1}`)**: Under `\label{fg}` and `D_{f, β}.Nonempty`,
`[N, (i/2) log(g_{N+2} L²)] = -i 1` on the CCR-domain `K_0`. -/
theorem theorem_4_13 {f g : ℕ → ℂ} {β : ℂ} (hfg : SatisfiesAngleComm f g β)
    (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    (hne : (angleDomain Mf β).Nonempty) :
    IsCCRDomain numberOp ((Complex.I / 2) • opLog (gL2Op g)) (angleK0Span hf0 hMf β) := by
  obtain ⟨α₀, hα₀⟩ := hne
  have hne_bot : angleK0Span hf0 hMf β ≠ ⊥ := fun hbot ↦ by
    have hmem : genSuperCoherent f hf0 hMf α₀ hα₀.2 ∈ angleK0Span hf0 hMf β :=
      Submodule.subset_span ⟨0, α₀, hα₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrArg (fun v : ell2 ↦ v 0) hmem
    have hev := genSuperCoherent_apply_even hf0 hMf α₀ hα₀.2 0
    simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Finset.range_zero,
      Finset.prod_empty, mul_one] at hev
    rw [hev] at h0; exact one_ne_zero h0
  obtain ⟨hdom, _, hEq⟩ := linearPMap_eq_on_span
    (A := opComm numberOp ((Complex.I / 2) • opLog (gL2Op g)))
    (B := (-Complex.I) • (LinearMap.id : ell2 →ₗ[ℂ] ell2).toPMap ⊤)
    (G := {v : ell2 | ∃ (n : ℕ) (α : ℂ) (hα : α ∈ angleDomain Mf β),
      v = (fR2Op f).pow n ⟨genSuperCoherent f hf0 hMf α hα.2,
        (genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα.2 n).1⟩})
    (by
      rintro _ ⟨n, α, hα, rfl⟩
      obtain ⟨hc, hceq⟩ := opComm_numberOp_opLog_of_tri (c₀ := 0)
        (gL2Op_fR2Op_pow_genSuperCoherent hfg hf0 hMf hα.2)
        (fun m ↦ by simpa using numberOp_fR2Op_pow_genSuperCoherent hf0 hMf hα.2 m) hα.1 n
      exact ⟨hc, Submodule.mem_top, hceq⟩)
  exact ⟨hne_bot, hdom, fun ψ ↦ hEq ψ⟩

/-! ### 2. Theorem 4.15 (`\label{T2}`) — Odd Sector -/

/-- The single-step raising operator `h'_N L*` of Theorem 4.15. -/
@[expose]
def hR1Op (h' : ℕ → ℂ) : ell2 →ₗ.[ℂ] ell2 :=
  opComp (diagOp h') (rightShift.toLinearMap.toPMap ⊤)

private lemma hR1Op_apply_zero {h' : ℕ → ℂ} (φ : (hR1Op h').domain) :
    hR1Op h' φ 0 = 0 := by
  change h' 0 * rightShift φ.1 0 = 0; simp

private lemma hR1Op_apply_succ {h' : ℕ → ℂ} (φ : (hR1Op h').domain) (m : ℕ) :
    hR1Op h' φ (m + 1) = h' (m + 1) * φ.1 m := by
  change h' (m + 1) * rightShift φ.1 (m + 1) = _; rw [rightShift_apply_succ]

/-- The conjugated diagonal sequence `n ↦ (h'(n - 1))⁻¹ g'(n + 1) h'(n + 1)` of Theorem 4.15. -/
@[expose]
def angleConjG (h' g' : ℕ → ℂ) (n : ℕ) : ℂ :=
  (h' (n - 1))⁻¹ * g' (n + 1) * h' (n + 1)

/-- The odd-sector parameter domain `D_{f', h', β'}` (eq. (4.20)). -/
@[expose]
def angleDomainOdd {f' : ℕ → ℂ} (hf'0 : ∀ n ≥ 1, f' (2 * n) ≠ 0) {Mf' : ℝ≥0∞}
    (hMf' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f' (2 * n)‖)) atTop (𝓝 Mf'))
    (h' g' : ℕ → ℂ) (β' : ℂ) : Set ℂ :=
  {α : ℂ | ∃ hα : α ∈ angleDomain Mf' β', ∀ n : ℕ,
    (fR2Op f').pow n ⟨genSuperCoherent f' hf'0 hMf' α hα.2,
      (genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα.2 n).1⟩ ∈
      (diagOp (fun m ↦ g' (m + 3) * h' (m + 3))).domain}

/-- Every odd-sector generator `(f'_N (L*)²)^n ξ_{α, f'}` lies in `D(h'_N L*)`. -/
theorem mem_hR1Op_domain_of_angleDomainOdd {f' g' h' : ℕ → ℂ} {β' : ℂ}
    (hh_ne : ∀ n : ℕ, h' (n + 1) ≠ 0)
    (hfg : SatisfiesAngleComm f' (angleConjG h' g') β') (hf'0 : ∀ n ≥ 1, f' (2 * n) ≠ 0)
    {Mf' : ℝ≥0∞}
    (hMf' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f' (2 * n)‖)) atTop (𝓝 Mf'))
    {α : ℂ} (hα : α ∈ angleDomainOdd hf'0 hMf' h' g' β') (n : ℕ) :
    (fR2Op f').pow n ⟨genSuperCoherent f' hf'0 hMf' α hα.1.2,
      (genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα.1.2 n).1⟩ ∈ (hR1Op h').domain := by
  obtain ⟨hα0, hdomgh⟩ := hα
  have hαβ : α * β' ≠ 0 := fun hz ↦ by
    have h1 := hα0.1; rw [hz, sub_zero, norm_one] at h1; exact lt_irrefl _ h1
  have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr (left_ne_zero_of_mul hαβ)
  have hβne : β' ≠ 0 := right_ne_zero_of_mul hαβ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    ((tendsto_order.mp hMf').1 (ENNReal.ofReal ‖α‖) hα0.2).mono fun m hm ↦ by
      by_contra hle; exact (not_le_of_gt hm) (ENNReal.ofReal_le_ofReal (le_of_not_gt hle))
  obtain ⟨_, hodd, _⟩ := genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα0.2 n
  set Xn := (fR2Op f').pow n ⟨genSuperCoherent f' hf'0 hMf' α hα0.2,
    (genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα0.2 n).1⟩
  have hgh : Summable fun m : ℕ ↦ ‖g' (m + 3) * h' (m + 3)‖ ^ 2 * ‖Xn m‖ ^ 2 := by
    have h := hdomgh n
    rwa [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable] at h
  rw [hR1Op, opComp_domain, mem_opCompDomain_iff]
  refine ⟨Submodule.mem_top, ?_⟩
  rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable,
    ← summable_nat_add_iff 1]
  have hmul : ∀ k : ℕ, h' (2 * k + 1) =
      (f' (2 * k + 2) / (((k + 1 : ℕ) : ℂ) * β')) * (g' (2 * k + 3) * h' (2 * k + 3)) := fun k ↦ by
    have hr := satisfiesAngleComm_mul_eq hfg k
    simp only [angleConjG, show 2 * k + 2 - 1 = 2 * k + 1 by omega,
      show 2 * k + 2 + 1 = 2 * k + 3 by omega] at hr
    have hhk : h' (2 * k + 1) ≠ 0 := hh_ne (2 * k)
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hhk, hk1, hβne] at hr ⊢; linear_combination hr.symm
  have htail : Summable fun m : ℕ ↦ ‖h' (m + 2 * N₀ + 1)‖ ^ 2 * ‖Xn (m + 2 * N₀)‖ ^ 2 := by
    refine (((summable_nat_add_iff (f := fun m : ℕ ↦ ‖g' (m + 3) * h' (m + 3)‖ ^ 2 * ‖Xn m‖ ^ 2)
      (2 * N₀)).mpr hgh).mul_left ((‖α‖⁻¹ * ‖β'‖⁻¹) ^ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    rcases Nat.even_or_odd (m + 2 * N₀) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : m + 2 * N₀ = 2 * k := by omega
      rw [hk2, hmul k, norm_mul, norm_div, norm_mul, Complex.norm_natCast]
      have h1 : ‖α‖ * ‖f' (2 * (k + 1))‖ < ((k + 1 : ℕ) : ℝ) :=
        (lt_div_iff₀ (norm_pos_iff.mpr (hf'0 (k + 1) (by omega)))).mp (hN₀ (k + 1) (by omega))
      have hβpos : 0 < ‖β'‖ := norm_pos_iff.mpr hβne
      have hbd : ‖f' (2 * k + 2)‖ / (((k + 1 : ℕ) : ℝ) * ‖β'‖) ≤ ‖α‖⁻¹ * ‖β'‖⁻¹ := by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega, div_le_iff₀ (mul_pos (by positivity) hβpos)]
        calc ‖f' (2 * (k + 1))‖ ≤ ((k + 1 : ℕ) : ℝ) / ‖α‖ := by rw [le_div_iff₀ hαpos]; linarith
          _ = ‖α‖⁻¹ * ‖β'‖⁻¹ * (((k + 1 : ℕ) : ℝ) * ‖β'‖) := by field_simp [hαpos.ne', hβpos.ne']
      have hsq : (‖f' (2 * k + 2)‖ / (((k + 1 : ℕ) : ℝ) * ‖β'‖)) ^ 2 ≤ (‖α‖⁻¹ * ‖β'‖⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbd 2
      rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_right hsq (by positivity)
    · rw [hk, hodd k]; simp only [norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  have hsh : Summable fun m : ℕ ↦ ‖h' (m + 1)‖ ^ 2 * ‖Xn m‖ ^ 2 :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ ‖h' (m + 1)‖ ^ 2 * ‖Xn m‖ ^ 2) (2 * N₀)).mp htail
  exact hsh.congr fun m ↦ by
    change ‖h' (m + 1)‖ ^ 2 * ‖Xn m‖ ^ 2 = ‖h' (m + 1)‖ ^ 2 * ‖rightShift Xn (m + 1)‖ ^ 2
    rw [rightShift_apply_succ]

private lemma odd_sector_actions {f' g' h' : ℕ → ℂ} {β' : ℂ}
    (hh_ne : ∀ n : ℕ, h' (n + 1) ≠ 0)
    (hfg : SatisfiesAngleComm f' (angleConjG h' g') β') (hf'0 : ∀ n ≥ 1, f' (2 * n) ≠ 0)
    {Mf' : ℝ≥0∞}
    (hMf' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f' (2 * n)‖)) atTop (𝓝 Mf'))
    {α : ℂ} (hα : α ∈ angleDomainOdd hf'0 hMf' h' g' β') :
    let v : ℕ → ell2 := fun n ↦ hR1Op h'
      ⟨(fR2Op f').pow n ⟨genSuperCoherent f' hf'0 hMf' α hα.1.2,
        (genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα.1.2 n).1⟩,
        mem_hR1Op_domain_of_angleDomainOdd hh_ne hfg hf'0 hMf' hα n⟩
    (∀ n, ∃ h : v n ∈ (gL2Op g').domain,
      gL2Op g' ⟨v n, h⟩ = (α * β') • v n + ((n : ℂ) * β') • v (n - 1)) ∧
    (∀ n, ∃ h : v n ∈ numberOp.domain,
      numberOp ⟨v n, h⟩ = (2 * (n : ℂ) + 1) • v n + (2 * α) • v (n + 1)) := by
  intro v
  let X : ℕ → ell2 := fun n ↦ (fR2Op f').pow n ⟨genSuperCoherent f' hf'0 hMf' α hα.1.2,
    (genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα.1.2 n).1⟩
  have hv_succ : ∀ n m, v n (m + 1) = h' (m + 1) * X n m := fun n m ↦ hR1Op_apply_succ _ m
  have hv_even : ∀ n k, v n (2 * k) = 0 := fun n k ↦ by
    cases k with
    | zero => exact hR1Op_apply_zero _
    | succ m =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, hv_succ,
        (genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα.1.2 n).2.1 m, mul_zero]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨_, hYceq⟩ := gL2Op_fR2Op_pow_genSuperCoherent hfg hf'0 hMf' hα.1.2 n
    set rhs : ell2 := (α * β') • v n + ((n : ℂ) * β') • v (n - 1)
    have hcoord : ∀ j : ℕ, g' (j + 2) * v n (j + 2) = rhs j := fun j ↦ by
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k = 2 * k by omega, show 2 * k + 2 = 2 * (k + 1) by omega, hv_even]
        change g' _ * 0 = (α * β') * v n (2 * k) + ((n : ℂ) * β') * v (n - 1) (2 * k)
        rw [hv_even, hv_even]; ring
      · rw [show 2 * k + 1 + 2 = (2 * k + 2) + 1 by omega, hv_succ]
        change g' (2 * k + 3) * (h' (2 * k + 3) * X n (2 * k + 2)) =
          (α * β') * v n (2 * k + 1) + ((n : ℂ) * β') * v (n - 1) (2 * k + 1)
        rw [hv_succ, hv_succ]
        have hstep := congrArg (fun w : ell2 ↦ w (2 * k)) hYceq
        rw [gL2Op_apply] at hstep
        change angleConjG h' g' (2 * k + 2) * X n (2 * k + 2) =
          (α * β') * X n (2 * k) + ((n : ℂ) * β') * X (n - 1) (2 * k) at hstep
        simp only [angleConjG, show 2 * k + 2 - 1 = 2 * k + 1 by omega,
          show 2 * k + 2 + 1 = 2 * k + 3 by omega] at hstep
        have hhk : h' (2 * k + 1) ≠ 0 := hh_ne (2 * k)
        calc g' (2 * k + 3) * (h' (2 * k + 3) * X n (2 * k + 2))
            = h' (2 * k + 1) * ((h' (2 * k + 1))⁻¹ * g' (2 * k + 3) * h' (2 * k + 3) *
                X n (2 * k + 2)) := by field_simp [hhk]
          _ = _ := by rw [hstep]; ring
    exact ⟨mem_gL2Op_domain_iff.mpr <| (ell2_summable_norm_sq rhs).congr fun j ↦ by
      rw [← hcoord j, norm_mul, mul_pow], by ext j; rw [gL2Op_apply]; exact hcoord j⟩
  · obtain ⟨_, hNneq⟩ := numberOp_fR2Op_pow_genSuperCoherent hf'0 hMf' hα.1.2 n
    set rhs : ell2 := (2 * (n : ℂ) + 1) • v n + (2 * α) • v (n + 1)
    have hcoord : ∀ j : ℕ, (j : ℂ) * v n j = rhs j := fun j ↦ by
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k = 2 * k by omega, hv_even]
        change _ * 0 = (2 * (n : ℂ) + 1) * v n (2 * k) + (2 * α) * v (n + 1) (2 * k)
        rw [hv_even, hv_even]; ring
      · change ((2 * k + 1 : ℕ) : ℂ) * v n (2 * k + 1) =
          (2 * (n : ℂ) + 1) * v n (2 * k + 1) + (2 * α) * v (n + 1) (2 * k + 1)
        rw [hv_succ, hv_succ]
        have hstep := congrArg (fun w : ell2 ↦ w (2 * k)) hNneq
        change ((2 * k : ℕ) : ℂ) * X n (2 * k) =
          (2 * (n : ℂ)) * X n (2 * k) + (2 * α) * X (n + 1) (2 * k) at hstep
        push_cast at hstep ⊢; linear_combination h' (2 * k + 1) * hstep
    exact ⟨mem_numberOp_domain_iff.mpr <| (ell2_summable_norm_sq rhs).congr fun j ↦ by
      rw [← hcoord j, norm_mul, Complex.norm_natCast, mul_pow], by ext j; exact hcoord j⟩

/-- The odd CCR-domain
`K_1 = span {h'_N L* (f'_N (L*)²)^n ξ_{α, f'} | n ∈ ℕ, α ∈ D_{f', h', β'}}`. -/
@[expose]
def angleK1Span {f' g' h' : ℕ → ℂ} {β' : ℂ} (hh_ne : ∀ n : ℕ, h' (n + 1) ≠ 0)
    (hfg : SatisfiesAngleComm f' (angleConjG h' g') β') (hf'0 : ∀ n ≥ 1, f' (2 * n) ≠ 0)
    {Mf' : ℝ≥0∞}
    (hMf' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f' (2 * n)‖)) atTop (𝓝 Mf')) :
    Submodule ℂ ell2 :=
  Submodule.span ℂ {v : ell2 | ∃ (n : ℕ) (α : ℂ) (hα : α ∈ angleDomainOdd hf'0 hMf' h' g' β'),
    v = hR1Op h' ⟨(fR2Op f').pow n ⟨genSuperCoherent f' hf'0 hMf' α hα.1.2,
      (genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα.1.2 n).1⟩,
      mem_hR1Op_domain_of_angleDomainOdd hh_ne hfg hf'0 hMf' hα n⟩}

/-- **Theorem 4.15 (`\label{T2}`, eq. `\label{ab}`)**:
`h'_N L* ξ_{α, f'}` is an eigenvector of `g'_{N+2} L²` with eigenvalue `α β'`.
(Strictly generalizes the stated hypothesis in the paper by requiring only nonvanishing
`∀ n, h' (n + 1) ≠ 0` without needing boundedness of `(h'_{N+1})⁻¹`.) -/
theorem theorem_4_14_eigenvec {f' g' h' : ℕ → ℂ} {β' : ℂ}
    (hh_ne : ∀ n : ℕ, h' (n + 1) ≠ 0)
    (hfg : SatisfiesAngleComm f' (angleConjG h' g') β') (hf'0 : ∀ n ≥ 1, f' (2 * n) ≠ 0)
    {Mf' : ℝ≥0∞}
    (hMf' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f' (2 * n)‖)) atTop (𝓝 Mf'))
    {α : ℂ} (hα : α ∈ angleDomainOdd hf'0 hMf' h' g' β') :
    let hξ : genSuperCoherent f' hf'0 hMf' α hα.1.2 ∈ (hR1Op h').domain :=
      mem_hR1Op_domain_of_angleDomainOdd hh_ne hfg hf'0 hMf' hα 0
    ∃ hY : hR1Op h' ⟨genSuperCoherent f' hf'0 hMf' α hα.1.2, hξ⟩ ∈ (gL2Op g').domain,
      gL2Op g' ⟨hR1Op h' ⟨genSuperCoherent f' hf'0 hMf' α hα.1.2, hξ⟩, hY⟩ =
        (α * β') • hR1Op h' ⟨genSuperCoherent f' hf'0 hMf' α hα.1.2, hξ⟩ := by
  obtain ⟨hY, hYeq⟩ := (odd_sector_actions hh_ne hfg hf'0 hMf' hα).1 0
  refine ⟨hY, ?_⟩
  change gL2Op g' ⟨hR1Op h' ⟨(fR2Op f').pow 0
    ⟨genSuperCoherent f' hf'0 hMf' α hα.1.2, _⟩, _⟩, hY⟩ = _
  rw [hYeq]; simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero]; rfl

/-- **Theorem 4.15 (`\label{T2}`, eq. `\label{maru2}`)**:
When `D_{f', h', β'}.Nonempty`, `[N, (i/2) log(g'_{N+2} L²)] = -i 1` on `K_1`.
(Strictly generalizes the stated hypothesis in the paper by requiring only nonvanishing
`∀ n, h' (n + 1) ≠ 0` without needing boundedness of `(h'_{N+1})⁻¹`.) -/
theorem theorem_4_14_ccr {f' g' h' : ℕ → ℂ} {β' : ℂ}
    (hh_ne : ∀ n : ℕ, h' (n + 1) ≠ 0)
    (hfg : SatisfiesAngleComm f' (angleConjG h' g') β') (hf'0 : ∀ n ≥ 1, f' (2 * n) ≠ 0)
    {Mf' : ℝ≥0∞}
    (hMf' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f' (2 * n)‖)) atTop (𝓝 Mf'))
    (hne : (angleDomainOdd hf'0 hMf' h' g' β').Nonempty) :
    IsCCRDomain numberOp ((Complex.I / 2) • opLog (gL2Op g'))
      (angleK1Span hh_ne hfg hf'0 hMf') := by
  obtain ⟨α₀, hα₀⟩ := hne
  have hne_bot : angleK1Span hh_ne hfg hf'0 hMf' ≠ ⊥ := fun hbot ↦ by
    have hmem : hR1Op h' ⟨genSuperCoherent f' hf'0 hMf' α₀ hα₀.1.2,
        mem_hR1Op_domain_of_angleDomainOdd hh_ne hfg hf'0 hMf' hα₀ 0⟩ ∈
        angleK1Span hh_ne hfg hf'0 hMf' := Submodule.subset_span ⟨0, α₀, hα₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun v : ell2 ↦ v 1) hmem
    rw [hR1Op_apply_succ, lp.coeFn_zero, Pi.zero_apply] at h1
    have h0 := genSuperCoherent_apply_even hf'0 hMf' α₀ hα₀.1.2 0
    simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Finset.range_zero,
      Finset.prod_empty, mul_one] at h0
    rw [h0, mul_one] at h1; exact hh_ne 0 h1
  obtain ⟨hdom, _, hEq⟩ := linearPMap_eq_on_span
    (A := opComm numberOp ((Complex.I / 2) • opLog (gL2Op g')))
    (B := (-Complex.I) • (LinearMap.id : ell2 →ₗ[ℂ] ell2).toPMap ⊤)
    (G := {v : ell2 | ∃ (n : ℕ) (α : ℂ) (hα : α ∈ angleDomainOdd hf'0 hMf' h' g' β'),
      v = hR1Op h' ⟨(fR2Op f').pow n ⟨genSuperCoherent f' hf'0 hMf' α hα.1.2,
        (genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα.1.2 n).1⟩,
        mem_hR1Op_domain_of_angleDomainOdd hh_ne hfg hf'0 hMf' hα n⟩})
    (by
      rintro _ ⟨n, α, hα, rfl⟩
      have hact := odd_sector_actions hh_ne hfg hf'0 hMf' hα
      obtain ⟨hc, hceq⟩ := opComm_numberOp_opLog_of_tri hact.1 hact.2 hα.1.1 n
      exact ⟨hc, Submodule.mem_top, hceq⟩)
  exact ⟨hne_bot, hdom, fun ψ ↦ hEq ψ⟩

/-! ### 3. Theorem 4.16 — Ultra-Weak Time Operator and Density of `K_0 ⊔ K_1` -/

private lemma angleK0Span_le_ell2Even {f : ℕ → ℂ} (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf)) (β : ℂ) :
    angleK0Span hf0 hMf β ≤ ell2Even :=
  Submodule.span_le.mpr fun _ ⟨n, _, hα, hv⟩ ↦
    hv ▸ (genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα.2 n).2.1

private lemma angleK1Span_le_ell2Odd {f' g' h' : ℕ → ℂ} {β' : ℂ} (hh_ne : ∀ n : ℕ, h' (n + 1) ≠ 0)
    (hfg : SatisfiesAngleComm f' (angleConjG h' g') β') (hf'0 : ∀ n ≥ 1, f' (2 * n) ≠ 0)
    {Mf' : ℝ≥0∞}
    (hMf' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f' (2 * n)‖)) atTop (𝓝 Mf')) :
    angleK1Span hh_ne hfg hf'0 hMf' ≤ ell2Odd :=
  Submodule.span_le.mpr fun _ ⟨n, _, hα, hv⟩ k ↦ by
    rw [hv]; cases k with
    | zero => exact hR1Op_apply_zero _
    | succ m =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, hR1Op_apply_succ,
        (genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα.1.2 n).2.1 m, mul_zero]

private lemma projEven_mem_K0 {K0 K1 : Submodule ℂ ell2} (h0 : K0 ≤ ell2Even) (h1 : K1 ≤ ell2Odd)
    {φ : ell2} (hφ : φ ∈ K0 ⊔ K1) : projEven φ ∈ K0 ∧ φ - projEven φ ∈ K1 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hφ
  have hpe : projEven (u + v) = u := by
    ext n; rw [projEven_apply, lp.coeFn_add, Pi.add_apply]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega]; simp [h1 hv k]
    · simp [Nat.not_even_iff_odd.mpr ⟨k, rfl⟩, h0 hu k]
  rw [hpe, add_sub_cancel_left]; exact ⟨hu, hv⟩

/-- The direct-sum sesquilinear form `T_{g, g'} = T_{0g} ⊕ T_{1g'}` on `(K_0 ⊔ K_1) × (K_0 ⊔ K_1)`
of Theorem 4.16 (eq. `\label{uwto}`). -/
def angleUltraWeakForm {f g f' g' h' : ℕ → ℂ} {β β' : ℂ}
    (hfg : SatisfiesAngleComm f g β) (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    (hh_ne : ∀ n : ℕ, h' (n + 1) ≠ 0)
    (hfg' : SatisfiesAngleComm f' (angleConjG h' g') β') (hf'0 : ∀ n ≥ 1, f' (2 * n) ≠ 0)
    {Mf' : ℝ≥0∞}
    (hMf' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f' (2 * n)‖)) atTop (𝓝 Mf'))
    (hne0 : (angleDomain Mf β).Nonempty) (hne1 : (angleDomainOdd hf'0 hMf' h' g' β').Nonempty) :
    (angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf' : Submodule ℂ ell2) →ₗ⋆[ℂ]
      (angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf' : Submodule ℂ ell2) →ₗ[ℂ] ℂ :=
  let K0 := angleK0Span hf0 hMf β
  let K1 := angleK1Span hh_ne hfg' hf'0 hMf'
  let S0 := (Complex.I / 2) • opLog (gL2Op g)
  let S1 := (Complex.I / 2) • opLog (gL2Op g')
  have hS0 : K0 ≤ S0.domain := fun _ hx ↦
    (mem_opComm_domain_iff.mp ((theorem_4_13 hfg hf0 hMf hne0).2.choose hx)).1.1
  have hS1 : K1 ≤ S1.domain := fun _ hx ↦
    (mem_opComm_domain_iff.mp ((theorem_4_14_ccr hh_ne hfg' hf'0 hMf' hne1).2.choose hx)).1.1
  have h0e := angleK0Span_le_ell2Even hf0 hMf β
  have h1o := angleK1Span_le_ell2Odd hh_ne hfg' hf'0 hMf'
  let p0 : (K0 ⊔ K1 : Submodule ℂ ell2) →ₗ[ℂ] S0.domain :=
    { toFun := fun φ ↦ ⟨projEven φ.1, hS0 (projEven_mem_K0 h0e h1o φ.2).1⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add projEven _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul projEven c _) }
  let p1 : (K0 ⊔ K1 : Submodule ℂ ell2) →ₗ[ℂ] S1.domain :=
    { toFun := fun φ ↦ ⟨φ.1 - projEven φ.1, hS1 (projEven_mem_K0 h0e h1o φ.2).2⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change (x.1 + y.1) - projEven (x.1 + y.1) = (x.1 - projEven x.1) + (y.1 - projEven y.1)
        rw [map_add]; abel)
      map_smul' := fun c x ↦ Subtype.ext (by
        change c • x.1 - projEven (c • x.1) = c • (x.1 - projEven x.1)
        rw [map_smul, smul_sub]) }
  { toFun := fun φ ↦
      { toFun := fun ψ ↦
          (1 / 2 : ℂ) * (⟪S0 (p0 φ), (p0 ψ : ell2)⟫_ℂ + ⟪(p0 φ : ell2), S0 (p0 ψ)⟫_ℂ) +
          (1 / 2 : ℂ) * (⟪S1 (p1 φ), (p1 ψ : ell2)⟫_ℂ + ⟪(p1 φ : ell2), S1 (p1 ψ)⟫_ℂ)
        map_add' := fun _ _ ↦ by
          simp only [map_add, LinearPMap.map_add, Submodule.coe_add, inner_add_right]; ring
        map_smul' := fun _ _ ↦ by
          simp only [map_smul, LinearPMap.map_smul, SetLike.val_smul, inner_smul_right,
            RingHom.id_apply, smul_eq_mul]; ring }
    map_add' := fun _ _ ↦ by
      ext ψ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
        LinearPMap.map_add, Submodule.coe_add, inner_add_left]; ring
    map_smul' := fun _ _ ↦ by
      ext ψ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
        LinearPMap.map_smul, SetLike.val_smul, inner_smul_left, smul_eq_mul]; ring }

/-- **Theorem 4.16 (Part 1, explicit domain)**: `T_{g, g'}` is an ultra-weak time operator of `N`
with explicit symmetric domain `D = K_0 ⊔ K_1` and ultra-weak CCR-domain `E = K_0 ⊔ K_1`. -/
theorem theorem_4_15_ultraWeakOn {f g f' g' h' : ℕ → ℂ} {β β' : ℂ}
    (hfg : SatisfiesAngleComm f g β) (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    (hh_ne : ∀ n : ℕ, h' (n + 1) ≠ 0)
    (hfg' : SatisfiesAngleComm f' (angleConjG h' g') β') (hf'0 : ∀ n ≥ 1, f' (2 * n) ≠ 0)
    {Mf' : ℝ≥0∞}
    (hMf' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f' (2 * n)‖)) atTop (𝓝 Mf'))
    (hne0 : (angleDomain Mf β).Nonempty) (hne1 : (angleDomainOdd hf'0 hMf' h' g' β').Nonempty) :
    UltraWeakTimeOperatorOn numberOp
      (angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf')
      (angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf')
      (angleUltraWeakForm hfg hf0 hMf hh_ne hfg' hf'0 hMf' hne0 hne1)
      (angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf')
      (angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf') := by
  let K0 := angleK0Span hf0 hMf β
  let K1 := angleK1Span hh_ne hfg' hf'0 hMf'
  let S0 := (Complex.I / 2) • opLog (gL2Op g)
  let S1 := (Complex.I / 2) • opLog (gL2Op g')
  have hccr0 := theorem_4_13 hfg hf0 hMf hne0
  have hccr1 := theorem_4_14_ccr hh_ne hfg' hf'0 hMf' hne1
  have hne : (K0 ⊔ K1 : Submodule ℂ ell2) ≠ ⊥ := fun h ↦
    hccr0.1 (eq_bot_iff.mpr (le_sup_left.trans (le_of_eq h)))
  have h0e := angleK0Span_le_ell2Even hf0 hMf β
  have h1o := angleK1Span_le_ell2Odd hh_ne hfg' hf'0 hMf'
  have hN0 : ∀ u ∈ K0, ∃ h : u ∈ numberOp.domain, numberOp ⟨u, h⟩ ∈ K0 :=
    mapsTo_span_of_gens fun _ ⟨n, α, hα, hu⟩ ↦ by
      subst hu; obtain ⟨hN, hNeq⟩ := numberOp_fR2Op_pow_genSuperCoherent hf0 hMf hα.2 n
      exact ⟨hN, hNeq ▸ K0.add_mem (K0.smul_mem _ (Submodule.subset_span ⟨n, α, hα, rfl⟩))
        (K0.smul_mem _ (Submodule.subset_span ⟨n + 1, α, hα, rfl⟩))⟩
  have hN1 : ∀ u ∈ K1, ∃ h : u ∈ numberOp.domain, numberOp ⟨u, h⟩ ∈ K1 :=
    mapsTo_span_of_gens fun _ ⟨n, α, hα, hu⟩ ↦ by
      subst hu; obtain ⟨hN, hNeq⟩ := (odd_sector_actions hh_ne hfg' hf'0 hMf' hα).2 n
      exact ⟨hN, hNeq ▸ K1.add_mem (K1.smul_mem _ (Submodule.subset_span ⟨n, α, hα, rfl⟩))
        (K1.smul_mem _ (Submodule.subset_span ⟨n + 1, α, hα, rfl⟩))⟩
  have hEH : (K0 ⊔ K1 : Submodule ℂ ell2) ≤ numberOp.domain :=
    sup_le (fun u hu ↦ (hN0 u hu).1) (fun u hu ↦ (hN1 u hu).1)
  have hHE : ∀ φ : (K0 ⊔ K1 : Submodule ℂ ell2), numberOp ⟨φ.1, hEH φ.2⟩ ∈ K0 ⊔ K1 := fun φ ↦ by
    obtain ⟨u, hu, v, hv, hEq⟩ := Submodule.mem_sup.mp φ.2
    have ha : (⟨φ.1, hEH φ.2⟩ : numberOp.domain) = ⟨u, (hN0 u hu).1⟩ + ⟨v, (hN1 v hv).1⟩ :=
      Subtype.ext hEq.symm
    rw [ha, numberOp.map_add]; exact Submodule.add_mem_sup (hN0 u hu).2 (hN1 v hv).2
  refine ⟨isSelfAdjoint_numberOp, hne, hne, hne, hne, le_rfl, le_rfl, hEH,
    le_rfl, fun φ ψ ↦ ?_, hHE, fun φ ψ ↦ ?_⟩
  · dsimp only [angleUltraWeakForm, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, inner_conj_symm]; ring
  · have hccr_form : ∀ (S : ell2 →ₗ.[ℂ] ell2) (K : Submodule ℂ ell2)
        (hc : IsCCRDomain numberOp S K)
        (hNK : ∀ u ∈ K, ∃ h : u ∈ numberOp.domain, numberOp ⟨u, h⟩ ∈ K) (u v : K),
        let hS : K ≤ S.domain := fun _ hx ↦ (mem_opComm_domain_iff.mp (hc.2.choose hx)).1.1
        (1 / 2 : ℂ) * (⟪S ⟨numberOp ⟨u.1, (hNK u.1 u.2).1⟩, hS (hNK u.1 u.2).2⟩, v.1⟫_ℂ +
            ⟪numberOp ⟨u.1, (hNK u.1 u.2).1⟩, S ⟨v.1, hS v.2⟩⟫_ℂ) -
          conj ((1 / 2 : ℂ) * (⟪S ⟨numberOp ⟨v.1, (hNK v.1 v.2).1⟩, hS (hNK v.1 v.2).2⟩, u.1⟫_ℂ +
            ⟪numberOp ⟨v.1, (hNK v.1 v.2).1⟩, S ⟨u.1, hS u.2⟩⟫_ℂ)) =
          (-Complex.I) * ⟪u.1, v.1⟫_ℂ := fun S K hc hNK u v ↦ by
      obtain ⟨hdom, heq⟩ := hc.2
      have hSu := mem_opComm_domain_iff.mp (hdom u.2)
      have hSv := mem_opComm_domain_iff.mp (hdom v.2)
      have hfa1 : ⟪numberOp ⟨u.1, (hNK u.1 u.2).1⟩, S ⟨v.1, hSv.1.1⟩⟫_ℂ =
          ⟪u.1, numberOp ⟨S ⟨v.1, hSv.1.1⟩, hSv.1.2⟩⟫_ℂ :=
        isSelfAdjoint_numberOp.isFormalAdjoint ⟨u.1, (hNK u.1 u.2).1⟩ ⟨S ⟨v.1, hSv.1.1⟩, hSv.1.2⟩
      have hfa2 : ⟪S ⟨u.1, hSu.1.1⟩, numberOp ⟨v.1, (hNK v.1 v.2).1⟩⟫_ℂ =
          ⟪numberOp ⟨S ⟨u.1, hSu.1.1⟩, hSu.1.2⟩, v.1⟫_ℂ := by
        have := congrArg conj (isSelfAdjoint_numberOp.isFormalAdjoint
          ⟨v.1, (hNK v.1 v.2).1⟩ ⟨S ⟨u.1, hSu.1.1⟩, hSu.1.2⟩)
        simpa only [inner_conj_symm] using this
      simp only [map_mul, map_div₀, map_one, map_ofNat, map_add, inner_conj_symm]
      rw [hfa1, hfa2]
      have h1 : ⟪S ⟨numberOp ⟨u.1, (hNK u.1 u.2).1⟩, hSu.2.2⟩, v.1⟫_ℂ -
          ⟪numberOp ⟨S ⟨u.1, hSu.1.1⟩, hSu.1.2⟩, v.1⟫_ℂ = (-Complex.I) * ⟪u.1, v.1⟫_ℂ := by
        have hcu : numberOp ⟨S ⟨u.1, hSu.1.1⟩, hSu.1.2⟩ - S ⟨numberOp ⟨u.1, hSu.2.1⟩, hSu.2.2⟩ =
            (-Complex.I) • u.1 := heq u
        rw [← inner_sub_left, ← neg_sub, hcu, neg_smul, neg_neg, inner_smul_left]; simp
      have h2 : ⟪u.1, numberOp ⟨S ⟨v.1, hSv.1.1⟩, hSv.1.2⟩⟫_ℂ -
          ⟪u.1, S ⟨numberOp ⟨v.1, (hNK v.1 v.2).1⟩, hSv.2.2⟩⟫_ℂ = (-Complex.I) * ⟪u.1, v.1⟫_ℂ := by
        have hcv : numberOp ⟨S ⟨v.1, hSv.1.1⟩, hSv.1.2⟩ - S ⟨numberOp ⟨v.1, hSv.2.1⟩, hSv.2.2⟩ =
            (-Complex.I) • v.1 := heq v
        rw [← inner_sub_right, hcv, inner_smul_right]
      linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
    have hprojN : ∀ x : (K0 ⊔ K1 : Submodule ℂ ell2),
        projEven (numberOp ⟨x.1, hEH x.2⟩) =
          numberOp ⟨projEven x.1, (hN0 _ (projEven_mem_K0 h0e h1o x.2).1).1⟩ ∧
        numberOp ⟨x.1, hEH x.2⟩ - projEven (numberOp ⟨x.1, hEH x.2⟩) =
          numberOp ⟨x.1 - projEven x.1, (hN1 _ (projEven_mem_K0 h0e h1o x.2).2).1⟩ := fun x ↦ by
      have h1 : projEven (numberOp ⟨x.1, hEH x.2⟩) =
          numberOp ⟨projEven x.1, (hN0 _ (projEven_mem_K0 h0e h1o x.2).1).1⟩ := by
        ext n; simp only [projEven_apply, numberOp_apply]; split_ifs <;> ring
      refine ⟨h1, ?_⟩
      ext n; rw [lp.coeFn_sub, Pi.sub_apply, h1, numberOp_apply, numberOp_apply, numberOp_apply,
        lp.coeFn_sub, Pi.sub_apply]; ring
    have horth : ∀ (u v : ell2), u ∈ ell2Even → v ∈ ell2Odd → ⟪u, v⟫_ℂ = 0 := fun u v hu hv ↦ by
      rw [lp.inner_eq_tsum]
      have h0 : ∀ n : ℕ, ⟪u n, v n⟫_ℂ = 0 := fun n ↦ by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [show k + k = 2 * k by omega, hv k]; simp
        · rw [hu k]; simp
      simp_rw [h0]; exact tsum_zero
    have hip : ⟪φ.1, ψ.1⟫_ℂ = ⟪projEven φ.1, projEven ψ.1⟫_ℂ +
        ⟪φ.1 - projEven φ.1, ψ.1 - projEven ψ.1⟫_ℂ := by
      conv_lhs => rw [show φ.1 = projEven φ.1 + (φ.1 - projEven φ.1) by abel,
        show ψ.1 = projEven ψ.1 + (ψ.1 - projEven ψ.1) by abel]
      rw [inner_add_left, inner_add_right, inner_add_right,
        horth _ _ (h0e (projEven_mem_K0 h0e h1o φ.2).1) (h1o (projEven_mem_K0 h0e h1o ψ.2).2),
        ← inner_conj_symm (φ.1 - projEven φ.1) (projEven ψ.1),
        horth _ _ (h0e (projEven_mem_K0 h0e h1o ψ.2).1) (h1o (projEven_mem_K0 h0e h1o φ.2).2)]
      simp only [map_zero, add_zero, zero_add]
    have h0_eq := hccr_form S0 K0 hccr0 hN0
      ⟨projEven φ.1, (projEven_mem_K0 h0e h1o φ.2).1⟩
      ⟨projEven ψ.1, (projEven_mem_K0 h0e h1o ψ.2).1⟩
    have h1_eq := hccr_form S1 K1 hccr1 hN1
      ⟨φ.1 - projEven φ.1, (projEven_mem_K0 h0e h1o φ.2).2⟩
      ⟨ψ.1 - projEven ψ.1, (projEven_mem_K0 h0e h1o ψ.2).2⟩
    have hre : angleUltraWeakForm hfg hf0 hMf hh_ne hfg' hf'0 hMf' hne0 hne1
        ⟨numberOp ⟨φ.1, hEH φ.2⟩, hHE φ⟩ ψ -
        conj (angleUltraWeakForm hfg hf0 hMf hh_ne hfg' hf'0 hMf' hne0 hne1
          ⟨numberOp ⟨ψ.1, hEH ψ.2⟩, hHE ψ⟩ φ) =
        (-Complex.I) * ⟪projEven φ.1, projEven ψ.1⟫_ℂ +
          (-Complex.I) * ⟪φ.1 - projEven φ.1, ψ.1 - projEven ψ.1⟫_ℂ := by
      rw [← h0_eq, ← h1_eq]
      dsimp only [angleUltraWeakForm, LinearMap.coe_mk, AddHom.coe_mk, S0, S1]
      have hpφ := hprojN φ; have hpψ := hprojN ψ
      have hS0 : K0 ≤ S0.domain := fun _ hx ↦
        (mem_opComm_domain_iff.mp (hccr0.2.choose hx)).1.1
      have hS1 : K1 ≤ S1.domain := fun _ hx ↦
        (mem_opComm_domain_iff.mp (hccr1.2.choose hx)).1.1
      have hp0φ : (⟨projEven (numberOp ⟨φ.1, hEH φ.2⟩),
          hS0 (projEven_mem_K0 h0e h1o (hHE φ)).1⟩ : S0.domain) =
          ⟨numberOp ⟨projEven φ.1, (hN0 _ (projEven_mem_K0 h0e h1o φ.2).1).1⟩,
            hS0 (hN0 _ (projEven_mem_K0 h0e h1o φ.2).1).2⟩ := Subtype.ext hpφ.1
      have hp1φ : (⟨numberOp ⟨φ.1, hEH φ.2⟩ - projEven (numberOp ⟨φ.1, hEH φ.2⟩),
          hS1 (projEven_mem_K0 h0e h1o (hHE φ)).2⟩ : S1.domain) =
          ⟨numberOp ⟨φ.1 - projEven φ.1, (hN1 _ (projEven_mem_K0 h0e h1o φ.2).2).1⟩,
            hS1 (hN1 _ (projEven_mem_K0 h0e h1o φ.2).2).2⟩ := Subtype.ext hpφ.2
      have hp0ψ : (⟨projEven (numberOp ⟨ψ.1, hEH ψ.2⟩),
          hS0 (projEven_mem_K0 h0e h1o (hHE ψ)).1⟩ : S0.domain) =
          ⟨numberOp ⟨projEven ψ.1, (hN0 _ (projEven_mem_K0 h0e h1o ψ.2).1).1⟩,
            hS0 (hN0 _ (projEven_mem_K0 h0e h1o ψ.2).1).2⟩ := Subtype.ext hpψ.1
      have hp1ψ : (⟨numberOp ⟨ψ.1, hEH ψ.2⟩ - projEven (numberOp ⟨ψ.1, hEH ψ.2⟩),
          hS1 (projEven_mem_K0 h0e h1o (hHE ψ)).2⟩ : S1.domain) =
          ⟨numberOp ⟨ψ.1 - projEven ψ.1, (hN1 _ (projEven_mem_K0 h0e h1o ψ.2).2).1⟩,
            hS1 (hN1 _ (projEven_mem_K0 h0e h1o ψ.2).2).2⟩ := Subtype.ext hpψ.2
      rw [map_add, congrArg S0 hp0φ, congrArg S1 hp1φ, congrArg S0 hp0ψ, congrArg S1 hp1ψ,
        hpφ.2, hpφ.1, hpψ.2, hpψ.1]; ring
    rw [hre, hip, mul_add]

private lemma eq_zero_of_ortho_powerSeries {ψ' w : ℕ → ℂ} (hψ' : Summable fun k ↦ ‖ψ' k‖ ^ 2)
    (hw_ne : ∀ k, w k ≠ 0) {α₀ : ℂ} (hα₀ : α₀ ≠ 0)
    (hw : Summable fun k ↦ ‖w k‖ ^ 2 * (‖α₀‖ ^ 2) ^ k)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hortho : ∀ n : ℕ, ∑' j : ℕ, conj (ψ' (j + n)) * w (j + n) *
      (((j + n).factorial : ℂ) / (j.factorial : ℂ)) * ((t : ℂ) * α₀) ^ j = 0) :
    ∀ k : ℕ, ψ' k = 0 := by
  let a : ℕ → ℂ := fun k ↦ conj (ψ' k) * w k
  have ha_summ : Summable fun k ↦ ‖a k‖ * ‖α₀‖ ^ k := by
    refine ((hψ'.add hw).mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hpow : (‖α₀‖ ^ k) ^ 2 = (‖α₀‖ ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
    have hsq : 2 * (‖ψ' k‖ * (‖w k‖ * ‖α₀‖ ^ k)) ≤ ‖ψ' k‖ ^ 2 + (‖w k‖ * ‖α₀‖ ^ k) ^ 2 := by
      nlinarith [sq_nonneg (‖ψ' k‖ - ‖w k‖ * ‖α₀‖ ^ k)]
    simp only [a, norm_mul, RCLike.norm_conj]; rw [mul_pow, hpow] at hsq; linarith
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : (‖α₀‖₊ : ℝ≥0∞) ≤ p.radius :=
    p.le_radius_of_bound (∑' k : ℕ, ‖a k‖ * ‖α₀‖ ^ k) fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm]
      exact ha_summ.le_tsum k fun _ _ ↦ by positivity
  have hr_pos : (0 : ℝ≥0∞) < (‖α₀‖₊ : ℝ≥0∞) := by exact_mod_cast nnNorm_pos.mpr hα₀
  have hps : HasFPowerSeriesOnBall p.sum p 0 (‖α₀‖₊ : ℝ≥0∞) :=
    (p.hasFPowerSeriesOnBall (hr_pos.trans_le hrad)).mono hr_pos hrad
  let α₁ : ℂ := (t : ℂ) * α₀
  have hα₁_norm : ‖α₁‖ = t * ‖α₀‖ := by
    simp [α₁, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hα₁_lt : ‖α₁‖ₑ < (‖α₀‖₊ : ℝ≥0∞) := by
    rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, coe_nnNorm, hα₁_norm]
    nlinarith [norm_pos_iff.mpr hα₀]
  have hderiv0 : ∀ n : ℕ, iteratedDeriv n p.sum α₁ = 0 := fun n ↦ by
    rw [hps.iteratedDeriv_eq_tsum_descFactorial_mul_pow hα₁_lt n]
    have hshift : (∑' k : ℕ, (k.descFactorial n : ℂ) * a k * α₁ ^ (k - n)) =
        ∑' j : ℕ, ((j + n).descFactorial n : ℂ) * a (j + n) * α₁ ^ j := by
      refine ((add_left_injective n).tsum_eq fun k hk ↦ ?_).symm.trans (tsum_congr fun j ↦ by simp)
      by_cases hkn : n ≤ k
      · exact ⟨k - n, Nat.sub_add_cancel hkn⟩
      · exfalso; rw [Function.mem_support] at hk
        exact hk (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hkn)]; simp)
    rw [hshift]
    refine (tsum_congr fun j ↦ ?_).trans (hortho n)
    have hdesc : ((j + n).descFactorial n : ℂ) = (((j + n).factorial : ℂ) / (j.factorial : ℂ)) := by
      have h1 : (j + n).descFactorial n * j.factorial = (j + n).factorial := by
        have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n j)
        rw [Nat.add_sub_cancel] at hc
        rw [Nat.descFactorial_eq_factorial_mul_choose]; linarith
      have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      exact eq_div_of_mul_eq hjf (by exact_mod_cast h1)
    rw [hdesc]; simp only [a]; ring
  have hco0 : ∀ n : ℕ, p.changeOrigin α₁ n = 0 := fun n ↦ by
    have hd : iteratedDeriv n p.sum α₁ = (n.factorial : ℂ) * p.changeOrigin α₁ n (fun _ ↦ 1) := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
      simpa only [zero_add, nsmul_eq_mul] using ((hps.changeOrigin hα₁_lt).factorial_smul 1 n).symm
    rw [hderiv0 n] at hd
    ext
    exact (mul_eq_zero.mp hd.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hev0 : p.sum =ᶠ[𝓝 α₁] 0 := by
    have hch := hps.changeOrigin hα₁_lt
    rw [zero_add] at hch
    refine Filter.eventually_of_mem (Metric.eball_mem_nhds α₁ (tsub_pos_of_lt hα₁_lt)) fun z hz ↦ ?_
    have hsum := hch.hasSum (mem_eball_zero_iff.mpr (by
      rw [eNorm_eq_nnNorm]; simpa [eDist_eq_eNorm_sub, eNorm_eq_nnNorm] using hz))
    rw [add_sub_cancel] at hsum
    exact hsum.unique (by simp [hco0])
  have hzero_on : Set.EqOn p.sum 0 (Metric.ball (0 : ℂ) ‖α₀‖) := by
    refine (hps.analyticOnNhd.mono fun z hz ↦ ?_).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 ‖α₀‖).isPreconnected
      (by rw [Metric.mem_ball, dist_zero_right, hα₁_norm]; nlinarith [norm_pos_iff.mpr hα₀]) hev0
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact (ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr hα₀)).mpr
      (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have hp0 : p = 0 := hps.hasFPowerSeriesAt.eq_zero_of_eventually
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (norm_pos_iff.mpr hα₀))
      fun _ hz ↦ hzero_on hz)
  intro k
  have hak : a k = 0 := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) k).mp
    (congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q k) hp0)
  exact star_eq_zero.mp ((mul_eq_zero.mp hak).resolve_right (hw_ne k))

private lemma ortho_sector_zero {ψ : ell2} {f' : ℕ → ℂ} (hf'0 : ∀ n ≥ 1, f' (2 * n) ≠ 0)
    {α₀ α₁ : ℂ} (hα₀ : α₀ ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hα₁eq : α₁ = (t : ℂ) * α₀)
    {c : ℕ → ℂ} (hc_ne : ∀ k, c k ≠ 0)
    (hw : Summable fun k ↦ ‖c k * fProd f' k / (k.factorial : ℂ)‖ ^ 2 * (‖α₀‖ ^ 2) ^ k)
    {idx : ℕ → ℕ} (hidx : Function.Injective idx)
    (hvec : ∀ n : ℕ, ∃ v : ell2, ⟪ψ, v⟫_ℂ = 0 ∧ (∀ m, m ∉ Set.range idx → v m = 0) ∧
      ∀ k : ℕ, v (idx k) = c k *
        (if n ≤ k then α₁ ^ (k - n) / ((k - n).factorial : ℂ) * fProd f' k else 0)) :
    ∀ k : ℕ, ψ (idx k) = 0 := by
  refine eq_zero_of_ortho_powerSeries (ψ' := fun k ↦ ψ (idx k))
    (w := fun k ↦ c k * fProd f' k / (k.factorial : ℂ))
    ((ell2_summable_norm_sq ψ).comp_injective hidx)
    (fun k ↦ div_ne_zero (mul_ne_zero (hc_ne k)
      (by rw [fProd_def]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hf'0 (j + 1) (by omega)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    hα₀ hw ht0 ht1 fun n ↦ ?_
  obtain ⟨v, hip, hsupp, hval⟩ := hvec n
  rw [lp.inner_eq_tsum] at hip
  have hg : Function.Injective fun j : ℕ ↦ idx (j + n) := hidx.comp (add_left_injective n)
  have hts : (∑' j : ℕ, ⟪ψ (idx (j + n)), v (idx (j + n))⟫_ℂ) = 0 := by
    have heq := hg.tsum_eq (f := fun m : ℕ ↦ ⟪ψ m, v m⟫_ℂ) fun m hm ↦ by
      by_contra hnr
      rw [Function.mem_support] at hm
      by_cases hi : m ∈ Set.range idx
      · obtain ⟨k, rfl⟩ := hi
        have hlt : ¬ n ≤ k := fun hle ↦ hnr ⟨k - n, by simp [Nat.sub_add_cancel hle]⟩
        exact hm (by rw [hval k]; simp [hlt])
      · exact hm (by rw [hsupp m hi]; simp)
    exact heq.trans hip
  have hterm : ∀ j : ℕ,
      conj (ψ (idx (j + n))) * (c (j + n) * fProd f' (j + n) / ((j + n).factorial : ℂ)) *
        (((j + n).factorial : ℂ) / (j.factorial : ℂ)) * ((t : ℂ) * α₀) ^ j =
      ⟪ψ (idx (j + n)), v (idx (j + n))⟫_ℂ := fun j ↦ by
    rw [hval (j + n)]
    simp only [show n ≤ j + n by omega, ↓reduceIte, Nat.add_sub_cancel, hα₁eq,
      RCLike.inner_apply]
    have hfac : ((j + n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hfac, hjf]
  exact (tsum_congr hterm).trans hts

/-- **Theorem 4.16 (Part 2)**: Under `D_{f, β}.Nonempty` and `D_{f', h', β'}.Nonempty`,
the ultra-weak CCR-domain `K_0 ⊔ K_1` is dense in `ℓ²(ℕ)`. -/
theorem theorem_4_15_dense {f f' g' h' : ℕ → ℂ} {β β' : ℂ}
    (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    (hh_ne : ∀ n : ℕ, h' (n + 1) ≠ 0)
    (hfg' : SatisfiesAngleComm f' (angleConjG h' g') β') (hf'0 : ∀ n ≥ 1, f' (2 * n) ≠ 0)
    {Mf' : ℝ≥0∞}
    (hMf' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f' (2 * n)‖)) atTop (𝓝 Mf'))
    (hne0 : (angleDomain Mf β).Nonempty) (hne1 : (angleDomainOdd hf'0 hMf' h' g' β').Nonempty) :
    Dense ((angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf' : Submodule ℂ ell2) :
      Set ell2) := by
  let K := angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf'
  suffices hbot : Kᗮ = ⊥ by
    rw [dense_iff_closure_eq]
    have hcl_orth : K.topologicalClosureᗮ = ⊥ :=
      eq_bot_iff.mpr ((Submodule.orthogonal_le (Submodule.le_topologicalClosure K)).trans
        (le_of_eq hbot))
    have hcl : K.topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal K.topologicalClosure, hcl_orth,
        Submodule.bot_orthogonal_eq_top]
    exact congrArg SetLike.coe hcl
  rw [eq_bot_iff]; intro ψ hψ; rw [Submodule.mem_bot]
  have hscale : ∀ {α b : ℂ}, ‖1 - α * b‖ < 1 →
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ‖1 - ((t : ℂ) * α) * b‖ < 1 := fun {α b} h1 ↦ by
    have hcont : Continuous fun t : ℝ ↦ ‖1 - ((t : ℂ) * α) * b‖ := by fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp <|
      (hcont.tendsto 1).eventually (gt_mem_nhds (by simpa using h1))
    let t : ℝ := max (1 / 2) (1 - δ / 2)
    refine ⟨t, by positivity, max_lt (by norm_num) (by linarith), hball ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right (1 / 2) (1 - δ / 2),
      max_lt (by norm_num : (1 / 2 : ℝ) < 1) (by linarith : 1 - δ / 2 < 1)]
  have hortho_mem : ∀ v ∈ K, ⟪ψ, v⟫_ℂ = 0 := fun v hv ↦ by
    simpa only [inner_conj_symm, map_zero] using
      congrArg conj ((Submodule.mem_orthogonal K ψ).mp hψ v hv)
  have hψ_even : ∀ k : ℕ, ψ (2 * k) = 0 := by
    obtain ⟨α₀, hα₀⟩ := hne0
    have hα₀ne : α₀ ≠ 0 := left_ne_zero_of_mul fun hz ↦ by
      have h1 := hα₀.1; rw [hz, sub_zero, norm_one] at h1; exact lt_irrefl _ h1
    obtain ⟨t, ht0, ht1, ht1'⟩ := hscale hα₀.1
    have hα₁ : (t : ℂ) * α₀ ∈ angleDomain Mf β := ⟨ht1', lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
      (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]; nlinarith [norm_nonneg α₀]))
      hα₀.2⟩
    refine ortho_sector_zero hf0 hα₀ne ht0 ht1 rfl (c := fun _ ↦ 1) (fun _ ↦ one_ne_zero)
      ((summable_poly_fProd_sq hf0 hMf hα₀.2 0 0).congr fun k ↦ by
        simp only [pow_zero, one_mul, add_zero, norm_div, Complex.norm_natCast, div_pow, mul_pow]
        rw [← pow_mul, mul_comm k 2, pow_mul]; ring)
      (fun _ _ h ↦ by omega) fun n ↦ ?_
    refine ⟨_, hortho_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨n, _, hα₁, rfl⟩)),
      fun m hm ↦ ?_, fun k ↦ by
        rw [one_mul]; exact (genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα₁.2 n).2.2 k⟩
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact (hm ⟨k, by omega⟩).elim
    · exact (genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα₁.2 n).2.1 k
  have hψ_odd : ∀ k : ℕ, ψ (2 * k + 1) = 0 := by
    obtain ⟨α₀, hα₀⟩ := hne1
    have hα₀ne : α₀ ≠ 0 := left_ne_zero_of_mul fun hz ↦ by
      have h1 := hα₀.1.1; rw [hz, sub_zero, norm_one] at h1; exact lt_irrefl _ h1
    obtain ⟨t, ht0, ht1, ht1'⟩ := hscale hα₀.1.1
    have hα₁0 : (t : ℂ) * α₀ ∈ angleDomain Mf' β' := ⟨ht1', lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
      (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]; nlinarith [norm_nonneg α₀]))
      hα₀.1.2⟩
    have hα₁ : (t : ℂ) * α₀ ∈ angleDomainOdd hf'0 hMf' h' g' β' := ⟨hα₁0, fun n ↦ by
      have h0 := hα₀.2 n
      rw [MeasureTheory.lpDiagonalOp_domain,
        MeasureTheory.mem_lpDiagonalOpDomain_iff_summable] at h0 ⊢
      refine h0.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k = 2 * k by omega,
          (genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα₁0.2 n).2.2 k,
          (genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα₀.1.2 n).2.2 k]
        split_ifs
        · simp only [mul_pow, norm_mul, norm_div, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg ht0.le]
          rw [mul_div_assoc, mul_pow]
          have htsq : (t ^ (k - n)) ^ 2 ≤ 1 := by
            nlinarith [pow_le_one₀ ht0.le ht1.le (n := k - n), pow_nonneg ht0.le (k - n)]
          have h2 : (t ^ (k - n)) ^ 2 * (‖α₀‖ ^ (k - n) / ‖((k - n).factorial : ℂ)‖) ^ 2 ≤
              (‖α₀‖ ^ (k - n) / ‖((k - n).factorial : ℂ)‖) ^ 2 := by
            simpa using mul_le_mul_of_nonneg_right htsq
              (sq_nonneg (‖α₀‖ ^ (k - n) / ‖((k - n).factorial : ℂ)‖))
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) (by positivity)
        · exact le_rfl
      · rw [(genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα₁0.2 n).2.1 k,
          (genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα₀.1.2 n).2.1 k]⟩
    have hw_summ : Summable fun k : ℕ ↦ ‖h' (2 * k + 1) * fProd f' k / (k.factorial : ℂ)‖ ^ 2 *
        (‖α₀‖ ^ 2) ^ k := by
      have hs := ell2_summable_norm_sq
        (hR1Op h' ⟨_, mem_hR1Op_domain_of_angleDomainOdd hh_ne hfg' hf'0 hMf' hα₀ 0⟩)
      have hinj1 : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun _ _ h ↦ by dsimp at h; omega
      refine (hs.comp_injective hinj1).congr fun k ↦ ?_
      simp only [Function.comp_apply, hR1Op_apply_succ]
      change ‖h' (2 * k + 1) * genSuperCoherent f' hf'0 hMf' α₀ hα₀.1.2 (2 * k)‖ ^ 2 = _
      rw [genSuperCoherent_apply_even, fProd_def]
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, div_pow, mul_pow]
      rw [← pow_mul, mul_comm k 2, pow_mul]; ring
    refine ortho_sector_zero hf'0 hα₀ne ht0 ht1 rfl (c := fun k ↦ h' (2 * k + 1))
      (fun k ↦ hh_ne (2 * k)) hw_summ (fun _ _ h ↦ by omega) fun n ↦ ?_
    refine ⟨_, hortho_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨n, _, hα₁, rfl⟩)),
      fun m hm ↦ ?_, fun k ↦ by
        rw [hR1Op_apply_succ,
          (genSuperCoherent_mem_fR2Op_pow_domain hf'0 hMf' hα₁.1.2 n).2.2 k]⟩
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega]
      exact angleK1Span_le_ell2Odd hh_ne hfg' hf'0 hMf' (Submodule.subset_span ⟨n, _, hα₁, rfl⟩) k
    · exact (hm ⟨k, rfl⟩).elim
  ext m; rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega]; exact hψ_even k
  · exact hψ_odd k

/-- **Theorem 4.16 (Part 1)**: `T_{g, g'}` is an `UltraWeakTimeOperator` of `N`. -/
theorem theorem_4_15_ultraWeak {f g f' g' h' : ℕ → ℂ} {β β' : ℂ}
    (hfg : SatisfiesAngleComm f g β) (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    (hh_ne : ∀ n : ℕ, h' (n + 1) ≠ 0)
    (hfg' : SatisfiesAngleComm f' (angleConjG h' g') β') (hf'0 : ∀ n ≥ 1, f' (2 * n) ≠ 0)
    {Mf' : ℝ≥0∞}
    (hMf' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f' (2 * n)‖)) atTop (𝓝 Mf'))
    (hne0 : (angleDomain Mf β).Nonempty) (hne1 : (angleDomainOdd hf'0 hMf' h' g' β').Nonempty) :
    UltraWeakTimeOperator numberOp
      (angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf')
      (angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf')
      (angleUltraWeakForm hfg hf0 hMf hh_ne hfg' hf'0 hMf' hne0 hne1) :=
  (theorem_4_15_ultraWeakOn hfg hf0 hMf hh_ne hfg' hf'0 hMf' hne0 hne1).toUltraWeakTimeOperator

/-- **Theorem 4.16 (full statement)**: `T_{g, g'}` is an ultra-weak time operator of `N`
whose explicit symmetric domain and ultra-weak CCR-domain `K_0 ⊔ K_1` is dense in `ℓ²(ℕ)`. -/
theorem theorem_4_16 {f g f' g' h' : ℕ → ℂ} {β β' : ℂ}
    (hfg : SatisfiesAngleComm f g β) (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    (hh_ne : ∀ n : ℕ, h' (n + 1) ≠ 0)
    (hfg' : SatisfiesAngleComm f' (angleConjG h' g') β') (hf'0 : ∀ n ≥ 1, f' (2 * n) ≠ 0)
    {Mf' : ℝ≥0∞}
    (hMf' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f' (2 * n)‖)) atTop (𝓝 Mf'))
    (hne0 : (angleDomain Mf β).Nonempty) (hne1 : (angleDomainOdd hf'0 hMf' h' g' β').Nonempty) :
    UltraWeakTimeOperatorOn numberOp
      (angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf')
      (angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf')
      (angleUltraWeakForm hfg hf0 hMf hh_ne hfg' hf'0 hMf' hne0 hne1)
      (angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf')
      (angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf') ∧
    Dense ((angleK0Span hf0 hMf β ⊔ angleK1Span hh_ne hfg' hf'0 hMf' : Submodule ℂ ell2) :
      Set ell2) :=
  ⟨theorem_4_15_ultraWeakOn hfg hf0 hMf hh_ne hfg' hf'0 hMf' hne0 hne1,
    theorem_4_15_dense hf0 hMf hh_ne hfg' hf'0 hMf' hne0 hne1⟩

end Papers.arxiv_2404_12286

end
