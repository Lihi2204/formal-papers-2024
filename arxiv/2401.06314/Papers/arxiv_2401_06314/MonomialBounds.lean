module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aihua Fan, Shilei Fan, Yahia Mwanis, Yuefei
   Wang, "$p$-adic rational maps having empty Fatou set", arXiv:2401.06314,
   https://arxiv.org/abs/2401.06314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06314.ResidueExpansion

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Monomial Estimates and Perturbed Fraction Bounds in Local Fields

This module defines the $p$-adic Frobenius power monomials $M_k(z) = z^{p^{kf}}$
(`monomialPow p K k z`) over a finite extension $K / \mathbb{Q}_p$ with residue degree
$f = f(K / \mathbb{Q}_p)$ and formalizes the Section 2 analytic/ultrametric bounds from
`main.tex`:

- Lemma 2.2 (`mono_lemma1_mem_maximalIdeal_sq`, `mono_lemma1`):
  $M_m(x) - M_n(x) \in \mathfrak{m}_K^2$, hence $|M_m(x) - M_n(x)|_p < |\pi|_p$, for all
  $x \in \mathcal{O}_K$ and $m > n \ge 1$.
- Lemma 2.3 (repaired + sharp equivalence + counterexamples): `mono_lemma2_step`,
  `mono_lemma2_repaired` (unconditional non-strict bounds), `mono_lemma2_strict_of_ne` and
  `mono_lemma2_strict_iff` (proving $M_n(x) \ne M_n(y)$ is necessary and sufficient for the strict
  double inequality), `mono_lemma2_diff_eq` (the unconditional ultrametric equality (3.2)), and
  `not_mono_lemma2_original_of_distinct` / `not_mono_lemma2_original` disproving the unconditional
  strict claim in `main.tex:184` even for distinct $x \ne y$ ($K = \mathbb{Q}_2$, $m = 2$,
  $n = 1$, $x = 1$, $y = -1$).
- Corollary 2.4 (`mono_cor`, `monomialPow_one_sub_id_padicAbs_eq`):
  $|M_k(x) - M_k(y)|_p \le |\pi|_p^k |x - y|_p$ for all $k$ and $|(M_1(x) - x) - (M_1(y) - y)|_p
  = |x - y|_p$ on $D(x, 1) \cap \mathcal{O}_K$.
- Lemma 2.5 (`frac_lemma_le`, `frac_lemma_eq`, `frac_lemma`, plus
  `frac_lemma_eq_of_mem_maximalIdeal` for $x \in \mathfrak{m}_K$):
  perturbed fraction bounds $|x/(1+u) - y/(1+v)|_p \le |x - y|_p$ and equality conditions.

## Main declarations

- `Papers.arxiv_2401_06314.monomialPow`: the monomial map $M_k(z) = z^{p^{kf}}$.
- `Papers.arxiv_2401_06314.mono_lemma1_mem_maximalIdeal_sq`,
  `Papers.arxiv_2401_06314.mono_lemma1`: Lemma 2.2 ($M_m(x) - M_n(x) \in \mathfrak{m}_K^2$).
- `Papers.arxiv_2401_06314.mono_lemma2_repaired`,
  `Papers.arxiv_2401_06314.mono_lemma2_strict_of_ne`,
  `Papers.arxiv_2401_06314.mono_lemma2_strict_iff`,
  `Papers.arxiv_2401_06314.mono_lemma2_diff_eq`,
  `Papers.arxiv_2401_06314.not_mono_lemma2_original_of_distinct`: repaired Lemma 2.3, sharp
  equivalence, and counterexample to the unguarded strict statement.
- `Papers.arxiv_2401_06314.mono_cor`: Corollary 2.4.
- `Papers.arxiv_2401_06314.frac_lemma_le`, `Papers.arxiv_2401_06314.frac_lemma_eq`,
  `Papers.arxiv_2401_06314.frac_lemma`,
  `Papers.arxiv_2401_06314.frac_lemma_eq_of_mem_maximalIdeal`: Lemma 2.5 and its maximal-ideal
  sharpening used at $n = 1$ in Section 3.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.06314`), Section 2:
- `M_k(z)` definition (`main.tex:165`): `monomialPow`.
- Lemma 2.2 (`\label{mono-lemma1}`, `main.tex:166-180`): `mono_lemma1_mem_maximalIdeal_sq`,
  `mono_lemma1`.
- Lemma 2.3 (`\label{mono-lemma2}`, `main.tex:182-199`): `mono_lemma2_step`,
  `mono_lemma2_repaired`, `mono_lemma2_strict_of_ne`, `mono_lemma2_strict_iff`,
  `mono_lemma2_diff_eq`, `not_mono_lemma2_original_of_distinct`, `not_mono_lemma2_original`.
- Corollary 2.4 (`\label{mono-cor}`, `main.tex:201-205`): `mono_cor`,
  `monomialPow_one_sub_id_padicAbs_eq`.
- Lemma 2.5 (`\label{frac-lemma}`, `main.tex:214-229`): `frac_lemma_le`, `frac_lemma_eq`,
  `frac_lemma`, `frac_lemma_eq_of_mem_maximalIdeal`.

## Formalization Notes

- Lemma 2.3 (`\label{mono-lemma2}`, `main.tex:182-185`): the strict double inequality
  $|M_m(x)-M_m(y)|_p < |M_n(x)-M_n(y)|_p < |x-y|_p$ fails whenever $M_n(x) = M_n(y)$, including
  for distinct $x \ne y$ (for example $K = \mathbb{Q}_2$, $m = 2$, $n = 1$, $x = 1$, $y = -1$).
  Repaired via `mono_lemma2_repaired` ($\le$) and `mono_lemma2_strict_of_ne` /
  `mono_lemma2_strict_iff` (adding the necessary and sufficient condition $M_n(x) \ne M_n(y)$).
-/

@[expose] public section

namespace Papers.arxiv_2401_06314

open IsLocalRing ValuativeRel IsNonarchimedeanLocalField

section MonomialPow

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]

/-- The $k$-th residue-degree Frobenius monomial $M_k(z) = z^{p^{kf}}$ on $K$, where
$f = f(K / \mathbb{Q}_p)$ is the inertia degree. -/
noncomputable def monomialPow (k : ℕ) (z : K) : K :=
  z ^ (p ^ (k * TauCeti.inertiaDegree ℚ_[p] K))

/-- Definitional unfolding of `monomialPow`. -/
lemma monomialPow_def (k : ℕ) (z : K) :
    monomialPow p K k z = z ^ (p ^ (k * TauCeti.inertiaDegree ℚ_[p] K)) := rfl

/-- $M_0(z) = z$. -/
@[simp]
lemma monomialPow_zero (z : K) : monomialPow p K 0 z = z := by
  simp [monomialPow_def]

/-- Recursion $M_{k+1}(z) = M_k(z)^{p^f}$. -/
lemma monomialPow_succ (k : ℕ) (z : K) :
    monomialPow p K (k + 1) z = (monomialPow p K k z) ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K) := by
  simp only [monomialPow_def, add_mul, one_mul, pow_add, pow_mul]

/-- Composition law $M_{k + l}(z) = M_l(M_k(z))$. -/
lemma monomialPow_add (k l : ℕ) (z : K) :
    monomialPow p K (k + l) z = monomialPow p K l (monomialPow p K k z) := by
  simp only [monomialPow_def, add_mul, pow_add, pow_mul]

/-- $M_k(0) = 0$ for all $k \in \mathbb{N}$. -/
@[simp]
lemma monomialPow_zero_arg (k : ℕ) : monomialPow p K k 0 = 0 := by
  rw [monomialPow_def]
  exact zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

/-- $M_k(1) = 1$ for all $k \in \mathbb{N}$. -/
@[simp]
lemma monomialPow_one_arg (k : ℕ) : monomialPow p K k 1 = 1 := by
  rw [monomialPow_def, one_pow]

end MonomialPow

section MonomialPowAPI

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]

/-- `monomialPow` preserves membership in the ring of integers $\mathcal{O}_K$. -/
theorem monomialPow_mem_integerRing (k : ℕ) {z : K} (hz : z ∈ 𝒪[K]) :
    monomialPow p K k z ∈ 𝒪[K] := by
  rw [monomialPow_def]
  exact Subring.pow_mem _ hz _

/-- Every $(p^f - 1)$-th root of unity is fixed by $M_k$ for all $k \in \mathbb{N}$. -/
theorem monomialPow_of_pow_prime_pow_sub_one {ξ : K}
    (hξ : ξ ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K - 1) = 1) (k : ℕ) :
    monomialPow p K k ξ = ξ := by
  set f := TauCeti.inertiaDegree ℚ_[p] K
  have h1f : 1 ≤ p ^ f := le_trans (by norm_num) (two_le_prime_pow_inertiaDegree p K)
  have hstep : ξ ^ (p ^ f) = ξ := by
    conv_lhs => rw [← Nat.sub_add_cancel h1f, pow_succ, hξ, one_mul]
  induction k with
  | zero => exact monomialPow_zero p K ξ
  | succ k ih => rw [monomialPow_succ, ih, hstep]

end MonomialPowAPI

section Lemma2_2

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]

/-- For any $x \in \mathcal{O}_K$ and $y \in \mathfrak{m}_K$,
$(x + y)^p - x^p \in \mathfrak{m}_K^2$. -/
theorem add_pow_prime_sub_pow_mem_maximalIdeal_sq {x y : 𝒪[K]} (hy : y ∈ 𝓂[K]) :
    (x + y) ^ p - x ^ p ∈ 𝓂[K] ^ 2 := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_mem : (p : 𝒪[K]) ∈ 𝓂[K] := TauCeti.residuePrime_mem_maximalIdeal K p
  have hsum : (x + y) ^ p - x ^ p =
      ∑ i ∈ Finset.range p, x ^ i * y ^ (p - i) * (p.choose i : 𝒪[K]) := by
    rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
      Nat.cast_one, mul_one, add_sub_cancel_right]
  rw [hsum]
  refine Ideal.sum_mem _ fun i hi ↦ ?_
  have hi_lt : i < p := Finset.mem_range.mp hi
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    exact Ideal.pow_le_pow_right hp2 (Ideal.pow_mem_pow hy p)
  · have hdvd : p ∣ p.choose i := hp_prime.dvd_choose_self hi0 hi_lt
    have hchoose : (p.choose i : 𝒪[K]) ∈ 𝓂[K] := by
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ hp_mem
    have hy_pow : y ^ (p - i) ∈ 𝓂[K] := by
      have h1 : 1 ≤ p - i := by omega
      simpa only [pow_one] using Ideal.pow_le_pow_right h1 (Ideal.pow_mem_pow hy (p - i))
    rw [pow_two]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hy_pow) hchoose

/-- For any $x \in \mathcal{O}_K$, $y \in \mathfrak{m}_K$, and $r \ge 1$,
$(x + y)^{p^r} - x^{p^r} \in \mathfrak{m}_K^2$. -/
theorem add_pow_prime_pow_sub_pow_mem_maximalIdeal_sq {x y : 𝒪[K]} (hy : y ∈ 𝓂[K])
    {r : ℕ} (hr : 1 ≤ r) :
    (x + y) ^ (p ^ r) - x ^ (p ^ r) ∈ 𝓂[K] ^ 2 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  induction s with
  | zero => simpa using add_pow_prime_sub_pow_mem_maximalIdeal_sq hy
  | succ s ih =>
    have hih : (x + y) ^ (p ^ (s + 1)) - x ^ (p ^ (s + 1)) ∈ 𝓂[K] ^ 2 := ih (by omega)
    set x' : 𝒪[K] := x ^ (p ^ (s + 1))
    set d : 𝒪[K] := (x + y) ^ (p ^ (s + 1)) - x'
    have hd_mem : d ∈ 𝓂[K] := by
      simpa only [pow_one] using (Ideal.pow_le_pow_right (by omega : 1 ≤ 2)) hih
    have hrew : (x + y) ^ (p ^ (s + 2)) - x ^ (p ^ (s + 2)) = (x' + d) ^ p - x' ^ p := by
      have hsum : x' + d = (x + y) ^ (p ^ (s + 1)) := by dsimp [d]; ring
      rw [pow_succ, pow_mul, pow_mul, hsum]
    rw [hrew]
    exact add_pow_prime_sub_pow_mem_maximalIdeal_sq hd_mem

/-- For every $x \in \mathcal{O}_K$, $x^{p^f} - x \in \mathfrak{m}_K$. -/
theorem monomialPow_one_sub_self_mem_maximalIdeal (x : 𝒪[K]) :
    x ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K) - x ∈ 𝓂[K] := by
  rw [← residue_eq_zero_iff, map_sub, map_pow, sub_eq_zero]
  let _instFin : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  have hcard : Fintype.card 𝓀[K] = p ^ TauCeti.inertiaDegree ℚ_[p] K := by
    rw [← Nat.card_eq_fintype_card, natCard_residueField_eq p K]
  rw [← hcard]
  exact FiniteField.pow_card (residue 𝒪[K] x)

/-- For all integers $m, n \ge 1$ and $x \in \mathcal{O}_K$,
$x^{p^{mf}} - x^{p^{nf}} \in \mathfrak{m}_K^2$. -/
theorem mono_lemma1_mem_maximalIdeal_sq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (x : 𝒪[K]) :
    x ^ (p ^ (m * TauCeti.inertiaDegree ℚ_[p] K)) -
      x ^ (p ^ (n * TauCeti.inertiaDegree ℚ_[p] K)) ∈ 𝓂[K] ^ 2 := by
  set f := TauCeti.inertiaDegree ℚ_[p] K
  have hf : 1 ≤ f := TauCeti.inertiaDegree_pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmf : 1 ≤ m * f := Nat.mul_pos hm hf
  have hnf : 1 ≤ n * f := Nat.mul_pos hn hf
  have hpmf : 2 ≤ p ^ (m * f) := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (m * f) := Nat.pow_le_pow_right (by omega) hmf
  have hpnf : 2 ≤ p ^ (n * f) := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (n * f) := Nat.pow_le_pow_right (by omega) hnf
  by_cases hx : x ∈ 𝓂[K]
  · refine Ideal.sub_mem _ ?_ ?_
    · exact Ideal.pow_le_pow_right hpmf (Ideal.pow_mem_pow hx _)
    · exact Ideal.pow_le_pow_right hpnf (Ideal.pow_mem_pow hx _)
  · obtain ⟨ξ, ⟨hξ_pow, hξ_dist⟩, -⟩ := lemma_2_1_unique_root_in_ball (p := p) hx
    let y : 𝒪[K] := x - ξ
    have hy : y ∈ 𝓂[K] := by
      rw [mem_maximalIdeal_iff_padicAbs_lt_one (p := p)]
      exact hξ_dist
    have hxy : x = ξ + y := by dsimp [y]; ring
    have hξ_m : (ξ : K) ^ (p ^ (m * f)) = (ξ : K) := by
      simpa only [monomialPow_def] using
        monomialPow_of_pow_prime_pow_sub_one (p := p) (K := K) (by exact_mod_cast hξ_pow) m
    have hξ_n : (ξ : K) ^ (p ^ (n * f)) = (ξ : K) := by
      simpa only [monomialPow_def] using
        monomialPow_of_pow_prime_pow_sub_one (p := p) (K := K) (by exact_mod_cast hξ_pow) n
    have hξ_eq : ξ ^ (p ^ (m * f)) = ξ ^ (p ^ (n * f)) :=
      Subtype.ext (by push_cast; exact hξ_m.trans hξ_n.symm)
    have hdm : (ξ + y) ^ (p ^ (m * f)) - ξ ^ (p ^ (m * f)) ∈ 𝓂[K] ^ 2 :=
      add_pow_prime_pow_sub_pow_mem_maximalIdeal_sq hy hmf
    have hdn : (ξ + y) ^ (p ^ (n * f)) - ξ ^ (p ^ (n * f)) ∈ 𝓂[K] ^ 2 :=
      add_pow_prime_pow_sub_pow_mem_maximalIdeal_sq hy hnf
    rw [hxy]
    have hsub : (ξ + y) ^ (p ^ (m * f)) - (ξ + y) ^ (p ^ (n * f)) =
        ((ξ + y) ^ (p ^ (m * f)) - ξ ^ (p ^ (m * f))) -
          ((ξ + y) ^ (p ^ (n * f)) - ξ ^ (p ^ (n * f))) := by
      rw [hξ_eq]; ring
    rw [hsub]
    exact Ideal.sub_mem _ hdm hdn

/-- For integers $m > n \ge 1$, a uniformizer $\pi \in K^\times$, and $x \in \mathcal{O}_K$,
$|M_m(x) - M_n(x)|_p < |\pi|_p$. -/
theorem mono_lemma1 {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m) {π : Kˣ}
    (hπ : TauCeti.IsUniformizer K π) {x : K} (hx : x ∈ 𝒪[K]) :
    padicAbs p K (monomialPow p K m x - monomialPow p K n x) < padicAbs p K (π : K) := by
  have hm : 1 ≤ m := by omega
  have hmem := mono_lemma1_mem_maximalIdeal_sq (p := p) hm hn ⟨x, hx⟩
  rw [mem_maximalIdeal_pow_iff_padicAbs_le_of_isUniformizer (p := p) hπ _ 2] at hmem
  have hπ_lt : padicAbs p K (π : K) ^ 2 < padicAbs p K (π : K) := by
    obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
    obtain ⟨hpos, hlt1⟩ := padicAbs_irreducible_pos_lt_one (p := p) hϖ
    rw [hϖπ] at hpos hlt1
    rw [sq]
    exact mul_lt_of_lt_one_right hpos hlt1
  have hcoe : ((⟨x, hx⟩ ^ (p ^ (m * TauCeti.inertiaDegree ℚ_[p] K)) -
      ⟨x, hx⟩ ^ (p ^ (n * TauCeti.inertiaDegree ℚ_[p] K)) : 𝒪[K]) : K) =
      monomialPow p K m x - monomialPow p K n x := by
    simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, monomialPow_def]
  rw [hcoe] at hmem
  exact hmem.trans_lt hπ_lt

end Lemma2_2

section Lemma2_3AndCorollary2_4

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]

/-- For $x, y \in \mathcal{O}_K$ with $|x - y|_p < 1$, the homogeneous sum
$\sum_{i=0}^{p^f - 1} M_k(x)^i M_k(y)^{p^f - 1 - i}$ factoring $M_{k+1}(x) - M_{k+1}(y)$
belongs to the maximal ideal $\mathfrak{m}_K$. -/
theorem mono_lemma2_factor_mem_maximalIdeal (k : ℕ) {x y : 𝒪[K]}
    (hxy : padicAbs p K ((x : K) - (y : K)) < 1) :
    ∑ i ∈ Finset.range (p ^ TauCeti.inertiaDegree ℚ_[p] K),
      (x ^ (p ^ (k * TauCeti.inertiaDegree ℚ_[p] K))) ^ i *
        (y ^ (p ^ (k * TauCeti.inertiaDegree ℚ_[p] K))) ^
          (p ^ TauCeti.inertiaDegree ℚ_[p] K - 1 - i) ∈ 𝓂[K] := by
  set f := TauCeti.inertiaDegree ℚ_[p] K
  have hf : 1 ≤ f := TauCeti.inertiaDegree_pos
  have hres_xy : residue 𝒪[K] x = residue 𝒪[K] y := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      mem_maximalIdeal_iff_padicAbs_lt_one (p := p)]
    exact hxy
  rw [← residue_eq_zero_iff, map_sum]
  set c : 𝓀[K] := (residue 𝒪[K] x) ^ (p ^ (k * f))
  have hterm : ∀ i ∈ Finset.range (p ^ f),
      residue 𝒪[K]
        ((x ^ (p ^ (k * f))) ^ i * (y ^ (p ^ (k * f))) ^ (p ^ f - 1 - i)) =
        c ^ (p ^ f - 1) := fun i hi ↦ by
    have hi_lt : i < p ^ f := Finset.mem_range.mp hi
    simp only [map_mul, map_pow, hres_xy, c]
    rw [← pow_add]
    congr 1
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hchar : CharP 𝓀[K] p := TauCeti.charP_residueField K p
  have hp0 : (p : 𝓀[K]) = 0 := CharP.cast_eq_zero 𝓀[K] p
  have hpf0 : ((p ^ f : ℕ) : 𝓀[K]) = 0 := by
    rw [Nat.cast_pow, hp0, zero_pow (by omega)]
  rw [hpf0, zero_mul]

/-- One-step Frobenius contraction bound: for a uniformizer $\pi \in K^\times$ and
$x, y \in \mathcal{O}_K$ with $|x - y|_p < 1$,
$|M_{k+1}(x) - M_{k+1}(y)|_p \le |\pi|_p |M_k(x) - M_k(y)|_p$. -/
theorem mono_lemma2_step (k : ℕ) {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {x y : K}
    (hx : x ∈ 𝒪[K]) (hy : y ∈ 𝒪[K]) (hxy : padicAbs p K (x - y) < 1) :
    padicAbs p K (monomialPow p K (k + 1) x - monomialPow p K (k + 1) y) ≤
      padicAbs p K (π : K) * padicAbs p K (monomialPow p K k x - monomialPow p K k y) := by
  set f := TauCeti.inertiaDegree ℚ_[p] K
  let x₀ : 𝒪[K] := ⟨x, hx⟩
  let y₀ : 𝒪[K] := ⟨y, hy⟩
  let S₀ : 𝒪[K] := ∑ i ∈ Finset.range (p ^ f),
    (x₀ ^ (p ^ (k * f))) ^ i * (y₀ ^ (p ^ (k * f))) ^ (p ^ f - 1 - i)
  have hS_mem : S₀ ∈ 𝓂[K] := mono_lemma2_factor_mem_maximalIdeal (p := p) k hxy
  have hS_le : padicAbs p K (S₀ : K) ≤ padicAbs p K (π : K) := by
    have := (mem_maximalIdeal_pow_iff_padicAbs_le_of_isUniformizer (p := p) hπ S₀ 1).mp
      (by simpa only [pow_one] using hS_mem)
    simpa only [pow_one] using this
  have hfac : monomialPow p K (k + 1) x - monomialPow p K (k + 1) y =
      (S₀ : K) * (monomialPow p K k x - monomialPow p K k y) := by
    rw [monomialPow_succ, monomialPow_succ]
    have hS_coe : (S₀ : K) = ∑ i ∈ Finset.range (p ^ f),
        (monomialPow p K k x) ^ i * (monomialPow p K k y) ^ (p ^ f - 1 - i) := by
      dsimp [S₀, x₀, y₀, monomialPow_def, f]
      push_cast
      rfl
    rw [hS_coe]
    exact (geom_sum₂_mul (monomialPow p K k x) (monomialPow p K k y) (p ^ f)).symm
  rw [hfac, padicAbs_mul]
  exact mul_le_mul_of_nonneg_right hS_le (padicAbs_nonneg _)

/-- Iterated Frobenius contraction bound: for a uniformizer $\pi \in K^\times$,
$x, y \in \mathcal{O}_K$ with $|x - y|_p < 1$, and any $k \in \mathbb{N}$,
$|M_k(x) - M_k(y)|_p \le |\pi|_p^k |x - y|_p$. -/
theorem mono_cor (k : ℕ) {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {x y : K}
    (hx : x ∈ 𝒪[K]) (hy : y ∈ 𝒪[K]) (hxy : padicAbs p K (x - y) < 1) :
    padicAbs p K (monomialPow p K k x - monomialPow p K k y) ≤
      padicAbs p K (π : K) ^ k * padicAbs p K (x - y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := mono_lemma2_step (p := p) k hπ hx hy hxy
    have hπ_nonneg : 0 ≤ padicAbs p K (π : K) := padicAbs_nonneg _
    calc padicAbs p K (monomialPow p K (k + 1) x - monomialPow p K (k + 1) y)
        ≤ padicAbs p K (π : K) * padicAbs p K (monomialPow p K k x - monomialPow p K k y) :=
          hstep
      _ ≤ padicAbs p K (π : K) * (padicAbs p K (π : K) ^ k * padicAbs p K (x - y)) :=
          mul_le_mul_of_nonneg_left ih hπ_nonneg
      _ = padicAbs p K (π : K) ^ (k + 1) * padicAbs p K (x - y) := by ring

/-- Non-strict Frobenius-monomial contraction chain: for $n < m$ and $x, y \in \mathcal{O}_K$
with $|x - y|_p < 1$, $|M_m(x) - M_m(y)|_p \le |M_n(x) - M_n(y)|_p \le |x - y|_p$. -/
theorem mono_lemma2_repaired {m n : ℕ} (hmn : n < m) {x y : K}
    (hx : x ∈ 𝒪[K]) (hy : y ∈ 𝒪[K]) (hxy : padicAbs p K (x - y) < 1) :
    padicAbs p K (monomialPow p K m x - monomialPow p K m y) ≤
      padicAbs p K (monomialPow p K n x - monomialPow p K n y) ∧
      padicAbs p K (monomialPow p K n x - monomialPow p K n y) ≤ padicAbs p K (x - y) := by
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hϖ_unif : TauCeti.IsUniformizer K (Units.mk0 (ϖ : K) fun h ↦ hϖ.ne_zero (Subtype.ext h)) :=
    (TauCeti.isUniformizer_iff_exists_irreducible K _).mpr ⟨ϖ, hϖ, rfl⟩
  obtain ⟨hϖ_pos, hϖ_lt⟩ := padicAbs_irreducible_pos_lt_one (p := p) hϖ
  set π : Kˣ := Units.mk0 (ϖ : K) fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hπ_lt : padicAbs p K (π : K) < 1 := hϖ_lt
  have hπ_pos : 0 < padicAbs p K (π : K) := hϖ_pos
  have h_mn : padicAbs p K (monomialPow p K m x - monomialPow p K m y) ≤
      padicAbs p K (monomialPow p K n x - monomialPow p K n y) := by
    have hx_n : monomialPow p K n x ∈ 𝒪[K] := monomialPow_mem_integerRing n hx
    have hy_n : monomialPow p K n y ∈ 𝒪[K] := monomialPow_mem_integerRing n hy
    have hcor_n : padicAbs p K (monomialPow p K n x - monomialPow p K n y) ≤
        padicAbs p K (π : K) ^ n * padicAbs p K (x - y) :=
      mono_cor (p := p) n hϖ_unif hx hy hxy
    have hπn_le : padicAbs p K (π : K) ^ n ≤ 1 := pow_le_one₀ hπ_pos.le hπ_lt.le
    have hxy_n : padicAbs p K (monomialPow p K n x - monomialPow p K n y) < 1 := by
      calc padicAbs p K (monomialPow p K n x - monomialPow p K n y)
          ≤ padicAbs p K (π : K) ^ n * padicAbs p K (x - y) := hcor_n
        _ ≤ 1 * padicAbs p K (x - y) := mul_le_mul_of_nonneg_right hπn_le (padicAbs_nonneg _)
        _ < 1 := by simpa using hxy
    have hrew : m = n + (m - n) := (Nat.add_sub_cancel' hmn.le).symm
    rw [hrew, monomialPow_add, monomialPow_add]
    have hcor_diff := mono_cor (p := p) (m - n) hϖ_unif hx_n hy_n hxy_n
    have hpow_le : padicAbs p K (π : K) ^ (m - n) ≤ 1 := pow_le_one₀ hπ_pos.le hπ_lt.le
    calc padicAbs p K (monomialPow p K (m - n) (monomialPow p K n x) -
            monomialPow p K (m - n) (monomialPow p K n y))
        ≤ padicAbs p K (π : K) ^ (m - n) *
            padicAbs p K (monomialPow p K n x - monomialPow p K n y) := hcor_diff
      _ ≤ 1 * padicAbs p K (monomialPow p K n x - monomialPow p K n y) :=
          mul_le_mul_of_nonneg_right hpow_le (padicAbs_nonneg _)
      _ = padicAbs p K (monomialPow p K n x - monomialPow p K n y) := one_mul _
  have h_n0 : padicAbs p K (monomialPow p K n x - monomialPow p K n y) ≤ padicAbs p K (x - y) := by
    have hcor_n := mono_cor (p := p) n hϖ_unif hx hy hxy
    have hpow_le : padicAbs p K (π : K) ^ n ≤ 1 := pow_le_one₀ hπ_pos.le hπ_lt.le
    calc padicAbs p K (monomialPow p K n x - monomialPow p K n y)
        ≤ padicAbs p K (π : K) ^ n * padicAbs p K (x - y) := hcor_n
      _ ≤ 1 * padicAbs p K (x - y) := mul_le_mul_of_nonneg_right hpow_le (padicAbs_nonneg _)
      _ = padicAbs p K (x - y) := one_mul _
  exact ⟨h_mn, h_n0⟩

/-- Strict Frobenius-monomial contraction chain under $M_n(x) \ne M_n(y)$: for integers
$m > n \ge 1$ and $x, y \in \mathcal{O}_K$ with $|x - y|_p < 1$ and $M_n(x) \ne M_n(y)$,
$|M_m(x) - M_m(y)|_p < |M_n(x) - M_n(y)|_p < |x - y|_p$. -/
theorem mono_lemma2_strict_of_ne {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m) {x y : K}
    (hx : x ∈ 𝒪[K]) (hy : y ∈ 𝒪[K]) (hxy : padicAbs p K (x - y) < 1)
    (hMn : monomialPow p K n x ≠ monomialPow p K n y) :
    padicAbs p K (monomialPow p K m x - monomialPow p K m y) <
      padicAbs p K (monomialPow p K n x - monomialPow p K n y) ∧
      padicAbs p K (monomialPow p K n x - monomialPow p K n y) < padicAbs p K (x - y) := by
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let π : Kˣ := Units.mk0 (ϖ : K) fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hπ : TauCeti.IsUniformizer K π :=
    (TauCeti.isUniformizer_iff_exists_irreducible K π).mpr ⟨ϖ, hϖ, rfl⟩
  obtain ⟨hπ_pos, hπ_lt⟩ := padicAbs_irreducible_pos_lt_one (p := p) hϖ
  have hne : x ≠ y := fun h ↦ hMn (by rw [h])
  have hxy_pos : 0 < padicAbs p K (x - y) :=
    (padicAbs_pos_iff (p := p)).mpr (sub_ne_zero.mpr hne)
  have hMn_pos : 0 < padicAbs p K (monomialPow p K n x - monomialPow p K n y) :=
    (padicAbs_pos_iff (p := p)).mpr (sub_ne_zero.mpr hMn)
  have hπn_lt : padicAbs p K (π : K) ^ n < 1 := pow_lt_one₀ hπ_pos.le hπ_lt (by omega)
  have hπmn_lt : padicAbs p K (π : K) ^ (m - n) < 1 := pow_lt_one₀ hπ_pos.le hπ_lt (by omega)
  have h_n0 : padicAbs p K (monomialPow p K n x - monomialPow p K n y) < padicAbs p K (x - y) := by
    calc padicAbs p K (monomialPow p K n x - monomialPow p K n y)
        ≤ padicAbs p K (π : K) ^ n * padicAbs p K (x - y) := mono_cor (p := p) n hπ hx hy hxy
      _ < 1 * padicAbs p K (x - y) := mul_lt_mul_of_pos_right hπn_lt hxy_pos
      _ = padicAbs p K (x - y) := one_mul _
  have hx_n : monomialPow p K n x ∈ 𝒪[K] := monomialPow_mem_integerRing n hx
  have hy_n : monomialPow p K n y ∈ 𝒪[K] := monomialPow_mem_integerRing n hy
  have hxy_n : padicAbs p K (monomialPow p K n x - monomialPow p K n y) < 1 := h_n0.trans hxy
  have hrew : m = n + (m - n) := (Nat.add_sub_cancel' hmn.le).symm
  have h_mn : padicAbs p K (monomialPow p K m x - monomialPow p K m y) <
      padicAbs p K (monomialPow p K n x - monomialPow p K n y) := by
    rw [hrew, monomialPow_add, monomialPow_add]
    calc padicAbs p K (monomialPow p K (m - n) (monomialPow p K n x) -
            monomialPow p K (m - n) (monomialPow p K n y))
        ≤ padicAbs p K (π : K) ^ (m - n) *
            padicAbs p K (monomialPow p K n x - monomialPow p K n y) :=
          mono_cor (p := p) (m - n) hπ hx_n hy_n hxy_n
      _ < 1 * padicAbs p K (monomialPow p K n x - monomialPow p K n y) :=
          mul_lt_mul_of_pos_right hπmn_lt hMn_pos
      _ = padicAbs p K (monomialPow p K n x - monomialPow p K n y) := one_mul _
  exact ⟨h_mn, h_n0⟩

/-- Necessary and sufficient condition for the strict Frobenius-monomial contraction chain:
for integers $m > n \ge 1$ and $x, y \in \mathcal{O}_K$ with $|x - y|_p < 1$,
$|M_m(x) - M_m(y)|_p < |M_n(x) - M_n(y)|_p < |x - y|_p$ holds if and only if
$M_n(x) \ne M_n(y)$. -/
theorem mono_lemma2_strict_iff {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m) {x y : K}
    (hx : x ∈ 𝒪[K]) (hy : y ∈ 𝒪[K]) (hxy : padicAbs p K (x - y) < 1) :
    (padicAbs p K (monomialPow p K m x - monomialPow p K m y) <
        padicAbs p K (monomialPow p K n x - monomialPow p K n y) ∧
      padicAbs p K (monomialPow p K n x - monomialPow p K n y) < padicAbs p K (x - y)) ↔
      monomialPow p K n x ≠ monomialPow p K n y := by
  refine ⟨fun ⟨hlt, _⟩ hEq ↦ ?_, mono_lemma2_strict_of_ne hn hmn hx hy hxy⟩
  rw [hEq, sub_self, padicAbs_zero] at hlt
  exact not_lt_of_ge (padicAbs_nonneg _) hlt

/-- For integers $m > n \ge 1$ and $x, y \in \mathcal{O}_K$ with $|x - y|_p < 1$,
$|(M_m(x) - M_n(x)) - (M_m(y) - M_n(y))|_p = |M_n(x) - M_n(y)|_p$. -/
theorem mono_lemma2_diff_eq {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m) {x y : K}
    (hx : x ∈ 𝒪[K]) (hy : y ∈ 𝒪[K]) (hxy : padicAbs p K (x - y) < 1) :
    padicAbs p K ((monomialPow p K m x - monomialPow p K n x) -
      (monomialPow p K m y - monomialPow p K n y)) =
      padicAbs p K (monomialPow p K n x - monomialPow p K n y) := by
  have hrew : (monomialPow p K m x - monomialPow p K n x) -
      (monomialPow p K m y - monomialPow p K n y) =
      (monomialPow p K n y - monomialPow p K n x) +
        (monomialPow p K m x - monomialPow p K m y) := by ring
  rw [hrew]
  by_cases hMn : monomialPow p K n x = monomialPow p K n y
  · have hrew_m : m = n + (m - n) := (Nat.add_sub_cancel' hmn.le).symm
    have hMm : monomialPow p K m x = monomialPow p K m y := by
      rw [hrew_m, monomialPow_add, monomialPow_add, hMn]
    simp [hMn, hMm]
  · have hlt := (mono_lemma2_strict_of_ne (p := p) hn hmn hx hy hxy hMn).1
    have hlt' : padicAbs p K (monomialPow p K m x - monomialPow p K m y) <
        padicAbs p K (monomialPow p K n y - monomialPow p K n x) := by
      simpa only [← neg_sub (monomialPow p K n x) (monomialPow p K n y), padicAbs_neg] using hlt
    rw [padicAbs_add_eq_left_of_lt (p := p) hlt', ← neg_sub (monomialPow p K n x), padicAbs_neg]

/-- For all $x, y \in \mathcal{O}_K$ with $|x - y|_p < 1$,
$|(M_1(x) - x) - (M_1(y) - y)|_p = |x - y|_p$. -/
theorem monomialPow_one_sub_id_padicAbs_eq {x y : K} (hx : x ∈ 𝒪[K]) (hy : y ∈ 𝒪[K])
    (hxy : padicAbs p K (x - y) < 1) :
    padicAbs p K ((monomialPow p K 1 x - x) - (monomialPow p K 1 y - y)) =
      padicAbs p K (x - y) := by
  by_cases heq : x = y
  · subst heq; simp
  · obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    let π : Kˣ := Units.mk0 (ϖ : K) fun h ↦ hϖ.ne_zero (Subtype.ext h)
    have hπ : TauCeti.IsUniformizer K π :=
      (TauCeti.isUniformizer_iff_exists_irreducible K π).mpr ⟨ϖ, hϖ, rfl⟩
    obtain ⟨_, hϖ_lt⟩ := padicAbs_irreducible_pos_lt_one (p := p) hϖ
    have hpos : 0 < padicAbs p K (x - y) :=
      (padicAbs_pos_iff (p := p)).mpr (sub_ne_zero.mpr heq)
    have hlt : padicAbs p K (monomialPow p K 1 x - monomialPow p K 1 y) <
        padicAbs p K (x - y) := by
      calc padicAbs p K (monomialPow p K 1 x - monomialPow p K 1 y)
          ≤ padicAbs p K (π : K) ^ 1 * padicAbs p K (x - y) :=
            mono_cor (p := p) 1 hπ hx hy hxy
        _ < 1 * padicAbs p K (x - y) := by
            rw [pow_one]; exact mul_lt_mul_of_pos_right hϖ_lt hpos
        _ = padicAbs p K (x - y) := one_mul _
    have hrew : (monomialPow p K 1 x - x) - (monomialPow p K 1 y - y) =
        (y - x) + (monomialPow p K 1 x - monomialPow p K 1 y) := by ring
    rw [hrew, padicAbs_add_eq_left_of_lt (p := p)
        (by simpa only [← neg_sub x y, padicAbs_neg] using hlt),
      ← neg_sub x y, padicAbs_neg]

/-- Concrete distinct-point counterexample in $K = \mathbb{Q}_2$ at $m = 2$, $n = 1$, $x = 1$,
$y = -1$: we have $x, y \in \mathbb{Z}_2$, $x \ne y$, and $|x - y|_2 = 1/2 < 1$, yet
$M_2(1) - M_2(-1) = 0 = M_1(1) - M_1(-1)$, so $|M_2(1) - M_2(-1)|_2 < |M_1(1) - M_1(-1)|_2$
fails. -/
theorem not_mono_lemma2_original_of_distinct :
    let _instSelf := finitePadicExtensionSelf 2
    let x : ℚ_[2] := 1
    let y : ℚ_[2] := -1
    x ∈ 𝒪[ℚ_[2]] ∧ y ∈ 𝒪[ℚ_[2]] ∧ x ≠ y ∧ padicAbs 2 ℚ_[2] (x - y) < 1 ∧
      ¬ (padicAbs 2 ℚ_[2] (monomialPow 2 ℚ_[2] 2 x - monomialPow 2 ℚ_[2] 2 y) <
        padicAbs 2 ℚ_[2] (monomialPow 2 ℚ_[2] 1 x - monomialPow 2 ℚ_[2] 1 y)) := by
  let _instSelf := finitePadicExtensionSelf 2
  have hx : (1 : ℚ_[2]) ∈ 𝒪[ℚ_[2]] := Subring.one_mem _
  have hy : (-1 : ℚ_[2]) ∈ 𝒪[ℚ_[2]] := Subring.neg_mem _ (Subring.one_mem _)
  have hne : (1 : ℚ_[2]) ≠ -1 := by
    intro h
    have h2 : (2 : ℚ_[2]) = 0 := by linear_combination h
    have : ((2 : ℕ) : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr two_ne_zero
    exact this h2
  have hxy : padicAbs 2 ℚ_[2] ((1 : ℚ_[2]) - (-1)) < 1 := by
    rw [show (1 : ℚ_[2]) - (-1) = ((2 : ℕ) : ℚ_[2]) by norm_num, padicAbs_natCast_prime]
    norm_num
  have hf : TauCeti.inertiaDegree ℚ_[2] ℚ_[2] = 1 := by
    have hc : Nat.card 𝓀[ℚ_[2]] = 2 ^ TauCeti.inertiaDegree ℚ_[2] ℚ_[2] :=
      natCard_residueField_eq 2 ℚ_[2]
    rw [Padic.natCard_residueField 2] at hc
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) (hc.symm.trans (pow_one 2).symm))
  have hm1 : monomialPow 2 ℚ_[2] 1 (-1 : ℚ_[2]) = 1 := by
    rw [monomialPow_def, hf, one_mul, pow_one]
    exact even_two.neg_one_pow
  have hm2 : monomialPow 2 ℚ_[2] 2 (-1 : ℚ_[2]) = 1 := by
    rw [monomialPow_def, hf, mul_one]
    exact Even.neg_one_pow (by decide)
  refine ⟨hx, hy, hne, hxy, ?_⟩
  rw [monomialPow_one_arg, monomialPow_one_arg, hm1, hm2, sub_self, padicAbs_zero]
  exact lt_irrefl 0

/-- The unguarded universal strict double inequality
$|M_m(x) - M_m(y)|_p < |M_n(x) - M_n(y)|_p < |x - y|_p$ for distinct $x, y \in \mathcal{O}_K$
with $|x - y|_p < 1$ is false for $K = \mathbb{Q}_2$, $m = 2$, $n = 1$. -/
theorem not_mono_lemma2_original :
    let _instSelf := finitePadicExtensionSelf 2
    ¬ (∀ x y : ℚ_[2], x ∈ 𝒪[ℚ_[2]] → y ∈ 𝒪[ℚ_[2]] → x ≠ y → padicAbs 2 ℚ_[2] (x - y) < 1 →
      padicAbs 2 ℚ_[2] (monomialPow 2 ℚ_[2] 2 x - monomialPow 2 ℚ_[2] 2 y) <
        padicAbs 2 ℚ_[2] (monomialPow 2 ℚ_[2] 1 x - monomialPow 2 ℚ_[2] 1 y) ∧
      padicAbs 2 ℚ_[2] (monomialPow 2 ℚ_[2] 1 x - monomialPow 2 ℚ_[2] 1 y) <
        padicAbs 2 ℚ_[2] (x - y)) := by
  let _instSelf := finitePadicExtensionSelf 2
  obtain ⟨hx, hy, hne, hxy, hnot⟩ := not_mono_lemma2_original_of_distinct
  exact fun h ↦ hnot (h 1 (-1) hx hy hne hxy).1

end Lemma2_3AndCorollary2_4

section Lemma2_5

private lemma frac_diff_identity {K : Type*} [Field K] {x y u v : K}
    (hu : 1 + u ≠ 0) (hv : 1 + v ≠ 0) :
    x / (1 + u) - y / (1 + v) = ((x - y) * (1 + u) + x * (v - u)) / ((1 + u) * (1 + v)) := by
  field_simp [hu, hv]
  ring

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]

/-- If $u \in \mathcal{O}_K$ lies in $\mathfrak{m}_K$, then $|1 + u|_p = 1$ (in particular
$1 + u \ne 0$). -/
theorem padicAbs_one_add_eq_one_of_mem_maximalIdeal {u : 𝒪[K]} (hu : u ∈ 𝓂[K]) :
    padicAbs p K (1 + (u : K)) = 1 := by
  have hu_lt : padicAbs p K (u : K) < 1 := (mem_maximalIdeal_iff_padicAbs_lt_one (p := p) u).mp hu
  rw [padicAbs_add_eq_left_of_lt (p := p) (by simpa only [padicAbs_one] using hu_lt), padicAbs_one]

private lemma padicAbs_div_one_add_sub_eq {x y u v : 𝒪[K]} (hu : u ∈ 𝓂[K]) (hv : v ∈ 𝓂[K]) :
    padicAbs p K ((x : K) / (1 + (u : K)) - (y : K) / (1 + (v : K))) =
      padicAbs p K (((x : K) - (y : K)) * (1 + (u : K)) + (x : K) * ((v : K) - (u : K))) := by
  have hu1 : padicAbs p K (1 + (u : K)) = 1 := padicAbs_one_add_eq_one_of_mem_maximalIdeal hu
  have hv1 : padicAbs p K (1 + (v : K)) = 1 := padicAbs_one_add_eq_one_of_mem_maximalIdeal hv
  have hu_ne : (1 : K) + (u : K) ≠ 0 :=
    (padicAbs_pos_iff (p := p)).mp (by rw [hu1]; exact zero_lt_one)
  have hv_ne : (1 : K) + (v : K) ≠ 0 :=
    (padicAbs_pos_iff (p := p)).mp (by rw [hv1]; exact zero_lt_one)
  rw [frac_diff_identity hu_ne hv_ne, padicAbs_div, padicAbs_mul, hu1, hv1, mul_one, div_one]

/-- Perturbed fraction upper bound: for $x, y \in \mathcal{O}_K$ and $u, v \in \mathfrak{m}_K$,
if $|u - v|_p \le |x - y|_p$ then $|x/(1+u) - y/(1+v)|_p \le |x - y|_p$. -/
theorem frac_lemma_le {x y u v : 𝒪[K]} (hu : u ∈ 𝓂[K]) (hv : v ∈ 𝓂[K])
    (huv : padicAbs p K ((u : K) - (v : K)) ≤ padicAbs p K ((x : K) - (y : K))) :
    padicAbs p K ((x : K) / (1 + (u : K)) - (y : K) / (1 + (v : K))) ≤
      padicAbs p K ((x : K) - (y : K)) := by
  have hu1 : padicAbs p K (1 + (u : K)) = 1 := padicAbs_one_add_eq_one_of_mem_maximalIdeal hu
  rw [padicAbs_div_one_add_sub_eq hu hv]
  refine (padicAbs_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [padicAbs_mul, hu1, mul_one]
  · rw [padicAbs_mul]
    have hx_le : padicAbs p K (x : K) ≤ 1 := (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp x.2
    have hvu : padicAbs p K ((v : K) - (u : K)) ≤ padicAbs p K ((x : K) - (y : K)) := by
      simpa only [← neg_sub (u : K) (v : K), padicAbs_neg] using huv
    calc padicAbs p K (x : K) * padicAbs p K ((v : K) - (u : K))
        ≤ 1 * padicAbs p K ((x : K) - (y : K)) :=
          mul_le_mul hx_le hvu (padicAbs_nonneg _) zero_le_one
      _ = padicAbs p K ((x : K) - (y : K)) := one_mul _

/-- Perturbed fraction norm equality: for $x, y \in \mathcal{O}_K$ and $u, v \in \mathfrak{m}_K$,
if $|u - v|_p < |x - y|_p$ then $|x/(1+u) - y/(1+v)|_p = |x - y|_p$. -/
theorem frac_lemma_eq {x y u v : 𝒪[K]} (hu : u ∈ 𝓂[K]) (hv : v ∈ 𝓂[K])
    (huv : padicAbs p K ((u : K) - (v : K)) < padicAbs p K ((x : K) - (y : K))) :
    padicAbs p K ((x : K) / (1 + (u : K)) - (y : K) / (1 + (v : K))) =
      padicAbs p K ((x : K) - (y : K)) := by
  have hu1 : padicAbs p K (1 + (u : K)) = 1 := padicAbs_one_add_eq_one_of_mem_maximalIdeal hu
  rw [padicAbs_div_one_add_sub_eq hu hv]
  have hx_le : padicAbs p K (x : K) ≤ 1 := (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp x.2
  have hvu : padicAbs p K ((v : K) - (u : K)) < padicAbs p K ((x : K) - (y : K)) := by
    simpa only [← neg_sub (u : K) (v : K), padicAbs_neg] using huv
  have hlt : padicAbs p K ((x : K) * ((v : K) - (u : K))) <
      padicAbs p K (((x : K) - (y : K)) * (1 + (u : K))) := by
    rw [padicAbs_mul, padicAbs_mul, hu1, mul_one]
    calc padicAbs p K (x : K) * padicAbs p K ((v : K) - (u : K))
        ≤ 1 * padicAbs p K ((v : K) - (u : K)) :=
          mul_le_mul_of_nonneg_right hx_le (padicAbs_nonneg _)
      _ < padicAbs p K ((x : K) - (y : K)) := by simpa only [one_mul] using hvu
  rw [padicAbs_add_eq_left_of_lt (p := p) hlt, padicAbs_mul, hu1, mul_one]

/-- Combined perturbed fraction bound and equality criterion for $x, y \in \mathcal{O}_K$ and
$u, v \in \mathfrak{m}_K$. -/
theorem frac_lemma {x y u v : 𝒪[K]} (hu : u ∈ 𝓂[K]) (hv : v ∈ 𝓂[K]) :
    (padicAbs p K ((u : K) - (v : K)) ≤ padicAbs p K ((x : K) - (y : K)) →
      padicAbs p K ((x : K) / (1 + (u : K)) - (y : K) / (1 + (v : K))) ≤
        padicAbs p K ((x : K) - (y : K))) ∧
    (padicAbs p K ((u : K) - (v : K)) < padicAbs p K ((x : K) - (y : K)) →
      padicAbs p K ((x : K) / (1 + (u : K)) - (y : K) / (1 + (v : K))) =
        padicAbs p K ((x : K) - (y : K))) :=
  ⟨frac_lemma_le hu hv, frac_lemma_eq hu hv⟩

/-- Maximal-ideal sharpening of the perturbed fraction bound: if $x \in \mathfrak{m}_K$,
$y \in \mathcal{O}_K$, and $u, v \in \mathfrak{m}_K$, then $|u - v|_p \le |x - y|_p$ implies the
exact equality $|x/(1+u) - y/(1+v)|_p = |x - y|_p$. -/
theorem frac_lemma_eq_of_mem_maximalIdeal {x y u v : 𝒪[K]} (hx : x ∈ 𝓂[K]) (hu : u ∈ 𝓂[K])
    (hv : v ∈ 𝓂[K])
    (huv : padicAbs p K ((u : K) - (v : K)) ≤ padicAbs p K ((x : K) - (y : K))) :
    padicAbs p K ((x : K) / (1 + (u : K)) - (y : K) / (1 + (v : K))) =
      padicAbs p K ((x : K) - (y : K)) := by
  by_cases hxy : (x : K) = (y : K)
  · have huv0 : padicAbs p K ((u : K) - (v : K)) ≤ 0 := by
      simpa only [hxy, sub_self, padicAbs_zero] using huv
    have huv_eq : (u : K) = (v : K) :=
      sub_eq_zero.mp ((padicAbs_eq_zero_iff (p := p)).mp
        (le_antisymm huv0 (padicAbs_nonneg _)))
    rw [hxy, huv_eq, sub_self, sub_self, padicAbs_zero]
  · have hxy_pos : 0 < padicAbs p K ((x : K) - (y : K)) :=
      (padicAbs_pos_iff (p := p)).mpr (sub_ne_zero.mpr hxy)
    have hu1 : padicAbs p K (1 + (u : K)) = 1 := padicAbs_one_add_eq_one_of_mem_maximalIdeal hu
    rw [padicAbs_div_one_add_sub_eq hu hv]
    have hx_lt : padicAbs p K (x : K) < 1 := (mem_maximalIdeal_iff_padicAbs_lt_one (p := p) x).mp hx
    have hvu : padicAbs p K ((v : K) - (u : K)) ≤ padicAbs p K ((x : K) - (y : K)) := by
      simpa only [← neg_sub (u : K) (v : K), padicAbs_neg] using huv
    have hlt : padicAbs p K ((x : K) * ((v : K) - (u : K))) <
        padicAbs p K (((x : K) - (y : K)) * (1 + (u : K))) := by
      rw [padicAbs_mul, padicAbs_mul, hu1, mul_one]
      calc padicAbs p K (x : K) * padicAbs p K ((v : K) - (u : K))
          ≤ padicAbs p K (x : K) * padicAbs p K ((x : K) - (y : K)) :=
            mul_le_mul_of_nonneg_left hvu (padicAbs_nonneg _)
        _ < 1 * padicAbs p K ((x : K) - (y : K)) :=
            mul_lt_mul_of_pos_right hx_lt hxy_pos
        _ = padicAbs p K ((x : K) - (y : K)) := one_mul _
    rw [padicAbs_add_eq_left_of_lt (p := p) hlt, padicAbs_mul, hu1, mul_one]

end Lemma2_5

end Papers.arxiv_2401_06314
