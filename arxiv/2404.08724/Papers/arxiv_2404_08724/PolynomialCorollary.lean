module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Monochromatic Polynomial
   sumset structures on $\mathbb{N}$: an ultrafilter proof", arXiv:2404.08724,
   https://arxiv.org/abs/2404.08724. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2404_08724.MainTheorem

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Int.Interval

/-!
# Polynomial Sumset Theorem (Lian--Xiao) as an Ultrafilter Corollary

Derives Theorem `\ref{1}` of `main.tex` (originally proved via
ergodic theory in Lian--Xiao, Theorem 1.6) directly from the Section 2 ultrafilter construction
in `Papers.arxiv_2404_08724.MainTheorem` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_08724.natDegree_pos_of_leadingCoeff_pos_of_coeff_zero`: any `P : ℤ[X]`
  with positive leading coefficient and zero constant term has `1 ≤ P.natDegree`.
- `Papers.arxiv_2404_08724.exists_lower_bound_eval_of_leadingCoeff_pos`: lower-bound growth
  of `P.eval` on `ℤ` when `0 < P.leadingCoeff` and `1 ≤ P.natDegree`.
- `Papers.arxiv_2404_08724.poly_eval_sdiff_posNat_finite`,
  `Papers.arxiv_2404_08724.poly_eval_image_posNat_infinite`: verification of the repaired
  Theorem `\ref{2}` hypotheses for `f x = P.eval x`.
- `Papers.arxiv_2404_08724.lianXiao_polynomial_sumset_posNat`,
  `Papers.arxiv_2404_08724.lianXiao_polynomial_sumset_pnat`,
  `Papers.arxiv_2404_08724.lianXiao_polynomial_sumset_nat`: monochromatic sumsets
  $B + P(C)$ with $B \subseteq P(\mathbb{N})$ on `posNat`, `ℕ+`, and `ℕ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.08724`, submitted
2024-04-12), Section 1 (`\label{1}`, lines 84--86, and lines 59, 88).

## Formalization Notes

None for Theorem `\ref{1}` itself: every `P : ℤ[X]` with positive leading coefficient and zero
constant term satisfies `1 ≤ P.natDegree`, so `P(ℕ⁺) \ ℕ⁺` is finite and `P(ℕ⁺)` is infinite,
satisfying the repaired hypotheses of Theorem `\ref{2}`.
-/

public section

namespace Papers.arxiv_2404_08724

open Filter Set
open scoped BigOperators Pointwise

section PolynomialGrowth

/-- Any integer polynomial with positive leading coefficient and zero constant term has degree at
least `1`. -/
theorem natDegree_pos_of_leadingCoeff_pos_of_coeff_zero {P : Polynomial ℤ}
    (hlead : 0 < P.leadingCoeff) (hconst : P.coeff 0 = 0) :
    1 ≤ P.natDegree := by
  by_contra hlt
  have hdeg : P.natDegree = 0 := by omega
  have hlc : P.leadingCoeff = P.coeff 0 := by
    rw [Polynomial.leadingCoeff, hdeg]
  omega

/-- If `P : ℤ[X]` has positive leading coefficient and degree `≥ 1`, then `P.eval z` grows to
`+∞` as `z → +∞`: for every `K : ℤ`, there exists `N ≥ 1` such that `K ≤ P.eval z` for all
`z ≥ N`. -/
theorem exists_lower_bound_eval_of_leadingCoeff_pos {P : Polynomial ℤ}
    (hlead : 0 < P.leadingCoeff) (hdeg : 1 ≤ P.natDegree) (K : ℤ) :
    ∃ N : ℤ, 1 ≤ N ∧ ∀ z : ℤ, N ≤ z → K ≤ P.eval z := by
  let d : ℕ := P.natDegree
  let M : ℤ := ∑ i ∈ Finset.range d, |P.coeff i|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let N : ℤ := max (M + max K 1) 1
  refine ⟨N, le_max_right _ _, fun z hz ↦ ?_⟩
  have hz1 : 1 ≤ z := le_trans (le_max_right _ _) hz
  have hz_pos : 0 < z := by omega
  have hzM : M + max K 1 ≤ z := le_trans (le_max_left _ _) hz
  have hpow_ge : 1 ≤ z ^ (d - 1) := one_le_pow₀ hz1
  have hpow_nonneg : 0 ≤ z ^ (d - 1) := by positivity
  have htail_bound : |∑ i ∈ Finset.range d, P.coeff i * z ^ i| ≤ M * z ^ (d - 1) := by
    calc |∑ i ∈ Finset.range d, P.coeff i * z ^ i|
        ≤ ∑ i ∈ Finset.range d, |P.coeff i * z ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range d, |P.coeff i| * z ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hz_pos.le i)]
      _ ≤ ∑ i ∈ Finset.range d, |P.coeff i| * z ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hid : i ≤ d - 1 := by
            have hi' : i < d := Finset.mem_range.mp hi
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hid) (abs_nonneg _)
      _ = M * z ^ (d - 1) := by rw [← Finset.sum_mul]
  have htail_ge : -(M * z ^ (d - 1)) ≤ ∑ i ∈ Finset.range d, P.coeff i * z ^ i := by
    have h := (abs_le.mp htail_bound).1
    exact h
  have hlead_ge : z * z ^ (d - 1) ≤ P.leadingCoeff * z ^ d := by
    have hpow_eq : z ^ d = z * z ^ (d - 1) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, pow_succ']
    rw [hpow_eq]
    have h1 : 1 ≤ P.leadingCoeff := hlead
    have hmul : 1 * (z * z ^ (d - 1)) ≤ P.leadingCoeff * (z * z ^ (d - 1)) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg hz_pos.le hpow_nonneg)
    simpa [mul_assoc] using hmul
  have heval_eq : P.eval z = P.leadingCoeff * z ^ d + ∑ i ∈ Finset.range d, P.coeff i * z ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have hK1 : max K 1 ≤ (z - M) * z ^ (d - 1) := by
    have hzM' : max K 1 ≤ z - M := by omega
    have hmax_nonneg : 0 ≤ max K 1 := le_trans (by norm_num) (le_max_right K 1)
    calc max K 1 = max K 1 * 1 := (mul_one _).symm
      _ ≤ max K 1 * z ^ (d - 1) := mul_le_mul_of_nonneg_left hpow_ge hmax_nonneg
      _ ≤ (z - M) * z ^ (d - 1) := mul_le_mul_of_nonneg_right hzM' hpow_nonneg
  calc K ≤ max K 1 := le_max_left K 1
    _ ≤ (z - M) * z ^ (d - 1) := hK1
    _ = z * z ^ (d - 1) + -(M * z ^ (d - 1)) := by ring
    _ ≤ P.leadingCoeff * z ^ d + ∑ i ∈ Finset.range d, P.coeff i * z ^ i :=
        add_le_add hlead_ge htail_ge
    _ = P.eval z := heval_eq.symm

/-- For `P : ℤ[X]` with `0 < P.leadingCoeff` and `1 ≤ P.natDegree`, the set
`P.eval '' posNat \ posNat` is finite. -/
theorem poly_eval_sdiff_posNat_finite {P : Polynomial ℤ}
    (hlead : 0 < P.leadingCoeff) (hdeg : 1 ≤ P.natDegree) :
    ((fun z : ℤ ↦ P.eval z) '' posNat \ posNat).Finite := by
  obtain ⟨N, _, hN⟩ := exists_lower_bound_eval_of_leadingCoeff_pos hlead hdeg 1
  have hsub : (fun z : ℤ ↦ P.eval z) '' posNat \ posNat ⊆
      (fun z : ℤ ↦ P.eval z) '' ((Finset.Icc (1 : ℤ) N : Finset ℤ) : Set ℤ) := by
    rintro _ ⟨⟨z, hzpos, rfl⟩, hnot⟩
    rw [mem_posNat_iff] at hzpos hnot
    have hzlt : z < N := by
      by_contra hge
      exact hnot (hN z (not_lt.mp hge))
    exact ⟨z, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, le_of_lt hzlt⟩), rfl⟩
  exact ((Finset.finite_toSet (Finset.Icc (1 : ℤ) N)).image _).subset hsub

/-- For `P : ℤ[X]` with `0 < P.leadingCoeff` and `1 ≤ P.natDegree`, `P.eval '' posNat` is
infinite. -/
theorem poly_eval_image_posNat_infinite {P : Polynomial ℤ}
    (hlead : 0 < P.leadingCoeff) (hdeg : 1 ≤ P.natDegree) :
    ((fun z : ℤ ↦ P.eval z) '' posNat).Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨N, hN1, hN⟩ := exists_lower_bound_eval_of_leadingCoeff_pos hlead hdeg (B + 1)
  have hmem : P.eval N ∈ (fun z : ℤ ↦ P.eval z) '' posNat :=
    ⟨N, mem_posNat_iff.mpr (by omega), rfl⟩
  have hle : P.eval N ≤ B := hB hmem
  have hge : B + 1 ≤ P.eval N := hN N le_rfl
  omega

end PolynomialGrowth

section LianXiaoTheorem

/-- **Theorem `\ref{1}` (`\cite[Theorem 1.6]{LX}`) on `posNat`**: for any finite coloring of
`posNat` and any `P : ℤ[X]` with positive leading coefficient and zero constant term, there exist
infinite subsets `B, C ⊆ posNat` with `B ⊆ P.eval '' posNat` such that `B + P.eval '' C` is
monochromatic. -/
theorem lianXiao_polynomial_sumset_posNat {κ : Type*} [Finite κ] (c : ℤ → κ)
    {P : Polynomial ℤ} (hlead : 0 < P.leadingCoeff) (hconst : P.coeff 0 = 0) :
    ∃ col : κ, ∃ B C : Set ℤ,
      B ⊆ posNat ∧ C ⊆ posNat ∧ B.Infinite ∧ C.Infinite ∧
      B ⊆ (fun z : ℤ ↦ P.eval z) '' posNat ∧
      B + (fun z : ℤ ↦ P.eval z) '' C ⊆ posNat ∩ {z : ℤ | c z = col} := by
  have hdeg : 1 ≤ P.natDegree := natDegree_pos_of_leadingCoeff_pos_of_coeff_zero hlead hconst
  have hsdiff : ((fun z : ℤ ↦ P.eval z) '' posNat \ posNat).Finite :=
    poly_eval_sdiff_posNat_finite hlead hdeg
  have himg_inf : ((fun z : ℤ ↦ P.eval z) '' posNat).Infinite :=
    poly_eval_image_posNat_infinite hlead hdeg
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  let Q : Fin r → Set ℤ := fun i ↦ posNat ∩ {z : ℤ | e (c z) = i}
  have hQeq : posNat = ⋃ i, Q i := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Q]
    exact ⟨fun hz ↦ ⟨e (c z), hz, rfl⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
  obtain ⟨i, B₀, C₀, hB₀_sub, hC₀_sub, _, hC₀_inf, hfB₀_sub, _, hfB₀_inf, _, hsum⟩ :=
    theorem2_of_image_infinite_of_sdiff_finite hsdiff himg_inf r Q hQeq
  refine ⟨e.symm i, (fun z : ℤ ↦ P.eval z) '' B₀, C₀, hfB₀_sub, hC₀_sub, hfB₀_inf, hC₀_inf,
    Set.image_mono hB₀_sub, ?_⟩
  intro z hz
  rcases hsum hz with ⟨hz_pos, hze⟩
  exact ⟨hz_pos, by simpa using congrArg e.symm hze⟩

/-- **Theorem `\ref{1}` (`\cite[Theorem 1.6]{LX}`) on `ℕ+`**: for every finite coloring `c : ℕ+ → κ`
and every `P : ℤ[X]` with positive leading coefficient and zero constant term, there exist
infinite subsets `B, C ⊆ ℕ+` with `B ⊆ P(ℕ+)` such that `B + P(C)` is monochromatic. -/
theorem lianXiao_polynomial_sumset_pnat {κ : Type*} [Finite κ] (c : ℕ+ → κ)
    {P : Polynomial ℤ} (hlead : 0 < P.leadingCoeff) (hconst : P.coeff 0 = 0) :
    ∃ col : κ, ∃ B C : Set ℕ+,
      B.Infinite ∧ C.Infinite ∧
      (∀ b ∈ B, ∃ n : ℕ+, P.eval (n : ℤ) = (b : ℤ)) ∧
      ∀ b ∈ B, ∀ k ∈ C, ∃ s : ℕ+, (s : ℤ) = (b : ℤ) + P.eval (k : ℤ) ∧ c s = col := by
  classical
  rcases isEmpty_or_nonempty κ with hEmp | ⟨⟨col₀⟩⟩
  · exfalso
    exact IsEmpty.false (c 1)
  · let cℤ : ℤ → κ := fun z ↦
      if hz : 0 < z then c ⟨z.toNat, by omega⟩ else col₀
    obtain ⟨col, Bℤ, Cℤ, hBsub, hCsub, hBinf, hCinf, hBpoly, hsum⟩ :=
      lianXiao_polynomial_sumset_posNat cℤ hlead hconst
    let B : Set ℕ+ := {b : ℕ+ | (b : ℤ) ∈ Bℤ}
    let C : Set ℕ+ := {k : ℕ+ | (k : ℤ) ∈ Cℤ}
    have hB_img : (fun b : ℕ+ ↦ (b : ℤ)) '' B = Bℤ := by
      ext z
      refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨b, hb, rfl⟩
        exact hb
      · have hzpos : 0 < z := mem_posNat_iff.mp (hBsub hz)
        refine ⟨⟨z.toNat, by omega⟩, ?_, ?_⟩
        · change (((⟨z.toNat, by omega⟩ : ℕ+) : ℤ)) ∈ Bℤ
          have heq : (((⟨z.toNat, by omega⟩ : ℕ+) : ℤ)) = z := by
            change ((z.toNat : ℕ) : ℤ) = z
            omega
          rwa [heq]
        · change ((z.toNat : ℕ) : ℤ) = z
          omega
    have hC_img : (fun k : ℕ+ ↦ (k : ℤ)) '' C = Cℤ := by
      ext z
      refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨k, hk, rfl⟩
        exact hk
      · have hzpos : 0 < z := mem_posNat_iff.mp (hCsub hz)
        refine ⟨⟨z.toNat, by omega⟩, ?_, ?_⟩
        · change (((⟨z.toNat, by omega⟩ : ℕ+) : ℤ)) ∈ Cℤ
          have heq : (((⟨z.toNat, by omega⟩ : ℕ+) : ℤ)) = z := by
            change ((z.toNat : ℕ) : ℤ) = z
            omega
          rwa [heq]
        · change ((z.toNat : ℕ) : ℤ) = z
          omega
    have hB_inf : B.Infinite := fun hfin ↦
      hBinf (hB_img ▸ hfin.image (fun b : ℕ+ ↦ (b : ℤ)))
    have hC_inf : C.Infinite := fun hfin ↦
      hCinf (hC_img ▸ hfin.image (fun k : ℕ+ ↦ (k : ℤ)))
    refine ⟨col, B, C, hB_inf, hC_inf, ?_, ?_⟩
    · intro b hb
      rcases hBpoly hb with ⟨z, hzpos, hzeq⟩
      have hz0 : 0 < z := mem_posNat_iff.mp hzpos
      let n : ℕ+ := ⟨z.toNat, by omega⟩
      have hn_eq : (n : ℤ) = z := by
        change ((z.toNat : ℕ) : ℤ) = z
        omega
      refine ⟨n, ?_⟩
      rw [hn_eq]
      exact hzeq
    · intro b hb k hk
      have hmem : (b : ℤ) + P.eval (k : ℤ) ∈ Bℤ + (fun z : ℤ ↦ P.eval z) '' Cℤ :=
        ⟨(b : ℤ), hb, P.eval (k : ℤ), ⟨(k : ℤ), hk, rfl⟩, rfl⟩
      rcases hsum hmem with ⟨hpos, hcol⟩
      have hz0 : 0 < (b : ℤ) + P.eval (k : ℤ) := mem_posNat_iff.mp hpos
      let s : ℕ+ := ⟨((b : ℤ) + P.eval (k : ℤ)).toNat, by omega⟩
      have hs_eq : (s : ℤ) = (b : ℤ) + P.eval (k : ℤ) := by
        change ((((b : ℤ) + P.eval (k : ℤ)).toNat : ℕ) : ℤ) = (b : ℤ) + P.eval (k : ℤ)
        omega
      refine ⟨s, hs_eq, ?_⟩
      have hcℤ : cℤ ((b : ℤ) + P.eval (k : ℤ)) = col := hcol
      simpa [cℤ, hz0, s] using hcℤ

/-- **Theorem `\ref{1}` (`\cite[Theorem 1.6]{LX}`) on `ℕ`**: for every finite coloring `c : ℕ → κ`
and every `P : ℤ[X]` with positive leading coefficient and zero constant term, there exist
infinite subsets `B, C ⊆ ℕ` of positive integers with `B ⊆ P(ℕ)` such that `B + P(C)` is
monochromatic. -/
theorem lianXiao_polynomial_sumset_nat {κ : Type*} [Finite κ] (c : ℕ → κ)
    {P : Polynomial ℤ} (hlead : 0 < P.leadingCoeff) (hconst : P.coeff 0 = 0) :
    ∃ col : κ, ∃ B C : Set ℕ,
      B.Infinite ∧ C.Infinite ∧
      (∀ b ∈ B, 0 < b ∧ ∃ n : ℕ, 0 < n ∧ P.eval (n : ℤ) = (b : ℤ)) ∧
      (∀ k ∈ C, 0 < k) ∧
      ∀ b ∈ B, ∀ k ∈ C, ∃ s : ℕ, (s : ℤ) = (b : ℤ) + P.eval (k : ℤ) ∧ c s = col := by
  let cPNat : ℕ+ → κ := fun n ↦ c (n : ℕ)
  obtain ⟨col, B₁, C₁, hB₁, hC₁, hpoly, hsum⟩ :=
    lianXiao_polynomial_sumset_pnat cPNat hlead hconst
  let B : Set ℕ := (fun n : ℕ+ ↦ (n : ℕ)) '' B₁
  let C : Set ℕ := (fun n : ℕ+ ↦ (n : ℕ)) '' C₁
  have hinj : Function.Injective (fun n : ℕ+ ↦ (n : ℕ)) := PNat.coe_injective
  refine ⟨col, B, C, hB₁.image hinj.injOn, hC₁.image hinj.injOn, ?_, ?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨n, hn⟩ := hpoly b hb
    exact ⟨b.pos, (n : ℕ), n.pos, hn⟩
  · rintro _ ⟨k, _, rfl⟩
    exact k.pos
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨k, hk, rfl⟩
    obtain ⟨s, hs_eq, hs_col⟩ := hsum b hb k hk
    exact ⟨(s : ℕ), hs_eq, hs_col⟩

end LianXiaoTheorem

end Papers.arxiv_2404_08724
