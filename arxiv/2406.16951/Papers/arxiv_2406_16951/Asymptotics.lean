module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkat Murali, Sithembele Nkonkobe,
   "Extended Equivalence of Fuzzy Sets", arXiv:2406.16951 (v1),
   https://arxiv.org/abs/2406.16951. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import «Papers».arxiv_2406_16951.Defs

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Fractional Power Series and Hsu–Shiue Asymptotics for Generalized Stirling Brackets

This module formalizes the fractional-power formal power series framework and Hsu–Shiue asymptotic
expansion from Section 4 (`\section{Asymptotics}`, lines 272–294 and 306–308) of Venkat Murali and
Sithembele Nkonkobe, *Extended Equivalence of Fuzzy Sets* (`arXiv:2406.16951v1`), proved under
standard Lean axioms:

- Fractional powers $\tau(X)^\beta$ of formal power series with constant term $1$ and generalized
  Stirling brackets `stirlingBracket` (`fpsFracPow`, `stirlingBracket_zero`,
  `fpsFracPow_mul_exp`, `coeff_fpsFracPow_mul_exp`).
- Partition weights $W(n, j)$ over `Nat.Partition n` (`partitionWeight`,
  `partitionWeight_eq_zero_of_pos_of_le`), exact falling-factorial decompositions
  (`stirlingBracket_mul_eq_sum_descPochhammer`, `stirlingBracket_mul_div_descPochhammer`), and the
  general Hsu–Shiue asymptotic expansion (`stirlingBracket_asymptotic_expansion`,
  `stirlingBracket_asymptotic_expansion_of_le`; `\label{theorem:30}`).

## Main declarations

- `fpsFracPow`, `stirlingBracket`, `stirlingBracket_zero`, `fpsFracPow_mul_exp`,
  `coeff_fpsFracPow_mul_exp`.
- `partitionWeight`, `partitionWeight_eq_zero_of_pos_of_le`,
  `stirlingBracket_mul_eq_sum_descPochhammer`, `stirlingBracket_mul_div_descPochhammer`,
  `stirlingBracket_asymptotic_expansion`, `stirlingBracket_asymptotic_expansion_of_le`.

## Source correspondence

Source file: `document3.tex` (`\section{Asymptotics}`,
lines 272–294 and 306–308):

- Lines 272–278: `fpsFracPow`, `stirlingBracket`, `stirlingBracket_zero`, `fpsFracPow_mul_exp`,
  `coeff_fpsFracPow_mul_exp`.
- Line 280 & `\label{equation:200}` (lines 306–308): `partitionWeight`,
  `partitionWeight_eq_zero_of_pos_of_le`.
- `\label{theorem:30}` (lines 283–294): `stirlingBracket_mul_eq_sum_descPochhammer`,
  `stirlingBracket_mul_div_descPochhammer`, `stirlingBracket_asymptotic_expansion`,
  `stirlingBracket_asymptotic_expansion_of_le`.
-/

public section

namespace Papers.arxiv_2406_16951

/-! ### Fractional powers of formal power series -/

section FractionalPowers

/-- Fractional power $\tau(X)^\beta = \sum_{n=0}^{\infty} \binom{\beta}{n} (\tau(X) - 1)^n$ of a
formal power series $\tau \in \mathbb{C}\llbracket X \rrbracket$. -/
@[expose] noncomputable def fpsFracPow (τ : PowerSeries ℂ) (β : ℂ) : PowerSeries ℂ :=
  (PowerSeries.binomialSeries ℂ β).subst (τ - 1)

/-- Definitional unfolding of `fpsFracPow`. -/
theorem fpsFracPow_def (τ : PowerSeries ℂ) (β : ℂ) :
    fpsFracPow τ β = (PowerSeries.binomialSeries ℂ β).subst (τ - 1) :=
  rfl

/-- Constant term of `fpsFracPow τ β` when `PowerSeries.constantCoeff τ = 1`. -/
@[simp]
theorem constantCoeff_fpsFracPow {τ : PowerSeries ℂ} (hτ : PowerSeries.constantCoeff τ = 1)
    (β : ℂ) :
    PowerSeries.constantCoeff (fpsFracPow τ β) = 1 := by
  have h0 : MvPowerSeries.constantCoeff (τ - 1) = 0 := by
    rw [← PowerSeries.constantCoeff_eq]
    simp [hτ]
  rw [fpsFracPow_def, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0,
    PowerSeries.binomialSeries_constantCoeff, map_one]

/-- First power identity `fpsFracPow τ 1 = τ` when `PowerSeries.constantCoeff τ = 1`. -/
@[simp]
theorem fpsFracPow_one {τ : PowerSeries ℂ} (hτ : PowerSeries.constantCoeff τ = 1) :
    fpsFracPow τ 1 = τ := by
  have hsub : PowerSeries.HasSubst (τ - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hτ])
  have hone : (1 : ℂ) = ((1 : ℕ) : ℂ) := by norm_num
  rw [fpsFracPow_def, hone, PowerSeries.binomialSeries_nat, pow_one,
    PowerSeries.subst_add hsub, ← PowerSeries.coe_substAlgHom hsub, map_one,
    PowerSeries.substAlgHom_X, add_sub_cancel]

/-- Generalized Stirling bracket ${\beta \brace n} = [X^n]\, \tau(X)^\beta$ (`document3.tex`
lines 275–276). -/
@[expose] noncomputable def stirlingBracket (τ : PowerSeries ℂ) (β : ℂ) (n : ℕ) : ℂ :=
  PowerSeries.coeff n (fpsFracPow τ β)

/-- Definitional unfolding of `stirlingBracket`. -/
theorem stirlingBracket_def (τ : PowerSeries ℂ) (β : ℂ) (n : ℕ) :
    stirlingBracket τ β n = PowerSeries.coeff n (fpsFracPow τ β) :=
  rfl

/-- Base value ${\beta \brace 0} = 1$ when `PowerSeries.constantCoeff τ = 1`. -/
@[simp]
theorem stirlingBracket_zero {τ : PowerSeries ℂ} (hτ : PowerSeries.constantCoeff τ = 1) (β : ℂ) :
    stirlingBracket τ β 0 = 1 := by
  rw [stirlingBracket_def, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_fpsFracPow hτ]

/-- Exponent-$1$ value ${1 \brace n} = [X^n]\, \tau(X)$ when `PowerSeries.constantCoeff τ = 1`. -/
@[simp]
theorem stirlingBracket_one_exp {τ : PowerSeries ℂ} (hτ : PowerSeries.constantCoeff τ = 1) (n : ℕ) :
    stirlingBracket τ 1 n = PowerSeries.coeff n τ := by
  rw [stirlingBracket_def, fpsFracPow_one hτ]

/-- Universal composition identity $(1 + X)^\varepsilon \circ ((1 + X)^\beta - 1) =
(1 + X)^{\beta \varepsilon}$ for `PowerSeries.binomialSeries ℂ`. -/
private lemma subst_binomialSeries_sub_one (β ε : ℂ) :
    (PowerSeries.binomialSeries ℂ ε).subst (PowerSeries.binomialSeries ℂ β - 1) =
      PowerSeries.binomialSeries ℂ (β * ε) := by
  have hlog : PowerSeries.HasSubst (PowerSeries.C β * PowerSeries.log ℂ) :=
    PowerSeries.HasSubst.log.mul_right
  have hexp : PowerSeries.HasSubst (PowerSeries.exp ℂ - 1 : PowerSeries ℂ) :=
    PowerSeries.HasSubst.exp_sub_one
  have h := congrArg (fun f : PowerSeries ℂ ↦
      PowerSeries.subst (PowerSeries.C β * PowerSeries.log ℂ) f)
    (PowerSeries.subst_binomialSeries_exp_sub_one (R := ℂ) ε)
  rw [PowerSeries.subst_comp_subst_apply hexp hlog, PowerSeries.subst_sub hlog,
    ← PowerSeries.coe_substAlgHom hlog, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_exp_C_mul_log] at h
  rw [h, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' ε) hlog,
    PowerSeries.subst_smul hlog, PowerSeries.subst_X hlog, PowerSeries.smul_eq_C_mul,
    ← mul_assoc, ← map_mul, mul_comm ε β, PowerSeries.subst_exp_C_mul_log]

/-- Multiplicative exponent law $(\tau(X)^\beta)^\varepsilon = \tau(X)^{\beta \varepsilon}$ for
formal power series with constant term $1$. -/
theorem fpsFracPow_mul_exp {τ : PowerSeries ℂ} (hτ : PowerSeries.constantCoeff τ = 1)
    (β ε : ℂ) :
    fpsFracPow (fpsFracPow τ β) ε = fpsFracPow τ (β * ε) := by
  have hsub1 : PowerSeries.HasSubst (PowerSeries.binomialSeries ℂ β - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hsub2 : PowerSeries.HasSubst (τ - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hτ])
  have hdiff : fpsFracPow τ β - 1 = (PowerSeries.binomialSeries ℂ β - 1).subst (τ - 1) := by
    rw [fpsFracPow_def, PowerSeries.subst_sub hsub2, ← PowerSeries.coe_substAlgHom hsub2, map_one]
  rw [fpsFracPow_def, hdiff, ← PowerSeries.subst_comp_subst_apply hsub1 hsub2,
    subst_binomialSeries_sub_one, fpsFracPow_def]

/-- Coefficient form $[X^n]\, (\tau(X)^\beta)^\varepsilon = {\beta \varepsilon \brace n}$ of the
multiplicative exponent law. -/
theorem coeff_fpsFracPow_mul_exp {τ : PowerSeries ℂ} (hτ : PowerSeries.constantCoeff τ = 1)
    (β ε : ℂ) (n : ℕ) :
    PowerSeries.coeff n (fpsFracPow (fpsFracPow τ β) ε) = stirlingBracket τ (β * ε) n := by
  rw [fpsFracPow_mul_exp hτ, stirlingBracket_def]

end FractionalPowers

/-! ### Partition weights and exact falling-factorial decomposition -/

section PartitionWeightsAndDecomposition

/-- Partition weight $W(n, j) = \sum_{\lambda \vdash n,\, |\lambda| = n - j}
\prod_{i=1}^{n} \frac{a_i^{k_i}}{k_i!}$, where $k_i$ is the multiplicity of part $i$ in
$\lambda$ (`document3.tex` lines 280 and 306–308). -/
@[expose] noncomputable def partitionWeight (a : ℕ → ℂ) (n j : ℕ) : ℂ :=
  ∑ lam ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ p.parts.card = n - j),
    ∏ i ∈ Finset.Icc 1 n,
      (a i ^ (lam.parts.count i)) / ((lam.parts.count i).factorial : ℂ)

/-- Definitional unfolding of `partitionWeight`. -/
theorem partitionWeight_def (a : ℕ → ℂ) (n j : ℕ) :
    partitionWeight a n j =
      ∑ lam ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ p.parts.card = n - j),
        ∏ i ∈ Finset.Icc 1 n,
          (a i ^ (lam.parts.count i)) / ((lam.parts.count i).factorial : ℂ) :=
  rfl

/-- For $0 < n \le j$, no partition of $n$ has $n - j = 0$ parts, so `partitionWeight a n j = 0`. -/
theorem partitionWeight_eq_zero_of_pos_of_le {a : ℕ → ℂ} {n j : ℕ} (hn : 0 < n) (h : n ≤ j) :
    partitionWeight a n j = 0 := by
  rw [partitionWeight_def]
  have hsub : n - j = 0 := Nat.sub_eq_zero_of_le h
  rw [Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
  intro p _ hp
  rw [hsub, Multiset.card_eq_zero] at hp
  have hsum := p.parts_sum
  rw [hp, Multiset.sum_zero] at hsum
  omega

/-- Powers of two formal power series with matching coefficients up to degree $n$ have matching
coefficients up to degree $n$. -/
private lemma coeff_pow_eq_of_forall_le {f g : PowerSeries ℂ} {n : ℕ}
    (hfg : ∀ m ≤ n, PowerSeries.coeff m f = PowerSeries.coeff m g) (d : ℕ) :
    ∀ m ≤ n, PowerSeries.coeff m (f ^ d) = PowerSeries.coeff m (g ^ d) := by
  induction d with
  | zero =>
    intro m _
    simp
  | succ d ih =>
    intro m hm
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab1 : ab.1 ≤ m := by
      have := Finset.mem_antidiagonal.mp hab
      omega
    have hab2 : ab.2 ≤ m := by
      have := Finset.mem_antidiagonal.mp hab
      omega
    rw [ih ab.1 (hab1.trans hm), hfg ab.2 (hab2.trans hm)]

/-- Polynomial truncation of `f` to degrees `1..n` agrees with `f` up to degree `n` when
`PowerSeries.constantCoeff f = 0`. -/
private lemma coeff_trunc_eq_of_le {f : PowerSeries ℂ} (hf0 : PowerSeries.constantCoeff f = 0)
    (n : ℕ) :
    ∀ m ≤ n, PowerSeries.coeff m
      (∑ i ∈ Finset.Icc 1 n, PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i) =
      PowerSeries.coeff m f := by
  intro m hm
  rw [map_sum]
  simp_rw [PowerSeries.coeff_C_mul_X_pow]
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : PowerSeries.coeff 0 f = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hf0
    rw [h0, Finset.sum_eq_zero]
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    simp [Nat.ne_of_lt hi1]
  · have hmem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, hm⟩
    rw [Finset.sum_eq_single m]
    · simp
    · intro i _ him
      simp [him.symm]
    · intro hnot
      exact False.elim (hnot hmem)

/-- Coefficient of $X^n$ in a product $\prod_{i \in s} (C(a_i) X^i)^{k_i}$. -/
private lemma coeff_prod_C_mul_X_pow_pow (s : Finset ℕ) (a : ℕ → ℂ) (k : ℕ → ℕ) (n : ℕ) :
    PowerSeries.coeff n
      (∏ i ∈ s, (PowerSeries.C (a i) * (PowerSeries.X : PowerSeries ℂ) ^ i) ^ (k i)) =
      if ∑ i ∈ s, i * k i = n then ∏ i ∈ s, a i ^ (k i) else 0 := by
  have hprod : (∏ i ∈ s, (PowerSeries.C (a i) * (PowerSeries.X : PowerSeries ℂ) ^ i) ^ (k i)) =
      PowerSeries.C (∏ i ∈ s, a i ^ (k i)) *
        (PowerSeries.X : PowerSeries ℂ) ^ (∑ i ∈ s, i * k i) := by
    calc
      (∏ i ∈ s, (PowerSeries.C (a i) * (PowerSeries.X : PowerSeries ℂ) ^ i) ^ (k i))
          = (∏ i ∈ s, PowerSeries.C (a i ^ (k i))) *
              ∏ i ∈ s, (PowerSeries.X : PowerSeries ℂ) ^ (i * k i) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [mul_pow, ← map_pow, ← pow_mul]
      _ = PowerSeries.C (∏ i ∈ s, a i ^ (k i)) *
            (PowerSeries.X : PowerSeries ℂ) ^ (∑ i ∈ s, i * k i) := by
          rw [map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, PowerSeries.coeff_C_mul_X_pow]
  simp only [eq_comm]

/-- Multinomial expansion of $\frac{1}{d!} [X^n]\, f^d$ in terms of `Nat.Partition n` for
`PowerSeries.constantCoeff f = 0`. -/
private lemma inv_factorial_mul_coeff_pow_eq_partition_sum {f : PowerSeries ℂ}
    (hf0 : PowerSeries.constantCoeff f = 0) (n d : ℕ) :
    (1 / (d.factorial : ℂ)) * PowerSeries.coeff n (f ^ d) =
      ∑ lam ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ p.parts.card = d),
        ∏ i ∈ Finset.Icc 1 n,
          (PowerSeries.coeff i f ^ (lam.parts.count i)) / ((lam.parts.count i).factorial : ℂ) := by
  let s : Finset ℕ := Finset.Icc 1 n
  let a : ℕ → ℂ := fun i ↦ PowerSeries.coeff i f
  let P : PowerSeries ℂ := ∑ i ∈ s, PowerSeries.C (a i) * PowerSeries.X ^ i
  have htrunc : PowerSeries.coeff n (f ^ d) = PowerSeries.coeff n (P ^ d) :=
    (coeff_pow_eq_of_forall_le (coeff_trunc_eq_of_le hf0 n) d n le_rfl).symm
  rw [htrunc]
  dsimp only [P]
  rw [Finset.sum_pow_eq_sum_piAntidiag_of_commute s
      (fun i ↦ PowerSeries.C (a i) * PowerSeries.X ^ i)
      (fun _ _ _ _ _ ↦ Commute.all _ _) d,
    map_sum, Finset.mul_sum]
  have hterm (k : ℕ → ℕ) (hk : k ∈ Finset.piAntidiag s d) :
      (1 / (d.factorial : ℂ)) *
        PowerSeries.coeff n ((Nat.multinomial s k : PowerSeries ℂ) *
          s.noncommProd (fun i ↦ (PowerSeries.C (a i) * PowerSeries.X ^ i) ^ (k i))
            (fun _ _ _ _ _ ↦ Commute.all _ _)) =
        if ∑ i ∈ s, i * k i = n then
          ∏ i ∈ s, (a i ^ (k i)) / ((k i).factorial : ℂ)
        else 0 := by
    rw [Finset.noncommProd_eq_prod, ← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul,
      coeff_prod_C_mul_X_pow_pow, mul_ite, mul_zero]
    split_ifs with hsum_eq
    · have hsum_d : ∑ i ∈ s, k i = d := (Finset.mem_piAntidiag.mp hk).1
      have hmspec := Nat.multinomial_spec s k
      rw [hsum_d] at hmspec
      have hmspec_c : (∏ i ∈ s, ((k i).factorial : ℂ)) * (Nat.multinomial s k : ℂ) =
          (d.factorial : ℂ) := by
        exact_mod_cast hmspec
      have hd0 : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hprod0 : (∏ i ∈ s, ((k i).factorial : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k i))
      rw [Finset.prod_div_distrib]
      field_simp [hd0, hprod0]
      rw [← hmspec_c]
      ring
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun k : ℕ → ℕ ↦
      if hk : ∑ i ∈ s, i * k i = n then
        { parts := ∑ i ∈ s, Multiset.replicate (k i) i
          parts_pos := by
            intro m hm
            rw [Multiset.mem_sum] at hm
            obtain ⟨i, hi, hm'⟩ := hm
            rw [Multiset.eq_of_mem_replicate hm']
            exact (Finset.mem_Icc.mp hi).1
          parts_sum := by
            rw [Multiset.sum_sum]
            simp_rw [Multiset.sum_replicate, smul_eq_mul, mul_comm _ (_ : ℕ)]
            exact hk }
      else default)
    (fun p : Nat.Partition n ↦ fun i : ℕ ↦ p.parts.count i)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    rw [dite_eq_left hk.2, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Multiset.card_sum]
    simp_rw [Multiset.card_replicate]
    exact (Finset.mem_piAntidiag.mp hk.1).1
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hsupp : p.parts.toFinset ⊆ s := by
        intro i hi
        rw [Multiset.mem_toFinset] at hi
        exact Finset.mem_Icc.mpr ⟨p.parts_pos hi, p.le_of_mem_parts hi⟩
      rw [← Finset.sum_subset hsupp (fun i _ hi ↦ Multiset.count_eq_zero_of_notMem
        (by simpa [Multiset.mem_toFinset] using hi)),
        Multiset.toFinset_sum_count_eq]
      exact hp.2
    · intro i hi
      by_contra hnot
      exact hi (Multiset.count_eq_zero.mpr fun hmem ↦
        hnot (Finset.mem_Icc.mpr ⟨p.parts_pos hmem, p.le_of_mem_parts hmem⟩))
    · have hsupp : p.parts.toFinset ⊆ s := by
        intro i hi
        rw [Multiset.mem_toFinset] at hi
        exact Finset.mem_Icc.mpr ⟨p.parts_pos hi, p.le_of_mem_parts hi⟩
      have hsum : ∑ i ∈ s, i * p.parts.count i = ∑ i ∈ s, p.parts.count i * i := by
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm i _
      rw [hsum, ← Finset.sum_subset hsupp (fun i _ hi ↦ by
        rw [Multiset.count_eq_zero_of_notMem (by simpa [Multiset.mem_toFinset] using hi),
          zero_mul])]
      simp only [← smul_eq_mul, ← Finset.sum_multiset_count]
      exact p.parts_sum
  · intro k hk
    rw [Finset.mem_filter] at hk
    rw [dite_eq_left hk.2]
    ext i
    rw [Multiset.count_sum']
    by_cases his : i ∈ s
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Multiset.count_replicate, hji]
      · intro hnot
        exact False.elim (hnot his)
    · have hki0 : k i = 0 :=
        by_contra fun hne ↦ his ((Finset.mem_piAntidiag.mp hk.1).2 i hne)
      rw [hki0, Finset.sum_eq_zero]
      intro j hjs
      have hji : j ≠ i := fun h ↦ his (h ▸ hjs)
      simp [Multiset.count_replicate, hji]
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hsum_eq : ∑ i ∈ s, i * p.parts.count i = n := by
      have hsupp : p.parts.toFinset ⊆ s := by
        intro i hi
        rw [Multiset.mem_toFinset] at hi
        exact Finset.mem_Icc.mpr ⟨p.parts_pos hi, p.le_of_mem_parts hi⟩
      have hsum : ∑ i ∈ s, i * p.parts.count i = ∑ i ∈ s, p.parts.count i * i := by
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm i _
      rw [hsum, ← Finset.sum_subset hsupp (fun i _ hi ↦ by
        rw [Multiset.count_eq_zero_of_notMem (by simpa [Multiset.mem_toFinset] using hi),
          zero_mul])]
      simp only [← smul_eq_mul, ← Finset.sum_multiset_count]
      exact p.parts_sum
    rw [dite_eq_left hsum_eq]
    ext m
    rw [Multiset.count_sum']
    by_cases hms : m ∈ s
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm
        simp [Multiset.count_replicate, hjm]
      · intro hnot
        exact False.elim (hnot hms)
    · have hzero : p.parts.count m = 0 := by
        apply Multiset.count_eq_zero_of_notMem
        intro hmem
        exact hms (Finset.mem_Icc.mpr ⟨p.parts_pos hmem, p.le_of_mem_parts hmem⟩)
      rw [hzero, Finset.sum_eq_zero]
      intro j hjs
      have hjm : j ≠ m := fun h ↦ hms (h ▸ hjs)
      simp [Multiset.count_replicate, hjm]
  · intro k hk
    rw [Finset.mem_filter] at hk
    rw [dite_eq_left hk.2]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hcnt : (∑ j ∈ s, Multiset.replicate (k j) j).count i = k i := by
      rw [Multiset.count_sum', Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Multiset.count_replicate, hji]
      · intro hnot
        exact False.elim (hnot hi)
    rw [hcnt]

/-- Exact finite falling-factorial decomposition
${\beta \varepsilon \brace n} = \sum_{j=0}^{n} (\varepsilon)_{n-j} W(n, j)$ for any formal power
series $\tau$ with constant term $1$. -/
theorem stirlingBracket_mul_eq_sum_descPochhammer {τ : PowerSeries ℂ}
    (hτ : PowerSeries.constantCoeff τ = 1) (β ε : ℂ) (n : ℕ) :
    stirlingBracket τ (β * ε) n =
      ∑ j ∈ Finset.range (n + 1),
        (descPochhammer ℂ (n - j)).eval ε * partitionWeight (stirlingBracket τ β) n j := by
  let f : PowerSeries ℂ := fpsFracPow τ β - 1
  have hf0 : PowerSeries.constantCoeff f = 0 := by
    simp [f, constantCoeff_fpsFracPow hτ]
  have hsub : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  rw [← coeff_fpsFracPow_mul_exp hτ β ε n, fpsFracPow_def]
  change PowerSeries.coeff n ((PowerSeries.binomialSeries ℂ ε).subst f) = _
  rw [PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, PowerSeries.coeff_binomialSeries_eq_descPochhammer]
    simp only [Nat.add_sub_cancel, map_div₀, map_one, map_natCast]
    rw [mul_comm (1 / _), mul_assoc,
      inv_factorial_mul_coeff_pow_eq_partition_sum hf0 n (n - j), partitionWeight_def]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hcoeff : PowerSeries.coeff i f = stirlingBracket τ β i := by
      simp [f, stirlingBracket_def, Nat.ne_of_gt hi1]
    rw [hcoeff]
  · intro d hd
    rw [Function.mem_support, ne_eq] at hd
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    by_contra! hlt
    have hord : (n : ENat) < PowerSeries.order (f ^ d) := by
      have h1 : (1 : ENat) ≤ PowerSeries.order f :=
        Order.one_le_iff_ne_zero.mpr (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr hf0)
      calc
        (n : ENat) < (d : ENat) := Nat.cast_lt.mpr hlt
        _ = (d : ENat) * 1 := (mul_one _).symm
        _ ≤ (d : ENat) * PowerSeries.order f := by gcongr
        _ = d • PowerSeries.order f := (nsmul_eq_mul d _).symm
        _ ≤ PowerSeries.order (f ^ d) := PowerSeries.le_order_pow f d
    simp [PowerSeries.coeff_of_lt_order _ hord] at hd

/-- Divided exact finite decomposition
$\frac{{\beta \varepsilon \brace n}}{(\varepsilon)_n} =
\sum_{j=0}^{n} \frac{W(n, j)}{(\varepsilon - n + j)_j}$ away from the poles
$\varepsilon \in \{0, 1, \dots, n - 1\}$. -/
theorem stirlingBracket_mul_div_descPochhammer {τ : PowerSeries ℂ}
    (hτ : PowerSeries.constantCoeff τ = 1) (β ε : ℂ) (n : ℕ)
    (hε : ∀ m < n, ε ≠ (m : ℂ)) :
    stirlingBracket τ (β * ε) n / (descPochhammer ℂ n).eval ε =
      ∑ j ∈ Finset.range (n + 1),
        partitionWeight (stirlingBracket τ β) n j /
          (descPochhammer ℂ j).eval (ε - (n - j : ℕ)) := by
  have hne_n : (descPochhammer ℂ n).eval ε ≠ 0 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_eval]
      refine mul_ne_zero (ih fun m hm ↦ hε m (Nat.lt_succ_of_lt hm)) ?_
      exact sub_ne_zero.mpr (hε k (Nat.lt_succ_self k))
  rw [stirlingBracket_mul_eq_sum_descPochhammer hτ β ε n, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hmul : (descPochhammer ℂ (n - j)).eval ε *
      (descPochhammer ℂ j).eval (ε - (n - j : ℕ)) = (descPochhammer ℂ n).eval ε := by
    have hpoly := congrArg (Polynomial.eval ε) (descPochhammer_mul ℂ (n - j) j)
    rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, Nat.sub_add_cancel hjn] at hpoly
    exact hpoly
  have hne_nj : (descPochhammer ℂ (n - j)).eval ε ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact hne_n hmul.symm
  have hne_j : (descPochhammer ℂ j).eval (ε - (n - j : ℕ)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hne_n hmul.symm
  rw [← hmul]
  field_simp [hne_nj, hne_j]

/-- Shifted falling-factorial polynomial $(X - c)^{\underline{m}}$ is monic of degree $m$. -/
private lemma monic_descPochhammer_comp_sub (m : ℕ) (c : ℂ) :
    ((descPochhammer ℂ m).comp (Polynomial.X - Polynomial.C c)).Monic := by
  refine (monic_descPochhammer ℂ m).comp (Polynomial.monic_X_sub_C c) ?_
  simp

private lemma natDegree_descPochhammer_comp_sub (m : ℕ) (c : ℂ) :
    ((descPochhammer ℂ m).comp (Polynomial.X - Polynomial.C c)).natDegree = m := by
  rw [Polynomial.natDegree_comp, descPochhammer_natDegree, Polynomial.natDegree_X_sub_C, mul_one]

private lemma degree_descPochhammer_comp_sub (m : ℕ) (c : ℂ) :
    ((descPochhammer ℂ m).comp (Polynomial.X - Polynomial.C c)).degree = (m : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_descPochhammer_comp_sub m c).ne_zero,
    natDegree_descPochhammer_comp_sub]

/-- Asymptotic domination $a / (\varepsilon - s_j)_j = o(b / (\varepsilon - s_q)_q)$ along
`Bornology.cobounded ℂ` whenever $q < j$ and $b \ne 0$. -/
private lemma isLittleO_div_descPochhammer_cobounded {q j : ℕ} (hqj : q < j)
    (s_j s_q : ℕ) (a b : ℂ) (hb : b ≠ 0) :
    (fun ε : ℂ ↦ a / (descPochhammer ℂ j).eval (ε - (s_j : ℕ))) =o[Bornology.cobounded ℂ]
      (fun ε : ℂ ↦ b / (descPochhammer ℂ q).eval (ε - (s_q : ℕ))) := by
  by_cases ha : a = 0
  · simp [ha]
  · let P_q : Polynomial ℂ := (descPochhammer ℂ q).comp (Polynomial.X - Polynomial.C (s_q : ℂ))
    let P_j : Polynomial ℂ := (descPochhammer ℂ j).comp (Polynomial.X - Polynomial.C (s_j : ℂ))
    have hdeg : P_q.degree < P_j.degree := by
      rw [degree_descPochhammer_comp_sub, degree_descPochhammer_comp_sub]
      exact WithBot.coe_lt_coe.mpr hqj
    have hlo : P_q.eval =o[Bornology.cobounded ℂ] P_j.eval :=
      Polynomial.isLittleO_cobounded_of_degree_lt hdeg
    have hPq_ne : P_q ≠ 0 := (monic_descPochhammer_comp_sub q (s_q : ℂ)).ne_zero
    have hPj_ne : P_j ≠ 0 := (monic_descPochhammer_comp_sub j (s_j : ℂ)).ne_zero
    have hev_q : ∀ᶠ ε in Bornology.cobounded ℂ, P_q.eval ε ≠ 0 :=
      Bornology.isBounded_def.mp (Polynomial.finite_setOfPred_isRoot hPq_ne).isBounded
    have hev_j : ∀ᶠ ε in Bornology.cobounded ℂ, P_j.eval ε ≠ 0 :=
      Bornology.isBounded_def.mp (Polynomial.finite_setOfPred_isRoot hPj_ne).isBounded
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hδ : 0 < c * ‖b‖ / ‖a‖ := by positivity
    filter_upwards [hlo.def hδ, hev_q, hev_j] with ε hbound hq0 hj0
    have hPq_eval : P_q.eval ε = (descPochhammer ℂ q).eval (ε - (s_q : ℕ)) := by
      simp [P_q]
    have hPj_eval : P_j.eval ε = (descPochhammer ℂ j).eval (ε - (s_j : ℕ)) := by
      simp [P_j]
    rw [← hPq_eval, ← hPj_eval, norm_div, norm_div]
    have hPq_pos : 0 < ‖P_q.eval ε‖ := norm_pos_iff.mpr hq0
    have hPj_pos : 0 < ‖P_j.eval ε‖ := norm_pos_iff.mpr hj0
    rw [div_le_iff₀ hPj_pos]
    calc
      ‖a‖ = ‖a‖ * ‖P_q.eval ε‖ / ‖P_q.eval ε‖ := by
            rw [mul_div_cancel_right₀ _ hPq_pos.ne']
      _ ≤ ‖a‖ * (c * ‖b‖ / ‖a‖ * ‖P_j.eval ε‖) / ‖P_q.eval ε‖ := by
            gcongr
      _ = c * (‖b‖ / ‖P_q.eval ε‖) * ‖P_j.eval ε‖ := by
            field_simp [ha_pos.ne', hPq_pos.ne']

/-- Theorem 4.1 (`\label{theorem:30}`): for any formal power series $\tau \in \mathbb{C}\llbracket X
\rrbracket$ with constant term $1$, $\beta \in \mathbb{C}$, and $q < n$ with $W(n, q) \ne 0$,
$$
\frac{{\beta \varepsilon \brace n}}{(\varepsilon)_n} -
\sum_{j=0}^{q} \frac{W(n, j)}{(\varepsilon - n + j)_j} =
o\left(\frac{W(n, q)}{(\varepsilon - n + q)_q}\right)
$$
as $|\varepsilon| \to \infty$ (`Bornology.cobounded ℂ`). -/
theorem stirlingBracket_asymptotic_expansion {τ : PowerSeries ℂ}
    (hτ : PowerSeries.constantCoeff τ = 1) (β : ℂ) (n q : ℕ) (hq : q < n)
    (hw : partitionWeight (stirlingBracket τ β) n q ≠ 0) :
    Asymptotics.IsLittleO (Bornology.cobounded ℂ)
      (fun ε : ℂ ↦
        stirlingBracket τ (β * ε) n / (descPochhammer ℂ n).eval ε -
          ∑ j ∈ Finset.range (q + 1),
            partitionWeight (stirlingBracket τ β) n j /
              (descPochhammer ℂ j).eval (ε - (n - j : ℕ)))
      (fun ε : ℂ ↦
        partitionWeight (stirlingBracket τ β) n q /
          (descPochhammer ℂ q).eval (ε - (n - q : ℕ))) := by
  have hev_poles : ∀ᶠ ε in Bornology.cobounded ℂ, ∀ m < n, ε ≠ (m : ℂ) := by
    have hfin : ({ε : ℂ | ∃ m < n, ε = (m : ℂ)}).Finite :=
      ((Finset.range n).finite_toSet.image fun m : ℕ ↦ (m : ℂ)).subset
        (by rintro ε ⟨m, hm, rfl⟩; exact ⟨m, Finset.mem_range.mpr hm, rfl⟩)
    filter_upwards [Bornology.isBounded_def.mp hfin.isBounded] with ε hε m hm heq
    exact hε ⟨m, hm, heq⟩
  have hsum_lo : Asymptotics.IsLittleO (Bornology.cobounded ℂ)
      (fun ε : ℂ ↦ ∑ j ∈ Finset.Ico (q + 1) (n + 1),
        partitionWeight (stirlingBracket τ β) n j /
          (descPochhammer ℂ j).eval (ε - (n - j : ℕ)))
      (fun ε : ℂ ↦
        partitionWeight (stirlingBracket τ β) n q /
          (descPochhammer ℂ q).eval (ε - (n - q : ℕ))) := by
    have hsum_fn :
        (∑ j ∈ Finset.Ico (q + 1) (n + 1), fun ε : ℂ ↦
          partitionWeight (stirlingBracket τ β) n j /
            (descPochhammer ℂ j).eval (ε - (n - j : ℕ))) =o[Bornology.cobounded ℂ]
        (fun ε : ℂ ↦
          partitionWeight (stirlingBracket τ β) n q /
            (descPochhammer ℂ q).eval (ε - (n - q : ℕ))) := by
      refine Asymptotics.IsLittleO.sum fun j hj ↦ ?_
      have hqj : q < j := Nat.lt_of_succ_le (Finset.mem_Ico.mp hj).1
      exact isLittleO_div_descPochhammer_cobounded hqj (n - j) (n - q)
        (partitionWeight (stirlingBracket τ β) n j)
        (partitionWeight (stirlingBracket τ β) n q) hw
    exact hsum_fn.congr_left fun ε ↦ Finset.sum_apply ε _ _
  refine hsum_lo.congr' ?_ (Filter.EventuallyEq.refl _ _)
  filter_upwards [hev_poles] with ε hε
  rw [stirlingBracket_mul_div_descPochhammer hτ β ε n hε,
    ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hq.le), add_sub_cancel_left]

/-- Degenerate regime $0 < n \le q$ of Theorem 4.1 (`\label{theorem:30}`): the remainder vanishes
eventually away from the poles $\varepsilon \in \{0, \dots, n - 1\}$. -/
theorem stirlingBracket_asymptotic_expansion_of_le {τ : PowerSeries ℂ}
    (hτ : PowerSeries.constantCoeff τ = 1) (β : ℂ) (n q : ℕ) (hn : 0 < n) (hq : n ≤ q) :
    Asymptotics.IsLittleO (Bornology.cobounded ℂ)
      (fun ε : ℂ ↦
        stirlingBracket τ (β * ε) n / (descPochhammer ℂ n).eval ε -
          ∑ j ∈ Finset.range (q + 1),
            partitionWeight (stirlingBracket τ β) n j /
              (descPochhammer ℂ j).eval (ε - (n - j : ℕ)))
      (fun ε : ℂ ↦
        partitionWeight (stirlingBracket τ β) n q /
          (descPochhammer ℂ q).eval (ε - (n - q : ℕ))) := by
  have hev_poles : ∀ᶠ ε in Bornology.cobounded ℂ, ∀ m < n, ε ≠ (m : ℂ) := by
    have hfin : ({ε : ℂ | ∃ m < n, ε = (m : ℂ)}).Finite :=
      ((Finset.range n).finite_toSet.image fun m : ℕ ↦ (m : ℂ)).subset
        (by rintro ε ⟨m, hm, rfl⟩; exact ⟨m, Finset.mem_range.mpr hm, rfl⟩)
    filter_upwards [Bornology.isBounded_def.mp hfin.isBounded] with ε hε m hm heq
    exact hε ⟨m, hm, heq⟩
  refine (Asymptotics.isLittleO_zero _ _).congr' ?_ (Filter.EventuallyEq.refl _ _)
  filter_upwards [hev_poles] with ε hε
  rw [stirlingBracket_mul_div_descPochhammer hτ β ε n hε,
    ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hq), sub_add_cancel_left,
    eq_comm, neg_eq_zero, Finset.sum_eq_zero]
  intro j hj
  have hnj : n < j := Nat.lt_of_succ_le (Finset.mem_Ico.mp hj).1
  rw [partitionWeight_eq_zero_of_pos_of_le hn hnj.le, zero_div]

end PartitionWeightsAndDecomposition

end Papers.arxiv_2406_16951
