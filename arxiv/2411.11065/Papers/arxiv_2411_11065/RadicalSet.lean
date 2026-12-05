module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin Halupczok, Marvin Ohst, "Density
   properties of fractions with Euler's totient function", arXiv:2411.11065v1,
   https://arxiv.org/abs/2411.11065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2411_11065.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Radical Set $R(a, b)$, Determination of $\rho(a, b)$, and Decision Algorithms

This module formalizes Definition 22 (`\label{Def3.5}`) of Section 5.1 and all results of
Section 5.2 of Karin Halupczok and Marvin Ohst, *"Density Properties of Fractions with Euler's
Totient Function"* (arXiv:2411.11065), under standard Lean axioms:

* the sets `radicalSet` ($R(a, b)$), `baseRadicalSet` ($R_0(a, b)$), `radicalComplSet`
  ($R'(a, b)$), `primeRadicalSet` ($P(a, b)$), and their cardinalities `rho` ($\rho(a, b)$) and
  `rhoZero` ($\rho_0(a, b)$), together with finiteness of $R_0(a, b)$ and the partition
  $R(a, b) \sqcup R'(a, b) = \mathbb{N}_{>-b/a}$;
* sufficient conditions for $\rho(a, b) = \infty$ and exact evaluation when
  $\mathrm{rad}(g) \mid a'$;
* the four-way equivalence (`rho_eq_top_tfae`) reducing $\rho(a, b) = \infty$ to a multiplicative
  congruence modulo $a'$, and the trichotomy $\rho(a, b) \in \{0, 1, \infty\}$;
* computable decision procedures `algo1` and `algo2` with correctness proofs (`algo1_eq_true_iff`,
  `algo2_eq_rho`) and concrete examples $\rho(14, 6) = 0$, $\rho(1, 0) = 1$, $\rho(6, 10) = \infty$
  with the explicit parametrization $R(6, 10) = \{n : \exists k \ge 1,\; 3n + 5 = 2^{2k+1}\}$;
* the explicit formula for $\rho(a, p^k + ax)$ (`rho_prime_pow_add_mul`).

## Source correspondence

Corresponds to `PhiFractions_MO_KH_acceptedversion_for_Arxiv.tex`:
- Definition `\label{Def3.5}`: `radicalSet`, `baseRadicalSet`, `rho`, `rhoZero`,
  `radicalComplSet`, `primeRadicalSet`, `radical_dvd_iff_tauPart_eq_one`,
  `radicalSet_union_radicalComplSet`, `disjoint_radicalSet_radicalComplSet`,
  `baseRadicalSet_finite`, `baseRadicalSet_inter_pos_subset_radicalSet`
- Theorem `\label{Thm3.7}`: `rho_eq_top_of_cases`, `rho_mul_eq_top`, `rho_mul_left_eq_top`,
  `rho_eq_top_of_gt_gcd_and_radical_dvd`, `exists_linear_eq_one_iff`, `rho_of_radical_dvd`
- Theorem `\label{Thm3.8}` & trichotomy: `rho_eq_top_tfae`, `rho_mem_zero_one_top`
- Algorithms `\label{Algo1}`, `\label{Algo2}`: `mulOrderMod`, `algo1`, `algo2`,
  `algo1_eq_true_iff`, `algo2_eq_rho`
- Examples `\label{Exa1b}`, `\label{Exa2}`, `\label{Exa3}`: `exa1b_rho_14_6`, `exa2_rho_1_0`,
  `exa3_rho_6_10`, `exa3_radicalSet_6_10`
- Theorem `\label{Thm3.9}`: `rho_prime_pow_add_mul`
-/

@[expose] public section

namespace Papers.arxiv_2411_11065

open UniqueFactorizationMonoid

/-! ### Reduced Parameters and Basic Radical-Set Definitions -/

section Definitions

/-- The set $R(a, b) = \{n \in \mathbb{N}_{>0} : n > -b/a,\; \mathrm{rad}(a'n + b') \mid g\}$,
where $g = \gcd(a, b)$, $a' = a / g$, and $b' = b / g$. -/
def radicalSet (a : ℕ) (b : ℤ) : Set ℕ :=
  let g := Int.gcd a b
  let a' := a / g
  let b' := b / (g : ℤ)
  {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧
    UniqueFactorizationMonoid.radical ((a' : ℤ) * (n : ℤ) + b').toNat ∣ g}

/-- Unfolding identity for `radicalSet`. -/
theorem radicalSet_def (a : ℕ) (b : ℤ) :
    radicalSet a b =
      let g := Int.gcd a b
      let a' := a / g
      let b' := b / (g : ℤ)
      {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧
        UniqueFactorizationMonoid.radical ((a' : ℤ) * (n : ℤ) + b').toNat ∣ g} :=
  rfl

/-- Membership characterization for `radicalSet`. -/
@[simp]
theorem mem_radicalSet_iff {a : ℕ} {b : ℤ} {n : ℕ} :
    n ∈ radicalSet a b ↔
      0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧
        UniqueFactorizationMonoid.radical
          (((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ)).toNat ∣ Int.gcd a b :=
  Iff.rfl

/-- The reduced base set $R_0(a, b)$ of integers $n > -b/a$ for which every prime power
$p^k \parallel a'n + b'$ satisfies $p \mid g$ and $k < \mathrm{ord}_{a'}(p)$. -/
noncomputable def baseRadicalSet (a : ℕ) (b : ℤ) : Set ℤ :=
  let g := Int.gcd a b
  let a' := a / g
  let b' := b / (g : ℤ)
  {n : ℤ | -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧
    ∀ p : ℕ, p.Prime → p ∣ ((a' : ℤ) * n + b').toNat →
      p ∣ g ∧ ((a' : ℤ) * n + b').toNat.factorization p < orderOf (p : ZMod a')}

/-- Unfolding identity for `baseRadicalSet`. -/
theorem baseRadicalSet_def (a : ℕ) (b : ℤ) :
    baseRadicalSet a b =
      let g := Int.gcd a b
      let a' := a / g
      let b' := b / (g : ℤ)
      {n : ℤ | -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧
        ∀ p : ℕ, p.Prime → p ∣ ((a' : ℤ) * n + b').toNat →
          p ∣ g ∧ ((a' : ℤ) * n + b').toNat.factorization p < orderOf (p : ZMod a')} :=
  rfl

/-- Membership characterization for `baseRadicalSet`. -/
@[simp]
theorem mem_baseRadicalSet_iff {a : ℕ} {b : ℤ} {n : ℤ} :
    n ∈ baseRadicalSet a b ↔
      -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧
        ∀ p : ℕ, p.Prime →
          p ∣ (((a / Int.gcd a b : ℕ) : ℤ) * n + b / (Int.gcd a b : ℤ)).toNat →
            p ∣ Int.gcd a b ∧
              (((a / Int.gcd a b : ℕ) : ℤ) * n + b / (Int.gcd a b : ℤ)).toNat.factorization p <
                orderOf (p : ZMod (a / Int.gcd a b)) :=
  Iff.rfl

/-- The extended cardinality $\rho(a, b) = \#R(a, b) \in \mathbb{N}_\infty$. -/
noncomputable def rho (a : ℕ) (b : ℤ) : ℕ∞ :=
  (radicalSet a b).encard

/-- Unfolding identity for `rho`. -/
theorem rho_def (a : ℕ) (b : ℤ) : rho a b = (radicalSet a b).encard :=
  rfl

/-- The finite cardinality $\rho_0(a, b) = \#R_0(a, b) \in \mathbb{N}$. -/
noncomputable def rhoZero (a : ℕ) (b : ℤ) : ℕ :=
  (baseRadicalSet a b).ncard

/-- Unfolding identity for `rhoZero`. -/
theorem rhoZero_def (a : ℕ) (b : ℤ) : rhoZero a b = (baseRadicalSet a b).ncard :=
  rfl

/-- The complementary set $R'(a, b)$ of positive integers $n > -b/a$ with
$\tau_g(a'n + b') \ge 2$. -/
def radicalComplSet (a : ℕ) (b : ℤ) : Set ℕ :=
  let g := Int.gcd a b
  let a' := a / g
  let b' := b / (g : ℤ)
  {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧ 2 ≤ tauPart g ((a' : ℤ) * (n : ℤ) + b')}

/-- Unfolding identity for `radicalComplSet`. -/
theorem radicalComplSet_def (a : ℕ) (b : ℤ) :
    radicalComplSet a b =
      let g := Int.gcd a b
      let a' := a / g
      let b' := b / (g : ℤ)
      {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧
        2 ≤ tauPart g ((a' : ℤ) * (n : ℤ) + b')} :=
  rfl

/-- Membership characterization for `radicalComplSet`. -/
@[simp]
theorem mem_radicalComplSet_iff {a : ℕ} {b : ℤ} {n : ℕ} :
    n ∈ radicalComplSet a b ↔
      0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧
        2 ≤ tauPart (Int.gcd a b)
          (((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ)) :=
  Iff.rfl

/-- The set $P(a, b)$ of positive integers $n$ for which $a'n + b'$ is a positive prime not
dividing $g$. -/
def primeRadicalSet (a : ℕ) (b : ℤ) : Set ℕ :=
  let g := Int.gcd a b
  let a' := a / g
  let b' := b / (g : ℤ)
  {n : ℕ | 0 < n ∧ 0 < (a' : ℤ) * (n : ℤ) + b' ∧
    ((a' : ℤ) * (n : ℤ) + b').toNat.Prime ∧ ¬ ((a' : ℤ) * (n : ℤ) + b').toNat ∣ g}

/-- Unfolding identity for `primeRadicalSet`. -/
theorem primeRadicalSet_def (a : ℕ) (b : ℤ) :
    primeRadicalSet a b =
      let g := Int.gcd a b
      let a' := a / g
      let b' := b / (g : ℤ)
      {n : ℕ | 0 < n ∧ 0 < (a' : ℤ) * (n : ℤ) + b' ∧
        ((a' : ℤ) * (n : ℤ) + b').toNat.Prime ∧ ¬ ((a' : ℤ) * (n : ℤ) + b').toNat ∣ g} :=
  rfl

/-- Membership characterization for `primeRadicalSet`. -/
@[simp]
theorem mem_primeRadicalSet_iff {a : ℕ} {b : ℤ} {n : ℕ} :
    n ∈ primeRadicalSet a b ↔
      0 < n ∧ 0 < ((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ) ∧
        (((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ)).toNat.Prime ∧
        ¬ (((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ)).toNat ∣ Int.gcd a b :=
  Iff.rfl

private lemma gcd_pos_of_pos_left {a : ℕ} (ha : 0 < a) (b : ℤ) : 0 < Int.gcd a b :=
  Nat.gcd_pos_of_pos_left b.natAbs ha

private lemma div_gcd_pos {a : ℕ} (ha : 0 < a) (b : ℤ) : 0 < a / Int.gcd a b :=
  Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b.natAbs)) (gcd_pos_of_pos_left ha b)

private lemma div_gcd_mul_gcd {a : ℕ} (b : ℤ) : a / Int.gcd a b * Int.gcd a b = a :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left a b.natAbs)

private lemma int_div_gcd_mul_gcd (a : ℕ) (b : ℤ) :
    b / (Int.gcd a b : ℤ) * (Int.gcd a b : ℤ) = b :=
  Int.ediv_mul_cancel (Int.gcd_dvd_right a b)

private lemma neg_div_eq_reduced {a : ℕ} (ha : 0 < a) (b : ℤ) :
    -(b : ℝ) / (a : ℝ) = -((b / (Int.gcd a b : ℤ) : ℤ) : ℝ) / ((a / Int.gcd a b : ℕ) : ℝ) := by
  have hg : ((Int.gcd a b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (gcd_pos_of_pos_left ha b).ne'
  have ha' : ((a / Int.gcd a b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (div_gcd_pos ha b).ne'
  have ha_eq : (a : ℝ) = ((a / Int.gcd a b : ℕ) : ℝ) * (Int.gcd a b : ℝ) := by
    exact_mod_cast (div_gcd_mul_gcd (a := a) b).symm
  have hb_eq : (b : ℝ) = ((b / (Int.gcd a b : ℤ) : ℤ) : ℝ) * (Int.gcd a b : ℝ) := by
    exact_mod_cast (int_div_gcd_mul_gcd a b).symm
  rw [ha_eq, hb_eq]
  field_simp

private lemma gt_neg_div_iff_reduced_pos {a : ℕ} (ha : 0 < a) (b : ℤ) (n : ℤ) :
    -(b : ℝ) / (a : ℝ) < (n : ℝ) ↔
      0 < ((a / Int.gcd a b : ℕ) : ℤ) * n + b / (Int.gcd a b : ℤ) := by
  set a' : ℕ := a / Int.gcd a b
  set b' : ℤ := b / (Int.gcd a b : ℤ)
  rw [neg_div_eq_reduced ha b]
  have ha'_pos : (0 : ℝ) < (a' : ℝ) := Nat.cast_pos.mpr (div_gcd_pos ha b)
  rw [div_lt_iff₀ ha'_pos]
  constructor
  · intro h
    have hr : (0 : ℝ) < (((a' : ℤ) * n + b' : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast hr
  · intro h
    have hr : (0 : ℝ) < (((a' : ℤ) * n + b' : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hr
    linarith

private lemma coprime_reduced {a : ℕ} (ha : 0 < a) (b : ℤ) :
    Nat.Coprime (a / Int.gcd a b) (b / (Int.gcd a b : ℤ)).natAbs := by
  have hg_pos : 0 < Int.gcd a b := gcd_pos_of_pos_left ha b
  have hb_abs : (b / (Int.gcd a b : ℤ)).natAbs = b.natAbs / Int.gcd a b := by
    have hmul : (b / (Int.gcd a b : ℤ)).natAbs * Int.gcd a b = b.natAbs := by
      have := congrArg Int.natAbs (int_div_gcd_mul_gcd a b)
      simpa [Int.natAbs_mul] using this
    exact (Nat.div_eq_of_eq_mul_left hg_pos hmul.symm).symm
  rw [hb_abs]
  exact Nat.coprime_div_gcd_div_gcd hg_pos

private lemma coprime_reduced_linear {a : ℕ} (ha : 0 < a) (b : ℤ) (n : ℤ) :
    Nat.Coprime (a / Int.gcd a b)
      (((a / Int.gcd a b : ℕ) : ℤ) * n + b / (Int.gcd a b : ℤ)).natAbs := by
  set a' := a / Int.gcd a b
  set b' := b / (Int.gcd a b : ℤ)
  have hmod : (a' : ℤ) * n + b' ≡ b' [ZMOD a'] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-n, by ring⟩
  have hgcd : Int.gcd ((a' : ℤ) * n + b') a' = Int.gcd b' a' := int_gcd_eq_of_modEq hmod
  have hcop : Nat.Coprime b'.natAbs a' := (coprime_reduced ha b).symm
  rw [Nat.Coprime, Nat.gcd_comm]
  change Int.gcd ((a' : ℤ) * n + b') a' = 1
  rw [hgcd]
  exact hcop.gcd_eq_one

/-- For a natural number `m` and a positive natural number `g`, `radical m ∣ g` is equivalent to
`tauPart g m = 1`. -/
theorem radical_dvd_iff_tauPart_eq_one {m g : ℕ} (hg : 0 < g) :
    UniqueFactorizationMonoid.radical m ∣ g ↔ tauPart g m = 1 := by
  rw [Nat.radical_dvd_iff hg.ne']
  have htau_pos : 0 < tauPart g m := tauPart_pos g m
  have hpf_empty : tauPart g m = 1 ↔ (tauPart g m).primeFactors = ∅ := by
    constructor
    · intro h; rw [h, Nat.primeFactors_one]
    · intro h
      have hsub := Nat.primeFactors_eq_empty.mp h
      rcases hsub with h0 | h1
      · exact absurd h0 htau_pos.ne'
      · exact h1
  rw [hpf_empty, tauPart_primeFactors]
  simp only [Int.natAbs_natCast, Finset.filter_eq_empty_iff, not_not, Int.natCast_dvd_natCast]
  constructor
  · intro hsub p hp
    exact Nat.dvd_of_mem_primeFactors (hsub hp)
  · intro hdvd p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd hp, hg.ne'⟩

/-- The sets `radicalSet a b` and `radicalComplSet a b` cover all positive `n > -b / a`. -/
theorem radicalSet_union_radicalComplSet {a : ℕ} (ha : 0 < a) (b : ℤ) :
    radicalSet a b ∪ radicalComplSet a b = {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ)} := by
  ext n
  simp only [Set.mem_union, mem_radicalSet_iff, mem_radicalComplSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hm_int : 0 < ((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ) :=
      (gt_neg_div_iff_reduced_pos ha b n).mp h2
    set m : ℕ := (((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ)).toNat
    have hm_coe : (m : ℤ) = ((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ) :=
      Int.toNat_of_nonneg hm_int.le
    have htau_pos : 0 < tauPart (Int.gcd a b) m := tauPart_pos _ _
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt htau_pos) with h1' | h2'
    · left
      refine ⟨h1, h2, (radical_dvd_iff_tauPart_eq_one (gcd_pos_of_pos_left ha b)).mpr ?_⟩
      exact h1'.symm
    · right
      refine ⟨h1, h2, ?_⟩
      rw [← hm_coe]
      exact h2'

/-- The sets `radicalSet a b` and `radicalComplSet a b` are disjoint. -/
theorem disjoint_radicalSet_radicalComplSet {a : ℕ} (ha : 0 < a) (b : ℤ) :
    Disjoint (radicalSet a b) (radicalComplSet a b) := by
  rw [Set.disjoint_left]
  intro n h1 h2
  simp only [mem_radicalSet_iff] at h1
  simp only [mem_radicalComplSet_iff] at h2
  have hm_int : 0 < ((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ) :=
    (gt_neg_div_iff_reduced_pos ha b n).mp h1.2.1
  set m : ℕ := (((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ)).toNat
  have hm_coe : (m : ℤ) = ((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ) :=
    Int.toNat_of_nonneg hm_int.le
  have htau1 : tauPart (Int.gcd a b) m = 1 :=
    (radical_dvd_iff_tauPart_eq_one (gcd_pos_of_pos_left ha b)).mp h1.2.2
  have htau2 : 2 ≤ tauPart (Int.gcd a b) m := by
    have := h2.2.2
    rwa [← hm_coe] at this
  omega

/-- The base set `baseRadicalSet a b` is always finite. -/
theorem baseRadicalSet_finite {a : ℕ} (ha : 0 < a) (b : ℤ) : (baseRadicalSet a b).Finite := by
  set g := Int.gcd a b
  set a' := a / g
  set b' := b / (g : ℤ)
  have hg_pos : 0 < g := gcd_pos_of_pos_left ha b
  have ha'_pos : 0 < a' := div_gcd_pos ha b
  let B : ℕ := ∏ p ∈ g.primeFactors, p ^ orderOf (p : ZMod a')
  let f : ℤ → ℕ := fun n ↦ ((a' : ℤ) * n + b').toNat
  have hsub : f '' baseRadicalSet a b ⊆ Set.Iic B := by
    rintro _ ⟨n, hn, rfl⟩
    have hm_int : 0 < (a' : ℤ) * n + b' := (gt_neg_div_iff_reduced_pos ha b n).mp hn.1
    have hm_pos : 0 < f n := Int.lt_toNat.mpr hm_int
    have hpf_sub : (f n).primeFactors ⊆ g.primeFactors := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ f n := Nat.dvd_of_mem_primeFactors hp
      exact Nat.mem_primeFactors.mpr ⟨hpp, (hn.2 p hpp hpd).1, hg_pos.ne'⟩
    calc
      f n = ∏ p ∈ (f n).primeFactors, p ^ (f n).factorization p :=
            (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
      _ ≤ ∏ p ∈ (f n).primeFactors, p ^ orderOf (p : ZMod a') := by
            refine Finset.prod_le_prod fun p hp ↦ ?_
            have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hlt := (hn.2 p hpp (Nat.dvd_of_mem_primeFactors hp)).2
            exact Nat.pow_le_pow_right hpp.pos hlt.le
      _ ≤ ∏ p ∈ g.primeFactors, p ^ orderOf (p : ZMod a') := by
            refine Finset.prod_le_prod_of_subset_of_one_le hpf_sub fun p hp _ ↦ ?_
            exact Nat.one_le_pow _ _ (Nat.pos_of_mem_primeFactors hp)
  have hinj : Set.InjOn f (baseRadicalSet a b) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 : 0 < (a' : ℤ) * n₁ + b' := (gt_neg_div_iff_reduced_pos ha b n₁).mp hn₁.1
    have h2 : 0 < (a' : ℤ) * n₂ + b' := (gt_neg_div_iff_reduced_pos ha b n₂).mp hn₂.1
    have hcoe : (a' : ℤ) * n₁ + b' = (a' : ℤ) * n₂ + b' := by
      rw [← Int.toNat_of_nonneg h1.le, ← Int.toNat_of_nonneg h2.le]
      exact congrArg (Int.ofNat) heq
    have ha'z : (a' : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ha'_pos.ne'
    exact mul_left_cancel₀ ha'z (by linarith)
  exact ((Set.finite_Iic B).subset hsub).of_finite_image hinj

/-- Every positive integer in `baseRadicalSet a b` lies in `radicalSet a b`. -/
theorem baseRadicalSet_inter_pos_subset_radicalSet {a : ℕ} (ha : 0 < a) (b : ℤ) :
    {n : ℕ | 0 < n ∧ (n : ℤ) ∈ baseRadicalSet a b} ⊆ radicalSet a b := by
  rintro n ⟨hn_pos, hn_base⟩
  simp only [mem_baseRadicalSet_iff] at hn_base
  simp only [mem_radicalSet_iff]
  refine ⟨hn_pos, hn_base.1, ?_⟩
  rw [Nat.radical_dvd_iff (gcd_pos_of_pos_left ha b).ne']
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ (((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ)).toNat :=
    Nat.dvd_of_mem_primeFactors hp
  exact Nat.mem_primeFactors.mpr ⟨hpp, (hn_base.2 p hpp hpd).1, (gcd_pos_of_pos_left ha b).ne'⟩

end Definitions

/-! ### Determination of $\rho(a, b)$ and Four-Way Characterization -/

section Determination

private lemma isUnit_natCast_zmod {m r : ℕ} (hm : 0 < m) (hcop : r.Coprime m) :
    IsUnit (r : ZMod m) := by
  have : NeZero m := ⟨hm.ne'⟩
  exact (ZMod.isUnit_iff_coprime r m).mpr hcop

private lemma orderOf_natCast_zmod_pos {m r : ℕ} (hm : 0 < m) (hcop : r.Coprime m) :
    0 < orderOf (r : ZMod m) := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u, hu⟩ := isUnit_natCast_zmod hm hcop
  rw [← hu, orderOf_units]
  exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)

private lemma pow_orderOf_modEq_one {m r : ℕ} (hm : 0 < m) :
    r ^ orderOf (r : ZMod m) ≡ 1 [MOD m] := by
  have : NeZero m := ⟨hm.ne'⟩
  have h1 : ((r ^ orderOf (r : ZMod m) : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    simp [Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ m).mp h1

private lemma rho_eq_top_of_witness {a : ℕ} (ha : 0 < a) (b : ℤ) {r : ℕ} (hr2 : 2 ≤ r)
    (hrad : UniqueFactorizationMonoid.radical r ∣ Int.gcd a b)
    (hcop : r.Coprime (a / Int.gcd a b))
    (hmod : (r : ℤ) ≡ b / (Int.gcd a b : ℤ) [ZMOD (a / Int.gcd a b : ℕ)]) :
    rho a b = ⊤ := by
  set g := Int.gcd a b
  set a' := a / g
  set b' := b / (g : ℤ)
  have ha'_pos : 0 < a' := div_gcd_pos ha b
  obtain ⟨m, hm⟩ := Int.modEq_iff_add_fac.mp hmod.symm
  set k := orderOf (r : ZMod a')
  have hk_pos : 0 < k := orderOf_natCast_zmod_pos ha'_pos hcop
  have hpow1 : r ^ k ≡ 1 [MOD a'] := pow_orderOf_modEq_one ha'_pos
  have hpow_mod : ∀ h : ℕ, r ^ (h * k + 1) ≡ r [MOD a'] := fun h ↦ by
    have h1 : (r ^ k) ^ h ≡ 1 ^ h [MOD a'] := hpow1.pow h
    have h2 : r ^ (h * k) ≡ 1 [MOD a'] := by
      rw [mul_comm, pow_mul]
      simpa [one_pow] using h1
    simpa [pow_succ] using h2.mul_right r
  have hsub_dvd : ∀ h : ℕ, a' ∣ r ^ (h * k + 1) - r := fun h ↦ by
    have hle : r ≤ r ^ (h * k + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < r) (Nat.succ_le_succ (Nat.zero_le (h * k)))
    exact (Nat.modEq_iff_dvd' hle).mp (hpow_mod h).symm
  let ℓ : ℕ → ℕ := fun h ↦ (r ^ (h * k + 1) - r) / a'
  have hℓ_eq : ∀ h : ℕ, a' * ℓ h + r = r ^ (h * k + 1) := fun h ↦ by
    have hle : r ≤ r ^ (h * k + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < r) (Nat.succ_le_succ (Nat.zero_le (h * k)))
    have hmul : a' * ℓ h = r ^ (h * k + 1) - r := Nat.mul_div_cancel' (hsub_dvd h)
    omega
  have hlin : ∀ h : ℕ, (a' : ℤ) * ((ℓ h : ℤ) + m) + b' = (r : ℤ) ^ (h * k + 1) := fun h ↦ by
    have hcast : (a' : ℤ) * (ℓ h : ℤ) + (r : ℤ) = (r : ℤ) ^ (h * k + 1) := by
      exact_mod_cast hℓ_eq h
    linarith
  let H₀ : ℕ := a' * (m.natAbs + 1) + r
  let seq : ℕ → ℕ := fun h ↦ ((ℓ (h + H₀) : ℤ) + m).toNat
  have hℓ_ge : ∀ h : ℕ, m.natAbs + 1 ≤ ℓ (h + H₀) := fun h ↦ by
    have hexp : h + H₀ < (h + H₀) * k + 1 := by
      have : h + H₀ ≤ (h + H₀) * k := Nat.le_mul_of_pos_right _ hk_pos
      omega
    have hpow_ge : (h + H₀) * k + 1 < r ^ ((h + H₀) * k + 1) :=
      Nat.lt_pow_self (by omega : 1 < r)
    have hbig : a' * (m.natAbs + 1) + r ≤ r ^ ((h + H₀) * k + 1) := by
      have : H₀ ≤ (h + H₀) * k + 1 := by omega
      omega
    have heq := hℓ_eq (h + H₀)
    have hmul_le : a' * (m.natAbs + 1) ≤ a' * ℓ (h + H₀) := by omega
    exact Nat.le_of_mul_le_mul_left hmul_le ha'_pos
  have hseq_pos : ∀ h : ℕ, 0 < ((ℓ (h + H₀) : ℤ) + m) := fun h ↦ by
    have h1 := hℓ_ge h
    omega
  have hseq_coe : ∀ h : ℕ, (seq h : ℤ) = (ℓ (h + H₀) : ℤ) + m := fun h ↦
    Int.toNat_of_nonneg (hseq_pos h).le
  have hinj : Function.Injective seq := by
    intro h₁ h₂ heq
    have hcoe : (seq h₁ : ℤ) = (seq h₂ : ℤ) := congrArg Int.ofNat heq
    rw [hseq_coe, hseq_coe] at hcoe
    have hpow_eq : (r : ℤ) ^ ((h₁ + H₀) * k + 1) = (r : ℤ) ^ ((h₂ + H₀) * k + 1) := by
      rw [← hlin (h₁ + H₀), ← hlin (h₂ + H₀), hcoe]
    have hnat : r ^ ((h₁ + H₀) * k + 1) = r ^ ((h₂ + H₀) * k + 1) := by exact_mod_cast hpow_eq
    have hexp_eq : (h₁ + H₀) * k + 1 = (h₂ + H₀) * k + 1 :=
      Nat.pow_right_injective (by omega : 2 ≤ r) hnat
    have hmul_eq : (h₁ + H₀) * k = (h₂ + H₀) * k := by omega
    have hadd_eq : h₁ + H₀ = h₂ + H₀ := Nat.eq_of_mul_eq_mul_right hk_pos hmul_eq
    omega
  have hinf : (radicalSet a b).Infinite := by
    refine (Set.infinite_univ.image hinj.injOn).mono ?_
    rintro _ ⟨h, -, rfl⟩
    simp only [mem_radicalSet_iff]
    have hval : (a' : ℤ) * (seq h : ℤ) + b' = (r : ℤ) ^ ((h + H₀) * k + 1) := by
      rw [hseq_coe, hlin]
    have hval_pos : 0 < (a' : ℤ) * (seq h : ℤ) + b' := by
      rw [hval]; positivity
    have htoNat : ((a' : ℤ) * (seq h : ℤ) + b').toNat = r ^ ((h + H₀) * k + 1) := by
      rw [hval]
      have : ((r ^ ((h + H₀) * k + 1) : ℕ) : ℤ) = (r : ℤ) ^ ((h + H₀) * k + 1) := by push_cast; rfl
      rw [← this, Int.toNat_natCast]
    refine ⟨Int.lt_toNat.mpr (hseq_pos h), (gt_neg_div_iff_reduced_pos ha b (seq h)).mpr hval_pos,
      ?_⟩
    change UniqueFactorizationMonoid.radical ((a' : ℤ) * (seq h : ℤ) + b').toNat ∣ g
    rw [htoNat, UniqueFactorizationMonoid.radical_pow r (Nat.succ_ne_zero _)]
    exact hrad
  rw [rho_def, hinf.encard_eq]

private lemma exists_prime_dvd_not_dvd_of_not_radical_dvd {g a' : ℕ} (ha' : 0 < a')
    (hndvd : ¬ UniqueFactorizationMonoid.radical g ∣ a') :
    ∃ p : ℕ, p.Prime ∧ p ∣ g ∧ ¬ p ∣ a' := by
  rw [Nat.radical_dvd_iff ha'.ne'] at hndvd
  rw [Finset.not_subset] at hndvd
  obtain ⟨p, hpg, hpa'⟩ := hndvd
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpg
  refine ⟨p, hpp, Nat.dvd_of_mem_primeFactors hpg, fun h ↦ hpa' ?_⟩
  exact Nat.mem_primeFactors.mpr ⟨hpp, h, ha'.ne'⟩

/-- Sufficient conditions ensuring `rho a b = ⊤`. -/
theorem rho_eq_top_of_cases {a : ℕ} (ha : 0 < a) (b : ℤ) (hg : 2 ≤ Int.gcd a b)
    (h : a = Int.gcd a b ∨
      (¬ UniqueFactorizationMonoid.radical (Int.gcd a b) ∣ a / Int.gcd a b ∧ b = Int.gcd a b) ∨
      ((Int.gcd a b : ℤ) < b ∧ UniqueFactorizationMonoid.radical b.toNat ∣ Int.gcd a b)) :
    rho a b = ⊤ := by
  set g := Int.gcd a b
  set a' := a / g
  set b' := b / (g : ℤ)
  have ha'_pos : 0 < a' := div_gcd_pos ha b
  rcases h with h1 | ⟨hndvd, hb⟩ | ⟨hbg, hrad⟩
  · have ha'1 : a' = 1 := by
      dsimp only [a']
      rw [← h1, Nat.div_self ha]
    refine rho_eq_top_of_witness ha b hg radical_dvd_self ?_ ?_
    · change g.Coprime a'
      rw [ha'1]
      exact Nat.coprime_one_right _
    · change (g : ℤ) ≡ b' [ZMOD a']
      rw [ha'1]
      exact Int.modEq_one
  · obtain ⟨p, hpp, hpg, hpa'⟩ := exists_prime_dvd_not_dvd_of_not_radical_dvd ha'_pos hndvd
    have hcop : p.Coprime a' := hpp.coprime_iff_not_dvd.mpr hpa'
    set k := orderOf (p : ZMod a')
    have hk_pos : 0 < k := orderOf_natCast_zmod_pos ha'_pos hcop
    have hr2 : 2 ≤ p ^ k := le_trans hpp.two_le (Nat.le_self_pow hk_pos.ne' p)
    have hrad_pk : UniqueFactorizationMonoid.radical (p ^ k) ∣ g := by
      rw [UniqueFactorizationMonoid.radical_pow p hk_pos.ne',
        UniqueFactorizationMonoid.radical_of_prime hpp.prime]
      simpa using hpg
    have hb'1 : b' = 1 := by
      dsimp only [b']
      rw [hb, Int.ediv_self (Int.natCast_ne_zero.mpr (by omega))]
    refine rho_eq_top_of_witness ha b hr2 hrad_pk (hcop.pow_left k) ?_
    change ((p ^ k : ℕ) : ℤ) ≡ b' [ZMOD a']
    rw [hb'1]
    exact Int.natCast_modEq_iff.mpr (pow_orderOf_modEq_one ha'_pos)
  · have hb_pos : 0 < b := by omega
    have hb'_gt1 : 1 < b' := by
      have hmul : b' * (g : ℤ) = b := int_div_gcd_mul_gcd a b
      nlinarith
    set r : ℕ := b'.toNat
    have hr2 : 2 ≤ r := by omega
    have hr_coe : (r : ℤ) = b' := Int.toNat_of_nonneg (by omega)
    have hr_dvd_b : r ∣ b.toNat := by
      refine ⟨g, ?_⟩
      have hmul : (r : ℤ) * (g : ℤ) = (b.toNat : ℤ) := by
        rw [hr_coe, Int.toNat_of_nonneg hb_pos.le, int_div_gcd_mul_gcd]
      exact_mod_cast hmul.symm
    have hrad_r : UniqueFactorizationMonoid.radical r ∣ g :=
      dvd_trans
        (UniqueFactorizationMonoid.radical_dvd_radical hr_dvd_b (Int.lt_toNat.mpr hb_pos).ne')
        hrad
    have hcop_r : r.Coprime a' := by
      have h := (coprime_reduced ha b).symm
      have habs : b'.natAbs = r := by
        have := congrArg Int.natAbs hr_coe
        simpa using this.symm
      rwa [habs] at h
    refine rho_eq_top_of_witness ha b hr2 hrad_r hcop_r ?_
    rw [hr_coe]

/-- For every `a ≥ 2` and integer `k`, `rho a (a * k) = ⊤`. -/
theorem rho_mul_eq_top {a : ℕ} (ha : 2 ≤ a) (k : ℤ) : rho a ((a : ℤ) * k) = ⊤ := by
  have hgcd : Int.gcd a ((a : ℤ) * k) = a := by
    have hdvd : a ∣ ((a : ℤ) * k).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_right a k.natAbs
    exact Nat.gcd_eq_left hdvd
  refine rho_eq_top_of_cases (by omega) ((a : ℤ) * k) (by omega) (Or.inl hgcd.symm)

/-- For `b ≥ 2` and `k > 0` with `¬ radical b ∣ k`, `rho (k * b) b = ⊤`. -/
theorem rho_mul_left_eq_top {b k : ℕ} (hb : 2 ≤ b) (hk : 0 < k)
    (hndvd : ¬ UniqueFactorizationMonoid.radical b ∣ k) :
    rho (k * b) b = ⊤ := by
  have hgcd : Int.gcd ((k * b : ℕ) : ℤ) (b : ℤ) = b := by
    change Nat.gcd (k * b) (b : ℤ).natAbs = b
    rw [Int.natAbs_natCast]
    exact Nat.gcd_eq_right (dvd_mul_left b k)
  refine rho_eq_top_of_cases (Nat.mul_pos hk (by omega)) b (by rw [hgcd]; omega)
    (Or.inr (Or.inl ⟨?_, ?_⟩))
  · rw [hgcd, Nat.mul_div_cancel _ (by omega)]
    exact hndvd
  · rw [hgcd]

/-- If `Int.gcd a b < b` and `radical b.toNat ∣ Int.gcd a b`, then `rho a b = ⊤`. -/
theorem rho_eq_top_of_gt_gcd_and_radical_dvd {a : ℕ} (ha : 0 < a) {b : ℤ}
    (hbg : (Int.gcd a b : ℤ) < b)
    (hrad : UniqueFactorizationMonoid.radical b.toNat ∣ Int.gcd a b) :
    rho a b = ⊤ := by
  have hg_pos : 0 < Int.gcd a b := gcd_pos_of_pos_left ha b
  have hb2 : 2 ≤ b.toNat := by omega
  have hrad2 : 2 ≤ UniqueFactorizationMonoid.radical b.toNat := Nat.two_le_radical_iff.mpr hb2
  have hg2 : 2 ≤ Int.gcd a b := le_trans hrad2 (Nat.le_of_dvd hg_pos hrad)
  exact rho_eq_top_of_cases ha b hg2 (Or.inr (Or.inr ⟨hbg, hrad⟩))

/-- Characterization of when there exists a positive integer `n > -b / a` with `a' * n + b' = 1`. -/
theorem exists_linear_eq_one_iff {a : ℕ} (ha : 0 < a) (b : ℤ) :
    let g := Int.gcd a b
    let a' := a / g
    let b' := b / (g : ℤ)
    (∃ n : ℕ, 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧ (a' : ℤ) * (n : ℤ) + b' = 1) ↔
      b' ≤ 0 ∧ (a' : ℤ) ∣ 1 - b' := by
  dsimp only
  set g := Int.gcd a b
  set a' := a / g
  set b' := b / (g : ℤ)
  have ha'_pos : 0 < a' := div_gcd_pos ha b
  constructor
  · rintro ⟨n, hnpos, _, heq⟩
    have hmul_ge : (1 : ℤ) ≤ (a' : ℤ) * (n : ℤ) := by nlinarith
    exact ⟨by linarith, ⟨n, by linarith⟩⟩
  · rintro ⟨hb', ⟨k, hk⟩⟩
    have hk_pos : 0 < k := by nlinarith
    refine ⟨k.toNat, Int.lt_toNat.mpr hk_pos, ?_, ?_⟩
    · exact (gt_neg_div_iff_reduced_pos ha b k.toNat).mpr
        (by rw [Int.toNat_of_nonneg hk_pos.le]; linarith)
    · rw [Int.toNat_of_nonneg hk_pos.le]
      linarith

private lemma encard_linear_eq_one {a : ℕ} (ha : 0 < a) (b : ℤ) :
    ({n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧
      ((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ) = 1}).encard =
      if b / (Int.gcd a b : ℤ) ≤ 0 ∧ ((a / Int.gcd a b : ℕ) : ℤ) ∣ 1 - b / (Int.gcd a b : ℤ)
      then 1 else 0 := by
  set a' := a / Int.gcd a b
  set b' := b / (Int.gcd a b : ℤ)
  have ha'_pos : 0 < a' := div_gcd_pos ha b
  change ({n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧ (a' : ℤ) * (n : ℤ) + b' = 1}).encard =
    if b' ≤ 0 ∧ (a' : ℤ) ∣ 1 - b' then 1 else 0
  split_ifs with hcond
  · obtain ⟨n₀, hn₀_pos, hn₀_gt, hn₀_eq⟩ := (exists_linear_eq_one_iff ha b).mpr hcond
    have hsing :
        {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧ (a' : ℤ) * (n : ℤ) + b' = 1} = {n₀} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, hneq⟩
        have ha'z : (a' : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ha'_pos.ne'
        have hz : (n : ℤ) = (n₀ : ℤ) := mul_left_cancel₀ ha'z (by linarith)
        exact_mod_cast hz
      · rintro rfl; exact ⟨hn₀_pos, hn₀_gt, hn₀_eq⟩
    rw [hsing, Set.encard_singleton]
  · have hemp :
        {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧ (a' : ℤ) * (n : ℤ) + b' = 1} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      exact fun n hn ↦ hcond ((exists_linear_eq_one_iff ha b).mp ⟨n, hn⟩)
    rw [hemp, Set.encard_empty]

/-- When `radical (Int.gcd a b) ∣ a / Int.gcd a b`, `rho a b` is `1` if `b' ≤ 0` and
`a' ∣ 1 - b'`, and `0` otherwise. -/
theorem rho_of_radical_dvd {a : ℕ} (ha : 0 < a) (b : ℤ)
    (h : UniqueFactorizationMonoid.radical (Int.gcd a b) ∣ a / Int.gcd a b) :
    rho a b =
      if b / (Int.gcd a b : ℤ) ≤ 0 ∧ ((a / Int.gcd a b : ℕ) : ℤ) ∣ 1 - b / (Int.gcd a b : ℤ)
      then 1 else 0 := by
  set g := Int.gcd a b
  set a' := a / g
  set b' := b / (g : ℤ)
  have hg_pos : 0 < g := gcd_pos_of_pos_left ha b
  have hset_eq :
      radicalSet a b =
        {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧ (a' : ℤ) * (n : ℤ) + b' = 1} := by
    ext n
    simp only [mem_radicalSet_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ and_congr_right fun hgt ↦ ?_
    have hm_int : 0 < (a' : ℤ) * (n : ℤ) + b' := (gt_neg_div_iff_reduced_pos ha b n).mp hgt
    set m : ℕ := ((a' : ℤ) * (n : ℤ) + b').toNat
    have hm_pos : 0 < m := Int.lt_toNat.mpr hm_int
    have hm_coe : (m : ℤ) = (a' : ℤ) * (n : ℤ) + b' := Int.toNat_of_nonneg hm_int.le
    constructor
    · intro hrad_m
      have hrad_dvd_a' : UniqueFactorizationMonoid.radical m ∣ a' :=
        dvd_trans (UniqueFactorizationMonoid.radical_dvd_radical hrad_m hg_pos.ne' |>
          fun hr ↦ by rwa [UniqueFactorizationMonoid.radical_radical] at hr) h
      have hcop_m : m.Coprime a' := by
        have hcop := (coprime_reduced_linear ha b n).symm
        have habs : ((a' : ℤ) * (n : ℤ) + b').natAbs = m := by
          rw [← hm_coe, Int.natAbs_natCast]
        rwa [habs] at hcop
      have hrad_cop : (UniqueFactorizationMonoid.radical m).Coprime a' :=
        hcop_m.coprime_dvd_left radical_dvd_self
      have hrad1 : UniqueFactorizationMonoid.radical m = 1 :=
        Nat.eq_one_of_dvd_coprimes hrad_cop dvd_rfl hrad_dvd_a'
      have hm1 : m = 1 := by
        have := Nat.radical_eq_one_iff.mp hrad1
        omega
      rw [← hm_coe, hm1]
      rfl
    · intro heq1
      have hm1 : m = 1 := by
        have : (m : ℤ) = 1 := hm_coe.trans heq1
        exact_mod_cast this
      change UniqueFactorizationMonoid.radical m ∣ g
      rw [hm1, UniqueFactorizationMonoid.radical_one]
      exact one_dvd g
  rw [rho_def, hset_eq, encard_linear_eq_one ha b]

private lemma primeFactors_tauPart_radical (a' g : ℕ) :
    (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors =
      g.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ a') := by
  rw [tauPart_primeFactors, ← Int.radical_natAbs_eq_radical]
  simp only [Int.natAbs_natCast, Nat.primeFactors_radical, Int.natCast_dvd_natCast]

/-- Four-way equivalence characterizing when `rho a b = ⊤`. -/
theorem rho_eq_top_tfae {a : ℕ} (ha : 0 < a) (b : ℤ) :
    let g := Int.gcd a b
    let a' := a / g
    let b' := b / (g : ℤ)
    let Q := (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors
    List.TFAE [
      rho a b = ⊤,
      ∃ n ∈ radicalSet a b, 2 ≤ (a' : ℤ) * (n : ℤ) + b',
      ∃ α : ℕ → ℕ, 0 < ∑ q ∈ Q, α q ∧ ((∏ q ∈ Q, q ^ α q : ℕ) : ℤ) ≡ b' [ZMOD a'],
      ¬ UniqueFactorizationMonoid.radical g ∣ a' ∧
        ∃ α : ℕ → ℕ, ((∏ q ∈ Q, q ^ α q : ℕ) : ℤ) ≡ b' [ZMOD a']
    ] := by
  dsimp only
  set g := Int.gcd a b
  set a' := a / g
  set b' := b / (g : ℤ)
  set Q := (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors
  have hg_pos : 0 < g := gcd_pos_of_pos_left ha b
  have ha'_pos : 0 < a' := div_gcd_pos ha b
  have hQ_eq : Q = g.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ a') :=
    primeFactors_tauPart_radical a' g
  tfae_have 1 → 2 := by
    intro htop
    have hinf : (radicalSet a b).Infinite := by
      by_contra hfin
      have hlt : (radicalSet a b).encard < ⊤ :=
        (Set.not_infinite.mp hfin).encard_lt_top
      rw [← rho_def, htop] at hlt
      exact lt_irrefl ⊤ hlt
    obtain ⟨n₁, hn₁⟩ := hinf.nonempty
    obtain ⟨n₂, hn₂, hne⟩ := (hinf.sdiff (Set.finite_singleton n₁)).nonempty
    have h1_pos : 0 < (a' : ℤ) * (n₁ : ℤ) + b' :=
      (gt_neg_div_iff_reduced_pos ha b n₁).mp hn₁.2.1
    have h2_pos : 0 < (a' : ℤ) * (n₂ : ℤ) + b' :=
      (gt_neg_div_iff_reduced_pos ha b n₂).mp hn₂.2.1
    have hne_val : (a' : ℤ) * (n₁ : ℤ) + b' ≠ (a' : ℤ) * (n₂ : ℤ) + b' := by
      intro heq
      have ha'z : (a' : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ha'_pos.ne'
      have hz : (n₁ : ℤ) = (n₂ : ℤ) := mul_left_cancel₀ ha'z (by linarith)
      exact hne (by exact_mod_cast hz.symm)
    by_cases hge : 2 ≤ (a' : ℤ) * (n₁ : ℤ) + b'
    · exact ⟨n₁, hn₁, hge⟩
    · exact ⟨n₂, hn₂, by omega⟩
  tfae_have 2 → 3 := by
    rintro ⟨n, hn, hge2⟩
    set m : ℕ := ((a' : ℤ) * (n : ℤ) + b').toNat
    have hm2 : 2 ≤ m := by omega
    have hm_coe : (m : ℤ) = (a' : ℤ) * (n : ℤ) + b' := Int.toNat_of_nonneg (by omega)
    have hm_cop : m.Coprime a' := by
      have h := (coprime_reduced_linear ha b n).symm
      have habs : ((a' : ℤ) * (n : ℤ) + b').natAbs = m := by rw [← hm_coe, Int.natAbs_natCast]
      rwa [habs] at h
    have hpf_sub : m.primeFactors ⊆ Q := by
      rw [hQ_eq]
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpg : p ∈ g.primeFactors := (Nat.radical_dvd_iff hg_pos.ne').mp hn.2.2 hp
      have hpa' : ¬ p ∣ a' := fun hdvd ↦
        hpp.not_dvd_one (hm_cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hdvd)
      exact Finset.mem_filter.mpr ⟨hpg, hpa'⟩
    refine ⟨fun q ↦ m.factorization q, ?_, ?_⟩
    · obtain ⟨p, hpp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hp : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpm, by omega⟩
      have hp_pos : 0 < m.factorization p := hpp.factorization_pos_of_dvd (by omega) hpm
      exact lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hpf_sub hp))
    · have hprod : ∏ q ∈ Q, q ^ m.factorization q = m := by
        rw [← Finset.prod_subset hpf_sub (fun q _ hqm ↦ by
          have h0 : m.factorization q = 0 :=
            Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
          rw [h0, pow_zero])]
        exact Nat.prod_factorization_pow_eq_self (by omega)
      rw [hprod, hm_coe, Int.modEq_iff_dvd]
      exact ⟨-n, by ring⟩
  tfae_have 3 → 4 := by
    rintro ⟨α, hsum, hmod⟩
    have hQ_ne : Q.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
      exact lt_irrefl 0 hsum
    obtain ⟨q, hq⟩ := hQ_ne
    rw [hQ_eq, Finset.mem_filter] at hq
    have hndvd : ¬ UniqueFactorizationMonoid.radical g ∣ a' := by
      rw [Nat.radical_dvd_iff ha'_pos.ne']
      intro hsub
      exact hq.2 (Nat.dvd_of_mem_primeFactors (hsub hq.1))
    exact ⟨hndvd, α, hmod⟩
  tfae_have 4 → 1 := by
    rintro ⟨hndvd, α, hmod⟩
    set r₀ : ℕ := ∏ q ∈ Q, q ^ α q
    have hr₀_pos : 0 < r₀ := Finset.prod_pos fun q hq ↦
      pow_pos (Nat.pos_of_mem_primeFactors (hQ_eq ▸ hq |> Finset.mem_filter.mp).1) _
    have hr₀_rad : UniqueFactorizationMonoid.radical r₀ ∣ g := by
      rw [Nat.radical_dvd_iff hg_pos.ne']
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      rcases (Prime.dvd_finsetProd_iff hpp.prime _).mp (Nat.dvd_of_mem_primeFactors hp) with
        ⟨q, hq, hpq⟩
      have hq' := Finset.mem_filter.mp (hQ_eq ▸ hq)
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq'.1
      have hpeq : p = q := ((hqp.dvd_iff_eq hpp.ne_one).mp (hpp.dvd_of_dvd_pow hpq)).symm
      exact hpeq ▸ hq'.1
    have hr₀_cop : r₀.Coprime a' := by
      refine Nat.Coprime.prod_left fun q hq ↦ ?_
      have hq' := Finset.mem_filter.mp (hQ_eq ▸ hq)
      exact ((Nat.prime_of_mem_primeFactors hq'.1).coprime_iff_not_dvd.mpr hq'.2).pow_left _
    by_cases hr2 : 2 ≤ r₀
    · exact rho_eq_top_of_witness ha b hr2 hr₀_rad hr₀_cop hmod
    · have hr1 : r₀ = 1 := by omega
      obtain ⟨p, hpp, hpg, hpa'⟩ := exists_prime_dvd_not_dvd_of_not_radical_dvd ha'_pos hndvd
      have hcop_p : p.Coprime a' := hpp.coprime_iff_not_dvd.mpr hpa'
      set k := orderOf (p : ZMod a')
      have hk_pos : 0 < k := orderOf_natCast_zmod_pos ha'_pos hcop_p
      have hpk2 : 2 ≤ p ^ k := le_trans hpp.two_le (Nat.le_self_pow hk_pos.ne' p)
      have hrad_pk : UniqueFactorizationMonoid.radical (p ^ k) ∣ g := by
        rw [UniqueFactorizationMonoid.radical_pow p hk_pos.ne',
          UniqueFactorizationMonoid.radical_of_prime hpp.prime]
        simpa using hpg
      have hpk_mod : ((p ^ k : ℕ) : ℤ) ≡ b' [ZMOD a'] := by
        have h1 : ((p ^ k : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD a'] :=
          Int.natCast_modEq_iff.mpr (pow_orderOf_modEq_one ha'_pos)
        rw [hr1] at hmod
        exact h1.trans hmod
      exact rho_eq_top_of_witness ha b hpk2 hrad_pk (hcop_p.pow_left k) hpk_mod
  tfae_finish

/-- Trichotomy: for all `0 < a` and `b : ℤ`, `rho a b` belongs to `{0, 1, ⊤}`. -/
theorem rho_mem_zero_one_top {a : ℕ} (ha : 0 < a) (b : ℤ) :
    rho a b = 0 ∨ rho a b = 1 ∨ rho a b = ⊤ := by
  set a' := a / Int.gcd a b
  set b' := b / (Int.gcd a b : ℤ)
  have ha'_pos : 0 < a' := div_gcd_pos ha b
  by_cases hemp : radicalSet a b = ∅
  · left
    rw [rho_def, hemp, Set.encard_empty]
  · by_cases hge2 : ∃ n ∈ radicalSet a b, 2 ≤ (a' : ℤ) * (n : ℤ) + b'
    · right; right
      exact ((rho_eq_top_tfae ha b).out 1 2).mpr hge2
    · right; left
      obtain ⟨n₀, hn₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have huniq : radicalSet a b = {n₀} := by
        ext n
        simp only [Set.mem_singleton_iff]
        constructor
        · intro hn
          have h1 : (a' : ℤ) * (n : ℤ) + b' = 1 := by
            have hpos : 0 < (a' : ℤ) * (n : ℤ) + b' :=
              (gt_neg_div_iff_reduced_pos ha b n).mp hn.2.1
            have hnot2 : ¬ 2 ≤ (a' : ℤ) * (n : ℤ) + b' := fun h ↦ hge2 ⟨n, hn, h⟩
            omega
          have h0 : (a' : ℤ) * (n₀ : ℤ) + b' = 1 := by
            have hpos : 0 < (a' : ℤ) * (n₀ : ℤ) + b' :=
              (gt_neg_div_iff_reduced_pos ha b n₀).mp hn₀.2.1
            have hnot2 : ¬ 2 ≤ (a' : ℤ) * (n₀ : ℤ) + b' := fun h ↦ hge2 ⟨n₀, hn₀, h⟩
            omega
          have ha'z : (a' : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ha'_pos.ne'
          have hz : (n : ℤ) = (n₀ : ℤ) := mul_left_cancel₀ ha'z (by linarith)
          exact_mod_cast hz
        · rintro rfl; exact hn₀
      rw [rho_def, huniq, Set.encard_singleton]

end Determination

/-! ### Computable Decision Algorithms and Concrete Examples -/

section Algorithms

/-- Computable multiplicative order of `q` modulo `m`, returning the least `k ∈ {1, …, m}` with
`q ^ k % m = 1 % m` (and `1` if no such `k` exists). -/
def mulOrderMod (m q : ℕ) : ℕ :=
  ((List.range' 1 m).find? (fun k ↦ q ^ k % m == 1 % m)).getD 1

/-- Unfolding identity for `mulOrderMod`. -/
theorem mulOrderMod_def (m q : ℕ) :
    mulOrderMod m q = ((List.range' 1 m).find? (fun k ↦ q ^ k % m == 1 % m)).getD 1 :=
  rfl

private lemma mulOrderMod_eq_orderOf {m q : ℕ} (hm : 0 < m) (hcop : q.Coprime m) :
    mulOrderMod m q = orderOf (q : ZMod m) := by
  have : NeZero m := ⟨hm.ne'⟩
  set d := orderOf (q : ZMod m)
  have hd_pos : 0 < d := orderOf_natCast_zmod_pos hm hcop
  have hd_le : d ≤ m := by
    have hd_le_card : d ≤ Fintype.card (ZMod m) := by
      have hunit : IsUnit (q : ZMod m) := isUnit_natCast_zmod hm hcop
      obtain ⟨u, hu⟩ := hunit
      have h1 : orderOf u = d := by
        dsimp only [d]
        rw [← hu, orderOf_units]
      calc
        d = orderOf u := h1.symm
        _ ≤ Fintype.card (ZMod m)ˣ := orderOf_le_card_univ
        _ ≤ Fintype.card (ZMod m) := Fintype.card_le_of_injective Units.val Units.val_injective
    simpa [ZMod.card] using hd_le_card
  have hpred : ∀ k : ℕ, (q ^ k % m == 1 % m) = true ↔ q ^ k ≡ 1 [MOD m] := fun k ↦ by
    simp [Nat.ModEq]
  have hd_mem : d ∈ List.range' 1 m := by
    rw [List.mem_range']
    exact ⟨d - 1, by omega, by omega⟩
  have hd_true : (q ^ d % m == 1 % m) = true :=
    (hpred d).mpr (pow_orderOf_modEq_one hm)
  have hfind_some : ∃ k, (List.range' 1 m).find? (fun k ↦ q ^ k % m == 1 % m) = some k := by
    cases h : (List.range' 1 m).find? (fun k ↦ q ^ k % m == 1 % m) with
    | none =>
      have hfalse := List.find?_eq_none.mp h d hd_mem
      exact absurd hd_true hfalse
    | some k => exact ⟨k, rfl⟩
  obtain ⟨k, hk⟩ := hfind_some
  have hk_prop : k ∈ List.range' 1 m ∧ (q ^ k % m == 1 % m) = true :=
    ⟨List.mem_of_find?_eq_some hk, List.find?_some (p := fun k ↦ q ^ k % m == 1 % m) hk⟩
  have hk_pos : 0 < k := by
    rw [List.mem_range'] at hk_prop
    rcases hk_prop.1 with ⟨i, _, rfl⟩
    omega
  have hk_mod : q ^ k ≡ 1 [MOD m] := (hpred k).mp hk_prop.2
  have hk_pow : (q : ZMod m) ^ k = 1 := by
    have := (ZMod.natCast_eq_natCast_iff (q ^ k) 1 m).mpr hk_mod
    simpa [Nat.cast_pow] using this
  have hd_dvd_k : d ∣ k := orderOf_dvd_of_pow_eq_one hk_pow
  have hd_le_k : d ≤ k := Nat.le_of_dvd hk_pos hd_dvd_k
  have hk_le_d : k ≤ d := by
    by_contra hlt
    push Not at hlt
    obtain ⟨_, as, bs, hsplit, hnone⟩ := List.find?_eq_some_iff_append.mp hk
    have hlen_lt : d - 1 < as.length := by
      have hget_k : (List.range' 1 m)[as.length]? = some k := by
        rw [hsplit]; simp
      have hlen_le : as.length < m := by
        have : as.length < (List.range' 1 m).length := by
          rw [hsplit]; simp
        simpa using this
      have hval : (List.range' 1 m)[as.length]? = some (1 + as.length) := by
        simp [hlen_le]
      have hk_eq : k = 1 + as.length := by
        have := hget_k.symm.trans hval
        exact Option.some.inj this
      omega
    have hd_in_as : d ∈ as := by
      have hget_d : (List.range' 1 m)[d - 1]? = some d := by
        simp [show d - 1 < m by omega, show 1 + (d - 1) = d by omega]
      rw [hsplit, List.getElem?_append_left hlen_lt] at hget_d
      exact List.mem_of_getElem? hget_d
    have hcontra := hnone d hd_in_as
    simp [hd_true] at hcontra
  have hkeq : k = d := le_antisymm hk_le_d hd_le_k
  simp [mulOrderMod, hk, hkeq]

/-- Computable list of residues modulo `m` generated by powers of the elements of `qs`. -/
def reachableModList (m : ℕ) (qs : List ℕ) : List ℕ :=
  qs.foldr
    (fun q S ↦
      (S.flatMap fun r ↦ (List.range (mulOrderMod m q)).map fun e ↦ (r * q ^ e) % m).dedup)
    [1 % m]

/-- Unfolding identity for `reachableModList`. -/
theorem reachableModList_def (m : ℕ) (qs : List ℕ) :
    reachableModList m qs =
      qs.foldr
        (fun q S ↦
          (S.flatMap fun r ↦ (List.range (mulOrderMod m q)).map fun e ↦ (r * q ^ e) % m).dedup)
        [1 % m] :=
  rfl

private lemma mem_reachableModList_iff {m : ℕ} (hm : 0 < m) :
    ∀ {qs : List ℕ}, qs.Nodup → (∀ q ∈ qs, q.Coprime m) →
      ∀ r : ℕ, r ∈ reachableModList m qs ↔
        r < m ∧ ∃ α : ℕ → ℕ, (∏ q ∈ qs.toFinset, q ^ α q) % m = r
  | [], _, _, r => by
    simp only [reachableModList, List.foldr_nil, List.mem_singleton, List.toFinset_nil,
      Finset.prod_empty, exists_const]
    constructor
    · rintro rfl; exact ⟨Nat.mod_lt 1 hm, rfl⟩
    · rintro ⟨_, h⟩; exact h.symm
  | q :: tl, hnodup, hcop, r => by
    obtain ⟨hq_not_mem, htl_nodup⟩ := List.nodup_cons.mp hnodup
    have hq_cop : q.Coprime m := hcop q (List.mem_cons_self ..)
    have htl_cop : ∀ p ∈ tl, p.Coprime m := fun p hp ↦ hcop p (List.mem_cons_of_mem q hp)
    have ih := mem_reachableModList_iff hm htl_nodup htl_cop
    have hord_pos : 0 < mulOrderMod m q := by
      rw [mulOrderMod_eq_orderOf hm hq_cop]
      exact orderOf_natCast_zmod_pos hm hq_cop
    have hpow_ord : q ^ mulOrderMod m q ≡ 1 [MOD m] := by
      rw [mulOrderMod_eq_orderOf hm hq_cop]
      exact pow_orderOf_modEq_one hm
    simp only [reachableModList, List.foldr_cons, List.mem_dedup, List.mem_flatMap, List.mem_map,
      List.mem_range, List.toFinset_cons]
    have hq_not_fin : q ∉ tl.toFinset := by simpa using hq_not_mem
    constructor
    · rintro ⟨r', hr', e, _, rfl⟩
      obtain ⟨_, α, hα⟩ := (ih r').mp hr'
      refine ⟨Nat.mod_lt _ hm, Function.update α q e, ?_⟩
      rw [Finset.prod_insert hq_not_fin, Function.update_self]
      have htl_prod : ∏ p ∈ tl.toFinset, p ^ Function.update α q e p =
          ∏ p ∈ tl.toFinset, p ^ α p := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hne : p ≠ q := fun heq ↦ hq_not_fin (heq ▸ hp)
        rw [Function.update_of_ne hne]
      rw [htl_prod, mul_comm, Nat.mul_mod, hα]
      simp [Nat.mul_mod]
    · rintro ⟨hr_lt, α, hα⟩
      rw [Finset.prod_insert hq_not_fin] at hα
      set r' := (∏ p ∈ tl.toFinset, p ^ α p) % m
      have hr'_mem : r' ∈ reachableModList m tl :=
        (ih r').mpr ⟨Nat.mod_lt _ hm, α, rfl⟩
      set e := α q % mulOrderMod m q
      have he_lt : e < mulOrderMod m q := Nat.mod_lt _ hord_pos
      refine ⟨r', hr'_mem, e, he_lt, ?_⟩
      have hpow_red : q ^ (α q) ≡ q ^ e [MOD m] := by
        have hdiv_eq : α q = mulOrderMod m q * (α q / mulOrderMod m q) + e :=
          (Nat.div_add_mod (α q) (mulOrderMod m q)).symm
        conv_lhs => rw [hdiv_eq, pow_add, pow_mul]
        simpa [one_pow, one_mul] using (hpow_ord.pow (α q / mulOrderMod m q)).mul_right (q ^ e)
      have hmod_eq : (r' * q ^ e) % m = (q ^ α q * ∏ p ∈ tl.toFinset, p ^ α p) % m := by
        change r' * q ^ e ≡ q ^ α q * ∏ p ∈ tl.toFinset, p ^ α p [MOD m]
        have hr'_mod : r' ≡ ∏ p ∈ tl.toFinset, p ^ α p [MOD m] := Nat.mod_modEq _ m
        rw [mul_comm (q ^ α q)]
        exact hr'_mod.mul hpow_red.symm
      rw [hmod_eq, hα]

/-- Computable primality test via trial division. -/
def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p - 2)).all (fun d ↦ p % d != 0)

/-- Unfolding identity for `isPrimeBool`. -/
theorem isPrimeBool_def (p : ℕ) :
    isPrimeBool p = (decide (2 ≤ p) && (List.range' 2 (p - 2)).all (fun d ↦ p % d != 0)) :=
  rfl

private lemma isPrimeBool_eq_true_iff {p : ℕ} : isPrimeBool p = true ↔ p.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range',
    bne_iff_ne, ne_eq, Nat.prime_def_lt']
  constructor
  · rintro ⟨hp2, hall⟩
    refine ⟨hp2, fun d hd2 hdlt hdvd ↦ ?_⟩
    have hmem : ∃ i < p - 2, d = 2 + 1 * i := ⟨d - 2, by omega, by omega⟩
    exact hall d hmem (Nat.dvd_iff_mod_eq_zero.mp hdvd)
  · rintro ⟨hp2, hprime⟩
    refine ⟨hp2, fun d ⟨i, hi, hid⟩ hmod ↦ ?_⟩
    exact hprime d (by omega) (by omega) (Nat.dvd_iff_mod_eq_zero.mpr hmod)

/-- Computable decision procedure testing whether `rho a b = ⊤`. -/
def algo1 (a : ℕ) (b : ℤ) : Bool :=
  let g := Int.gcd a b
  let a' := a / g
  let b' := b / (g : ℤ)
  let qs := (List.range' 2 (g - 1)).filter (fun p ↦ isPrimeBool p && (g % p == 0) && (a' % p != 0))
  if qs.isEmpty then false
  else decide ((b' % (a' : ℤ)).toNat ∈ reachableModList a' qs)

/-- Unfolding identity for `algo1`. -/
theorem algo1_def (a : ℕ) (b : ℤ) :
    algo1 a b =
      let g := Int.gcd a b
      let a' := a / g
      let b' := b / (g : ℤ)
      let qs :=
        (List.range' 2 (g - 1)).filter (fun p ↦ isPrimeBool p && (g % p == 0) && (a' % p != 0))
      if qs.isEmpty then false
      else decide ((b' % (a' : ℤ)).toNat ∈ reachableModList a' qs) :=
  rfl

/-- Computable decision procedure evaluating `rho a b : ℕ∞`. -/
def algo2 (a : ℕ) (b : ℤ) : ℕ∞ :=
  if algo1 a b then ⊤
  else
    let g := Int.gcd a b
    let a' := a / g
    let b' := b / (g : ℤ)
    if b' ≤ 0 ∧ (a' : ℤ) ∣ 1 - b' then 1 else 0

/-- Unfolding identity for `algo2`. -/
theorem algo2_def (a : ℕ) (b : ℤ) :
    algo2 a b =
      if algo1 a b then ⊤
      else
        let g := Int.gcd a b
        let a' := a / g
        let b' := b / (g : ℤ)
        if b' ≤ 0 ∧ (a' : ℤ) ∣ 1 - b' then 1 else 0 :=
  rfl

/-- Correctness of `algo1`: `algo1 a b = true` if and only if `rho a b = ⊤`. -/
theorem algo1_eq_true_iff {a : ℕ} (ha : 0 < a) (b : ℤ) : algo1 a b = true ↔ rho a b = ⊤ := by
  set g := Int.gcd a b
  set a' := a / g
  set b' := b / (g : ℤ)
  have hg_pos : 0 < g := gcd_pos_of_pos_left ha b
  have ha'_pos : 0 < a' := div_gcd_pos ha b
  let qs := (List.range' 2 (g - 1)).filter (fun p ↦ isPrimeBool p && (g % p == 0) && (a' % p != 0))
  have hqs_nodup : qs.Nodup := List.Nodup.filter _ List.nodup_range'
  have hqs_fin : qs.toFinset = (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors := by
    rw [primeFactors_tauPart_radical]
    ext p
    simp only [qs, List.mem_toFinset, List.mem_filter, List.mem_range', Bool.and_eq_true,
      isPrimeBool_eq_true_iff, beq_iff_eq, bne_iff_ne, Finset.mem_filter, Nat.mem_primeFactors,
      ne_eq, hg_pos.ne', not_false_eq_true, and_true, ← Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨_, ⟨hpp, hpg⟩, hpa'⟩
      exact ⟨⟨hpp, hpg⟩, hpa'⟩
    · rintro ⟨⟨hpp, hpg⟩, hpa'⟩
      have hple : p ≤ g := Nat.le_of_dvd hg_pos hpg
      have hp2 : 2 ≤ p := hpp.two_le
      exact ⟨⟨p - 2, by omega, by omega⟩, ⟨hpp, hpg⟩, hpa'⟩
  have hqs_cop : ∀ q ∈ qs, q.Coprime a' := by
    intro q hq
    have hq_fin : q ∈ g.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ a') := by
      have : q ∈ qs.toFinset := List.mem_toFinset.mpr hq
      rwa [hqs_fin, primeFactors_tauPart_radical] at this
    have hq' := Finset.mem_filter.mp hq_fin
    exact (Nat.prime_of_mem_primeFactors hq'.1).coprime_iff_not_dvd.mpr hq'.2
  have hqs_nonempty_iff : qs.isEmpty = false ↔ ¬ UniqueFactorizationMonoid.radical g ∣ a' := by
    rw [List.isEmpty_eq_false_iff, Nat.radical_dvd_iff ha'_pos.ne', Finset.not_subset]
    constructor
    · intro hne
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil qs hne
      have hpf : p ∈ g.primeFactors.filter (fun q : ℕ ↦ ¬ q ∣ a') := by
        have : p ∈ qs.toFinset := List.mem_toFinset.mpr hp
        rwa [hqs_fin, primeFactors_tauPart_radical] at this
      obtain ⟨hpg, hpa'⟩ := Finset.mem_filter.mp hpf
      exact ⟨p, hpg, fun h ↦ hpa' (Nat.dvd_of_mem_primeFactors h)⟩
    · rintro ⟨p, hpg, hpa'⟩
      have hndvd : ¬ p ∣ a' := fun hdvd ↦
        hpa' (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpg, hdvd, ha'_pos.ne'⟩)
      have hp_fin : p ∈ qs.toFinset := by
        rw [hqs_fin, primeFactors_tauPart_radical]
        exact Finset.mem_filter.mpr ⟨hpg, hndvd⟩
      exact List.ne_nil_of_mem (List.mem_toFinset.mp hp_fin)
  have hmod_iff :
      ∀ N : ℕ, (N : ℤ) ≡ b' [ZMOD a'] ↔ N % a' = (b' % (a' : ℤ)).toNat := fun N ↦ by
    have hnonneg : 0 ≤ b' % (a' : ℤ) := Int.emod_nonneg b' (Int.natCast_ne_zero.mpr ha'_pos.ne')
    have hcoe : ((b' % (a' : ℤ)).toNat : ℤ) = b' % (a' : ℤ) := Int.toNat_of_nonneg hnonneg
    change (N : ℤ) % (a' : ℤ) = b' % (a' : ℤ) ↔ N % a' = (b' % (a' : ℤ)).toNat
    conv_lhs => rw [← hcoe, ← Int.natCast_emod, Int.natCast_inj]
  have hb'_lt : (b' % (a' : ℤ)).toNat < a' := by
    have hnonneg : 0 ≤ b' % (a' : ℤ) := Int.emod_nonneg b' (Int.natCast_ne_zero.mpr ha'_pos.ne')
    have hlt : b' % (a' : ℤ) < (a' : ℤ) := Int.emod_lt_of_pos b' (Int.natCast_pos.mpr ha'_pos)
    omega
  have h14 :
      rho a b = ⊤ ↔
        ¬ UniqueFactorizationMonoid.radical g ∣ a' ∧
          ∃ α : ℕ → ℕ,
            ((∏ q ∈ (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors,
              q ^ α q : ℕ) : ℤ) ≡ b' [ZMOD a'] :=
    (rho_eq_top_tfae ha b).out 1 4
  rw [h14]
  dsimp only [algo1]
  change (if qs.isEmpty then false
    else decide ((b' % (a' : ℤ)).toNat ∈ reachableModList a' qs)) = true ↔ _
  cases hne : qs.isEmpty with
  | true =>
    simp only [↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    intro hndvd
    have hfalse := hqs_nonempty_iff.mpr hndvd
    rw [hne] at hfalse
    exact Bool.noConfusion hfalse
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    rw [mem_reachableModList_iff ha'_pos hqs_nodup hqs_cop, hqs_fin]
    constructor
    · rintro ⟨_, α, hα⟩
      exact ⟨hqs_nonempty_iff.mp hne, α, (hmod_iff _).mpr hα⟩
    · rintro ⟨_, α, hα⟩
      exact ⟨hb'_lt, α, (hmod_iff _).mp hα⟩

/-- Correctness of `algo2`: `algo2 a b = rho a b` for all `0 < a` and `b : ℤ`. -/
theorem algo2_eq_rho {a : ℕ} (ha : 0 < a) (b : ℤ) : algo2 a b = rho a b := by
  set g := Int.gcd a b
  set a' := a / g
  set b' := b / (g : ℤ)
  dsimp only [algo2]
  cases h1 : algo1 a b with
  | true =>
    simp only [↓reduceIte]
    exact ((algo1_eq_true_iff ha b).mp h1).symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot_top : rho a b ≠ ⊤ := fun htop ↦ by
      have ht := (algo1_eq_true_iff ha b).mpr htop
      rw [h1] at ht
      exact Bool.noConfusion ht
    have hnot_ge2 : ¬ ∃ n ∈ radicalSet a b, 2 ≤ (a' : ℤ) * (n : ℤ) + b' :=
      fun h ↦ hnot_top (((rho_eq_top_tfae ha b).out 1 2).mpr h)
    have hset_eq :
        radicalSet a b =
          {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧ (a' : ℤ) * (n : ℤ) + b' = 1} := by
      ext n
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hn
        have hpos : 0 < (a' : ℤ) * (n : ℤ) + b' := (gt_neg_div_iff_reduced_pos ha b n).mp hn.2.1
        have hnot2 : ¬ 2 ≤ (a' : ℤ) * (n : ℤ) + b' := fun h ↦ hnot_ge2 ⟨n, hn, h⟩
        exact ⟨hn.1, hn.2.1, by omega⟩
      · rintro ⟨hnpos, hngt, hneq1⟩
        simp only [mem_radicalSet_iff]
        have hm1 : ((a' : ℤ) * (n : ℤ) + b').toNat = 1 := by rw [hneq1]; rfl
        refine ⟨hnpos, hngt, ?_⟩
        change UniqueFactorizationMonoid.radical ((a' : ℤ) * (n : ℤ) + b').toNat ∣ g
        rw [hm1, UniqueFactorizationMonoid.radical_one]
        exact one_dvd g
    rw [rho_def, hset_eq, encard_linear_eq_one ha b]

/-- Concrete example: `rho 14 6 = 0`. -/
theorem exa1b_rho_14_6 : rho 14 6 = 0 := by
  rw [← algo2_eq_rho (by decide : 0 < 14)]
  dsimp only [algo2]
  rw [show algo1 14 6 = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)

/-- Concrete example: `rho 1 0 = 1`. -/
theorem exa2_rho_1_0 : rho 1 0 = 1 := by
  rw [← algo2_eq_rho (by decide : 0 < 1)]
  dsimp only [algo2]
  rw [show algo1 1 0 = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h

/-- Concrete example: `rho 6 10 = ⊤`. -/
theorem exa3_rho_6_10 : rho 6 10 = ⊤ := by
  rw [← algo2_eq_rho (by decide : 0 < 6)]
  dsimp only [algo2]
  rw [show algo1 6 10 = true by decide]
  simp only [↓reduceIte]

/-- Concrete example: `radicalSet 6 10` consists of all `n : ℕ` such that `3 * n + 5 = 2 ^ (2k + 1)`
for some `k ≥ 1`. -/
theorem exa3_radicalSet_6_10 :
    radicalSet 6 10 = {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ 3 * n + 5 = 2 ^ (2 * k + 1)} := by
  ext n
  have hgcd : Int.gcd (6 : ℕ) (10 : ℤ) = 2 := by decide
  have hgt : -((10 : ℤ) : ℝ) / ((6 : ℕ) : ℝ) < (n : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    norm_num
    linarith
  have htoNat :
      (((6 / Int.gcd (6 : ℕ) (10 : ℤ) : ℕ) : ℤ) * (n : ℤ) +
        (10 : ℤ) / (Int.gcd (6 : ℕ) (10 : ℤ) : ℤ)).toNat = 3 * n + 5 := by
    rw [hgcd]
    have : (3 : ℤ) * (n : ℤ) + 5 = ((3 * n + 5 : ℕ) : ℤ) := by push_cast; ring
    change ((3 : ℤ) * (n : ℤ) + 5).toNat = 3 * n + 5
    rw [this, Int.toNat_natCast]
  simp only [mem_radicalSet_iff, Set.mem_ofPred_eq]
  rw [htoNat, hgcd]
  constructor
  · rintro ⟨_, _, hrad⟩
    have hpf_sub : (3 * n + 5).primeFactors ⊆ {2} := by
      have h := (Nat.radical_dvd_iff (by decide : (2 : ℕ) ≠ 0)).mp hrad
      simpa [Nat.Prime.primeFactors Nat.prime_two] using h
    have hpow : 3 * n + 5 = 2 ^ (3 * n + 5).factorization 2 := by
      have h2_mem : 2 ∈ (3 * n + 5).primeFactors := by
        obtain ⟨p, hpp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : 3 * n + 5 ≠ 1)
        have hp : p ∈ (3 * n + 5).primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpm, by omega⟩
        have : p = 2 := Finset.mem_singleton.mp (hpf_sub hp)
        exact this ▸ hp
      have hpf_eq : (3 * n + 5).primeFactors = {2} :=
        Finset.Subset.antisymm hpf_sub (Finset.singleton_subset_iff.mpr h2_mem)
      calc
        3 * n + 5 = ∏ p ∈ (3 * n + 5).primeFactors, p ^ (3 * n + 5).factorization p :=
          (Nat.prod_factorization_pow_eq_self (by omega : 3 * n + 5 ≠ 0)).symm
        _ = 2 ^ (3 * n + 5).factorization 2 := by rw [hpf_eq, Finset.prod_singleton]
    rcases Nat.even_or_odd ((3 * n + 5).factorization 2) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso
      rw [hk] at hpow
      have hmod1 : 2 ^ (k + k) % 3 = 1 := by
        rw [← two_mul, pow_mul]
        have : (2 ^ 2) ^ k ≡ 1 ^ k [MOD 3] := (by decide : 2 ^ 2 ≡ 1 [MOD 3]).pow k
        simpa [Nat.ModEq] using this
      have hmod2 : (3 * n + 5) % 3 = 2 := by omega
      rw [hpow] at hmod2
      omega
    · rw [hk] at hpow
      refine ⟨k, ?_, hpow⟩
      by_contra hk0
      have hk' : k = 0 := by omega
      rw [hk'] at hpow
      omega
  · rintro ⟨k, hk, heq⟩
    have hge8 : 8 ≤ 2 ^ (2 * k + 1) := by
      have : 3 ≤ 2 * k + 1 := by omega
      exact le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide : 0 < 2) this)
    refine ⟨by omega, hgt, ?_⟩
    rw [heq, UniqueFactorizationMonoid.radical_pow 2 (Nat.succ_ne_zero _),
      UniqueFactorizationMonoid.radical_of_prime Nat.prime_two.prime]
    simp

end Algorithms

/-! ### Prime-Power Arithmetic Progressions $\rho(a, p^k + ax)$ -/

section PrimePowerFamily

private lemma gcd_prime_pow_eq_min {p a k : ℕ} (hp : p.Prime) (ha : 0 < a) :
    Nat.gcd a (p ^ k) = p ^ min k (a.factorization p) := by
  have hdvd : Nat.gcd a (p ^ k) ∣ p ^ k := Nat.gcd_dvd_right a (p ^ k)
  obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hr_dvd_a : p ^ r ∣ a := hr_eq ▸ Nat.gcd_dvd_left a (p ^ k)
  have hr_le_fac : r ≤ a.factorization p := (hp.pow_dvd_iff_le_factorization ha.ne').mp hr_dvd_a
  have hmin_dvd : p ^ min k (a.factorization p) ∣ Nat.gcd a (p ^ k) :=
    Nat.dvd_gcd ((hp.pow_dvd_iff_le_factorization ha.ne').mpr (min_le_right _ _))
      (Nat.pow_dvd_pow p (min_le_left _ _))
  have hmin_le : min k (a.factorization p) ≤ r := by
    rw [hr_eq] at hmin_dvd
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hmin_dvd
  rw [hr_eq, le_antisymm (le_min hr_le hr_le_fac) hmin_le]

/-- Explicit closed-form evaluation of `rho a (p ^ k + a * x)` for every prime `p`, positive
naturals `a, k`, and integer `x`. -/
theorem rho_prime_pow_add_mul {p a k : ℕ} (hp : p.Prime) (ha : 0 < a) (hk : 0 < k) (x : ℤ) :
    rho a ((p : ℤ) ^ k + (a : ℤ) * x) =
      if p ∣ a ∧ ¬ p ^ (k + 1) ∣ a then ⊤
      else if (x : ℝ) ≤ -((p : ℝ) ^ k) / (a : ℝ) ∧ (a : ℤ) ∣ (p : ℤ) ^ k - 1 then 1
      else if (x : ℝ) ≤ -((p : ℝ) ^ k) / (a : ℝ) ∧ p ^ (k + 1) ∣ a then 1
      else 0 := by
  set b : ℤ := (p : ℤ) ^ k + (a : ℤ) * x
  set g : ℕ := Int.gcd a b
  set a' : ℕ := a / g
  set b' : ℤ := b / (g : ℤ)
  set ℓ : ℕ := a.factorization p
  have ha'_pos : 0 < a' := div_gcd_pos ha b
  have hgcd_eq : g = p ^ min k ℓ := by
    have hmod : b ≡ (p : ℤ) ^ k [ZMOD a] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-x, by dsimp only [b]; ring⟩
    have h1 : Int.gcd b a = Int.gcd ((p : ℤ) ^ k) a := int_gcd_eq_of_modEq hmod
    have h2 : g = Nat.gcd a (p ^ k) := by
      change Nat.gcd a b.natAbs = Nat.gcd a (p ^ k)
      rw [Nat.gcd_comm]
      have h1' : Nat.gcd b.natAbs a = Nat.gcd ((p : ℤ) ^ k).natAbs a := h1
      rw [h1', Nat.gcd_comm, Int.natAbs_pow, Int.natAbs_natCast]
    exact h2.trans (gcd_prime_pow_eq_min hp ha)
  have hpdvd_iff : p ∣ a ↔ 1 ≤ ℓ := by
    simpa [pow_one] using hp.pow_dvd_iff_le_factorization (k := 1) ha.ne'
  have hpk1_iff : p ^ (k + 1) ∣ a ↔ k + 1 ≤ ℓ :=
    hp.pow_dvd_iff_le_factorization ha.ne'
  have hb_le_iff : b ≤ 0 ↔ (x : ℝ) ≤ -((p : ℝ) ^ k) / (a : ℝ) := by
    have ha_real : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    rw [le_div_iff₀ ha_real]
    constructor
    · intro h
      have hr : (b : ℝ) ≤ 0 := by exact_mod_cast h
      dsimp only [b] at hr
      push_cast at hr
      linarith
    · intro h
      have hr : (b : ℝ) ≤ 0 := by dsimp only [b]; push_cast; linarith
      exact_mod_cast hr
  have hb'_le_iff : b' ≤ 0 ↔ (x : ℝ) ≤ -((p : ℝ) ^ k) / (a : ℝ) := by
    rw [← hb_le_iff]
    have hg_pos : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr (gcd_pos_of_pos_left ha b)
    have hmul : b' * (g : ℤ) = b := int_div_gcd_mul_gcd a b
    constructor <;> intro h <;> nlinarith
  by_cases hmid : p ∣ a ∧ ¬ p ^ (k + 1) ∣ a
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmid h]
    have h1_le : 1 ≤ ℓ := hpdvd_iff.mp hmid.1
    have hle_k : ℓ ≤ k := by have := mt hpk1_iff.mpr hmid.2; omega
    have hg_p : g = p ^ ℓ := by rw [hgcd_eq, min_eq_right hle_k]
    have hrad_g : UniqueFactorizationMonoid.radical g = p := by
      rw [hg_p, UniqueFactorizationMonoid.radical_pow p (by omega),
        UniqueFactorizationMonoid.radical_of_prime hp.prime]
      simp
    have hpa' : ¬ p ∣ a' := by
      intro hdvd
      have hmul : a' * p ^ ℓ = a := by rw [← hg_p]; exact div_gcd_mul_gcd b
      have hpow_dvd : p ^ (ℓ + 1) ∣ a := by
        obtain ⟨c, hc⟩ := hdvd
        exact ⟨c, by rw [← hmul, hc]; ring⟩
      have := (hp.pow_dvd_iff_le_factorization ha.ne').mp hpow_dvd
      omega
    have hndvd : ¬ UniqueFactorizationMonoid.radical g ∣ a' := by rwa [hrad_g]
    have hp_mem_Q : p ∈ (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors := by
      rw [primeFactors_tauPart_radical, Finset.mem_filter]
      refine ⟨Nat.mem_primeFactors.mpr ⟨hp, ?_, (gcd_pos_of_pos_left ha b).ne'⟩, hpa'⟩
      rw [hg_p]
      exact dvd_pow_self p (by omega)
    have hb'_eq : b' = (p : ℤ) ^ (k - ℓ) + (a' : ℤ) * x := by
      have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (gcd_pos_of_pos_left ha b).ne'
      have hmul_a : (a' : ℤ) * (g : ℤ) = (a : ℤ) := by exact_mod_cast div_gcd_mul_gcd b
      have hmul_p : (p : ℤ) ^ (k - ℓ) * (g : ℤ) = (p : ℤ) ^ k := by
        rw [hg_p]
        push_cast
        rw [← pow_add, Nat.sub_add_cancel hle_k]
      have hcheck : ((p : ℤ) ^ (k - ℓ) + (a' : ℤ) * x) * (g : ℤ) = b' * (g : ℤ) := by
        rw [int_div_gcd_mul_gcd, add_mul, hmul_p]
        dsimp only [b]
        linear_combination x * hmul_a
      exact mul_right_cancel₀ hg_ne hcheck.symm
    have h14 :
        rho a b = ⊤ ↔
          ¬ UniqueFactorizationMonoid.radical g ∣ a' ∧
            ∃ α : ℕ → ℕ,
              ((∏ q ∈ (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors,
                q ^ α q : ℕ) : ℤ) ≡ b' [ZMOD a'] :=
      (rho_eq_top_tfae ha b).out 1 4
    refine h14.mpr ⟨hndvd, fun q ↦ if q = p then k - ℓ else 0, ?_⟩
    have hprod :
        ∏ q ∈ (tauPart a' (UniqueFactorizationMonoid.radical g)).primeFactors,
          q ^ (if q = p then k - ℓ else 0) = p ^ (k - ℓ) := by
      rw [Finset.prod_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp]
      · intro hnot; exact absurd hp_mem_Q hnot
    rw [hprod, hb'_eq, Int.modEq_iff_dvd]
    push_cast
    exact ⟨x, by ring⟩
  · simp only [hmid, ↓reduceIte]
    by_cases hpa : p ∣ a
    · have hpk1 : p ^ (k + 1) ∣ a := by tauto
      have hnot_dvd_sub : ¬ (a : ℤ) ∣ (p : ℤ) ^ k - 1 := by
        intro hdvd
        have hp_dvd_sub : (p : ℤ) ∣ (p : ℤ) ^ k - 1 :=
          dvd_trans (Int.natCast_dvd_natCast.mpr hpa) hdvd
        have hp_dvd_pk : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self (p : ℤ) hk.ne'
        have hp_dvd_1 : (p : ℤ) ∣ 1 := by
          have := dvd_sub hp_dvd_pk hp_dvd_sub
          simpa using this
        exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp_dvd_1)
      have hle_fac : k + 1 ≤ ℓ := hpk1_iff.mp hpk1
      have hg_p : g = p ^ k := by rw [hgcd_eq, min_eq_left (by omega)]
      have hrad_g : UniqueFactorizationMonoid.radical g ∣ a' := by
        rw [hg_p, UniqueFactorizationMonoid.radical_pow p hk.ne',
          UniqueFactorizationMonoid.radical_of_prime hp.prime]
        simp only [normalize_eq]
        obtain ⟨c, hc⟩ := hpk1
        have ha'_eq : a' = p * c := by
          have hmul : a' * p ^ k = p * c * p ^ k := by
            conv_lhs => rw [← hg_p, div_gcd_mul_gcd, hc]
            ring
          exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) hmul
        exact ⟨c, ha'_eq⟩
      have hb'_eq : b' = 1 + (a' : ℤ) * x := by
        have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (gcd_pos_of_pos_left ha b).ne'
        have hmul_a : (a' : ℤ) * (g : ℤ) = (a : ℤ) := by exact_mod_cast div_gcd_mul_gcd b
        have hgz : (g : ℤ) = (p : ℤ) ^ k := by exact_mod_cast hg_p
        have hcheck : (1 + (a' : ℤ) * x) * (g : ℤ) = b' * (g : ℤ) := by
          rw [int_div_gcd_mul_gcd]
          dsimp only [b]
          linear_combination hgz + x * hmul_a
        exact mul_right_cancel₀ hg_ne hcheck.symm
      have ha'_dvd_1_sub : (a' : ℤ) ∣ 1 - b' := ⟨-x, by rw [hb'_eq]; ring⟩
      rw [rho_of_radical_dvd ha b hrad_g]
      change (if b' ≤ 0 ∧ (a' : ℤ) ∣ 1 - b' then 1 else 0) = _
      simp only [hb'_le_iff, ha'_dvd_1_sub, hnot_dvd_sub, hpk1, and_true, and_false, ↓reduceIte]
    · have hnot_pk1 : ¬ p ^ (k + 1) ∣ a := fun h ↦
        hpa (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) h)
      have hℓ0 : ℓ = 0 := by
        have := mt hpdvd_iff.mpr hpa
        omega
      have hg1 : g = 1 := by rw [hgcd_eq, hℓ0, min_eq_right (Nat.zero_le k), pow_zero]
      have ha'_eq : a' = a := by dsimp only [a']; rw [hg1, Nat.div_one]
      have hb'_eq : b' = b := by dsimp only [b']; rw [hg1]; simp
      have hrad_g : UniqueFactorizationMonoid.radical g ∣ a' := by
        rw [hg1, UniqueFactorizationMonoid.radical_one]; exact one_dvd _
      have hdvd_iff : (a : ℤ) ∣ 1 - b ↔ (a : ℤ) ∣ (p : ℤ) ^ k - 1 := by
        have h1 : 1 - b = -((p : ℤ) ^ k - 1) - (a : ℤ) * x := by dsimp only [b]; ring
        rw [h1]
        constructor
        · intro h
          have := dvd_add h (dvd_mul_right (a : ℤ) x)
          simpa using dvd_neg.mp (by simpa using this)
        · intro h
          exact dvd_sub (dvd_neg.mpr h) (dvd_mul_right (a : ℤ) x)
      rw [rho_of_radical_dvd ha b hrad_g]
      change (if b' ≤ 0 ∧ (a' : ℤ) ∣ 1 - b' then 1 else 0) = _
      rw [ha'_eq, hb'_eq]
      simp only [hb_le_iff, hdvd_iff, hnot_pk1, and_false, ↓reduceIte]

end PrimePowerFamily

end Papers.arxiv_2411_11065
