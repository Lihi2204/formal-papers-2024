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

public import PaperLib.NumberTheory.EulerProduct.MertensArithmeticProgression
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2411_11065.Basic

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Density Properties of Linear Totient Fractions $\varphi(an + b) / (cn + d)$

This module formalizes Lemma 7 (`\label{Thm2.4}`) and Section 3 (`\label{sec3}`) of Karin
Halupczok and Marvin Ohst, *"Density Properties of Fractions with Euler's Totient Function"*
(arXiv:2411.11065), unconditionally under standard Lean axioms:

* the Mertens-in-arithmetic-progressions asymptotic (`mertens_ap_asymp`), deduced from
  `EulerProduct.isEquivalent_mertensAPProd`;
* density of the linear totient fraction set $L = \{\varphi(an + b)/(cn + d) : n \in M\}$ in
  $(0, D]$ where $D = a \varphi(\gcd(a, b)) / (c \gcd(a, b))$, simultaneously subject to the
  three arithmetic restrictions on $q = (an + b)/\gcd(a, b)$: squarefreeness, coprimality to an
  arbitrary positive integer $t$, and having at most one prime factor $p \not\equiv 1 \pmod a$
  (of multiplicity $1$ with $a > 1$), together with the unrestricted and single-condition forms;
* the generalization to indices $n \equiv r \pmod m$
  (`linearAPRestrictedPhiFractionSet_dense_Ioc`, `linearAPPhiFractionSet_dense_Ioc`),
  representative independence (`gcd_ap_independent_of_rep`), the $m = 1$ reduction
  (`gcd_ap_one`), and the infinitude of values exceeding $D$ when $a \ge 2$, $b = 0$, $c > 0$,
  $d < 0$ (`infinite_linearPhiFraction_gt_densityLimit`);
* the limit superior and limit inferior formulas $\limsup \varphi(an + b)/(cn + d) = D$ and
  $\liminf \varphi(an + b)/(cn + d) = 0$ for $c > 0$ (together with eventual boundedness), and
  the corresponding reversed formulas for $c < 0$.

## Source correspondence

Corresponds to `PhiFractions_MO_KH_acceptedversion_for_Arxiv.tex`
(arXiv:2411.11065):
- Lemma `\label{Thm2.4}`: `mertens_ap_asymp`
- Theorem `\label{Thm3.1}`: `AtMostOneNonCongrOnePrime`, `linearRestrictedAdmissibleSet`,
  `linearRestrictedPhiFractionSet`, `linearPhiFractionSet_subset_Ioc`,
  `linearRestrictedPhiFractionSet_dense_Ioc`, `linearPhiFractionSet_dense_Ioc`,
  `linearPhiFractionSet_squarefree_dense_Ioc`, `linearPhiFractionSet_coprime_dense_Ioc`,
  `linearPhiFractionSet_atMostOneNonCongrOne_dense_Ioc`
- Corollary `\label{Cor3.3}`: `linearAPDensityLimit`, `linearAPAdmissibleSet`,
  `linearAPRestrictedAdmissibleSet`, `linearAPPhiFractionSet`,
  `linearAPRestrictedPhiFractionSet`, `linearAPPhiFractionSet_subset_Ioc`,
  `linearAPRestrictedPhiFractionSet_dense_Ioc`, `linearAPPhiFractionSet_dense_Ioc`
- Remarks `\label{note1}`, `\label{note2}`, `\label{Note4}`: `gcd_ap_independent_of_rep`,
  `gcd_ap_one`, `infinite_linearPhiFraction_gt_densityLimit`
- Corollary `\label{Thm3.4}` and negative-slope remark: `isBoundedUnder_linearPhiFraction`,
  `limsup_linearPhiFraction_eq`, `liminf_linearPhiFraction_eq_zero`,
  `limsup_linearPhiFraction_eq_zero_of_neg`, `liminf_linearPhiFraction_eq_of_neg`
-/

@[expose] public section

namespace Papers.arxiv_2411_11065

open Filter Finset
open scoped Asymptotics Topology

/-! ### Mertens's Theorem in Arithmetic Progressions -/

section MertensAP

/-- Asymptotic formula for the truncated Euler product over primes in a reduced residue class
$b \pmod a$: there exists $C > 0$ such that
$\prod_{p \le \lfloor x \rfloor,\, p \equiv b \pmod a} (1 - 1 / p) \sim
C / (\log x)^{1 / \varphi(a)}$ as $x \to \infty$. -/
theorem mertens_ap_asymp {a b : ℕ} (ha : 0 < a) (hcop : a.Coprime b) :
    ∃ C > (0 : ℝ),
      (fun x : ℝ ↦
        ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ b [MOD a]), (1 - 1 / (p : ℝ)))
      ~[Filter.atTop]
      (fun x : ℝ ↦ C / (Real.log x) ^ (1 / (a.totient : ℝ))) := by
  refine ⟨EulerProduct.mertensAPConst a b, EulerProduct.mertensAPConst_pos a b, ?_⟩
  simpa only [EulerProduct.mertensAPProd_apply] using
    EulerProduct.isEquivalent_mertensAPProd ha hcop

end MertensAP

/-! ### Density of Linear Totient Fractions Under Arithmetic Restrictions -/

section LinearFractionDensity

/-- Arithmetic restriction on a natural number `q` relative to modulus `a`: at most one prime
factor `p` of `q` fails to satisfy `p ≡ 1 [MOD a]`, and any such prime factor has multiplicity
`1` in `q` and satisfies `1 < a`. -/
def AtMostOneNonCongrOnePrime (a q : ℕ) : Prop :=
  (q.primeFactors.filter (fun p ↦ ¬ p ≡ 1 [MOD a])).card ≤ 1 ∧
    ∀ p ∈ q.primeFactors, ¬ p ≡ 1 [MOD a] → q.factorization p = 1 ∧ 1 < a

/-- Function-level unfolding identity for `AtMostOneNonCongrOnePrime`. -/
theorem atMostOneNonCongrOnePrime_def :
    AtMostOneNonCongrOnePrime = fun a q : ℕ ↦
      (q.primeFactors.filter (fun p ↦ ¬ p ≡ 1 [MOD a])).card ≤ 1 ∧
        ∀ p ∈ q.primeFactors, ¬ p ≡ 1 [MOD a] → q.factorization p = 1 ∧ 1 < a :=
  rfl

/-- Characterization of `AtMostOneNonCongrOnePrime`. -/
@[simp]
theorem atMostOneNonCongrOnePrime_iff (a q : ℕ) :
    AtMostOneNonCongrOnePrime a q ↔
      (q.primeFactors.filter (fun p ↦ ¬ p ≡ 1 [MOD a])).card ≤ 1 ∧
        ∀ p ∈ q.primeFactors, ¬ p ≡ 1 [MOD a] → q.factorization p = 1 ∧ 1 < a :=
  Iff.rfl

/-- The subset of `linearAdmissibleSet a b c d` satisfying simultaneously all three arithmetic
restrictions on $q = (an + b) / \gcd(a, b)$: squarefreeness, coprimality to `t`, and
`AtMostOneNonCongrOnePrime a q`. -/
noncomputable def linearRestrictedAdmissibleSet (a : ℕ) (b : ℤ) (c d : ℝ) (t : ℕ) : Set ℕ :=
  {n ∈ linearAdmissibleSet a b c d |
    let q := (a * (n : ℤ) + b).toNat / Int.gcd a b
    Squarefree q ∧ q.Coprime t ∧ AtMostOneNonCongrOnePrime a q}

/-- Unfolding identity for `linearRestrictedAdmissibleSet`. -/
theorem linearRestrictedAdmissibleSet_def (a : ℕ) (b : ℤ) (c d : ℝ) (t : ℕ) :
    linearRestrictedAdmissibleSet a b c d t =
      {n ∈ linearAdmissibleSet a b c d |
        let q := (a * (n : ℤ) + b).toNat / Int.gcd a b
        Squarefree q ∧ q.Coprime t ∧ AtMostOneNonCongrOnePrime a q} :=
  rfl

/-- Membership characterization for `linearRestrictedAdmissibleSet`. -/
@[simp]
theorem mem_linearRestrictedAdmissibleSet_iff {a : ℕ} {b : ℤ} {c d : ℝ} {t n : ℕ} :
    n ∈ linearRestrictedAdmissibleSet a b c d t ↔
      n ∈ linearAdmissibleSet a b c d ∧
        let q := (a * (n : ℤ) + b).toNat / Int.gcd a b
        Squarefree q ∧ q.Coprime t ∧ AtMostOneNonCongrOnePrime a q :=
  Iff.rfl

/-- The image of `linearRestrictedAdmissibleSet a b c d t` under `linearPhiFraction a b c d`. -/
noncomputable def linearRestrictedPhiFractionSet (a : ℕ) (b : ℤ) (c d : ℝ) (t : ℕ) : Set ℝ :=
  linearPhiFraction a b c d '' linearRestrictedAdmissibleSet a b c d t

/-- Unfolding identity for `linearRestrictedPhiFractionSet`. -/
theorem linearRestrictedPhiFractionSet_def (a : ℕ) (b : ℤ) (c d : ℝ) (t : ℕ) :
    linearRestrictedPhiFractionSet a b c d t =
      linearPhiFraction a b c d '' linearRestrictedAdmissibleSet a b c d t :=
  rfl

/-- Membership characterization for `linearRestrictedPhiFractionSet`. -/
@[simp]
theorem mem_linearRestrictedPhiFractionSet_iff {a : ℕ} {b : ℤ} {c d : ℝ} {t : ℕ} {x : ℝ} :
    x ∈ linearRestrictedPhiFractionSet a b c d t ↔
      ∃ n ∈ linearRestrictedAdmissibleSet a b c d t, linearPhiFraction a b c d n = x :=
  Iff.rfl

/-- Every admissible linear totient fraction lies in `(0, D]`. -/
theorem linearPhiFractionSet_subset_Ioc {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : 0 < c)
    (d : ℝ) :
    linearPhiFractionSet a b c d ⊆ Set.Ioc 0 (linearDensityLimit a b c) := by
  rintro x hx
  rcases mem_linearPhiFractionSet_iff.mp hx with ⟨n, hn, rfl⟩
  rcases mem_linearAdmissibleSet_iff.mp hn with ⟨_, hgt, hle⟩
  exact ⟨linearPhiFraction_pos ha hc hgt, hle⟩

private lemma prod_primes_coprime_of_not_mem {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {q : ℕ} (hq : q.Prime) (hqs : q ∉ s) : q.Coprime (∏ p ∈ s, p) := by
  refine Nat.Coprime.prod_right fun p hp ↦ ?_
  have hne : q ≠ p := fun heq ↦ hqs (heq ▸ hp)
  exact (Nat.coprime_primes hq (hs p hp)).mpr hne

private lemma prod_primes_squarefree {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    have hq : q.Prime := hs q (mem_insert_self q s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (mem_insert_of_mem hp)
    rw [prod_insert hqs, Nat.squarefree_mul (prod_primes_coprime_of_not_mem hs' hq hqs)]
    exact ⟨hq.squarefree, ih hs'⟩

private lemma prod_primes_primeFactors {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    have hq : q.Prime := hs q (mem_insert_self q s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 := (prod_pos fun p hp ↦ (hs' p hp).pos).ne'
    rw [prod_insert hqs, Nat.primeFactors_mul hq.ne_zero hprod_ne, hq.primeFactors, ih hs']
    ext p; simp

private lemma prod_primes_totient_div {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (((∏ p ∈ s, p).totient : ℕ) : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) =
      ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    have hq : q.Prime := hs q (mem_insert_self q s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (mem_insert_of_mem hp)
    have hcop := prod_primes_coprime_of_not_mem hs' hq hqs
    rw [prod_insert hqs, Nat.totient_mul hcop, prod_insert hqs, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm, ih hs', Nat.totient_prime hq]
    congr 1
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    rw [Nat.cast_sub hq.one_lt.le, Nat.cast_one]
    field_simp

private lemma prod_modEq_one {s : Finset ℕ} {a : ℕ} (hs : ∀ p ∈ s, p ≡ 1 [MOD a]) :
    (∏ p ∈ s, p) ≡ 1 [MOD a] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert q s hqs ih =>
    rw [prod_insert hqs]
    have hq := hs q (mem_insert_self q s)
    have hprod := ih fun p hp ↦ hs p (mem_insert_of_mem hp)
    simpa only [one_mul] using hq.mul hprod

private lemma exists_seq_restricted_tendsto {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : 0 < c)
    (d : ℝ) {t : ℕ} (ht : 0 < t) {x : ℝ} (hx0 : 0 < x)
    (hxD : x < linearDensityLimit a b c) :
    ∃ n : ℕ → ℕ,
      Tendsto n atTop atTop ∧
      (∀ᶠ k in atTop, n k ∈ linearRestrictedAdmissibleSet a b c d t) ∧
      Tendsto (fun k ↦ linearPhiFraction a b c d (n k)) atTop (𝓝 x) := by
  let D : ℝ := linearDensityLimit a b c
  have hD_pos : 0 < D := linearDensityLimit_pos ha b hc
  have hφa_pos : 0 < a.totient := Nat.totient_pos.mpr ha
  let A : ℝ := x ^ a.totient
  let B : ℝ := D ^ a.totient
  have hA_pos : 0 < A := pow_pos hx0 _
  have hAB : A < B := pow_lt_pow_left₀ hxD hx0.le hφa_pos.ne'
  have hAB_rpow : (A / B) ^ (1 / (a.totient : ℝ)) = x / D := by
    have hxD_pos : 0 < x / D := div_pos hx0 hD_pos
    have hφa_ne : (a.totient : ℝ) ≠ 0 := (Nat.cast_pos.mpr hφa_pos).ne'
    calc (A / B) ^ (1 / (a.totient : ℝ))
        = ((x / D) ^ a.totient) ^ (1 / (a.totient : ℝ)) := by rw [div_pow]
      _ = ((x / D) ^ (a.totient : ℝ)) ^ (1 / (a.totient : ℝ)) := by rw [Real.rpow_natCast]
      _ = (x / D) ^ ((a.totient : ℝ) * (1 / (a.totient : ℝ))) :=
          (Real.rpow_mul hxD_pos.le _ _).symm
      _ = x / D := by rw [mul_one_div_cancel hφa_ne, Real.rpow_one]
  let g : ℕ := Int.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b.natAbs ha
  have hg_dvd_a : g ∣ a := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (a : ℤ) b)
  have hg_dvd_b : (g : ℤ) ∣ b := Int.gcd_dvd_right (a : ℤ) b
  let a' : ℕ := a / g
  let b' : ℤ := b / (g : ℤ)
  have hga' : g * a' = a := Nat.mul_div_cancel' hg_dvd_a
  have hgb' : (g : ℤ) * b' = b := Int.mul_ediv_cancel' hg_dvd_b
  have ha'_pos : 0 < a' := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hga'; omega
  have hb'_abs : b'.natAbs = b.natAbs / g := by
    have hmul : g * b'.natAbs = b.natAbs := by
      have := congrArg Int.natAbs hgb'
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
    exact Nat.eq_div_of_mul_eq_right hg_pos.ne' hmul
  have hcop' : IsCoprime b' (a' : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change Nat.gcd b'.natAbs (a' : ℤ).natAbs = 1
    rw [Int.natAbs_natCast, hb'_abs, Nat.gcd_comm]
    exact (Nat.coprime_div_gcd_div_gcd hg_pos).gcd_eq_one
  let S : ℕ → Finset ℕ := fun k ↦
    (Finset.Ioc ⌊Real.exp (A * k)⌋₊ ⌊Real.exp (B * k)⌋₊).filter
      (fun p ↦ p.Prime ∧ p ≡ 1 [MOD a])
  let P : ℕ → ℕ := fun k ↦ ∏ p ∈ S k, p
  have hS_prime (k : ℕ) : ∀ p ∈ S k, p.Prime := fun _ hp ↦ (mem_filter.mp hp).2.1
  have hS_mod (k : ℕ) : ∀ p ∈ S k, p ≡ 1 [MOD a] := fun _ hp ↦ (mem_filter.mp hp).2.2
  have hP_pos (k : ℕ) : 0 < P k := prod_pos fun p hp ↦ (hS_prime k p hp).pos
  have hP_mod (k : ℕ) : P k ≡ 1 [MOD a] := prod_modEq_one (hS_mod k)
  let bound : ℕ → ℕ := fun k ↦ max ⌊Real.exp (B * k)⌋₊ (max k (max (a * t) b.natAbs))
  have hex_p (k : ℕ) : ∃ p > bound k, p.Prime ∧ (p : ℤ) ≡ b' [ZMOD a'] :=
    Nat.forall_exists_prime_gt_and_zmodEq (bound k) ha'_pos.ne' hcop'
  choose p hp_gt hp_prime hp_mod using hex_p
  let m : ℕ → ℕ := fun k ↦ g * p k * P k
  have hm_mod (k : ℕ) : (m k : ℤ) ≡ b [ZMOD a] := by
    have h1 : (g : ℤ) * (p k : ℤ) ≡ (g : ℤ) * b' [ZMOD (g : ℤ) * (a' : ℤ)] := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hp_mod k)
      exact Int.modEq_iff_dvd.mpr ⟨q, by linear_combination (g : ℤ) * hq⟩
    rw [hgb', show (g : ℤ) * (a' : ℤ) = (a : ℤ) by exact_mod_cast hga'] at h1
    have h2 : (P k : ℤ) ≡ 1 [ZMOD (a : ℤ)] := Int.natCast_modEq_iff.mpr (hP_mod k)
    have h3 := h1.mul h2
    rw [mul_one] at h3
    simpa only [m, Nat.cast_mul] using h3
  have hm_gt_b (k : ℕ) : b < (m k : ℤ) := by
    have hp_b : b.natAbs < p k := by have hgt := hp_gt k; simp only [bound] at hgt; omega
    have hle1 : p k ≤ m k := by
      have : 1 * p k * 1 ≤ g * p k * P k :=
        Nat.mul_le_mul (Nat.mul_le_mul hg_pos le_rfl) (hP_pos k)
      simpa only [one_mul, mul_one] using this
    have hb_le : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
    have : (b.natAbs : ℤ) < (m k : ℤ) := by exact_mod_cast hp_b.trans_le hle1
    linarith
  let n : ℕ → ℕ := fun k ↦ ((m k : ℤ) - b).toNat / a
  have han_add_b (k : ℕ) : (a : ℤ) * (n k : ℤ) + b = (m k : ℤ) := by
    have hsub_pos : 0 < (m k : ℤ) - b := sub_pos.mpr (hm_gt_b k)
    have hdvd_int : (a : ℤ) ∣ (m k : ℤ) - b := (Int.modEq_iff_dvd.mp (hm_mod k).symm)
    have htoNat_eq : (((m k : ℤ) - b).toNat : ℤ) = (m k : ℤ) - b :=
      Int.toNat_of_nonneg hsub_pos.le
    have hdvd_nat : a ∣ ((m k : ℤ) - b).toNat :=
      Int.natCast_dvd_natCast.mp (htoNat_eq.symm ▸ hdvd_int)
    have hmul : a * n k = ((m k : ℤ) - b).toNat := Nat.mul_div_cancel' hdvd_nat
    have hcast : (a : ℤ) * (n k : ℤ) = (m k : ℤ) - b := by
      rw [← htoNat_eq, ← hmul, Nat.cast_mul]
    linarith
  have htoNat_m (k : ℕ) : ((a : ℤ) * (n k : ℤ) + b).toNat = m k := by
    rw [han_add_b k]; exact Int.toNat_natCast (m k)
  have hq_eq (k : ℕ) : ((a : ℤ) * (n k : ℤ) + b).toNat / g = p k * P k := by
    rw [htoNat_m k]; simp only [m, mul_assoc]; exact Nat.mul_div_cancel_left _ hg_pos
  have hp_gt_k (k : ℕ) : k < p k := by have hgt := hp_gt k; simp only [bound] at hgt; omega
  have hp_gt_at (k : ℕ) : a * t < p k := by have hgt := hp_gt k; simp only [bound] at hgt; omega
  have hp_gt_expB (k : ℕ) : ⌊Real.exp (B * k)⌋₊ < p k := by
    have hgt := hp_gt k; simp only [bound] at hgt; omega
  have hp_not_mem_S (k : ℕ) : p k ∉ S k := fun hmem ↦
    (mem_Ioc.mp (mem_filter.mp hmem).1).2.not_gt (hp_gt_expB k)
  have hp_cop_P (k : ℕ) : (p k).Coprime (P k) :=
    prod_primes_coprime_of_not_mem (hS_prime k) (hp_prime k) (hp_not_mem_S k)
  have hp_cop_g (k : ℕ) : (p k).Coprime g := by
    refine (hp_prime k).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hle1 : p k ≤ g := Nat.le_of_dvd hg_pos hdvd
    have hle2 : g ≤ a := Nat.le_of_dvd ha hg_dvd_a
    have hle3 : a ≤ a * t := Nat.le_mul_of_pos_right a ht
    exact (hp_gt_at k).not_ge (hle1.trans (hle2.trans hle3))
  have hp_cop_t (k : ℕ) : (p k).Coprime t := by
    refine (hp_prime k).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hle1 : p k ≤ t := Nat.le_of_dvd ht hdvd
    have hle2 : t ≤ a * t := Nat.le_mul_of_pos_left t ha
    exact (hp_gt_at k).not_ge (hle1.trans hle2)
  have hn_tend : Tendsto n atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun N ↦ ⟨a * N + b.natAbs, fun k hk ↦ ?_⟩
    have hm_ge : p k ≤ m k := by
      have : 1 * p k * 1 ≤ g * p k * P k :=
        Nat.mul_le_mul (Nat.mul_le_mul hg_pos le_rfl) (hP_pos k)
      simpa only [one_mul, mul_one] using this
    have h1 : (a : ℤ) * (N : ℤ) + b < (m k : ℤ) := by
      have hk_lt : a * N + b.natAbs < m k := hk.trans_lt ((hp_gt_k k).trans_le hm_ge)
      have hb_le : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
      have : (a : ℤ) * (N : ℤ) + (b.natAbs : ℤ) < (m k : ℤ) := by exact_mod_cast hk_lt
      linarith
    have h2 : (a : ℤ) * (N : ℤ) < (a : ℤ) * (n k : ℤ) := by linarith [han_add_b k]
    have h3 : (N : ℤ) < (n k : ℤ) := lt_of_mul_lt_mul_left h2 (Nat.cast_nonneg a)
    exact (Int.ofNat_lt.mp h3).le
  have hn_tend_real : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn_tend
  have hexpA_tend : Tendsto (fun k : ℕ ↦ Real.exp (A * (k : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hA_pos)
  have hS_cop_gt : ∀ᶠ k in atTop, g.Coprime (P k) ∧ (P k).Coprime t := by
    filter_upwards [hexpA_tend.eventually_ge_atTop ((max g t : ℕ) : ℝ)] with k hk
    have hfl : max g t ≤ ⌊Real.exp (A * (k : ℝ))⌋₊ := Nat.le_floor hk
    have hcop_left (u : ℕ) (hu : 0 < u) (hule : u ≤ ⌊Real.exp (A * (k : ℝ))⌋₊) :
        (P k).Coprime u := by
      refine Nat.Coprime.prod_left fun q hq ↦ ?_
      have hq_prime : q.Prime := hS_prime k q hq
      have hq_gt : u < q := hule.trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1
      exact hq_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ (Nat.le_of_dvd hu hdvd).not_gt hq_gt
    exact ⟨(hcop_left g hg_pos ((le_max_left g t).trans hfl)).symm,
      hcop_left t ht ((le_max_right g t).trans hfl)⟩
  have hphi_m_tend : Tendsto (fun k ↦ ((m k).totient : ℝ) / (m k : ℝ)) atTop
      (𝓝 (((g.totient : ℝ) / (g : ℝ)) * (x / D))) := by
    have hp_tend : Tendsto (fun k ↦ 1 - 1 / (p k : ℝ)) atTop (𝓝 1) := by
      have hp_inf : Tendsto (fun k ↦ (p k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ (hk.trans_lt (hp_gt_k k)).le⟩)
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hp_inf)
    have hP_tend : Tendsto (fun k ↦ ∏ q ∈ S k, (1 - 1 / (q : ℝ))) atTop (𝓝 (x / D)) := by
      simpa only [hAB_rpow] using
        EulerProduct.tendsto_prod_primes_Ioc_modEq_one_sub_inv ha (Nat.coprime_one_right a)
          hA_pos hAB
    have hprod_tend : Tendsto (fun k ↦
        ((g.totient : ℝ) / (g : ℝ)) * (1 - 1 / (p k : ℝ)) * ∏ q ∈ S k, (1 - 1 / (q : ℝ)))
        atTop (𝓝 (((g.totient : ℝ) / (g : ℝ)) * (x / D))) := by
      simpa only [mul_one] using
        (tendsto_const_nhds.mul hp_tend).mul hP_tend
    refine hprod_tend.congr' ?_
    filter_upwards [hS_cop_gt] with k ⟨hg_cop_P, _⟩
    have hg_cop_pP : g.Coprime (p k * P k) := (hp_cop_g k).symm.mul_right hg_cop_P
    have htot_m : (m k).totient = g.totient * (p k).totient * (P k).totient := by
      simp only [m, mul_assoc]
      rw [Nat.totient_mul hg_cop_pP, Nat.totient_mul (hp_cop_P k)]
    have hp_div : ((p k).totient : ℝ) / (p k : ℝ) = 1 - 1 / (p k : ℝ) := by
      rw [Nat.totient_prime (hp_prime k), Nat.cast_sub (hp_prime k).one_lt.le, Nat.cast_one]
      have : (p k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hp_prime k).pos).ne'
      field_simp
    rw [htot_m]; simp only [m]; push_cast
    rw [mul_div_mul_comm, mul_div_mul_comm, hp_div, prod_primes_totient_div (hS_prime k)]
  have hlin_tend : Tendsto (fun k ↦ ((a : ℝ) * (n k : ℝ) + (b : ℝ)) / (c * (n k : ℝ) + d))
      atTop (𝓝 ((a : ℝ) / c)) := by
    have hnum : Tendsto (fun k ↦ (a : ℝ) + (b : ℝ) / (n k : ℝ)) atTop (𝓝 (a : ℝ)) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hn_tend_real)
    have hden : Tendsto (fun k ↦ c + d / (n k : ℝ)) atTop (𝓝 c) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hn_tend_real)
    refine (hnum.div hden hc.ne').congr' ?_
    filter_upwards [hn_tend_real.eventually_gt_atTop (0 : ℝ)] with k hk
    have hkne : (n k : ℝ) ≠ 0 := hk.ne'
    dsimp only [Pi.div_apply]
    field_simp
  have hfrac_tend : Tendsto (fun k ↦ linearPhiFraction a b c d (n k)) atTop (𝓝 x) := by
    have hmul := hphi_m_tend.mul hlin_tend
    have hlim_eq : ((g.totient : ℝ) / (g : ℝ)) * (x / D) * ((a : ℝ) / c) = x := by
      have hD_eq : D = ((a : ℝ) * (g.totient : ℝ)) / (c * (g : ℝ)) := linearDensityLimit_def a b c
      have hc_ne : c ≠ 0 := hc.ne'
      have hg_ne : (g : ℝ) ≠ 0 := (Nat.cast_pos.mpr hg_pos).ne'
      have hD_ne : D ≠ 0 := hD_pos.ne'
      rw [hD_eq] at hD_ne ⊢
      field_simp
    rw [hlim_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards [hn_tend_real.eventually_gt_atTop (-d / c)] with k hk
    rw [linearPhiFraction_def, htoNat_m k]
    have hm_real : (m k : ℝ) = (a : ℝ) * (n k : ℝ) + (b : ℝ) := by
      exact_mod_cast (han_add_b k).symm
    have hm_ne : (m k : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hg_pos (hp_prime k).pos) (hP_pos k))).ne'
    rw [← hm_real]
    field_simp
  refine ⟨n, hn_tend, ?_, hfrac_tend⟩
  filter_upwards [hn_tend.eventually_ge_atTop 1,
    hn_tend_real.eventually_gt_atTop (max (-(b : ℝ) / (a : ℝ)) (-d / c)),
    hfrac_tend.eventually (Iio_mem_nhds hxD), hS_cop_gt] with k hk1 hkgt hklt ⟨_, hP_cop_t⟩
  rw [mem_linearRestrictedAdmissibleSet_iff]
  refine ⟨mem_linearAdmissibleSet_iff.mpr ⟨hk1, hkgt, hklt.le⟩, ?_⟩
  dsimp only
  rw [hq_eq k]
  refine ⟨?_, (hp_cop_t k).mul_left hP_cop_t, ?_⟩
  · rw [Nat.squarefree_mul (hp_cop_P k)]
    exact ⟨(hp_prime k).squarefree, prod_primes_squarefree (hS_prime k)⟩
  · rw [atMostOneNonCongrOnePrime_iff]
    have hpf : (p k * P k).primeFactors = insert (p k) (S k) := by
      rw [Nat.primeFactors_mul (hp_prime k).ne_zero (hP_pos k).ne', (hp_prime k).primeFactors,
        prod_primes_primeFactors (hS_prime k)]
      ext q; simp
    have hsub : (p k * P k).primeFactors.filter (fun q ↦ ¬ q ≡ 1 [MOD a]) ⊆ {p k} := by
      intro q hq
      rw [mem_filter, hpf, mem_insert] at hq
      rcases hq.1 with rfl | hqS
      · exact mem_singleton_self _
      · exact False.elim (hq.2 (hS_mod k q hqS))
    refine ⟨(card_le_card hsub).trans_eq (card_singleton _), fun q hq hq_not ↦ ?_⟩
    have hq_eq_p : q = p k := mem_singleton.mp (hsub (mem_filter.mpr ⟨hq, hq_not⟩))
    subst hq_eq_p
    have hnot_dvd : ¬ p k ∣ P k := fun hdvd ↦ by
      have : p k ∣ Nat.gcd (p k) (P k) := Nat.dvd_gcd dvd_rfl hdvd
      rw [(hp_cop_P k).gcd_eq_one] at this
      exact (hp_prime k).ne_one (Nat.dvd_one.mp this)
    have hfact : (p k * P k).factorization (p k) = 1 := by
      rw [Nat.factorization_mul (hp_prime k).ne_zero (hP_pos k).ne', Finsupp.add_apply,
        (hp_prime k).factorization_self, Nat.factorization_eq_zero_of_not_dvd hnot_dvd, add_zero]
    have ha_gt1 : 1 < a := by
      by_contra hle
      have ha1 : a = 1 := by omega
      exact hq_not (ha1 ▸ Nat.modEq_one)
    exact ⟨hfact, ha_gt1⟩

/-- **Density of restricted linear totient fractions**: for `0 < a`, `b : ℤ`, `0 < c`, `d : ℝ`,
and `0 < t`, the set of fractions $\varphi(an + b)/(cn + d)$ satisfying all three arithmetic
restrictions on $(an + b)/\gcd(a, b)$ is dense in `(0, D]`. -/
theorem linearRestrictedPhiFractionSet_dense_Ioc {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ}
    (hc : 0 < c) (d : ℝ) {t : ℕ} (ht : 0 < t) :
    Set.Ioc 0 (linearDensityLimit a b c) ⊆
      closure (linearRestrictedPhiFractionSet a b c d t) := by
  have hIoo : Set.Ioo 0 (linearDensityLimit a b c) ⊆
      closure (linearRestrictedPhiFractionSet a b c d t) := by
    intro x hx
    obtain ⟨n, _, hmem, hlim⟩ := exists_seq_restricted_tendsto ha b hc d ht hx.1 hx.2
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hmem] with k hk
    exact mem_linearRestrictedPhiFractionSet_iff.mpr ⟨n k, hk, rfl⟩
  have hIcc : Set.Icc 0 (linearDensityLimit a b c) ⊆
      closure (linearRestrictedPhiFractionSet a b c d t) := by
    rw [← closure_Ioo (linearDensityLimit_pos ha b hc).ne]
    exact closure_minimal hIoo isClosed_closure
  exact Set.Ioc_subset_Icc_self.trans hIcc

/-- **Density of linear totient fractions**: for `0 < a`, `b : ℤ`, `0 < c`, `d : ℝ`, the set
`linearPhiFractionSet a b c d` is dense in `(0, D]`. -/
theorem linearPhiFractionSet_dense_Ioc {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : 0 < c)
    (d : ℝ) :
    Set.Ioc 0 (linearDensityLimit a b c) ⊆ closure (linearPhiFractionSet a b c d) := by
  refine (linearRestrictedPhiFractionSet_dense_Ioc ha b hc d zero_lt_one).trans ?_
  refine closure_mono (Set.image_mono fun n hn ↦ ?_)
  exact (mem_linearRestrictedAdmissibleSet_iff.mp hn).1

/-- Squarefree restriction density corollary: restricting `linearAdmissibleSet` to indices where
`(a * n + b) / gcd(a, b)` is squarefree preserves density in `(0, D]`. -/
theorem linearPhiFractionSet_squarefree_dense_Ioc {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ}
    (hc : 0 < c) (d : ℝ) :
    Set.Ioc 0 (linearDensityLimit a b c) ⊆
      closure (linearPhiFraction a b c d ''
        {n ∈ linearAdmissibleSet a b c d |
          Squarefree ((a * (n : ℤ) + b).toNat / Int.gcd a b)}) := by
  refine (linearRestrictedPhiFractionSet_dense_Ioc ha b hc d zero_lt_one).trans ?_
  refine closure_mono (Set.image_mono fun n hn ↦ ?_)
  rcases mem_linearRestrictedAdmissibleSet_iff.mp hn with ⟨hadm, hsq, _, _⟩
  exact ⟨hadm, hsq⟩

/-- Coprimality restriction density corollary: restricting `linearAdmissibleSet` to indices where
`(a * n + b) / gcd(a, b)` is coprime to `t` (`0 < t`) preserves density in `(0, D]`. -/
theorem linearPhiFractionSet_coprime_dense_Ioc {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ}
    (hc : 0 < c) (d : ℝ) {t : ℕ} (ht : 0 < t) :
    Set.Ioc 0 (linearDensityLimit a b c) ⊆
      closure (linearPhiFraction a b c d ''
        {n ∈ linearAdmissibleSet a b c d |
          ((a * (n : ℤ) + b).toNat / Int.gcd a b).Coprime t}) := by
  refine (linearRestrictedPhiFractionSet_dense_Ioc ha b hc d ht).trans ?_
  refine closure_mono (Set.image_mono fun n hn ↦ ?_)
  rcases mem_linearRestrictedAdmissibleSet_iff.mp hn with ⟨hadm, _, hcop, _⟩
  exact ⟨hadm, hcop⟩

/-- Prime-factor congruence restriction density corollary: restricting `linearAdmissibleSet` to
indices where `(a * n + b) / gcd(a, b)` has at most one prime factor not congruent to `1`
modulo `a` (of multiplicity `1`, with `1 < a`) preserves density in `(0, D]`. -/
theorem linearPhiFractionSet_atMostOneNonCongrOne_dense_Ioc {a : ℕ} (ha : 0 < a) (b : ℤ)
    {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Set.Ioc 0 (linearDensityLimit a b c) ⊆
      closure (linearPhiFraction a b c d ''
        {n ∈ linearAdmissibleSet a b c d |
          AtMostOneNonCongrOnePrime a ((a * (n : ℤ) + b).toNat / Int.gcd a b)}) := by
  refine (linearRestrictedPhiFractionSet_dense_Ioc ha b hc d zero_lt_one).trans ?_
  refine closure_mono (Set.image_mono fun n hn ↦ ?_)
  rcases mem_linearRestrictedAdmissibleSet_iff.mp hn with ⟨hadm, _, _, hat⟩
  exact ⟨hadm, hat⟩

end LinearFractionDensity

/-! ### Arithmetic-Progression Generalization and Remarks -/

section ArithmeticProgressionDensity

/-- The upper endpoint $D = \frac{a}{c} \cdot \frac{\varphi(\gcd(am, ar + b))}{\gcd(am, ar + b)}$
for linear totient fractions restricted to $n \equiv r \pmod m$. -/
noncomputable def linearAPDensityLimit (a m : ℕ) (b r : ℤ) (c : ℝ) : ℝ :=
  ((a : ℝ) / c) *
    (((Int.gcd (a * m) (a * r + b)).totient : ℝ) / ((Int.gcd (a * m) (a * r + b) : ℕ) : ℝ))

/-- Unfolding identity for `linearAPDensityLimit`. -/
theorem linearAPDensityLimit_def (a m : ℕ) (b r : ℤ) (c : ℝ) :
    linearAPDensityLimit a m b r c =
      ((a : ℝ) / c) *
        (((Int.gcd (a * m) (a * r + b)).totient : ℝ) /
          ((Int.gcd (a * m) (a * r + b) : ℕ) : ℝ)) :=
  rfl

/-- For `0 < a`, `0 < m`, and `0 < c`, `linearAPDensityLimit a m b r c` is strictly positive. -/
theorem linearAPDensityLimit_pos {a m : ℕ} (ha : 0 < a) (hm : 0 < m) (b r : ℤ) {c : ℝ}
    (hc : 0 < c) : 0 < linearAPDensityLimit a m b r c := by
  rw [linearAPDensityLimit_def]
  have hgcd_pos : 0 < Int.gcd (a * m) (a * r + b) :=
    Nat.gcd_pos_of_pos_left _ (by exact_mod_cast Nat.mul_pos ha hm)
  have htot_pos : 0 < (Int.gcd (a * m) (a * r + b)).totient := Nat.totient_pos.mpr hgcd_pos
  positivity

/-- Admissible indices `n ≡ r [ZMOD m]` for the arithmetic-progression linear totient fraction
density theorem. -/
noncomputable def linearAPAdmissibleSet (a m : ℕ) (b r : ℤ) (c d : ℝ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ max (-(b : ℝ) / (a : ℝ)) (-d / c) < (n : ℝ) ∧
    linearPhiFraction a b c d n ≤ linearAPDensityLimit a m b r c ∧ (n : ℤ) ≡ r [ZMOD m]}

/-- Unfolding identity for `linearAPAdmissibleSet`. -/
theorem linearAPAdmissibleSet_def (a m : ℕ) (b r : ℤ) (c d : ℝ) :
    linearAPAdmissibleSet a m b r c d =
      {n : ℕ | 0 < n ∧ max (-(b : ℝ) / (a : ℝ)) (-d / c) < (n : ℝ) ∧
        linearPhiFraction a b c d n ≤ linearAPDensityLimit a m b r c ∧
        (n : ℤ) ≡ r [ZMOD m]} :=
  rfl

/-- Membership characterization for `linearAPAdmissibleSet`. -/
@[simp]
theorem mem_linearAPAdmissibleSet_iff {a m : ℕ} {b r : ℤ} {c d : ℝ} {n : ℕ} :
    n ∈ linearAPAdmissibleSet a m b r c d ↔
      0 < n ∧ max (-(b : ℝ) / (a : ℝ)) (-d / c) < (n : ℝ) ∧
        linearPhiFraction a b c d n ≤ linearAPDensityLimit a m b r c ∧
        (n : ℤ) ≡ r [ZMOD m] :=
  Iff.rfl

/-- Admissible indices `n ≡ r [ZMOD m]` additionally satisfying all three arithmetic
restrictions on `(a * n + b) / gcd(a * m, a * r + b)`. -/
noncomputable def linearAPRestrictedAdmissibleSet (a m : ℕ) (b r : ℤ) (c d : ℝ) (t : ℕ) :
    Set ℕ :=
  {n ∈ linearAPAdmissibleSet a m b r c d |
    let q := (a * (n : ℤ) + b).toNat / Int.gcd (a * m) (a * r + b)
    Squarefree q ∧ q.Coprime t ∧ AtMostOneNonCongrOnePrime a q}

/-- Unfolding identity for `linearAPRestrictedAdmissibleSet`. -/
theorem linearAPRestrictedAdmissibleSet_def (a m : ℕ) (b r : ℤ) (c d : ℝ) (t : ℕ) :
    linearAPRestrictedAdmissibleSet a m b r c d t =
      {n ∈ linearAPAdmissibleSet a m b r c d |
        let q := (a * (n : ℤ) + b).toNat / Int.gcd (a * m) (a * r + b)
        Squarefree q ∧ q.Coprime t ∧ AtMostOneNonCongrOnePrime a q} :=
  rfl

/-- Membership characterization for `linearAPRestrictedAdmissibleSet`. -/
@[simp]
theorem mem_linearAPRestrictedAdmissibleSet_iff {a m : ℕ} {b r : ℤ} {c d : ℝ} {t n : ℕ} :
    n ∈ linearAPRestrictedAdmissibleSet a m b r c d t ↔
      n ∈ linearAPAdmissibleSet a m b r c d ∧
        let q := (a * (n : ℤ) + b).toNat / Int.gcd (a * m) (a * r + b)
        Squarefree q ∧ q.Coprime t ∧ AtMostOneNonCongrOnePrime a q :=
  Iff.rfl

/-- Image of `linearAPAdmissibleSet` under `linearPhiFraction`. -/
noncomputable def linearAPPhiFractionSet (a m : ℕ) (b r : ℤ) (c d : ℝ) : Set ℝ :=
  linearPhiFraction a b c d '' linearAPAdmissibleSet a m b r c d

/-- Unfolding identity for `linearAPPhiFractionSet`. -/
theorem linearAPPhiFractionSet_def (a m : ℕ) (b r : ℤ) (c d : ℝ) :
    linearAPPhiFractionSet a m b r c d =
      linearPhiFraction a b c d '' linearAPAdmissibleSet a m b r c d :=
  rfl

/-- Membership characterization for `linearAPPhiFractionSet`. -/
@[simp]
theorem mem_linearAPPhiFractionSet_iff {a m : ℕ} {b r : ℤ} {c d : ℝ} {x : ℝ} :
    x ∈ linearAPPhiFractionSet a m b r c d ↔
      ∃ n ∈ linearAPAdmissibleSet a m b r c d, linearPhiFraction a b c d n = x :=
  Iff.rfl

/-- Image of `linearAPRestrictedAdmissibleSet` under `linearPhiFraction`. -/
noncomputable def linearAPRestrictedPhiFractionSet (a m : ℕ) (b r : ℤ) (c d : ℝ) (t : ℕ) :
    Set ℝ :=
  linearPhiFraction a b c d '' linearAPRestrictedAdmissibleSet a m b r c d t

/-- Unfolding identity for `linearAPRestrictedPhiFractionSet`. -/
theorem linearAPRestrictedPhiFractionSet_def (a m : ℕ) (b r : ℤ) (c d : ℝ) (t : ℕ) :
    linearAPRestrictedPhiFractionSet a m b r c d t =
      linearPhiFraction a b c d '' linearAPRestrictedAdmissibleSet a m b r c d t :=
  rfl

/-- Membership characterization for `linearAPRestrictedPhiFractionSet`. -/
@[simp]
theorem mem_linearAPRestrictedPhiFractionSet_iff {a m : ℕ} {b r : ℤ} {c d : ℝ} {t : ℕ} {x : ℝ} :
    x ∈ linearAPRestrictedPhiFractionSet a m b r c d t ↔
      ∃ n ∈ linearAPRestrictedAdmissibleSet a m b r c d t, linearPhiFraction a b c d n = x :=
  Iff.rfl

/-- Representative independence: `Int.gcd (a * m) (a * (m * θ + r) + b)` is independent of the
choice of residue representative `m * θ + r` modulo `m`. -/
theorem gcd_ap_independent_of_rep (a m : ℕ) (b r θ : ℤ) :
    Int.gcd (a * m) (a * (m * θ + r) + b) = Int.gcd (a * m) (a * r + b) := by
  have hmod : ((a : ℤ) * ((m : ℤ) * θ + r) + b) ≡ ((a : ℤ) * r + b) [ZMOD ((a : ℤ) * (m : ℤ))] :=
    Int.modEq_iff_dvd.mpr ⟨-θ, by ring⟩
  rw [Int.gcd_comm ((a : ℤ) * (m : ℤ)), Int.gcd_comm ((a : ℤ) * (m : ℤ))]
  exact int_gcd_eq_of_modEq hmod

/-- Specialization to modulus `m = 1`: `Int.gcd (a * 1) (a * r + b) = Int.gcd a b`. -/
theorem gcd_ap_one (a : ℕ) (b r : ℤ) : Int.gcd (a * 1) (a * r + b) = Int.gcd a b := by
  have hmod : ((a : ℤ) * r + b) ≡ b [ZMOD (a : ℤ)] := Int.modEq_iff_dvd.mpr ⟨-r, by ring⟩
  rw [mul_one, Int.gcd_comm (a : ℤ), Int.gcd_comm (a : ℤ)]
  exact int_gcd_eq_of_modEq hmod

/-- Every fraction in `linearAPPhiFractionSet` lies in `(0, D]`. -/
theorem linearAPPhiFractionSet_subset_Ioc {a : ℕ} (ha : 0 < a) (m : ℕ) (b r : ℤ) {c : ℝ}
    (hc : 0 < c) (d : ℝ) :
    linearAPPhiFractionSet a m b r c d ⊆ Set.Ioc 0 (linearAPDensityLimit a m b r c) := by
  rintro x hx
  rcases mem_linearAPPhiFractionSet_iff.mp hx with ⟨n, hn, rfl⟩
  rcases mem_linearAPAdmissibleSet_iff.mp hn with ⟨_, hgt, hle, _⟩
  exact ⟨linearPhiFraction_pos ha hc hgt, hle⟩

private lemma atMostOneNonCongrOnePrime_of_mul_right {a m q : ℕ} (ha : 0 < a)
    (h : AtMostOneNonCongrOnePrime (a * m) q) : AtMostOneNonCongrOnePrime a q := by
  rw [atMostOneNonCongrOnePrime_iff] at h ⊢
  have hsub : q.primeFactors.filter (fun p ↦ ¬ p ≡ 1 [MOD a]) ⊆
      q.primeFactors.filter (fun p ↦ ¬ p ≡ 1 [MOD a * m]) := by
    intro p hp
    rw [mem_filter] at hp ⊢
    exact ⟨hp.1, fun hmod ↦ hp.2 (hmod.of_mul_right m)⟩
  refine ⟨(card_le_card hsub).trans h.1, fun p hp hnot ↦ ?_⟩
  have hfact := (h.2 p hp fun hmod ↦ hnot (hmod.of_mul_right m)).1
  have ha1 : 1 < a := by
    by_contra hle
    have : a = 1 := by omega
    exact hnot (this ▸ Nat.modEq_one)
  exact ⟨hfact, ha1⟩

/-- **Arithmetic-progression linear totient fraction density (with restrictions)**: for `0 < a`,
`0 < m`, `b r : ℤ`, `0 < c`, `d : ℝ`, and `0 < t`, restricting `n ≡ r [ZMOD m]` together with
all three arithmetic conditions on `(a * n + b) / gcd(a * m, a * r + b)` yields a set dense in
`(0, D]`. -/
theorem linearAPRestrictedPhiFractionSet_dense_Ioc {a m : ℕ} (ha : 0 < a) (hm : 0 < m)
    (b r : ℤ) {c : ℝ} (hc : 0 < c) (d : ℝ) {t : ℕ} (ht : 0 < t) :
    Set.Ioc 0 (linearAPDensityLimit a m b r c) ⊆
      closure (linearAPRestrictedPhiFractionSet a m b r c d t) := by
  let r' : ℤ := (m : ℤ) * (r.natAbs : ℤ) + r
  have hr'_nn : 0 ≤ r' := by
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hmul : (r.natAbs : ℤ) ≤ (m : ℤ) * (r.natAbs : ℤ) :=
      le_mul_of_one_le_left (Int.natCast_nonneg _) hm1
    have hneg : -r ≤ (r.natAbs : ℤ) := by omega
    linarith
  let r₀ : ℕ := r'.toNat
  have hr₀_eq : (r₀ : ℤ) = (m : ℤ) * (r.natAbs : ℤ) + r := Int.toNat_of_nonneg hr'_nn
  have hgcd_eq : Int.gcd ((a * m : ℕ) : ℤ) ((a : ℤ) * (r₀ : ℤ) + b) =
      Int.gcd ((a : ℤ) * (m : ℤ)) ((a : ℤ) * r + b) := by
    rw [Nat.cast_mul, hr₀_eq]
    exact gcd_ap_independent_of_rep a m b r (r.natAbs : ℤ)
  have hD_eq : linearDensityLimit (a * m) ((a : ℤ) * (r₀ : ℤ) + b) (c * (m : ℝ)) =
      linearAPDensityLimit a m b r c := by
    rw [linearDensityLimit_def, linearAPDensityLimit_def, hgcd_eq]
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    have hc_ne : c ≠ 0 := hc.ne'
    have hgcd_pos : 0 < Int.gcd ((a : ℤ) * (m : ℤ)) ((a : ℤ) * r + b) :=
      Nat.gcd_pos_of_pos_left _ (by exact_mod_cast Nat.mul_pos ha hm)
    have hg_ne : ((Int.gcd ((a : ℤ) * (m : ℤ)) ((a : ℤ) * r + b) : ℕ) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr hgcd_pos).ne'
    push_cast
    field_simp
  rw [← hD_eq]
  refine (linearRestrictedPhiFractionSet_dense_Ioc (Nat.mul_pos ha hm)
    ((a : ℤ) * (r₀ : ℤ) + b) (mul_pos hc (Nat.cast_pos.mpr hm)) (c * (r₀ : ℝ) + d) ht).trans ?_
  refine closure_mono fun y hy ↦ ?_
  rcases mem_linearRestrictedPhiFractionSet_iff.mp hy with ⟨s, hs, rfl⟩
  rcases mem_linearRestrictedAdmissibleSet_iff.mp hs with ⟨hs_adm, hsq, hcop, hat⟩
  rcases mem_linearAdmissibleSet_iff.mp hs_adm with ⟨hs_pos, hs_gt, hs_le⟩
  let n : ℕ := m * s + r₀
  have hnum_eq : (a : ℤ) * (n : ℤ) + b =
      ((a * m : ℕ) : ℤ) * (s : ℤ) + ((a : ℤ) * (r₀ : ℤ) + b) := by
    simp only [n]; push_cast; ring
  have hden_eq : c * (n : ℝ) + d = (c * (m : ℝ)) * (s : ℝ) + (c * (r₀ : ℝ) + d) := by
    simp only [n]; push_cast; ring
  have hfrac_eq : linearPhiFraction a b c d n =
      linearPhiFraction (a * m) ((a : ℤ) * (r₀ : ℤ) + b) (c * (m : ℝ)) (c * (r₀ : ℝ) + d) s := by
    rw [linearPhiFraction_def, linearPhiFraction_def, hnum_eq, hden_eq]
  refine mem_linearAPRestrictedPhiFractionSet_iff.mpr ⟨n, ?_, hfrac_eq⟩
  rw [mem_linearAPRestrictedAdmissibleSet_iff]
  refine ⟨mem_linearAPAdmissibleSet_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Nat.add_pos_left (Nat.mul_pos hm hs_pos) r₀
  · have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    refine max_lt ?_ ?_
    · have h1 := lt_of_le_of_lt (le_max_left _ _) hs_gt
      rw [Nat.cast_mul, div_lt_iff₀ (mul_pos ha_pos hm_pos)] at h1
      rw [div_lt_iff₀ ha_pos]
      simp only [n]; push_cast at h1 ⊢; linarith
    · have h2 := lt_of_le_of_lt (le_max_right _ _) hs_gt
      rw [div_lt_iff₀ (mul_pos hc hm_pos)] at h2
      rw [div_lt_iff₀ hc]
      simp only [n]; push_cast at h2 ⊢; linarith
  · rw [hfrac_eq, ← hD_eq]; exact hs_le
  · refine Int.modEq_iff_dvd.mpr ⟨-((s : ℤ) + (r.natAbs : ℤ)), ?_⟩
    simp only [n, Nat.cast_add, Nat.cast_mul, hr₀_eq]
    ring
  · dsimp only
    rw [hnum_eq, ← hgcd_eq]
    exact ⟨hsq, hcop, atMostOneNonCongrOnePrime_of_mul_right ha hat⟩

/-- **Arithmetic-progression linear totient fraction density (unrestricted)**: for `0 < a`,
`0 < m`, `b r : ℤ`, `0 < c`, `d : ℝ`, `linearAPPhiFractionSet a m b r c d` is dense in
`(0, D]`. -/
theorem linearAPPhiFractionSet_dense_Ioc {a m : ℕ} (ha : 0 < a) (hm : 0 < m) (b r : ℤ)
    {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Set.Ioc 0 (linearAPDensityLimit a m b r c) ⊆
      closure (linearAPPhiFractionSet a m b r c d) := by
  refine (linearAPRestrictedPhiFractionSet_dense_Ioc ha hm b r hc d zero_lt_one).trans ?_
  refine closure_mono (Set.image_mono fun n hn ↦ ?_)
  exact (mem_linearAPRestrictedAdmissibleSet_iff.mp hn).1

/-- Infinitude of fractions exceeding `D`: for `2 ≤ a`, `b = 0`, `0 < c`, and `d < 0`, infinitely
many positive indices `n > max 0 (-d / c)` satisfy `linearDensityLimit a 0 c <
linearPhiFraction a 0 c d n` (witnessed by powers `n = a ^ k`). -/
theorem infinite_linearPhiFraction_gt_densityLimit {a : ℕ} (ha : 2 ≤ a) {c d : ℝ}
    (hc : 0 < c) (hd : d < 0) :
    {n : ℕ | 0 < n ∧ max (-(0 : ℝ) / (a : ℝ)) (-d / c) < (n : ℝ) ∧
      linearDensityLimit a 0 c < linearPhiFraction a 0 c d n}.Infinite := by
  have ha_pos : 0 < a := by omega
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  let k : ℕ := max (N + 1) (⌈-d / c⌉₊ + 1)
  have hk_gt_N : N < k := lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _)
  have hk_gt_ceil : ⌈-d / c⌉₊ < k := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hpow_gt : k < a ^ k :=
    lt_of_lt_of_le (Nat.lt_two_pow_self (n := k)) (Nat.pow_le_pow_left ha k)
  refine ⟨a ^ k, ⟨pow_pos ha_pos k, ?_, ?_⟩, hk_gt_N.trans hpow_gt⟩
  · have h1 : -d / c < (a ^ k : ℝ) := by
      have hceil : -d / c ≤ (⌈-d / c⌉₊ : ℝ) := Nat.le_ceil _
      have hcast : (⌈-d / c⌉₊ : ℝ) < ((a ^ k : ℕ) : ℝ) := by
        exact_mod_cast hk_gt_ceil.trans hpow_gt
      simpa only [Nat.cast_pow] using hceil.trans_lt hcast
    have h2 : -(0 : ℝ) / (a : ℝ) < (a ^ k : ℝ) := by
      simp only [neg_zero, zero_div]
      exact_mod_cast pow_pos ha_pos k
    simpa only [Nat.cast_pow] using max_lt h2 h1
  · rw [linearDensityLimit_def, linearPhiFraction_def]
    have hgcd : Int.gcd (a : ℤ) 0 = a := by simp
    have htoNat : ((a : ℤ) * ((a ^ k : ℕ) : ℤ) + 0).toNat = a ^ k * a := by
      rw [add_zero, ← Nat.cast_mul, Int.toNat_natCast, mul_comm]
    have hrad : UniqueFactorizationMonoid.radical (a ^ k) ∣ a := by
      rw [Nat.radical_dvd_iff ha_pos.ne']
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact Nat.mem_primeFactors.mpr
        ⟨hp_prime, hp_prime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp), ha_pos.ne'⟩
    have htot : (a ^ k * a).totient = a ^ k * a.totient :=
      (totient_mul_eq_left_mul_iff (pow_pos ha_pos k) ha_pos).mpr hrad
    rw [hgcd, htoNat, htot]
    have hden_pos : 0 < c * ((a ^ k : ℕ) : ℝ) + d := by
      have hceil : -d / c ≤ (⌈-d / c⌉₊ : ℝ) := Nat.le_ceil _
      have hcast : (⌈-d / c⌉₊ : ℝ) < ((a ^ k : ℕ) : ℝ) := by
        exact_mod_cast hk_gt_ceil.trans hpow_gt
      have hlt := (div_lt_iff₀ hc).mp (hceil.trans_lt hcast)
      linarith
    have hden_lt : c * ((a ^ k : ℕ) : ℝ) + d < c * ((a ^ k : ℕ) : ℝ) := by linarith
    have hnum_pos : 0 < ((a ^ k * a.totient : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (pow_pos ha_pos k) (Nat.totient_pos.mpr ha_pos))
    have ha_ne : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha_pos).ne'
    have hak_ne : ((a ^ k : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pow_pos ha_pos k)).ne'
    have hD_rew : ((a : ℝ) * (a.totient : ℝ)) / (c * (a : ℝ)) =
        ((a ^ k * a.totient : ℕ) : ℝ) / (c * ((a ^ k : ℕ) : ℝ)) := by
      push_cast; field_simp
    rw [hD_rew]
    exact div_lt_div_of_pos_left hnum_pos hden_pos hden_lt

end ArithmeticProgressionDensity

/-! ### Limit Superior and Limit Inferior of Linear Totient Fractions -/

section LimsupLiminf

private lemma totient_div_le_gcd_of_pos {a : ℕ} (ha : 0 < a) (b : ℤ) {n : ℕ}
    (hn : -(b : ℝ) / (a : ℝ) < (n : ℝ)) :
    ((((a : ℤ) * (n : ℤ) + b).toNat.totient : ℕ) : ℝ) /
        ((((a : ℤ) * (n : ℤ) + b).toNat : ℕ) : ℝ) ≤
      ((Int.gcd a b).totient : ℝ) / ((Int.gcd a b : ℕ) : ℝ) := by
  let g : ℕ := Int.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b.natAbs ha
  let m : ℕ := ((a : ℤ) * (n : ℤ) + b).toNat
  have hm_int : (m : ℤ) = (a : ℤ) * (n : ℤ) + b :=
    Int.toNat_of_nonneg (int_mul_add_pos_of_gt_neg_div ha hn).le
  have hm_pos : 0 < m := Int.lt_toNat.mpr (int_mul_add_pos_of_gt_neg_div ha hn)
  have hg_dvd_m : g ∣ m := by
    refine Int.natCast_dvd_natCast.mp ?_
    rw [hm_int]
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left (a : ℤ) b) _)
      (Int.gcd_dvd_right (a : ℤ) b)
  let r : ℕ := m / g
  have hgr : g * r = m := Nat.mul_div_cancel' hg_dvd_m
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hgr; omega
  have htot_le : m.totient * g ≤ g.totient * m := by
    calc m.totient * g
        = (g * r).totient * g := by rw [hgr]
      _ = gammaPart g r * (tauPart g r).totient * g.totient * g := by
          rw [totient_mul_eq_gamma_tau hg_pos hr_pos]
      _ ≤ gammaPart g r * tauPart g r * g.totient * g := by
          gcongr; exact Nat.totient_le _
      _ = r * g.totient * g := by rw [gammaPart_mul_tauPart_nat hr_pos g]
      _ = g.totient * (g * r) := by ring
      _ = g.totient * m := by rw [hgr]
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm_pos) (Nat.cast_pos.mpr hg_pos)]
  exact_mod_cast htot_le

private lemma linearPhiFraction_eventually_le_mul_ratio {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ}
    (hc : 0 < c) (d : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      0 ≤ linearPhiFraction a b c d n ∧
        linearPhiFraction a b c d n ≤
          (((Int.gcd a b).totient : ℝ) / ((Int.gcd a b : ℕ) : ℝ)) *
            (((a : ℝ) * (n : ℝ) + (b : ℝ)) / (c * (n : ℝ) + d)) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (max (-(b : ℝ) / (a : ℝ)) (-d / c))] with n hn
  refine ⟨(linearPhiFraction_pos ha hc hn).le, ?_⟩
  have hn_a : -(b : ℝ) / (a : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hden_pos : 0 < c * (n : ℝ) + d := by
    have := (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hn); linarith
  have hm_pos_int : 0 < (a : ℤ) * (n : ℤ) + b := int_mul_add_pos_of_gt_neg_div ha hn_a
  have hm_real : ((((a : ℤ) * (n : ℤ) + b).toNat : ℕ) : ℝ) = (a : ℝ) * (n : ℝ) + (b : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm_pos_int.le
  have hm_pos_real : (0 : ℝ) < ((((a : ℤ) * (n : ℤ) + b).toNat : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Int.lt_toNat.mpr hm_pos_int)
  rw [linearPhiFraction_def]
  have hrew : ((((a : ℤ) * (n : ℤ) + b).toNat.totient : ℕ) : ℝ) / (c * (n : ℝ) + d) =
      (((((a : ℤ) * (n : ℤ) + b).toNat.totient : ℕ) : ℝ) /
        ((((a : ℤ) * (n : ℤ) + b).toNat : ℕ) : ℝ)) *
        (((a : ℝ) * (n : ℝ) + (b : ℝ)) / (c * (n : ℝ) + d)) := by
    rw [← hm_real]
    have := hm_pos_real.ne'
    have := hden_pos.ne'
    field_simp
  rw [hrew]
  exact mul_le_mul_of_nonneg_right (totient_div_le_gcd_of_pos ha b hn_a)
    (div_nonneg (hm_real ▸ hm_pos_real.le) hden_pos.le)

private lemma tendsto_gcd_mul_linear_ratio (a : ℕ) (b : ℤ) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Tendsto (fun n : ℕ ↦
      (((Int.gcd a b).totient : ℝ) / ((Int.gcd a b : ℕ) : ℝ)) *
        (((a : ℝ) * (n : ℝ) + (b : ℝ)) / (c * (n : ℝ) + d)))
      atTop (𝓝 (linearDensityLimit a b c)) := by
  have hlin : Tendsto (fun n : ℕ ↦ ((a : ℝ) * (n : ℝ) + (b : ℝ)) / (c * (n : ℝ) + d))
      atTop (𝓝 ((a : ℝ) / c)) := by
    have hnum : Tendsto (fun n : ℕ ↦ (a : ℝ) + (b : ℝ) / (n : ℝ)) atTop (𝓝 (a : ℝ)) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hden : Tendsto (fun n : ℕ ↦ c + d / (n : ℝ)) atTop (𝓝 c) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine (hnum.div hden hc.ne').congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (0 : ℝ)] with n hn
    have hne : (n : ℝ) ≠ 0 := hn.ne'
    dsimp only [Pi.div_apply]
    field_simp
  have hmul := hlin.const_mul (((Int.gcd a b).totient : ℝ) / ((Int.gcd a b : ℕ) : ℝ))
  have heq : (((Int.gcd a b).totient : ℝ) / ((Int.gcd a b : ℕ) : ℝ)) * ((a : ℝ) / c) =
      linearDensityLimit a b c := by
    rw [linearDensityLimit_def]; ring
  exact heq ▸ hmul

private lemma linearPhiFraction_eventually_mem_Icc {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ}
    (hc : 0 < c) (d : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      linearPhiFraction a b c d n ∈ Set.Icc 0 (linearDensityLimit a b c + 1) := by
  have hbound := (tendsto_gcd_mul_linear_ratio a b hc d).eventually
    (Iio_mem_nhds (lt_add_one (linearDensityLimit a b c)))
  filter_upwards [linearPhiFraction_eventually_le_mul_ratio ha b hc d, hbound]
    with n ⟨h0, hle⟩ hlt
  exact ⟨h0, hle.trans hlt.le⟩

/-- For `0 < a`, `b : ℤ`, `0 < c`, and `d : ℝ`, the sequence `linearPhiFraction a b c d` is
eventually bounded both above and below. -/
theorem isBoundedUnder_linearPhiFraction {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : 0 < c)
    (d : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (linearPhiFraction a b c d) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (linearPhiFraction a b c d) := by
  have hIcc := linearPhiFraction_eventually_mem_Icc ha b hc d
  exact ⟨Filter.isBoundedUnder_le_of_eventually_mem_Icc hIcc,
    Filter.isBoundedUnder_ge_of_eventually_mem_Icc hIcc⟩

/-- **Limit superior of linear totient fractions**: for `0 < a`, `b : ℤ`, `0 < c`, and `d : ℝ`,
$\limsup_{n \to \infty} \varphi(an + b)/(cn + d) = D = a \varphi(\gcd(a, b)) / (c \gcd(a, b))$. -/
theorem limsup_linearPhiFraction_eq {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Filter.limsup (linearPhiFraction a b c d) Filter.atTop = linearDensityLimit a b c := by
  have hIcc := linearPhiFraction_eventually_mem_Icc ha b hc d
  have hD_pos : 0 < linearDensityLimit a b c := linearDensityLimit_pos ha b hc
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n : ℕ in atTop, linearPhiFraction a b c d n ≤ linearDensityLimit a b c + ε := by
      have hlim := (tendsto_gcd_mul_linear_ratio a b hc d).eventually
        (Iio_mem_nhds (lt_add_of_pos_right (linearDensityLimit a b c) hε))
      filter_upwards [linearPhiFraction_eventually_le_mul_ratio ha b hc d, hlim]
        with n ⟨_, hle⟩ hlt
      exact hle.trans hlt.le
    exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_mem_Icc hIcc) hev
  · refine Filter.le_limsup_of_le (Filter.isBoundedUnder_le_of_eventually_mem_Icc hIcc)
      fun y hy ↦ ?_
    by_contra hy_lt
    push Not at hy_lt
    let x : ℝ := max ((y + linearDensityLimit a b c) / 2) (linearDensityLimit a b c / 2)
    have hx0 : 0 < x := lt_of_lt_of_le (half_pos hD_pos) (le_max_right _ _)
    have hxD : x < linearDensityLimit a b c := max_lt (by linarith) (by linarith)
    have hyx : y < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    obtain ⟨n, hn_tend, _, hlim⟩ := exists_seq_restricted_tendsto ha b hc d zero_lt_one hx0 hxD
    have hev : ∀ᶠ k in atTop, linearPhiFraction a b c d (n k) ≤ y ∧
        y < linearPhiFraction a b c d (n k) :=
      (hn_tend.eventually hy).and (hlim.eventually (Ioi_mem_nhds hyx))
    obtain ⟨k, hle, hgt⟩ := hev.exists
    exact hgt.not_ge hle

/-- **Limit inferior of linear totient fractions**: for `0 < a`, `b : ℤ`, `0 < c`, and `d : ℝ`,
$\liminf_{n \to \infty} \varphi(an + b)/(cn + d) = 0$. -/
theorem liminf_linearPhiFraction_eq_zero {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : 0 < c)
    (d : ℝ) :
    Filter.liminf (linearPhiFraction a b c d) Filter.atTop = 0 := by
  have hIcc := linearPhiFraction_eventually_mem_Icc ha b hc d
  have hD_pos : 0 < linearDensityLimit a b c := linearDensityLimit_pos ha b hc
  refine le_antisymm ?_ (Filter.le_liminf_of_eventually_mem_Icc hIcc)
  refine Filter.liminf_le_of_le (Filter.isBoundedUnder_ge_of_eventually_mem_Icc hIcc)
    fun y hy ↦ ?_
  by_contra hy_pos
  push Not at hy_pos
  let x : ℝ := min (y / 2) (linearDensityLimit a b c / 2)
  have hx0 : 0 < x := lt_min (half_pos hy_pos) (half_pos hD_pos)
  have hxD : x < linearDensityLimit a b c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hxy : x < y := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨n, hn_tend, _, hlim⟩ := exists_seq_restricted_tendsto ha b hc d zero_lt_one hx0 hxD
  have hev : ∀ᶠ k in atTop, y ≤ linearPhiFraction a b c d (n k) ∧
      linearPhiFraction a b c d (n k) < y :=
    (hn_tend.eventually hy).and (hlim.eventually (Iio_mem_nhds hxy))
  obtain ⟨k, hge, hlt⟩ := hev.exists
  exact hlt.not_ge hge

private lemma linearPhiFraction_neg_eq (a : ℕ) (b : ℤ) (c d : ℝ) (n : ℕ) :
    linearPhiFraction a b c d n = -linearPhiFraction a b (-c) (-d) n := by
  rw [linearPhiFraction_def, linearPhiFraction_def]
  have hden : c * (n : ℝ) + d = -((-c) * (n : ℝ) + (-d)) := by ring
  rw [hden, div_neg]

/-- Negative-slope limit superior: for `0 < a`, `b : ℤ`, `c < 0`, and `d : ℝ`,
$\limsup_{n \to \infty} \varphi(an + b)/(cn + d) = 0$. -/
theorem limsup_linearPhiFraction_eq_zero_of_neg {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ}
    (hc : c < 0) (d : ℝ) :
    Filter.limsup (linearPhiFraction a b c d) Filter.atTop = 0 := by
  have hneg_c : 0 < -c := neg_pos.mpr hc
  have hfun : linearPhiFraction a b c d = fun n ↦ -linearPhiFraction a b (-c) (-d) n :=
    funext (linearPhiFraction_neg_eq a b c d)
  rw [hfun, Filter.limsup_neg_eq_neg_liminf_of_eventually_mem_Icc
    (linearPhiFraction_eventually_mem_Icc ha b hneg_c (-d)),
    liminf_linearPhiFraction_eq_zero ha b hneg_c (-d), neg_zero]

/-- Negative-slope limit inferior: for `0 < a`, `b : ℤ`, `c < 0`, and `d : ℝ`,
$\liminf_{n \to \infty} \varphi(an + b)/(cn + d) = D = a \varphi(\gcd(a, b)) / (c \gcd(a, b))$. -/
theorem liminf_linearPhiFraction_eq_of_neg {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ}
    (hc : c < 0) (d : ℝ) :
    Filter.liminf (linearPhiFraction a b c d) Filter.atTop = linearDensityLimit a b c := by
  have hneg_c : 0 < -c := neg_pos.mpr hc
  have hfun : linearPhiFraction a b c d = fun n ↦ -linearPhiFraction a b (-c) (-d) n :=
    funext (linearPhiFraction_neg_eq a b c d)
  rw [hfun, Filter.liminf_neg_eq_neg_limsup_of_eventually_mem_Icc
    (linearPhiFraction_eventually_mem_Icc ha b hneg_c (-d)),
    limsup_linearPhiFraction_eq ha b hneg_c (-d), linearDensityLimit_def, linearDensityLimit_def]
  rw [neg_mul, div_neg, neg_neg]

end LimsupLiminf

end Papers.arxiv_2411_11065
