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
public import «Papers».arxiv_2406_16951.Asymptotics
public import «Papers».arxiv_2406_16951.GeneratingFunctions

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Corollary 4.1, Explicit Partition Weights, and Four-Term Asymptotic Equivalence

Formalization of the specialization of Theorem 4.1 to the exponential generating function of
$F_{n,2}(k)$ (`\section{Asymptotics}`, lines 297–424) in Venkat Murali and Sithembele Nkonkobe,
*Extended Equivalence of Fuzzy Sets* (`arXiv:2406.16951v1`), proved under standard Lean axioms:

1. **Corollary 4.1** (`\label{theorem:200}`, `\label{equation:200}`, lines 297–310):
   - `f₂EgfC` (`f₂EgfC_def`, `coeff_f₂EgfC`, `constantCoeff_f₂EgfC`),
     `stirlingBracket_f₂EgfC_one`, `partitionWeight_f₂EgfC`, and `corollary4_1_stirlingBracket`:
     asymptotic expansion of $\frac{{\varepsilon \brace n}_{\tau_k}}{(\varepsilon)_n}$ for
     $\tau_k(X) = \sum_{n=0}^{\infty} F_{n,2}(k)\frac{X^n}{n!} = \frac{e^{2X}}{(2 - e^X)^{k+1}}$.
   - `not_corollary4_1_literal_eps_independent`: proof that replacing the numerator by any
     $\varepsilon$-independent constant (such as the typographical $F_{n, 2k+2}(k)$ in
     `document3.tex` line 301) fails for all $n \ge 1$ and $q < n$.
2. **Explicit partition weights** (`Section 4`, lines 328–349): `partitionWeight_zero`,
   `partitionWeight_one`, `partitionWeight_two`, `partitionWeight_three` (and their specializations
   `partitionWeight_f₂EgfC_zero` through `partitionWeight_f₂EgfC_three`).
3. **Four-term asymptotic equivalence** (`Section 4`, lines 422–424):
   `stirlingBracket_f₂EgfC_four_term_isEquivalent`.
-/

public section

namespace Papers.arxiv_2406_16951

section Corollary41

/-- Complex exponential generating function $\tau_k(X) = \sum_{n=0}^{\infty} F_{n,2}(k)
\frac{X^n}{n!} \in \mathbb{C}\llbracket X \rrbracket$. -/
@[expose] noncomputable def f₂EgfC (k : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (f₂Formula k n : ℂ) / (n.factorial : ℂ)

/-- Definitional unfolding of `f₂EgfC`. -/
theorem f₂EgfC_def (k : ℕ) :
    f₂EgfC k = PowerSeries.mk fun n ↦ (f₂Formula k n : ℂ) / (n.factorial : ℂ) :=
  rfl

/-- Coefficient of $X^n$ in `f₂EgfC k`. -/
@[simp]
theorem coeff_f₂EgfC (k n : ℕ) :
    PowerSeries.coeff n (f₂EgfC k) = (f₂Formula k n : ℂ) / (n.factorial : ℂ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `f₂EgfC k` equals $1$. -/
@[simp]
theorem constantCoeff_f₂EgfC (k : ℕ) :
    PowerSeries.constantCoeff (f₂EgfC k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_f₂EgfC]
  simp [f₂Formula_def]

/-- Generalized Stirling bracket at exponent $\beta = 1$ for `f₂EgfC k`:
${1 \brace i}_{\tau_k} = \frac{F_{i,2}(k)}{i!}$. -/
theorem stirlingBracket_f₂EgfC_one (k i : ℕ) :
    stirlingBracket (f₂EgfC k) 1 i = (f₂Formula k i : ℂ) / (i.factorial : ℂ) := by
  rw [stirlingBracket_one_exp (constantCoeff_f₂EgfC k), coeff_f₂EgfC]

/-- Specialization of `partitionWeight` to $\tau_k(X) = \sum_{n=0}^{\infty} F_{n,2}(k)
\frac{X^n}{n!}$ at $\beta = 1$, matching Equation (`\label{equation:200}`, lines 306–308). -/
theorem partitionWeight_f₂EgfC (k n j : ℕ) :
    partitionWeight (stirlingBracket (f₂EgfC k) 1) n j =
      partitionWeight (fun i ↦ (f₂Formula k i : ℂ) / (i.factorial : ℂ)) n j := by
  simp only [partitionWeight_def, stirlingBracket_f₂EgfC_one]

/-- **Corollary 4.1** (`\label{theorem:200}`, `\label{equation:200}`, lines 297–310): for
$\tau_k(X) = \sum_{n=0}^{\infty} F_{n,2}(k)\frac{X^n}{n!}$, $q < n$, and
$W_k(n, q) \ne 0$,
$$
\frac{{\varepsilon \brace n}_{\tau_k}}{(\varepsilon)_n} -
\sum_{j=0}^{q} \frac{W_k(n, j)}{(\varepsilon - n + j)_j} =
o\left(\frac{W_k(n, q)}{(\varepsilon - n + q)_q}\right)
$$
as $|\varepsilon| \to \infty$ (`Bornology.cobounded ℂ`), where
$W_k(n, j) = \sum_{\lambda \vdash n,\, |\lambda| = n - j} \prod_{i=1}^{n} \frac{1}{k_i!}
\left(\frac{F_{i,2}(k)}{i!}\right)^{k_i}$. -/
theorem corollary4_1_stirlingBracket (k n q : ℕ) (hq : q < n)
    (hw : partitionWeight (fun i ↦ (f₂Formula k i : ℂ) / (i.factorial : ℂ)) n q ≠ 0) :
    Asymptotics.IsLittleO (Bornology.cobounded ℂ)
      (fun ε : ℂ ↦
        stirlingBracket (f₂EgfC k) ε n / (descPochhammer ℂ n).eval ε -
          ∑ j ∈ Finset.range (q + 1),
            partitionWeight (fun i ↦ (f₂Formula k i : ℂ) / (i.factorial : ℂ)) n j /
              (descPochhammer ℂ j).eval (ε - (n - j : ℕ)))
      (fun ε : ℂ ↦
        partitionWeight (fun i ↦ (f₂Formula k i : ℂ) / (i.factorial : ℂ)) n q /
          (descPochhammer ℂ q).eval (ε - (n - q : ℕ))) := by
  have hw' : partitionWeight (stirlingBracket (f₂EgfC k) 1) n q ≠ 0 := by
    rwa [partitionWeight_f₂EgfC]
  simpa only [one_mul, partitionWeight_f₂EgfC] using
    stirlingBracket_asymptotic_expansion (constantCoeff_f₂EgfC k) 1 n q hq hw'

end Corollary41

section ExplicitPartitionWeights

private lemma multiset_sum_pred_add_card (s : Multiset ℕ) (hs : ∀ m ∈ s, 1 ≤ m) :
    (s.map (· - 1)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ m ∈ t, 1 ≤ m := fun m hm ↦ hs m (Multiset.mem_cons_of_mem hm)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have := ih ht
    omega

private lemma multiset_sum_pred_le_four (s : Multiset ℕ) (hs : ∀ m ∈ s, 1 ≤ m ∧ m ≤ 4) :
    (s.map (· - 1)).sum = s.count 2 + 2 * s.count 3 + 3 * s.count 4 ∧
      s.card = s.count 1 + s.count 2 + s.count 3 + s.count 4 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ m ∈ t, 1 ≤ m ∧ m ≤ 4 := fun m hm ↦ hs m (Multiset.mem_cons_of_mem hm)
    obtain ⟨ih1, ih2⟩ := ih ht
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.count_cons]
    rcases ha with ⟨ha1, ha4⟩
    interval_cases a <;> simp <;> omega

private lemma multiset_eq_replicate_of_le_four (s : Multiset ℕ) (hs : ∀ m ∈ s, 1 ≤ m ∧ m ≤ 4) :
    s = Multiset.replicate (s.count 1) 1 + Multiset.replicate (s.count 2) 2 +
      Multiset.replicate (s.count 3) 3 + Multiset.replicate (s.count 4) 4 := by
  ext m
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases hm1 : m = 1
  · subst hm1; simp
  · by_cases hm2 : m = 2
    · subst hm2; simp
    · by_cases hm3 : m = 3
      · subst hm3; simp
      · by_cases hm4 : m = 4
        · subst hm4; simp
        · have hnot : m ∉ s := fun hmem ↦ by
            have := hs m hmem
            omega
          simp [Multiset.count_eq_zero_of_notMem hnot, Ne.symm hm1, Ne.symm hm2,
            Ne.symm hm3, Ne.symm hm4]

private lemma partition_sum_pred_eq_of_card {n j : ℕ} (p : Nat.Partition n)
    (hcard : p.parts.card = n - j) (hjn : j ≤ n) :
    (p.parts.map (· - 1)).sum = j := by
  have h1 := multiset_sum_pred_add_card p.parts (fun m hm ↦ p.parts_pos hm)
  rw [p.parts_sum, hcard] at h1
  omega

private lemma mem_parts_le_of_sum_pred_eq {n j : ℕ} (p : Nat.Partition n)
    (hsum : (p.parts.map (· - 1)).sum = j) {m : ℕ} (hm : m ∈ p.parts) :
    m ≤ j + 1 := by
  have hmem : m - 1 ∈ p.parts.map (· - 1) := Multiset.mem_map.mpr ⟨m, hm, rfl⟩
  have hle : m - 1 ≤ (p.parts.map (· - 1)).sum := Multiset.le_sum_of_mem hmem
  omega

private lemma count_replicate_one_of_ne {i : ℕ} (hi : i ≠ 1) (k : ℕ) :
    (Multiset.replicate k 1).count i = 0 := by
  simp [Multiset.count_replicate, Ne.symm hi]

/-- Explicit formula for $W(n, 0)$ (`Section 4`, line 331): for $n \ge 1$,
$W(n, 0) = \frac{a_1^n}{n!}$. -/
theorem partitionWeight_zero (a : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    partitionWeight a n 0 = a 1 ^ n / (n.factorial : ℂ) := by
  rw [partitionWeight_def]
  let p₀ : Nat.Partition n :=
    { parts := Multiset.replicate n 1
      parts_pos := fun {m} hm ↦ by
        rw [Multiset.mem_replicate] at hm; omega
      parts_sum := by simp }
  have hfilter :
      Finset.univ.filter (fun p : Nat.Partition n ↦ p.parts.card = n - 0) = {p₀} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Nat.sub_zero]
    refine ⟨fun hcard ↦ ?_, fun hp ↦ by simp [hp, p₀]⟩
    have hpred := partition_sum_pred_eq_of_card p (by simpa using hcard) (Nat.zero_le n)
    have hle4 : ∀ m ∈ p.parts, 1 ≤ m ∧ m ≤ 4 := fun m hm ↦
      ⟨p.parts_pos hm, by have := mem_parts_le_of_sum_pred_eq p hpred hm; omega⟩
    obtain ⟨hc1, hc2⟩ := multiset_sum_pred_le_four p.parts hle4
    ext
    rw [multiset_eq_replicate_of_le_four p.parts hle4]
    have hc_vals : p.parts.count 1 = n ∧ p.parts.count 2 = 0 ∧
        p.parts.count 3 = 0 ∧ p.parts.count 4 = 0 := by omega
    rcases hc_vals with ⟨c1, c2, c3, c4⟩
    simp [p₀, c1, c2, c3, c4]
  rw [hfilter, Finset.sum_singleton, ← Finset.mul_prod_erase _ _ (Finset.left_mem_Icc.mpr hn)]
  have hprod_rest :
      ∏ i ∈ (Finset.Icc 1 n).erase 1,
        a i ^ (p₀.parts.count i) / ((p₀.parts.count i).factorial : ℂ) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
    have hcnt : p₀.parts.count i = 0 := count_replicate_one_of_ne hne1 n
    simp [hcnt]
  have hc1 : p₀.parts.count 1 = n := by simp [p₀]
  simp only [hc1, hprod_rest, mul_one]

/-- Explicit formula for $W(n, 1)$ (`Section 4`, line 332): for $n \ge 2$,
$W(n, 1) = \frac{a_1^{n-2}}{(n-2)!} a_2$. -/
theorem partitionWeight_one (a : ℕ → ℂ) {n : ℕ} (hn : 2 ≤ n) :
    partitionWeight a n 1 = a 1 ^ (n - 2) / ((n - 2).factorial : ℂ) * a 2 := by
  rw [partitionWeight_def]
  let p₁ : Nat.Partition n :=
    { parts := 2 ::ₘ Multiset.replicate (n - 2) 1
      parts_pos := fun {m} hm ↦ by
        rcases Multiset.mem_cons.mp hm with rfl | hm'
        · omega
        · rw [Multiset.mem_replicate] at hm'; omega
      parts_sum := by
        rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
        omega }
  have hfilter :
      Finset.univ.filter (fun p : Nat.Partition n ↦ p.parts.card = n - 1) = {p₁} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hcard ↦ ?_, fun hp ↦ by simp [hp, p₁]; omega⟩
    have hpred := partition_sum_pred_eq_of_card p hcard (by omega)
    have hle4 : ∀ m ∈ p.parts, 1 ≤ m ∧ m ≤ 4 := fun m hm ↦
      ⟨p.parts_pos hm, by have := mem_parts_le_of_sum_pred_eq p hpred hm; omega⟩
    obtain ⟨hc1, hc2⟩ := multiset_sum_pred_le_four p.parts hle4
    ext
    rw [multiset_eq_replicate_of_le_four p.parts hle4]
    have hc_vals : p.parts.count 1 = n - 2 ∧ p.parts.count 2 = 1 ∧
        p.parts.count 3 = 0 ∧ p.parts.count 4 = 0 := by omega
    rcases hc_vals with ⟨c1, c2, c3, c4⟩
    simp only [p₁, Multiset.count_add, Multiset.count_cons, Multiset.count_replicate,
      c1, c2, c3, c4]
    split_ifs <;> subst_vars <;> omega
  rw [hfilter, Finset.sum_singleton]
  have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2mem : 2 ∈ (Finset.Icc 1 n).erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hn⟩⟩
  rw [← Finset.mul_prod_erase _ _ h1mem, ← Finset.mul_prod_erase _ _ h2mem]
  have hprod_rest :
      ∏ i ∈ ((Finset.Icc 1 n).erase 1).erase 2,
        a i ^ (p₁.parts.count i) / ((p₁.parts.count i).factorial : ℂ) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne2 : i ≠ 2 := (Finset.mem_erase.mp hi).1
    have hne1 : i ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hcnt : p₁.parts.count i = 0 := by
      simp only [p₁, Multiset.count_cons, hne2, ↓reduceIte, count_replicate_one_of_ne hne1]
    simp [hcnt]
  have hc1 : p₁.parts.count 1 = n - 2 := by simp [p₁]
  have hc2 : p₁.parts.count 2 = 1 := by
    simp only [p₁, Multiset.count_cons_self,
      count_replicate_one_of_ne (by decide : (2 : ℕ) ≠ 1)]
  simp only [hc1, hc2, hprod_rest, pow_one, Nat.factorial_one, Nat.cast_one, div_one, mul_one]

/-- Explicit formula for $W(n, 2)$ (`Section 4`, line 333): for $n \ge 4$,
$W(n, 2) = \frac{a_1^{n-3}}{(n-3)!} a_3 + \frac{a_1^{n-4}}{2! (n-4)!} a_2^2$. -/
theorem partitionWeight_two (a : ℕ → ℂ) {n : ℕ} (hn : 4 ≤ n) :
    partitionWeight a n 2 =
      a 1 ^ (n - 3) / ((n - 3).factorial : ℂ) * a 3 +
        a 1 ^ (n - 4) / (2 * ((n - 4).factorial : ℂ)) * a 2 ^ 2 := by
  rw [partitionWeight_def]
  let p₃ : Nat.Partition n :=
    { parts := 3 ::ₘ Multiset.replicate (n - 3) 1
      parts_pos := fun {m} hm ↦ by
        rcases Multiset.mem_cons.mp hm with rfl | hm'
        · omega
        · rw [Multiset.mem_replicate] at hm'; omega
      parts_sum := by
        rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega }
  let p₂₂ : Nat.Partition n :=
    { parts := Multiset.replicate 2 2 + Multiset.replicate (n - 4) 1
      parts_pos := fun {m} hm ↦ by
        rcases Multiset.mem_add.mp hm with hm' | hm' <;>
          (rw [Multiset.mem_replicate] at hm'; omega)
      parts_sum := by
        rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
          smul_eq_mul]; omega }
  have hne : p₃ ≠ p₂₂ := fun h ↦ by
    have := congr_arg (fun p : Nat.Partition n ↦ p.parts.count 3) h
    simp only [p₃, p₂₂, Multiset.count_cons_self, Multiset.count_add, Multiset.count_replicate,
      show (2 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 3 by decide, ↓reduceIte] at this
    omega
  have hfilter :
      Finset.univ.filter (fun p : Nat.Partition n ↦ p.parts.card = n - 2) = {p₃, p₂₂} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hcard ↦ ?_, fun hp ↦ ?_⟩
    · have hpred := partition_sum_pred_eq_of_card p hcard (by omega)
      have hle4 : ∀ m ∈ p.parts, 1 ≤ m ∧ m ≤ 4 := fun m hm ↦
        ⟨p.parts_pos hm, by have := mem_parts_le_of_sum_pred_eq p hpred hm; omega⟩
      obtain ⟨hc1, hc2⟩ := multiset_sum_pred_le_four p.parts hle4
      have hc4 : p.parts.count 4 = 0 := by omega
      have hcases : (p.parts.count 3 = 1 ∧ p.parts.count 2 = 0 ∧ p.parts.count 1 = n - 3) ∨
          (p.parts.count 3 = 0 ∧ p.parts.count 2 = 2 ∧ p.parts.count 1 = n - 4) := by omega
      rcases hcases with ⟨c3, c2, c1⟩ | ⟨c3, c2, c1⟩
      · left; ext
        rw [multiset_eq_replicate_of_le_four p.parts hle4]
        simp only [p₃, Multiset.count_add, Multiset.count_cons, Multiset.count_replicate,
          c1, c2, c3, hc4]
        split_ifs <;> subst_vars <;> omega
      · right; ext
        rw [multiset_eq_replicate_of_le_four p.parts hle4]
        simp only [p₂₂, Multiset.count_add, Multiset.count_replicate, c1, c2, c3, hc4]
        split_ifs <;> subst_vars <;> omega
    · rcases hp with rfl | rfl <;> simp [p₃, p₂₂] <;> omega
  rw [hfilter, Finset.sum_pair hne]
  congr 1
  · have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h3mem : 3 ∈ (Finset.Icc 1 n).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [← Finset.mul_prod_erase _ _ h1mem, ← Finset.mul_prod_erase _ _ h3mem]
    have hrest :
        ∏ i ∈ ((Finset.Icc 1 n).erase 1).erase 3,
          a i ^ (p₃.parts.count i) / ((p₃.parts.count i).factorial : ℂ) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne3 : i ≠ 3 := (Finset.mem_erase.mp hi).1
      have hne1 : i ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hcnt : p₃.parts.count i = 0 := by
        simp only [p₃, Multiset.count_cons, hne3, ↓reduceIte, count_replicate_one_of_ne hne1]
      simp [hcnt]
    have hc1 : p₃.parts.count 1 = n - 3 := by simp [p₃]
    have hc3 : p₃.parts.count 3 = 1 := by
      simp only [p₃, Multiset.count_cons_self,
        count_replicate_one_of_ne (by decide : (3 : ℕ) ≠ 1)]
    simp only [hc1, hc3, hrest, pow_one, Nat.factorial_one, Nat.cast_one, div_one, mul_one]
  · have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h2mem : 2 ∈ (Finset.Icc 1 n).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [← Finset.mul_prod_erase _ _ h1mem, ← Finset.mul_prod_erase _ _ h2mem]
    have hrest :
        ∏ i ∈ ((Finset.Icc 1 n).erase 1).erase 2,
          a i ^ (p₂₂.parts.count i) / ((p₂₂.parts.count i).factorial : ℂ) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne2 : i ≠ 2 := (Finset.mem_erase.mp hi).1
      have hne1 : i ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hcnt : p₂₂.parts.count i = 0 := by
        simp only [p₂₂, Multiset.count_add, Multiset.count_replicate, Ne.symm hne2, ↓reduceIte,
          count_replicate_one_of_ne hne1]
      simp [hcnt]
    have hc1 : p₂₂.parts.count 1 = n - 4 := by simp [p₂₂]
    have hc2 : p₂₂.parts.count 2 = 2 := by
      simp only [p₂₂, Multiset.count_add, Multiset.count_replicate_self,
        count_replicate_one_of_ne (by decide : (2 : ℕ) ≠ 1)]
    simp only [hc1, hc2, hrest, mul_one, Nat.factorial_two, Nat.cast_ofNat]
    ring

/-- Explicit formula for $W(n, 3)$ (`Section 4`, lines 334–348): for $n \ge 6$,
$W(n, 3) = \frac{a_1^{n-4}}{(n-4)!} a_4 + \frac{a_1^{n-5}}{(n-5)!} a_2 a_3 +
\frac{a_1^{n-6}}{3! (n-6)!} a_2^3$. -/
theorem partitionWeight_three (a : ℕ → ℂ) {n : ℕ} (hn : 6 ≤ n) :
    partitionWeight a n 3 =
      a 1 ^ (n - 4) / ((n - 4).factorial : ℂ) * a 4 +
        a 1 ^ (n - 5) / ((n - 5).factorial : ℂ) * a 2 * a 3 +
          a 1 ^ (n - 6) / (6 * ((n - 6).factorial : ℂ)) * a 2 ^ 3 := by
  rw [partitionWeight_def]
  let p₄ : Nat.Partition n :=
    { parts := 4 ::ₘ Multiset.replicate (n - 4) 1
      parts_pos := fun {m} hm ↦ by
        rcases Multiset.mem_cons.mp hm with rfl | hm'
        · omega
        · rw [Multiset.mem_replicate] at hm'; omega
      parts_sum := by
        rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega }
  let p₂₃ : Nat.Partition n :=
    { parts := 2 ::ₘ 3 ::ₘ Multiset.replicate (n - 5) 1
      parts_pos := fun {m} hm ↦ by
        rcases Multiset.mem_cons.mp hm with rfl | hm'
        · omega
        · rcases Multiset.mem_cons.mp hm' with rfl | hm''
          · omega
          · rw [Multiset.mem_replicate] at hm''; omega
      parts_sum := by
        rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
        omega }
  let p₂₂₂ : Nat.Partition n :=
    { parts := Multiset.replicate 3 2 + Multiset.replicate (n - 6) 1
      parts_pos := fun {m} hm ↦ by
        rcases Multiset.mem_add.mp hm with hm' | hm' <;>
          (rw [Multiset.mem_replicate] at hm'; omega)
      parts_sum := by
        rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
          smul_eq_mul]; omega }
  have hne₁₂ : p₄ ≠ p₂₃ := fun h ↦ by
    have := congr_arg (fun p : Nat.Partition n ↦ p.parts.count 4) h
    simp only [p₄, p₂₃, Multiset.count_cons_self, Multiset.count_cons,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte,
      count_replicate_one_of_ne (by decide : (4 : ℕ) ≠ 1)] at this
    omega
  have hne₁₃ : p₄ ≠ p₂₂₂ := fun h ↦ by
    have := congr_arg (fun p : Nat.Partition n ↦ p.parts.count 4) h
    simp only [p₄, p₂₂₂, Multiset.count_cons_self, Multiset.count_add, Multiset.count_replicate,
      show (2 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 4 by decide, ↓reduceIte] at this
    omega
  have hne₂₃ : p₂₃ ≠ p₂₂₂ := fun h ↦ by
    have := congr_arg (fun p : Nat.Partition n ↦ p.parts.count 3) h
    simp only [p₂₃, p₂₂₂, Multiset.count_cons_self, Multiset.count_cons,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Multiset.count_add, Multiset.count_replicate,
      show (2 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 3 by decide] at this
    omega
  have hfilter :
      Finset.univ.filter (fun p : Nat.Partition n ↦ p.parts.card = n - 3) =
        {p₄, p₂₃, p₂₂₂} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hcard ↦ ?_, fun hp ↦ ?_⟩
    · have hpred := partition_sum_pred_eq_of_card p hcard (by omega)
      have hle4 : ∀ m ∈ p.parts, 1 ≤ m ∧ m ≤ 4 := fun m hm ↦
        ⟨p.parts_pos hm, by have := mem_parts_le_of_sum_pred_eq p hpred hm; omega⟩
      obtain ⟨hc1, hc2⟩ := multiset_sum_pred_le_four p.parts hle4
      have hcases :
          (p.parts.count 4 = 1 ∧ p.parts.count 3 = 0 ∧ p.parts.count 2 = 0 ∧
            p.parts.count 1 = n - 4) ∨
          (p.parts.count 4 = 0 ∧ p.parts.count 3 = 1 ∧ p.parts.count 2 = 1 ∧
            p.parts.count 1 = n - 5) ∨
          (p.parts.count 4 = 0 ∧ p.parts.count 3 = 0 ∧ p.parts.count 2 = 3 ∧
            p.parts.count 1 = n - 6) := by omega
      rcases hcases with ⟨c4, c3, c2, c1⟩ | ⟨c4, c3, c2, c1⟩ | ⟨c4, c3, c2, c1⟩
      · left; ext
        rw [multiset_eq_replicate_of_le_four p.parts hle4]
        simp only [p₄, Multiset.count_add, Multiset.count_cons, Multiset.count_replicate,
          c1, c2, c3, c4]
        split_ifs <;> subst_vars <;> omega
      · right; left; ext
        rw [multiset_eq_replicate_of_le_four p.parts hle4]
        simp only [p₂₃, Multiset.count_add, Multiset.count_cons, Multiset.count_replicate,
          c1, c2, c3, c4]
        split_ifs <;> subst_vars <;> omega
      · right; right; ext
        rw [multiset_eq_replicate_of_le_four p.parts hle4]
        simp only [p₂₂₂, Multiset.count_add, Multiset.count_replicate, c1, c2, c3, c4]
        split_ifs <;> subst_vars <;> omega
    · rcases hp with rfl | rfl | rfl <;> simp [p₄, p₂₃, p₂₂₂] <;> omega
  have hnotmem : p₄ ∉ ({p₂₃, p₂₂₂} : Finset (Nat.Partition n)) := by
    simp [hne₁₂, hne₁₃]
  rw [hfilter, Finset.sum_insert hnotmem, Finset.sum_pair hne₂₃, ← add_assoc]
  congr 1
  · congr 1
    · have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h4mem : 4 ∈ (Finset.Icc 1 n).erase 1 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rw [← Finset.mul_prod_erase _ _ h1mem, ← Finset.mul_prod_erase _ _ h4mem]
      have hrest :
          ∏ i ∈ ((Finset.Icc 1 n).erase 1).erase 4,
            a i ^ (p₄.parts.count i) / ((p₄.parts.count i).factorial : ℂ) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hne4 : i ≠ 4 := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hcnt : p₄.parts.count i = 0 := by
          simp only [p₄, Multiset.count_cons, hne4, ↓reduceIte, count_replicate_one_of_ne hne1]
        simp [hcnt]
      have hc1 : p₄.parts.count 1 = n - 4 := by simp [p₄]
      have hc4 : p₄.parts.count 4 = 1 := by
        simp only [p₄, Multiset.count_cons_self,
          count_replicate_one_of_ne (by decide : (4 : ℕ) ≠ 1)]
      simp only [hc1, hc4, hrest, pow_one, Nat.factorial_one, Nat.cast_one, div_one, mul_one]
    · have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h2mem : 2 ∈ (Finset.Icc 1 n).erase 1 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have h3mem : 3 ∈ ((Finset.Icc 1 n).erase 1).erase 2 :=
        Finset.mem_erase.mpr ⟨by omega,
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
      rw [← Finset.mul_prod_erase _ _ h1mem, ← Finset.mul_prod_erase _ _ h2mem,
        ← Finset.mul_prod_erase _ _ h3mem]
      have hrest :
          ∏ i ∈ (((Finset.Icc 1 n).erase 1).erase 2).erase 3,
            a i ^ (p₂₃.parts.count i) / ((p₂₃.parts.count i).factorial : ℂ) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hne3 : i ≠ 3 := (Finset.mem_erase.mp hi).1
        have hne2 : i ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hne1 : i ≠ 1 :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
        have hcnt : p₂₃.parts.count i = 0 := by
          simp only [p₂₃, Multiset.count_cons, hne2, hne3, ↓reduceIte,
            count_replicate_one_of_ne hne1]
        simp [hcnt]
      have hc1 : p₂₃.parts.count 1 = n - 5 := by simp [p₂₃]
      have hc2 : p₂₃.parts.count 2 = 1 := by
        simp only [p₂₃, Multiset.count_cons_self, Multiset.count_cons,
          show (2 : ℕ) ≠ 3 by decide, ↓reduceIte,
          count_replicate_one_of_ne (by decide : (2 : ℕ) ≠ 1)]
      have hc3 : p₂₃.parts.count 3 = 1 := by
        simp only [p₂₃, Multiset.count_cons_self, Multiset.count_cons,
          show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
          count_replicate_one_of_ne (by decide : (3 : ℕ) ≠ 1)]
      simp only [hc1, hc2, hc3, hrest, pow_one, Nat.factorial_one, Nat.cast_one,
        div_one, mul_one, mul_assoc]
  · have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h2mem : 2 ∈ (Finset.Icc 1 n).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [← Finset.mul_prod_erase _ _ h1mem, ← Finset.mul_prod_erase _ _ h2mem]
    have hrest :
        ∏ i ∈ ((Finset.Icc 1 n).erase 1).erase 2,
          a i ^ (p₂₂₂.parts.count i) / ((p₂₂₂.parts.count i).factorial : ℂ) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne2 : i ≠ 2 := (Finset.mem_erase.mp hi).1
      have hne1 : i ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hcnt : p₂₂₂.parts.count i = 0 := by
        simp only [p₂₂₂, Multiset.count_add, Multiset.count_replicate, Ne.symm hne2, ↓reduceIte,
          count_replicate_one_of_ne hne1]
      simp [hcnt]
    have hc1 : p₂₂₂.parts.count 1 = n - 6 := by simp [p₂₂₂]
    have hc2 : p₂₂₂.parts.count 2 = 3 := by
      simp only [p₂₂₂, Multiset.count_add, Multiset.count_replicate_self,
        count_replicate_one_of_ne (by decide : (2 : ℕ) ≠ 1)]
    have hfac3 : ((3 : ℕ).factorial : ℂ) = 6 := by norm_num [Nat.factorial]
    simp only [hc1, hc2, hrest, mul_one, hfac3]
    ring

end ExplicitPartitionWeights

section FourTermAsymptoticsAndErratum

/-- Positivity of `f₂Formula k i` for all `k, i : ℕ`. -/
private lemma f₂Formula_pos (k i : ℕ) : 0 < f₂Formula k i := by
  rw [f₂Formula_def]
  have h0 : 0 ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ i)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun m _ ↦ Nat.zero_le _) h0)
  simp

/-- Non-vanishing of $W_k(n, 3)$ for all $k : \mathbb{N}$ and $n \ge 6$. -/
theorem partitionWeight_f₂EgfC_three_ne_zero (k : ℕ) {n : ℕ} (hn : 6 ≤ n) :
    partitionWeight (fun i ↦ (f₂Formula k i : ℂ) / (i.factorial : ℂ)) n 3 ≠ 0 := by
  rw [partitionWeight_three _ hn]
  let r : ℕ → ℝ := fun i ↦ (f₂Formula k i : ℝ) / (i.factorial : ℝ)
  have hpos : ∀ i : ℕ, 0 < r i := fun i ↦ by
    have hf : (0 : ℝ) < (f₂Formula k i : ℝ) := Nat.cast_pos.mpr (f₂Formula_pos k i)
    have hfac : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
    exact div_pos hf hfac
  let valR : ℝ :=
    r 1 ^ (n - 4) / ((n - 4).factorial : ℝ) * r 4 +
      r 1 ^ (n - 5) / ((n - 5).factorial : ℝ) * r 2 * r 3 +
      r 1 ^ (n - 6) / (6 * ((n - 6).factorial : ℝ)) * r 2 ^ 3
  have hvalR_pos : 0 < valR := by
    dsimp only [valR]
    have h1 := hpos 1
    have h2 := hpos 2
    have h3 := hpos 3
    have h4 := hpos 4
    have hf4 : (0 : ℝ) < ((n - 4).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf5 : (0 : ℝ) < ((n - 5).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf6 : (0 : ℝ) < ((n - 6).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hcast :
      ((f₂Formula k 1 : ℂ) / ((1 : ℕ).factorial : ℂ)) ^ (n - 4) / ((n - 4).factorial : ℂ) *
          ((f₂Formula k 4 : ℂ) / ((4 : ℕ).factorial : ℂ)) +
        ((f₂Formula k 1 : ℂ) / ((1 : ℕ).factorial : ℂ)) ^ (n - 5) / ((n - 5).factorial : ℂ) *
          ((f₂Formula k 2 : ℂ) / ((2 : ℕ).factorial : ℂ)) *
          ((f₂Formula k 3 : ℂ) / ((3 : ℕ).factorial : ℂ)) +
        ((f₂Formula k 1 : ℂ) / ((1 : ℕ).factorial : ℂ)) ^ (n - 6) /
          (6 * ((n - 6).factorial : ℂ)) *
          ((f₂Formula k 2 : ℂ) / ((2 : ℕ).factorial : ℂ)) ^ 3 =
        (valR : ℂ) := by
    dsimp only [valR, r]
    push_cast
    rfl
  intro h0
  rw [hcast] at h0
  exact hvalR_pos.ne' (Complex.ofReal_eq_zero.mp h0)

/-- **Four-term asymptotic equivalence** (`Section 4`, lines 422–424): for all $k : \mathbb{N}$
and $n \ge 6$, as $|\varepsilon| \to \infty$ (`Bornology.cobounded ℂ`),
$$
n!\, {\varepsilon \brace n}_{\tau_k} \sim
n!\,\Big((\varepsilon)_n W_k(n, 0) + (\varepsilon)_{n-1} W_k(n, 1) +
(\varepsilon)_{n-2} W_k(n, 2) + (\varepsilon)_{n-3} W_k(n, 3)\Big).
$$ -/
theorem stirlingBracket_f₂EgfC_four_term_isEquivalent (k : ℕ) {n : ℕ} (hn : 6 ≤ n) :
    Asymptotics.IsEquivalent (Bornology.cobounded ℂ)
      (fun ε : ℂ ↦ (n.factorial : ℂ) * stirlingBracket (f₂EgfC k) ε n)
      (fun ε : ℂ ↦
        (n.factorial : ℂ) *
          ((descPochhammer ℂ n).eval ε *
              partitionWeight (fun i ↦ (f₂Formula k i : ℂ) / (i.factorial : ℂ)) n 0 +
            (descPochhammer ℂ (n - 1)).eval ε *
              partitionWeight (fun i ↦ (f₂Formula k i : ℂ) / (i.factorial : ℂ)) n 1 +
            (descPochhammer ℂ (n - 2)).eval ε *
              partitionWeight (fun i ↦ (f₂Formula k i : ℂ) / (i.factorial : ℂ)) n 2 +
            (descPochhammer ℂ (n - 3)).eval ε *
              partitionWeight (fun i ↦ (f₂Formula k i : ℂ) / (i.factorial : ℂ)) n 3)) := by
  set W : ℕ → ℂ := partitionWeight (fun i ↦ (f₂Formula k i : ℂ) / (i.factorial : ℂ)) n
  have hcor :
      Asymptotics.IsLittleO (Bornology.cobounded ℂ)
        (fun ε : ℂ ↦
          stirlingBracket (f₂EgfC k) ε n / (descPochhammer ℂ n).eval ε -
            ∑ j ∈ Finset.range (3 + 1),
              W j / (descPochhammer ℂ j).eval (ε - (n - j : ℕ)))
        (fun ε : ℂ ↦
          W 3 / (descPochhammer ℂ 3).eval (ε - (n - 3 : ℕ))) :=
    corollary4_1_stirlingBracket k n 3 (by omega) (partitionWeight_f₂EgfC_three_ne_zero k hn)
  have hev_poles : ∀ᶠ ε in Bornology.cobounded ℂ, ∀ m < n, ε ≠ (m : ℂ) := by
    have hfin : ({ε : ℂ | ∃ m < n, ε = (m : ℂ)}).Finite :=
      ((Finset.range n).finite_toSet.image fun m : ℕ ↦ (m : ℂ)).subset
        (by rintro ε ⟨m, hm, rfl⟩; exact ⟨m, Finset.mem_range.mpr hm, rfl⟩)
    filter_upwards [Bornology.isBounded_def.mp hfin.isBounded] with ε hε m hm heq
    exact hε ⟨m, hm, heq⟩
  have hne_poch : ∀ (m : ℕ) {ε : ℂ}, (∀ r < m, ε ≠ (r : ℂ)) →
      (descPochhammer ℂ m).eval ε ≠ 0 := by
    intro m ε hε
    induction m with
    | zero => simp
    | succ d ih =>
      rw [descPochhammer_succ_eval]
      exact mul_ne_zero (ih fun r hr ↦ hε r (Nat.lt_succ_of_lt hr))
        (sub_ne_zero.mpr (hε d (Nat.lt_succ_self d)))
  have hpoch_split : ∀ (j : ℕ) (hjn : j ≤ n) (ε : ℂ),
      (descPochhammer ℂ (n - j)).eval ε * (descPochhammer ℂ j).eval (ε - (n - j : ℕ)) =
        (descPochhammer ℂ n).eval ε := by
    intro j hjn ε
    have hpoly := congrArg (Polynomial.eval ε) (descPochhammer_mul ℂ (n - j) j)
    rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, Nat.sub_add_cancel hjn] at hpoly
    exact hpoly
  have hlo_diff :
      Asymptotics.IsLittleO (Bornology.cobounded ℂ)
        (fun ε : ℂ ↦
          (n.factorial : ℂ) * stirlingBracket (f₂EgfC k) ε n -
            (n.factorial : ℂ) *
              ((descPochhammer ℂ n).eval ε * W 0 +
                (descPochhammer ℂ (n - 1)).eval ε * W 1 +
                (descPochhammer ℂ (n - 2)).eval ε * W 2 +
                (descPochhammer ℂ (n - 3)).eval ε * W 3))
        (fun ε : ℂ ↦ (n.factorial : ℂ) * ((descPochhammer ℂ (n - 3)).eval ε * W 3)) := by
    rw [Asymptotics.isLittleO_iff] at hcor ⊢
    intro c hc
    filter_upwards [hcor hc, hev_poles] with ε hbound hε
    have hn_ne : (descPochhammer ℂ n).eval ε ≠ 0 := hne_poch n hε
    have hsum4 :
        ∑ j ∈ Finset.range 4, W j / (descPochhammer ℂ j).eval (ε - (n - j : ℕ)) =
          W 0 / (descPochhammer ℂ 0).eval (ε - (n - 0 : ℕ)) +
            W 1 / (descPochhammer ℂ 1).eval (ε - (n - 1 : ℕ)) +
            W 2 / (descPochhammer ℂ 2).eval (ε - (n - 2 : ℕ)) +
            W 3 / (descPochhammer ℂ 3).eval (ε - (n - 3 : ℕ)) := by
      simp [Finset.sum_range_succ, add_assoc]
    have hterm_eq : ∀ (j : ℕ) (hjn : j ≤ n),
        (descPochhammer ℂ n).eval ε * (W j / (descPochhammer ℂ j).eval (ε - (n - j : ℕ))) =
          (descPochhammer ℂ (n - j)).eval ε * W j := by
      intro j hjn
      have hsp := hpoch_split j hjn ε
      have hj_ne : (descPochhammer ℂ j).eval (ε - (n - j : ℕ)) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hsp; exact hn_ne hsp.symm
      rw [← hsp]
      field_simp [hj_ne]
    have hfactor :
        (n.factorial : ℂ) * stirlingBracket (f₂EgfC k) ε n -
            (n.factorial : ℂ) *
              ((descPochhammer ℂ n).eval ε * W 0 +
                (descPochhammer ℂ (n - 1)).eval ε * W 1 +
                (descPochhammer ℂ (n - 2)).eval ε * W 2 +
                (descPochhammer ℂ (n - 3)).eval ε * W 3) =
          (n.factorial : ℂ) * (descPochhammer ℂ n).eval ε *
            (stirlingBracket (f₂EgfC k) ε n / (descPochhammer ℂ n).eval ε -
              ∑ j ∈ Finset.range 4, W j / (descPochhammer ℂ j).eval (ε - (n - j : ℕ))) := by
      rw [hsum4]
      have h0 := hterm_eq 0 (by omega)
      have h1 := hterm_eq 1 (by omega)
      have h2 := hterm_eq 2 (by omega)
      have h3 := hterm_eq 3 (by omega)
      simp only [mul_sub, mul_add, mul_assoc, Nat.sub_zero]
      simp only [Nat.sub_zero] at h0
      rw [mul_div_cancel₀ _ hn_ne, h0, h1, h2, h3]
    have hrhs_eq :
        (n.factorial : ℂ) * ((descPochhammer ℂ (n - 3)).eval ε * W 3) =
          (n.factorial : ℂ) * (descPochhammer ℂ n).eval ε *
            (W 3 / (descPochhammer ℂ 3).eval (ε - (n - 3 : ℕ))) := by
      rw [mul_assoc (n.factorial : ℂ), hterm_eq 3 (by omega)]
    rw [hfactor, hrhs_eq, norm_mul ((n.factorial : ℂ) * (descPochhammer ℂ n).eval ε),
      norm_mul ((n.factorial : ℂ) * (descPochhammer ℂ n).eval ε)]
    calc
      ‖(n.factorial : ℂ) * (descPochhammer ℂ n).eval ε‖ *
          ‖stirlingBracket (f₂EgfC k) ε n / (descPochhammer ℂ n).eval ε -
            ∑ j ∈ Finset.range 4, W j / (descPochhammer ℂ j).eval (ε - (n - j : ℕ))‖
        ≤ ‖(n.factorial : ℂ) * (descPochhammer ℂ n).eval ε‖ *
            (c * ‖W 3 / (descPochhammer ℂ 3).eval (ε - (n - 3 : ℕ))‖) := by
          gcongr
      _ = c * (‖(n.factorial : ℂ) * (descPochhammer ℂ n).eval ε‖ *
            ‖W 3 / (descPochhammer ℂ 3).eval (ε - (n - 3 : ℕ))‖) := by
          ring
  have hdom_lower :
      (fun ε : ℂ ↦ (n.factorial : ℂ) * ((descPochhammer ℂ (n - 3)).eval ε * W 3)) =o[
        Bornology.cobounded ℂ]
      (fun ε : ℂ ↦
        (n.factorial : ℂ) *
          ((descPochhammer ℂ n).eval ε * W 0 +
            (descPochhammer ℂ (n - 1)).eval ε * W 1 +
            (descPochhammer ℂ (n - 2)).eval ε * W 2 +
            (descPochhammer ℂ (n - 3)).eval ε * W 3)) := by
    let P_lo : Polynomial ℂ :=
      Polynomial.C ((n.factorial : ℂ) * W 3) * descPochhammer ℂ (n - 3)
    let P_hi : Polynomial ℂ :=
      Polynomial.C ((n.factorial : ℂ) * W 0) * descPochhammer ℂ n +
        (Polynomial.C ((n.factorial : ℂ) * W 1) * descPochhammer ℂ (n - 1) +
          (Polynomial.C ((n.factorial : ℂ) * W 2) * descPochhammer ℂ (n - 2) +
            Polynomial.C ((n.factorial : ℂ) * W 3) * descPochhammer ℂ (n - 3)))
    have hW0_ne : W 0 ≠ 0 := by
      dsimp only [W]
      rw [partitionWeight_zero _ (show 1 ≤ n by omega)]
      have hf1 : (f₂Formula k 1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (f₂Formula_pos k 1).ne'
      have hnum : ((f₂Formula k 1 : ℂ) / ((1 : ℕ).factorial : ℂ)) ^ n ≠ 0 := by
        simp [hf1]
      have hn_fac : ((n.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      exact div_ne_zero hnum hn_fac
    have hn_fac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hlead_ne : (n.factorial : ℂ) * W 0 ≠ 0 := mul_ne_zero hn_fac_ne hW0_ne
    have hdeg_main :
        (Polynomial.C ((n.factorial : ℂ) * W 0) * descPochhammer ℂ n).natDegree = n := by
      rw [Polynomial.natDegree_C_mul hlead_ne, descPochhammer_natDegree]
    have hdeg_tail :
        (Polynomial.C ((n.factorial : ℂ) * W 1) * descPochhammer ℂ (n - 1) +
          (Polynomial.C ((n.factorial : ℂ) * W 2) * descPochhammer ℂ (n - 2) +
            Polynomial.C ((n.factorial : ℂ) * W 3) * descPochhammer ℂ (n - 3))).natDegree < n := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
          (by rw [descPochhammer_natDegree]; omega)
      · refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
            (by rw [descPochhammer_natDegree]; omega)
        · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
            (by rw [descPochhammer_natDegree]; omega)
    have hlt_deg :
        (Polynomial.C ((n.factorial : ℂ) * W 1) * descPochhammer ℂ (n - 1) +
          (Polynomial.C ((n.factorial : ℂ) * W 2) * descPochhammer ℂ (n - 2) +
            Polynomial.C ((n.factorial : ℂ) * W 3) * descPochhammer ℂ (n - 3))).natDegree <
          (Polynomial.C ((n.factorial : ℂ) * W 0) * descPochhammer ℂ n).natDegree :=
      hdeg_tail.trans_eq hdeg_main.symm
    have hdeg_hi : P_hi.degree = (n : WithBot ℕ) := by
      have hne_hi : P_hi ≠ 0 := by
        intro h0
        have := congr_arg Polynomial.natDegree h0
        dsimp only [P_hi] at this
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_deg, hdeg_main,
          Polynomial.natDegree_zero] at this
        omega
      rw [Polynomial.degree_eq_natDegree hne_hi]
      dsimp only [P_hi]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_deg, hdeg_main]
    have hdeg_lo : P_lo.degree < (n : WithBot ℕ) := by
      by_cases h0 : P_lo = 0
      · simp [h0]
      · rw [Polynomial.degree_eq_natDegree h0]
        have hnat : P_lo.natDegree < n :=
          lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
            (by rw [descPochhammer_natDegree]; omega)
        exact WithBot.coe_lt_coe.mpr hnat
    have hdeg_lt : P_lo.degree < P_hi.degree := by
      rw [hdeg_hi]
      exact hdeg_lo
    have hpoly_lo := Polynomial.isLittleO_cobounded_of_degree_lt hdeg_lt
    refine hpoly_lo.congr (fun ε ↦ ?_) (fun ε ↦ ?_)
    · simp [P_lo]; ring
    · simp [P_hi]; ring
  exact hlo_diff.trans hdom_lower

/-- **Compiled-source erratum counterexample** (`Section 4`, Corollary 4.1,
`\label{theorem:200}`, line 301): for every $k : \mathbb{N}$, $n \ge 1$, $q < n$, and any
$\varepsilon$-independent numerator $C : \mathbb{C}$ (such as the literal $F_{n, 2k+2}(k)$ in
`document3.tex` line 301), the asymptotic relation
$$
\frac{C}{(\varepsilon)_n\, n!} - \sum_{j=0}^{q} \frac{W_k(n, j)}{(\varepsilon - n + j)_j} =
o\left(\frac{W_k(n, q)}{(\varepsilon - n + q)_q}\right)
$$
as $|\varepsilon| \to \infty$ is **false**, because the left-hand side converges to
$-W_k(n, 0) = -\frac{(k + 3)^n}{n!} \ne 0$ while the right-hand side is $O(1)$ (and $o(1)$ for
$q \ge 1$). -/
theorem not_corollary4_1_literal_eps_independent (k : ℕ) {n q : ℕ} (hn : 1 ≤ n) (hq : q < n)
    (C : ℂ) :
    ¬ Asymptotics.IsLittleO (Bornology.cobounded ℂ)
      (fun ε : ℂ ↦
        C / ((descPochhammer ℂ n).eval ε * (n.factorial : ℂ)) -
          ∑ j ∈ Finset.range (q + 1),
            partitionWeight (fun i ↦ (f₂Formula k i : ℂ) / (i.factorial : ℂ)) n j /
              (descPochhammer ℂ j).eval (ε - (n - j : ℕ)))
      (fun ε : ℂ ↦
        partitionWeight (fun i ↦ (f₂Formula k i : ℂ) / (i.factorial : ℂ)) n q /
          (descPochhammer ℂ q).eval (ε - (n - q : ℕ))) := by
  set W : ℕ → ℂ := partitionWeight (fun i ↦ (f₂Formula k i : ℂ) / (i.factorial : ℂ)) n
  intro hlo
  have hW0_ne : W 0 ≠ 0 := by
    dsimp only [W]
    rw [partitionWeight_zero _ hn]
    have hf1 : (f₂Formula k 1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (f₂Formula_pos k 1).ne'
    have hnum : ((f₂Formula k 1 : ℂ) / ((1 : ℕ).factorial : ℂ)) ^ n ≠ 0 := by
      simp [hf1]
    have hn_fac : ((n.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact div_ne_zero hnum hn_fac
  have hW0_pos : 0 < ‖W 0‖ := norm_pos_iff.mpr hW0_ne
  have hcob_nat : Filter.Tendsto (fun M : ℕ ↦ (M : ℂ)) Filter.atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [Complex.norm_natCast] using tendsto_natCast_atTop_atTop
  have hterm_tendsto : ∀ (m : ℕ) (hm : 1 ≤ m) (s : ℕ) (A : ℂ),
      Filter.Tendsto (fun M : ℕ ↦ A / (descPochhammer ℂ m).eval ((M : ℂ) - (s : ℕ)))
        Filter.atTop (nhds 0) := by
    intro m hm s A
    let P : Polynomial ℂ := (descPochhammer ℂ m).comp (Polynomial.X - Polynomial.C (s : ℂ))
    have hmon : P.Monic :=
      (monic_descPochhammer ℂ m).comp (Polynomial.monic_X_sub_C (s : ℂ))
        (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero)
    have hdeg : (Polynomial.C A).degree < P.degree := by
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, Polynomial.natDegree_comp,
        descPochhammer_natDegree, Polynomial.natDegree_X_sub_C, mul_one]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hm)
    have hlo_poly : (Polynomial.C A).eval =o[Bornology.cobounded ℂ] P.eval :=
      Polynomial.isLittleO_cobounded_of_degree_lt hdeg
    have hlim_cob : Filter.Tendsto (fun z : ℂ ↦ A / P.eval z)
        (Bornology.cobounded ℂ) (nhds 0) := by
      simpa only [Polynomial.eval_C] using hlo_poly.tendsto_div_nhds_zero
    refine (hlim_cob.comp hcob_nat).congr fun M ↦ ?_
    simp [P]
  have hlo_nat := hlo.comp_tendsto hcob_nat
  have hlhs_tendsto :
      Filter.Tendsto
        (fun M : ℕ ↦
          C / ((descPochhammer ℂ n).eval (M : ℂ) * (n.factorial : ℂ)) -
            ∑ j ∈ Finset.range (q + 1),
              W j / (descPochhammer ℂ j).eval ((M : ℂ) - (n - j : ℕ)))
        Filter.atTop (nhds (-W 0)) := by
    have h1 : Filter.Tendsto
        (fun M : ℕ ↦ C / ((descPochhammer ℂ n).eval (M : ℂ) * (n.factorial : ℂ)))
        Filter.atTop (nhds 0) := by
      have h := hterm_tendsto n hn 0 (C / (n.factorial : ℂ))
      refine h.congr fun M ↦ ?_
      simp [div_div, mul_comm]
    have hsum_split : ∀ M : ℕ,
        ∑ j ∈ Finset.range (q + 1), W j / (descPochhammer ℂ j).eval ((M : ℂ) - (n - j : ℕ)) =
          W 0 + ∑ j ∈ Finset.Ico 1 (q + 1),
            W j / (descPochhammer ℂ j).eval ((M : ℂ) - (n - j : ℕ)) := by
      intro M
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ (Nat.zero_le q))]
      simp
    have hsum_tendsto : ∀ (S : Finset ℕ), (∀ j ∈ S, 1 ≤ j) →
        Filter.Tendsto
          (fun M : ℕ ↦ ∑ j ∈ S, W j / (descPochhammer ℂ j).eval ((M : ℂ) - (n - j : ℕ)))
          Filter.atTop (nhds 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hS
        simp_rw [Finset.sum_insert ha]
        simpa only [add_zero] using
          (hterm_tendsto a (hS a (Finset.mem_insert_self a s)) (n - a) (W a)).add
            (ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
    have h2 := hsum_tendsto (Finset.Ico 1 (q + 1)) fun j hj ↦ (Finset.mem_Ico.mp hj).1
    have hres := h1.sub ((tendsto_const_nhds (x := W 0)).add h2)
    simp only [zero_sub, add_zero] at hres
    exact hres.congr fun M ↦ by rw [hsum_split M]
  let B : ℝ := max ‖W 0‖ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hrhs_bound : ∀ᶠ M : ℕ in Filter.atTop,
      ‖W q / (descPochhammer ℂ q).eval ((M : ℂ) - (n - q : ℕ))‖ ≤ B := by
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · filter_upwards with M
      simp only [Nat.sub_zero, descPochhammer_zero, Polynomial.eval_one, div_one]
      exact le_max_left _ _
    · filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp
        (hterm_tendsto q hq_pos (n - q) (W q))).eventually
        (Iic_mem_nhds zero_lt_one)] with M hM
      exact hM.trans (le_max_right _ _)
  have hε_pos : 0 < ‖W 0‖ / (2 * B) := by positivity
  have hnorm_lim : Filter.Tendsto
      (fun M : ℕ ↦
        ‖C / ((descPochhammer ℂ n).eval (M : ℂ) * (n.factorial : ℂ)) -
          ∑ j ∈ Finset.range (q + 1),
            W j / (descPochhammer ℂ j).eval ((M : ℂ) - (n - j : ℕ))‖)
      Filter.atTop (nhds ‖W 0‖) := by
    simpa only [norm_neg] using hlhs_tendsto.norm
  have hgt : ∀ᶠ M : ℕ in Filter.atTop,
      ‖W 0‖ / 2 <
        ‖C / ((descPochhammer ℂ n).eval (M : ℂ) * (n.factorial : ℂ)) -
          ∑ j ∈ Finset.range (q + 1),
            W j / (descPochhammer ℂ j).eval ((M : ℂ) - (n - j : ℕ))‖ :=
    hnorm_lim.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨M, hM1, hM2, hM3⟩ := (hlo_nat.def hε_pos |>.and (hrhs_bound.and hgt)).exists
  have hle_half :
      ‖C / ((descPochhammer ℂ n).eval (M : ℂ) * (n.factorial : ℂ)) -
        ∑ j ∈ Finset.range (q + 1),
          W j / (descPochhammer ℂ j).eval ((M : ℂ) - (n - j : ℕ))‖ ≤ ‖W 0‖ / 2 := by
    calc
      _ ≤ (‖W 0‖ / (2 * B)) * ‖W q / (descPochhammer ℂ q).eval ((M : ℂ) - (n - q : ℕ))‖ := hM1
      _ ≤ (‖W 0‖ / (2 * B)) * B := by gcongr
      _ = ‖W 0‖ / 2 := by field_simp [hB_pos.ne']
  linarith

end FourTermAsymptoticsAndErratum

end Papers.arxiv_2406_16951
