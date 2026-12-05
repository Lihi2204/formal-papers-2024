module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Kontorovich, Xin Zhang, "On the
   Local–Global Conjecture for Combinatorial Period Lengths of Closed Billiards on the Regular
   Pentagon", arXiv:2409.10682, https://arxiv.org/abs/2409.10682, DOI:
   https://doi.org/10.1093/imrn/rnaf227. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.Filter.AtTopBot.Basic

import PaperLib.NumberTheory.Sieve.MultiplicativeUpperBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bilinear Form Sieve Bounds and Congruence Admissibility

Formalization of the bilinear form representation sieve for $l(x, y) = A x y + B x + C y$ with
$A \ge 1$ and $\gcd(A, B) = 1$, including the density-one upper bound on missed positive integers,
the prime-exclusion lower bound $\gg X / \log X$ on missed integers (for both positive and
nonnegative variables), and an arithmetic-progression admissibility corollary for sets containing
affine images of $l(x, y)$.

## Main declarations

* `bilinearForm`, `bilinearForm_def`, `bilinearForm_mul_add`, `bilinearForm_gcd_mul_add`:
  the bilinear form $l(x, y) = A x y + B x + C y$ and its full and gcd-reduced factorizations.
* `IsBilinearPosRep`, `IsBilinearNatRep`, `isBilinearPosRep_iff`, `isBilinearNatRep_iff`,
  `isBilinearNatRep_of_pos`, `isBilinearPosRep_iff_exists_mem_Icc`,
  `isBilinearNatRep_iff_exists_mem_range`, `instDecidablePredIsBilinearPosRep`,
  `instDecidablePredIsBilinearNatRep`: positive and nonnegative representability with constructive
  decidability.
* `bilinearMissedCount`, `bilinearRepCount`, `bilinearNatMissedCount`,
  `bilinearMissedCount_def`, `bilinearRepCount_def`, `bilinearNatMissedCount_def`,
  `bilinearRepCount_add_missedCount`, `bilinearNatMissedCount_le_bilinearMissedCount`:
  counting functions up to $X$.
* `isBilinearPosRep_of_dvd`, `bilinearMissedCount_le`, `bilinearRepCount_prop_error`,
  `tendsto_bilinearRepCount_div`: factorization criterion, $O(X / (\log X)^{1 / \varphi(A)})$
  missed-count upper bound, proportion error bound, and density-one limit.
* `not_prime_gcd_mul_bilinearForm_add`, `not_prime_gcd_mul_bilinearForm_add_of_two_le`,
  `not_isBilinearPosRep_of_prime`, `not_isBilinearNatRep_of_prime`,
  `bilinearMissedCount_ge`, `bilinearNatMissedCount_ge`: prime exclusion and $\gg X / \log X$
  lower bounds on missed integers.
* `erratum5_prime_mod_BC_discrepancy`, `erratum5_five_families_no_prime_mod_BC`: counterexample
  to the literal prime-exclusion remark in `rmk:missed` and verification that none of the five
  Section-4 bilinear families admit primes $n \equiv B C \pmod A$.
* `modEq_of_bilinear_subset`: density-one local admissibility in arithmetic progressions.

## Source correspondence

Corresponds to `arXiv:2409.10682` (`Submit.tex`), Section `sec:pfMain`:
* `\label{0827}` (`Submit.tex:383–407`): `bilinearForm_mul_add`, `isBilinearPosRep_of_dvd`,
  `bilinearMissedCount_le`, `bilinearRepCount_prop_error`, `tendsto_bilinearRepCount_div`
  (generalized from $B, C \ge 1$ to all $B, C \in \mathbb{N}$ with $A \ge 1$ and $\gcd(A, B) = 1$,
  covering also the $C = 0$ application in Section `sec:recip`).
* `\label{rmk:missed}` (`Submit.tex:414–417`): `bilinearForm_gcd_mul_add`,
  `not_prime_gcd_mul_bilinearForm_add`, `not_prime_gcd_mul_bilinearForm_add_of_two_le`,
  `bilinearMissedCount_ge`, `bilinearNatMissedCount_ge`, `erratum5_prime_mod_BC_discrepancy`,
  `erratum5_five_families_no_prime_mod_BC`.
* Section `sec:recip` (`Submit.tex:563–567`): `modEq_of_bilinear_subset`.

## Formalization Notes

Remark `rmk:missed` (`Submit.tex:414–417`) writes that `lem:0827` misses at least $\gg X / \log X$
values *"simply because all primes $n \equiv BC \pmod A$ are automatically excluded."* Under the
hypotheses $A, B, C \ge 1$ with $\gcd(A, B) = 1$, primes $n \equiv B C \pmod A$ can in fact be
represented (`erratum5_prime_mod_BC_discrepancy`: at $(A, B, C) = (2, 1, 1)$, $7$ is prime,
$7 \equiv 1 \pmod 2$, and $l(1, 2) = 7$), and for all five Section-4 triples no prime satisfies
$n \equiv B C \pmod A$ (`erratum5_five_families_no_prime_mod_BC`). The true excluded condition is
$(A / \gcd(A, C)) n + B (C / \gcd(A, C))$ being prime (`not_isBilinearPosRep_of_prime`,
`bilinearMissedCount_ge`, `bilinearNatMissedCount_ge`).
-/

@[expose] public section

namespace Papers.arxiv_2409_10682

open Finset

/-! ### Elementary logarithmic helpers -/

private lemma one_le_log_of_three_le {X : ℝ} (hX : 3 ≤ X) : 1 ≤ Real.log X := by
  simpa [Real.log_exp] using
    Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hX)

private lemma log_le_sqrt_of_pos {X : ℝ} (hX : 0 < X) : Real.log X ≤ Real.sqrt X := by
  have hsq : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have h1 := Real.log_le_sub_one_of_pos (div_pos hsq zero_lt_two)
  rw [Real.log_div hsq.ne' two_ne_zero] at h1
  have h2 : Real.log (Real.sqrt X) ≤ Real.sqrt X / 2 := by linarith [Real.log_two_le_one]
  have h3 : Real.log X = 2 * Real.log (Real.sqrt X) := by
    rw [Real.log_sqrt hX.le]; ring
  linarith

private lemma sqrt_le_div_log_of_three_le {X : ℝ} (hX : 3 ≤ X) :
    Real.sqrt X ≤ X / Real.log X := by
  have hXpos : 0 < X := by linarith
  have hlog : 0 < Real.log X := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hX)
  rw [le_div_iff₀ hlog]
  calc
    Real.sqrt X * Real.log X ≤ Real.sqrt X * Real.sqrt X :=
      mul_le_mul_of_nonneg_left (log_le_sqrt_of_pos hXpos) (Real.sqrt_nonneg X)
    _ = X := Real.mul_self_sqrt hXpos.le

/-! ### Section 1: Bilinear form, representability, decidability, and counting functions -/

/-- The integer bilinear form $l(x, y) = A x y + B x + C y$ on $\mathbb{N}^2$. -/
def bilinearForm (A B C x y : ℕ) : ℕ := A * x * y + B * x + C * y

/-- Definitional expansion of `bilinearForm`. -/
theorem bilinearForm_def (A B C x y : ℕ) :
    bilinearForm A B C x y = A * x * y + B * x + C * y := rfl

/-- Core factorization identity $A l(x, y) + B C = (A y + B)(A x + C)$. -/
theorem bilinearForm_mul_add (A B C x y : ℕ) :
    A * bilinearForm A B C x y + B * C = (A * y + B) * (A * x + C) := by
  rw [bilinearForm_def]; ring

/-- Reduced factorization identity dividing out $d = \gcd(A, C)$:
$(A / d) l(x, y) + B (C / d) = (A y + B)((A / d) x + C / d)$. -/
theorem bilinearForm_gcd_mul_add (A B C x y : ℕ) :
    (A / Nat.gcd A C) * bilinearForm A B C x y + B * (C / Nat.gcd A C) =
      (A * y + B) * ((A / Nat.gcd A C) * x + C / Nat.gcd A C) := by
  have hA : Nat.gcd A C * (A / Nat.gcd A C) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A C)
  have hC : Nat.gcd A C * (C / Nat.gcd A C) = C := Nat.mul_div_cancel' (Nat.gcd_dvd_right A C)
  have hAC : (A / Nat.gcd A C) * C = A * (C / Nat.gcd A C) := by
    calc
      (A / Nat.gcd A C) * C = (A / Nat.gcd A C) * (Nat.gcd A C * (C / Nat.gcd A C)) := by rw [hC]
      _ = (Nat.gcd A C * (A / Nat.gcd A C)) * (C / Nat.gcd A C) := by ring
      _ = A * (C / Nat.gcd A C) := by rw [hA]
  rw [bilinearForm_def]
  calc
    (A / Nat.gcd A C) * (A * x * y + B * x + C * y) + B * (C / Nat.gcd A C)
        = (A / Nat.gcd A C) * A * x * y + B * (A / Nat.gcd A C) * x +
            ((A / Nat.gcd A C) * C) * y + B * (C / Nat.gcd A C) := by ring
    _ = (A / Nat.gcd A C) * A * x * y + B * (A / Nat.gcd A C) * x +
          (A * (C / Nat.gcd A C)) * y + B * (C / Nat.gcd A C) := by rw [hAC]
    _ = (A * y + B) * ((A / Nat.gcd A C) * x + C / Nat.gcd A C) := by ring

/-- Predicate asserting that $n$ is represented by $l(x, y) = A x y + B x + C y$ with positive
integers $x \ge 1$ and $y \ge 1$. -/
def IsBilinearPosRep (A B C n : ℕ) : Prop :=
  ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ bilinearForm A B C x y = n

/-- Predicate asserting that $n$ is represented by $l(x, y) = A x y + B x + C y$ with nonnegative
integers $x, y \in \mathbb{N}$. -/
def IsBilinearNatRep (A B C n : ℕ) : Prop :=
  ∃ x y : ℕ, bilinearForm A B C x y = n

/-- Definitional characterization of `IsBilinearPosRep`. -/
theorem isBilinearPosRep_iff (A B C n : ℕ) :
    IsBilinearPosRep A B C n ↔ ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ bilinearForm A B C x y = n :=
  Iff.rfl

/-- Definitional characterization of `IsBilinearNatRep`. -/
theorem isBilinearNatRep_iff (A B C n : ℕ) :
    IsBilinearNatRep A B C n ↔ ∃ x y : ℕ, bilinearForm A B C x y = n :=
  Iff.rfl

/-- Every positive-integer representation by `bilinearForm` is a nonnegative representation. -/
theorem isBilinearNatRep_of_pos {A B C n : ℕ} (h : IsBilinearPosRep A B C n) :
    IsBilinearNatRep A B C n := by
  rcases h with ⟨x, y, _, _, hxy⟩
  exact ⟨x, y, hxy⟩

/-- Bounded-search characterization of `IsBilinearPosRep`, valid for all
$A, B, C, n \in \mathbb{N}$. -/
theorem isBilinearPosRep_iff_exists_mem_Icc (A B C n : ℕ) :
    IsBilinearPosRep A B C n ↔
      ∃ x ∈ Icc 1 (max 1 n), ∃ y ∈ Icc 1 (max 1 n), bilinearForm A B C x y = n := by
  refine ⟨?_, fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, y, (mem_Icc.mp hx).1, (mem_Icc.mp hy).1, hxy⟩⟩
  rintro ⟨x, y, hx1, hy1, hxy⟩
  rw [bilinearForm_def] at hxy
  let x' : ℕ := if A = 0 ∧ B = 0 then 1 else x
  let y' : ℕ := if A = 0 ∧ C = 0 then 1 else y
  have hx'_le : x' ≤ max 1 n := by
    dsimp [x']
    split_ifs with h0
    · exact le_max_left 1 n
    · refine le_trans ?_ (le_max_right 1 n)
      by_cases hA : A = 0
      · have hB : 1 ≤ B := by omega
        exact (Nat.le_mul_of_pos_left x hB).trans (by omega)
      · have hA1 : 1 ≤ A := by omega
        have h1 : 1 * x * 1 ≤ A * x * y := Nat.mul_le_mul (Nat.mul_le_mul hA1 le_rfl) hy1
        omega
  have hy'_le : y' ≤ max 1 n := by
    dsimp [y']
    split_ifs with h0
    · exact le_max_left 1 n
    · refine le_trans ?_ (le_max_right 1 n)
      by_cases hA : A = 0
      · have hC : 1 ≤ C := by omega
        exact (Nat.le_mul_of_pos_left y hC).trans (by omega)
      · have hA1 : 1 ≤ A := by omega
        have h1 : 1 * 1 * y ≤ A * x * y := Nat.mul_le_mul (Nat.mul_le_mul hA1 hx1) le_rfl
        omega
  refine ⟨x', mem_Icc.mpr ⟨by dsimp [x']; split_ifs <;> omega, hx'_le⟩,
    y', mem_Icc.mpr ⟨by dsimp [y']; split_ifs <;> omega, hy'_le⟩, ?_⟩
  rw [bilinearForm_def, ← hxy]
  dsimp [x', y']
  split_ifs with h1 h2 h2
  · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨_, rfl⟩; simp
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · rcases h2 with ⟨rfl, rfl⟩; simp
  · rfl

/-- Constructive decidability of `IsBilinearPosRep A B C` via bounded search. -/
instance instDecidablePredIsBilinearPosRep (A B C : ℕ) : DecidablePred (IsBilinearPosRep A B C) :=
  fun n ↦ decidable_of_iff' _ (isBilinearPosRep_iff_exists_mem_Icc A B C n)

/-- Bounded-search characterization of `IsBilinearNatRep`, valid for all
$A, B, C, n \in \mathbb{N}$. -/
theorem isBilinearNatRep_iff_exists_mem_range (A B C n : ℕ) :
    IsBilinearNatRep A B C n ↔
      ∃ x ∈ range (n + 1), ∃ y ∈ range (n + 1), bilinearForm A B C x y = n := by
  refine ⟨?_, fun ⟨x, _, y, _, hxy⟩ ↦ ⟨x, y, hxy⟩⟩
  rintro ⟨x, y, hxy⟩
  rw [bilinearForm_def] at hxy
  let x' : ℕ := if (A = 0 ∨ y = 0) ∧ B = 0 then 0 else x
  let y' : ℕ := if (A = 0 ∨ x = 0) ∧ C = 0 then 0 else y
  have hx'_le : x' ≤ n := by
    dsimp [x']
    split_ifs with h0
    · exact Nat.zero_le n
    · by_cases hB : B = 0
      · have hA1 : 1 ≤ A := by omega
        have hy1 : 1 ≤ y := by omega
        have h1 : 1 * x * 1 ≤ A * x * y := Nat.mul_le_mul (Nat.mul_le_mul hA1 le_rfl) hy1
        omega
      · exact (Nat.le_mul_of_pos_left x (by omega : 0 < B)).trans (by omega)
  have hy'_le : y' ≤ n := by
    dsimp [y']
    split_ifs with h0
    · exact Nat.zero_le n
    · by_cases hC : C = 0
      · have hA1 : 1 ≤ A := by omega
        have hx1 : 1 ≤ x := by omega
        have h1 : 1 * 1 * y ≤ A * x * y := Nat.mul_le_mul (Nat.mul_le_mul hA1 hx1) le_rfl
        omega
      · exact (Nat.le_mul_of_pos_left y (by omega : 0 < C)).trans (by omega)
  refine ⟨x', mem_range.mpr (Nat.lt_succ_of_le hx'_le),
    y', mem_range.mpr (Nat.lt_succ_of_le hy'_le), ?_⟩
  rw [bilinearForm_def, ← hxy]
  dsimp [x', y']
  split_ifs with h1 h2 h2
  · rcases h1 with ⟨rfl | rfl, rfl⟩ <;> rcases h2 with ⟨_, rfl⟩ <;> simp
  · rcases h1 with ⟨rfl | rfl, rfl⟩ <;> simp
  · rcases h2 with ⟨rfl | rfl, rfl⟩ <;> simp
  · rfl

/-- Constructive decidability of `IsBilinearNatRep A B C` via bounded search. -/
instance instDecidablePredIsBilinearNatRep (A B C : ℕ) : DecidablePred (IsBilinearNatRep A B C) :=
  fun n ↦ decidable_of_iff' _ (isBilinearNatRep_iff_exists_mem_range A B C n)

/-- Number of integers $1 \le n \le X$ not positively represented by `bilinearForm A B C`. -/
noncomputable def bilinearMissedCount (A B C : ℕ) (X : ℝ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter (fun n ↦ ¬ IsBilinearPosRep A B C n)).card

/-- Number of integers $1 \le n \le X$ positively represented by `bilinearForm A B C`. -/
noncomputable def bilinearRepCount (A B C : ℕ) (X : ℝ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter (fun n ↦ IsBilinearPosRep A B C n)).card

/-- Number of integers $1 \le n \le X$ not nonnegatively represented by `bilinearForm A B C`. -/
noncomputable def bilinearNatMissedCount (A B C : ℕ) (X : ℝ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter (fun n ↦ ¬ IsBilinearNatRep A B C n)).card

/-- Definitional formula for `bilinearMissedCount`. -/
theorem bilinearMissedCount_def (A B C : ℕ) (X : ℝ) :
    bilinearMissedCount A B C X =
      ((Icc 1 ⌊X⌋₊).filter (fun n ↦ ¬ IsBilinearPosRep A B C n)).card := rfl

/-- Definitional formula for `bilinearRepCount`. -/
theorem bilinearRepCount_def (A B C : ℕ) (X : ℝ) :
    bilinearRepCount A B C X =
      ((Icc 1 ⌊X⌋₊).filter (fun n ↦ IsBilinearPosRep A B C n)).card := rfl

/-- Definitional formula for `bilinearNatMissedCount`. -/
theorem bilinearNatMissedCount_def (A B C : ℕ) (X : ℝ) :
    bilinearNatMissedCount A B C X =
      ((Icc 1 ⌊X⌋₊).filter (fun n ↦ ¬ IsBilinearNatRep A B C n)).card := rfl

/-- Partition identity: the represented and missed counts in $[1, \lfloor X \rfloor_+]$ sum to
$\lfloor X \rfloor_+$. -/
theorem bilinearRepCount_add_missedCount (A B C : ℕ) (X : ℝ) :
    bilinearRepCount A B C X + bilinearMissedCount A B C X = ⌊X⌋₊ := by
  simpa [bilinearRepCount_def, bilinearMissedCount_def] using
    Finset.card_filter_add_card_filter_not (s := Icc 1 ⌊X⌋₊)
      (p := fun n ↦ IsBilinearPosRep A B C n)

/-- Every integer missed by nonnegative inputs is also missed by positive inputs. -/
theorem bilinearNatMissedCount_le_bilinearMissedCount (A B C : ℕ) (X : ℝ) :
    bilinearNatMissedCount A B C X ≤ bilinearMissedCount A B C X := by
  rw [bilinearNatMissedCount_def, bilinearMissedCount_def]
  refine Finset.card_le_card fun n hn ↦ ?_
  rcases mem_filter.mp hn with ⟨hnI, hnot⟩
  exact mem_filter.mpr ⟨hnI, fun hpos ↦ hnot (isBilinearNatRep_of_pos hpos)⟩

/-! ### Section 2: Factorization criterion and density-one upper bound -/

/-- Key factorization criterion: if $A \ge 1$ is coprime to $B$ and $M = A n + B C$ has a divisor
$p \ge B + A$ with $p \equiv B \pmod A$ and $M / p \ge C + A$, then $n$ is positively represented
by $l(x, y) = A x y + B x + C y$. -/
theorem isBilinearPosRep_of_dvd {A B C n p : ℕ} (hA : 1 ≤ A) (hAB : Nat.Coprime A B)
    (hdvd : p ∣ A * n + B * C) (hmod : (p : ℤ) ≡ (B : ℤ) [ZMOD (A : ℤ)])
    (hp_ge : B + A ≤ p) (hq_ge : C + A ≤ (A * n + B * C) / p) :
    IsBilinearPosRep A B C n := by
  set q : ℕ := (A * n + B * C) / p
  have hpq : p * q = A * n + B * C := Nat.mul_div_cancel' hdvd
  have hApB_int : (A : ℤ) ∣ ((p - B : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : B ≤ p)]
    exact Int.ModEq.dvd hmod.symm
  have hApB : A ∣ p - B := Int.ofNat_dvd.mp hApB_int
  let y : ℕ := (p - B) / A
  have hy_eq : A * y + B = p := by
    have hmul : A * y = p - B := Nat.mul_div_cancel' hApB
    omega
  have hy1 : 1 ≤ y := by nlinarith
  have hBq_mod : (B : ℤ) * (q : ℤ) ≡ (B : ℤ) * (C : ℤ) [ZMOD (A : ℤ)] := by
    have h1 : (B : ℤ) * (q : ℤ) ≡ (p : ℤ) * (q : ℤ) [ZMOD (A : ℤ)] := hmod.symm.mul_right (q : ℤ)
    have h2 : (p : ℤ) * (q : ℤ) ≡ (B : ℤ) * (C : ℤ) [ZMOD (A : ℤ)] := by
      have hpqZ : (p : ℤ) * (q : ℤ) = (A : ℤ) * (n : ℤ) + (B : ℤ) * (C : ℤ) := by
        exact_mod_cast hpq
      rw [hpqZ]
      simp [Int.ModEq]
    exact h1.trans h2
  have hAB_int : IsCoprime (A : ℤ) (B : ℤ) := Nat.isCoprime_iff_coprime.mpr hAB
  have hAqC_int : (A : ℤ) ∣ ((q - C : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : C ≤ q)]
    have hBmul : (A : ℤ) ∣ (B : ℤ) * ((q : ℤ) - (C : ℤ)) := by
      have hdvd' : (A : ℤ) ∣ (B : ℤ) * (q : ℤ) - (B : ℤ) * (C : ℤ) := Int.ModEq.dvd hBq_mod.symm
      rwa [← mul_sub] at hdvd'
    exact hAB_int.dvd_of_dvd_mul_left hBmul
  have hAqC : A ∣ q - C := Int.ofNat_dvd.mp hAqC_int
  let x : ℕ := (q - C) / A
  have hx_eq : A * x + C = q := by
    have hmul : A * x = q - C := Nat.mul_div_cancel' hAqC
    omega
  have hx1 : 1 ≤ x := by nlinarith
  refine ⟨x, y, hx1, hy1, ?_⟩
  have hprod : A * bilinearForm A B C x y + B * C = A * n + B * C := by
    rw [bilinearForm_mul_add, hy_eq, hx_eq, hpq]
  nlinarith

/-- Upper bound for the missed-integer count of $l(x, y) = A x y + B x + C y$: for all $A \ge 1$
and $B, C \in \mathbb{N}$ with $\gcd(A, B) = 1$, there exists $K > 0$ such that
$\mathrm{bilinearMissedCount}(A, B, C, X) \le K X / (\log X)^{1 / \varphi(A)}$ for all
$X \ge 3$. -/
theorem bilinearMissedCount_le {A B : ℕ} (hA : 1 ≤ A) (C : ℕ) (hAB : Nat.Coprime A B) :
    ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
      (bilinearMissedCount A B C X : ℝ) ≤ K * X / (Real.log X) ^ (1 / (A.totient : ℝ)) := by
  have hAB_int : IsCoprime (B : ℤ) (A : ℤ) := Nat.isCoprime_iff_coprime.mpr hAB.symm
  obtain ⟨K₁, hK₁, hS₁⟩ := Nat.exists_card_Icc_no_prime_dvd_mod_le hA hAB_int (B + A)
  let α : ℝ := 1 / (A.totient : ℝ)
  have htot_ge1 : (1 : ℝ) ≤ (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hA
  have htot_pos : (0 : ℝ) < (A.totient : ℝ) := by linarith
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le1 : α ≤ 1 := div_le_one_of_le₀ htot_ge1 htot_pos.le
  let K : ℝ := (K₁ + 5 * ((C + A : ℕ) : ℝ)) * ((A + B * C : ℕ) : ℝ)
  have hK_pos : 0 < K := by
    have hABC : (0 : ℝ) < ((A + B * C : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < A + B * C)
    dsimp [K]
    positivity
  refine ⟨K, hK_pos, fun X hX ↦ ?_⟩
  let Y : ℝ := (A : ℝ) * X + ((B * C : ℕ) : ℝ)
  have hXpos : 0 < X := by linarith
  have hXY : X ≤ Y := by
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hBC0 : (0 : ℝ) ≤ ((B * C : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp [Y]
    nlinarith
  have hY3 : 3 ≤ Y := hX.trans hXY
  have hYpos : 0 < Y := by linarith
  have hY_le : Y ≤ ((A + B * C : ℕ) : ℝ) * X := by
    have hBC0 : (0 : ℝ) ≤ ((B * C : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcast : ((A + B * C : ℕ) : ℝ) = (A : ℝ) + ((B * C : ℕ) : ℝ) := by push_cast; ring
    dsimp [Y]
    rw [hcast]
    nlinarith
  have hlogX_ge1 : 1 ≤ Real.log X := one_le_log_of_three_le hX
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlogY_ge1 : 1 ≤ Real.log Y := one_le_log_of_three_le hY3
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hlog_mono : Real.log X ≤ Real.log Y := Real.log_le_log hXpos hXY
  have hrpowX_pos : 0 < (Real.log X) ^ α := Real.rpow_pos_of_pos hlogX_pos α
  have hrpowY_pos : 0 < (Real.log Y) ^ α := Real.rpow_pos_of_pos hlogY_pos α
  have hrpow_mono : (Real.log X) ^ α ≤ (Real.log Y) ^ α :=
    Real.rpow_le_rpow hlogX_pos.le hlog_mono hα_pos.le
  have hrpowY_le_logY : (Real.log Y) ^ α ≤ Real.log Y := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlogY_ge1 hα_le1
  let S : Finset ℕ := (Icc 1 ⌊X⌋₊).filter (fun n ↦ ¬ IsBilinearPosRep A B C n)
  let f : ℕ → ℕ := fun n ↦ A * n + B * C
  have hf_inj : Function.Injective f := fun n₁ n₂ hEq ↦ by
    dsimp [f] at hEq
    exact Nat.eq_of_mul_eq_mul_left hA (by omega)
  let S₁ : Finset ℕ := (Icc 1 ⌊Y⌋₊).filter
    (fun M ↦ ∀ p ∈ M.primeFactors, B + A ≤ p → ¬ ((p : ℤ) ≡ (B : ℤ) [ZMOD (A : ℤ)]))
  let S₂ : Finset ℕ := (Ico 1 (C + A)).biUnion (fun k ↦ (Nat.primesLE ⌊Y⌋₊).image (fun p ↦ k * p))
  have hsub : S.image f ⊆ S₁ ∪ S₂ := by
    intro M hM
    rcases mem_image.mp hM with ⟨n, hn, rfl⟩
    rcases mem_filter.mp hn with ⟨hnI, hnot⟩
    rcases mem_Icc.mp hnI with ⟨hn1, hnX⟩
    have hf1 : 1 ≤ f n := by dsimp [f]; nlinarith
    have hfY : f n ≤ ⌊Y⌋₊ := by
      refine Nat.le_floor ?_
      have hn_le_X : (n : ℝ) ≤ X := (by exact_mod_cast hnX : (n : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans
        (Nat.floor_le hXpos.le)
      have hcast : ((f n : ℕ) : ℝ) = (A : ℝ) * (n : ℝ) + ((B * C : ℕ) : ℝ) := by
        dsimp [f]; push_cast; ring
      rw [hcast]
      dsimp [Y]
      nlinarith
    by_cases hno : ∀ p ∈ (f n).primeFactors, B + A ≤ p → ¬ ((p : ℤ) ≡ (B : ℤ) [ZMOD (A : ℤ)])
    · exact mem_union_left S₂ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hf1, hfY⟩, hno⟩)
    · push Not at hno
      rcases hno with ⟨p, hp_mem, hp_ge, hmod⟩
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hdvd : p ∣ f n := Nat.dvd_of_mem_primeFactors hp_mem
      have hq_lt : f n / p < C + A := by
        by_contra hge
        exact hnot (isBilinearPosRep_of_dvd hA hAB hdvd hmod hp_ge (not_lt.mp hge))
      have hk1 : 1 ≤ f n / p := Nat.div_pos (Nat.le_of_dvd hf1 hdvd) hpr.pos
      have hp_le : p ≤ ⌊Y⌋₊ := (Nat.le_of_dvd hf1 hdvd).trans hfY
      refine mem_union_right S₁ (mem_biUnion.mpr ⟨f n / p, mem_Ico.mpr ⟨hk1, hq_lt⟩, ?_⟩)
      exact mem_image.mpr ⟨p, Nat.mem_primesLE.mpr ⟨hp_le, hpr⟩, Nat.div_mul_cancel hdvd⟩
  have hS_le : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    have hcard_nat : S.card ≤ S₁.card + S₂.card := by
      calc
        S.card = (S.image f).card := (Finset.card_image_of_injective S hf_inj).symm
        _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
        _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    exact_mod_cast hcard_nat
  have hS₁_le : (S₁.card : ℝ) ≤ K₁ * Y / (Real.log Y) ^ α := hS₁ Y hY3
  have hS₂_le : (S₂.card : ℝ) ≤ 5 * ((C + A : ℕ) : ℝ) * Y / (Real.log Y) ^ α := by
    have hS₂_nat : S₂.card ≤ (C + A) * (Nat.primesLE ⌊Y⌋₊).card := by
      calc
        S₂.card ≤ ∑ k ∈ Ico 1 (C + A), ((Nat.primesLE ⌊Y⌋₊).image (fun p ↦ k * p)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ Ico 1 (C + A), (Nat.primesLE ⌊Y⌋₊).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = (C + A - 1) * (Nat.primesLE ⌊Y⌋₊).card := by simp
        _ ≤ (C + A) * (Nat.primesLE ⌊Y⌋₊).card := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hpiY : ((Nat.primesLE ⌊Y⌋₊).card : ℝ) ≤ 5 * Y / Real.log Y :=
      Nat.card_primesLE_le_div_log hY3
    have hdiv_le : Y / Real.log Y ≤ Y / (Real.log Y) ^ α :=
      div_le_div_of_nonneg_left hYpos.le hrpowY_pos hrpowY_le_logY
    calc
      (S₂.card : ℝ) ≤ ((C + A : ℕ) : ℝ) * ((Nat.primesLE ⌊Y⌋₊).card : ℝ) := by
        exact_mod_cast hS₂_nat
      _ ≤ ((C + A : ℕ) : ℝ) * (5 * Y / Real.log Y) :=
        mul_le_mul_of_nonneg_left hpiY (Nat.cast_nonneg _)
      _ = 5 * ((C + A : ℕ) : ℝ) * (Y / Real.log Y) := by ring
      _ ≤ 5 * ((C + A : ℕ) : ℝ) * (Y / (Real.log Y) ^ α) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = 5 * ((C + A : ℕ) : ℝ) * Y / (Real.log Y) ^ α := by ring
  rw [bilinearMissedCount_def]
  calc
    (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := hS_le
    _ ≤ K₁ * Y / (Real.log Y) ^ α + 5 * ((C + A : ℕ) : ℝ) * Y / (Real.log Y) ^ α :=
      add_le_add hS₁_le hS₂_le
    _ = (K₁ + 5 * ((C + A : ℕ) : ℝ)) * Y / (Real.log Y) ^ α := by ring
    _ ≤ (K₁ + 5 * ((C + A : ℕ) : ℝ)) * (((A + B * C : ℕ) : ℝ) * X) / (Real.log Y) ^ α :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hY_le (by positivity)) hrpowY_pos.le
    _ = K * X / (Real.log Y) ^ α := by dsimp [K]; ring
    _ ≤ K * X / (Real.log X) ^ α :=
      div_le_div_of_nonneg_left (by positivity) hrpowX_pos hrpow_mono

/-- Proportion error bound for positive representations by $l(x, y) = A x y + B x + C y$: for
$A \ge 1$ and $B, C \in \mathbb{N}$ with $\gcd(A, B) = 1$, there exists $K > 0$ such that
$|\mathrm{bilinearRepCount}(A, B, C, X) / X - 1| \le K / (\log X)^{1 / \varphi(A)}$ for all
$X \ge 3$. -/
theorem bilinearRepCount_prop_error {A B : ℕ} (hA : 1 ≤ A) (C : ℕ) (hAB : Nat.Coprime A B) :
    ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
      |(bilinearRepCount A B C X : ℝ) / X - 1| ≤ K / (Real.log X) ^ (1 / (A.totient : ℝ)) := by
  obtain ⟨K₀, hK₀, hmiss⟩ := bilinearMissedCount_le hA C hAB
  let α : ℝ := 1 / (A.totient : ℝ)
  have htot_ge1 : (1 : ℝ) ≤ (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hA
  have htot_pos : (0 : ℝ) < (A.totient : ℝ) := by linarith
  have hα_le1 : α ≤ 1 := div_le_one_of_le₀ htot_ge1 htot_pos.le
  refine ⟨K₀ + 1, by linarith, fun X hX ↦ ?_⟩
  have hXpos : 0 < X := by linarith
  have hlogX_ge1 : 1 ≤ Real.log X := one_le_log_of_three_le hX
  have hlogX_pos : 0 < Real.log X := by linarith
  have hrpow_pos : 0 < (Real.log X) ^ α := Real.rpow_pos_of_pos hlogX_pos α
  have hpart : (bilinearRepCount A B C X : ℝ) + (bilinearMissedCount A B C X : ℝ) = (⌊X⌋₊ : ℝ) := by
    exact_mod_cast bilinearRepCount_add_missedCount A B C X
  have hfl_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hXpos.le
  have hfl_lt : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hrep_le : (bilinearRepCount A B C X : ℝ) ≤ X := by
    have hnn : (0 : ℝ) ≤ (bilinearMissedCount A B C X : ℝ) := Nat.cast_nonneg _
    linarith
  have hsub_nonpos : (bilinearRepCount A B C X : ℝ) / X - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hXpos]
    exact hrep_le
  have habs_eq : |(bilinearRepCount A B C X : ℝ) / X - 1| =
      (X - (⌊X⌋₊ : ℝ)) / X + (bilinearMissedCount A B C X : ℝ) / X := by
    rw [abs_of_nonpos hsub_nonpos]
    field_simp [hXpos.ne']
    linarith
  have hfrac_le : (X - (⌊X⌋₊ : ℝ)) / X ≤ 1 / (Real.log X) ^ α := by
    have hlog_le_X : Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos hXpos]
    have hrpow_le_log : (Real.log X) ^ α ≤ Real.log X := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlogX_ge1 hα_le1
    exact (div_le_div_of_nonneg_right (by linarith) hXpos.le).trans
      (one_div_le_one_div_of_le hrpow_pos (hrpow_le_log.trans hlog_le_X))
  have hmiss_div : (bilinearMissedCount A B C X : ℝ) / X ≤ K₀ / (Real.log X) ^ α := by
    have h1 := div_le_div_of_nonneg_right (hmiss X hX) hXpos.le
    have hrew : K₀ * X / (Real.log X) ^ α / X = K₀ / (Real.log X) ^ α := by
      field_simp [hXpos.ne', hrpow_pos.ne']
    rwa [hrew] at h1
  rw [habs_eq]
  linarith [show 1 / (Real.log X) ^ α + K₀ / (Real.log X) ^ α = (K₀ + 1) / (Real.log X) ^ α by ring]

/-- Density-one limit: for $A \ge 1$ and $B, C \in \mathbb{N}$ with $\gcd(A, B) = 1$, the
proportion of positive integers $n \le X$ represented by $l(x, y) = A x y + B x + C y$ tends to
$1$ as $X \to \infty$. -/
theorem tendsto_bilinearRepCount_div {A B : ℕ} (hA : 1 ≤ A) (C : ℕ) (hAB : Nat.Coprime A B) :
    Filter.Tendsto (fun X : ℝ ↦ (bilinearRepCount A B C X : ℝ) / X) Filter.atTop (nhds 1) := by
  obtain ⟨K, _, hbound⟩ := bilinearRepCount_prop_error hA C hAB
  have hα_pos : 0 < 1 / (A.totient : ℝ) := by
    have : (0 : ℝ) < (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hA
    positivity
  have hlim : Filter.Tendsto (fun X : ℝ ↦ K / (Real.log X) ^ (1 / (A.totient : ℝ)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hα_pos).comp Real.tendsto_log_atTop)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  exact Filter.eventually_atTop.mpr ⟨3, fun X hX ↦ by simpa [Real.norm_eq_abs] using hbound X hX⟩

/-! ### Section 3: Prime exclusion and lower bounds on missed integers -/

/-- Prime exclusion for positive inputs: for $A, B, C, x, y \ge 1$ and $d = \gcd(A, C)$,
$(A / d) l(x, y) + B (C / d)$ is not prime. -/
theorem not_prime_gcd_mul_bilinearForm_add {A B C x y : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ¬ ((A / Nat.gcd A C) * bilinearForm A B C x y + B * (C / Nat.gcd A C)).Prime := by
  rw [bilinearForm_gcd_mul_add]
  have hd_pos : 0 < Nat.gcd A C := Nat.gcd_pos_of_pos_left C hA
  have hA' : 1 ≤ A / Nat.gcd A C := Nat.div_pos (Nat.gcd_le_left C hA) hd_pos
  have hC' : 1 ≤ C / Nat.gcd A C := Nat.div_pos (Nat.gcd_le_right A hC) hd_pos
  have hfac1 : 2 ≤ A * y + B := by nlinarith
  have hfac2 : 2 ≤ (A / Nat.gcd A C) * x + C / Nat.gcd A C := by nlinarith
  exact Nat.not_prime_mul (by omega) (by omega)

/-- Prime exclusion for nonnegative inputs: when $B \ge 2$ and $C / \gcd(A, C) \ge 2$,
$(A / \gcd(A, C)) l(x, y) + B (C / \gcd(A, C))$ is not prime for all $x, y \in \mathbb{N}$. -/
theorem not_prime_gcd_mul_bilinearForm_add_of_two_le {A B C : ℕ}
    (hB : 2 ≤ B) (hC' : 2 ≤ C / Nat.gcd A C) (x y : ℕ) :
    ¬ ((A / Nat.gcd A C) * bilinearForm A B C x y + B * (C / Nat.gcd A C)).Prime := by
  rw [bilinearForm_gcd_mul_add]
  exact Nat.not_prime_mul (by omega) (by omega)

/-- If $(A / \gcd(A, C)) n + B (C / \gcd(A, C))$ is prime (with $A, B, C \ge 1$), then $n$ is not
positively represented by `bilinearForm A B C`. -/
theorem not_isBilinearPosRep_of_prime {A B C n : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hp : ((A / Nat.gcd A C) * n + B * (C / Nat.gcd A C)).Prime) :
    ¬ IsBilinearPosRep A B C n := by
  rintro ⟨x, y, hx, hy, rfl⟩
  exact not_prime_gcd_mul_bilinearForm_add hA hB hC hx hy hp

/-- If $(A / \gcd(A, C)) n + B (C / \gcd(A, C))$ is prime (with $B \ge 2$ and
$C / \gcd(A, C) \ge 2$), then $n$ is not nonnegatively represented by `bilinearForm A B C`. -/
theorem not_isBilinearNatRep_of_prime {A B C n : ℕ}
    (hB : 2 ≤ B) (hC' : 2 ≤ C / Nat.gcd A C)
    (hp : ((A / Nat.gcd A C) * n + B * (C / Nat.gcd A C)).Prime) :
    ¬ IsBilinearNatRep A B C n := by
  rintro ⟨x, y, rfl⟩
  exact not_prime_gcd_mul_bilinearForm_add_of_two_le hB hC' x y hp

private lemma exists_filter_card_ge_of_prime_excluded {P : ℕ → Prop} [DecidablePred P]
    {A' M₀ : ℕ} (hA' : 1 ≤ A') (hcop : Nat.Coprime A' M₀)
    (hexcl : ∀ n : ℕ, (A' * n + M₀).Prime → P n) :
    ∃ c > 0, ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      c * X / Real.log X ≤ (((Icc 1 ⌊X⌋₊).filter P).card : ℝ) := by
  have hcopZ : IsCoprime (M₀ : ℤ) (A' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  obtain ⟨c₁, hc₁, Y₀, hY₀, hprime_ge⟩ := Nat.exists_prime_mod_card_ge hA' hcopZ
  let X₀ : ℝ := max (max Y₀ (A' : ℝ)) ((4 * ((M₀ + 1 : ℕ) : ℝ) / c₁) ^ 2)
  have hX₀3 : 3 ≤ X₀ := hY₀.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨c₁ / 4, by positivity, X₀, hX₀3, fun X hX ↦ ?_⟩
  have hX3 : 3 ≤ X := hX₀3.trans hX
  have hXpos : 0 < X := by linarith
  have hA'pos : (0 : ℝ) < (A' : ℝ) := by exact_mod_cast hA'
  have hA'1 : (1 : ℝ) ≤ (A' : ℝ) := by exact_mod_cast hA'
  have hY₀_le : Y₀ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hA'_le : (A' : ℝ) ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hsq_le : (4 * ((M₀ + 1 : ℕ) : ℝ) / c₁) ^ 2 ≤ X := (le_max_right _ _).trans hX
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hX3)
  let Q : Finset ℕ := Nat.primesMod A' (M₀ : ℤ) ((A' : ℝ) * X)
  let Qgt : Finset ℕ := Q.filter (fun p ↦ M₀ < p)
  have hQ_ge : c₁ * ((A' : ℝ) * X) / Real.log ((A' : ℝ) * X) ≤ (Q.card : ℝ) :=
    hprime_ge ((A' : ℝ) * X) (hY₀_le.trans (by nlinarith))
  have hlog_le : Real.log ((A' : ℝ) * X) ≤ 2 * Real.log X := by
    have hmul_le : (A' : ℝ) * X ≤ X ^ 2 := by nlinarith
    have h1 := Real.log_le_log (mul_pos hA'pos hXpos) hmul_le
    simpa [Real.log_pow] using h1
  have hlogAX_pos : 0 < Real.log ((A' : ℝ) * X) :=
    lt_of_lt_of_le hlogX_pos (Real.log_le_log hXpos (by nlinarith))
  have hQ_ge2 : (c₁ / 2) * X / Real.log X ≤ (Q.card : ℝ) := by
    have h1 : c₁ * X / (2 * Real.log X) ≤ c₁ * ((A' : ℝ) * X) / Real.log ((A' : ℝ) * X) := by
      calc
        c₁ * X / (2 * Real.log X) ≤ c₁ * X / Real.log ((A' : ℝ) * X) :=
          div_le_div_of_nonneg_left (by positivity) hlogAX_pos hlog_le
        _ ≤ c₁ * ((A' : ℝ) * X) / Real.log ((A' : ℝ) * X) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by nlinarith) hc₁.le) hlogAX_pos.le
    exact (by ring : (c₁ / 2) * X / Real.log X = c₁ * X / (2 * Real.log X)).trans_le
      (h1.trans hQ_ge)
  have hsmall_le : (Q.filter (fun p ↦ ¬ M₀ < p)).card ≤ M₀ + 1 := by
    have hsubR : Q.filter (fun p ↦ ¬ M₀ < p) ⊆ range (M₀ + 1) := fun p hp ↦
      mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
    exact (Finset.card_le_card hsubR).trans (by simp)
  have hQ_split : Qgt.card + (Q.filter (fun p ↦ ¬ M₀ < p)).card = Q.card :=
    Finset.card_filter_add_card_filter_not (s := Q) (p := fun p ↦ M₀ < p)
  have hQgt_ge : (Q.card : ℝ) - ((M₀ + 1 : ℕ) : ℝ) ≤ (Qgt.card : ℝ) := by
    have hsplitR : (Qgt.card : ℝ) + ((Q.filter (fun p ↦ ¬ M₀ < p)).card : ℝ) = (Q.card : ℝ) := by
      exact_mod_cast hQ_split
    have hsmallR : ((Q.filter (fun p ↦ ¬ M₀ < p)).card : ℝ) ≤ ((M₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast hsmall_le
    linarith
  have hM₀_le : ((M₀ + 1 : ℕ) : ℝ) ≤ (c₁ / 4) * X / Real.log X := by
    have hsqrt_ge : 4 * ((M₀ + 1 : ℕ) : ℝ) / c₁ ≤ Real.sqrt X := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * ((M₀ + 1 : ℕ) : ℝ) / c₁)]
      exact Real.sqrt_le_sqrt hsq_le
    have hdiv_ge : 4 * ((M₀ + 1 : ℕ) : ℝ) / c₁ ≤ X / Real.log X :=
      hsqrt_ge.trans (sqrt_le_div_log_of_three_le hX3)
    have hmul := mul_le_mul_of_nonneg_left hdiv_ge (by positivity : (0 : ℝ) ≤ c₁ / 4)
    have hsimp : (c₁ / 4) * (4 * ((M₀ + 1 : ℕ) : ℝ) / c₁) = ((M₀ + 1 : ℕ) : ℝ) := by
      field_simp [hc₁.ne']
    have hrhs : (c₁ / 4) * (X / Real.log X) = (c₁ / 4) * X / Real.log X := by ring
    linarith
  have hQgt_le_P : Qgt.card ≤ ((Icc 1 ⌊X⌋₊).filter P).card := by
    let g : ℕ → ℕ := fun p ↦ (p - M₀) / A'
    have hg_eq : ∀ p ∈ Qgt, A' * g p + M₀ = p := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hQmem, hgt⟩
      rcases Nat.mem_primesMod_iff.mp hQmem with ⟨_, _, hmod⟩
      have hdvdZ : (A' : ℤ) ∣ ((p - M₀ : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : M₀ ≤ p)]
        exact Int.ModEq.dvd hmod.symm
      have hdvd : A' ∣ p - M₀ := Int.ofNat_dvd.mp hdvdZ
      have hmul : A' * g p = p - M₀ := Nat.mul_div_cancel' hdvd
      omega
    have hg_inj : Set.InjOn g (Qgt : Set ℕ) := fun p₁ hp₁ p₂ hp₂ hEq ↦ by
      have h1 := hg_eq p₁ hp₁
      have h2 := hg_eq p₂ hp₂
      rw [hEq] at h1
      omega
    have hg_sub : Qgt.image g ⊆ (Icc 1 ⌊X⌋₊).filter P := by
      intro n hn
      rcases mem_image.mp hn with ⟨p, hp, rfl⟩
      have heq := hg_eq p hp
      rcases mem_filter.mp hp with ⟨hQmem, hgt⟩
      rcases Nat.mem_primesMod_iff.mp hQmem with ⟨hpr, hp_le, _⟩
      have hn1 : 1 ≤ g p := by
        by_contra h0
        have : g p = 0 := by omega
        rw [this, mul_zero, zero_add] at heq
        omega
      have hn_le : g p ≤ ⌊X⌋₊ := by
        refine Nat.le_floor ?_
        have hmul_le : (A' : ℝ) * (g p : ℝ) ≤ (A' : ℝ) * X := by
          have hp_cast : (A' : ℝ) * (g p : ℝ) + (M₀ : ℝ) = (p : ℝ) := by exact_mod_cast heq
          linarith [show (0 : ℝ) ≤ (M₀ : ℝ) from Nat.cast_nonneg M₀]
        exact le_of_mul_le_mul_left hmul_le hA'pos
      have hPn : P (g p) := hexcl (g p) (by rwa [heq])
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hn_le⟩, hPn⟩
    calc
      Qgt.card = (Qgt.image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ ((Icc 1 ⌊X⌋₊).filter P).card := Finset.card_le_card hg_sub
  have hQgt_le_PR : (Qgt.card : ℝ) ≤ (((Icc 1 ⌊X⌋₊).filter P).card : ℝ) := by
    exact_mod_cast hQgt_le_P
  linarith [show (c₁ / 2) * X / Real.log X - (c₁ / 4) * X / Real.log X =
    (c₁ / 4) * X / Real.log X by ring]

/-- Lower bound for the missed-integer count on positive inputs: for all $A, B, C \ge 1$ with
$\gcd(A, B) = 1$, there exist $c > 0$ and $X_0 \ge 3$ such that
$c X / \log X \le \mathrm{bilinearMissedCount}(A, B, C, X)$ for all $X \ge X_0$. -/
theorem bilinearMissedCount_ge {A B C : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hAB : Nat.Coprime A B) :
    ∃ c > 0, ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      c * X / Real.log X ≤ (bilinearMissedCount A B C X : ℝ) := by
  have hd_pos : 0 < Nat.gcd A C := Nat.gcd_pos_of_pos_left C hA
  have hA' : 1 ≤ A / Nat.gcd A C := Nat.div_pos (Nat.gcd_le_left C hA) hd_pos
  have hcopB : Nat.Coprime (A / Nat.gcd A C) B :=
    hAB.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left A C))
  have hcopC : Nat.Coprime (A / Nat.gcd A C) (C / Nat.gcd A C) :=
    Nat.coprime_div_gcd_div_gcd hd_pos
  simpa only [bilinearMissedCount_def] using
    exists_filter_card_ge_of_prime_excluded hA' (hcopB.mul_right hcopC)
      (fun _ hp ↦ not_isBilinearPosRep_of_prime hA hB hC hp)

/-- Lower bound for the missed-integer count on nonnegative inputs: when $A \ge 1$, $B \ge 2$,
$C / \gcd(A, C) \ge 2$, and $\gcd(A, B) = 1$, there exist $c > 0$ and $X_0 \ge 3$ such that
$c X / \log X \le \mathrm{bilinearNatMissedCount}(A, B, C, X)$ for all $X \ge X_0$. -/
theorem bilinearNatMissedCount_ge {A B C : ℕ}
    (hA : 1 ≤ A) (hB : 2 ≤ B) (hC' : 2 ≤ C / Nat.gcd A C) (hAB : Nat.Coprime A B) :
    ∃ c > 0, ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      c * X / Real.log X ≤ (bilinearNatMissedCount A B C X : ℝ) := by
  have hd_pos : 0 < Nat.gcd A C := Nat.gcd_pos_of_pos_left C hA
  have hA' : 1 ≤ A / Nat.gcd A C := Nat.div_pos (Nat.gcd_le_left C hA) hd_pos
  have hcopB : Nat.Coprime (A / Nat.gcd A C) B :=
    hAB.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left A C))
  have hcopC : Nat.Coprime (A / Nat.gcd A C) (C / Nat.gcd A C) :=
    Nat.coprime_div_gcd_div_gcd hd_pos
  simpa only [bilinearNatMissedCount_def] using
    exists_filter_card_ge_of_prime_excluded hA' (hcopB.mul_right hcopC)
      (fun _ hp ↦ not_isBilinearNatRep_of_prime hB hC' hp)

/-- Counterexample to the literal claim in `rmk:missed` that primes $n \equiv B C \pmod A$ are
automatically excluded from $l(x, y) = A x y + B x + C y$: for $(A, B, C) = (2, 1, 1)$ (which
satisfies $A, B, C \ge 1$ and $\gcd(A, B) = 1$), $n = 7$ is prime, $7 \equiv 1 \cdot 1 \pmod 2$,
and $l(1, 2) = 7$. -/
theorem erratum5_prime_mod_BC_discrepancy :
    Nat.Prime 7 ∧ (7 : ℤ) ≡ (1 * 1 : ℤ) [ZMOD (2 : ℤ)] ∧ IsBilinearPosRep 2 1 1 7 :=
  ⟨by decide, by decide, ⟨1, 2, le_rfl, by decide, by simp [bilinearForm_def]⟩⟩

private lemma not_prime_mod_mul_of_dvd {d A B C p : ℕ} (hd : d.Prime) (hdA : d ∣ A)
    (hdBC : d ∣ B * C) (hne : (d : ℤ) % (A : ℤ) ≠ ((B * C : ℕ) : ℤ) % (A : ℤ))
    (hp : p.Prime) (hmod : (p : ℤ) ≡ ((B * C : ℕ) : ℤ) [ZMOD (A : ℤ)]) : False := by
  have hdvd : (d : ℤ) ∣ (p : ℤ) - ((B * C : ℕ) : ℤ) :=
    Int.dvd_trans (Int.natCast_dvd_natCast.mpr hdA) (Int.ModEq.dvd hmod.symm)
  have hdvd_p : d ∣ p := Int.ofNat_dvd.mp
    (by simpa only [sub_add_cancel] using dvd_add hdvd (Int.natCast_dvd_natCast.mpr hdBC))
  rcases (Nat.prime_dvd_prime_iff_eq hd hp).mp hdvd_p with rfl
  exact hne hmod

/-- For all five Section-4 bilinear coefficient triples $(A, B, C) \in
\{(25, 6, 15), (25, 16, 20), (55, 23, 11), (10, 7, 2), (25, 11, 10)\}$, $\gcd(A, B C) > 1$ forces
every prime satisfying $p \equiv B C \pmod A$ to fail modulo $A$, so zero primes satisfy
$n \equiv B C \pmod A$. -/
theorem erratum5_five_families_no_prime_mod_BC :
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ≡ (6 * 15 : ℕ) [ZMOD (25 : ℤ)])) ∧
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ≡ (16 * 20 : ℕ) [ZMOD (25 : ℤ)])) ∧
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ≡ (23 * 11 : ℕ) [ZMOD (55 : ℤ)])) ∧
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ≡ (7 * 2 : ℕ) [ZMOD (10 : ℤ)])) ∧
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ≡ (11 * 10 : ℕ) [ZMOD (25 : ℤ)])) :=
  ⟨fun _ hp h ↦ not_prime_mod_mul_of_dvd (d := 5) (by decide) (by decide) (by decide) (by decide)
      hp h,
   fun _ hp h ↦ not_prime_mod_mul_of_dvd (d := 5) (by decide) (by decide) (by decide) (by decide)
      hp h,
   fun _ hp h ↦ not_prime_mod_mul_of_dvd (d := 11) (by decide) (by decide) (by decide) (by decide)
      hp h,
   fun _ hp h ↦ not_prime_mod_mul_of_dvd (d := 2) (by decide) (by decide) (by decide) (by decide)
      hp h,
   fun _ hp h ↦ not_prime_mod_mul_of_dvd (d := 5) (by decide) (by decide) (by decide) (by decide)
      hp h⟩

/-! ### Section 4: Density-one arithmetic-progression admissibility -/

/-- Congruence admissibility from a bilinear subset: if $S \subseteq \mathbb{Z}$ contains
$m \cdot l(x, y) + s_0$ for all positive $x, y \ge 1$, where $l(x, y) = A x y + B x + C y$ has
$A \ge 1$ and $\gcd(A, B) = 1$, and $s_0 \equiv r \pmod m$, then every $n \equiv r \pmod m$ is
realized modulo every $q \ge 1$ by an element of $S$. -/
theorem modEq_of_bilinear_subset {S : Set ℤ} {m : ℕ} {r s₀ : ℤ} {A B : ℕ}
    (hA : 1 ≤ A) (C : ℕ) (hAB : Nat.Coprime A B)
    (hsub : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → (m : ℤ) * (bilinearForm A B C x y : ℤ) + s₀ ∈ S)
    (hs₀ : s₀ ≡ r [ZMOD (m : ℤ)]) {n : ℤ} (hn : n ≡ r [ZMOD (m : ℤ)])
    {q : ℕ} (hq : 1 ≤ q) :
    ∃ s ∈ S, s ≡ n [ZMOD (q : ℤ)] := by
  have hns₀ : s₀ ≡ n [ZMOD (m : ℤ)] := hs₀.trans hn.symm
  obtain ⟨t, ht⟩ := Int.ModEq.dvd hns₀
  have hnt : (m : ℤ) * t + s₀ = n := by linarith
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  let u : ℕ := (t % (q : ℤ)).toNat
  have hu_cast : (u : ℤ) = t % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t hqZ_pos.ne')
  have hu_lt : u < q := by
    have : (u : ℤ) < (q : ℤ) := by rw [hu_cast]; exact Int.emod_lt_of_pos t hqZ_pos
    exact_mod_cast this
  obtain ⟨K, hK, hmiss⟩ := bilinearMissedCount_le hA C hAB
  have htot_pos : (0 : ℝ) < (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hA
  let α : ℝ := 1 / (A.totient : ℝ)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let L : ℝ := K * (2 * (q : ℝ)) + 1
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hL_pos : 0 < L := by dsimp [L]; positivity
  let E : ℝ := Real.exp (L ^ (A.totient : ℝ))
  let N : ℕ := max 3 (⌊E⌋₊ + 1)
  have hN3 : 3 ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let X : ℝ := ((u + q * N : ℕ) : ℝ)
  have hNX : (N : ℝ) ≤ X := by
    have hnat : N ≤ u + q * N := by nlinarith
    dsimp [X]
    exact_mod_cast hnat
  have hX3 : 3 ≤ X := (by exact_mod_cast hN3 : (3 : ℝ) ≤ (N : ℝ)).trans hNX
  have hX_le : X ≤ 2 * (q : ℝ) * (N : ℝ) := by
    have hnat : u + q * N ≤ 2 * q * N := by nlinarith
    calc
      X = ((u + q * N : ℕ) : ℝ) := rfl
      _ ≤ ((2 * q * N : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = 2 * (q : ℝ) * (N : ℝ) := by push_cast; ring
  have hE_lt_X : E < X := by
    have hE_lt_N : E < (N : ℝ) :=
      (Nat.lt_floor_add_one E).trans_le (by exact_mod_cast le_max_right 3 (⌊E⌋₊ + 1))
    exact hE_lt_N.trans_le hNX
  have hlogX_gt : L ^ (A.totient : ℝ) < Real.log X := by
    simpa [E, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hE_lt_X
  have hrpow_gt : L < (Real.log X) ^ α := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hL_pos.le _) hlogX_gt hα_pos
    have h2 : (L ^ (A.totient : ℝ)) ^ α = L := by
      rw [← Real.rpow_mul hL_pos.le]
      have hmul : (A.totient : ℝ) * α = 1 := by dsimp [α]; field_simp [htot_pos.ne']
      rw [hmul, Real.rpow_one]
    rwa [h2] at h1
  have hrpow_pos : 0 < (Real.log X) ^ α := hL_pos.trans hrpow_gt
  have hmiss_lt : bilinearMissedCount A B C X < N := by
    have hmissR : (bilinearMissedCount A B C X : ℝ) < (N : ℝ) := by
      calc
        (bilinearMissedCount A B C X : ℝ) ≤ K * X / (Real.log X) ^ α := hmiss X hX3
        _ ≤ K * (2 * (q : ℝ) * (N : ℝ)) / (Real.log X) ^ α :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX_le hK.le) hrpow_pos.le
        _ = (K * (2 * (q : ℝ))) * (N : ℝ) / (Real.log X) ^ α := by ring
        _ < (Real.log X) ^ α * (N : ℝ) / (Real.log X) ^ α := by
          refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ?_ hNR_pos) hrpow_pos
          dsimp [L] at hrpow_gt
          linarith
        _ = (N : ℝ) := by field_simp [hrpow_pos.ne']
    exact_mod_cast hmissR
  let T : Finset ℕ := (Icc 1 N).image (fun k ↦ u + q * k)
  have hT_card : T.card = N := by
    have hinj : Function.Injective (fun k ↦ u + q * k) := fun k₁ k₂ hEq ↦ by
      dsimp only at hEq
      exact Nat.eq_of_mul_eq_mul_left hq (by omega)
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hT_sub : T ⊆ Icc 1 ⌊X⌋₊ := by
    intro v hv
    rcases mem_image.mp hv with ⟨k, hk, rfl⟩
    rcases mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hv1 : 1 ≤ u + q * k := by nlinarith
    have hvX : u + q * k ≤ ⌊X⌋₊ := by
      dsimp [X]
      rw [Nat.floor_natCast]
      nlinarith
    exact mem_Icc.mpr ⟨hv1, hvX⟩
  have hex_rep : ∃ v ∈ T, IsBilinearPosRep A B C v := by
    by_contra hall
    push Not at hall
    have hsub_miss : T ⊆ (Icc 1 ⌊X⌋₊).filter (fun v ↦ ¬ IsBilinearPosRep A B C v) :=
      fun v hv ↦ mem_filter.mpr ⟨hT_sub hv, hall v hv⟩
    have hle : T.card ≤ bilinearMissedCount A B C X := by
      rw [bilinearMissedCount_def]
      exact Finset.card_le_card hsub_miss
    omega
  rcases hex_rep with ⟨v, hvT, x, y, hx1, hy1, hxy⟩
  rcases mem_image.mp hvT with ⟨k, _, rfl⟩
  refine ⟨(m : ℤ) * (bilinearForm A B C x y : ℤ) + s₀, hsub x y hx1 hy1, ?_⟩
  rw [hxy, ← hnt]
  have hv_mod : ((u + q * k : ℕ) : ℤ) ≡ t [ZMOD (q : ℤ)] := by
    have h1 : ((u + q * k : ℕ) : ℤ) ≡ (u : ℤ) [ZMOD (q : ℤ)] := by
      push_cast
      simp [Int.ModEq]
    have h2 : (u : ℤ) ≡ t [ZMOD (q : ℤ)] := by
      rw [hu_cast]
      exact Int.mod_modEq t (q : ℤ)
    exact h1.trans h2
  exact (hv_mod.mul_left (m : ℤ)).add_right s₀

end Papers.arxiv_2409_10682
