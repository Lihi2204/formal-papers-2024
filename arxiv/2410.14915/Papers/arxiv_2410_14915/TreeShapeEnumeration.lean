module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe E. Shiff, Noah A. Rosenberg,
   "Enumeration of rooted binary perfect phylogenies", arXiv:2410.14915 (v1),
   https://arxiv.org/abs/2410.14915v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2410_14915.GeneralTreeShape

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-!
# Caterpillar Polynomials, Table 3, Generating Functions & 4-Leaf Shapes (§5.1–§5.2)

This module completes the formalization of Section 5 of Chloe E. Shiff and Noah A. Rosenberg,
*"Enumeration of rooted binary perfect phylogenies"* (`arXiv:2410.14915v1`), building on
`GeneralTreeShape`:

1. **Polynomial representation, `Lemma 13`, `Proposition 12`, closed forms (34)–(41), and
   `Table 3` (§5.1)**:
   - `polySumFrom` and `polySumFrom_eq_of_comp_sub`: discrete polynomial antidifferentiation.
   - `caterpillarEvenPoly` ($f_{s,n}^e$) and `caterpillarOddPoly` ($f_{s,n}^o$) (eqs.
     –).
   - `caterpillarEvenPoly_sub_oddPoly` (`Lemma 13`, ):
     $f_{s,n}^e - f_{s,n}^o = 1 / 2^{n-1}$.
   - `gLeaf_eq_floor_caterpillarEvenPoly` (`Proposition 12`, , eq.
     ): $g_{s,n} = \lfloor f_{s,n}^e \rfloor$.
   - `gLeaf_three_right` through `gLeaf_nine_right`: explicit floor-polynomial closed forms for
     $n = 3, \dots, 9$ (equations (35)–(41), including ).
   - `gLeaf_table_values`: exact verification of all entries and row totals $g_2, \dots, g_{13}$
     in `Table 3`.
2. **Caterpillar generating functions (`Proposition 14`, eqs. ,
   , OEIS A000975 & A005578)**:
   - `GLeafSeries_eq`: $G_n(z) = \frac{z^n}{(1 - z)^n (1 + z)}$ for all $n \ge 2$.
   - `g_add_two_eq`, `three_mul_g_eq`, `GSeries_eq`, `GSeries_hasSum_GLeafSeries`, and
     `GPrimeSeries_mul`: total caterpillar counts, shifted Lichtenberg sequence (OEIS A000975),
     $G(z) = \frac{z^2}{(1 + z)(1 - z)(1 - 2z)}$ (converging for $|z| < 1/2$), and
     $G(z) + \frac{1}{1 - z} = \frac{1 - z - z^2}{(1 + z)(1 - z)(1 - 2z)}$ (OEIS A005578).
3. **Four-leaf symmetric shape and partition of $b_{s,4}$ (`symFourShape`, eq.
   , eqs. (47)–(48), §5.2)**:
   - `eq_caterpillarShape_four_or_symFourShape`, `bLeaf_four_eq_gLeaf_add_symFour`,
     `N_symFourShape_odd`, `N_symFourShape_even`, `N_symFourShape`, and
     `bLeaf_four_eq_symFour_add_caterpillar`.

## Source correspondence

- `ShiffRosenberg-ForArxivSubmission.tex`:
  - Section 5.1: `caterpillarEvenPoly_sub_oddPoly`,
    `gLeaf_eq_floor_caterpillarEvenPoly`, `gLeaf_three_right`..`gLeaf_nine_right`,
    `gLeaf_table_values`, `GLeafSeries_eq`, `GSeries_eq`, `GPrimeSeries_mul`.
  - Section 5.2 (eq. , eqs. (47)–(48)): `N_symFourShape`,
    `bLeaf_four_eq_symFour_add_caterpillar`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Finset Polynomial PowerSeries
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2410_14915

/-! ### 1. Polynomials $f_{s,n}^e, f_{s,n}^o$, `Lemma 13`, `Proposition 12`, Closed Forms (34)–(41),
and `Table 3` -/

/-- Discrete forward-difference antiderivative of the monomial $X^d \in \mathbb{Q}[X]$,
satisfying $Q(X + 1) - Q(X) = X^d$. -/
noncomputable def monoAntidiff : ℕ → Polynomial ℚ
  | 0 => Polynomial.X
  | d + 1 =>
    Polynomial.C (1 / (d + 2 : ℚ)) *
      (Polynomial.X ^ (d + 2) -
        ∑ j : Fin (d + 1),
          Polynomial.C ((Nat.choose (d + 2) j.1 : ℚ)) * monoAntidiff j.1)

theorem monoAntidiff_comp_sub (d : ℕ) :
    (monoAntidiff d).comp (Polynomial.X + 1) - monoAntidiff d = Polynomial.X ^ d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      simp [monoAntidiff]
    | succ d =>
      rw [monoAntidiff, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        Polynomial.C ((Nat.choose (d + 2) j : ℚ)) * monoAntidiff j)]
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.sum_comp]
      have hsum :
          (∑ j ∈ Finset.range (d + 1),
            ((Polynomial.C ((Nat.choose (d + 2) j : ℚ)) * monoAntidiff j).comp
              (Polynomial.X + 1) -
              Polynomial.C ((Nat.choose (d + 2) j : ℚ)) * monoAntidiff j)) =
            ∑ j ∈ Finset.range (d + 1),
              Polynomial.C ((Nat.choose (d + 2) j : ℚ)) * Polynomial.X ^ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, ih j hj]
      have hpow : (Polynomial.X + 1 : Polynomial ℚ) ^ (d + 2) =
          (∑ j ∈ Finset.range (d + 1),
            Polynomial.C ((Nat.choose (d + 2) j : ℚ)) * Polynomial.X ^ j) +
          Polynomial.C ((d + 2 : ℕ) : ℚ) * Polynomial.X ^ (d + 1) +
          Polynomial.X ^ (d + 2) := by
        rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, Nat.choose_succ_self_right,
          Polynomial.C_eq_natCast]
        simp_rw [mul_comm (Polynomial.X ^ _)]
      have hd0 : ((d : ℚ) + 2) ≠ 0 := by positivity
      calc Polynomial.C (1 / (d + 2 : ℚ)) *
              ((Polynomial.X + 1) ^ (d + 2) -
                ∑ x ∈ Finset.range (d + 1),
                  (Polynomial.C ((Nat.choose (d + 2) x : ℚ)) * monoAntidiff x).comp
                    (Polynomial.X + 1)) -
            Polynomial.C (1 / (d + 2 : ℚ)) *
              (Polynomial.X ^ (d + 2) -
                ∑ x ∈ Finset.range (d + 1),
                  Polynomial.C ((Nat.choose (d + 2) x : ℚ)) * monoAntidiff x)
          = Polynomial.C (1 / (d + 2 : ℚ)) *
              (((Polynomial.X + 1) ^ (d + 2) - Polynomial.X ^ (d + 2)) -
                ∑ j ∈ Finset.range (d + 1),
                  ((Polynomial.C ((Nat.choose (d + 2) j : ℚ)) * monoAntidiff j).comp
                    (Polynomial.X + 1) -
                    Polynomial.C ((Nat.choose (d + 2) j : ℚ)) * monoAntidiff j)) := by
              rw [Finset.sum_sub_distrib]
              ring
        _ = Polynomial.C (1 / (d + 2 : ℚ)) *
              (Polynomial.C ((d + 2 : ℕ) : ℚ) * Polynomial.X ^ (d + 1)) := by
              rw [hsum, hpow]
              ring
        _ = Polynomial.X ^ (d + 1) := by
              rw [← mul_assoc, ← Polynomial.C_mul]
              push_cast
              rw [one_div_mul_cancel hd0, Polynomial.C_1, one_mul]

/-- Discrete forward-difference antiderivative of `P : Polynomial ℚ` anchored at `a : ℕ`:
satisfies `Q(X + 1) - Q(X) = P(X)` and `Q(a) = 0`. -/
noncomputable def polySumFrom (a : ℕ) (P : Polynomial ℚ) : Polynomial ℚ :=
  let raw := ∑ d ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff d) * monoAntidiff d
  raw - Polynomial.C (raw.eval (a : ℚ))

theorem polySumFrom_comp_sub (a : ℕ) (P : Polynomial ℚ) :
    (polySumFrom a P).comp (Polynomial.X + 1) - polySumFrom a P = P := by
  dsimp only [polySumFrom]
  set raw := ∑ d ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff d) * monoAntidiff d
  rw [Polynomial.sub_comp, Polynomial.C_comp]
  have hsub : raw.comp (Polynomial.X + 1) - Polynomial.C (raw.eval (a : ℚ)) -
      (raw - Polynomial.C (raw.eval (a : ℚ))) =
      raw.comp (Polynomial.X + 1) - raw := by
    ring
  rw [hsub, Polynomial.sum_comp, ← Finset.sum_sub_distrib]
  have hterm : (∑ d ∈ Finset.range (P.natDegree + 1),
      ((Polynomial.C (P.coeff d) * monoAntidiff d).comp (Polynomial.X + 1) -
        Polynomial.C (P.coeff d) * monoAntidiff d)) =
      ∑ d ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff d) * Polynomial.X ^ d := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, monoAntidiff_comp_sub]
  rw [hterm]
  conv_rhs => rw [P.as_sum_range]
  simp only [Polynomial.C_mul_X_pow_eq_monomial]

theorem polySumFrom_eval_self (a : ℕ) (P : Polynomial ℚ) :
    (polySumFrom a P).eval (a : ℚ) = 0 := by
  simp [polySumFrom]

theorem polySumFrom_eval_nat {a b : ℕ} (hab : a ≤ b) (P : Polynomial ℚ) :
    (polySumFrom a P).eval (b : ℚ) = ∑ i ∈ Finset.Ico a b, P.eval (i : ℚ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp [polySumFrom_eval_self]
  | succ k hk ih =>
    have hstep := congrArg (Polynomial.eval (k : ℚ)) (polySumFrom_comp_sub a P)
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one] at hstep
    rw [Finset.sum_Ico_succ_top hk, ← ih]
    push_cast
    linarith

theorem polySumFrom_eq_of_comp_sub {a : ℕ} {P R : Polynomial ℚ}
    (hdiff : R.comp (Polynomial.X + 1) - R = P) (h0 : R.eval (a : ℚ) = 0) :
    polySumFrom a P = R := by
  set D : Polynomial ℚ := polySumFrom a P - R
  have hD0 : ∀ k : ℕ, D.eval ((a + k : ℕ) : ℚ) = 0 := by
    intro k
    induction k with
    | zero =>
      simp [D, polySumFrom_eval_self, h0]
    | succ k ih =>
      have h1 := congrArg (Polynomial.eval ((a + k : ℕ) : ℚ)) (polySumFrom_comp_sub a P)
      have h2 := congrArg (Polynomial.eval ((a + k : ℕ) : ℚ)) hdiff
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one] at h1 h2
      simp only [D, Polynomial.eval_sub] at ih ⊢
      push_cast at h1 h2 ih ⊢
      rw [add_assoc (a : ℚ) (k : ℚ) 1] at h1 h2
      linarith
  let S : Finset ℚ := (Finset.range (D.natDegree + 1)).image fun k : ℕ ↦ ((a + k : ℕ) : ℚ)
  have hinj : Function.Injective (fun k : ℕ ↦ ((a + k : ℕ) : ℚ)) := fun k₁ k₂ h ↦ by
    have h12 : ((a + k₁ : ℕ) : ℚ) = ((a + k₂ : ℕ) : ℚ) := h
    rw [Nat.cast_inj] at h12
    omega
  have hcard : D.natDegree < S.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    omega
  have hD : D = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D S (fun x hx ↦ ?_) hcard
    rw [Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact hD0 k
  exact sub_eq_zero.mp hD

/-- Polynomial $f_{s,n}^e \in \mathbb{Q}[s]$ for $n \ge 2$ (`eq. `):
equals $g_{s,n}$ when $s - n$ is even. -/
noncomputable def caterpillarEvenPoly : ℕ → Polynomial ℚ
  | 0 => 0
  | 1 => 0
  | 2 => Polynomial.C (1 / 2) * Polynomial.X
  | m + 3 =>
    polySumFrom (m + 2) (caterpillarEvenPoly (m + 2)) -
      Polynomial.C (1 / 2 ^ (m + 2)) * (Polynomial.X - Polynomial.C (m + 3 : ℚ))

/-- Polynomial $f_{s,n}^o \in \mathbb{Q}[s]$ for $n \ge 2$ (`eq. `):
equals $g_{s,n}$ when $s - n$ is odd. -/
noncomputable def caterpillarOddPoly : ℕ → Polynomial ℚ
  | 0 => 0
  | 1 => 0
  | 2 => Polynomial.C (1 / 2) * (Polynomial.X - 1)
  | m + 3 =>
    polySumFrom (m + 2) (caterpillarEvenPoly (m + 2)) -
      Polynomial.C (1 / 2 ^ (m + 2)) * (Polynomial.X - Polynomial.C (m + 2 : ℚ))

theorem caterpillarEvenPoly_succ {n : ℕ} (hn : 2 ≤ n) :
    caterpillarEvenPoly (n + 1) =
      polySumFrom n (caterpillarEvenPoly n) -
        Polynomial.C (1 / 2 ^ n) * (Polynomial.X - Polynomial.C (n + 1 : ℚ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [caterpillarEvenPoly, Nat.cast_add, Nat.cast_ofNat, add_assoc,
    show (2 : ℚ) + 1 = 3 by norm_num]

theorem caterpillarOddPoly_succ {n : ℕ} (hn : 2 ≤ n) :
    caterpillarOddPoly (n + 1) =
      polySumFrom n (caterpillarEvenPoly n) -
        Polynomial.C (1 / 2 ^ n) * (Polynomial.X - Polynomial.C (n : ℚ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [caterpillarOddPoly, Nat.cast_add, Nat.cast_ofNat]

/-- `Lemma 13`: for all `n ≥ 2`,
$f_{s,n}^e - f_{s,n}^o = \frac{1}{2^{n-1}}$. -/
theorem caterpillarEvenPoly_sub_oddPoly {n : ℕ} (hn : 2 ≤ n) :
    caterpillarEvenPoly n - caterpillarOddPoly n = Polynomial.C (1 / 2 ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  cases m with
  | zero =>
    simp [caterpillarEvenPoly, caterpillarOddPoly]
    ring
  | succ m =>
    rw [show m + 1 + 2 = (m + 2) + 1 by rfl, caterpillarEvenPoly_succ (by omega),
      caterpillarOddPoly_succ (by omega), show m + 2 + 1 - 1 = m + 2 by omega]
    have hdif : Polynomial.X - Polynomial.C ((m + 2 : ℕ) : ℚ) -
        (Polynomial.X - Polynomial.C (((m + 2 : ℕ) : ℚ) + 1)) = (1 : Polynomial ℚ) := by
      rw [Polynomial.C_add, Polynomial.C_1]
      ring
    rw [sub_sub_sub_cancel_left, ← mul_sub, hdif, mul_one]

private lemma count_odd_range (n : ℕ) :
    ((Finset.range n).filter Odd).card = n / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hk
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      obtain ⟨m, rfl⟩ := hk
      omega
    · rw [ih]
      obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hk
      omega

private lemma caterpillarPolys_spec (n : ℕ) (hn : 2 ≤ n) :
    (∀ s ≥ n, Even (s - n) → (caterpillarEvenPoly n).eval (s : ℚ) = (gLeaf s n : ℚ)) ∧
    (∀ s ≥ n, Odd (s - n) → (caterpillarOddPoly n).eval (s : ℚ) = (gLeaf s n : ℚ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero =>
    refine ⟨fun s hs hev ↦ ?_, fun s hs hodd ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hev
      have hs2 : s = 2 * (m + 1) := by omega
      rw [gLeaf_two_right_nat hs, hs2, show 2 * (m + 1) / 2 = m + 1 by omega]
      simp [caterpillarEvenPoly]
    · obtain ⟨m, hm⟩ := hodd
      have hs2 : s = 2 * (m + 1) + 1 := by omega
      rw [gLeaf_two_right_nat hs, hs2, show (2 * (m + 1) + 1) / 2 = m + 1 by omega]
      simp [caterpillarOddPoly]
  | succ k ih =>
    obtain ⟨ihE, ihO⟩ := ih (by omega)
    have hfloor : ∀ i ≥ k + 2,
        (gLeaf i (k + 2) : ℚ) =
          (caterpillarEvenPoly (k + 2)).eval (i : ℚ) -
            if Odd (i - (k + 2)) then (1 / 2 ^ (k + 1) : ℚ) else 0 := by
      intro i him
      by_cases hodd : Odd (i - (k + 2))
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h), ← ihO i him hodd]
        have hsub := congrArg (Polynomial.eval (i : ℚ))
          (caterpillarEvenPoly_sub_oddPoly (n := k + 2) (by omega))
        simp only [Polynomial.eval_sub, Polynomial.eval_C,
          show k + 2 - 1 = k + 1 by rfl] at hsub
        linarith
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), sub_zero]
        exact (ihE i him (Nat.not_odd_iff_even.mp hodd)).symm
    have hsum : ∀ s ≥ k + 3,
        (gLeaf s (k + 3) : ℚ) =
          (polySumFrom (k + 2) (caterpillarEvenPoly (k + 2))).eval (s : ℚ) -
            (1 / 2 ^ (k + 1) : ℚ) * (((s - (k + 2)) / 2 : ℕ) : ℚ) := by
      intro s hs
      rw [show k + 3 = (k + 2) + 1 by rfl, gLeaf_succ_rec (by omega) hs, Nat.cast_sum,
        polySumFrom_eval_nat (by omega) (caterpillarEvenPoly (k + 2)),
        ← Finset.Ico_succ_right_eq_Icc]
      change (∑ i ∈ Finset.Ico (k + 2) ((s - 1) + 1), (gLeaf i (k + 2) : ℚ)) = _
      rw [show s - 1 + 1 = s by omega]
      have hcongr : (∑ i ∈ Finset.Ico (k + 2) s, (gLeaf i (k + 2) : ℚ)) =
          ∑ i ∈ Finset.Ico (k + 2) s, ((caterpillarEvenPoly (k + 2)).eval (i : ℚ) -
            if Odd (i - (k + 2)) then (1 / 2 ^ (k + 1) : ℚ) else 0) :=
        Finset.sum_congr rfl fun i hi ↦ hfloor i (Finset.mem_Ico.mp hi).1
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hcnt : ((Finset.Ico (k + 2) s).filter fun x ↦ Odd (x - (k + 2))).card =
          (s - (k + 2)) / 2 := by
        have hbij : (Finset.Ico (k + 2) s).filter (fun x ↦ Odd (x - (k + 2))) =
            ((Finset.range (s - (k + 2))).filter Odd).image (· + (k + 2)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, Finset.mem_image]
          refine ⟨fun ⟨⟨hmx, hxs⟩, hodd⟩ ↦ ⟨x - (k + 2), ⟨by omega, hodd⟩, by omega⟩, ?_⟩
          rintro ⟨y, ⟨hys, hodd⟩, rfl⟩
          exact ⟨⟨by omega, by omega⟩, by simpa using hodd⟩
        rw [hbij, Finset.card_image_of_injective _ (add_left_injective (k + 2)), count_odd_range]
      rw [Finset.sum_const, nsmul_eq_mul, hcnt, mul_comm]
    refine ⟨fun s hs hev ↦ ?_, fun s hs hodd ↦ ?_⟩
    · rw [show k + 1 + 2 = (k + 2) + 1 by rfl, caterpillarEvenPoly_succ (by omega)]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [show k + 2 + 1 = k + 3 by rfl, hsum s hs]
      obtain ⟨q, hq⟩ := hev
      have hq' : s - (k + 2) = 2 * q + 1 := by omega
      have hq1 : (s - (k + 2)) / 2 = q := by omega
      have hqrat : (s : ℚ) - ((k + 2 : ℕ) : ℚ) = 2 * (q : ℚ) + 1 := by
        have hle : k + 2 ≤ s := by omega
        have hnat : ((s - (k + 2) : ℕ) : ℤ) = ((2 * q + 1 : ℕ) : ℤ) := by rw [hq']
        zify [hle] at hnat
        exact_mod_cast hnat
      have hsub' : (s : ℚ) - (((k + 2 : ℕ) : ℚ) + 1) = 2 * (q : ℚ) := by linarith
      rw [hq1, hsub', show (2 : ℚ) ^ (k + 2) = 2 * (2 : ℚ) ^ (k + 1) by rw [pow_succ']]
      ring
    · rw [show k + 1 + 2 = (k + 2) + 1 by rfl, caterpillarOddPoly_succ (by omega)]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [show k + 2 + 1 = k + 3 by rfl, hsum s hs]
      obtain ⟨q, hq⟩ := hodd
      have hq' : s - (k + 2) = 2 * q + 2 := by omega
      have hq1 : (s - (k + 2)) / 2 = q + 1 := by omega
      have hsub : (s : ℚ) - ((k + 2 : ℕ) : ℚ) = 2 * (q : ℚ) + 2 := by
        have hle : k + 2 ≤ s := by omega
        have hnat : ((s - (k + 2) : ℕ) : ℤ) = ((2 * q + 2 : ℕ) : ℤ) := by rw [hq']
        zify [hle] at hnat
        exact_mod_cast hnat
      rw [hq1, hsub, show (2 : ℚ) ^ (k + 2) = 2 * (2 : ℚ) ^ (k + 1) by rw [pow_succ']]
      push_cast
      ring

/-- `Proposition 12` (, eq. ): for all `2 ≤ n ≤ s`,
$g_{s,n} = \lfloor f_{s,n}^e \rfloor$. -/
theorem gLeaf_eq_floor_caterpillarEvenPoly {s n : ℕ} (hn : 2 ≤ n) (hns : n ≤ s) :
    (gLeaf s n : ℝ) =
      (Int.floor (((caterpillarEvenPoly n).eval (s : ℚ) : ℚ) : ℝ) : ℝ) := by
  obtain ⟨hE, hO⟩ := caterpillarPolys_spec n hn
  have hfloor : Int.floor (((caterpillarEvenPoly n).eval (s : ℚ) : ℚ) : ℝ) = (gLeaf s n : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    by_cases hev : Even (s - n)
    · have hq := hE s hns hev
      have hr : (((caterpillarEvenPoly n).eval (s : ℚ) : ℚ) : ℝ) = (gLeaf s n : ℝ) := by
        exact_mod_cast hq
      rw [hr]
      refine ⟨le_rfl, by linarith⟩
    · have hodd := Nat.not_even_iff_odd.mp hev
      have hq := hO s hns hodd
      have hdiff := congrArg (Polynomial.eval (s : ℚ)) (caterpillarEvenPoly_sub_oddPoly hn)
      simp only [Polynomial.eval_sub, Polynomial.eval_C] at hdiff
      have heq : (caterpillarEvenPoly n).eval (s : ℚ) =
          (gLeaf s n : ℚ) + (1 : ℚ) / (2 : ℚ) ^ (n - 1) := by
        linear_combination hdiff + hq
      have hr : (((caterpillarEvenPoly n).eval (s : ℚ) : ℚ) : ℝ) =
          (gLeaf s n : ℝ) + (1 / 2 ^ (n - 1) : ℝ) := by
        calc (((caterpillarEvenPoly n).eval (s : ℚ) : ℚ) : ℝ)
            = (((gLeaf s n : ℚ) + (1 : ℚ) / (2 : ℚ) ^ (n - 1) : ℚ) : ℝ) := by rw [heq]
          _ = (gLeaf s n : ℝ) + (1 / 2 ^ (n - 1) : ℝ) := by push_cast; rfl
      rw [hr]
      have hpos : (0 : ℝ) < 1 / 2 ^ (n - 1) := by positivity
      have hlt : (1 / 2 ^ (n - 1) : ℝ) < 1 := by
        have hp : (1 : ℝ) < 2 ^ (n - 1) := by
          have : 2 ≤ 2 ^ (n - 1) := Nat.le_self_pow (by omega) 2
          exact_mod_cast (by omega : 1 < 2 ^ (n - 1))
        exact div_lt_one (by positivity) |>.mpr hp
      refine ⟨by linarith, by linarith⟩
  rw [hfloor, Int.cast_natCast]

private lemma caterpillarEvenPoly_eq_of_rec {m : ℕ} (hm : 2 ≤ m) (Q : Polynomial ℚ)
    (hQdeg : Q.natDegree ≤ 8) (hmdeg : (caterpillarEvenPoly m).natDegree ≤ 8)
    (heval : (Q + Polynomial.C (1 / 2 ^ m) * (Polynomial.X - Polynomial.C (m + 1 : ℚ))).eval
        (m : ℚ) = 0)
    (hdiffEvals : ∀ k ∈ Finset.range 9,
      ((Q + Polynomial.C (1 / 2 ^ m) * (Polynomial.X - Polynomial.C (m + 1 : ℚ))).comp
          (Polynomial.X + 1) -
        (Q + Polynomial.C (1 / 2 ^ m) * (Polynomial.X - Polynomial.C (m + 1 : ℚ))) -
          caterpillarEvenPoly m).eval (k : ℚ) = 0) :
    caterpillarEvenPoly (m + 1) = Q := by
  set R : Polynomial ℚ := Q + Polynomial.C (1 / 2 ^ m) * (Polynomial.X - Polynomial.C (m + 1 : ℚ))
  have hlin : (Polynomial.C (1 / 2 ^ m : ℚ) * (Polynomial.X - Polynomial.C (m + 1 : ℚ))).natDegree ≤
      8 := by
    compute_degree!
  have hRdeg : R.natDegree ≤ 8 := (Polynomial.natDegree_add_le _ _).trans (max_le hQdeg hlin)
  have hX1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree ≤ 1 := by compute_degree!
  have hcompDeg : (R.comp (Polynomial.X + 1)).natDegree ≤ 8 := by
    calc (R.comp (Polynomial.X + 1)).natDegree
        ≤ R.natDegree * (Polynomial.X + 1).natDegree := Polynomial.natDegree_comp_le
      _ ≤ 8 * 1 := Nat.mul_le_mul hRdeg hX1
      _ = 8 := mul_one 8
  have hsubDeg : (R.comp (Polynomial.X + 1) - R - caterpillarEvenPoly m).natDegree ≤ 8 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hmdeg)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hcompDeg hRdeg)
  let S : Finset ℚ := (Finset.range 9).image fun k : ℕ ↦ (k : ℚ)
  have hcard : (R.comp (Polynomial.X + 1) - R - caterpillarEvenPoly m).natDegree < S.card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  have hdiff0 : R.comp (Polynomial.X + 1) - R - caterpillarEvenPoly m = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S (fun x hx ↦ ?_) hcard
    rw [Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact hdiffEvals k hk
  have hdiff : R.comp (Polynomial.X + 1) - R = caterpillarEvenPoly m := sub_eq_zero.mp hdiff0
  rw [caterpillarEvenPoly_succ hm, polySumFrom_eq_of_comp_sub hdiff heval]
  ring

theorem caterpillarEvenPoly_three :
    caterpillarEvenPoly 3 = Polynomial.C (1 / 4) * (Polynomial.X - 1) ^ 2 := by
  refine caterpillarEvenPoly_eq_of_rec (m := 2) (by decide) _
    (by compute_degree!) (by rw [caterpillarEvenPoly]; compute_degree!)
    (by simp; norm_num) (fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  simp only [caterpillarEvenPoly, one_div, Nat.cast_ofNat, map_add, map_one, add_comp, mul_comp,
    C_comp, X_comp, sub_comp, one_comp, add_sub_add_right_eq_sub, eval_sub, eval_add,
    eval_mul, eval_C, eval_X, eval_one]
  interval_cases k <;> norm_num

theorem caterpillarEvenPoly_four :
    caterpillarEvenPoly 4 =
      Polynomial.C (1 / 24) * Polynomial.X * (Polynomial.X - 2) * (2 * Polynomial.X - 5) := by
  refine caterpillarEvenPoly_eq_of_rec (m := 3) (by decide) _
    (by compute_degree!) (by rw [caterpillarEvenPoly_three]; compute_degree!)
    (by simp; norm_num) (fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  simp only [caterpillarEvenPoly_three, one_div, Nat.cast_ofNat, map_add, map_one, add_comp,
    mul_comp, C_comp, sub_comp, X_comp, one_comp, ofNat_comp,
    add_sub_add_right_eq_sub, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_ofNat,
    eval_pow]
  interval_cases k <;> norm_num

theorem caterpillarEvenPoly_five :
    caterpillarEvenPoly 5 =
      Polynomial.C (1 / 48) * (Polynomial.X - 1) * (Polynomial.X - 3) *
        (Polynomial.X ^ 2 - 4 * Polynomial.X + 1) := by
  refine caterpillarEvenPoly_eq_of_rec (m := 4) (by decide) _
    (by compute_degree!) (by rw [caterpillarEvenPoly_four]; compute_degree!)
    (by simp; norm_num) (fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  simp only [caterpillarEvenPoly_four, one_div, Nat.cast_ofNat, map_add, map_one, add_comp,
    mul_comp, C_comp, X_comp, sub_comp, ofNat_comp, pow_comp, one_comp, add_sub_add_right_eq_sub,
    eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_ofNat, eval_pow]
  interval_cases k <;> norm_num

theorem caterpillarEvenPoly_six :
    caterpillarEvenPoly 6 =
      Polynomial.C (1 / 480) * Polynomial.X * (Polynomial.X - 2) * (Polynomial.X - 4) *
        (2 * Polynomial.X ^ 2 - 13 * Polynomial.X + 16) := by
  refine caterpillarEvenPoly_eq_of_rec (m := 5) (by decide) _
    (by compute_degree!) (by rw [caterpillarEvenPoly_five]; compute_degree!)
    (by simp; norm_num) (fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  simp only [caterpillarEvenPoly_five, one_div, Nat.cast_ofNat, map_add, map_one, add_comp,
    mul_comp, C_comp, sub_comp, X_comp, one_comp, pow_comp, ofNat_comp,
    add_sub_add_right_eq_sub, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one,
    eval_ofNat]
  interval_cases k <;> norm_num

theorem caterpillarEvenPoly_seven :
    caterpillarEvenPoly 7 =
      Polynomial.C (1 / 2880) * (Polynomial.X - 1) * (Polynomial.X - 3) ^ 2 *
        (Polynomial.X - 5) * (2 * Polynomial.X ^ 2 - 12 * Polynomial.X + 1) := by
  refine caterpillarEvenPoly_eq_of_rec (m := 6) (by decide) _
    (by compute_degree!) (by rw [caterpillarEvenPoly_six]; compute_degree!)
    (by simp; norm_num) (fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  simp only [caterpillarEvenPoly_six, one_div, Nat.cast_ofNat, map_add, map_one, add_comp,
    mul_comp, C_comp, X_comp, sub_comp, ofNat_comp, pow_comp, one_comp, add_sub_add_right_eq_sub,
    eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_ofNat, eval_pow]
  interval_cases k <;> norm_num

theorem caterpillarEvenPoly_eight :
    caterpillarEvenPoly 8 =
      Polynomial.C (1 / 40320) * Polynomial.X * (Polynomial.X - 2) * (Polynomial.X - 4) *
        (Polynomial.X - 6) *
        (4 * Polynomial.X ^ 3 - 50 * Polynomial.X ^ 2 + 176 * Polynomial.X - 151) := by
  refine caterpillarEvenPoly_eq_of_rec (m := 7) (by decide) _
    (by compute_degree!) (by rw [caterpillarEvenPoly_seven]; compute_degree!)
    (by simp; norm_num) (fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  simp only [caterpillarEvenPoly_seven, one_div, Nat.cast_ofNat, map_add, map_one, add_comp,
    mul_comp, C_comp, sub_comp, X_comp, one_comp, ofNat_comp, pow_comp,
    add_sub_add_right_eq_sub, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_ofNat,
    eval_pow]
  interval_cases k <;> norm_num

theorem caterpillarEvenPoly_nine :
    caterpillarEvenPoly 9 =
      Polynomial.C (1 / 80640) * (Polynomial.X - 1) * (Polynomial.X - 3) *
        (Polynomial.X - 5) * (Polynomial.X - 7) *
        (Polynomial.X ^ 4 - 16 * Polynomial.X ^ 3 + 78 * Polynomial.X ^ 2 -
          112 * Polynomial.X + 3) := by
  refine caterpillarEvenPoly_eq_of_rec (m := 8) (by decide) _
    (by compute_degree!) (by rw [caterpillarEvenPoly_eight]; compute_degree!)
    (by simp; norm_num) (fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  simp only [caterpillarEvenPoly_eight, one_div, Nat.cast_ofNat, map_add, map_one, add_comp,
    mul_comp, C_comp, X_comp, sub_comp, ofNat_comp, pow_comp, one_comp, add_sub_add_right_eq_sub,
    eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_ofNat, eval_pow]
  interval_cases k <;> norm_num

/-- Equation (35) (§5.1): $g_{s,3} = \lfloor (s - 1)^2 / 4 \rfloor$ for `s ≥ 3`. -/
theorem gLeaf_three_right {s : ℕ} (hs : 3 ≤ s) :
    (gLeaf s 3 : ℝ) = (Int.floor (((s : ℝ) - 1) ^ 2 / 4) : ℝ) := by
  rw [gLeaf_eq_floor_caterpillarEvenPoly (by decide) hs, caterpillarEvenPoly_three]
  congr 2
  simp
  ring

/-- Equation  (§5.1):
$g_{s,4} = \lfloor s(s - 2)(2s - 5) / 24 \rfloor$ for `s ≥ 4`. -/
theorem gLeaf_four_right {s : ℕ} (hs : 4 ≤ s) :
    (gLeaf s 4 : ℝ) = (Int.floor ((s : ℝ) * ((s : ℝ) - 2) * (2 * (s : ℝ) - 5) / 24) : ℝ) := by
  rw [gLeaf_eq_floor_caterpillarEvenPoly (by decide) hs, caterpillarEvenPoly_four]
  congr 2
  simp
  ring

/-- Equation (37) (§5.1):
$g_{s,5} = \lfloor (s - 1)(s - 3)(s^2 - 4s + 1) / 48 \rfloor$ for `s ≥ 5`. -/
theorem gLeaf_five_right {s : ℕ} (hs : 5 ≤ s) :
    (gLeaf s 5 : ℝ) =
      (Int.floor (((s : ℝ) - 1) * ((s : ℝ) - 3) * ((s : ℝ) ^ 2 - 4 * (s : ℝ) + 1) / 48) : ℝ) := by
  rw [gLeaf_eq_floor_caterpillarEvenPoly (by decide) hs, caterpillarEvenPoly_five]
  congr 2
  simp
  ring

/-- Equation (38) (§5.1): $g_{s,6} = \lfloor s(s - 2)(s - 4)(2s^2 - 13s + 16) / 480 \rfloor$ for
`s ≥ 6`. -/
theorem gLeaf_six_right {s : ℕ} (hs : 6 ≤ s) :
    (gLeaf s 6 : ℝ) =
      (Int.floor ((s : ℝ) * ((s : ℝ) - 2) * ((s : ℝ) - 4) *
        (2 * (s : ℝ) ^ 2 - 13 * (s : ℝ) + 16) / 480) : ℝ) := by
  rw [gLeaf_eq_floor_caterpillarEvenPoly (by decide) hs, caterpillarEvenPoly_six]
  congr 2
  simp
  ring

/-- Equation (39) (§5.1):
$g_{s,7} = \lfloor (s - 1)(s - 3)^2 (s - 5)(2s^2 - 12s + 1) / 2880 \rfloor$ for `s ≥ 7`. -/
theorem gLeaf_seven_right {s : ℕ} (hs : 7 ≤ s) :
    (gLeaf s 7 : ℝ) =
      (Int.floor (((s : ℝ) - 1) * ((s : ℝ) - 3) ^ 2 * ((s : ℝ) - 5) *
        (2 * (s : ℝ) ^ 2 - 12 * (s : ℝ) + 1) / 2880) : ℝ) := by
  rw [gLeaf_eq_floor_caterpillarEvenPoly (by decide) hs, caterpillarEvenPoly_seven]
  congr 2
  simp
  ring

/-- Equation (40) (§5.1):
$g_{s,8} = \lfloor s(s - 2)(s - 4)(s - 6)(4s^3 - 50s^2 + 176s - 151) / 40320 \rfloor$ for `s ≥ 8`.
-/
theorem gLeaf_eight_right {s : ℕ} (hs : 8 ≤ s) :
    (gLeaf s 8 : ℝ) =
      (Int.floor ((s : ℝ) * ((s : ℝ) - 2) * ((s : ℝ) - 4) * ((s : ℝ) - 6) *
        (4 * (s : ℝ) ^ 3 - 50 * (s : ℝ) ^ 2 + 176 * (s : ℝ) - 151) / 40320) : ℝ) := by
  rw [gLeaf_eq_floor_caterpillarEvenPoly (by decide) hs, caterpillarEvenPoly_eight]
  congr 2
  simp
  ring

/-- Equation (41) (§5.1):
$g_{s,9} = \lfloor (s - 1)(s - 3)(s - 5)(s - 7)(s^4 - 16s^3 + 78s^2 - 112s + 3) / 80640 \rfloor$
for `s ≥ 9`. -/
theorem gLeaf_nine_right {s : ℕ} (hs : 9 ≤ s) :
    (gLeaf s 9 : ℝ) =
      (Int.floor (((s : ℝ) - 1) * ((s : ℝ) - 3) * ((s : ℝ) - 5) * ((s : ℝ) - 7) *
        ((s : ℝ) ^ 4 - 16 * (s : ℝ) ^ 3 + 78 * (s : ℝ) ^ 2 - 112 * (s : ℝ) + 3) /
        80640) : ℝ) := by
  rw [gLeaf_eq_floor_caterpillarEvenPoly (by decide) hs, caterpillarEvenPoly_nine]
  congr 2
  simp
  ring

private def gLeafRowStep (prev : List (List ℕ)) (s N : ℕ) : List ℕ :=
  (List.range (N + 1)).map fun n ↦
    if n < 2 then 0
    else if s < n then 0
    else if n = 2 then s / 2
    else ∑ i ∈ Finset.Icc (n - 1) (s - 1), (prev.getD i []).getD (n - 1) 0

private def gLeafTableAux (N : ℕ) : ℕ → List (List ℕ)
  | 0 => [List.replicate (N + 1) 0]
  | s + 1 =>
    let prev := gLeafTableAux N s
    prev ++ [gLeafRowStep prev (s + 1) N]

private lemma gLeafTableAux_spec (N M : ℕ) :
    (gLeafTableAux N M).length = M + 1 ∧
      ∀ s ≤ M, ∀ n ≤ N, ((gLeafTableAux N M).getD s []).getD n 0 = gLeaf s n := by
  induction M using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      refine ⟨rfl, fun s hs n hn ↦ ?_⟩
      obtain rfl : s = 0 := by omega
      have hn' : n < N + 1 := by omega
      simp only [gLeafTableAux, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        Option.getD_some, List.getElem?_replicate, hn', ↓reduceIte]
      symm
      by_cases hn2 : n < 2
      · exact gLeaf_of_lt_two hn2
      · exact gLeaf_of_lt (by omega)
    | k + 1 =>
      obtain ⟨hlen, hget⟩ := ih k (by omega)
      dsimp only [gLeafTableAux]
      set prev := gLeafTableAux N k
      refine ⟨by simp [hlen, gLeafRowStep], fun s hs n hn ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hs with hlt | rfl
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : s < prev.length)]
        exact hget s (by omega) n hn
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : prev.length ≤ k + 1), hlen, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        dsimp only [gLeafRowStep]
        rw [List.getElem?_map, List.getElem?_range (by omega : n < N + 1)]
        simp only [Option.map_some, Option.getD_some]
        split_ifs with h2 hlt' heq2
        · exact (gLeaf_of_lt_two h2).symm
        · exact (gLeaf_of_lt hlt').symm
        · subst heq2; exact (gLeaf_two_right_nat (by omega)).symm
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          rw [show m + 1 - 1 = m by omega, gLeaf_succ_rec (by omega) (by omega)]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          exact hget i (by omega) m (by omega)

private theorem gLeaf_eq_table_getD {M N s n : ℕ} (hs : s ≤ M) (hn : n ≤ N) :
    gLeaf s n = ((gLeafTableAux N M).getD s []).getD n 0 :=
  ((gLeafTableAux_spec N M).2 s hs n hn).symm

/-- Table 3: exact values of $g_{s,n}$ for $2 \le n \le s \le 13$
and row totals $g_s = \sum_{n=2}^s g_{s,n}$ (`2 ≤ s ≤ 13`). -/
theorem gLeaf_table_values :
    [gLeaf 2 2,
     gLeaf 3 3, gLeaf 3 2,
     gLeaf 4 4, gLeaf 4 3, gLeaf 4 2,
     gLeaf 5 5, gLeaf 5 4, gLeaf 5 3, gLeaf 5 2,
     gLeaf 6 6, gLeaf 6 5, gLeaf 6 4, gLeaf 6 3, gLeaf 6 2,
     gLeaf 7 7, gLeaf 7 6, gLeaf 7 5, gLeaf 7 4, gLeaf 7 3, gLeaf 7 2,
     gLeaf 8 8, gLeaf 8 7, gLeaf 8 6, gLeaf 8 5, gLeaf 8 4, gLeaf 8 3, gLeaf 8 2,
     gLeaf 9 9, gLeaf 9 8, gLeaf 9 7, gLeaf 9 6, gLeaf 9 5, gLeaf 9 4, gLeaf 9 3, gLeaf 9 2] =
      [1,
       1, 1,
       1, 2, 2,
       1, 3, 4, 2,
       1, 4, 7, 6, 3,
       1, 5, 11, 13, 9, 3,
       1, 6, 16, 24, 22, 12, 4,
       1, 7, 22, 40, 46, 34, 16, 4] ∧
    [gLeaf 10 10, gLeaf 10 9, gLeaf 10 8, gLeaf 10 7, gLeaf 10 6, gLeaf 10 5, gLeaf 10 4,
       gLeaf 10 3, gLeaf 10 2,
     gLeaf 11 11, gLeaf 11 10, gLeaf 11 9, gLeaf 11 8, gLeaf 11 7, gLeaf 11 6, gLeaf 11 5,
       gLeaf 11 4, gLeaf 11 3, gLeaf 11 2,
     gLeaf 12 12, gLeaf 12 11, gLeaf 12 10, gLeaf 12 9, gLeaf 12 8, gLeaf 12 7, gLeaf 12 6,
       gLeaf 12 5, gLeaf 12 4, gLeaf 12 3, gLeaf 12 2,
     gLeaf 13 13, gLeaf 13 12, gLeaf 13 11, gLeaf 13 10, gLeaf 13 9, gLeaf 13 8, gLeaf 13 7,
       gLeaf 13 6, gLeaf 13 5, gLeaf 13 4, gLeaf 13 3, gLeaf 13 2] =
      [1, 8, 29, 62, 86, 80, 50, 20, 5,
       1, 9, 37, 91, 148, 166, 130, 70, 25, 5,
       1, 10, 46, 128, 239, 314, 296, 200, 95, 30, 6,
       1, 11, 56, 174, 367, 553, 610, 496, 295, 125, 36, 6] ∧
    [g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9, g 10, g 11, g 12, g 13] =
      [1, 2, 5, 10, 21, 42, 85, 170, 341, 682, 1365, 2730] := by
  refine ⟨?_, ?_, ?_⟩
  · simp (discharger := decide) only [gLeaf_eq_table_getD (M := 13) (N := 13)]
    decide +kernel
  · simp (discharger := decide) only [gLeaf_eq_table_getD (M := 13) (N := 13)]
    decide +kernel
  · have h13 : ∀ k ≤ 13,
        g k = ∑ n ∈ Finset.Icc 2 k, ((gLeafTableAux 13 13).getD k []).getD n 0 := by
      intro k hk
      rw [g_eq_sum_gLeaf]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      exact gLeaf_eq_table_getD hk (by omega)
    rw [h13 2 (by decide), h13 3 (by decide), h13 4 (by decide), h13 5 (by decide),
      h13 6 (by decide), h13 7 (by decide), h13 8 (by decide), h13 9 (by decide),
      h13 10 (by decide), h13 11 (by decide), h13 12 (by decide), h13 13 (by decide)]
    decide +kernel

/-! ### 2. Generating Functions $G_n(z), G(z), G(z) + \frac{1}{1-z}$ (`Proposition 14`, OEIS A000975
& A005578) -/

/-- Ordinary generating function $G_n(z) = \sum_{s=n}^\infty g_{s,n} z^s$ for caterpillar perfect
phylogenies with `n` leaves (`Proposition 14`, ). -/
noncomputable def GLeafSeries (n : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun s ↦ (gLeaf s n : ℝ)

@[simp]
theorem coeff_GLeafSeries (n s : ℕ) :
    PowerSeries.coeff s (GLeafSeries n) = (gLeaf s n : ℝ) := by
  simp [GLeafSeries]

theorem GLeafSeries_two_eq_BLeafSeries_two : GLeafSeries 2 = BLeafSeries 2 := by
  ext s
  simp [gLeaf_two_eq_bLeaf_two]

theorem GLeafSeries_succ_eq {n : ℕ} (hn : 2 ≤ n) :
    GLeafSeries (n + 1) = GLeafSeries n * BLeafSeries 1 := by
  ext s
  rw [coeff_GLeafSeries, PowerSeries.coeff_mul]
  by_cases hns : n + 1 ≤ s
  · rw [gLeaf_succ_rec hn hns, Nat.cast_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ PowerSeries.coeff x (GLeafSeries n) * PowerSeries.coeff y (BLeafSeries 1)) s]
    have hsub : Finset.Icc n (s - 1) ⊆ Finset.range (s + 1) := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [coeff_GLeafSeries, coeff_BLeafSeries, bLeaf_one_right (by omega), Nat.cast_one, mul_one]
    · intro i hiRange hi
      rw [Finset.mem_range] at hiRange
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
      rcases hi with hlt | hgt
      · rw [coeff_GLeafSeries, gLeaf_of_lt hlt, Nat.cast_zero, zero_mul]
      · obtain rfl : i = s := by omega
        rw [Nat.sub_self, coeff_BLeafSeries, bLeaf_zero_left, Nat.cast_zero, mul_zero]
  · rw [gLeaf_of_lt (by omega), Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun ⟨a1, a2⟩ ha ↦ ?_
    rw [Finset.mem_antidiagonal] at ha
    by_cases ha1 : a1 < n
    · rw [coeff_GLeafSeries, gLeaf_of_lt ha1, Nat.cast_zero, zero_mul]
    · obtain rfl : a2 = 0 := by omega
      rw [coeff_BLeafSeries, bLeaf_zero_left, Nat.cast_zero, mul_zero]

/-- `Proposition 14` (, eq. ), polynomial identity:
for every `n ≥ 2`, $(1 - z)^n (1 + z) G_n(z) = z^n$. -/
theorem GLeafSeries_mul {n : ℕ} (hn : 2 ≤ n) :
    (1 - PowerSeries.X) ^ n * (1 + PowerSeries.X) * GLeafSeries n = PowerSeries.X ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [GLeafSeries_two_eq_BLeafSeries_two, BLeafSeries_two]
  | succ k hk ih =>
    rw [GLeafSeries_succ_eq hk]
    calc (1 - PowerSeries.X) ^ (k + 1) * (1 + PowerSeries.X) * (GLeafSeries k * BLeafSeries 1)
        = ((1 - PowerSeries.X) ^ k * (1 + PowerSeries.X) * GLeafSeries k) *
            ((1 - PowerSeries.X) * BLeafSeries 1) := by ring
      _ = PowerSeries.X ^ k * PowerSeries.X := by rw [ih, BLeafSeries_one]
      _ = PowerSeries.X ^ (k + 1) := by ring

/-- `Proposition 14` (, eq. ):
for every `n ≥ 2`, $G_n(z) = \frac{z^n}{(1 - z)^n (1 + z)}$. -/
theorem GLeafSeries_eq {n : ℕ} (hn : 2 ≤ n) :
    GLeafSeries n = PowerSeries.X ^ n * ((1 - PowerSeries.X) ^ n * (1 + PowerSeries.X))⁻¹ := by
  have hunit : PowerSeries.constantCoeff
      ((1 - PowerSeries.X) ^ n * (1 + PowerSeries.X) : PowerSeries ℝ) ≠ 0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hunit, mul_comm, GLeafSeries_mul hn]

theorem g_succ_eq_add_sum {s : ℕ} (hs : 1 ≤ s) :
    g (s + 1) = (s + 1) / 2 + ∑ i ∈ Finset.Icc 2 s, g i := by
  have hsplit : Finset.Icc 2 (s + 1) = insert 2 (Finset.Icc 3 (s + 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [g_eq_sum_gLeaf (s + 1), hsplit, Finset.sum_insert (by simp), gLeaf_two_right_nat (by omega)]
  have hrec : (∑ n ∈ Finset.Icc 3 (s + 1), gLeaf (s + 1) n) =
      ∑ m ∈ Finset.Icc 2 s, ∑ i ∈ Finset.Icc m s, gLeaf i m := by
    refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      omega
    · intro n₁ hn₁ n₂ hn₂ hEq
      rw [Finset.mem_Icc] at hn₁ hn₂
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      rw [Finset.mem_Icc] at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [show m + 1 - 1 = m by omega, gLeaf_succ_rec (by omega) (by omega),
        show s + 1 - 1 = s by omega]
  have hswap :
      (∑ m ∈ Finset.Icc 2 s, ∑ i ∈ Finset.Icc m s, gLeaf i m) =
        ∑ i ∈ Finset.Icc 2 s, ∑ m ∈ Finset.Icc 2 i, gLeaf i m := by
    have h1 : (∑ m ∈ Finset.Icc 2 s, ∑ i ∈ Finset.Icc m s, gLeaf i m) =
        ∑ m ∈ Finset.Icc 2 s, ∑ i ∈ Finset.Icc 2 s, if m ≤ i then gLeaf i m else 0 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
        fun _ _ ↦ rfl
    have h2 : (∑ i ∈ Finset.Icc 2 s, ∑ m ∈ Finset.Icc 2 i, gLeaf i m) =
        ∑ i ∈ Finset.Icc 2 s, ∑ m ∈ Finset.Icc 2 s, if m ≤ i then gLeaf i m else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
        fun _ _ ↦ rfl
    rw [h1, h2, Finset.sum_comm]
  rw [hrec, hswap]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ (g_eq_sum_gLeaf i).symm

/-- Linear recurrence for total caterpillar counts $g_s$ (`eq. `, OEIS A000975):
$g_{s+2} = 2 g_{s+1} + \mathbb{1}_{\{s \text{ even}\}}$ for all `s ≥ 1`. -/
theorem g_add_two_eq {s : ℕ} (hs : 1 ≤ s) :
    g (s + 2) = 2 * g (s + 1) + if Even s then 1 else 0 := by
  have h1 := g_succ_eq_add_sum hs
  have h2 := g_succ_eq_add_sum (by omega : 1 ≤ s + 1)
  have htop : Finset.Icc 2 (s + 1) = insert (s + 1) (Finset.Icc 2 s) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [show s + 1 + 1 = s + 2 by rfl, htop, Finset.sum_insert (by simp)] at h2
  have hdiv : (s + 2) / 2 = (s + 1) / 2 + if Even s then 1 else 0 := by
    by_cases hev : Even s
    · obtain ⟨k, rfl⟩ := hev
      have h1' : Even (k + k) := ⟨k, rfl⟩
      simp only [h1', ↓reduceIte]
      omega
    · have h1' : ¬ Even s := hev
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev
      simp only [h1', ↓reduceIte]
      omega
  omega

/-- Closed Lichtenberg formula for $g_s$ (`Table 3` / OEIS A000975 shifted: $a_s = g_{s+1} =
\lfloor 2^{s+1} / 3 \rfloor$): for all `s ≥ 2`, `3 * g s = 2 ^ s - if Even s then 1 else 2`. -/
theorem three_mul_g_eq {s : ℕ} (hs : 2 ≤ s) :
    3 * g s = 2 ^ s - if Even s then 1 else 2 := by
  induction s, hs using Nat.le_induction with
  | base =>
    have hg2 : g 2 = 1 := by simp [g_eq_sum_gLeaf, gLeaf_two_right_nat]
    rw [hg2]
    decide
  | succ k hk ih =>
    have hrec := g_add_two_eq (s := k - 1) (by omega)
    rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at hrec
    by_cases hev : Even k
    · obtain ⟨m, rfl⟩ := hev
      set p := 2 ^ (m + m)
      have hp : 1 ≤ p := Nat.one_le_two_pow
      have h1 : Even (m + m) := ⟨m, rfl⟩
      have h2 : ¬ Even (m + m + 1) := Nat.not_even_iff_odd.mpr ⟨m, by omega⟩
      have h3 : ¬ Even (m + m - 1) := Nat.not_even_iff_odd.mpr ⟨m - 1, by omega⟩
      simp only [h1, h2, h3, ↓reduceIte, add_zero, pow_succ'] at ih hrec ⊢
      omega
    · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hev
      set p := 2 ^ (2 * m + 1)
      have hp : 1 ≤ p := Nat.one_le_two_pow
      have h1 : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
      have h2 : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
      have h3 : Even (2 * m + 1 - 1) := ⟨m, by omega⟩
      simp only [h1, h2, h3, ↓reduceIte, pow_succ'] at ih hrec ⊢
      omega

theorem g_le_two_pow (s : ℕ) : g s ≤ 2 ^ s := by
  rcases lt_or_ge s 2 with hs | hs
  · interval_cases s
    · have : g 0 = 0 := by simp [g_eq_sum_gLeaf]
      omega
    · have : g 1 = 0 := by simp [g_eq_sum_gLeaf]
      omega
  · have hpow1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have h3 := three_mul_g_eq hs
    omega

/-- Ordinary generating function $G(z) = \sum_{s=2}^\infty g_s z^s$ for all caterpillar perfect
phylogenies (`eq. `). -/
noncomputable def GSeries : PowerSeries ℝ :=
  PowerSeries.mk fun s ↦ (g s : ℝ)

@[simp]
theorem coeff_GSeries (s : ℕ) : PowerSeries.coeff s GSeries = (g s : ℝ) := by
  simp [GSeries]

private lemma coeff_X_pow_mul_GSeries (k s : ℕ) :
    PowerSeries.coeff s (PowerSeries.X ^ k * GSeries) = (g (s - k) : ℝ) := by
  rcases lt_or_ge s k with hlt | hle
  · rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
    · rw [show s - k = 0 by omega]
      simp [g_eq_sum_gLeaf]
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega), zero_mul]
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + k := ⟨s - k, by omega⟩
    rw [PowerSeries.coeff_X_pow_mul, coeff_GSeries, add_tsub_cancel_right]

/-- Polynomial equation `(1 + z)(1 - z)(1 - 2z) G(z) = z^2` (`eq. `). -/
theorem GSeries_mul :
    (1 + PowerSeries.X) * (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * GSeries =
      PowerSeries.X ^ 2 := by
  have hpoly : (1 + PowerSeries.X : PowerSeries ℝ) * (1 - PowerSeries.X) *
      (1 - 2 * PowerSeries.X) =
      1 - PowerSeries.C (2 : ℝ) * PowerSeries.X ^ 1 - PowerSeries.X ^ 2 +
        PowerSeries.C (2 : ℝ) * PowerSeries.X ^ 3 := by
    simp only [map_ofNat, pow_one]
    ring
  have hg0 : g 0 = 0 := by simp [g_eq_sum_gLeaf]
  have hg1 : g 1 = 0 := by simp [g_eq_sum_gLeaf]
  have hg2 : g 2 = 1 := by simp [g_eq_sum_gLeaf, gLeaf_two_right_nat]
  have hg3 : g 3 = 2 := by
    have h3 := three_mul_g_eq (by decide : 2 ≤ 3)
    have hne : ¬ Even 3 := Nat.not_even_iff_odd.mpr ⟨1, rfl⟩
    simp only [hne, ↓reduceIte] at h3
    omega
  have hg4 : g 4 = 5 := by
    have h4 := three_mul_g_eq (by decide : 2 ≤ 4)
    have hev : Even 4 := ⟨2, rfl⟩
    simp only [hev, ↓reduceIte] at h4
    omega
  have hg5 : g 5 = 10 := by
    have h5 := three_mul_g_eq (by decide : 2 ≤ 5)
    have hne : ¬ Even 5 := Nat.not_even_iff_odd.mpr ⟨2, rfl⟩
    simp only [hne, ↓reduceIte] at h5
    omega
  ext s
  rw [hpoly, add_mul, sub_mul, sub_mul, one_mul, map_add, map_sub, map_sub,
    mul_assoc (PowerSeries.C (2 : ℝ)) (PowerSeries.X ^ 1) GSeries,
    mul_assoc (PowerSeries.C (2 : ℝ)) (PowerSeries.X ^ 3) GSeries,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_GSeries,
    coeff_X_pow_mul_GSeries 1 s, coeff_X_pow_mul_GSeries 2 s, coeff_X_pow_mul_GSeries 3 s,
    PowerSeries.coeff_X_pow]
  rcases s with _ | _ | _ | _ | _ | _ | k
  · simp [hg0]
  · simp [hg0, hg1]
  · simp [hg0, hg1, hg2]
  · simp [hg0, hg1, hg2, hg3]
  · simp [hg1, hg2, hg3, hg4]; norm_num
  · simp [hg2, hg3, hg4, hg5]; norm_num
  · set m := k + 2
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega]
    have h1 := g_add_two_eq (s := m + 2) (by omega)
    have h2 := g_add_two_eq (s := m) (by omega)
    have hev2 : Even (m + 2) ↔ Even m :=
      ⟨fun ⟨q, hq⟩ ↦ ⟨q - 1, by omega⟩, fun ⟨q, hq⟩ ↦ ⟨q + 1, by omega⟩⟩
    rw [show m + 2 + 2 = m + 4 by omega, show m + 2 + 1 = m + 3 by omega] at h1
    simp only [hev2] at h1
    have hnat : g (m + 4) + 2 * g (m + 1) = 2 * g (m + 3) + g (m + 2) := by omega
    have hq : (g (m + 4) : ℝ) + 2 * (g (m + 1) : ℝ) =
        2 * (g (m + 3) : ℝ) + (g (m + 2) : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- Equation :
$G(z) = \frac{z^2}{(1 + z)(1 - z)(1 - 2z)}$. -/
theorem GSeries_eq :
    GSeries =
      PowerSeries.X ^ 2 *
        ((1 + PowerSeries.X) * (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X))⁻¹ := by
  have hunit : PowerSeries.constantCoeff
      ((1 + PowerSeries.X) * (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) : PowerSeries ℝ) ≠
      0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hunit, mul_comm, GSeries_mul]

/-- Analytic series identity for $G(z) = \sum_{n=2}^\infty G_n(z)$ on the open disc `‖z‖ < 1 / 2`
(eq. ):
$$\sum_{n=2}^\infty \frac{z^n}{(1 - z)^n (1 + z)} = \frac{z^2}{(1 + z)(1 - z)(1 - 2z)}.$$ -/
theorem GSeries_hasSum_GLeafSeries {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ if 2 ≤ n then z ^ n / ((1 - z) ^ n * (1 + z)) else 0)
      (z ^ 2 / ((1 + z) * (1 - z) * (1 - 2 * z))) := by
  have h1z_norm : 1 / 2 < ‖1 - z‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at hrev
    linarith
  have h1z_ne : 1 - z ≠ 0 := norm_pos_iff.mp (by linarith)
  have h1pz_ne : 1 + z ≠ 0 := by
    have hrev := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at hrev
    exact norm_pos_iff.mp (by linarith)
  have h12z_ne : 1 - 2 * z ≠ 0 := by
    have hrev := norm_sub_norm_le (1 : ℂ) (2 * z)
    rw [norm_one, norm_mul, Complex.norm_ofNat] at hrev
    exact norm_pos_iff.mp (by linarith)
  have hu_norm : ‖z / (1 - z)‖ < 1 := by
    rw [norm_div, div_lt_one (by linarith)]
    linarith
  have hgeom := hasSum_geometric_of_norm_lt_one hu_norm
  have hshift :
      HasSum (fun k : ℕ ↦ (z / (1 - z)) ^ (k + 2))
        ((1 - z / (1 - z))⁻¹ - ∑ i ∈ Finset.range 2, (z / (1 - z)) ^ i) :=
    (hasSum_nat_add_iff' 2).mpr hgeom
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one] at hshift
  have hmul := hshift.mul_right (1 + z)⁻¹
  have htarget :
      ((1 - z / (1 - z))⁻¹ - (1 + z / (1 - z))) * (1 + z)⁻¹ =
        z ^ 2 / ((1 + z) * (1 - z) * (1 - 2 * z)) := by
    have h1u : 1 - z / (1 - z) = (1 - 2 * z) / (1 - z) := by
      field_simp
      ring
    rw [h1u]
    field_simp
    ring
  rw [htarget] at hmul
  refine (hasSum_nat_add_iff' 2).mp ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    show ¬ (2 ≤ 0) by decide, show ¬ (2 ≤ 1) by decide, ↓reduceIte, add_zero, sub_zero]
  refine hmul.congr_fun fun k ↦ ?_
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ k + 2) h), div_pow]
  field_simp

/-- Augmented caterpillar sequence $g'_s = g_s + 1$ (`s ≥ 0`, OEIS A005578, §5.1). -/
def gPrime (s : ℕ) : ℕ := g s + 1

/-- Generating function $G'(z) = G(z) + \frac{1}{1 - z}$ for $g'_s$ (OEIS A005578, §5.1). -/
noncomputable def GPrimeSeries : PowerSeries ℝ :=
  PowerSeries.mk fun s ↦ (gPrime s : ℝ)

theorem GPrimeSeries_eq_GSeries_add :
    GPrimeSeries = GSeries + (1 - PowerSeries.X)⁻¹ := by
  have hinv : (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ = PowerSeries.mk fun _ ↦ (1 : ℝ) := by
    have hunit : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℝ) ≠ 0 := by simp
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one hunit, mul_comm]
    ext s
    cases s with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ k =>
      rw [sub_mul, one_mul, map_sub,
        show PowerSeries.X * PowerSeries.mk (fun _ ↦ (1 : ℝ)) =
          PowerSeries.X ^ 1 * PowerSeries.mk (fun _ ↦ (1 : ℝ)) by rw [pow_one],
        PowerSeries.coeff_X_pow_mul]
      simp
  ext s
  simp [GPrimeSeries, gPrime, hinv]

/-- Rational generating function identity for $G(z) + \frac{1}{1 - z}$ (OEIS A005578, §5.1):
$$(1 + z)(1 - z)(1 - 2z)\left(G(z) + \frac{1}{1 - z}\right) = 1 - z - z^2.$$ -/
theorem GPrimeSeries_mul :
    (1 + PowerSeries.X) * (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * GPrimeSeries =
      1 - PowerSeries.X - PowerSeries.X ^ 2 := by
  have hunit : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℝ) ≠ 0 := by simp
  have h1 : (1 - PowerSeries.X : PowerSeries ℝ) * (1 - PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hunit
  calc (1 + PowerSeries.X) * (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * GPrimeSeries
      = (1 + PowerSeries.X) * (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * GSeries +
          (1 + PowerSeries.X) * (1 - 2 * PowerSeries.X) *
            ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) := by
          rw [GPrimeSeries_eq_GSeries_add]
          ring
    _ = PowerSeries.X ^ 2 + (1 + PowerSeries.X) * (1 - 2 * PowerSeries.X) * 1 := by
          rw [GSeries_mul, h1]
    _ = 1 - PowerSeries.X - PowerSeries.X ^ 2 := by
          ring

/-! ### 3. Four-Leaf Symmetric Unlabeled Shape and Partition of $b_{s,4}$ (eqs. (46)–(48)) -/

/-- The symmetric 4-leaf unlabeled binary tree shape (two 2-leaf cherries joined at the root). -/
def symFourShape : UnlabeledTree :=
  unlabeledBranch (caterpillarShape 2) (caterpillarShape 2)

@[simp]
theorem numLeaves_symFourShape : symFourShape.numLeaves = 4 := by
  simp [symFourShape]

theorem caterpillarShape_four_ne_symFourShape : caterpillarShape 4 ≠ symFourShape := by
  intro h
  rw [show (4 : ℕ) = 1 + 3 by rfl, caterpillarShape_add_three] at h
  dsimp only [symFourShape] at h
  rw [unlabeledBranch_eq_iff] at h
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact unlabeledLeaf_ne_unlabeledBranch unlabeledLeaf unlabeledLeaf
      (h2.trans caterpillarShape_two)
  · exact unlabeledLeaf_ne_unlabeledBranch unlabeledLeaf unlabeledLeaf
      (h2.trans caterpillarShape_two)

/-- Every 3-leaf unlabeled binary tree is `caterpillarShape 3`. -/
theorem eq_caterpillarShape_three {T : UnlabeledTree} (hT : T.numLeaves = 3) :
    T = caterpillarShape 3 := by
  obtain ⟨S₁, S₂, hS⟩ := exists_unlabeledBranch_of_two_le (T := T) (by omega)
  rw [hS, UnlabeledTree.numLeaves_unlabeledBranch] at hT
  have hs1 := S₁.numLeaves_pos
  have hs2 := S₂.numLeaves_pos
  have hcases : (S₁.numLeaves = 1 ∧ S₂.numLeaves = 2) ∨
      (S₁.numLeaves = 2 ∧ S₂.numLeaves = 1) := by
    omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hS, UnlabeledTree.numLeaves_eq_one_iff.mp h1, eq_caterpillarShape_two h2,
      unlabeledBranch_comm, show (3 : ℕ) = 0 + 3 by rfl, caterpillarShape_add_three]
  · rw [hS, UnlabeledTree.numLeaves_eq_one_iff.mp h2, eq_caterpillarShape_two h1,
      show (3 : ℕ) = 0 + 3 by rfl, caterpillarShape_add_three]

/-- Every 4-leaf unlabeled binary tree is either `caterpillarShape 4` or `symFourShape` (§5.2). -/
theorem eq_caterpillarShape_four_or_symFourShape {T : UnlabeledTree} (hT : T.numLeaves = 4) :
    T = caterpillarShape 4 ∨ T = symFourShape := by
  have hcat4 : caterpillarShape 4 =
      unlabeledBranch (unlabeledBranch (caterpillarShape 2) unlabeledLeaf) unlabeledLeaf := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, caterpillarShape_add_three]
    have hcat3 : caterpillarShape 3 = unlabeledBranch (caterpillarShape 2) unlabeledLeaf := by
      rw [show (3 : ℕ) = 0 + 3 by rfl, caterpillarShape_add_three]
    exact congrArg (unlabeledBranch · unlabeledLeaf) hcat3
  obtain ⟨T₁, T₂, hTbr⟩ := exists_unlabeledBranch_of_two_le (T := T) (by omega)
  subst hTbr
  simp only [UnlabeledTree.numLeaves_unlabeledBranch] at hT
  have h1 := T₁.numLeaves_pos
  have h2 := T₂.numLeaves_pos
  have hcases : (T₁.numLeaves = 1 ∧ T₂.numLeaves = 3) ∨
      (T₁.numLeaves = 2 ∧ T₂.numLeaves = 2) ∨
      (T₁.numLeaves = 3 ∧ T₂.numLeaves = 1) := by
    omega
  rcases hcases with ⟨hL1, hL2⟩ | ⟨hL1, hL2⟩ | ⟨hL1, hL2⟩
  · left
    rw [UnlabeledTree.numLeaves_eq_one_iff.mp hL1, eq_caterpillarShape_three hL2,
      unlabeledBranch_comm, hcat4]
    have hcat3 : caterpillarShape 3 = unlabeledBranch (caterpillarShape 2) unlabeledLeaf := by
      rw [show (3 : ℕ) = 0 + 3 by rfl, caterpillarShape_add_three]
    rw [hcat3]
  · right
    rw [eq_caterpillarShape_two hL1, eq_caterpillarShape_two hL2, symFourShape]
  · left
    rw [UnlabeledTree.numLeaves_eq_one_iff.mp hL2, eq_caterpillarShape_three hL1, hcat4]
    have hcat3 : caterpillarShape 3 = unlabeledBranch (caterpillarShape 2) unlabeledLeaf := by
      rw [show (3 : ℕ) = 0 + 3 by rfl, caterpillarShape_add_three]
    rw [hcat3]

/-- Partition of 4-leaf perfect phylogenies into caterpillar and symmetric topologies:
$b_{s,4} = g_{s,4} + N_{s, T_{\mathrm{sym}}}$ (§5.2). -/
theorem bLeaf_four_eq_gLeaf_add_symFour (s : ℕ) :
    bLeaf s 4 = gLeaf s 4 + N s symFourShape := by
  let instF : Fintype {T : UnlabeledTree // T.numLeaves = 4} :=
    instFintypeUnlabeledTreeOfNumLeaves 4
  have huniv : (Finset.univ : Finset {T : UnlabeledTree // T.numLeaves = 4}) =
      {⟨caterpillarShape 4, numLeaves_caterpillarShape (by decide)⟩,
       ⟨symFourShape, numLeaves_symFourShape⟩} := by
    ext ⟨T, hT⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      true_iff]
    exact eq_caterpillarShape_four_or_symFourShape hT
  have hneSub : (⟨caterpillarShape 4, numLeaves_caterpillarShape (by decide)⟩ :
      {T : UnlabeledTree // T.numLeaves = 4}) ≠ ⟨symFourShape, numLeaves_symFourShape⟩ := by
    intro h
    exact caterpillarShape_four_ne_symFourShape (Subtype.ext_iff.mp h)
  have heq : {P : PerfectPhylogeny // P.sampleSize = s ∧ P.numLeaves = 4} ≃
      Σ T : {T : UnlabeledTree // T.numLeaves = 4},
        {P : PerfectPhylogeny // P.sampleSize = s ∧ P.shape = T.1} :=
    { toFun := fun ⟨P, hs, hn⟩ ↦ ⟨⟨P.shape, by simp [hn]⟩, ⟨P, hs, rfl⟩⟩
      invFun := fun ⟨⟨T, hT⟩, ⟨P, hs, hsh⟩⟩ ↦ ⟨P, hs, by rw [← P.numLeaves_shape, hsh, hT]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, rfl⟩⟩ ↦ rfl }
  rw [bLeaf_def, Fintype.card_congr heq, Fintype.card_sigma, huniv, Finset.sum_pair hneSub,
    gLeaf_eq_N_caterpillarShape (by decide)]
  rfl

/-- Equation , odd case: for odd `s ≥ 5`,
$N_{s, T_{\mathrm{sym}}} = \frac{(s + 1)(s - 1)(s - 3)}{48}$. -/
theorem N_symFourShape_odd {s : ℕ} (hodd : Odd s) (hs : 5 ≤ s) :
    (N s symFourShape : ℝ) = ((s : ℝ) + 1) * ((s : ℝ) - 1) * ((s : ℝ) - 3) / 48 := by
  have hrec := N_branch_rec (s := s) (T₁ := caterpillarShape 2) (T₂ := caterpillarShape 2)
    (by simp; omega)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd)), add_zero,
    numLeaves_caterpillarShape (by decide)] at hrec
  have hsum :
      (∑ i ∈ Finset.Icc 2 (s - 2),
        (N i (caterpillarShape 2) : ℚ) * (N (s - i) (caterpillarShape 2) : ℚ)) =
        ∑ i ∈ Finset.Icc 2 (s - 2), (bLeaf (s - i) 2 : ℚ) * (bLeaf i 2 : ℚ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← gLeaf_eq_N_caterpillarShape (by decide), ← gLeaf_eq_N_caterpillarShape (by decide),
      gLeaf_two_eq_bLeaf_two, gLeaf_two_eq_bLeaf_two, mul_comm]
  rw [← symFourShape, hsum, sum_bLeaf_two_mul_odd hodd hs] at hrec
  have hr : ((N s symFourShape : ℚ) : ℝ) =
      (((1 / 2 : ℚ) * (((s : ℚ) + 1) * ((s : ℚ) - 1) * ((s : ℚ) - 3) / 24) : ℚ) : ℝ) :=
    congrArg Rat.cast hrec
  push_cast at hr
  linarith

/-- Equation , even case: for even `s ≥ 4`,
$N_{s, T_{\mathrm{sym}}} = \frac{s(s - 1)(s - 2)}{48} + \frac{1}{2} \lfloor s / 4 \rfloor$. -/
theorem N_symFourShape_even {s : ℕ} (hev : Even s) (hs : 4 ≤ s) :
    (N s symFourShape : ℝ) =
      (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) / 48 +
        (1 / 2 : ℝ) * (Int.floor ((s : ℝ) / 4) : ℝ) := by
  have hrec := N_branch_rec (s := s) (T₁ := caterpillarShape 2) (T₂ := caterpillarShape 2)
    (by simp; omega)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hev h),
    numLeaves_caterpillarShape (by decide)] at hrec
  have hsum :
      (∑ i ∈ Finset.Icc 2 (s - 2),
        (N i (caterpillarShape 2) : ℚ) * (N (s - i) (caterpillarShape 2) : ℚ)) =
        ∑ i ∈ Finset.Icc 2 (s - 2), (bLeaf (s - i) 2 : ℚ) * (bLeaf i 2 : ℚ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← gLeaf_eq_N_caterpillarShape (by decide), ← gLeaf_eq_N_caterpillarShape (by decide),
      gLeaf_two_eq_bLeaf_two, gLeaf_two_eq_bLeaf_two, mul_comm]
  have hdiag : (N (s / 2) (caterpillarShape 2) : ℚ) = ((s / 4 : ℕ) : ℚ) := by
    rw [← gLeaf_eq_N_caterpillarShape (by decide), gLeaf_two_eq_bLeaf_two,
      bLeaf_two_right_nat (by omega), show (s / 2) / 2 = s / 4 by omega]
  rw [← symFourShape, hsum, hdiag, sum_bLeaf_two_mul_even hev hs] at hrec
  have hq : (N s symFourShape : ℚ) =
      (s : ℚ) * ((s : ℚ) - 1) * ((s : ℚ) - 2) / 48 +
        (1 / 2 : ℚ) * ((s / 4 : ℕ) : ℚ) := by
    linarith
  have hr : ((N s symFourShape : ℚ) : ℝ) =
      (((s : ℚ) * ((s : ℚ) - 1) * ((s : ℚ) - 2) / 48 +
        (1 / 2 : ℚ) * ((s / 4 : ℕ) : ℚ) : ℚ) : ℝ) :=
    congrArg Rat.cast hq
  push_cast at hr
  have hfl : (Int.floor ((s : ℝ) / 4) : ℝ) = ((s / 4 : ℕ) : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Int.floor_div_natCast, Int.floor_natCast,
      ← Int.natCast_ediv, Int.cast_natCast]
  rw [hfl]
  exact hr

/-- Equation  (§5.2): closed form for $N_{s, T_{\mathrm{sym}}}$ across all
`s ≥ 4` by parity of `s`. -/
theorem N_symFourShape {s : ℕ} (hs : 4 ≤ s) :
    (N s symFourShape : ℝ) =
      if Even s then
        (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) / 48 +
          (1 / 2 : ℝ) * (Int.floor ((s : ℝ) / 4) : ℝ)
      else
        ((s : ℝ) + 1) * ((s : ℝ) - 1) * ((s : ℝ) - 3) / 48 := by
  by_cases hev : Even s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
    exact N_symFourShape_even hev hs
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev
    exact N_symFourShape_odd ⟨k, rfl⟩ (by omega)

/-- Equations (47)–(48) (§5.2): partition identity $N_{s, T_{\mathrm{sym}}} + g_{s,4} = b_{s,4}$. -/
theorem bLeaf_four_eq_symFour_add_caterpillar (s : ℕ) :
    (N s symFourShape : ℝ) + (gLeaf s 4 : ℝ) = (bLeaf s 4 : ℝ) := by
  have hnat := bLeaf_four_eq_gLeaf_add_symFour s
  have hr : ((N s symFourShape + gLeaf s 4 : ℕ) : ℝ) = (bLeaf s 4 : ℝ) := by
    exact_mod_cast (by omega : N s symFourShape + gLeaf s 4 = bLeaf s 4)
  push_cast at hr
  exact hr

/-- Equation (47) (§5.2): symmetric plus caterpillar 4-leaf counts for odd `s ≥ 5`. -/
theorem N_symFourShape_add_gLeaf_four_odd {s : ℕ} (hodd : Odd s) (hs : 5 ≤ s) :
    (N s symFourShape : ℝ) + (gLeaf s 4 : ℝ) =
      ((s : ℝ) - 1) * ((s : ℝ) - 3) * (5 * (s : ℝ) - 1) / 48 := by
  rw [bLeaf_four_eq_symFour_add_caterpillar s, bLeaf_four_right_odd hodd hs]

/-- Equation (48) (§5.2): symmetric plus caterpillar 4-leaf counts for even `s ≥ 4`. -/
theorem N_symFourShape_add_gLeaf_four_even {s : ℕ} (hev : Even s) (hs : 4 ≤ s) :
    (N s symFourShape : ℝ) + (gLeaf s 4 : ℝ) =
      (s : ℝ) * ((s : ℝ) - 2) * (5 * (s : ℝ) - 11) / 48 +
        (1 / 2 : ℝ) * (Int.floor ((s : ℝ) / 4) : ℝ) := by
  rw [bLeaf_four_eq_symFour_add_caterpillar s, bLeaf_four_right_even hev hs]

end Papers.arxiv_2410_14915
