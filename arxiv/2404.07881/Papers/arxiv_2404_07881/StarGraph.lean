module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.HermiteMatchings

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.CardEmbedding

/-!
# High-Degree Tree Diagrams and Four-Block Matchings

Formalizes Appendix C (`app-star-graph.tex`, Section `sec:star`) of Jones and Pesenti,
*"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881v2`), establishing the combinatorial
estimates showing that high-degree star-shaped tree diagrams are not asymptotically Gaussian when
the degree grows logarithmically in $n$.

## Main definitions

- `PerfectBlockMatching`: perfect matchings on $\ell$ blocks of sizes $k_1, \dots, k_\ell$ with
  no intra-block edges ($\mathcal{M}(d, d, d, d)$ in `app-star-graph.tex`).

## Main results

- `stirling_poly_bounds` (Fact `claim:stirling`): up to a polynomial factor in $d$,
  $d! \asymp (d / e)^d$.
- `prod_descFactorial_le_uniform` (Claim `claim:max-matching`): the falling-factorial product
  $\prod_{i=1}^{k-1} (d)_{n_i}$ subject to $\sum_i n_i = d$ is maximized at $n_i = d / (k - 1)$.
- `card_perfectBlockMatching_four_ge` (Lemma `lem:four-matchings`):
  $|\mathcal{M}(d, d, d, d)| \ge (d + 1)^{-4} \cdot 3^d \cdot (d!)^2$ for all $d \in \mathbb{N}$
  (and in fact $\ge (d + 1)^{-4} \cdot 9^d \cdot (d!)^2$).
-/

public section

noncomputable section

open Finset Set
open scoped Nat BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Stirling's Approximation up to Polynomial Factors (`claim:stirling`) -/

section StirlingPoly

/-- **Stirling's approximation up to polynomial factors** (`app-star-graph.tex`,
Fact `claim:stirling`): for every $d \ge 1$,
$(d / e)^d \le d! \le e \cdot d \cdot (d / e)^d$. -/
theorem stirling_poly_bounds {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) / Real.exp 1) ^ d ≤ (d.factorial : ℝ) ∧
      (d.factorial : ℝ) ≤ Real.exp 1 * (d : ℝ) * ((d : ℝ) / Real.exp 1) ^ d := by
  constructor
  · have hsum := Real.sum_le_exp_of_nonneg (x := (d : ℝ)) (Nat.cast_nonneg d) (d + 1)
    have hterm : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp (d : ℝ) :=
      (Finset.single_le_sum (f := fun i ↦ (d : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg d) i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self d))).trans hsum
    have hexp : Real.exp (d : ℝ) = (Real.exp 1) ^ d := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))] at hterm
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) d), mul_comm]
    exact hterm
  · induction d, hd using Nat.le_induction with
    | base =>
      simp only [Nat.factorial_one, Nat.cast_one, pow_one, mul_one]
      rw [mul_one_div_cancel (Real.exp_pos 1).ne']
    | succ d hd ih =>
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hratio : Real.exp 1 ≤ ((d + 1 : ℝ) / (d : ℝ)) ^ (d + 1) := by
        have h1 : (d : ℝ) / (d + 1 : ℝ) ≤ Real.exp (-(1 / ((d : ℝ) + 1))) := by
          have h := Real.add_one_le_exp (-(1 / ((d : ℝ) + 1)))
          have heq : -(1 / ((d : ℝ) + 1)) + 1 = (d : ℝ) / (d + 1 : ℝ) := by
            field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
            ring
          rwa [heq] at h
        have h2 : Real.exp (1 / ((d : ℝ) + 1)) ≤ (d + 1 : ℝ) / (d : ℝ) := by
          have hpos1 : (0 : ℝ) < (d : ℝ) / (d + 1 : ℝ) := by positivity
          have hinv := inv_anti₀ hpos1 h1
          rw [← Real.exp_neg, neg_neg, inv_div] at hinv
          exact hinv
        have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h2 (d + 1)
        rw [← Real.exp_nat_mul] at hpow
        have hmul : ((d + 1 : ℕ) : ℝ) * (1 / ((d : ℝ) + 1)) = 1 := by
          push_cast
          field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
        rwa [hmul] at hpow
      have hpow_step : Real.exp 1 * (d : ℝ) ^ (d + 1) ≤ ((d : ℝ) + 1) ^ (d + 1) := by
        rw [div_pow, le_div_iff₀ (pow_pos hd_pos (d + 1))] at hratio
        exact hratio
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      calc ((d : ℝ) + 1) * (d.factorial : ℝ)
        _ ≤ ((d : ℝ) + 1) * (Real.exp 1 * (d : ℝ) * ((d : ℝ) / Real.exp 1) ^ d) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((d : ℝ) + 1) * (Real.exp 1 * (d : ℝ) ^ (d + 1)) / (Real.exp 1) ^ d := by
            rw [div_pow, pow_succ]; ring
        _ ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ (d + 1) / (Real.exp 1) ^ d := by
            gcongr
        _ = Real.exp 1 * ((d : ℝ) + 1) * (((d : ℝ) + 1) / Real.exp 1) ^ (d + 1) := by
            rw [div_pow, pow_succ (Real.exp 1) d]
            have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
            field_simp [he]

end StirlingPoly

/-! ### Section 2: Maximum-Entropy Matching Claim (`claim:max-matching`) -/

section MaxMatching

private lemma descFactorial_swap_le {d a b : ℕ} (ha : a ≤ d) (hba : b + 1 ≤ a) :
    d.descFactorial a * d.descFactorial b ≤
      d.descFactorial (a - 1) * d.descFactorial (b + 1) := by
  have ha1 : a = (a - 1) + 1 := by omega
  conv_lhs => rw [ha1]
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
  have hle : d - (a - 1) ≤ d - b := by omega
  calc (d - (a - 1)) * d.descFactorial (a - 1) * d.descFactorial b
    _ = d.descFactorial (a - 1) * d.descFactorial b * (d - (a - 1)) := by ring
    _ ≤ d.descFactorial (a - 1) * d.descFactorial b * (d - b) :=
        Nat.mul_le_mul_left _ hle
    _ = d.descFactorial (a - 1) * ((d - b) * d.descFactorial b) := by ring

/-- **Maximum-entropy falling-factorial product** (`app-star-graph.tex`,
Claim `claim:max-matching`): for $d, k \in \mathbb{N}$ with $k \ge 2$ and $(k - 1) \mid d$,
setting $m = d / (k - 1)$, the product $\prod_{i=1}^{k-1} (d)_{n_i}$ over nonnegative integers
$n_1, \dots, n_{k-1} \le d$ summing to $d$ is maximized when $n_i = m$ for all $i$. -/
theorem prod_descFactorial_le_uniform {d k : ℕ} (hk : 2 ≤ k) (hdvd : (k - 1) ∣ d)
    (n : Fin (k - 1) → ℕ) (hsum : ∑ i : Fin (k - 1), n i = d)
    (hle : ∀ i : Fin (k - 1), n i ≤ d) :
    ∏ i : Fin (k - 1), d.descFactorial (n i) ≤
      (d.descFactorial (d / (k - 1))) ^ (k - 1) := by
  classical
  set m : ℕ := d / (k - 1)
  have hm_mul : (k - 1) * m = d := Nat.mul_div_cancel' hdvd
  suffices h : ∀ E : ℕ, ∀ n : Fin (k - 1) → ℕ,
      (∑ i : Fin (k - 1), n i = d) →
      (∀ i, n i ≤ d) →
      (∑ i : Fin (k - 1), ((n i : ℤ) - (m : ℤ)) ^ 2).toNat ≤ E →
      ∏ i : Fin (k - 1), d.descFactorial (n i) ≤ (d.descFactorial m) ^ (k - 1) by
    exact h _ n hsum hle le_rfl
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro n hsum hle hE
    by_cases hall : ∀ i : Fin (k - 1), n i = m
    · simp [hall]
    · have hex_gt : ∃ i : Fin (k - 1), m < n i := by
        by_contra hno
        push Not at hno
        have heq_all : ∀ i, n i = m := by
          by_contra hne
          push Not at hne
          obtain ⟨i₀, hi₀⟩ := hne
          have hlt : n i₀ < m := lt_of_le_of_ne (hno i₀) hi₀
          have hlt_sum : ∑ i : Fin (k - 1), n i < ∑ _i : Fin (k - 1), m :=
            Finset.sum_lt_sum (fun i _ ↦ hno i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
          simp [hm_mul] at hlt_sum
          omega
        exact hall heq_all
      have hex_lt : ∃ j : Fin (k - 1), n j < m := by
        by_contra hno
        push Not at hno
        obtain ⟨i₀, hi₀⟩ := hex_gt
        have hgt_sum : ∑ _i : Fin (k - 1), m < ∑ i : Fin (k - 1), n i :=
          Finset.sum_lt_sum (fun i _ ↦ hno i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
        simp [hm_mul] at hgt_sum
        omega
      obtain ⟨i₀, hi₀⟩ := hex_gt
      obtain ⟨j₀, hj₀⟩ := hex_lt
      have hij : i₀ ≠ j₀ := by intro h; subst h; omega
      let n' : Fin (k - 1) → ℕ :=
        Function.update (Function.update n i₀ (n i₀ - 1)) j₀ (n j₀ + 1)
      have hn'_i : n' i₀ = n i₀ - 1 := by simp [n', hij]
      have hn'_j : n' j₀ = n j₀ + 1 := by simp [n']
      have hn'_other : ∀ r, r ≠ i₀ → r ≠ j₀ → n' r = n r := fun r hri hrj ↦ by
        simp [n', hri, hrj]
      have hsum' : ∑ r : Fin (k - 1), n' r = d := by
        have hsplit : ∀ f : Fin (k - 1) → ℕ,
            ∑ r : Fin (k - 1), f r =
              f i₀ + f j₀ + ∑ r ∈ (Finset.univ.erase i₀).erase j₀, f r := by
          intro f
          rw [← Finset.add_sum_erase _ f (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
          ring
        have htail : ∑ r ∈ (Finset.univ.erase i₀).erase j₀, n' r =
            ∑ r ∈ (Finset.univ.erase i₀).erase j₀, n r :=
          Finset.sum_congr rfl fun r hr ↦ hn'_other r
            (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1
        have horig := hsplit n
        rw [hsum] at horig
        rw [hsplit n', hn'_i, hn'_j, htail]
        omega
      have hle' : ∀ r : Fin (k - 1), n' r ≤ d := by
        intro r
        by_cases hr1 : r = j₀
        · rw [hr1, hn'_j]; have := hle i₀; omega
        · by_cases hr2 : r = i₀
          · rw [hr2, hn'_i]; have := hle i₀; omega
          · rw [hn'_other r hr2 hr1]; exact hle r
      have hE_lt : (∑ r : Fin (k - 1), ((n' r : ℤ) - (m : ℤ)) ^ 2).toNat <
          (∑ r : Fin (k - 1), ((n r : ℤ) - (m : ℤ)) ^ 2).toNat := by
        have hsplitZ : ∀ f : Fin (k - 1) → ℤ,
            ∑ r : Fin (k - 1), f r =
              f i₀ + f j₀ + ∑ r ∈ (Finset.univ.erase i₀).erase j₀, f r := by
          intro f
          rw [← Finset.add_sum_erase _ f (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
          ring
        have hltZ : ∑ r : Fin (k - 1), ((n' r : ℤ) - (m : ℤ)) ^ 2 <
            ∑ r : Fin (k - 1), ((n r : ℤ) - (m : ℤ)) ^ 2 := by
          rw [hsplitZ (fun r ↦ ((n' r : ℤ) - (m : ℤ)) ^ 2),
            hsplitZ (fun r ↦ ((n r : ℤ) - (m : ℤ)) ^ 2),
            Finset.sum_congr rfl fun r hr ↦ by
              rw [hn'_other r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                (Finset.mem_erase.mp hr).1]]
          rw [hn'_i, hn'_j]
          have h1 : (n i₀ - 1 : ℕ) = (n i₀ : ℤ) - 1 := by omega
          have h2 : (n j₀ + 1 : ℕ) = (n j₀ : ℤ) + 1 := by omega
          rw [h1, h2]
          have hgap : (n j₀ : ℤ) + 2 ≤ (n i₀ : ℤ) := by omega
          nlinarith
        have hnn : 0 ≤ ∑ r : Fin (k - 1), ((n' r : ℤ) - (m : ℤ)) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        omega
      have hprod_le : ∏ r : Fin (k - 1), d.descFactorial (n r) ≤
          ∏ r : Fin (k - 1), d.descFactorial (n' r) := by
        have hsplitP : ∀ f : Fin (k - 1) → ℕ,
            ∏ r : Fin (k - 1), f r =
              (f i₀ * f j₀) * ∏ r ∈ (Finset.univ.erase i₀).erase j₀, f r := by
          intro f
          rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
          ring
        have htail : ∏ r ∈ (Finset.univ.erase i₀).erase j₀, d.descFactorial (n' r) =
            ∏ r ∈ (Finset.univ.erase i₀).erase j₀, d.descFactorial (n r) :=
          Finset.prod_congr rfl fun r hr ↦ by
            rw [hn'_other r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              (Finset.mem_erase.mp hr).1]
        rw [hsplitP (fun r ↦ d.descFactorial (n r)),
          hsplitP (fun r ↦ d.descFactorial (n' r)), htail, hn'_i, hn'_j]
        exact Nat.mul_le_mul_right _ (descFactorial_swap_le (hle i₀) (by omega))
      exact hprod_le.trans (ih _ (lt_of_lt_of_le hE_lt hE) n' hsum' hle' le_rfl)

end MaxMatching

/-! ### Section 3: Four-Block Perfect Matchings (`lem:four-matchings`) -/

section FourMatchings

/-- A perfect block matching on $\ell$ blocks of sizes $k_1, \dots, k_\ell$: a block partial
matching covering all vertices (`app-star-graph.tex`, $\mathcal{M}(d, d, d, d)$). -/
@[ext]
structure PerfectBlockMatching {l : ℕ} (k : Fin l → ℕ) extends BlockPartialMatching k where
  /-- Every vertex in the disjoint union of blocks is matched. -/
  covered_eq : toPartialMatching.covered = Finset.univ

instance {l : ℕ} (k : Fin l → ℕ) : DecidableEq (PerfectBlockMatching k) :=
  fun M₁ M₂ ↦ decidable_of_iff (M₁.edges = M₂.edges) PerfectBlockMatching.ext_iff.symm

instance {l : ℕ} (k : Fin l → ℕ) : Fintype (PerfectBlockMatching k) :=
  Fintype.ofInjective (fun M : PerfectBlockMatching k ↦ M.toBlockPartialMatching)
    fun _ _ h ↦ PerfectBlockMatching.ext (congrArg (fun M : BlockPartialMatching k ↦ M.edges) h)

private lemma trinomial_ge_of_balanced (d : ℕ) :
    ∃ a b c : ℕ, a + b + c = d ∧
      ((3 : ℝ) ^ d) / (((d : ℝ) + 1) ^ 2) ≤
        ((d.factorial : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ) * (c.factorial : ℝ))) := by
  have hsum_3 : (3 : ℝ) ^ d =
      ∑ t ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p ↦ p.1 + p.2 ≤ d),
        ((d.factorial : ℝ) /
          ((t.1.factorial : ℝ) * (t.2.factorial : ℝ) * ((d - t.1 - t.2).factorial : ℝ))) := by
    have hpow : (3 : ℝ) ^ d = ((1 : ℝ) + (1 : ℝ) + (1 : ℝ)) ^ d := by norm_num
    rw [hpow, add_pow]
    have hinner : ∀ k ∈ Finset.range (d + 1),
        ((1 : ℝ) + 1) ^ k * (1 : ℝ) ^ (d - k) * (Nat.choose d k : ℝ) =
          ∑ a ∈ Finset.range (k + 1),
            (d.factorial : ℝ) /
              ((a.factorial : ℝ) * ((k - a).factorial : ℝ) * ((d - k).factorial : ℝ)) := by
      intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [one_pow, mul_one, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      simp only [one_pow, mul_one, one_mul]
      have hch1 := Nat.choose_mul_factorial_mul_factorial hkd
      have hch2 := Nat.choose_mul_factorial_mul_factorial hak
      have h1R : (Nat.choose d k : ℝ) * (k.factorial : ℝ) * ((d - k).factorial : ℝ) =
          (d.factorial : ℝ) := by exact_mod_cast hch1
      have h2R : (Nat.choose k a : ℝ) * (a.factorial : ℝ) * ((k - a).factorial : ℝ) =
          (k.factorial : ℝ) := by exact_mod_cast hch2
      have hfa : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfb : ((k - a).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfc : ((d - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfa, hfb, hfc]
      calc (Nat.choose k a : ℝ) * (Nat.choose d k : ℝ) *
            (a.factorial : ℝ) * ((k - a).factorial : ℝ) * ((d - k).factorial : ℝ)
        _ = ((Nat.choose k a : ℝ) * (a.factorial : ℝ) * ((k - a).factorial : ℝ)) *
              (Nat.choose d k : ℝ) * ((d - k).factorial : ℝ) := by ring
        _ = (k.factorial : ℝ) * (Nat.choose d k : ℝ) * ((d - k).factorial : ℝ) := by rw [h2R]
        _ = (Nat.choose d k : ℝ) * (k.factorial : ℝ) * ((d - k).factorial : ℝ) := by ring
        _ = (d.factorial : ℝ) := h1R
    rw [Finset.sum_congr rfl hinner]
    let T := (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p ↦ p.1 + p.2 ≤ d)
    have hbij : ∑ k ∈ Finset.range (d + 1), ∑ a ∈ Finset.range (k + 1),
        (d.factorial : ℝ) /
          ((a.factorial : ℝ) * ((k - a).factorial : ℝ) * ((d - k).factorial : ℝ)) =
        ∑ t ∈ T, (d.factorial : ℝ) /
          ((t.1.factorial : ℝ) * (t.2.factorial : ℝ) * ((d - t.1 - t.2).factorial : ℝ)) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun p : Σ _k : ℕ, ℕ ↦ (p.2, p.1 - p.2))
        (fun t : ℕ × ℕ ↦ ⟨t.1 + t.2, t.1⟩)
        (fun p hp ↦ ?_) (fun t ht ↦ ?_) (fun p hp ↦ ?_) (fun t ht ↦ ?_) (fun p hp ↦ ?_)
      · simp only [Finset.mem_sigma, Finset.mem_range] at hp
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
        simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · simp only [Finset.mem_sigma, Finset.mem_range] at hp
        exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
      · simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
        exact Prod.ext rfl (by dsimp only; omega)
      · simp only [Finset.mem_sigma, Finset.mem_range] at hp
        have hsub : d - p.2 - (p.1 - p.2) = d - p.1 := by omega
        rw [hsub]
    exact hbij
  let T := (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p ↦ p.1 + p.2 ≤ d)
  have hT_ne : T.Nonempty := ⟨(0, 0), by simp [T]⟩
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_max_image T
    (fun t ↦ (d.factorial : ℝ) /
      ((t.1.factorial : ℝ) * (t.2.factorial : ℝ) * ((d - t.1 - t.2).factorial : ℝ))) hT_ne
  have hab_le : a + b ≤ d := (Finset.mem_filter.mp hab).2
  refine ⟨a, b, d - a - b, by omega, ?_⟩
  have hT_card : (T.card : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by
    have hle : T.card ≤ (d + 1) ^ 2 := by
      calc T.card ≤ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = (d + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]
    exact_mod_cast hle
  have hle_sum : (3 : ℝ) ^ d ≤ (T.card : ℝ) *
      ((d.factorial : ℝ) /
        ((a.factorial : ℝ) * (b.factorial : ℝ) * ((d - a - b).factorial : ℝ))) := by
    rw [hsum_3]
    calc ∑ t ∈ T, (d.factorial : ℝ) /
          ((t.1.factorial : ℝ) * (t.2.factorial : ℝ) * ((d - t.1 - t.2).factorial : ℝ))
      _ ≤ ∑ _t ∈ T, (d.factorial : ℝ) /
            ((a.factorial : ℝ) * (b.factorial : ℝ) * ((d - a - b).factorial : ℝ)) :=
          Finset.sum_le_sum fun t ht ↦ hmax t ht
      _ = (T.card : ℝ) * ((d.factorial : ℝ) /
            ((a.factorial : ℝ) * (b.factorial : ℝ) * ((d - a - b).factorial : ℝ))) := by
          simp
  rw [div_le_iff₀ (by positivity)]
  have hval_nn : 0 ≤ (d.factorial : ℝ) /
      ((a.factorial : ℝ) * (b.factorial : ℝ) * ((d - a - b).factorial : ℝ)) := by positivity
  calc (3 : ℝ) ^ d
    _ ≤ (T.card : ℝ) * ((d.factorial : ℝ) /
          ((a.factorial : ℝ) * (b.factorial : ℝ) * ((d - a - b).factorial : ℝ))) := hle_sum
    _ ≤ ((d : ℝ) + 1) ^ 2 * ((d.factorial : ℝ) /
          ((a.factorial : ℝ) * (b.factorial : ℝ) * ((d - a - b).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_right hT_card hval_nn
    _ = ((d.factorial : ℝ) /
          ((a.factorial : ℝ) * (b.factorial : ℝ) * ((d - a - b).factorial : ℝ))) *
          ((d : ℝ) + 1) ^ 2 := mul_comm _ _

/-- Given any triple $(a, b, c)$ with $a + b + c = d$, we construct an explicit family of
perfect block matchings on 4 blocks of size $d$ by assigning $a$ edges between $\{0,1\}$ and
$\{2,3\}$, $b$ edges between $\{0,2\}$ and $\{1,3\}$, and $c$ edges between $\{0,3\}$ and $\{1,2\}$.
This yields the exact combinatorial lower bound
$|\mathcal{M}(d, d, d, d)| \ge (d!)^4 / (a! b! c!)^2$. -/
private theorem card_perfectBlockMatching_four_ge_triple {d a b c : ℕ} (habc : a + b + c = d) :
    (d.factorial : ℝ) ^ 4 / (((a.factorial : ℝ) * (b.factorial : ℝ) * (c.factorial : ℝ)) ^ 2) ≤
      (Fintype.card (PerfectBlockMatching (fun _ : Fin 4 ↦ d)) : ℝ) := by
  classical
  -- A coloring of the 4 blocks by the partner block using counts (a, b, c) for each block:
  -- For block i, partner(i, 0) gets a, partner(i, 1) gets b, partner(i, 2) gets c:
  -- 0 ↔ 1 (a), 2 ↔ 3 (a); 0 ↔ 2 (b), 1 ↔ 3 (b); 0 ↔ 3 (c), 1 ↔ 2 (c).
  -- Equivalently, a bijection on each block `σ : Fin 4 → Equiv.Perm (Fin d)` produces a matching
  -- by pairing slot k of block 0 with slot k of block 1 (for k < a), etc.,
  -- and two tuples `σ₁, σ₂` give the same matching iff for each of the 6 unordered block pairs
  -- {i, j}, they induce the same unordered set of pairs (i.e. differ by a permutation of the
  -- slots assigned to that pair, of size a! * a! * b! * b! * c! * c!).
  let slotType : Fin d → Fin 3 := fun k ↦
    if k.1 < a then 0 else if k.1 < a + b then 1 else 2
  -- Partner involution on Fin 4 for each of the 3 matching classes (Klein four-group!).
  let partner : Fin 3 → Fin 4 → Fin 4
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 3 | 0, 3 => 2
    | 1, 0 => 2 | 1, 2 => 0 | 1, 1 => 3 | 1, 3 => 1
    | 2, 0 => 3 | 2, 3 => 0 | 2, 1 => 2 | 2, 2 => 1
  have hpart_inv : ∀ r i, partner r (partner r i) = i := by
    intro r i; fin_cases r <;> fin_cases i <;> rfl
  have hpart_ne : ∀ r i, partner r i ≠ i := by
    intro r i; fin_cases r <;> fin_cases i <;> decide
  have hpart_inj : ∀ i r₁ r₂, partner r₁ i = partner r₂ i → r₁ = r₂ := by
    intro i r₁ r₂ h; fin_cases i <;> fin_cases r₁ <;> fin_cases r₂ <;> simp_all [partner]
  -- Build a PerfectBlockMatching from σ : Fin 4 → Equiv.Perm (Fin d):
  -- vertex (i, σ i k) is matched with
  -- (partner (slotType k) i, σ (partner (slotType k) i) k).
  let mkMatch : (Fin 4 → Equiv.Perm (Fin d)) → PerfectBlockMatching (fun _ : Fin 4 ↦ d) := fun σ ↦
    let pairOf : (Fin 4 × Fin d) → Finset (Σ _ : Fin 4, Fin d) := fun p ↦
      {⟨p.1, σ p.1 p.2⟩, ⟨partner (slotType p.2) p.1, σ (partner (slotType p.2) p.1) p.2⟩}
    { edges := Finset.univ.image pairOf
      subset_ground := fun _ _ ↦ Finset.subset_univ _
      card_eq_two := by
        intro e he
        obtain ⟨⟨i, k⟩, _, rfl⟩ := Finset.mem_image.mp he
        refine Finset.card_pair ?_
        intro h
        exact hpart_ne (slotType k) i (congrArg Sigma.fst h).symm
      disjoint_edges := by
        intro e₁ he₁ e₂ he₂ hne
        obtain ⟨⟨i₁, k₁⟩, _, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨⟨i₂, k₂⟩, _, rfl⟩ := Finset.mem_image.mp he₂
        have hpair_sym : ∀ (i : Fin 4) (k : Fin d),
            pairOf (partner (slotType k) i, k) = pairOf (i, k) := by
          intro i k
          dsimp only [pairOf]
          rw [hpart_inv, Finset.pair_comm]
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        rcases Finset.mem_insert.mp hz₁ with rfl | hz₁' <;>
          rcases Finset.mem_insert.mp hz₂ with h | hz₂'
        · have hi : i₁ = i₂ := congrArg Sigma.fst h
          subst hi
          have hk : k₁ = k₂ := (σ i₁).injective (eq_of_heq (Sigma.mk.inj h).2)
          subst hk; exact hne rfl
        · rw [Finset.mem_singleton] at hz₂'
          have hi : i₁ = partner (slotType k₂) i₂ := congrArg Sigma.fst hz₂'
          have hk : k₁ = k₂ := by
            have := eq_of_heq (Sigma.mk.inj (hi ▸ hz₂')).2
            exact (σ (partner (slotType k₂) i₂)).injective (by
              have hz' := hz₂'; subst hi; exact eq_of_heq (Sigma.mk.inj hz').2)
          subst hk; subst hi
          exact hne (hpair_sym i₂ k₁)
        · rw [Finset.mem_singleton] at hz₁'
          have hi : partner (slotType k₁) i₁ = i₂ := (congrArg Sigma.fst hz₁').symm.trans
            (congrArg Sigma.fst h)
          have hk : k₁ = k₂ := by
            have hz12 : (⟨partner (slotType k₁) i₁, σ (partner (slotType k₁) i₁) k₁⟩ :
                Σ _ : Fin 4, Fin d) = ⟨i₂, σ i₂ k₂⟩ := hz₁'.symm.trans h
            subst hi
            exact (σ (partner (slotType k₁) i₁)).injective (eq_of_heq (Sigma.mk.inj hz12).2)
          subst hk; subst hi
          exact hne (hpair_sym i₁ k₁).symm
        · rw [Finset.mem_singleton] at hz₁' hz₂'
          have hz12 : (⟨partner (slotType k₁) i₁, σ (partner (slotType k₁) i₁) k₁⟩ :
              Σ _ : Fin 4, Fin d) =
              ⟨partner (slotType k₂) i₂, σ (partner (slotType k₂) i₂) k₂⟩ :=
            hz₁'.symm.trans hz₂'
          have hi_p : partner (slotType k₁) i₁ = partner (slotType k₂) i₂ :=
            congrArg Sigma.fst hz12
          have hk : k₁ = k₂ := by
            have hσ : σ (partner (slotType k₁) i₁) k₁ = σ (partner (slotType k₂) i₂) k₂ :=
              eq_of_heq (Sigma.mk.inj hz12).2
            rw [hi_p] at hσ
            exact (σ (partner (slotType k₂) i₂)).injective hσ
          subst hk
          have hi : i₁ = i₂ := by
            have := congrArg (partner (slotType k₁)) hi_p
            rwa [hpart_inv, hpart_inv] at this
          subst hi
          exact hne rfl
      inter_block := by
        intro e he x hx y hy hxy
        obtain ⟨⟨i, k⟩, _, rfl⟩ := Finset.mem_image.mp he
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact False.elim (hxy rfl)
        · rw [Finset.mem_singleton.mp hy']; exact (hpart_ne (slotType k) i).symm
        · rw [Finset.mem_singleton.mp hx']; exact hpart_ne (slotType k) i
        · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hxy
          exact False.elim (hxy rfl)
      covered_eq := by
        ext ⟨i, x⟩
        simp only [PartialMatching.covered_eq, Finset.mem_biUnion, id_eq, Finset.mem_image,
          Finset.mem_univ, true_and, iff_true]
        refine ⟨pairOf (i, (σ i).symm x), ⟨⟨i, (σ i).symm x⟩, rfl⟩, ?_⟩
        simp [pairOf] }
  -- Bound the fiber size of `mkMatch`: each fiber has size at most `(a! * b! * c!)^2`.
  -- Specifically, fix `σ₀`; if `mkMatch σ = mkMatch σ₀`, then for every pair of blocks
  -- {i, partner r i}, the permutation `τ := (σ₀ i).symm * σ i` must preserve the slot class r
  -- AND agree on both blocks of the pair: `τ_i(k) = τ_{partner r i}(k)` for all k of class r!
  -- Thus the fiber injects into 6 independent permutations of the 3 slot classes (2 per class):
  -- pairs (0,1), (2,3) of size a; (0,2), (1,3) of size b; (0,3), (1,2) of size c!
  let S0 : Finset (Fin d) := Finset.univ.filter (fun k : Fin d ↦ slotType k = 0)
  let S1 : Finset (Fin d) := Finset.univ.filter (fun k : Fin d ↦ slotType k = 1)
  let S2 : Finset (Fin d) := Finset.univ.filter (fun k : Fin d ↦ slotType k = 2)
  have hcard0 : S0.card = a := by
    have heq : S0 = Finset.univ.filter (fun k : Fin d ↦ k.1 < a) := by
      ext k; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, slotType]
      split_ifs with h1 h2 <;> simp [h1]
    rw [heq]
    symm
    calc a = (Finset.univ : Finset (Fin a)).card := by simp
      _ = (Finset.univ.filter (fun k : Fin d ↦ k.1 < a)).card :=
          Finset.card_bij (fun (j : Fin a) _ ↦ (⟨j.1, by have := j.2; omega⟩ : Fin d))
            (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := d)) h))
            (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
  have hcard1 : S1.card = b := by
    have heq : S1 = Finset.univ.filter (fun k : Fin d ↦ a ≤ k.1 ∧ k.1 < a + b) := by
      ext k; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, slotType]
      split_ifs with h1 h2
      · simp only [Fin.reduceEq, false_iff]; omega
      · simp only [true_iff]; omega
      · simp only [Fin.reduceEq, false_iff]; omega
    rw [heq]
    symm
    calc b = (Finset.univ : Finset (Fin b)).card := by simp
      _ = (Finset.univ.filter (fun k : Fin d ↦ a ≤ k.1 ∧ k.1 < a + b)).card :=
          Finset.card_bij (fun (j : Fin b) _ ↦ (⟨a + j.1, by have := j.2; omega⟩ : Fin d))
            (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := j.2; omega⟩)
            (fun j₁ _ j₂ _ h ↦ Fin.ext (by
              have := congrArg (Fin.val (n := d)) h; dsimp only at this; omega))
            (fun k hk ↦ by
              have h := (Finset.mem_filter.mp hk).2
              exact ⟨⟨k.1 - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
  have hcard2 : S2.card = c := by
    have heq : S2 = Finset.univ.filter (fun k : Fin d ↦ a + b ≤ k.1) := by
      ext k; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, slotType]
      split_ifs with h1 h2
      · simp only [Fin.reduceEq, false_iff]; omega
      · simp only [Fin.reduceEq, false_iff]; omega
      · simp only [true_iff]; omega
    rw [heq]
    symm
    calc c = (Finset.univ : Finset (Fin c)).card := by simp
      _ = (Finset.univ.filter (fun k : Fin d ↦ a + b ≤ k.1)).card :=
          Finset.card_bij (fun (j : Fin c) _ ↦ (⟨a + b + j.1, by have := j.2; omega⟩ : Fin d))
            (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
            (fun j₁ _ j₂ _ h ↦ Fin.ext (by
              have := congrArg (Fin.val (n := d)) h; dsimp only at this; omega))
            (fun k hk ↦ by
              have h := (Finset.mem_filter.mp hk).2
              exact ⟨⟨k.1 - (a + b), by have := k.2; omega⟩, Finset.mem_univ _,
                Fin.ext (by dsimp only; omega)⟩)
  let FiberKey :=
    (↥S0 ↪ ↥S0) × (↥S0 ↪ ↥S0) × (↥S1 ↪ ↥S1) × (↥S1 ↪ ↥S1) × (↥S2 ↪ ↥S2) × (↥S2 ↪ ↥S2)
  have hfiber_card : ∀ M : PerfectBlockMatching (fun _ : Fin 4 ↦ d),
      (Finset.univ.filter (fun σ : Fin 4 → Equiv.Perm (Fin d) ↦ mkMatch σ = M)).card ≤
        (a.factorial * b.factorial * c.factorial) ^ 2 := by
    intro M
    by_cases hne : (Finset.univ.filter (fun σ ↦ mkMatch σ = M)).Nonempty
    · obtain ⟨σ₀, hσ₀⟩ := hne
      have hM0 : mkMatch σ₀ = M := (Finset.mem_filter.mp hσ₀).2
      have hkey_prop : ∀ (σ : Fin 4 → Equiv.Perm (Fin d)), mkMatch σ = mkMatch σ₀ →
          ∀ (i : Fin 4) (k : Fin d),
            slotType ((σ₀ i).symm (σ i k)) = slotType k ∧
            (σ₀ (partner (slotType k) i)).symm (σ (partner (slotType k) i) k) =
              (σ₀ i).symm (σ i k) := by
        intro σ hEq i k
        have he : ({⟨i, σ i k⟩, ⟨partner (slotType k) i, σ (partner (slotType k) i) k⟩} :
            Finset (Σ _ : Fin 4, Fin d)) ∈ (mkMatch σ₀).edges := by
          rw [← hEq]
          exact Finset.mem_image.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩
        obtain ⟨⟨i', k'⟩, _, heq'⟩ := Finset.mem_image.mp he
        have hmem1 : (⟨i, σ i k⟩ : Σ _ : Fin 4, Fin d) ∈
            ({⟨i', σ₀ i' k'⟩, ⟨partner (slotType k') i', σ₀ (partner (slotType k') i') k'⟩} :
              Finset _) := by rw [heq']; simp
        have hmem2 : (⟨partner (slotType k) i, σ (partner (slotType k) i) k⟩ :
            Σ _ : Fin 4, Fin d) ∈
            ({⟨i', σ₀ i' k'⟩, ⟨partner (slotType k') i', σ₀ (partner (slotType k') i') k'⟩} :
              Finset _) := by rw [heq']; simp
        rcases Finset.mem_insert.mp hmem1 with h1 | h1
        · have hi' : i = i' := congrArg Sigma.fst h1
          subst hi'
          have hk' : σ i k = σ₀ i k' := eq_of_heq (Sigma.mk.inj h1).2
          rcases Finset.mem_insert.mp hmem2 with h2 | h2
          · exact False.elim (hpart_ne (slotType k) i (congrArg Sigma.fst h2))
          · rw [Finset.mem_singleton] at h2
            have hp : partner (slotType k) i = partner (slotType k') i := congrArg Sigma.fst h2
            have hsl : slotType k = slotType k' := hpart_inj i _ _ hp
            have h2v : σ (partner (slotType k) i) k = σ₀ (partner (slotType k) i) k' := by
              rw [hsl]
              have h2' : (⟨partner (slotType k') i, σ (partner (slotType k') i) k⟩ :
                  Σ _ : Fin 4, Fin d) =
                    ⟨partner (slotType k') i, σ₀ (partner (slotType k') i) k'⟩ := by
                simpa [hsl] using h2
              exact eq_of_heq (Sigma.mk.inj h2').2
            have hk_eq : (σ₀ i).symm (σ i k) = k' := by rw [hk']; simp
            refine ⟨by rw [hk_eq, hsl], ?_⟩
            rw [hk_eq, h2v]; simp
        · rw [Finset.mem_singleton] at h1
          have hi' : i = partner (slotType k') i' := congrArg Sigma.fst h1
          have h1v : σ i k = σ₀ i k' := by
            have h1' : (⟨i, σ i k⟩ : Σ _ : Fin 4, Fin d) = ⟨i, σ₀ i k'⟩ := by
              simpa [← hi'] using h1
            exact eq_of_heq (Sigma.mk.inj h1').2
          rcases Finset.mem_insert.mp hmem2 with h2 | h2
          · have hp : partner (slotType k) i = i' := congrArg Sigma.fst h2
            have hp' : partner (slotType k) i = partner (slotType k') i := by
              rw [hp, hi', hpart_inv]
            have hsl : slotType k = slotType k' := hpart_inj i _ _ hp'
            have h2v : σ (partner (slotType k) i) k = σ₀ (partner (slotType k) i) k' := by
              rw [hp]
              have h2' : (⟨i', σ i' k⟩ : Σ _ : Fin 4, Fin d) = ⟨i', σ₀ i' k'⟩ := by
                simpa [hp] using h2
              exact eq_of_heq (Sigma.mk.inj h2').2
            have hk_eq : (σ₀ i).symm (σ i k) = k' := by rw [h1v]; simp
            refine ⟨by rw [hk_eq, hsl], ?_⟩
            rw [hk_eq, h2v]; simp
          · rw [Finset.mem_singleton] at h2
            exact False.elim (hpart_ne (slotType k) i
              ((congrArg Sigma.fst h2).trans hi'.symm))
      let enc : ↥(Finset.univ.filter (fun σ ↦ mkMatch σ = M)) → FiberKey := fun ⟨σ, hσ⟩ ↦
        have hEq : mkMatch σ = mkMatch σ₀ := (Finset.mem_filter.mp hσ).2.trans hM0.symm
        let f (i : Fin 4) (r : Fin 3) :
            ↥(Finset.univ.filter (fun k : Fin d ↦ slotType k = r)) ↪
            ↥(Finset.univ.filter (fun k : Fin d ↦ slotType k = r)) :=
          ⟨fun k ↦ ⟨(σ₀ i).symm (σ i k.1), by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hk := (Finset.mem_filter.mp k.2).2
            rw [(hkey_prop σ hEq i k.1).1, hk]⟩,
           fun k₁ k₂ h ↦
             Subtype.ext ((σ i).injective ((σ₀ i).symm.injective (congrArg Subtype.val h)))⟩
        (f 0 0, f 2 0, f 0 1, f 1 1, f 0 2, f 1 2)
      have henc_inj : Function.Injective enc := by
        intro ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩ hEq_enc
        have h1 : mkMatch σ₁ = mkMatch σ₀ := (Finset.mem_filter.mp hσ₁).2.trans hM0.symm
        have h2 : mkMatch σ₂ = mkMatch σ₀ := (Finset.mem_filter.mp hσ₂).2.trans hM0.symm
        have h00 : ∀ k ∈ S0, (σ₀ 0).symm (σ₁ 0 k) = (σ₀ 0).symm (σ₂ 0 k) := fun k hk ↦
          congrArg Subtype.val
            (DFunLike.congr_fun (congrArg (fun x : FiberKey ↦ x.1) hEq_enc) ⟨k, hk⟩)
        have h20 : ∀ k ∈ S0, (σ₀ 2).symm (σ₁ 2 k) = (σ₀ 2).symm (σ₂ 2 k) := fun k hk ↦
          congrArg Subtype.val
            (DFunLike.congr_fun (congrArg (fun x : FiberKey ↦ x.2.1) hEq_enc) ⟨k, hk⟩)
        have h01 : ∀ k ∈ S1, (σ₀ 0).symm (σ₁ 0 k) = (σ₀ 0).symm (σ₂ 0 k) := fun k hk ↦
          congrArg Subtype.val
            (DFunLike.congr_fun (congrArg (fun x : FiberKey ↦ x.2.2.1) hEq_enc) ⟨k, hk⟩)
        have h11 : ∀ k ∈ S1, (σ₀ 1).symm (σ₁ 1 k) = (σ₀ 1).symm (σ₂ 1 k) := fun k hk ↦
          congrArg Subtype.val
            (DFunLike.congr_fun (congrArg (fun x : FiberKey ↦ x.2.2.2.1) hEq_enc) ⟨k, hk⟩)
        have h02 : ∀ k ∈ S2, (σ₀ 0).symm (σ₁ 0 k) = (σ₀ 0).symm (σ₂ 0 k) := fun k hk ↦
          congrArg Subtype.val
            (DFunLike.congr_fun (congrArg (fun x : FiberKey ↦ x.2.2.2.2.1) hEq_enc) ⟨k, hk⟩)
        have h12 : ∀ k ∈ S2, (σ₀ 1).symm (σ₁ 1 k) = (σ₀ 1).symm (σ₂ 1 k) := fun k hk ↦
          congrArg Subtype.val
            (DFunLike.congr_fun (congrArg (fun x : FiberKey ↦ x.2.2.2.2.2) hEq_enc) ⟨k, hk⟩)
        apply Subtype.ext
        funext i
        apply Equiv.ext
        intro k
        apply (σ₀ i).symm.injective
        have hsl : slotType k = 0 ∨ slotType k = 1 ∨ slotType k = 2 :=
          match slotType k with
          | 0 => Or.inl rfl
          | 1 => Or.inr (Or.inl rfl)
          | 2 => Or.inr (Or.inr rfl)
        rcases hsl with hr | hr | hr
        · have hk : k ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
          fin_cases i
          · exact h00 k hk
          · have p1 := (hkey_prop σ₁ h1 0 k).2
            have p2 := (hkey_prop σ₂ h2 0 k).2
            rw [hr] at p1 p2; exact p1.trans ((h00 k hk).trans p2.symm)
          · exact h20 k hk
          · have p1 := (hkey_prop σ₁ h1 2 k).2
            have p2 := (hkey_prop σ₂ h2 2 k).2
            rw [hr] at p1 p2; exact p1.trans ((h20 k hk).trans p2.symm)
        · have hk : k ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
          fin_cases i
          · exact h01 k hk
          · exact h11 k hk
          · have p1 := (hkey_prop σ₁ h1 0 k).2
            have p2 := (hkey_prop σ₂ h2 0 k).2
            rw [hr] at p1 p2; exact p1.trans ((h01 k hk).trans p2.symm)
          · have p1 := (hkey_prop σ₁ h1 1 k).2
            have p2 := (hkey_prop σ₂ h2 1 k).2
            rw [hr] at p1 p2; exact p1.trans ((h11 k hk).trans p2.symm)
        · have hk : k ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
          fin_cases i
          · exact h02 k hk
          · exact h12 k hk
          · have p1 := (hkey_prop σ₁ h1 1 k).2
            have p2 := (hkey_prop σ₂ h2 1 k).2
            rw [hr] at p1 p2; exact p1.trans ((h12 k hk).trans p2.symm)
          · have p1 := (hkey_prop σ₁ h1 0 k).2
            have p2 := (hkey_prop σ₂ h2 0 k).2
            rw [hr] at p1 p2; exact p1.trans ((h02 k hk).trans p2.symm)
      have hle := Fintype.card_le_of_injective enc henc_inj
      simp only [Fintype.card_coe, FiberKey, Fintype.card_prod, Fintype.card_embedding_eq,
        Nat.descFactorial_self, hcard0, hcard1, hcard2] at hle
      calc (Finset.univ.filter (fun σ ↦ mkMatch σ = M)).card
        _ ≤ a.factorial * (a.factorial *
              (b.factorial * (b.factorial * (c.factorial * c.factorial)))) := hle
        _ = (a.factorial * b.factorial * c.factorial) ^ 2 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have htot : d.factorial ^ 4 ≤
      Fintype.card (PerfectBlockMatching (fun _ : Fin 4 ↦ d)) *
        (a.factorial * b.factorial * c.factorial) ^ 2 := by
    have hcard_dom : Fintype.card (Fin 4 → Equiv.Perm (Fin d)) = d.factorial ^ 4 := by
      simp [Fintype.card_pi, Fintype.card_perm]
    rw [← hcard_dom, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := mkMatch)
        (fun _ _ ↦ Finset.mem_univ _)]
    calc ∑ M : PerfectBlockMatching (fun _ : Fin 4 ↦ d),
          (Finset.univ.filter (fun σ ↦ mkMatch σ = M)).card
      _ ≤ ∑ _M : PerfectBlockMatching (fun _ : Fin 4 ↦ d),
            (a.factorial * b.factorial * c.factorial) ^ 2 :=
          Finset.sum_le_sum fun M _ ↦ hfiber_card M
      _ = Fintype.card (PerfectBlockMatching (fun _ : Fin 4 ↦ d)) *
            (a.factorial * b.factorial * c.factorial) ^ 2 := by
          simp
  have htotR : (d.factorial : ℝ) ^ 4 ≤
      (Fintype.card (PerfectBlockMatching (fun _ : Fin 4 ↦ d)) : ℝ) *
        ((a.factorial : ℝ) * (b.factorial : ℝ) * (c.factorial : ℝ)) ^ 2 := by
    exact_mod_cast htot
  rw [div_le_iff₀ (by positivity)]
  exact htotR

/-- **Four-block matching lower bound** (`app-star-graph.tex`, Lemma `lem:four-matchings`):
for every $d \in \mathbb{N}$,
$|\mathcal{M}(d, d, d, d)| \ge \frac{9^d}{(d + 1)^4} (d!)^2 \ge \frac{3^d}{(d + 1)^4} (d!)^2$. -/
theorem card_perfectBlockMatching_four_ge (d : ℕ) :
    ((3 : ℝ) ^ d / ((d : ℝ) + 1) ^ 4) * (d.factorial : ℝ) ^ 2 ≤
      (Fintype.card (PerfectBlockMatching (fun _ : Fin 4 ↦ d)) : ℝ) := by
  obtain ⟨a, b, c, habc, htri⟩ := trinomial_ge_of_balanced d
  have hcomb := card_perfectBlockMatching_four_ge_triple habc
  have hsq : ((3 : ℝ) ^ d / ((d : ℝ) + 1) ^ 2) ^ 2 ≤
      ((d.factorial : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ) * (c.factorial : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) htri 2
  have h3le9 : (3 : ℝ) ^ d ≤ ((3 : ℝ) ^ d) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  calc ((3 : ℝ) ^ d / ((d : ℝ) + 1) ^ 4) * (d.factorial : ℝ) ^ 2
    _ ≤ (((3 : ℝ) ^ d) ^ 2 / ((d : ℝ) + 1) ^ 4) * (d.factorial : ℝ) ^ 2 := by gcongr
    _ = ((3 : ℝ) ^ d / ((d : ℝ) + 1) ^ 2) ^ 2 * (d.factorial : ℝ) ^ 2 := by rw [div_pow]; ring
    _ ≤ ((d.factorial : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ) * (c.factorial : ℝ))) ^ 2 *
          (d.factorial : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = (d.factorial : ℝ) ^ 4 /
          (((a.factorial : ℝ) * (b.factorial : ℝ) * (c.factorial : ℝ)) ^ 2) := by rw [div_pow]; ring
    _ ≤ (Fintype.card (PerfectBlockMatching (fun _ : Fin 4 ↦ d)) : ℝ) := hcomb

end FourMatchings

end Papers.arxiv_2404_07881
