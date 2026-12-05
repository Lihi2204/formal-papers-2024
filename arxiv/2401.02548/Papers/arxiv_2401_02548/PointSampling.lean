module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi, Jacques Verstraete, "On the order of Erdős-Rogers functions", arXiv:2401.02548
(2024-01-04), https://arxiv.org/abs/2401.02548. Original paper copyright (c) 2024 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.Configuration.HermitianUnital
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Papers.arxiv_2401_02548.ProbTools

/-!
# Random Point Sampling on Classical Hermitian Unitals

This module formalizes Section 4.1 of Mubayi and Verstraete,
*On the order of Erdős–Rogers functions* (`arXiv:2401.02548`), constructing the randomly sampled
trace partial linear space $\mathcal{H} = \mathcal{H}_{a,q,s}$ from the classical Hermitian unital
$\mathcal{H}_q$, defining concurrent-line neighborhoods $X_p$ and high-degree points $P_X$, and
establishing the degree-sum lower bound (Lemma 3).

## Main declarations

* `Papers.arxiv_2401_02548.card_fans_containing_pair_le`: deterministic upper bound on the
  number of `(s + 1)`-fans containing two distinct lines in any finite partial linear space with
  bounded line sizes.
* `Papers.arxiv_2401_02548.exists_pointSample_hermitianUnital`: constructive point-subset
  realization of Lemma 2 on `HermitianUnitalPoint τ` via trace lines `traceLine P`.
* `Papers.arxiv_2401_02548.exists_sampledPartialLinearSpace`: Lemma 2
  returning a finite partial linear space `(P, L)` with properties (i)–(v).
* `Papers.arxiv_2401_02548.concurrentLines`, `Papers.arxiv_2401_02548.heavyPoints`,
  `Papers.arxiv_2401_02548.card_concurrentLines_sum_gt`: concurrent line subsets $X_p$, heavy
  point sets $P_{X, b}$, and Lemma 3.
* `Papers.arxiv_2401_02548.errata_lemma2_proof_factor_four_false`: refutation of the printed
  factor-of-$4$ step $4(2a\log q)^s \le (2a\log q)^s$ on line 294 of Lemma 2's proof.

## Source correspondence

* `ErdosRogers-revised.tex` (`arXiv:2401.02548`), Section 4.1:
  - Lemma 2 (`\label{sampleH}`, lines 258–295): `exists_pointSample_hermitianUnital`,
    `exists_sampledPartialLinearSpace`, `errata_lemma2_proof_factor_four_false`.
  - Definitions of $X_p$ and $P_X$ (lines 299–301): `concurrentLines`, `heavyPoints`.
  - Lemma 3 (`\label{b-bound}`, lines 305–317): `card_concurrentLines_sum_gt`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1): Lemma 2 holds verbatim, while line 294 of its
proof writes $4(2a\log q)^s \le (2a\log q)^s$ (`errata_lemma2_proof_factor_four_false`); bounding
sampled secant lines by $\frac{3}{2}a\log q$ (`\varepsilon = 1/2`) and unordered fan subsets via
`card_fans_containing_pair_le` gives $2(\frac{3}{2}a\log q)^s \le (2a\log q)^s$.
-/

@[expose] public section

namespace Papers.arxiv_2401_02548

open Configuration MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

/-! ### 1. Numerical estimates for Hermitian unital point sampling -/

section NumericalEstimates

private lemma five_hundred_twelve_lt_of_log_le {a q : ℕ} (ha : 128 ≤ a) (hq2 : 2 ≤ q)
    (hlog : (a : ℝ) * Real.log q ≤ q) : 512 < q := by
  have ha_real : (128 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hq2_real : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hlog_ge2 : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2_real
  have hq_ge89 : 89 ≤ q := by
    have hlt : (88 : ℝ) < q := by
      have : (88 : ℝ) < 128 * Real.log 2 := by linarith
      nlinarith
    exact_mod_cast hlt
  have h64_le : (64 : ℝ) ≤ q := by exact_mod_cast (by omega : 64 ≤ q)
  have hlog64 : (4.14 : ℝ) < Real.log q := by
    have h1 : Real.log 64 = (6 : ℝ) * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
    have h2 := Real.log_le_log (by norm_num) h64_le
    linarith
  have hlt529 : (529 : ℝ) < q := by
    have : (529 : ℝ) < 128 * 4.14 := by norm_num
    nlinarith [Real.log_pos (by linarith : (1 : ℝ) < q)]
  have h529 : 529 < q := by exact_mod_cast hlt529
  omega

private lemma sampling_prob_mem_Icc {a q : ℕ} (hq2 : 2 ≤ q)
    (hlog : (a : ℝ) * Real.log q ≤ q) :
    (a : ℝ) * Real.log q / (q + 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have hlog_pos : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hnum_nn : 0 ≤ (a : ℝ) * Real.log q := mul_nonneg (Nat.cast_nonneg a) hlog_pos
  have hden_pos : (0 : ℝ) < q + 1 := by positivity
  refine ⟨div_nonneg hnum_nn hden_pos.le, (div_le_one hden_pos).mpr ?_⟩
  linarith

private lemma point_tail_sum_lt_third {a q : ℕ} (ha : 128 ≤ a) (hq : 512 < q) :
    Real.exp (-((1 / 3 : ℝ) ^ 2 * ((a : ℝ) * ((q : ℝ) ^ 2 - q + 1) * Real.log q)) / 2) +
      Real.exp (-((1 : ℝ) ^ 2 * ((a : ℝ) * ((q : ℝ) ^ 2 - q + 1) * Real.log q)) / 4) <
      1 / 3 := by
  have ha_real : (128 : ℝ) ≤ a := by exact_mod_cast ha
  have hq_real : (512 : ℝ) < q := by exact_mod_cast hq
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log q := by
    have h2 : (2 : ℝ) ≤ q := by linarith
    have h1 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    linarith [Real.log_le_log (by norm_num) h2]
  have hquad : (q : ℝ) ^ 2 / 2 ≤ (q : ℝ) ^ 2 - q + 1 := by nlinarith
  have hq2_big : (262144 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hprod_ge : (128 : ℝ) * (262144 / 2) * (1 / 2) ≤
      (a : ℝ) * ((q : ℝ) ^ 2 - q + 1) * Real.log q := by
    have h1 : (262144 : ℝ) / 2 ≤ (q : ℝ) ^ 2 - q + 1 := by linarith
    have h2 : (128 : ℝ) * (262144 / 2) ≤ (a : ℝ) * ((q : ℝ) ^ 2 - q + 1) :=
      mul_le_mul ha_real h1 (by norm_num) (by positivity)
    exact mul_le_mul h2 hlog_ge (by norm_num) (by positivity)
  have hmu_ge : (18 : ℝ) ≤ ((1 / 3 : ℝ) ^ 2 *
      ((a : ℝ) * ((q : ℝ) ^ 2 - q + 1) * Real.log q)) / 2 := by linarith
  have hmu_ge2 : (18 : ℝ) ≤ ((1 : ℝ) ^ 2 *
      ((a : ℝ) * ((q : ℝ) ^ 2 - q + 1) * Real.log q)) / 4 := by linarith
  have hexp_bound : ∀ {x : ℝ}, 18 ≤ x → Real.exp (-x) < 1 / 6 := fun {x} hx ↦ by
    have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp3 : (7 : ℝ) < Real.exp 3 := by
      have : (Real.exp 1) ^ (3 : ℕ) = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [sq_nonneg (Real.exp 1)]
    have hle : Real.exp (-x) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-3) < 1 / 6 := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 3)]
      linarith
    exact hle.trans_lt h3
  have hb1 : Real.exp (-((1 / 3 : ℝ) ^ 2 * ((a : ℝ) * ((q : ℝ) ^ 2 - q + 1) * Real.log q)) / 2) <
      1 / 6 := by
    rw [neg_div]; exact hexp_bound hmu_ge
  have hb2 : Real.exp (-((1 : ℝ) ^ 2 * ((a : ℝ) * ((q : ℝ) ^ 2 - q + 1) * Real.log q)) / 4) <
      1 / 6 := by
    rw [neg_div]; exact hexp_bound hmu_ge2
  linarith

private lemma line_lower_tail_sum_lt_third {a q : ℕ} (ha : 128 ≤ a) (hq : 512 < q) :
    ((q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - q + 1)) *
        Real.exp (-((1 / 2 : ℝ) ^ 2 * ((a : ℝ) * Real.log q)) / 2) < 1 / 3 := by
  have ha_real : (128 : ℝ) ≤ a := by exact_mod_cast ha
  have hq_real : (512 : ℝ) < q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlog_pos : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * ((a : ℝ) * Real.log q)) / 2) ≤
      (q : ℝ) ^ (-16 : ℝ) := by
    have heq : (q : ℝ) ^ (-16 : ℝ) = Real.exp (-16 * Real.log q) := by
      rw [Real.rpow_def_of_pos hq_pos, mul_comm]
    rw [heq, Real.exp_le_exp]
    nlinarith
  have hcard_le : (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - q + 1) ≤ (q : ℝ) ^ 4 := by
    have : (q : ℝ) ^ 2 - q + 1 ≤ q ^ 2 := by linarith
    nlinarith [sq_nonneg (q : ℝ)]
  calc
    ((q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - q + 1)) *
        Real.exp (-((1 / 2 : ℝ) ^ 2 * ((a : ℝ) * Real.log q)) / 2)
      ≤ (q : ℝ) ^ 4 * (q : ℝ) ^ (-16 : ℝ) :=
        mul_le_mul hcard_le hexp_le (Real.exp_pos _).le (by positivity)
    _ = 1 / (q : ℝ) ^ 12 := by
        rw [← Real.rpow_natCast (q : ℝ) 4, ← Real.rpow_add hq_pos]
        norm_num
    _ < 1 / 3 := by
        rw [one_div_lt_one_div (by positivity) (by norm_num)]
        have h12 : (3 : ℝ) < (512 : ℝ) ^ 12 := by norm_num
        exact h12.trans (pow_lt_pow_left₀ hq_real (by norm_num) (by norm_num))

private lemma line_upper_tail_sum_lt_third {a q : ℕ} (ha : 128 ≤ a) (hq : 512 < q) :
    ((q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - q + 1)) *
        Real.exp (-((1 / 2 : ℝ) ^ 2 * ((a : ℝ) * Real.log q)) / 4) < 1 / 3 := by
  have ha_real : (128 : ℝ) ≤ a := by exact_mod_cast ha
  have hq_real : (512 : ℝ) < q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlog_pos : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * ((a : ℝ) * Real.log q)) / 4) ≤
      (q : ℝ) ^ (-8 : ℝ) := by
    have heq : (q : ℝ) ^ (-8 : ℝ) = Real.exp (-8 * Real.log q) := by
      rw [Real.rpow_def_of_pos hq_pos, mul_comm]
    rw [heq, Real.exp_le_exp]
    nlinarith
  have hcard_le : (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - q + 1) ≤ (q : ℝ) ^ 4 := by
    have : (q : ℝ) ^ 2 - q + 1 ≤ q ^ 2 := by linarith
    nlinarith [sq_nonneg (q : ℝ)]
  calc
    ((q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - q + 1)) *
        Real.exp (-((1 / 2 : ℝ) ^ 2 * ((a : ℝ) * Real.log q)) / 4)
      ≤ (q : ℝ) ^ 4 * (q : ℝ) ^ (-8 : ℝ) :=
        mul_le_mul hcard_le hexp_le (Real.exp_pos _).le (by positivity)
    _ = 1 / (q : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast (q : ℝ) 4, ← Real.rpow_add hq_pos]
        norm_num
    _ < 1 / 3 := by
        rw [one_div_lt_one_div (by positivity) (by norm_num)]
        have h4 : (3 : ℝ) < (512 : ℝ) ^ 4 := by norm_num
        exact h4.trans (pow_lt_pow_left₀ hq_real (by norm_num) (by norm_num))

end NumericalEstimates

/-! ### 2. Deterministic $(s + 1)$-fan counting bound -/

section FanCounting

private lemma choose_sub_one_le_pow_div_two {s n : ℕ} (hs : 3 ≤ s) :
    (n.choose (s - 1) : ℝ) ≤ (n : ℝ) ^ (s - 1) / 2 := by
  have h := Nat.choose_le_pow_div (α := ℝ) (s - 1) n
  have hfac : (2 : ℝ) ≤ (Nat.factorial (s - 1) : ℝ) := by
    exact_mod_cast (show 2 ≤ Nat.factorial (s - 1) by
      calc 2 = Nat.factorial 2 := by decide
        _ ≤ Nat.factorial (s - 1) := Nat.factorial_le (by omega))
  exact h.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hfac)

private lemma choose_sub_two_le_pow {s n : ℕ} :
    (n.choose (s - 2) : ℝ) ≤ (n : ℝ) ^ (s - 2) := by
  exact_mod_cast Nat.choose_le_pow n (s - 2)

private noncomputable def traceOn {P L : Type*} [Membership P L] [Fintype P]
    (l : L) (rem : Finset L) : Finset P := by
  classical exact Finset.univ.filter (fun q ↦ q ∈ l ∧ ∃ l' ∈ rem, q ∈ l')

private lemma mem_traceOn_iff {P L : Type*} [Membership P L] [Fintype P]
    {l : L} {rem : Finset L} {q : P} :
    q ∈ traceOn l rem ↔ q ∈ l ∧ ∃ l' ∈ rem, q ∈ l' := by
  classical simp [traceOn]

private lemma card_traceOn_eq_of_concurrent {P L : Type*} [Membership P L] [PartialLinear P L]
    [Fintype P] {l₀ : L} {c : P} (hc₀ : c ∉ l₀) {rem : Finset L}
    (hrem_c : ∀ l ∈ rem, c ∈ l)
    (hrem_inter : ∀ l ∈ rem, ∃ q : P, q ∈ l₀ ∧ q ∈ l) :
    (traceOn l₀ rem).card = rem.card := by
  classical
  refine Finset.card_bij
    (fun q hq ↦ Classical.choose (mem_traceOn_iff.mp hq).2)
    (fun q hq ↦ (Classical.choose_spec (mem_traceOn_iff.mp hq).2).1)
    (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
    (fun l hl ↦ ?_)
  · set hl₁ := (mem_traceOn_iff.mp hq₁).2
    set hl₂ := (mem_traceOn_iff.mp hq₂).2
    have h1 := Classical.choose_spec hl₁
    have h2 := Classical.choose_spec hl₂
    have hlne : Classical.choose hl₁ ≠ l₀ := fun h ↦ hc₀ (h ▸ hrem_c _ h1.1)
    exact PartialLinear.eq_of_ne_line hlne h1.2 (heq ▸ h2.2)
      (mem_traceOn_iff.mp hq₁).1 (mem_traceOn_iff.mp hq₂).1
  · obtain ⟨q, hql₀, hql⟩ := hrem_inter l hl
    have hq_mem : q ∈ traceOn l₀ rem := mem_traceOn_iff.mpr ⟨hql₀, l, hl, hql⟩
    refine ⟨q, hq_mem, ?_⟩
    set l' := Classical.choose (mem_traceOn_iff.mp hq_mem).2
    have hl'_spec := Classical.choose_spec (mem_traceOn_iff.mp hq_mem).2
    have hqc : q ≠ c := fun h ↦ hc₀ (h ▸ hql₀)
    exact PartialLinear.eq_of_ne_point hqc hl'_spec.2 (hrem_c l' hl'_spec.1) hql (hrem_c l hl)

private lemma subset_of_traceOn_subset {P L : Type*} [Membership P L] [PartialLinear P L]
    [Fintype P] {l₀ : L} {c : P} (hc₀ : c ∉ l₀) {A B : Finset L}
    (hA_c : ∀ l ∈ A, c ∈ l) (hB_c : ∀ l ∈ B, c ∈ l)
    (hA_inter : ∀ l ∈ A, ∃ q : P, q ∈ l₀ ∧ q ∈ l)
    (hsub : traceOn l₀ A ⊆ traceOn l₀ B) : A ⊆ B := by
  intro l hlA
  obtain ⟨q, hql₀, hql⟩ := hA_inter l hlA
  have hqB := mem_traceOn_iff.mp (hsub (mem_traceOn_iff.mpr ⟨hql₀, l, hlA, hql⟩))
  obtain ⟨l', hl'B, hql'⟩ := hqB.2
  have hqc : q ≠ c := fun h ↦ hc₀ (h ▸ hql₀)
  have heq : l = l' := PartialLinear.eq_of_ne_point hqc hql (hA_c l hlA) hql' (hB_c l' hl'B)
  exact heq ▸ hl'B

private lemma card_fans_nonCenter_pair_le {P L : Type*} [Membership P L] [PartialLinear P L]
    [Finite P] [Finite L] {s : ℕ} (hs : 3 ≤ s) {m : ℝ} (hm : 0 ≤ m)
    (hline : ∀ l : L, (pointCount P l : ℝ) ≤ m)
    {Fans : Finset (Finset L)} (hFans : ∀ F ∈ Fans, IsFan P (s + 1) F)
    {a b : L} (hab : a ≠ b) (haF : ∀ F ∈ Fans, a ∈ F) (hbF : ∀ F ∈ Fans, b ∈ F)
    {p₀ : P} (hpa : p₀ ∈ a) (hpb : p₀ ∈ b) :
    (Nat.card {F : Finset L // F ∈ Fans ∧ ∃ c : P, c ∉ a ∧ ∀ l ∈ F, l ≠ a → c ∈ l} : ℝ) ≤
      m ^ s / 2 := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  let ptsOn : L → Finset P := fun l ↦ Finset.univ.filter (· ∈ l)
  have hpts_card : ∀ l : L, (ptsOn l).card ≤ Nat.floor m := fun l ↦ by
    have hpt : (ptsOn l).card = pointCount P l := by
      rw [pointCount, Nat.card_eq_fintype_card,
        Fintype.card_of_subtype (ptsOn l) (fun _ ↦ by simp [ptsOn])]
    exact Nat.le_floor (hpt ▸ hline l)
  let Fa := Fans.filter (fun F ↦ ∃ c : P, c ∉ a ∧ ∀ l ∈ F, l ≠ a → c ∈ l)
  have hcard_eq : Nat.card {F : Finset L // F ∈ Fans ∧ ∃ c : P, c ∉ a ∧ ∀ l ∈ F, l ≠ a → c ∈ l} =
      Fa.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype Fa (fun _ ↦ by simp [Fa])]
  let Cand₂ : Finset (P × Finset P) :=
    ((ptsOn b).erase p₀).biUnion fun c ↦
      (((ptsOn a).erase p₀).powersetCard (s - 1)).image fun T ↦ (c, T)
  have hCand₂_card : Cand₂.card ≤ (Nat.floor m - 1) * (Nat.floor m - 1).choose (s - 1) := by
    refine Finset.card_biUnion_le.trans ?_
    have hc : ∀ c ∈ (ptsOn b).erase p₀,
        ((((ptsOn a).erase p₀).powersetCard (s - 1)).image fun T ↦ (c, T)).card ≤
          (Nat.floor m - 1).choose (s - 1) := fun c _ ↦ by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_powersetCard]
      refine Nat.choose_le_choose (s - 1) ?_
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩)]
      exact Nat.sub_le_sub_right (hpts_card a) 1
    refine (Finset.sum_le_sum hc).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpb⟩)]
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hpts_card b) 1)
  let mapF : Finset L → P × Finset P := fun F ↦
    if hF : F ∈ Fa then (Classical.choose (Finset.mem_filter.mp hF).2,
      traceOn a ((F.erase a).erase b))
    else (p₀, ∅)
  have hFa_inj : Fa.card ≤ Cand₂.card := by
    refine Finset.card_le_card_of_injOn mapF ?_ ?_
    · intro F hF
      have hFm := Finset.mem_coe.mp hF
      have hF' := Finset.mem_filter.mp hFm
      have hc := hF'.2
      let c := Classical.choose hc
      have hc_spec := Classical.choose_spec hc
      have hfan := isFan_iff.mp (hFans F hF'.1)
      have hcb : c ∈ b := hc_spec.2 b (hbF F hF'.1) hab.symm
      have hcp₀ : c ≠ p₀ := fun h ↦ hc_spec.1 (by dsimp only [c] at h; rw [h]; exact hpa)
      have hrem_c : ∀ l ∈ (F.erase a).erase b, c ∈ l := fun l hl ↦
        hc_spec.2 l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))
      have hrem_inter : ∀ l ∈ (F.erase a).erase b, ∃ q : P, q ∈ a ∧ q ∈ l := fun l hl ↦
        hfan.2.2.1 a (haF F hF'.1) l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)).symm
      have hT_sub : traceOn a ((F.erase a).erase b) ⊆ (ptsOn a).erase p₀ := by
        intro q hq
        obtain ⟨hqa, l, hl, hql⟩ := mem_traceOn_iff.mp hq
        have hqp₀ : q ≠ p₀ := fun heq ↦ by
          have hlb : l ≠ b := Finset.ne_of_mem_erase hl
          exact hlb (PartialLinear.eq_of_ne_point hcp₀ (hrem_c l hl) (heq ▸ hql) hcb hpb)
        exact Finset.mem_erase.mpr ⟨hqp₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqa⟩⟩
      have hT_card : (traceOn a ((F.erase a).erase b)).card = s - 1 := by
        rw [card_traceOn_eq_of_concurrent hc_spec.1 hrem_c hrem_inter]
        have h1 : (F.erase a).card = s := by
          rw [Finset.card_erase_of_mem (haF F hF'.1), hfan.2.1, Nat.add_sub_cancel]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbF F hF'.1⟩), h1]
      dsimp only [mapF]
      simp only [hFm, ↓reduceDIte]
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_erase.mpr
        ⟨hcp₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩⟩,
        Finset.mem_image.mpr ⟨_, Finset.mem_powersetCard.mpr ⟨hT_sub, hT_card⟩, rfl⟩⟩
    · intro F hF F' hF' heq
      have hFm := Finset.mem_coe.mp hF
      have hF'm := Finset.mem_coe.mp hF'
      dsimp only [mapF] at heq
      simp only [hFm, hF'm, ↓reduceDIte] at heq
      have hc_eq := (Prod.mk.inj heq).1
      have hT_eq := (Prod.mk.inj heq).2
      have hF1 := (Finset.mem_filter.mp hFm).1
      have hF1' := (Finset.mem_filter.mp hF'm).1
      have hcF := Classical.choose_spec (Finset.mem_filter.mp hFm).2
      have hcF' := Classical.choose_spec (Finset.mem_filter.mp hF'm).2
      have hsub_dir : ∀ {A B : Finset L}, A ∈ Fans → B ∈ Fans →
          ∀ {c₀ : P}, c₀ ∉ a → (∀ l ∈ A, l ≠ a → c₀ ∈ l) → (∀ l ∈ B, l ≠ a → c₀ ∈ l) →
          traceOn a ((A.erase a).erase b) ⊆ traceOn a ((B.erase a).erase b) → A ⊆ B := by
        intro A B hA hB c₀ hc₀ hcA hcB hTsub
        have hsub_rem := subset_of_traceOn_subset hc₀
          (fun l hl ↦ hcA l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)))
          (fun l hl ↦ hcB l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)))
          (fun l hl ↦ (isFan_iff.mp (hFans A hA)).2.2.1 a (haF A hA) l
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)).symm)
          hTsub
        intro l hlA
        by_cases hla : l = a
        · exact hla ▸ haF B hB
        by_cases hlb : l = b
        · exact hlb ▸ hbF B hB
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
          (hsub_rem (Finset.mem_erase.mpr ⟨hlb, Finset.mem_erase.mpr ⟨hla, hlA⟩⟩)))
      exact Finset.Subset.antisymm
        (hsub_dir hF1 hF1' hcF.1 hcF.2 (hc_eq ▸ hcF'.2) (le_of_eq hT_eq))
        (hsub_dir hF1' hF1 (hc_eq ▸ hcF'.1) (hc_eq ▸ hcF'.2) hcF.2 (le_of_eq hT_eq.symm))
  have hfloor_le : (Nat.floor m : ℝ) ≤ m := Nat.floor_le hm
  have hnat_cast : (Fa.card : ℝ) ≤
      ((Nat.floor m - 1 : ℕ) : ℝ) * ((Nat.floor m - 1).choose (s - 1) : ℝ) := by
    have hle : Fa.card ≤ (Nat.floor m - 1) * (Nat.floor m - 1).choose (s - 1) :=
      hFa_inj.trans hCand₂_card
    have := (Nat.cast_le (α := ℝ)).mpr hle
    simpa [Nat.cast_mul] using this
  rw [hcard_eq]
  refine hnat_cast.trans ?_
  have hm1 : ((Nat.floor m - 1 : ℕ) : ℝ) ≤ m :=
    le_trans (by exact_mod_cast Nat.sub_le (Nat.floor m) 1) hfloor_le
  have hch : ((Nat.floor m - 1).choose (s - 1) : ℝ) ≤ m ^ (s - 1) / 2 :=
    (choose_sub_one_le_pow_div_two hs).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm1 _) (by norm_num))
  calc
    ((Nat.floor m - 1 : ℕ) : ℝ) * ((Nat.floor m - 1).choose (s - 1) : ℝ)
      ≤ m * (m ^ (s - 1) / 2) := mul_le_mul hm1 hch (Nat.cast_nonneg _) hm
    _ = m ^ s / 2 := by rw [mul_div_assoc', ← pow_succ', show s - 1 + 1 = s by omega]

private lemma candCenterFans_card_le {P L : Type*} [Membership P L]
    [DecidableEq P]
    [∀ qpair : P × P, Decidable (∃ l₀ : L, qpair.1 ∈ l₀ ∧ qpair.2 ∈ l₀)]
    (ptsOn : L → Finset P) {m : ℝ} (hpts_all : ∀ l : L, ∀ p : P, p ∈ ptsOn l ↔ p ∈ l)
    (hpts_card : ∀ l : L, (ptsOn l).card ≤ Nat.floor m) {l₁ l₂ : L} {p₀ : P}
    (hp₀₁ : p₀ ∈ l₁) (hp₀₂ : p₀ ∈ l₂) (hp₀_uniq : ∀ q : P, q ∈ l₁ → q ∈ l₂ → q = p₀) (s : ℕ) :
    ((((ptsOn l₁).erase p₀) ×ˢ ((ptsOn l₂).erase p₀)).biUnion fun qpair ↦
      if hline0 : ∃ l₀ : L, qpair.1 ∈ l₀ ∧ qpair.2 ∈ l₀ then
        let l₀ := Classical.choose hline0
        ((((ptsOn l₀).erase qpair.1).erase qpair.2).powersetCard (s - 2)).image
          fun T ↦ (qpair.1, qpair.2, T)
      else ∅).card ≤ (Nat.floor m - 1) ^ 2 * (Nat.floor m - 2).choose (s - 2) := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  have hpair : ∀ qpair ∈ ((ptsOn l₁).erase p₀) ×ˢ ((ptsOn l₂).erase p₀),
      (if hline0 : ∃ l₀ : L, qpair.1 ∈ l₀ ∧ qpair.2 ∈ l₀ then
        let l₀ := Classical.choose hline0
        ((((ptsOn l₀).erase qpair.1).erase qpair.2).powersetCard (s - 2)).image
          fun T ↦ (qpair.1, qpair.2, T)
      else ∅).card ≤ (Nat.floor m - 2).choose (s - 2) := by
    intro qpair hqp
    split_ifs with hline0
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_powersetCard]
      refine Nat.choose_le_choose (s - 2) ?_
      have hq12 : qpair.1 ≠ qpair.2 := fun heq ↦ by
        have hm1 := Finset.mem_erase.mp (Finset.mem_product.mp hqp).1
        have hm2 := Finset.mem_erase.mp (Finset.mem_product.mp hqp).2
        exact hm1.1 (hp₀_uniq qpair.1 ((hpts_all l₁ _).mp hm1.2) (heq ▸ (hpts_all l₂ _).mp hm2.2))
      have hq1l₀ : qpair.1 ∈ ptsOn (Classical.choose hline0) :=
        (hpts_all _ _).mpr (Classical.choose_spec hline0).1
      have hq2l₀ : qpair.2 ∈ ptsOn (Classical.choose hline0) :=
        (hpts_all _ _).mpr (Classical.choose_spec hline0).2
      have hc1 := Finset.card_erase_of_mem hq1l₀
      have hc2 := Finset.card_erase_of_mem (s := (ptsOn (Classical.choose hline0)).erase qpair.1)
        (Finset.mem_erase.mpr ⟨hq12.symm, hq2l₀⟩)
      have hle := hpts_card (Classical.choose hline0)
      omega
    · simp
  refine (Finset.sum_le_sum hpair).trans ?_
  rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
  have h1 : ((ptsOn l₁).erase p₀).card ≤ Nat.floor m - 1 := by
    rw [Finset.card_erase_of_mem ((hpts_all l₁ p₀).mpr hp₀₁)]
    exact Nat.sub_le_sub_right (hpts_card l₁) 1
  have h2 : ((ptsOn l₂).erase p₀).card ≤ Nat.floor m - 1 := by
    rw [Finset.card_erase_of_mem ((hpts_all l₂ p₀).mpr hp₀₂)]
    exact Nat.sub_le_sub_right (hpts_card l₂) 1
  exact Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.mul_le_mul h1 h2)

private lemma card_fans_center_pair_le {P L : Type*} [Membership P L] [PartialLinear P L]
    [Finite P] [Finite L] {s : ℕ} (hs : 3 ≤ s) {m : ℝ} (hm : 0 ≤ m)
    (hline : ∀ l : L, (pointCount P l : ℝ) ≤ m)
    {Fans : Finset (Finset L)} (hFans_fan : ∀ F ∈ Fans, IsFan P (s + 1) F)
    {l₁ l₂ : L} (hl₁₂ : l₁ ≠ l₂) (hFans_1 : ∀ F ∈ Fans, l₁ ∈ F) (hFans_2 : ∀ F ∈ Fans, l₂ ∈ F)
    {p₀ : P} (hp₀₁ : p₀ ∈ l₁) (hp₀₂ : p₀ ∈ l₂) :
    (Nat.card {F : Finset L // F ∈ Fans ∧
      ∃ l₀ ∈ F, l₀ ≠ l₁ ∧ l₀ ≠ l₂ ∧ p₀ ∉ l₀ ∧ ∀ l ∈ F, l ≠ l₀ → p₀ ∈ l} : ℝ) ≤ m ^ s := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  let ptsOn : L → Finset P := fun l ↦ Finset.univ.filter (· ∈ l)
  have hpts_all : ∀ l : L, ∀ p : P, p ∈ ptsOn l ↔ p ∈ l := fun _ _ ↦ by simp [ptsOn]
  have hpts_card : ∀ l : L, (ptsOn l).card ≤ Nat.floor m := fun l ↦ by
    have hpt : (ptsOn l).card = pointCount P l := by
      rw [pointCount, Nat.card_eq_fintype_card,
        Fintype.card_of_subtype (ptsOn l) (fun _ ↦ by simp [ptsOn])]
    exact Nat.le_floor (hpt ▸ hline l)
  have hp₀_uniq : ∀ q : P, q ∈ l₁ → q ∈ l₂ → q = p₀ := fun q hq₁ hq₂ ↦
    PartialLinear.eq_of_ne_line hl₁₂ hq₁ hp₀₁ hq₂ hp₀₂
  let F_c : Finset (Finset L) :=
    Fans.filter fun F ↦ ∃ l₀ ∈ F, l₀ ≠ l₁ ∧ l₀ ≠ l₂ ∧ p₀ ∉ l₀ ∧ ∀ l ∈ F, l ≠ l₀ → p₀ ∈ l
  have hcard_eq : Nat.card {F : Finset L // F ∈ Fans ∧
      ∃ l₀ ∈ F, l₀ ≠ l₁ ∧ l₀ ≠ l₂ ∧ p₀ ∉ l₀ ∧ ∀ l ∈ F, l ≠ l₀ → p₀ ∈ l} = F_c.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype F_c (fun _ ↦ by simp [F_c])]
  let Cand₁ : Finset (P × P × Finset P) :=
    (((ptsOn l₁).erase p₀) ×ˢ ((ptsOn l₂).erase p₀)).biUnion fun qpair ↦
      if hline0 : ∃ l₀ : L, qpair.1 ∈ l₀ ∧ qpair.2 ∈ l₀ then
        let l₀ := Classical.choose hline0
        ((((ptsOn l₀).erase qpair.1).erase qpair.2).powersetCard (s - 2)).image
          fun T ↦ (qpair.1, qpair.2, T)
      else ∅
  have hCand₁_card : Cand₁.card ≤ (Nat.floor m - 1) ^ 2 * (Nat.floor m - 2).choose (s - 2) :=
    candCenterFans_card_le ptsOn hpts_all hpts_card hp₀₁ hp₀₂ hp₀_uniq s
  let mapF : Finset L → P × P × Finset P := fun F ↦
    if hF : F ∈ F_c then
      let hl₀ := (Finset.mem_filter.mp hF).2
      let l₀ := Classical.choose hl₀
      let hl₀_spec := Classical.choose_spec hl₀
      let hF1 := (Finset.mem_filter.mp hF).1
      let hfan := isFan_iff.mp (hFans_fan F hF1)
      let q₁ := Classical.choose (hfan.2.2.1 l₀ hl₀_spec.1 l₁ (hFans_1 F hF1) hl₀_spec.2.1)
      let q₂ := Classical.choose (hfan.2.2.1 l₀ hl₀_spec.1 l₂ (hFans_2 F hF1) hl₀_spec.2.2.1)
      (q₁, q₂, traceOn l₀ (((F.erase l₁).erase l₂).erase l₀))
    else (p₀, p₀, ∅)
  have hFc_inj : F_c.card ≤ Cand₁.card := by
    refine Finset.card_le_card_of_injOn mapF ?_ ?_
    · intro F hF
      have hFm := Finset.mem_coe.mp hF
      have hl₀ := (Finset.mem_filter.mp hFm).2
      have hl₀_spec := Classical.choose_spec hl₀
      have hF1 := (Finset.mem_filter.mp hFm).1
      have hfan := isFan_iff.mp (hFans_fan F hF1)
      have hq₁ := hfan.2.2.1 (Classical.choose hl₀) hl₀_spec.1 l₁ (hFans_1 F hF1) hl₀_spec.2.1
      have hq₂ := hfan.2.2.1 (Classical.choose hl₀) hl₀_spec.1 l₂ (hFans_2 F hF1) hl₀_spec.2.2.1
      have hq₁_spec := Classical.choose_spec hq₁
      have hq₂_spec := Classical.choose_spec hq₂
      have hq₁_ne : Classical.choose hq₁ ≠ p₀ := fun h ↦
        hl₀_spec.2.2.2.1 (by have hm := hq₁_spec.1; rw [h] at hm; exact hm)
      have hq₂_ne : Classical.choose hq₂ ≠ p₀ := fun h ↦
        hl₀_spec.2.2.2.1 (by have hm := hq₂_spec.1; rw [h] at hm; exact hm)
      have hqp_mem : (Classical.choose hq₁, Classical.choose hq₂) ∈
          ((ptsOn l₁).erase p₀) ×ˢ ((ptsOn l₂).erase p₀) :=
        Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hq₁_ne, (hpts_all l₁ _).mpr hq₁_spec.2⟩,
           Finset.mem_erase.mpr ⟨hq₂_ne, (hpts_all l₂ _).mpr hq₂_spec.2⟩⟩
      have hex_line : ∃ l₀' : L, Classical.choose hq₁ ∈ l₀' ∧ Classical.choose hq₂ ∈ l₀' :=
        ⟨Classical.choose hl₀, hq₁_spec.1, hq₂_spec.1⟩
      have hq₁₂ : Classical.choose hq₁ ≠ Classical.choose hq₂ := fun heq ↦
        hq₁_ne (hp₀_uniq (Classical.choose hq₁) hq₁_spec.2 (heq ▸ hq₂_spec.2))
      have hl₀_eq : Classical.choose hex_line = Classical.choose hl₀ :=
        PartialLinear.eq_of_ne_point hq₁₂ (Classical.choose_spec hex_line).1
          (Classical.choose_spec hex_line).2 hq₁_spec.1 hq₂_spec.1
      let rem := ((F.erase l₁).erase l₂).erase (Classical.choose hl₀)
      have hrem_p₀ : ∀ l ∈ rem, p₀ ∈ l := fun l hl ↦
        hl₀_spec.2.2.2.2 l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
          (Finset.mem_of_mem_erase hl))) (Finset.ne_of_mem_erase hl)
      have hrem_inter : ∀ l ∈ rem, ∃ q : P, q ∈ Classical.choose hl₀ ∧ q ∈ l := fun l hl ↦
        hfan.2.2.1 (Classical.choose hl₀) hl₀_spec.1 l (Finset.mem_of_mem_erase
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)))
          (Finset.ne_of_mem_erase hl).symm
      have hT_sub : traceOn (Classical.choose hl₀) rem ⊆
          ((ptsOn (Classical.choose hl₀)).erase (Classical.choose hq₁)).erase
            (Classical.choose hq₂) := by
        intro q hq
        obtain ⟨hql₀, l, hl, hql⟩ := mem_traceOn_iff.mp hq
        have hp₀l : p₀ ∈ l := hrem_p₀ l hl
        have hll₁ : l ≠ l₁ :=
          Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))
        have hll₂ : l ≠ l₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
        have hqq₁ : q ≠ Classical.choose hq₁ := fun heq ↦
          hll₁ (PartialLinear.eq_of_ne_point hq₁_ne (heq ▸ hql) hp₀l hq₁_spec.2 hp₀₁)
        have hqq₂ : q ≠ Classical.choose hq₂ := fun heq ↦
          hll₂ (PartialLinear.eq_of_ne_point hq₂_ne (heq ▸ hql) hp₀l hq₂_spec.2 hp₀₂)
        exact Finset.mem_erase.mpr ⟨hqq₂, Finset.mem_erase.mpr ⟨hqq₁, (hpts_all _ _).mpr hql₀⟩⟩
      have hT_card : (traceOn (Classical.choose hl₀) rem).card = s - 2 := by
        rw [card_traceOn_eq_of_concurrent hl₀_spec.2.2.2.1 hrem_p₀ hrem_inter]
        have h1 : (F.erase l₁).card = s := by
          rw [Finset.card_erase_of_mem (hFans_1 F hF1), hfan.2.1, Nat.add_sub_cancel]
        have h2 : ((F.erase l₁).erase l₂).card = s - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hl₁₂.symm, hFans_2 F hF1⟩), h1]
        have hl₀_mem : Classical.choose hl₀ ∈ (F.erase l₁).erase l₂ :=
          Finset.mem_erase.mpr ⟨hl₀_spec.2.2.1, Finset.mem_erase.mpr ⟨hl₀_spec.2.1, hl₀_spec.1⟩⟩
        rw [show rem = ((F.erase l₁).erase l₂).erase (Classical.choose hl₀) from rfl,
          Finset.card_erase_of_mem hl₀_mem, h2]; omega
      dsimp only [mapF]; simp only [hFm, ↓reduceDIte]
      refine Finset.mem_biUnion.mpr ⟨(Classical.choose hq₁, Classical.choose hq₂), hqp_mem, ?_⟩
      simp only [hex_line, ↓reduceDIte, hl₀_eq]
      exact Finset.mem_image.mpr ⟨traceOn (Classical.choose hl₀) rem,
        Finset.mem_powersetCard.mpr ⟨hT_sub, hT_card⟩, rfl⟩
    · intro F hF F' hF' heq
      have hFm := Finset.mem_coe.mp hF; have hF'm := Finset.mem_coe.mp hF'
      dsimp only [mapF] at heq; simp only [hFm, hF'm, ↓reduceDIte] at heq
      have hl₀ := (Finset.mem_filter.mp hFm).2; have hl₀' := (Finset.mem_filter.mp hF'm).2
      have hl₀_spec := Classical.choose_spec hl₀; have hl₀'_spec := Classical.choose_spec hl₀'
      have hF1 := (Finset.mem_filter.mp hFm).1; have hF1' := (Finset.mem_filter.mp hF'm).1
      have hfan := isFan_iff.mp (hFans_fan F hF1); have hfan' := isFan_iff.mp (hFans_fan F' hF1')
      have hq₁ := hfan.2.2.1 (Classical.choose hl₀) hl₀_spec.1 l₁ (hFans_1 F hF1) hl₀_spec.2.1
      have hq₂ := hfan.2.2.1 (Classical.choose hl₀) hl₀_spec.1 l₂ (hFans_2 F hF1) hl₀_spec.2.2.1
      have hq₁' := hfan'.2.2.1 (Classical.choose hl₀') hl₀'_spec.1 l₁ (hFans_1 F' hF1')
        hl₀'_spec.2.1
      have hq₂' := hfan'.2.2.1 (Classical.choose hl₀') hl₀'_spec.1 l₂ (hFans_2 F' hF1')
        hl₀'_spec.2.2.1
      have hq₁_eq := (Prod.mk.inj heq).1; have hq₂_eq := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have hT_eq := (Prod.mk.inj (Prod.mk.inj heq).2).2
      have hq₁_spec := Classical.choose_spec hq₁; have hq₂_spec := Classical.choose_spec hq₂
      have hq₁'_spec := Classical.choose_spec hq₁'; have hq₂'_spec := Classical.choose_spec hq₂'
      have hq₁_ne : Classical.choose hq₁ ≠ p₀ := fun h ↦
        hl₀_spec.2.2.2.1 (by have hm := hq₁_spec.1; rw [h] at hm; exact hm)
      have hq₁₂ : Classical.choose hq₁ ≠ Classical.choose hq₂ := fun h ↦
        hq₁_ne (hp₀_uniq (Classical.choose hq₁) hq₁_spec.2 (h ▸ hq₂_spec.2))
      have hl₀_eq : Classical.choose hl₀ = Classical.choose hl₀' :=
        PartialLinear.eq_of_ne_point hq₁₂ hq₁_spec.1 hq₂_spec.1
          (hq₁_eq ▸ hq₁'_spec.1) (hq₂_eq ▸ hq₂'_spec.1)
      have hsub_dir : ∀ {A B : Finset L} (hA : A ∈ Fans) (hB : B ∈ Fans) {l₀A l₀B : L}
          (hl₀A : l₀A ∈ A ∧ l₀A ≠ l₁ ∧ l₀A ≠ l₂ ∧ p₀ ∉ l₀A ∧ ∀ l ∈ A, l ≠ l₀A → p₀ ∈ l)
          (hl₀B : l₀B ∈ B ∧ l₀B ≠ l₁ ∧ l₀B ≠ l₂ ∧ p₀ ∉ l₀B ∧ ∀ l ∈ B, l ≠ l₀B → p₀ ∈ l),
          l₀A = l₀B → traceOn l₀A (((A.erase l₁).erase l₂).erase l₀A) ⊆
            traceOn l₀B (((B.erase l₁).erase l₂).erase l₀B) → A ⊆ B := by
        rintro A B hA hB l₀A _ hl₀A hl₀B rfl hTsub
        have hsub_rem := subset_of_traceOn_subset hl₀A.2.2.2.1
          (fun l hl ↦ hl₀A.2.2.2.2 l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
            (Finset.mem_of_mem_erase hl))) (Finset.ne_of_mem_erase hl))
          (fun l hl ↦ hl₀B.2.2.2.2 l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
            (Finset.mem_of_mem_erase hl))) (Finset.ne_of_mem_erase hl))
          (fun l hl ↦ (isFan_iff.mp (hFans_fan A hA)).2.2.1 l₀A hl₀A.1 l
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)))
            (Finset.ne_of_mem_erase hl).symm) hTsub
        intro l hlA
        by_cases hl1 : l = l₁; · exact hl1 ▸ hFans_1 B hB
        by_cases hl2 : l = l₂; · exact hl2 ▸ hFans_2 B hB
        by_cases hl0 : l = l₀A; · exact hl0 ▸ hl₀B.1
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
          (hsub_rem (Finset.mem_erase.mpr ⟨hl0, Finset.mem_erase.mpr ⟨hl2,
            Finset.mem_erase.mpr ⟨hl1, hlA⟩⟩⟩))))
      exact Finset.Subset.antisymm
        (hsub_dir hF1 hF1' hl₀_spec hl₀'_spec hl₀_eq (le_of_eq hT_eq))
        (hsub_dir hF1' hF1 hl₀'_spec hl₀_spec hl₀_eq.symm (le_of_eq hT_eq.symm))
  have hfloor_le : (Nat.floor m : ℝ) ≤ m := Nat.floor_le hm
  have hnat_bound : (F_c.card : ℝ) ≤
      ((Nat.floor m - 1 : ℕ) : ℝ) ^ 2 * ((Nat.floor m - 2).choose (s - 2) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr (hFc_inj.trans hCand₁_card)
    simpa [Nat.cast_mul, Nat.cast_pow] using this
  rw [hcard_eq]
  refine hnat_bound.trans ?_
  have hm1 : ((Nat.floor m - 1 : ℕ) : ℝ) ≤ m :=
    le_trans (by exact_mod_cast Nat.sub_le (Nat.floor m) 1) hfloor_le
  have hm2 : ((Nat.floor m - 2 : ℕ) : ℝ) ≤ m :=
    le_trans (by exact_mod_cast Nat.sub_le (Nat.floor m) 2) hfloor_le
  have hch : ((Nat.floor m - 2).choose (s - 2) : ℝ) ≤ m ^ (s - 2) :=
    choose_sub_two_le_pow.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hm2 _)
  calc
    ((Nat.floor m - 1 : ℕ) : ℝ) ^ 2 * ((Nat.floor m - 2).choose (s - 2) : ℝ)
      ≤ m ^ 2 * m ^ (s - 2) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hm1 2) hch (Nat.cast_nonneg _)
          (by positivity)
    _ = m ^ s := by rw [← pow_add, show 2 + (s - 2) = s by omega]

/-- **Deterministic fan counting bound**: in any finite partial linear space `(P, L)` whose lines
each contain at most `m` points (`0 ≤ m`), the number of `(s + 1)`-fans (`s ≥ 3`) containing two
distinct lines `l₁ ≠ l₂` is at most `2 * m ^ s`. -/
theorem card_fans_containing_pair_le {P L : Type*} [Membership P L] [PartialLinear P L]
    [Finite P] [Finite L] {s : ℕ} (hs : 3 ≤ s) {m : ℝ} (hm : 0 ≤ m)
    (hline : ∀ l : L, (pointCount P l : ℝ) ≤ m)
    {l₁ l₂ : L} (hl₁₂ : l₁ ≠ l₂) :
    (Nat.card {F : Finset L // IsFan P (s + 1) F ∧ l₁ ∈ F ∧ l₂ ∈ F} : ℝ) ≤ 2 * m ^ s := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  by_cases hexp : ∃ p : P, p ∈ l₁ ∧ p ∈ l₂
  · obtain ⟨p₀, hp₀₁, hp₀₂⟩ := hexp
    have hp₀_uniq : ∀ q : P, q ∈ l₁ → q ∈ l₂ → q = p₀ := fun q hq₁ hq₂ ↦
      PartialLinear.eq_of_ne_line hl₁₂ hq₁ hp₀₁ hq₂ hp₀₂
    let Fans := Finset.univ.filter (fun F : Finset L ↦ IsFan P (s + 1) F ∧ l₁ ∈ F ∧ l₂ ∈ F)
    have hFans_fan : ∀ F ∈ Fans, IsFan P (s + 1) F := fun F hF ↦ (Finset.mem_filter.mp hF).2.1
    have hFans_1 : ∀ F ∈ Fans, l₁ ∈ F := fun F hF ↦ (Finset.mem_filter.mp hF).2.2.1
    have hFans_2 : ∀ F ∈ Fans, l₂ ∈ F := fun F hF ↦ (Finset.mem_filter.mp hF).2.2.2
    have hcard_nat : Nat.card {F : Finset L // IsFan P (s + 1) F ∧ l₁ ∈ F ∧ l₂ ∈ F} =
        Fans.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype Fans (fun F ↦ by simp [Fans])]
    let F_c : Finset (Finset L) :=
      Fans.filter (fun F ↦ ∃ l₀ ∈ F, l₀ ≠ l₁ ∧ l₀ ≠ l₂ ∧ p₀ ∉ l₀ ∧ ∀ l ∈ F, l ≠ l₀ → p₀ ∈ l)
    let F_l₁ : Finset (Finset L) :=
      Fans.filter (fun F ↦ ∃ c : P, c ∉ l₁ ∧ ∀ l ∈ F, l ≠ l₁ → c ∈ l)
    let F_l₂ : Finset (Finset L) :=
      Fans.filter (fun F ↦ ∃ c : P, c ∉ l₂ ∧ ∀ l ∈ F, l ≠ l₂ → c ∈ l)
    have hcover : Fans ⊆ F_c ∪ (F_l₁ ∪ F_l₂) := by
      intro F hF
      obtain ⟨l₀, hl₀F, c, hc₀, hc_all⟩ := (isFan_iff.mp (hFans_fan F hF)).2.2.2
      by_cases hc₁ : c ∈ l₁
      · by_cases hc₂ : c ∈ l₂
        · have hcp₀ : c = p₀ := hp₀_uniq c hc₁ hc₂
          subst hcp₀
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨hF, l₀, hl₀F, fun h ↦ hc₀ (h ▸ hp₀₁), fun h ↦ hc₀ (h ▸ hp₀₂), hc₀, hc_all⟩)
        · have hl₀₂ : l₀ = l₂ := by
            by_contra hne; exact hc₂ (hc_all l₂ (hFans_2 F hF) (Ne.symm hne))
          subst hl₀₂
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hF, c, hc₀, hc_all⟩))
      · have hl₀₁ : l₀ = l₁ := by
          by_contra hne; exact hc₁ (hc_all l₁ (hFans_1 F hF) (Ne.symm hne))
        subst hl₀₁
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hF, c, hc₀, hc_all⟩))
    have hF_c_bound : (F_c.card : ℝ) ≤ m ^ s := by
      have hsub := card_fans_center_pair_le hs hm hline hFans_fan hl₁₂ hFans_1 hFans_2 hp₀₁ hp₀₂
      rwa [Nat.card_eq_fintype_card, Fintype.card_of_subtype F_c (fun _ ↦ by simp [F_c])] at hsub
    have hFl₁_bound : (F_l₁.card : ℝ) ≤ m ^ s / 2 := by
      have hsub := card_fans_nonCenter_pair_le hs hm hline hFans_fan hl₁₂ hFans_1 hFans_2 hp₀₁ hp₀₂
      rwa [Nat.card_eq_fintype_card, Fintype.card_of_subtype F_l₁ (fun _ ↦ by simp [F_l₁])] at hsub
    have hFl₂_bound : (F_l₂.card : ℝ) ≤ m ^ s / 2 := by
      have hsub := card_fans_nonCenter_pair_le hs hm hline hFans_fan hl₁₂.symm hFans_2 hFans_1
        hp₀₂ hp₀₁
      rwa [Nat.card_eq_fintype_card, Fintype.card_of_subtype F_l₂ (fun _ ↦ by simp [F_l₂])] at hsub
    have htotal : (Fans.card : ℝ) ≤ (F_c.card : ℝ) + ((F_l₁.card : ℝ) + (F_l₂.card : ℝ)) := by
      have hle : Fans.card ≤ F_c.card + (F_l₁.card + F_l₂.card) :=
        (Finset.card_le_card hcover).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      simpa [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr hle
    rw [hcard_nat]
    linarith
  · have hzero : Nat.card {F : Finset L // IsFan P (s + 1) F ∧ l₁ ∈ F ∧ l₂ ∈ F} = 0 := by
      have hempty : IsEmpty {F : Finset L // IsFan P (s + 1) F ∧ l₁ ∈ F ∧ l₂ ∈ F} :=
        ⟨fun ⟨_, hFan, h1, h2⟩ ↦ hexp ((isFan_iff.mp hFan).2.2.1 l₁ h1 l₂ h2 hl₁₂)⟩
      exact Nat.card_of_isEmpty
    rw [hzero, Nat.cast_zero]
    positivity

end FanCounting

/-! ### 3. Sampled Partial Linear Space and Degree-Sum Lower Bound -/

section PointSamplingAndDegreeSum

private lemma setBernoulli_point_tail_bounds {V : Type*} [Fintype V] {a q : ℕ}
    (hq4 : 4 ≤ q) (hcard : Fintype.card V = q ^ 3 + 1) {p₀ : unitInterval}
    (hmean : (p₀ : ℝ) * (Fintype.card V : ℝ) = (a : ℝ) * ((q : ℝ) ^ 2 - q + 1) * Real.log q) :
    (setBer((Set.univ : Set V), p₀)).real
        {S | ((by classical exact #(Finset.univ.filter (· ∈ S)) : ℕ) : ℝ) <
          (a : ℝ) * ((q : ℝ) ^ 2 * Real.log q) / 2} ≤
      Real.exp (-((1 / 3 : ℝ) ^ 2 * ((a : ℝ) * ((q : ℝ) ^ 2 - q + 1) * Real.log q)) / 2) ∧
    (setBer((Set.univ : Set V), p₀)).real
        {S | 2 * (a : ℝ) * (q : ℝ) ^ 2 * Real.log q <
          ((by classical exact #(Finset.univ.filter (· ∈ S)) : ℕ) : ℝ)} ≤
      Real.exp (-((1 : ℝ) ^ 2 * ((a : ℝ) * ((q : ℝ) ^ 2 - q + 1) * Real.log q)) / 4) := by
  classical
  have _ := hcard
  have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have halog : 0 ≤ (a : ℝ) * Real.log q := mul_nonneg (Nat.cast_nonneg a) hlog_nn
  refine ⟨?_, ?_⟩
  · have hsub : {S : Set V | (#(Finset.univ.filter (· ∈ S)) : ℝ) <
        (a : ℝ) * ((q : ℝ) ^ 2 * Real.log q) / 2} ⊆
      {S : Set V | (#(Finset.univ.filter (· ∈ S)) : ℝ) <
        (1 - 1 / 3 : ℝ) * ((p₀ : ℝ) * #(Finset.univ : Finset V))} := by
      intro S hS
      simp only [Set.mem_ofPred_eq, Finset.card_univ, hmean] at hS ⊢
      have hquad : (q : ℝ) ^ 2 / 2 ≤ (2 / 3 : ℝ) * ((q : ℝ) ^ 2 - q + 1) := by
        have hq4r : (4 : ℝ) ≤ q := by exact_mod_cast hq4
        nlinarith
      exact hS.trans_le (by nlinarith)
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    simpa only [Finset.card_univ, hmean] using
      setBernoulli_card_filter_lt_le (Finset.univ : Finset V) (Set.subset_univ _) p₀
        (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1)
  · have hsub : {S : Set V | 2 * (a : ℝ) * (q : ℝ) ^ 2 * Real.log q <
        (#(Finset.univ.filter (· ∈ S)) : ℝ)} ⊆
      {S : Set V | (1 + 1 : ℝ) * ((p₀ : ℝ) * #(Finset.univ : Finset V)) <
        (#(Finset.univ.filter (· ∈ S)) : ℝ)} := by
      intro S hS
      simp only [Set.mem_ofPred_eq, Finset.card_univ, hmean] at hS ⊢
      have hquad : (q : ℝ) ^ 2 - q + 1 ≤ (q : ℝ) ^ 2 := by
        have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
        linarith
      exact (by nlinarith : (1 + 1 : ℝ) * ((a : ℝ) * ((q : ℝ) ^ 2 - q + 1) * Real.log q) ≤
        2 * (a : ℝ) * (q : ℝ) ^ 2 * Real.log q).trans_lt hS
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    simpa only [Finset.card_univ, hmean] using
      setBernoulli_card_filter_gt_le (Finset.univ : Finset V) (Set.subset_univ _) p₀
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)

/-- **Constructive Hermitian unital point sample**: for `a ≥ 128`, any finite field quadratic
involution `τ` whose fixed subfield has cardinality `q ≥ a * log q`, there exists a finite point
subset `P ⊆ HermitianUnitalPoint τ` meeting every secant line in `[a log q / 2, (3/2) a log q]`
points and having total size in `[a q^2 log q / 2, 2 a q^2 log q]`. -/
theorem exists_pointSample_hermitianUnital {E : Type*} [Field E] [Finite E] (τ : E →+* E)
    [FiniteField.IsQuadraticInvolution τ] {a : ℕ} (ha : 128 ≤ a)
    (hlog : (a : ℝ) * Real.log (Nat.card (τ.eqLocusField (RingHom.id E))) ≤
      Nat.card (τ.eqLocusField (RingHom.id E))) :
    ∃ P : Finset (HermitianUnitalPoint τ),
      (a : ℝ) * ((Nat.card (τ.eqLocusField (RingHom.id E)) : ℝ) ^ 2 *
        Real.log (Nat.card (τ.eqLocusField (RingHom.id E)))) / 2 ≤ P.card ∧
      (P.card : ℝ) ≤ 2 * a * (Nat.card (τ.eqLocusField (RingHom.id E)) : ℝ) ^ 2 *
        Real.log (Nat.card (τ.eqLocusField (RingHom.id E))) ∧
      (∀ l : HermitianUnitalSecant τ,
        (a : ℝ) * Real.log (Nat.card (τ.eqLocusField (RingHom.id E))) / 2 ≤
          (traceLine P l).card) ∧
      (∀ l : HermitianUnitalSecant τ,
        ((traceLine P l).card : ℝ) ≤
          (3 / 2 : ℝ) * a * Real.log (Nat.card (τ.eqLocusField (RingHom.id E)))) := by
  classical
  set q := Nat.card (τ.eqLocusField (RingHom.id E))
  have hq1 : 1 < q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := τ)
  have hq512 : 512 < q := five_hundred_twelve_lt_of_log_le ha (by omega) hlog
  let _ : Fintype (HermitianUnitalPoint τ) := Fintype.ofFinite _
  let _ : Fintype (HermitianUnitalSecant τ) := Fintype.ofFinite _
  let p₀ : unitInterval := ⟨(a : ℝ) * Real.log q / (q + 1),
    sampling_prob_mem_Icc (by omega) hlog⟩
  let μ : Measure (Set (HermitianUnitalPoint τ)) := setBer(Set.univ, p₀)
  let ptsOf : HermitianUnitalSecant τ → Finset (HermitianUnitalPoint τ) :=
    fun l ↦ Finset.univ.filter (· ∈ l)
  have hcard_Pt : Fintype.card (HermitianUnitalPoint τ) = q ^ 3 + 1 := by
    rw [← Nat.card_eq_fintype_card, natCard_hermitianUnitalPoint τ]
  have hcard_Ln : Fintype.card (HermitianUnitalSecant τ) = q ^ 2 * (q ^ 2 - q + 1) := by
    rw [← Nat.card_eq_fintype_card, natCard_hermitianUnitalSecant τ]
  have hcard_line : ∀ l : HermitianUnitalSecant τ, (ptsOf l).card = q + 1 := fun l ↦ by
    have hpt := pointCount_hermitianUnitalSecant τ l
    rwa [pointCount, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (ptsOf l) (fun _ ↦ by simp [ptsOf])] at hpt
  let E_low : Set (Set (HermitianUnitalPoint τ)) :=
    {S | (#(Finset.univ.filter (· ∈ S)) : ℝ) < (a : ℝ) * ((q : ℝ) ^ 2 * Real.log q) / 2}
  let E_high : Set (Set (HermitianUnitalPoint τ)) :=
    {S | 2 * (a : ℝ) * (q : ℝ) ^ 2 * Real.log q < (#(Finset.univ.filter (· ∈ S)) : ℝ)}
  let E_line_low : HermitianUnitalSecant τ → Set (Set (HermitianUnitalPoint τ)) :=
    fun l ↦ {S | (#((ptsOf l).filter (· ∈ S)) : ℝ) < (a : ℝ) * Real.log q / 2}
  let E_line_high : HermitianUnitalSecant τ → Set (Set (HermitianUnitalPoint τ)) :=
    fun l ↦ {S | (3 / 2 : ℝ) * a * Real.log q < (#((ptsOf l).filter (· ∈ S)) : ℝ)}
  have hmean_Pt : (p₀ : ℝ) * (Fintype.card (HermitianUnitalPoint τ) : ℝ) =
      (a : ℝ) * ((q : ℝ) ^ 2 - q + 1) * Real.log q := by
    rw [hcard_Pt]; push_cast [p₀]
    have hq1_ne : (q : ℝ) + 1 ≠ 0 := by positivity
    rw [show (q : ℝ) ^ 3 + 1 = ((q : ℝ) + 1) * ((q : ℝ) ^ 2 - q + 1) by ring]
    field_simp [hq1_ne]
  have hmean_line : ∀ l : HermitianUnitalSecant τ,
      (p₀ : ℝ) * ((ptsOf l).card : ℝ) = (a : ℝ) * Real.log q := fun l ↦ by
    rw [hcard_line l]; push_cast [p₀]
    have hq1_ne : (q : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hq1_ne]
  obtain ⟨hprob_low, hprob_high⟩ :=
    setBernoulli_point_tail_bounds (by omega : 4 ≤ q) hcard_Pt hmean_Pt
  have hprob_line_low : ∀ l : HermitianUnitalSecant τ,
      μ.real (E_line_low l) ≤ Real.exp (-((1 / 2 : ℝ) ^ 2 * ((a : ℝ) * Real.log q)) / 2) := by
    intro l
    have hch := setBernoulli_card_filter_lt_le (ptsOf l) (Set.subset_univ _) p₀
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [hmean_line l] at hch
    simpa only [E_line_low, show (1 - 1 / 2 : ℝ) * ((a : ℝ) * Real.log q) =
      (a : ℝ) * Real.log q / 2 by ring] using hch
  have hprob_line_high : ∀ l : HermitianUnitalSecant τ,
      μ.real (E_line_high l) ≤ Real.exp (-((1 / 2 : ℝ) ^ 2 * ((a : ℝ) * Real.log q)) / 4) := by
    intro l
    have hch := setBernoulli_card_filter_gt_le (ptsOf l) (Set.subset_univ _) p₀
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [hmean_line l] at hch
    simpa only [E_line_high, show (1 + 1 / 2 : ℝ) * ((a : ℝ) * Real.log q) =
      (3 / 2 : ℝ) * a * Real.log q by ring] using hch
  let Bad : Set (Set (HermitianUnitalPoint τ)) :=
    E_low ∪ E_high ∪ (⋃ l : HermitianUnitalSecant τ, E_line_low l) ∪
      (⋃ l : HermitianUnitalSecant τ, E_line_high l)
  have hbad_lt : μ.real Bad < 1 := by
    have h1 : μ.real Bad ≤
        (μ.real E_low + μ.real E_high) +
          (∑ l : HermitianUnitalSecant τ, μ.real (E_line_low l)) +
          (∑ l : HermitianUnitalSecant τ, μ.real (E_line_high l)) := by
      have hU1 := measureReal_union_le (μ := μ) E_low E_high
      have hU2 := measureReal_union_le (μ := μ) (E_low ∪ E_high)
        (⋃ l : HermitianUnitalSecant τ, E_line_low l)
      have hU3 := measureReal_union_le (μ := μ)
        (E_low ∪ E_high ∪ ⋃ l : HermitianUnitalSecant τ, E_line_low l)
        (⋃ l : HermitianUnitalSecant τ, E_line_high l)
      have hS1 := measureReal_iUnion_fintype_le (μ := μ) E_line_low
      have hS2 := measureReal_iUnion_fintype_le (μ := μ) E_line_high
      linarith
    have hsum1 : ∑ l : HermitianUnitalSecant τ, μ.real (E_line_low l) ≤
        ((q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - q + 1)) *
          Real.exp (-((1 / 2 : ℝ) ^ 2 * ((a : ℝ) * Real.log q)) / 2) := by
      refine (Finset.sum_le_sum fun l _ ↦ hprob_line_low l).trans ?_
      rw [Finset.sum_const, Finset.card_univ, hcard_Ln, nsmul_eq_mul]
      push_cast [Nat.cast_sub (show q ≤ q ^ 2 by nlinarith)]; exact le_rfl
    have hsum2 : ∑ l : HermitianUnitalSecant τ, μ.real (E_line_high l) ≤
        ((q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - q + 1)) *
          Real.exp (-((1 / 2 : ℝ) ^ 2 * ((a : ℝ) * Real.log q)) / 4) := by
      refine (Finset.sum_le_sum fun l _ ↦ hprob_line_high l).trans ?_
      rw [Finset.sum_const, Finset.card_univ, hcard_Ln, nsmul_eq_mul]
      push_cast [Nat.cast_sub (show q ≤ q ^ 2 by nlinarith)]; exact le_rfl
    linarith [point_tail_sum_lt_third ha hq512, line_lower_tail_sum_lt_third ha hq512,
      line_upper_tail_sum_lt_third ha hq512]
  have hcompl_ne : Badᶜ.Nonempty := by
    by_contra hempty
    have hbad_univ : Bad = Set.univ := by
      ext S; exact ⟨fun _ ↦ trivial, fun _ ↦ by by_contra h; exact hempty ⟨S, h⟩⟩
    rw [hbad_univ, measureReal_def, measure_univ, ENNReal.toReal_one] at hbad_lt
    exact lt_irrefl 1 hbad_lt
  obtain ⟨S, hS_good⟩ := hcompl_ne
  simp only [Bad, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hS_good
  rcases hS_good with ⟨⟨⟨hnot_low, hnot_high⟩, hnot_llow⟩, hnot_lhigh⟩
  refine ⟨Finset.univ.filter (· ∈ S),
    by simpa only [E_low, Set.mem_ofPred_eq, not_lt] using hnot_low,
    by simpa only [E_high, Set.mem_ofPred_eq, not_lt] using hnot_high, ?_, ?_⟩
  · intro l
    have h := hnot_llow l; simp only [E_line_low, Set.mem_ofPred_eq, not_lt] at h
    have heq : traceLine (Finset.univ.filter (· ∈ S)) l = (ptsOf l).filter (· ∈ S) := by
      ext p; simp [ptsOf, traceLine_def, and_comm]
    rwa [heq]
  · intro l
    have h := hnot_lhigh l; simp only [E_line_high, Set.mem_ofPred_eq, not_lt] at h
    have heq : traceLine (Finset.univ.filter (· ∈ S)) l = (ptsOf l).filter (· ∈ S) := by
      ext p; simp [ptsOf, traceLine_def, and_comm]
    rwa [heq]

/-- **Sampled partial linear space from a Hermitian unital**: for any `s ≥ 3`, `a ≥ 128`, and
prime power `q ≥ a * log q`, there exists a finite partial linear space `(P, L)` having:
(i) `q ^ 2 * (q ^ 2 - q + 1)` lines,
(ii) `a * (q ^ 2 * log q) / 2 ≤ |P| ≤ 2 * a * q ^ 2 * log q` points,
(iii) at least `(a * log q) / 2` points on every line,
(iv) at most `k = (2 * a * log q) ^ s` `(s + 1)`-fans containing any pair of distinct lines, and
(v) every `s + 1` pairwise intersecting lines are concurrent at a point or form an `(s + 1)`-fan.
-/
theorem exists_sampledPartialLinearSpace {s a q : ℕ} (hs : 3 ≤ s) (ha : 128 ≤ a)
    (hq : IsPrimePow q) (hq_log : (a : ℝ) * Real.log q ≤ q) :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      PartialLinear P L ∧
      Fintype.card L = q ^ 2 * (q ^ 2 - q + 1) ∧
      (a : ℝ) * ((q : ℝ) ^ 2 * Real.log q) / 2 ≤ Fintype.card P ∧
      (Fintype.card P : ℝ) ≤ 2 * a * q ^ 2 * Real.log q ∧
      (∀ l : L, (a : ℝ) * Real.log q / 2 ≤ pointCount P l) ∧
      (∀ l₁ l₂ : L, l₁ ≠ l₂ →
        (Nat.card {F : Finset L // IsFan P (s + 1) F ∧ l₁ ∈ F ∧ l₂ ∈ F} : ℝ) ≤
          (2 * (a : ℝ) * Real.log q) ^ s) ∧
      (∀ F : Finset L, F.card = s + 1 →
        (∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ∃ p : P, p ∈ l₁ ∧ p ∈ l₂) →
        (∃ p : P, ∀ l ∈ F, p ∈ l) ∨ IsFan P (s + 1) F) := by
  classical
  obtain ⟨E, hE_field, hE_fin, τ, hτ, hq_eq⟩ := exists_quadraticInvolution_of_isPrimePow hq
  let _ := hE_field
  let _ := hE_fin
  let _ := hτ
  rw [← hq_eq] at hq_log
  obtain ⟨P₀, hP_low, hP_high, hL_low, hL_high⟩ := exists_pointSample_hermitianUnital τ ha hq_log
  rw [hq_eq] at hP_low hP_high hL_low hL_high hq_log
  have hq512 : 512 < q := five_hundred_twelve_lt_of_log_le ha hq.two_le hq_log
  let _ : Fintype (HermitianUnitalPoint τ) := Fintype.ofFinite _
  let _ : Fintype (HermitianUnitalSecant τ) := Fintype.ofFinite _
  have hL_two : ∀ l : HermitianUnitalSecant τ, 2 ≤ (traceLine P₀ l).card := fun l ↦ by
    have hlog_ge : (1 / 2 : ℝ) < Real.log q :=
      lt_of_lt_of_le (lt_trans (by norm_num) Real.log_two_gt_d9)
        (Real.log_le_log (by norm_num) (by exact_mod_cast hq.two_le))
    have ha_real : (128 : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (2 : ℝ) ≤ (traceLine P₀ l).card := by
      have : (2 : ℝ) ≤ (a : ℝ) * Real.log q / 2 := by nlinarith
      exact this.trans (hL_low l)
    exact_mod_cast h2
  let L_fin : Finset (Finset (HermitianUnitalPoint τ)) :=
    (Finset.univ : Finset (HermitianUnitalSecant τ)).image (traceLine P₀)
  let _ : PartialLinear (HermitianUnitalPoint τ) (HermitianUnitalSecant τ) :=
    partialLinear_hermitianUnital τ
  let m : Membership ↥P₀ ↥(L_fin : Set (Finset (HermitianUnitalPoint τ))) :=
    ⟨fun l p ↦ p.1 ∈ l.1⟩
  let _ : Membership ↥P₀ ↥(L_fin : Set (Finset (HermitianUnitalPoint τ))) := m
  have hPL : PartialLinear ↥P₀ ↥(L_fin : Set (Finset (HermitianUnitalPoint τ))) :=
    Subconfig.partialLinear_image_traceLine P₀ Finset.univ (fun {_ _} ↦ Iff.rfl)
  refine ⟨↥P₀, ↥(L_fin : Set (Finset (HermitianUnitalPoint τ))), m,
    inferInstance, inferInstance, hPL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show Fintype.card ↥(L_fin : Set (Finset (HermitianUnitalPoint τ))) = L_fin.card from
        Fintype.card_coe L_fin,
      card_image_traceLine (fun l _ ↦ hL_two l), Finset.card_univ,
      ← Nat.card_eq_fintype_card, natCard_hermitianUnitalSecant τ, hq_eq]
  · simpa only [Fintype.card_coe] using hP_low
  · simpa only [Fintype.card_coe] using hP_high
  · rintro ⟨s_tr, hs_tr⟩
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs_tr)
    have hcard_eq : pointCount ↥P₀ (⟨traceLine P₀ l, hs_tr⟩ :
        ↥(L_fin : Set (Finset (HermitianUnitalPoint τ)))) = (traceLine P₀ l).card := by
      rw [pointCount, Nat.card_eq_fintype_card]
      let e : {p : ↥P₀ // m.mem ⟨traceLine P₀ l, hs_tr⟩ p} ≃
          {q : HermitianUnitalPoint τ // q ∈ traceLine P₀ l} :=
        { toFun := fun p ↦ ⟨p.1.1, p.2⟩
          invFun := fun q ↦ ⟨⟨q.1, (traceLine_subset P₀ l) q.2⟩, q.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (Fintype.card_congr e).trans (Fintype.card_coe _)
    rw [hcard_eq]
    exact hL_low l
  · intro ℓ₁ ℓ₂ hne
    have hm_nn : 0 ≤ (3 / 2 : ℝ) * a * Real.log q := by
      have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
      positivity
    have hline_ub : ∀ ℓ : ↥(L_fin : Set (Finset (HermitianUnitalPoint τ))),
        (pointCount ↥P₀ ℓ : ℝ) ≤ (3 / 2 : ℝ) * a * Real.log q := by
      rintro ⟨s_tr, hs_tr⟩
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs_tr)
      have hsub_card : pointCount ↥P₀ (⟨traceLine P₀ l, hs_tr⟩ :
          ↥(L_fin : Set (Finset (HermitianUnitalPoint τ)))) = (traceLine P₀ l).card := by
        rw [pointCount, Nat.card_eq_fintype_card]
        let e : {p : ↥P₀ // m.mem ⟨traceLine P₀ l, hs_tr⟩ p} ≃
            {q : HermitianUnitalPoint τ // q ∈ traceLine P₀ l} :=
          { toFun := fun p ↦ ⟨p.1.1, p.2⟩
            invFun := fun q ↦ ⟨⟨q.1, (traceLine_subset P₀ l) q.2⟩, q.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact (Fintype.card_congr e).trans (Fintype.card_coe _)
      rw [hsub_card]
      exact hL_high l
    have hfan_le := card_fans_containing_pair_le hs hm_nn hline_ub hne
    refine hfan_le.trans ?_
    have hlog_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    have h34 : 2 * ((3 / 2 : ℝ) * a * Real.log q) ^ s ≤ (2 * (a : ℝ) * Real.log q) ^ s := by
      have halog_pos : 0 < (a : ℝ) * Real.log q := mul_pos (by exact_mod_cast (by omega : 0 < a))
        hlog_pos
      have hpow_le : (3 / 4 : ℝ) ^ s ≤ (3 / 4 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      have hmul : 2 * (3 / 4 : ℝ) ^ s ≤ 1 := by linarith
      calc
        2 * ((3 / 2 : ℝ) * a * Real.log q) ^ s
          = (2 * (3 / 4 : ℝ) ^ s) * (2 * (a : ℝ) * Real.log q) ^ s := by
              rw [show (3 / 2 : ℝ) * a * Real.log q = (3 / 4 : ℝ) * (2 * (a : ℝ) * Real.log q) by
                ring, mul_pow]
              ring
        _ ≤ 1 * (2 * (a : ℝ) * Real.log q) ^ s :=
              mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (2 * (a : ℝ) * Real.log q) ^ s := one_mul _
    exact h34
  · intro F hF hinter
    exact Subconfig.concurrent_or_isFan_image_traceLine (not_isONanConfig_hermitianUnital τ)
      P₀ Finset.univ (fun {_ _} ↦ Iff.rfl) (by omega : 3 ≤ s + 1) hF hinter

/-- Concurrent subset $X_p = \{\ell \in X \mid p \in \ell\}$ of lines in $X$ passing through $p$. -/
noncomputable def concurrentLines {P L : Type*} [Membership P L] (X : Finset L) (p : P) :
    Finset L := by
  classical exact X.filter (p ∈ ·)

/-- Definitional unfolding of `concurrentLines`. -/
lemma concurrentLines_def {P L : Type*} [Membership P L] (X : Finset L) (p : P) :
    concurrentLines X p = @Finset.filter L (p ∈ ·) (Classical.decPred _) X := rfl

/-- Membership in `concurrentLines X p` holds iff `l ∈ X` and `p ∈ l`. -/
@[simp, grind =]
lemma mem_concurrentLines_iff {P L : Type*} [Membership P L] {X : Finset L} {p : P} {l : L} :
    l ∈ concurrentLines X p ↔ l ∈ X ∧ p ∈ l := by
  classical simp [concurrentLines_def]

/-- Every element of `concurrentLines X p` lies in `X`. -/
lemma concurrentLines_subset {P L : Type*} [Membership P L] (X : Finset L) (p : P) :
    concurrentLines X p ⊆ X := fun _ hl ↦ (mem_concurrentLines_iff.mp hl).1

/-- Heavy point subset $P_X = P_{X, b} = \{p \in P \mid |X_p| \ge b\}$ for a line set $X$ and
threshold $b$. -/
noncomputable def heavyPoints (P : Type*) {L : Type*} [Membership P L] [Fintype P]
    (X : Finset L) (b : ℕ) : Finset P :=
  Finset.univ.filter (fun p ↦ b ≤ (concurrentLines X p).card)

/-- Definitional unfolding of `heavyPoints`. -/
lemma heavyPoints_def (P : Type*) {L : Type*} [Membership P L] [Fintype P]
    (X : Finset L) (b : ℕ) :
    heavyPoints P X b =
      Finset.univ.filter (fun p ↦ b ≤ (concurrentLines X p).card) := rfl

/-- Membership in `heavyPoints P X b` holds iff `b ≤ (concurrentLines X p).card`. -/
@[simp, grind =]
lemma mem_heavyPoints_iff {P L : Type*} [Membership P L] [Fintype P] {X : Finset L} {b : ℕ}
    {p : P} : p ∈ heavyPoints P X b ↔ b ≤ (concurrentLines X p).card := by
  simp [heavyPoints_def]

/-- **Heavy-point degree-sum lower bound**: in a finite point-line configuration `(P, L)` with
`|P| ≤ 2 * a * q^2 * log q` and at least `(a * log q) / 2` points per line, for any `b ≥ 1`,
`a ≥ 128`, `q ≥ 2`, and `X ⊆ L`,
`∑_{p ∈ P_X} |X_p| > (1 / 2) * (a * log q) * |X| - 2 * a * b * q^2 * log q`. -/
theorem card_concurrentLines_sum_gt {P L : Type*} [Membership P L] [Fintype P]
    {a q b : ℕ} (hb : 1 ≤ b) (ha : 128 ≤ a) (hq : 2 ≤ q)
    (hP_le : (Fintype.card P : ℝ) ≤ 2 * a * (q : ℝ) ^ 2 * Real.log q)
    (hL_ge : ∀ l : L, (a : ℝ) * Real.log q / 2 ≤ (pointCount P l : ℝ))
    (X : Finset L) :
    (1 / 2 : ℝ) * ((a : ℝ) * Real.log q) * X.card - 2 * a * b * (q : ℝ) ^ 2 * Real.log q <
      ∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card : ℝ) := by
  classical
  have hdouble : ∑ p : P, ((concurrentLines X p).card : ℝ) =
      ∑ l ∈ X, (pointCount P l : ℝ) := by
    have h1 : ∀ p : P, ((concurrentLines X p).card : ℝ) =
        ∑ l ∈ X, if p ∈ l then (1 : ℝ) else 0 := fun p ↦ by
      rw [concurrentLines_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp
    have h2 : ∀ l : L, (pointCount P l : ℝ) =
        ∑ p : P, if p ∈ l then (1 : ℝ) else 0 := fun l ↦ by
      rw [pointCount, Nat.card_eq_fintype_card,
        Fintype.card_of_subtype (Finset.univ.filter (· ∈ l)) (fun _ ↦ by simp),
        Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have htotal_ge : (1 / 2 : ℝ) * ((a : ℝ) * Real.log q) * X.card ≤
      ∑ p : P, ((concurrentLines X p).card : ℝ) := by
    rw [hdouble]
    refine le_trans ?_ (Finset.sum_le_sum fun l _ ↦ hL_ge l)
    rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  let complP : Finset P := (Finset.univ : Finset P) \ heavyPoints P X b
  have hcompl_lt : ∑ p ∈ complP,
      ((concurrentLines X p).card : ℝ) < 2 * a * b * (q : ℝ) ^ 2 * Real.log q := by
    by_cases hne : complP.Nonempty
    · have hterm : ∀ p ∈ complP, ((concurrentLines X p).card : ℝ) ≤ (b : ℝ) - 1 := fun p hp ↦ by
        have hnot : p ∉ heavyPoints P X b := (Finset.mem_sdiff.mp hp).2
        rw [mem_heavyPoints_iff, not_le] at hnot
        have hnat : (concurrentLines X p).card ≤ b - 1 := Nat.le_pred_of_lt hnot
        have hle : ((concurrentLines X p).card : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_sub hb, Nat.cast_one] at hle
      have hcard_pos : (0 : ℝ) < complP.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hsum_le : ∑ p ∈ complP, ((concurrentLines X p).card : ℝ) ≤
          (complP.card : ℝ) * ((b : ℝ) - 1) := by
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      have hstrict : (complP.card : ℝ) * ((b : ℝ) - 1) < (complP.card : ℝ) * b := by
        nlinarith
      have hle_P : (complP.card : ℝ) * b ≤ (Fintype.card P : ℝ) * b := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg b)
        exact_mod_cast (Finset.card_le_univ complP)
      have hle_bound : (Fintype.card P : ℝ) * b ≤ 2 * a * b * (q : ℝ) ^ 2 * Real.log q := by
        calc
          (Fintype.card P : ℝ) * b ≤ (2 * a * (q : ℝ) ^ 2 * Real.log q) * b :=
            mul_le_mul_of_nonneg_right hP_le (Nat.cast_nonneg b)
          _ = 2 * a * b * (q : ℝ) ^ 2 * Real.log q := by ring
      exact hsum_le.trans_lt (hstrict.trans_le (hle_P.trans hle_bound))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
      have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
      have hq_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      have hlog_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
      positivity
  have hsplit : ∑ p ∈ complP, ((concurrentLines X p).card : ℝ) +
      ∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card : ℝ) =
      ∑ p : P, ((concurrentLines X p).card : ℝ) :=
    Finset.sum_sdiff (Finset.subset_univ (heavyPoints P X b))
  linarith

/-- For any finite field quadratic involution `τ` with fixed subfield of size `q`, any `s ≥ 3`,
and any `a ≥ 128` satisfying `a * log q ≤ q`, the inequality `4 * (2 * a * log q) ^ s ≤
(2 * a * log q) ^ s` fails (and `q = 2 ^ 10`, `s = 3`, `a = 128` inhabits these hypotheses). -/
theorem errata_lemma2_proof_factor_four_false :
    (∀ {E : Type*} [Field E] [Finite E] (τ : E →+* E) [FiniteField.IsQuadraticInvolution τ]
      {s a : ℕ}, 3 ≤ s → 128 ≤ a →
      (a : ℝ) * Real.log (Nat.card (τ.eqLocusField (RingHom.id E))) ≤
        Nat.card (τ.eqLocusField (RingHom.id E)) →
      ¬ (4 * (2 * (a : ℝ) * Real.log (Nat.card (τ.eqLocusField (RingHom.id E)))) ^ s ≤
          (2 * (a : ℝ) * Real.log (Nat.card (τ.eqLocusField (RingHom.id E)))) ^ s)) ∧
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (τ : E →+* E)
      (_ : FiniteField.IsQuadraticInvolution τ),
      Nat.card (HermitianUnitalPoint τ) = (2 ^ 10) ^ 3 + 1 ∧
      (128 : ℝ) * Real.log (Nat.card (τ.eqLocusField (RingHom.id E))) ≤
        Nat.card (τ.eqLocusField (RingHom.id E)) := by
  refine ⟨fun {E} _ _ τ _ {s a} _ ha hlog ↦ ?_, ?_⟩
  · have hq1 : 1 < Nat.card (τ.eqLocusField (RingHom.id E)) :=
      FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := τ)
    have hlog_pos : 0 < Real.log (Nat.card (τ.eqLocusField (RingHom.id E))) :=
      Real.log_pos (by exact_mod_cast hq1)
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
    have hpow_pos :
        0 < (2 * (a : ℝ) * Real.log (Nat.card (τ.eqLocusField (RingHom.id E)))) ^ s :=
      pow_pos (by positivity) s
    linarith [hlog]
  · have hpp : IsPrimePow (2 ^ 10) := Nat.prime_two.isPrimePow.pow (by omega)
    obtain ⟨E, hFE, hFinE, τ, hτ, hcard⟩ := exists_quadraticInvolution_of_isPrimePow hpp
    refine ⟨E, hFE, hFinE, τ, hτ, ?_, ?_⟩
    · rw [@natCard_hermitianUnitalPoint E hFE hFinE τ hτ, hcard]
    · rw [hcard]
      have hlog2 : Real.log 2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hlog_pow : Real.log ((2 ^ 10 : ℕ) : ℝ) = 10 * Real.log 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; ring
      rw [hlog_pow]
      push_cast
      linarith

end PointSamplingAndDegreeSum

end Papers.arxiv_2401_02548
