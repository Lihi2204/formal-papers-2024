module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Markó, Gábor Somlai, "Degree gap of
   polynomials of small range sum", arXiv:2409.16437, https://arxiv.org/abs/2409.16437. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16437.CharacterBounds
public import Papers.arxiv_2409_16437.RangeSum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# Nonexistence of Range-Sum-$p$ Polynomials of Degree $(p + 1) / 2$ for Large Primes

This module formalizes Section 3 and the main nonexistence theorem of Markó and Somlai
(`arXiv:2409.16437v1`) under standard Lean axioms, proving that for sufficiently large primes
(explicitly all primes $p \ge 10{,}000{,}000$), no polynomial $f \in (\mathbb{Z}/p\mathbb{Z})[X]$
of degree $(p + 1) / 2$ satisfies $\sum_{x \in \mathbb{F}_p} \mathrm{val}(f(x)) = p$.

## Main declarations

- `Papers.arxiv_2409_16437.exists_normalized_quadSum_congr`: affine normalization reducing
  the shifted quadratic-character congruence to `±γ` on `A` and `B` of equal cardinality in
  `[(p - 3) / 2, (p + 1) / 2]`.
- `Papers.arxiv_2409_16437.liftResidual`,
  `Papers.arxiv_2409_16437.abs_finsetQuadSum_le_half_pred`,
  `Papers.arxiv_2409_16437.abs_liftResidual_le_prime`,
  `Papers.arxiv_2409_16437.liftResidual_zero_mem`,
  `Papers.arxiv_2409_16437.liftResidual_eq_val_or_sub_prime`,
  `Papers.arxiv_2409_16437.liftResidual_neg_eq_sub_val_or_neg_val`,
  `Papers.arxiv_2409_16437.four_mul_sum_abs_liftResidual_ge`,
  `Papers.arxiv_2409_16437.prime_mul_sqrt_sum_count_sq_ge`: integer lift of the normalized
  character congruence, exact residual classification in both sign branches, and the second-moment
  lower bound on `B`.
- `Papers.arxiv_2409_16437.exists_mem_count_ge_card_div_five_and_prime_sub_one_div_ten`,
  `Papers.arxiv_2409_16437.exists_multiset_satisfying_lemma31_hypotheses`: high-multiplicity
  element extraction for `500 ≤ p` together with a non-vacuity witness.
- `Papers.arxiv_2409_16437.gammaNegP`, `Papers.arxiv_2409_16437.gammaNegVal`,
  `Papers.arxiv_2409_16437.card_shortWindow_inter_gammaNegP_le`,
  `Papers.arxiv_2409_16437.card_reflectedWindow_inter_gammaNegVal_le`,
  `Papers.arxiv_2409_16437.card_shortWindow_good_ge`,
  `Papers.arxiv_2409_16437.card_reflectedWindow_good_ge`: upper bounds on bad residual shifts
  and lower bounds on good residue shifts in both `shortWindow p` and `reflectedWindow p` for all
  odd primes `p`.
- `Papers.arxiv_2409_16437.not_exists_poly_natDegree_half_add_one_rangeSum_eq`,
  `Papers.arxiv_2409_16437.not_rangeSum_eq_prime_of_natDegree_eq_half_add_one`,
  `Papers.arxiv_2409_16437.exists_prime_bound_no_poly_natDegree_half_add_one_rangeSum_eq`:
  effective (`10000000 ≤ p`) and asymptotic nonexistence of degree-`(p + 1) / 2` range-sum-`p`
  polynomials.
- `Papers.arxiv_2409_16437.lemma31_paper_ineq_false_at_37`,
  `Papers.arxiv_2409_16437.exists_multiset_counterexample_lemma31_at_37`,
  `Papers.arxiv_2409_16437.cor34_paper_bound_neg_at_37`,
  `Papers.arxiv_2409_16437.shortWindow_at_37_no_contradiction`,
  `Papers.arxiv_2409_16437.degree_three_witness_mod5_normalized`: `p = 37` threshold
  counterexamples on `Multiset (ZMod 37)`, `shortWindow 37`, `liftResidual`, and `finsetQuadSum`,
  together with an explicit `p = 5` intended-domain witness.

## Source correspondence

- `main.tex` (`arXiv:2409.16437v1`):
  - Abstract (line 123) and Section 3 (lines 374–375, 502–504): asymptotic nonexistence
    (`exists_prime_bound_no_poly_natDegree_half_add_one_rangeSum_eq`).
  - Section 3, affine normalization of Equation (2) (lines 392–417):
    `exists_normalized_quadSum_congr`.
  - Section 3, Equation `\eqref{eq:foegyenlet}` (lines 418–446): `liftResidual` through
    `prime_mul_sqrt_sum_count_sq_ge`.
  - Section 3, Lemma 3.1 (lines 449–460):
    `exists_mem_count_ge_card_div_five_and_prime_sub_one_div_ten`.
  - Section 3, Lemma 3.2 (`\label{lem:32}`, lines 463–479) and Corollary 3.4 (`\label{cor:34}`,
    lines 489–491): `gammaNegP`, `card_shortWindow_inter_gammaNegP_le`, `card_shortWindow_good_ge`,
    and reflected `-γ` companions `gammaNegVal`, `card_reflectedWindow_inter_gammaNegVal_le`,
    `card_reflectedWindow_good_ge`.
  - Section 3, final contradiction (lines 497–504) and Theorem 1.1 (`\label{thm1}`, lines
    173–175): effective nonexistence for `10000000 ≤ p` and asymptotic Theorem 1.1.

## Formalization Notes

- In `arXiv:2409.16437v1`, Theorem 1.1 (line 174) states the explicit threshold $p > 32$, whereas
  the Abstract (line 123) and Section 3 (lines 375, 503) state the result for "large enough"
  primes. Several inequalities in the Section 3 proof do not hold for all primes $p > 32$:
  - At $p = 37$, the inequality $p^2 / (2 \sqrt{5}) < p^2 / 4 - p^{3 / 2}$ in the proof of
    Lemma 3.1 (line 457) fails (`lemma31_paper_ineq_false_at_37`), and there exists a multiset
    $B$ of size $(37 + 1) / 2 = 19$ satisfying the preceding second-moment lower bound whose
    maximum multiplicity is $3 < 19 / 5$ and $3 < (37 - 1) / 10$
    (`exists_multiset_counterexample_lemma31_at_37`). Lemma 3.1 holds cleanly for $p \ge 500$
    using the $\frac{1}{2} p^{3 / 2}$ bound from Theorem 2.3.
  - At $p = 37$, the lower bound $\frac{p}{80} - \frac{1}{2} \sqrt{p} \log p - 21 \sqrt{p}$
    in Corollary 3.4 (line 490) is negative (`cor34_paper_bound_neg_at_37`); it becomes positive
    above $10 \sqrt{p}$ for $p \ge 10{,}000{,}000$.
  - Line 409 introduces a sign $\pm \gamma$ (depending on the quadratic character of
    $2 a_{(p + 1) / 2}^{-1}$) and lines 411–504 write out only the $+\gamma$ case; both $+\gamma$
    (via `shortWindow p`) and $-\gamma$ (via `reflectedWindow p`) are handled here.
-/

public section

namespace Papers.arxiv_2409_16437

/-! ### Affine Normalization of Equation (2) -/

/-- Affine normalization of the shifted quadratic-character congruence for any odd prime $p$ and any
polynomial $f \in (\mathbb{Z}/p\mathbb{Z})[X]$ of degree $(p + 1) / 2$ with `rangeSum f = p`,
producing disjoint $A$ and $B$ of equal cardinality in $[(p - 3) / 2, (p + 1) / 2]$, preserving the
sum of squared multiplicities of $B$, and yielding a sign $\varepsilon \in \{1, -1\}$ such that
`finsetQuadSum A γ ≡ multisetQuadSum B γ + ε * γ (mod p)` for all $\gamma \in \mathbb{F}_p$. -/
theorem exists_normalized_quadSum_congr {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : Polynomial (ZMod p)} (hd : f.natDegree = (p + 1) / 2) (hf : rangeSum f = p) :
    ∃ (A : Finset (ZMod p)) (B : Multiset (ZMod p)) (ε : ℤ),
      A.card = (rootFinset f).card ∧
      B.card = A.card ∧
      (p - 3) / 2 ≤ A.card ∧
      A.card ≤ (p + 1) / 2 ∧
      (∀ x ∈ A, x ∉ B) ∧
      (∑ u ∈ B.toFinset, (B.count u) ^ 2) =
        ∑ u ∈ (excessMultiset f).toFinset, ((excessMultiset f).count u) ^ 2 ∧
      (ε = 1 ∨ ε = -1) ∧
      ∀ γ : ZMod p,
        (finsetQuadSum A γ : ZMod p) =
          (multisetQuadSum B γ : ZMod p) + (ε : ZMod p) * γ := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  let a_e : ZMod p := f.coeff ((p + 1) / 2)
  let a_d : ZMod p := f.coeff ((p - 1) / 2)
  have hf_ne : f ≠ 0 := ne_zero_of_rangeSum_eq_prime hf
  have ha_e_ne : a_e ≠ 0 := by
    dsimp only [a_e]
    rw [← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  let c : ZMod p := 2 * a_e⁻¹
  have hc_ne : c ≠ 0 := mul_ne_zero htwo_ne (inv_ne_zero ha_e_ne)
  have hcinv_ne : c⁻¹ ≠ 0 := inv_ne_zero hc_ne
  let b : ZMod p := -2 * a_e⁻¹ * a_d
  let g : ZMod p → ZMod p := fun x ↦ c⁻¹ * x + (-c⁻¹ * b)
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have h1 : c⁻¹ * x = c⁻¹ * y := by linear_combination hxy
    exact mul_left_cancel₀ hcinv_ne h1
  let A : Finset (ZMod p) := (rootFinset f).image g
  let B : Multiset (ZMod p) := (excessMultiset f).map g
  let ε : ℤ := quadraticChar (ZMod p) c⁻¹
  refine ⟨A, B, ε, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_of_injective (rootFinset f) hg_inj
  · rw [Multiset.card_map, card_excessMultiset_eq_card_rootFinset hf,
      Finset.card_image_of_injective (rootFinset f) hg_inj]
  · rw [Finset.card_image_of_injective (rootFinset f) hg_inj]
    exact half_sub_three_le_card_rootFinset hd hf
  · rw [Finset.card_image_of_injective (rootFinset f) hg_inj]
    exact card_rootFinset_le_half_add_one hd
  · intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨α, hα, rfl⟩
    rcases Multiset.mem_map.mp hxB with ⟨β, hβ, hEq⟩
    have hβα : β = α := hg_inj hEq
    subst hβα
    exact notMem_excessMultiset_of_mem_rootFinset hα hβ
  · have htoFinset : B.toFinset = (excessMultiset f).toFinset.image g := by
      ext u
      simp only [B, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_image]
    rw [htoFinset, Finset.sum_image (f := fun u ↦ (B.count u) ^ 2) (fun x _ y _ h ↦ hg_inj h)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [B]
    rw [Multiset.count_map_eq_count' g (excessMultiset f) hg_inj]
  · exact quadraticChar_dichotomy hcinv_ne
  · intro γ
    let γ₀ : ZMod p := c * γ + b
    have hγ_eq : c⁻¹ * γ₀ + (-c⁻¹ * b) = γ := by
      dsimp only [γ₀]
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
      ring
    have hA_eq : finsetQuadSum A γ = ε * finsetQuadSum (rootFinset f) γ₀ := by
      dsimp only [A, ε]
      conv_lhs => rw [← hγ_eq]
      exact finsetQuadSum_image_linear (rootFinset f) hcinv_ne (-c⁻¹ * b) γ₀
    have hB_eq : multisetQuadSum B γ = ε * multisetQuadSum (excessMultiset f) γ₀ := by
      dsimp only [B, ε]
      conv_lhs => rw [← hγ_eq]
      exact multisetQuadSum_map_linear (excessMultiset f) c⁻¹ (-c⁻¹ * b) γ₀
    have hbase := finsetQuadSum_rootFinset_eq_zmod hp hd.le γ₀
    have hlin : (2 : ZMod p)⁻¹ * f.coeff ((p + 1) / 2) * γ₀ + f.coeff ((p - 1) / 2) = γ := by
      change (2 : ZMod p)⁻¹ * a_e * (c * γ + b) + a_d = γ
      dsimp only [c, b]
      calc
        (2 : ZMod p)⁻¹ * a_e * (2 * a_e⁻¹ * γ + (-2 * a_e⁻¹ * a_d)) + a_d
          = ((2 : ZMod p)⁻¹ * 2) * (a_e * a_e⁻¹) * γ -
              ((2 : ZMod p)⁻¹ * 2) * (a_e * a_e⁻¹) * a_d + a_d := by ring
        _ = 1 * 1 * γ - 1 * 1 * a_d + a_d := by
            rw [inv_mul_cancel₀ htwo_ne, mul_inv_cancel₀ ha_e_ne]
        _ = γ := by ring
    rw [add_assoc, hlin] at hbase
    have hmul := congrArg ((ε : ZMod p) * ·) hbase
    rw [← Int.cast_mul, ← hA_eq] at hmul
    rw [hmul, mul_add, ← Int.cast_mul, ← hB_eq]

/-! ### Integer Lift `liftResidual` and Moment Lower Bound -/

/-- Integer residual `r(γ)` measuring the lift of the normalized character-sum congruence:
`liftResidual A B γ = finsetQuadSum A γ - multisetQuadSum B γ`. -/
def liftResidual {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (B : Multiset (ZMod p))
    (γ : ZMod p) : ℤ :=
  finsetQuadSum A γ - multisetQuadSum B γ

/-- Definitional unfolding of `liftResidual`. -/
theorem liftResidual_def {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (B : Multiset (ZMod p))
    (γ : ZMod p) : liftResidual A B γ = finsetQuadSum A γ - multisetQuadSum B γ := by
  rfl

/-- Additive rearrangement `finsetQuadSum A γ = multisetQuadSum B γ + liftResidual A B γ`. -/
theorem finsetQuadSum_eq_multisetQuadSum_add_liftResidual {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) (B : Multiset (ZMod p)) (γ : ZMod p) :
    finsetQuadSum A γ = multisetQuadSum B γ + liftResidual A B γ := by
  rw [liftResidual_def]
  ring

/-- For an odd prime $p$, every subset sum `finsetQuadSum A γ` has absolute value at most
$(p - 1) / 2$, since $\mathbb{F}_p$ has exactly $(p - 1) / 2$ quadratic residues and $(p - 1) / 2$
quadratic nonresidues. -/
theorem abs_finsetQuadSum_le_half_pred {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A : Finset (ZMod p)) (γ : ZMod p) :
    |finsetQuadSum A γ| ≤ ((p : ℤ) - 1) / 2 := by
  have hp_pos : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  let posSet : Finset (ZMod p) :=
    Finset.univ.filter fun α : ZMod p ↦ quadraticChar (ZMod p) (α - γ) = 1
  let negSet : Finset (ZMod p) :=
    Finset.univ.filter fun α : ZMod p ↦ quadraticChar (ZMod p) (α - γ) = -1
  have hpos_card : posSet.card = (p - 1) / 2 := by
    rw [← card_filter_quadraticChar_eq_one hp]
    refine Finset.card_nbij (fun α ↦ α - γ) ?_ ?_ ?_
    · intro α hα
      simp only [posSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
      exact hα
    · intro α₁ _ α₂ _ h
      dsimp only at h
      exact sub_left_inj.mp h
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨x + γ, ?_, by simp⟩
      simp only [posSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using hx
  have hneg_card : negSet.card = (p - 1) / 2 := by
    rw [← card_filter_quadraticChar_eq_neg_one hp]
    refine Finset.card_nbij (fun α ↦ α - γ) ?_ ?_ ?_
    · intro α hα
      simp only [negSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
      exact hα
    · intro α₁ _ α₂ _ h
      dsimp only at h
      exact sub_left_inj.mp h
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨x + γ, ?_, by simp⟩
      simp only [negSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using hx
  have hupper_term : ∀ α ∈ A,
      quadraticChar (ZMod p) (α - γ) ≤ (if α ∈ posSet then (1 : ℤ) else 0) := by
    intro α _
    by_cases h0 : α - γ = 0
    · simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, h0]
      norm_num
    · rcases quadraticChar_dichotomy h0 with h1 | h1 <;>
        simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, h1] <;> norm_num
  have hlower_term : ∀ α ∈ A,
      -(if α ∈ negSet then (1 : ℤ) else 0) ≤ quadraticChar (ZMod p) (α - γ) := by
    intro α _
    by_cases h0 : α - γ = 0
    · simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and, h0]
      norm_num
    · rcases quadraticChar_dichotomy h0 with h1 | h1 <;>
        simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and, h1] <;> norm_num
  have hle_pos : finsetQuadSum A γ ≤ (posSet.card : ℤ) := by
    rw [finsetQuadSum_def]
    calc
      ∑ α ∈ A, quadraticChar (ZMod p) (α - γ)
        ≤ ∑ α ∈ A, (if α ∈ posSet then (1 : ℤ) else 0) := Finset.sum_le_sum hupper_term
      _ = ((A ∩ posSet).card : ℤ) := by
          rw [← Finset.sum_filter]
          simp [Finset.filter_mem_eq_inter]
      _ ≤ (posSet.card : ℤ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hge_neg : -(negSet.card : ℤ) ≤ finsetQuadSum A γ := by
    rw [finsetQuadSum_def]
    calc
      -(negSet.card : ℤ) ≤ -((A ∩ negSet).card : ℤ) := by
          have hle : ((A ∩ negSet).card : ℤ) ≤ (negSet.card : ℤ) := by
            exact_mod_cast Finset.card_le_card Finset.inter_subset_right
          linarith
      _ = ∑ α ∈ A, -(if α ∈ negSet then (1 : ℤ) else 0) := by
          rw [Finset.sum_neg_distrib, ← Finset.sum_filter]
          simp [Finset.filter_mem_eq_inter]
      _ ≤ ∑ α ∈ A, quadraticChar (ZMod p) (α - γ) := Finset.sum_le_sum hlower_term
  have hdiv : ((p - 1) / 2 : ℤ) = ((p : ℤ) - 1) / 2 := by omega
  have hpos_z : (posSet.card : ℤ) = ((p : ℤ) - 1) / 2 := by
    rw [hpos_card]
    omega
  have hneg_z : (negSet.card : ℤ) = ((p : ℤ) - 1) / 2 := by
    rw [hneg_card]
    omega
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For an odd prime $p$ and a multiset $B$ with $|B| \le (p + 1) / 2$, the integer residual
satisfies `|liftResidual A B γ| ≤ p`. -/
theorem abs_liftResidual_le_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A : Finset (ZMod p)) {B : Multiset (ZMod p)} (hB : B.card ≤ (p + 1) / 2) (γ : ZMod p) :
    |liftResidual A B γ| ≤ (p : ℤ) := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hA := abs_finsetQuadSum_le_half_pred hp A γ
  have hB' : |multisetQuadSum B γ| ≤ (((p + 1) / 2 : ℕ) : ℤ) :=
    (abs_multisetQuadSum_le_card B γ).trans (Int.ofNat_le.mpr hB)
  have htri : |liftResidual A B γ| ≤ |finsetQuadSum A γ| + |multisetQuadSum B γ| := by
    rw [liftResidual_def]
    exact abs_sub _ _
  have hsum : ((p : ℤ) - 1) / 2 + (((p + 1) / 2 : ℕ) : ℤ) = (p : ℤ) := by omega
  linarith

private lemma liftResidual_eq_val_or_sub_prime_aux {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Finset (ZMod p)} {B : Multiset (ZMod p)} (hB : B.card ≤ (p + 1) / 2)
    {γ z : ZMod p} (hr : (liftResidual A B γ : ZMod p) = z) (hz : z ≠ 0) :
    liftResidual A B γ = (z.val : ℤ) ∨ liftResidual A B γ = (z.val : ℤ) - p := by
  have hle : |liftResidual A B γ| ≤ (p : ℤ) := abs_liftResidual_le_prime hp A hB γ
  have hmod : ((liftResidual A B γ - (z.val : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hr, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
  have hz_pos : (0 : ℤ) < (z.val : ℤ) :=
    Int.natCast_pos.mpr (Nat.pos_of_ne_zero ((ZMod.val_eq_zero z).not.mpr hz))
  have hz_lt : (z.val : ℤ) < p := Int.ofNat_lt.mpr (ZMod.val_lt z)
  have hr_eq : liftResidual A B γ = (z.val : ℤ) + (p : ℤ) * k := by linarith
  have hbound : -(p : ℤ) ≤ (z.val : ℤ) + (p : ℤ) * k ∧
      (z.val : ℤ) + (p : ℤ) * k ≤ (p : ℤ) := by
    rw [← hr_eq]
    exact abs_le.mp hle
  have hk_lt_one : k < 1 := by
    by_contra hk1
    push Not at hk1
    have hmul : (p : ℤ) * 1 ≤ (p : ℤ) * k :=
      mul_le_mul_of_nonneg_left hk1 (Int.natCast_nonneg p)
    linarith
  have hk_gt_neg_two : -2 < k := by
    by_contra hk2
    push Not at hk2
    have hmul : (p : ℤ) * k ≤ (p : ℤ) * (-2) :=
      mul_le_mul_of_nonneg_left hk2 (Int.natCast_nonneg p)
    linarith
  have hk_cases : k = 0 ∨ k = -1 := by omega
  rcases hk_cases with rfl | rfl
  · left
    linarith
  · right
    linarith

/-- When `(liftResidual A B 0 : ZMod p) = 0` and `B.card ≤ (p + 1) / 2`, the integer lift at
`γ = 0` belongs to `{-p, 0, p}`. -/
theorem liftResidual_zero_mem {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Finset (ZMod p)} {B : Multiset (ZMod p)} (hB : B.card ≤ (p + 1) / 2)
    (hr : (liftResidual A B 0 : ZMod p) = 0) :
    liftResidual A B 0 = -(p : ℤ) ∨ liftResidual A B 0 = 0 ∨ liftResidual A B 0 = p := by
  have hle : |liftResidual A B 0| ≤ (p : ℤ) := abs_liftResidual_le_prime hp A hB 0
  have hmod : ((liftResidual A B 0 : ℤ) : ZMod p) = 0 := hr
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
  have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr (Fact.out : p.Prime).pos
  have hbound : -(p : ℤ) ≤ (p : ℤ) * k ∧ (p : ℤ) * k ≤ (p : ℤ) := by
    rw [← hk]
    exact abs_le.mp hle
  have hk_lo : -1 ≤ k := by nlinarith
  have hk_hi : k ≤ 1 := by nlinarith
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · left
    linarith
  · right
    left
    linarith
  · right
    right
    linarith

/-- In the `+γ` branch `(liftResidual A B γ : ZMod p) = γ`, for every `γ ≠ 0` and
`B.card ≤ (p + 1) / 2`, the integer lift `liftResidual A B γ` equals `γ.val` or `γ.val - p`. -/
theorem liftResidual_eq_val_or_sub_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Finset (ZMod p)} {B : Multiset (ZMod p)} (hB : B.card ≤ (p + 1) / 2)
    {γ : ZMod p} (hγ : γ ≠ 0) (hr : (liftResidual A B γ : ZMod p) = γ) :
    liftResidual A B γ = (γ.val : ℤ) ∨ liftResidual A B γ = (γ.val : ℤ) - p :=
  liftResidual_eq_val_or_sub_prime_aux hp hB hr hγ

/-- In the `-γ` branch `(liftResidual A B γ : ZMod p) = -γ`, for every `γ ≠ 0` and
`B.card ≤ (p + 1) / 2`, the integer lift `liftResidual A B γ` equals `p - γ.val` or `-γ.val`. -/
theorem liftResidual_neg_eq_sub_val_or_neg_val {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Finset (ZMod p)} {B : Multiset (ZMod p)} (hB : B.card ≤ (p + 1) / 2)
    {γ : ZMod p} (hγ : γ ≠ 0) (hr : (liftResidual A B γ : ZMod p) = -γ) :
    liftResidual A B γ = (p : ℤ) - (γ.val : ℤ) ∨ liftResidual A B γ = -(γ.val : ℤ) := by
  have hneg_ne : (-γ : ZMod p) ≠ 0 := neg_ne_zero.mpr hγ
  have haux := liftResidual_eq_val_or_sub_prime_aux hp hB hr hneg_ne
  have hval_pos : 0 < γ.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero γ).not.mpr hγ)
  have hval_lt : γ.val < p := ZMod.val_lt γ
  have hcast : ((p - γ.val : ℕ) : ZMod p) = -γ := by
    rw [Nat.cast_sub hval_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  have hval_neg : ((-γ).val : ℤ) = (p : ℤ) - (γ.val : ℤ) := by
    have hnat : (-γ).val = p - γ.val := by
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hnat]
    omega
  rw [hval_neg] at haux
  rcases haux with h | h
  · left
    exact h
  · right
    linarith

private lemma sum_Icc_id_mul_eight {m : ℕ} :
    8 * ∑ k ∈ Finset.Icc 1 m, (k : ℤ) = (2 * (m : ℤ) + 1) ^ 2 - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    linarith

private lemma sum_Icc_min_sub_eq_half_sq {m : ℕ} :
    4 * ∑ k ∈ Finset.Icc 1 (2 * m), min (k : ℤ) ((2 * m + 1 : ℤ) - k) =
      ((2 * m + 1 : ℤ) ^ 2 - 1) := by
  have hsplit : Finset.Icc 1 (2 * m) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
    refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hlo : ∑ k ∈ Finset.Icc 1 m, min (k : ℤ) ((2 * m + 1 : ℤ) - k) =
      ∑ k ∈ Finset.Icc 1 m, (k : ℤ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    exact min_eq_left (by omega)
  have hhi : ∑ k ∈ Finset.Icc (m + 1) (2 * m), min (k : ℤ) ((2 * m + 1 : ℤ) - k) =
      ∑ k ∈ Finset.Icc 1 m, (k : ℤ) := by
    refine Finset.sum_nbij (fun k ↦ 2 * m + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      dsimp only at heq
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      refine ⟨2 * m + 1 - j, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · dsimp only
        omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [min_eq_right (by omega)]
      omega
  rw [hsplit, Finset.sum_union hdisj, hlo, hhi]
  have hid := sum_Icc_id_mul_eight (m := m)
  linarith

/-- In either the `+γ` or `-γ` sign branch, `4 * ∑ γ, |liftResidual A B γ| ≥ p ^ 2 - 1`. -/
theorem four_mul_sum_abs_liftResidual_ge {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Finset (ZMod p)} {B : Multiset (ZMod p)} (hB : B.card ≤ (p + 1) / 2)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hcong : ∀ γ : ZMod p, (liftResidual A B γ : ZMod p) = (ε : ZMod p) * γ) :
    (p : ℤ) ^ 2 - 1 ≤ 4 * ∑ γ : ZMod p, |liftResidual A B γ| := by
  have hp_odd : Odd p := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp
  obtain ⟨m, hm⟩ := hp_odd
  have hpt : ∀ γ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      min (γ.val : ℤ) ((p : ℤ) - (γ.val : ℤ)) ≤ |liftResidual A B γ| := by
    intro γ hγ
    have hγ0 : γ ≠ 0 := Finset.ne_of_mem_erase hγ
    rcases hε with rfl | rfl
    · have hr : (liftResidual A B γ : ZMod p) = γ := by simpa using hcong γ
      rcases liftResidual_eq_val_or_sub_prime hp hB hγ0 hr with h1 | h1
      · rw [h1, abs_of_nonneg (Int.natCast_nonneg _)]
        exact min_le_left _ _
      · have hle : (γ.val : ℤ) ≤ (p : ℤ) := Int.ofNat_le.mpr (ZMod.val_lt γ).le
        rw [h1, abs_sub_comm, abs_of_nonneg (by linarith)]
        exact min_le_right _ _
    · have hr : (liftResidual A B γ : ZMod p) = -γ := by simpa using hcong γ
      rcases liftResidual_neg_eq_sub_val_or_neg_val hp hB hγ0 hr with h1 | h1
      · have hle : (γ.val : ℤ) ≤ (p : ℤ) := Int.ofNat_le.mpr (ZMod.val_lt γ).le
        rw [h1, abs_of_nonneg (by linarith)]
        exact min_le_right _ _
      · rw [h1, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
        exact min_le_left _ _
  have hbij :
      ∑ γ ∈ (Finset.univ : Finset (ZMod p)).erase 0, min (γ.val : ℤ) ((p : ℤ) - (γ.val : ℤ)) =
        ∑ k ∈ Finset.Icc 1 (p - 1), min (k : ℤ) ((p : ℤ) - k) := by
    refine Finset.sum_nbij ZMod.val ?_ ?_ ?_ ?_
    · intro γ hγ
      have hγ0 : γ ≠ 0 := Finset.ne_of_mem_erase hγ
      have hpos : 0 < γ.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero γ).not.mpr hγ0)
      have hlt : γ.val < p := ZMod.val_lt γ
      simp only [Finset.mem_Icc]
      omega
    · intro γ₁ _ γ₂ _ h
      exact ZMod.val_injective p h
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      refine ⟨(k : ZMod p), ?_, ZMod.val_natCast_of_lt (by omega)⟩
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      intro hk0
      have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hk0
      have hle : p ≤ k := Nat.le_of_dvd (by omega) hdvd
      omega
    · intro _ _
      rfl
  have hsum_ge :
      ∑ k ∈ Finset.Icc 1 (p - 1), min (k : ℤ) ((p : ℤ) - k) ≤
        ∑ γ : ZMod p, |liftResidual A B γ| := by
    rw [← hbij]
    calc
      ∑ γ ∈ (Finset.univ : Finset (ZMod p)).erase 0, min (γ.val : ℤ) ((p : ℤ) - (γ.val : ℤ))
        ≤ ∑ γ ∈ (Finset.univ : Finset (ZMod p)).erase 0, |liftResidual A B γ| :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ γ : ZMod p, |liftResidual A B γ| := by
          rw [← Finset.sum_erase_add (s := Finset.univ)
            (f := fun γ : ZMod p ↦ |liftResidual A B γ|) (Finset.mem_univ (0 : ZMod p))]
          linarith [abs_nonneg (liftResidual A B 0)]
  have hp_eq : (p : ℤ) = 2 * m + 1 := by
    rw [hm]
    push_cast
    rfl
  have hp_sub : p - 1 = 2 * m := by omega
  have hid : 4 * ∑ k ∈ Finset.Icc 1 (p - 1), min (k : ℤ) ((p : ℤ) - k) = (p : ℤ) ^ 2 - 1 := by
    rw [hp_sub, hp_eq]
    exact sum_Icc_min_sub_eq_half_sq
  linarith

/-- Second-moment lower bound for `B` in real form with the exact constants
`((p ^ 2 - 1) / 4 - (1 / 2) * p ^ (3 / 2))`. -/
theorem prime_mul_sqrt_sum_count_sq_ge {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Finset (ZMod p)} {B : Multiset (ZMod p)} (hB : B.card ≤ (p + 1) / 2)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hcong : ∀ γ : ZMod p, (liftResidual A B γ : ZMod p) = (ε : ZMod p) * γ) :
    ((p : ℝ) ^ 2 - 1) / 4 - (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) ≤
      (p : ℝ) * Real.sqrt (∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2)) := by
  have htri : ∑ γ : ZMod p, |(liftResidual A B γ : ℝ)| -
      ∑ γ : ZMod p, |(finsetQuadSum A γ : ℝ)| ≤
      ∑ γ : ZMod p, |(multisetQuadSum B γ : ℝ)| := by
    have hpt : ∀ γ : ZMod p,
        |(liftResidual A B γ : ℝ)| - |(finsetQuadSum A γ : ℝ)| ≤
          |(multisetQuadSum B γ : ℝ)| := by
      intro γ
      have heq : (liftResidual A B γ : ℝ) =
          (finsetQuadSum A γ : ℝ) - (multisetQuadSum B γ : ℝ) := by
        exact_mod_cast liftResidual_def A B γ
      have hsub := abs_sub ((finsetQuadSum A γ : ℝ)) ((multisetQuadSum B γ : ℝ))
      rw [← heq] at hsub
      linarith
    calc
      ∑ γ : ZMod p, |(liftResidual A B γ : ℝ)| - ∑ γ : ZMod p, |(finsetQuadSum A γ : ℝ)|
        = ∑ γ : ZMod p, (|(liftResidual A B γ : ℝ)| - |(finsetQuadSum A γ : ℝ)|) := by
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ γ : ZMod p, |(multisetQuadSum B γ : ℝ)| :=
          Finset.sum_le_sum fun γ _ ↦ hpt γ
  have h4 : (p : ℝ) ^ 2 - 1 ≤ 4 * ∑ γ : ZMod p, |(liftResidual A B γ : ℝ)| := by
    exact_mod_cast four_mul_sum_abs_liftResidual_ge hp hB hε hcong
  have hA : ∑ γ : ZMod p, |(finsetQuadSum A γ : ℝ)| ≤ (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) := by
    simpa [finsetQuadSum_def] using sum_abs_sum_quadraticChar_le hp A
  have hBsum : ∑ γ : ZMod p, |(multisetQuadSum B γ : ℝ)| ≤
      (p : ℝ) * Real.sqrt (∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2)) := by
    simpa [multisetQuadSum_def] using sum_abs_multiset_quadraticChar_le hp B
  linarith

/-- Companion second-moment lower bound matching the paper's `p ^ 2 / 4 - p ^ (3 / 2)`
expression. -/
theorem prime_mul_sqrt_sum_count_sq_ge_paper {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Finset (ZMod p)} {B : Multiset (ZMod p)} (hB : B.card ≤ (p + 1) / 2)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hcong : ∀ γ : ZMod p, (liftResidual A B γ : ZMod p) = (ε : ZMod p) * γ) :
    (p : ℝ) ^ 2 / 4 - (p : ℝ) ^ ((3 : ℝ) / 2) ≤
      (p : ℝ) * Real.sqrt (∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2)) := by
  have hp3 : (3 : ℝ) ≤ p := by
    have hp_prime : p.Prime := Fact.out
    have hp2 : 2 ≤ p := hp_prime.two_le
    exact_mod_cast (by omega : 3 ≤ p)
  have hp_nonneg : (0 : ℝ) ≤ p := by linarith
  have hsqrt_ge : 1 ≤ Real.sqrt p := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hrpow : (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) * Real.sqrt p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hp_nonneg (by norm_num)]
    norm_num
  have hgap : (p : ℝ) ^ 2 / 4 - (p : ℝ) ^ ((3 : ℝ) / 2) ≤
      ((p : ℝ) ^ 2 - 1) / 4 - (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) := by
    have hp32_ge : (3 : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [hrpow]
      nlinarith
    linarith
  exact hgap.trans (prime_mul_sqrt_sum_count_sq_ge hp hB hε hcong)

/-! ### Lemma 3.1: High-Multiplicity Element in `B` -/

private lemma moment_lower_bound_ge_of_500 {p : ℕ} (hp500 : 500 ≤ p) :
    (2276 / 10000 : ℝ) * (p : ℝ) ^ 2 ≤
      ((p : ℝ) ^ 2 - 1) / 4 - (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) := by
  have hp_real : (500 : ℝ) ≤ p := by exact_mod_cast hp500
  have hp_nonneg : (0 : ℝ) ≤ p := by linarith
  have hs_ge : (2236 / 100 : ℝ) ≤ Real.sqrt p := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hs_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_nonneg
  have hrpow : (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) * Real.sqrt p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hp_nonneg (by norm_num)]
    norm_num
  rw [hrpow]
  have h1 : (1 / 2 : ℝ) * (p : ℝ) * Real.sqrt p ≤ (224 / 10000 : ℝ) * (p : ℝ) ^ 2 - 1 / 4 := by
    have hs3 : (11179 : ℝ) ≤ (Real.sqrt p) ^ 3 := by
      have hsq : (2236 / 100 : ℝ) ^ 2 ≤ (Real.sqrt p) ^ 2 := by nlinarith
      nlinarith
    have hdiff : 1 / 4 ≤ (Real.sqrt p) ^ 3 * ((224 / 10000 : ℝ) * Real.sqrt p - 1 / 2) := by
      have hlin : (864 / 1000000 : ℝ) ≤ (224 / 10000 : ℝ) * Real.sqrt p - 1 / 2 := by linarith
      nlinarith
    have hid : (Real.sqrt p) ^ 3 * ((224 / 10000 : ℝ) * Real.sqrt p - 1 / 2) =
        (224 / 10000 : ℝ) * (p : ℝ) ^ 2 - (1 / 2 : ℝ) * (p : ℝ) * Real.sqrt p := by
      calc
        (Real.sqrt p) ^ 3 * ((224 / 10000 : ℝ) * Real.sqrt p - 1 / 2)
          = (224 / 10000 : ℝ) * ((Real.sqrt p * Real.sqrt p) * (Real.sqrt p * Real.sqrt p)) -
              (1 / 2 : ℝ) * (Real.sqrt p * Real.sqrt p) * Real.sqrt p := by ring
        _ = (224 / 10000 : ℝ) * (p : ℝ) ^ 2 - (1 / 2 : ℝ) * (p : ℝ) * Real.sqrt p := by
            rw [hs_sq, ← sq]
    linarith
  linarith

/-- Effective high-multiplicity extraction for `500 ≤ p`: any multiset `B` with
`1 ≤ B.card ≤ (p + 1) / 2` satisfying the second-moment lower bound contains an element `β'` of
multiplicity at least `B.card / 5` and `(p - 1) / 10`. -/
theorem exists_mem_count_ge_card_div_five_and_prime_sub_one_div_ten {p : ℕ}
    (hp500 : 500 ≤ p) {B : Multiset (ZMod p)} (hB_pos : 1 ≤ B.card)
    (hB_le : B.card ≤ (p + 1) / 2)
    (hmoment : ((p : ℝ) ^ 2 - 1) / 4 - (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) ≤
      (p : ℝ) * Real.sqrt (∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2))) :
    ∃ β' ∈ B, (B.card : ℝ) / 5 ≤ (B.count β' : ℝ) ∧ ((p : ℝ) - 1) / 10 ≤ (B.count β' : ℝ) := by
  have hne : B.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    exact Multiset.card_pos.mp (by omega)
  obtain ⟨β', hβ'_mem, hβ'_max⟩ := B.toFinset.exists_max_image B.count hne
  refine ⟨β', Multiset.mem_toFinset.mp hβ'_mem, ?_⟩
  have hsum_count : ∑ u ∈ B.toFinset, (B.count u : ℝ) = (B.card : ℝ) := by
    exact_mod_cast B.toFinset_sum_count_eq
  have hsum_sq_le : ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2) ≤
      (B.count β' : ℝ) * (B.card : ℝ) := by
    calc
      ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2)
        = ∑ u ∈ B.toFinset, (B.count u : ℝ) * (B.count u : ℝ) := by
          refine Finset.sum_congr rfl fun u _ ↦ sq _
      _ ≤ ∑ u ∈ B.toFinset, (B.count β' : ℝ) * (B.count u : ℝ) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hle : (B.count u : ℝ) ≤ (B.count β' : ℝ) := by
            exact_mod_cast hβ'_max u hu
          exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      _ = (B.count β' : ℝ) * (B.card : ℝ) := by
          rw [← Finset.mul_sum, hsum_count]
  have hp_real : (500 : ℝ) ≤ p := by exact_mod_cast hp500
  have hp_pos : (0 : ℝ) < p := by linarith
  have hA_ge : (2276 / 10000 : ℝ) * (p : ℝ) ^ 2 ≤
      (p : ℝ) * Real.sqrt (∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2)) :=
    (moment_lower_bound_ge_of_500 hp500).trans hmoment
  have hA_sq : ((2276 / 10000 : ℝ) * (p : ℝ) ^ 2) ^ 2 ≤
      (p : ℝ) ^ 2 * ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2) := by
    have hnn : 0 ≤ (2276 / 10000 : ℝ) * (p : ℝ) ^ 2 := by positivity
    have hsum_nn : 0 ≤ ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq := pow_le_pow_left₀ hnn hA_ge 2
    simp only [mul_pow, Real.sq_sqrt hsum_nn] at hsq
    rw [mul_pow]
    exact hsq
  have hB_real_le : (B.card : ℝ) ≤ ((p : ℝ) + 1) / 2 := by
    have h2 : 2 * B.card ≤ p + 1 := by omega
    have h2r : 2 * (B.card : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast h2
    linarith
  have hB_card_nn : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  constructor
  · by_contra hlt
    push Not at hlt
    have hsq_lt : (p : ℝ) ^ 2 * ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2) ≤
        (p : ℝ) ^ 2 * (((p : ℝ) + 1) ^ 2 / 20) := by
      have h1 : ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2) ≤ (B.card : ℝ) ^ 2 / 5 := by
        have hmul : (B.count β' : ℝ) * (B.card : ℝ) ≤ ((B.card : ℝ) / 5) * (B.card : ℝ) :=
          mul_le_mul_of_nonneg_right hlt.le hB_card_nn
        linarith
      have h2 : (B.card : ℝ) ^ 2 / 5 ≤ ((p : ℝ) + 1) ^ 2 / 20 := by
        have hsqB : (B.card : ℝ) ^ 2 ≤ (((p : ℝ) + 1) / 2) ^ 2 :=
          pow_le_pow_left₀ hB_card_nn hB_real_le 2
        linarith
      nlinarith [sq_nonneg (p : ℝ)]
    have hp1_le : (p : ℝ) + 1 ≤ (501 / 500 : ℝ) * (p : ℝ) := by linarith
    have hp1_sq : ((p : ℝ) + 1) ^ 2 ≤ ((501 / 500 : ℝ) * (p : ℝ)) ^ 2 := by nlinarith
    have hcontra : (p : ℝ) ^ 2 * (((p : ℝ) + 1) ^ 2 / 20) <
        ((2276 / 10000 : ℝ) * (p : ℝ) ^ 2) ^ 2 := by
      have hp4_pos : 0 < (p : ℝ) ^ 4 := by positivity
      nlinarith
    linarith
  · by_contra hlt
    push Not at hlt
    have hsq_lt : (p : ℝ) ^ 2 * ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2) ≤
        (p : ℝ) ^ 4 / 20 := by
      have h1 : ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2) ≤
          (((p : ℝ) - 1) / 10) * (((p : ℝ) + 1) / 2) := by
        have hmul : (B.count β' : ℝ) * (B.card : ℝ) ≤ (((p : ℝ) - 1) / 10) * (B.card : ℝ) :=
          mul_le_mul_of_nonneg_right hlt.le hB_card_nn
        have hm2 : (((p : ℝ) - 1) / 10) * (B.card : ℝ) ≤
            (((p : ℝ) - 1) / 10) * (((p : ℝ) + 1) / 2) :=
          mul_le_mul_of_nonneg_left hB_real_le (by linarith)
        linarith
      have h2 : (((p : ℝ) - 1) / 10) * (((p : ℝ) + 1) / 2) ≤ (p : ℝ) ^ 2 / 20 := by
        nlinarith
      nlinarith [sq_nonneg (p : ℝ)]
    have hcontra : (p : ℝ) ^ 4 / 20 < ((2276 / 10000 : ℝ) * (p : ℝ) ^ 2) ^ 2 := by
      have hp4_pos : 0 < (p : ℝ) ^ 4 := by positivity
      nlinarith
    linarith

/-- Non-vacuity witness for the high-multiplicity extraction hypotheses: for every prime
`p ≥ 500`, the multiset `Multiset.replicate ((p + 1) / 2) (0 : ZMod p)` satisfies all hypotheses
of `exists_mem_count_ge_card_div_five_and_prime_sub_one_div_ten`. -/
theorem exists_multiset_satisfying_lemma31_hypotheses {p : ℕ} [Fact p.Prime] (hp500 : 500 ≤ p) :
    ∃ B : Multiset (ZMod p),
      1 ≤ B.card ∧
      B.card ≤ (p + 1) / 2 ∧
      ((p : ℝ) ^ 2 - 1) / 4 - (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) ≤
        (p : ℝ) * Real.sqrt (∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2)) := by
  let k : ℕ := (p + 1) / 2
  have hk_pos : 1 ≤ k := by omega
  have hk_ne : k ≠ 0 := by omega
  let B : Multiset (ZMod p) := Multiset.replicate k (0 : ZMod p)
  refine ⟨B, ?_, ?_, ?_⟩
  · simpa [B] using hk_pos
  · simp [B, k]
  · have htoFinset : B.toFinset = {(0 : ZMod p)} := by
      ext u
      simp [B, hk_ne]
    have hcount : B.count (0 : ZMod p) = k := by simp [B]
    have hsum : ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2) = (k : ℝ) ^ 2 := by
      rw [htoFinset, Finset.sum_singleton, hcount]
    rw [hsum, Real.sqrt_sq (Nat.cast_nonneg k)]
    have hk_ge : (p : ℝ) / 2 ≤ (k : ℝ) := by
      have h2 : p ≤ 2 * k := by omega
      have h2r : (p : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h2
      linarith
    have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hrhs_ge : (p : ℝ) ^ 2 / 2 ≤ (p : ℝ) * (k : ℝ) := by nlinarith
    have hrpow_nn : 0 ≤ (p : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    nlinarith

/-! ### Lemma 3.2 and Corollary 3.4 in Both Sign Branches -/

/-- Bad shifts in the `+γ` branch where `liftResidual A B γ = γ.val - p`. -/
def gammaNegP {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (B : Multiset (ZMod p)) :
    Finset (ZMod p) :=
  Finset.univ.filter fun γ : ZMod p ↦ liftResidual A B γ = (γ.val : ℤ) - p

/-- Definitional unfolding of `gammaNegP`. -/
theorem gammaNegP_def {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (B : Multiset (ZMod p)) :
    gammaNegP A B = Finset.univ.filter fun γ : ZMod p ↦ liftResidual A B γ = (γ.val : ℤ) - p := by
  rfl

/-- Membership characterization for `gammaNegP`. -/
@[simp, grind =]
theorem mem_gammaNegP_iff {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {B : Multiset (ZMod p)}
    {γ : ZMod p} :
    γ ∈ gammaNegP A B ↔ liftResidual A B γ = (γ.val : ℤ) - p := by
  simp [gammaNegP]

/-- Bad shifts in the `-γ` branch where `liftResidual A B γ = -γ.val`. -/
def gammaNegVal {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (B : Multiset (ZMod p)) :
    Finset (ZMod p) :=
  Finset.univ.filter fun γ : ZMod p ↦ liftResidual A B γ = -(γ.val : ℤ)

/-- Definitional unfolding of `gammaNegVal`. -/
theorem gammaNegVal_def {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (B : Multiset (ZMod p)) :
    gammaNegVal A B = Finset.univ.filter fun γ : ZMod p ↦ liftResidual A B γ = -(γ.val : ℤ) := by
  rfl

/-- Membership characterization for `gammaNegVal`. -/
@[simp, grind =]
theorem mem_gammaNegVal_iff {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {B : Multiset (ZMod p)}
    {γ : ZMod p} :
    γ ∈ gammaNegVal A B ↔ liftResidual A B γ = -(γ.val : ℤ) := by
  simp [gammaNegVal]

private lemma card_le_twenty_one_mul_sqrt_of_finsetQuadSum_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A : Finset (ZMod p)) (Γ : Finset (ZMod p))
    (hpt : 442 ≤ p → ∀ γ ∈ Γ, (finsetQuadSum A γ : ℝ) ≤ 1 / 2 - (p : ℝ) / 40) :
    (Γ.card : ℝ) ≤ 21 * Real.sqrt p := by
  by_cases hp441 : p ≤ 441
  · have hcard : (Γ.card : ℝ) ≤ (p : ℝ) := by
      have h1 : Γ.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ Γ
      rw [ZMod.card] at h1
      exact_mod_cast h1
    have hsqrt : Real.sqrt p ≤ 21 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have hp_le : (p : ℝ) ≤ 441 := by exact_mod_cast hp441
      linarith
    have hmul : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg p)
    have hle : (p : ℝ) ≤ 21 * Real.sqrt p := by
      nlinarith [Real.sqrt_nonneg p]
    exact hcard.trans hle
  · push Not at hp441
    have hp442 : 442 ≤ p := hp441
    have hpt' := hpt hp442
    have hp_real : (442 : ℝ) ≤ p := by exact_mod_cast hp442
    have hstep_pos : 0 < (p : ℝ) / 40 - 1 / 2 := by linarith
    have hsum_ge : (Γ.card : ℝ) * ((p : ℝ) / 40 - 1 / 2) ≤
        ∑ γ ∈ Γ, |(finsetQuadSum A γ : ℝ)| := by
      calc
        (Γ.card : ℝ) * ((p : ℝ) / 40 - 1 / 2)
          = ∑ _γ ∈ Γ, ((p : ℝ) / 40 - 1 / 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ γ ∈ Γ, |(finsetQuadSum A γ : ℝ)| := by
            refine Finset.sum_le_sum fun γ hγ ↦ ?_
            have hle := hpt' γ hγ
            have hneg : (p : ℝ) / 40 - 1 / 2 ≤ -(finsetQuadSum A γ : ℝ) := by linarith
            exact hneg.trans (neg_le_abs _)
    have hsum_le : ∑ γ ∈ Γ, |(finsetQuadSum A γ : ℝ)| ≤ (1 / 2 : ℝ) * (p : ℝ) * Real.sqrt p := by
      calc
        ∑ γ ∈ Γ, |(finsetQuadSum A γ : ℝ)|
          ≤ ∑ γ : ZMod p, |(finsetQuadSum A γ : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Γ) fun _ _ _ ↦ abs_nonneg _
        _ ≤ (1 / 2 : ℝ) * (p : ℝ) * Real.sqrt p := by
            simpa [finsetQuadSum_def] using sum_abs_sum_quadraticChar_le_mul_sqrt hp A
    have hmul1 : (Γ.card : ℝ) * ((p : ℝ) - 20) ≤ 20 * (p : ℝ) * Real.sqrt p := by linarith
    have hmul2 : 20 * (p : ℝ) * Real.sqrt p ≤ (21 * Real.sqrt p) * ((p : ℝ) - 20) := by
      have hsqrt_nn : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
      nlinarith
    have hp20_pos : 0 < (p : ℝ) - 20 := by linarith
    exact le_of_mul_le_mul_right (hmul1.trans hmul2) hp20_pos

/-- Upper bound on bad `+γ` shifts in `shortWindow p` (valid for every odd prime `p`): at most
`21 * √p` elements `γ ∈ shortWindow p` satisfy `liftResidual A B γ = γ.val - p`. -/
theorem card_shortWindow_inter_gammaNegP_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A : Finset (ZMod p)) {B : Multiset (ZMod p)} (hB : B.card ≤ (p + 1) / 2) :
    ((shortWindow p ∩ gammaNegP A B).card : ℝ) ≤ 21 * Real.sqrt p := by
  refine card_le_twenty_one_mul_sqrt_of_finsetQuadSum_le hp A (shortWindow p ∩ gammaNegP A B) ?_
  intro _ γ hγ
  rw [Finset.mem_inter, mem_shortWindow_iff, mem_gammaNegP_iff] at hγ
  have hval : (γ.val : ℝ) ≤ 19 * (p : ℝ) / 40 := hγ.1.2
  have hres : (liftResidual A B γ : ℝ) = (γ.val : ℝ) - (p : ℝ) := by exact_mod_cast hγ.2
  have hA_eq : (finsetQuadSum A γ : ℝ) = (multisetQuadSum B γ : ℝ) + (liftResidual A B γ : ℝ) := by
    exact_mod_cast finsetQuadSum_eq_multisetQuadSum_add_liftResidual A B γ
  have hB_le_real : (multisetQuadSum B γ : ℝ) ≤ ((p : ℝ) + 1) / 2 := by
    have h1 : |multisetQuadSum B γ| ≤ (B.card : ℤ) := abs_multisetQuadSum_le_card B γ
    have hBz : (B.card : ℤ) ≤ (((p + 1) / 2 : ℕ) : ℤ) := Int.ofNat_le.mpr hB
    have h2 : multisetQuadSum B γ ≤ (((p + 1) / 2 : ℕ) : ℤ) := (le_abs_self _).trans (h1.trans hBz)
    have h3 : (((p + 1) / 2 : ℕ) : ℝ) ≤ ((p : ℝ) + 1) / 2 := by
      have hmul : 2 * ((p + 1) / 2) ≤ p + 1 := Nat.mul_div_le (p + 1) 2
      have hmul_r : 2 * (((p + 1) / 2 : ℕ) : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hmul
      linarith
    have h2r : (multisetQuadSum B γ : ℝ) ≤ (((p + 1) / 2 : ℕ) : ℝ) := by
      have h := (Int.cast_le (R := ℝ)).mpr h2
      rwa [Int.cast_natCast] at h
    linarith
  linarith

/-- Reflected upper bound on bad `-γ` shifts in `reflectedWindow p` (valid for every odd prime
`p`): at most `21 * √p` elements `γ ∈ reflectedWindow p` satisfy
`liftResidual A B γ = -γ.val`. -/
theorem card_reflectedWindow_inter_gammaNegVal_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A : Finset (ZMod p)) {B : Multiset (ZMod p)} (hB : B.card ≤ (p + 1) / 2) :
    ((reflectedWindow p ∩ gammaNegVal A B).card : ℝ) ≤ 21 * Real.sqrt p := by
  refine card_le_twenty_one_mul_sqrt_of_finsetQuadSum_le hp A
    (reflectedWindow p ∩ gammaNegVal A B) ?_
  intro _ γ hγ
  rw [Finset.mem_inter, mem_reflectedWindow_iff, mem_gammaNegVal_iff] at hγ
  have hval : 21 * (p : ℝ) / 40 ≤ (γ.val : ℝ) := hγ.1.1
  have hres : (liftResidual A B γ : ℝ) = -(γ.val : ℝ) := by exact_mod_cast hγ.2
  have hA_eq : (finsetQuadSum A γ : ℝ) = (multisetQuadSum B γ : ℝ) + (liftResidual A B γ : ℝ) := by
    exact_mod_cast finsetQuadSum_eq_multisetQuadSum_add_liftResidual A B γ
  have hB_le_real : (multisetQuadSum B γ : ℝ) ≤ ((p : ℝ) + 1) / 2 := by
    have h1 : |multisetQuadSum B γ| ≤ (B.card : ℤ) := abs_multisetQuadSum_le_card B γ
    have hBz : (B.card : ℤ) ≤ (((p + 1) / 2 : ℕ) : ℤ) := Int.ofNat_le.mpr hB
    have h2 : multisetQuadSum B γ ≤ (((p + 1) / 2 : ℕ) : ℤ) := (le_abs_self _).trans (h1.trans hBz)
    have h3 : (((p + 1) / 2 : ℕ) : ℝ) ≤ ((p : ℝ) + 1) / 2 := by
      have hmul : 2 * ((p + 1) / 2) ≤ p + 1 := Nat.mul_div_le (p + 1) 2
      have hmul_r : 2 * (((p + 1) / 2 : ℕ) : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hmul
      linarith
    have h2r : (multisetQuadSum B γ : ℝ) ≤ (((p + 1) / 2 : ℕ) : ℝ) := by
      have h := (Int.cast_le (R := ℝ)).mpr h2
      rwa [Int.cast_natCast] at h
    linarith
  linarith

/-- Lower bound on good `+γ` shifts in `shortWindow p` (valid for every odd prime `p`): for every
`β' ∈ ZMod p`, at least `p / 80 - (1 / 2) * √p * log p - 21 * √p` elements `γ ∈ shortWindow p`
satisfy `quadraticChar (ZMod p) (β' - γ) = 1` and `liftResidual A B γ = γ.val`. -/
theorem card_shortWindow_good_ge {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Finset (ZMod p)} {B : Multiset (ZMod p)} (hB : B.card ≤ (p + 1) / 2)
    (hr : ∀ γ : ZMod p, (liftResidual A B γ : ZMod p) = γ) (β' : ZMod p) :
    (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p - 21 * Real.sqrt p ≤
      (((shortWindow p).filter fun γ ↦
        quadraticChar (ZMod p) (β' - γ) = 1 ∧ liftResidual A B γ = (γ.val : ℤ)).card : ℝ) := by
  let S_all : Finset (ZMod p) :=
    (shortWindow p).filter fun γ ↦ quadraticChar (ZMod p) (β' - γ) = 1
  let S_good : Finset (ZMod p) :=
    (shortWindow p).filter fun γ ↦
      quadraticChar (ZMod p) (β' - γ) = 1 ∧ liftResidual A B γ = (γ.val : ℤ)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsub : S_all ⊆ S_good ∪ (shortWindow p ∩ gammaNegP A B) := by
    intro γ hγ
    simp only [S_all, Finset.mem_filter, mem_shortWindow_iff] at hγ
    have hγ0 : γ ≠ 0 := by
      intro h0
      rw [h0, ZMod.val_zero, Nat.cast_zero] at hγ
      linarith [hγ.1.1]
    rcases liftResidual_eq_val_or_sub_prime hp hB hγ0 (hr γ) with hpos | hneg
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨mem_shortWindow_iff.mpr hγ.1, hγ.2, hpos⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨mem_shortWindow_iff.mpr hγ.1, mem_gammaNegP_iff.mpr hneg⟩)
  have hcard_le : (S_all.card : ℝ) ≤
      (S_good.card : ℝ) + ((shortWindow p ∩ gammaNegP A B).card : ℝ) := by
    have hnat : S_all.card ≤ S_good.card + (shortWindow p ∩ gammaNegP A B).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hlow := card_shortWindow_quadraticChar_sub_eq_one_ge hp β'
  have hbad := card_shortWindow_inter_gammaNegP_le hp A hB
  change (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p ≤ (S_all.card : ℝ) at hlow
  change (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p - 21 * Real.sqrt p ≤
    (S_good.card : ℝ)
  linarith

/-- Reflected lower bound on good `-γ` shifts in `reflectedWindow p` (valid for every odd prime
`p`): for every `β' ∈ ZMod p`, at least `p / 80 - (1 / 2) * √p * log p - 21 * √p` elements
`γ ∈ reflectedWindow p` satisfy `quadraticChar (ZMod p) (β' - γ) = 1` and
`liftResidual A B γ = p - γ.val`. -/
theorem card_reflectedWindow_good_ge {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Finset (ZMod p)} {B : Multiset (ZMod p)} (hB : B.card ≤ (p + 1) / 2)
    (hr : ∀ γ : ZMod p, (liftResidual A B γ : ZMod p) = -γ) (β' : ZMod p) :
    (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p - 21 * Real.sqrt p ≤
      (((reflectedWindow p).filter fun γ ↦
        quadraticChar (ZMod p) (β' - γ) = 1 ∧
          liftResidual A B γ = (p : ℤ) - (γ.val : ℤ)).card : ℝ) := by
  let S_all : Finset (ZMod p) :=
    (reflectedWindow p).filter fun γ ↦ quadraticChar (ZMod p) (β' - γ) = 1
  let S_good : Finset (ZMod p) :=
    (reflectedWindow p).filter fun γ ↦
      quadraticChar (ZMod p) (β' - γ) = 1 ∧ liftResidual A B γ = (p : ℤ) - (γ.val : ℤ)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsub : S_all ⊆ S_good ∪ (reflectedWindow p ∩ gammaNegVal A B) := by
    intro γ hγ
    simp only [S_all, Finset.mem_filter, mem_reflectedWindow_iff] at hγ
    have hγ0 : γ ≠ 0 := by
      intro h0
      rw [h0, ZMod.val_zero, Nat.cast_zero] at hγ
      linarith [hγ.1.1]
    rcases liftResidual_neg_eq_sub_val_or_neg_val hp hB hγ0 (hr γ) with hpos | hneg
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨mem_reflectedWindow_iff.mpr hγ.1, hγ.2, hpos⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨mem_reflectedWindow_iff.mpr hγ.1, mem_gammaNegVal_iff.mpr hneg⟩)
  have hcard_le : (S_all.card : ℝ) ≤
      (S_good.card : ℝ) + ((reflectedWindow p ∩ gammaNegVal A B).card : ℝ) := by
    have hnat : S_all.card ≤ S_good.card + (reflectedWindow p ∩ gammaNegVal A B).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hlow := card_reflectedWindow_quadraticChar_sub_eq_one_ge hp β'
  have hbad := card_reflectedWindow_inter_gammaNegVal_le hp A hB
  change (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p ≤ (S_all.card : ℝ) at hlow
  change (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p - 21 * Real.sqrt p ≤
    (S_good.card : ℝ)
  linarith

/-! ### Final Contradiction and Theorem 1.1 -/

/-- Pointwise lower bound on `multisetQuadSum B γ` when a high-multiplicity element `β' ∈ B`
satisfies `quadraticChar (ZMod p) (β' - γ) = 1`. -/
theorem lower_bound_multisetQuadSum_of_count_ge {p : ℕ} [Fact p.Prime]
    {B : Multiset (ZMod p)} (hB_le : B.card ≤ (p + 1) / 2)
    {β' : ZMod p} (hβ'_mem : β' ∈ B) (hβ'_count : ((p : ℝ) - 1) / 10 ≤ (B.count β' : ℝ))
    {γ : ZMod p} (hqr : quadraticChar (ZMod p) (β' - γ) = 1) :
    -((p : ℝ) + 1) / 2 + ((p : ℝ) - 1) / 5 ≤ (multisetQuadSum B γ : ℝ) := by
  have hβ'_fin : β' ∈ B.toFinset := Multiset.mem_toFinset.mpr hβ'_mem
  have hsum_split : multisetQuadSum B γ =
      (B.count β' : ℤ) * quadraticChar (ZMod p) (β' - γ) +
        ∑ u ∈ B.toFinset.erase β', (B.count u : ℤ) * quadraticChar (ZMod p) (u - γ) := by
    rw [multisetQuadSum_eq_sum_toFinset_count]
    exact (Finset.add_sum_erase B.toFinset
      (fun u ↦ (B.count u : ℤ) * quadraticChar (ZMod p) (u - γ)) hβ'_fin).symm
  have hrest_ge : -(∑ u ∈ B.toFinset.erase β', (B.count u : ℤ)) ≤
      ∑ u ∈ B.toFinset.erase β', (B.count u : ℤ) * quadraticChar (ZMod p) (u - γ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hq_ge : (-1 : ℤ) ≤ quadraticChar (ZMod p) (u - γ) := by
      by_cases h0 : u - γ = 0
      · simp [h0]
      · rcases quadraticChar_dichotomy h0 with h1 | h1 <;> linarith
    have hmul := mul_le_mul_of_nonneg_left hq_ge (Int.natCast_nonneg (B.count u))
    linarith
  have hcount_split : (B.count β' : ℤ) + ∑ u ∈ B.toFinset.erase β', (B.count u : ℤ) =
      (B.card : ℤ) := by
    have hsum_all : ∑ u ∈ B.toFinset, (B.count u : ℤ) = (B.card : ℤ) := by
      exact_mod_cast B.toFinset_sum_count_eq
    rw [← hsum_all]
    exact Finset.add_sum_erase B.toFinset (fun u ↦ (B.count u : ℤ)) hβ'_fin
  have hz_ge : 2 * (B.count β' : ℤ) - (B.card : ℤ) ≤ multisetQuadSum B γ := by
    rw [hsum_split, hqr, mul_one]
    linarith
  have hr_ge : 2 * (B.count β' : ℝ) - (B.card : ℝ) ≤ (multisetQuadSum B γ : ℝ) := by
    exact_mod_cast hz_ge
  have hB_real_le : (B.card : ℝ) ≤ ((p : ℝ) + 1) / 2 := by
    have h2 : 2 * B.card ≤ p + 1 := by omega
    have h2r : 2 * (B.card : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast h2
    linarith
  linarith

/-- Paper-worded companion to `lower_bound_multisetQuadSum_of_count_ge` matching the exact
`-(p + 1) / 2 + p / 10` expression on `main.tex` line 498. -/
theorem lower_bound_multisetQuadSum_of_count_ge_paper {p : ℕ} [Fact p.Prime]
    {B : Multiset (ZMod p)} (hB_le : B.card ≤ (p + 1) / 2)
    {β' : ZMod p} (hβ'_mem : β' ∈ B) (hβ'_count : ((p : ℝ) - 1) / 10 ≤ (B.count β' : ℝ))
    {γ : ZMod p} (hqr : quadraticChar (ZMod p) (β' - γ) = 1) :
    -((p : ℝ) + 1) / 2 + (p : ℝ) / 10 ≤ (multisetQuadSum B γ : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hstrong := lower_bound_multisetQuadSum_of_count_ge hB_le hβ'_mem hβ'_count hqr
  linarith

/-- Pointwise lower bound `(p / 20) < finsetQuadSum A γ` on good shifts in `shortWindow p`. -/
theorem prime_div_twenty_lt_finsetQuadSum_of_shortWindow {p : ℕ} [Fact p.Prime] (hp8 : 8 ≤ p)
    {A : Finset (ZMod p)} {B : Multiset (ZMod p)} (hB_le : B.card ≤ (p + 1) / 2)
    {β' : ZMod p} (hβ'_mem : β' ∈ B) (hβ'_count : ((p : ℝ) - 1) / 10 ≤ (B.count β' : ℝ))
    {γ : ZMod p} (hγ : γ ∈ shortWindow p) (hqr : quadraticChar (ZMod p) (β' - γ) = 1)
    (hres : liftResidual A B γ = (γ.val : ℤ)) :
    (p : ℝ) / 20 < (finsetQuadSum A γ : ℝ) := by
  have hB_low := lower_bound_multisetQuadSum_of_count_ge hB_le hβ'_mem hβ'_count hqr
  have hA_eq : (finsetQuadSum A γ : ℝ) = (multisetQuadSum B γ : ℝ) + (liftResidual A B γ : ℝ) := by
    exact_mod_cast finsetQuadSum_eq_multisetQuadSum_add_liftResidual A B γ
  have hres_r : (liftResidual A B γ : ℝ) = (γ.val : ℝ) := by exact_mod_cast hres
  have hγ_lo : 9 * (p : ℝ) / 20 ≤ (γ.val : ℝ) := (mem_shortWindow_iff.mp hγ).1
  have hp8_r : (8 : ℝ) ≤ p := by exact_mod_cast hp8
  linarith

/-- Pointwise lower bound `(p / 20) < finsetQuadSum A γ` on good shifts in `reflectedWindow p`. -/
theorem prime_div_twenty_lt_finsetQuadSum_of_reflectedWindow {p : ℕ} [Fact p.Prime] (hp8 : 8 ≤ p)
    {A : Finset (ZMod p)} {B : Multiset (ZMod p)} (hB_le : B.card ≤ (p + 1) / 2)
    {β' : ZMod p} (hβ'_mem : β' ∈ B) (hβ'_count : ((p : ℝ) - 1) / 10 ≤ (B.count β' : ℝ))
    {γ : ZMod p} (hγ : γ ∈ reflectedWindow p) (hqr : quadraticChar (ZMod p) (β' - γ) = 1)
    (hres : liftResidual A B γ = (p : ℤ) - (γ.val : ℤ)) :
    (p : ℝ) / 20 < (finsetQuadSum A γ : ℝ) := by
  have hB_low := lower_bound_multisetQuadSum_of_count_ge hB_le hβ'_mem hβ'_count hqr
  have hA_eq : (finsetQuadSum A γ : ℝ) = (multisetQuadSum B γ : ℝ) + (liftResidual A B γ : ℝ) := by
    exact_mod_cast finsetQuadSum_eq_multisetQuadSum_add_liftResidual A B γ
  have hres_r : (liftResidual A B γ : ℝ) = (p : ℝ) - (γ.val : ℝ) := by exact_mod_cast hres
  have hγ_hi : (γ.val : ℝ) ≤ 11 * (p : ℝ) / 20 := (mem_reflectedWindow_iff.mp hγ).2
  have hp8_r : (8 : ℝ) ≤ p := by exact_mod_cast hp8
  linarith

private lemma log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have hexp : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 7 := by
    have h1 : (2 : ℝ) ^ 10 < (271 / 100 : ℝ) ^ 7 := by norm_num
    have h2 : (271 / 100 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ hexp (by norm_num) (by norm_num)
    linarith
  have hexp7 : (Real.exp 1) ^ 7 = Real.exp 7 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp7] at hpow
  have hlog := Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow, Real.log_exp] at hlog
  norm_num at hlog
  linarith

private lemma ten_mul_sqrt_lt_short_good_bound {p : ℕ} (hp : 10000000 ≤ p) :
    10 * Real.sqrt p <
      (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p - 21 * Real.sqrt p := by
  have hp_real : (10000000 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  let u : ℝ := (p : ℝ) ^ ((1 : ℝ) / 8)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hp_pos _
  have hu8 : u ^ 8 = (p : ℝ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hu4 : u ^ 4 = Real.sqrt p := by
    dsimp only [u]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hu_ge : (749 / 100 : ℝ) ≤ u := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) hu_pos.le ?_
    rw [hu8]
    linarith [show (749 / 100 : ℝ) ^ 8 < 10000000 by norm_num]
  have hlog_u8 : Real.log (u / 8) ≤ u / 8 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog_p : Real.log p = 8 * (Real.log (u / 8) + 3 * Real.log 2) := by
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h8, Real.log_pow]
      norm_num
    calc
      Real.log p = Real.log (u ^ 8) := by rw [hu8]
      _ = 8 * Real.log u := by rw [Real.log_pow]; norm_num
      _ = 8 * (Real.log (u / 8) + Real.log 8) := by
          rw [Real.log_div hu_pos.ne' (by norm_num)]
          ring
      _ = 8 * (Real.log (u / 8) + 3 * Real.log 2) := by rw [hlog8]
  have hlog_upper : Real.log p ≤ u + 88 / 10 := by
    have h2 := log_two_lt_seven_tenths
    linarith
  have hu3_ge : (420 : ℝ) ≤ u ^ 3 := by
    have h749 : (420 : ℝ) ≤ (749 / 100 : ℝ) ^ 3 := by norm_num
    have hp3 : (749 / 100 : ℝ) ^ 3 ≤ u ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hu_ge 3
    linarith
  have hu4_ge : 420 * u ≤ Real.sqrt p := by
    rw [← hu4]
    have hmul : 420 * u ≤ u ^ 3 * u := mul_le_mul_of_nonneg_right hu3_ge hu_pos.le
    linarith [show u ^ 3 * u = u ^ 4 by ring]
  have hmain : 40 * Real.log p + 2480 < Real.sqrt p := by
    have h1 : 40 * Real.log p + 2480 ≤ 40 * u + 2832 := by linarith
    have h2 : 40 * u + 2832 < 420 * u := by linarith
    linarith
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
  have hmul : (40 * Real.log p + 2480) * Real.sqrt p < Real.sqrt p * Real.sqrt p :=
    mul_lt_mul_of_pos_right hmain hsqrt_pos
  rw [hsq] at hmul
  linarith

private lemma contradiction_of_good_card_gt_ten_sqrt {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A : Finset (ZMod p)) (G : Finset (ZMod p))
    (hcard : 10 * Real.sqrt p < (G.card : ℝ))
    (hpt : ∀ γ ∈ G, (p : ℝ) / 20 < (finsetQuadSum A γ : ℝ)) : False := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsum_ge : (G.card : ℝ) * ((p : ℝ) / 20) ≤ ∑ γ ∈ G, |(finsetQuadSum A γ : ℝ)| := by
    calc
      (G.card : ℝ) * ((p : ℝ) / 20)
        = ∑ _γ ∈ G, ((p : ℝ) / 20) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ γ ∈ G, |(finsetQuadSum A γ : ℝ)| := by
          refine Finset.sum_le_sum fun γ hγ ↦ ?_
          exact (hpt γ hγ).le.trans (le_abs_self _)
  have hsum_le : ∑ γ ∈ G, |(finsetQuadSum A γ : ℝ)| ≤ (1 / 2 : ℝ) * (p : ℝ) * Real.sqrt p := by
    calc
      ∑ γ ∈ G, |(finsetQuadSum A γ : ℝ)|
        ≤ ∑ γ : ZMod p, |(finsetQuadSum A γ : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun _ _ _ ↦ abs_nonneg _
      _ ≤ (1 / 2 : ℝ) * (p : ℝ) * Real.sqrt p := by
          simpa [finsetQuadSum_def] using sum_abs_sum_quadraticChar_le_mul_sqrt hp A
  have hstrict : (10 * Real.sqrt p) * ((p : ℝ) / 20) < (G.card : ℝ) * ((p : ℝ) / 20) :=
    mul_lt_mul_of_pos_right hcard (by positivity)
  linarith

/-- Effective degree-gap nonexistence: for every prime `p ≥ 10000000`, there does not exist a
polynomial `f : Polynomial (ZMod p)` of degree `(p + 1) / 2` with `rangeSum f = p`. -/
theorem not_exists_poly_natDegree_half_add_one_rangeSum_eq {p : ℕ} [Fact p.Prime]
    (hp : 10000000 ≤ p) :
    ¬ ∃ f : Polynomial (ZMod p), f.natDegree = (p + 1) / 2 ∧ rangeSum f = p := by
  rintro ⟨f, hd, hf⟩
  have hp2 : p ≠ 2 := by omega
  have hp500 : 500 ≤ p := by omega
  have hp8 : 8 ≤ p := by omega
  obtain ⟨A, B, ε, _, hBA, hA_lo, hA_hi, _, _, hε, hcong⟩ :=
    exists_normalized_quadSum_congr hp2 hd hf
  have hB_pos : 1 ≤ B.card := by omega
  have hB_le : B.card ≤ (p + 1) / 2 := by omega
  have hres_cong : ∀ γ : ZMod p, (liftResidual A B γ : ZMod p) = (ε : ZMod p) * γ := by
    intro γ
    rw [liftResidual_def, Int.cast_sub, hcong γ]
    ring
  have hmoment := prime_mul_sqrt_sum_count_sq_ge hp2 hB_le hε hres_cong
  obtain ⟨β', hβ'_mem, _, hβ'_count⟩ :=
    exists_mem_count_ge_card_div_five_and_prime_sub_one_div_ten hp500 hB_pos hB_le hmoment
  have hbound := ten_mul_sqrt_lt_short_good_bound hp
  rcases hε with rfl | rfl
  · have hhr : ∀ γ : ZMod p, (liftResidual A B γ : ZMod p) = γ := by
      intro γ
      simpa using hres_cong γ
    let G : Finset (ZMod p) :=
      (shortWindow p).filter fun γ ↦
        quadraticChar (ZMod p) (β' - γ) = 1 ∧ liftResidual A B γ = (γ.val : ℤ)
    have hgood := card_shortWindow_good_ge hp2 hB_le hhr β'
    have hgt : 10 * Real.sqrt p < (G.card : ℝ) := by
      change (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p - 21 * Real.sqrt p ≤
        (G.card : ℝ) at hgood
      linarith
    refine contradiction_of_good_card_gt_ten_sqrt hp2 A G hgt fun γ hγ ↦ ?_
    simp only [G, Finset.mem_filter] at hγ
    exact prime_div_twenty_lt_finsetQuadSum_of_shortWindow hp8 hB_le hβ'_mem hβ'_count
      hγ.1 hγ.2.1 hγ.2.2
  · have hhr : ∀ γ : ZMod p, (liftResidual A B γ : ZMod p) = -γ := by
      intro γ
      simpa using hres_cong γ
    let G : Finset (ZMod p) :=
      (reflectedWindow p).filter fun γ ↦
        quadraticChar (ZMod p) (β' - γ) = 1 ∧ liftResidual A B γ = (p : ℤ) - (γ.val : ℤ)
    have hgood := card_reflectedWindow_good_ge hp2 hB_le hhr β'
    have hgt : 10 * Real.sqrt p < (G.card : ℝ) := by
      change (p : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt p * Real.log p - 21 * Real.sqrt p ≤
        (G.card : ℝ) at hgood
      linarith
    refine contradiction_of_good_card_gt_ten_sqrt hp2 A G hgt fun γ hγ ↦ ?_
    simp only [G, Finset.mem_filter] at hγ
    exact prime_div_twenty_lt_finsetQuadSum_of_reflectedWindow hp8 hB_le hβ'_mem hβ'_count
      hγ.1 hγ.2.1 hγ.2.2

/-- Polynomial-argument form of degree-`(p + 1) / 2` range-sum-`p` nonexistence for
`10000000 ≤ p`. -/
theorem not_rangeSum_eq_prime_of_natDegree_eq_half_add_one {p : ℕ} [Fact p.Prime]
    (hp : 10000000 ≤ p) (f : Polynomial (ZMod p)) (hd : f.natDegree = (p + 1) / 2) :
    rangeSum f ≠ p := fun hf ↦
  not_exists_poly_natDegree_half_add_one_rangeSum_eq hp ⟨f, hd, hf⟩

/-- Asymptotic degree-gap nonexistence: there exists `P₀ : ℕ` such that for every prime `p ≥ P₀`
and every polynomial `f : Polynomial (ZMod p)` of degree `(p + 1) / 2`, `rangeSum f ≠ p`. -/
theorem exists_prime_bound_no_poly_natDegree_half_add_one_rangeSum_eq :
    ∃ P₀ : ℕ, ∀ (p : ℕ) (hp : p.Prime), P₀ ≤ p →
      ∀ f : Polynomial (ZMod p), f.natDegree = (p + 1) / 2 →
        @rangeSum p ⟨hp.ne_zero⟩ f ≠ p := by
  refine ⟨10000000, fun p hp_prime hp_le f hd ↦ ?_⟩
  let _ : Fact p.Prime := Fact.mk hp_prime
  exact not_rangeSum_eq_prime_of_natDegree_eq_half_add_one hp_le f hd

/-! ### Counterexamples at `p = 37` and Witness at `p = 5` -/

/-- Counterexample to `37 ^ 2 / (2 * √5) < 37 ^ 2 / 4 - 37 ^ (3 / 2)` at `p = 37` (`37 > 32`). -/
theorem lemma31_paper_ineq_false_at_37 :
    ¬ ((37 : ℝ) ^ 2 / (2 * Real.sqrt 5) < (37 : ℝ) ^ 2 / 4 - (37 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hsqrt5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt37 : (6 : ℝ) < Real.sqrt 37 := by
    refine (Real.lt_sqrt (by norm_num)).mpr ?_
    norm_num
  have hrpow : (37 : ℝ) ^ ((3 : ℝ) / 2) = 37 * Real.sqrt 37 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by norm_num) (by norm_num)]
    norm_num
  rw [hrpow]
  have hrhs_lt : (37 : ℝ) ^ 2 / 4 - 37 * Real.sqrt 37 < 121 := by linarith
  have hlhs_gt : (228 : ℝ) < (37 : ℝ) ^ 2 / (2 * Real.sqrt 5) := by
    have hpos : 0 < 2 * Real.sqrt 5 := by positivity
    rw [lt_div_iff₀ hpos]
    linarith
  linarith

/-- Concrete multiset counterexample at `p = 37` (`37 > 32`): the multiset has cardinality
`(37 + 1) / 2 = 19` and satisfies the moment lower bound
`((37 ^ 2 - 1) / 4 - (1 / 2) * 37 ^ (3 / 2)) ≤ 37 * √(∑ count(u) ^ 2)`, yet every element has
multiplicity strictly less than `19 / 5` and `(37 - 1) / 10`. -/
theorem exists_multiset_counterexample_lemma31_at_37 :
    ∃ B : Multiset (ZMod 37),
      B.card = (37 + 1) / 2 ∧
      ((37 : ℝ) ^ 2 - 1) / 4 - (1 / 2 : ℝ) * (37 : ℝ) ^ ((3 : ℝ) / 2) ≤
        37 * Real.sqrt (∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2)) ∧
      ∀ u ∈ B, (B.count u : ℝ) < (B.card : ℝ) / 5 ∧ (B.count u : ℝ) < (37 - 1 : ℝ) / 10 := by
  let B : Multiset (ZMod 37) :=
    Multiset.replicate 3 0 + Multiset.replicate 3 1 + Multiset.replicate 3 2 +
      Multiset.replicate 3 3 + Multiset.replicate 3 4 + Multiset.replicate 2 5 +
      Multiset.replicate 2 6
  have hcount : ∀ u : ZMod 37,
      B.count u =
        (if u = 0 then 3 else 0) + (if u = 1 then 3 else 0) + (if u = 2 then 3 else 0) +
          (if u = 3 then 3 else 0) + (if u = 4 then 3 else 0) + (if u = 5 then 2 else 0) +
          (if u = 6 then 2 else 0) := by
    intro u
    simp only [B, Multiset.count_add, Multiset.count_replicate]
    simp [eq_comm]
  have htoFinset : B.toFinset = ({0, 1, 2, 3, 4, 5, 6} : Finset (ZMod 37)) := by
    ext u
    simp only [B, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_replicate,
      Finset.mem_insert, Finset.mem_singleton, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      true_and]
    tauto
  have hsum_sq_nat : ∑ u ∈ B.toFinset, (B.count u) ^ 2 = 53 := by
    rw [htoFinset]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp_rw [hcount]
    decide
  have hsum_sq : ∑ u ∈ B.toFinset, ((B.count u : ℝ) ^ 2) = 53 := by
    exact_mod_cast hsum_sq_nat
  refine ⟨B, ?_, ?_, ?_⟩
  · simp [B]
  · rw [hsum_sq]
    have hsqrt53 : (7 : ℝ) < Real.sqrt 53 := by
      refine (Real.lt_sqrt (by norm_num)).mpr ?_
      norm_num
    have hsqrt37 : (6 : ℝ) < Real.sqrt 37 := by
      refine (Real.lt_sqrt (by norm_num)).mpr ?_
      norm_num
    have hrpow : (37 : ℝ) ^ ((3 : ℝ) / 2) = 37 * Real.sqrt 37 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by norm_num) (by norm_num)]
      norm_num
    rw [hrpow]
    linarith
  · intro u hu
    have hcard : B.card = 19 := by simp [B]
    have hu_fin : u ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset (ZMod 37)) := by
      rw [← htoFinset]
      exact Multiset.mem_toFinset.mpr hu
    have hcount_le : B.count u ≤ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_fin
      rcases hu_fin with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [hcount]
          decide
    have hcount_r : (B.count u : ℝ) ≤ 3 := by exact_mod_cast hcount_le
    rw [hcard]
    constructor <;> linarith

/-- At `p = 37` (`37 > 32`), the short-window good-shift lower bound is strictly negative. -/
theorem cor34_paper_bound_neg_at_37 :
    (37 : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt 37 * Real.log 37 - 21 * Real.sqrt 37 < 0 := by
  have hsqrt37 : (6 : ℝ) < Real.sqrt 37 := by
    refine (Real.lt_sqrt (by norm_num)).mpr ?_
    norm_num
  have hlog37 : 0 < Real.log 37 := Real.log_pos (by norm_num)
  have hmul_nn : 0 ≤ (1 / 2 : ℝ) * Real.sqrt 37 * Real.log 37 := by positivity
  linarith

/-- Carrier-level counterexample at `p = 37 > 32` (`main.tex` lines 490 and 502–504):
`shortWindow 37` is the singleton `{17}`, Corollary 3.4's filtered good-shift set at `β' = 17` is
empty for every `A` and `B`, and for every `A : Finset (ZMod 37)` the short-window character sum
`∑ γ ∈ shortWindow 37, |finsetQuadSum A γ|` is strictly below `(1 / 2) * 37 ^ (3 / 2)` (so the
Section 3 short-window contradiction with Theorem 2.3 cannot occur at `p = 37`). -/
theorem shortWindow_at_37_no_contradiction :
    let _ : Fact (Nat.Prime 37) := Fact.mk (by decide : Nat.Prime 37)
    shortWindow 37 = {(17 : ZMod 37)} ∧
    (∀ (A : Finset (ZMod 37)) (B : Multiset (ZMod 37)),
      ((shortWindow 37).filter fun γ ↦
        quadraticChar (ZMod 37) ((17 : ZMod 37) - γ) = 1 ∧
          liftResidual A B γ = (γ.val : ℤ)) = ∅) ∧
    (∀ A : Finset (ZMod 37),
      ∑ γ ∈ shortWindow 37, |(finsetQuadSum A γ : ℝ)| <
        (1 / 2 : ℝ) * (37 : ℝ) ^ ((3 : ℝ) / 2)) := by
  let _ : Fact (Nat.Prime 37) := Fact.mk (by decide : Nat.Prime 37)
  have hsw : shortWindow 37 = {(17 : ZMod 37)} := by
    ext γ
    rw [mem_shortWindow_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have h1r : (333 : ℝ) ≤ 20 * (γ.val : ℝ) := by linarith
      have h1n : 333 ≤ 20 * γ.val := by exact_mod_cast h1r
      have h2r : 40 * (γ.val : ℝ) ≤ 703 := by linarith
      have h2n : 40 * γ.val ≤ 703 := by exact_mod_cast h2r
      have hv : γ.val = 17 := by omega
      rw [← ZMod.natCast_zmod_val γ, hv]
      rfl
    · rintro rfl
      have hv : ((17 : ZMod 37).val) = 17 := by decide
      rw [hv]
      constructor <;> norm_num
  refine ⟨hsw, ?_, ?_⟩
  · intro A B
    rw [hsw]
    ext γ
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl hq _
    simp at hq
  · intro A
    rw [hsw, Finset.sum_singleton]
    have hle_int := abs_finsetQuadSum_le_half_pred (by decide : (37 : ℕ) ≠ 2) A 17
    have hle_real : |(finsetQuadSum A 17 : ℝ)| ≤ 18 := by
      have hcast : |(finsetQuadSum A 17 : ℝ)| ≤ (((37 : ℤ) - 1) / 2 : ℤ) := by
        exact_mod_cast hle_int
      norm_num at hcast
      exact hcast
    have hsqrt37 : (6 : ℝ) < Real.sqrt 37 := by
      refine (Real.lt_sqrt (by norm_num)).mpr ?_
      norm_num
    have hrpow : (37 : ℝ) ^ ((3 : ℝ) / 2) = 37 * Real.sqrt 37 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by norm_num) (by norm_num)]
      norm_num
    rw [hrpow]
    linarith

/-- Sign-orientation witness on `shortWindow 37 ∩ gammaNegP A B` (`main.tex` line 475): for
`A = {19}` and `B = replicate 19 18` (`B.card = (37 + 1) / 2`), `17` lies in
`shortWindow 37 ∩ gammaNegP A B` with `finsetQuadSum A 17 = -1`, refuting `> p / 40 - 1 / 2`. -/
theorem exists_gammaNegP_neg_finsetQuadSum_at_37 :
    let _ : Fact (Nat.Prime 37) := Fact.mk (by decide : Nat.Prime 37)
    ∃ (A : Finset (ZMod 37)) (B : Multiset (ZMod 37)) (γ : ZMod 37),
      B.card = (37 + 1) / 2 ∧
      γ ∈ shortWindow 37 ∩ gammaNegP A B ∧
      ¬ ((37 : ℝ) / 40 - 1 / 2 < (finsetQuadSum A γ : ℝ)) := by
  let _ : Fact (Nat.Prime 37) := Fact.mk (by decide : Nat.Prime 37)
  refine ⟨{19}, Multiset.replicate 19 18, 17, by simp, ?_, ?_⟩
  · rw [Finset.mem_inter, shortWindow_at_37_no_contradiction.1, Finset.mem_singleton,
      mem_gammaNegP_iff, liftResidual_def, finsetQuadSum_singleton, multisetQuadSum_replicate]
    refine ⟨rfl, ?_⟩
    decide
  · rw [finsetQuadSum_singleton]
    have hq : quadraticChar (ZMod 37) ((19 : ZMod 37) - 17) = -1 := by decide
    rw [hq]
    norm_num

/-- Intended-domain non-vacuity witness at `p = 5`: the polynomial `X * (X - 1) * (X - 2)`
over `ZMod 5` has `natDegree = (5 + 1) / 2` and `rangeSum = 5`, jointly inhabiting
`exists_normalized_quadSum_congr` and the bad-shift and good-shift short-window bounds. -/
theorem degree_three_witness_mod5_normalized :
    let _ : Fact (Nat.Prime 5) := Fact.mk (by decide : Nat.Prime 5)
    let f : Polynomial (ZMod 5) := Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2)
    f.natDegree = (5 + 1) / 2 ∧
    rangeSum f = 5 ∧
    ∃ (A : Finset (ZMod 5)) (B : Multiset (ZMod 5)) (ε : ℤ),
      A.card = (rootFinset f).card ∧
      B.card = A.card ∧
      (5 - 3) / 2 ≤ A.card ∧
      A.card ≤ (5 + 1) / 2 ∧
      (∀ x ∈ A, x ∉ B) ∧
      (ε = 1 ∨ ε = -1) ∧
      (∀ γ : ZMod 5,
        (finsetQuadSum A γ : ZMod 5) =
          (multisetQuadSum B γ : ZMod 5) + (ε : ZMod 5) * γ) ∧
      ((shortWindow 5 ∩ gammaNegP A B).card : ℝ) ≤ 21 * Real.sqrt 5 ∧
      ((reflectedWindow 5 ∩ gammaNegVal A B).card : ℝ) ≤ 21 * Real.sqrt 5 ∧
      (∀ β' : ZMod 5,
        ε = 1 →
          (5 : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt 5 * Real.log 5 - 21 * Real.sqrt 5 ≤
            (((shortWindow 5).filter fun γ ↦
              quadraticChar (ZMod 5) (β' - γ) = 1 ∧
                liftResidual A B γ = (γ.val : ℤ)).card : ℝ)) ∧
      (∀ β' : ZMod 5,
        ε = -1 →
          (5 : ℝ) / 80 - (1 / 2 : ℝ) * Real.sqrt 5 * Real.log 5 - 21 * Real.sqrt 5 ≤
            (((reflectedWindow 5).filter fun γ ↦
              quadraticChar (ZMod 5) (β' - γ) = 1 ∧
                liftResidual A B γ = (5 : ℤ) - (γ.val : ℤ)).card : ℝ)) := by
  let _ : Fact (Nat.Prime 5) := Fact.mk (by decide : Nat.Prime 5)
  let f : Polynomial (ZMod 5) := Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2)
  have hC2 : (2 : Polynomial (ZMod 5)) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
  have hmX : (Polynomial.X : Polynomial (ZMod 5)).Monic := Polynomial.monic_X
  have hm1 : (Polynomial.X - 1 : Polynomial (ZMod 5)).Monic := by
    rw [← Polynomial.C_1]
    exact Polynomial.monic_X_sub_C (1 : ZMod 5)
  have hm2 : (Polynomial.X - 2 : Polynomial (ZMod 5)).Monic := by
    rw [hC2]
    exact Polynomial.monic_X_sub_C (2 : ZMod 5)
  have hm12 : (Polynomial.X * (Polynomial.X - 1) : Polynomial (ZMod 5)).Monic := hmX.mul hm1
  have hdegX1 : (Polynomial.X * (Polynomial.X - 1) : Polynomial (ZMod 5)).natDegree = 2 := by
    rw [hmX.natDegree_mul hm1, Polynomial.natDegree_X, ← Polynomial.C_1,
      Polynomial.natDegree_X_sub_C]
  have hdeg : f.natDegree = (5 + 1) / 2 := by
    dsimp only [f]
    rw [hm12.natDegree_mul hm2, hdegX1, hC2, Polynomial.natDegree_X_sub_C]
  have hr : rangeSum f = 5 := by
    have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
    rw [rangeSum_def, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have he0 : f.eval (0 : ZMod 5) = 0 := by simp [f]
    have he1 : f.eval (1 : ZMod 5) = 0 := by simp [f]
    have he2 : f.eval (2 : ZMod 5) = 0 := by simp [f]
    have he3 : f.eval (3 : ZMod 5) = 1 := by
      simp only [f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat]
      decide
    have he4 : f.eval (4 : ZMod 5) = 4 := by
      simp only [f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat]
      decide
    rw [he0, he1, he2, he3, he4]
    decide
  obtain ⟨A, B, ε, hA_card, hBA, hA_lo, hA_hi, hdisj, _, hε, hcong⟩ :=
    exists_normalized_quadSum_congr (by decide : (5 : ℕ) ≠ 2) hdeg hr
  have hB_le : B.card ≤ (5 + 1) / 2 := by omega
  refine ⟨hdeg, hr, A, B, ε, hA_card, hBA, hA_lo, hA_hi, hdisj, hε, hcong,
    card_shortWindow_inter_gammaNegP_le (by decide) A hB_le,
    card_reflectedWindow_inter_gammaNegVal_le (by decide) A hB_le, ?_, ?_⟩
  · intro β' hε1
    subst hε1
    have hhr : ∀ γ : ZMod 5, (liftResidual A B γ : ZMod 5) = γ := by
      intro γ
      rw [liftResidual_def, Int.cast_sub, hcong γ]
      simp
    exact card_shortWindow_good_ge (by decide) hB_le hhr β'
  · intro β' hεm1
    subst hεm1
    have hhr : ∀ γ : ZMod 5, (liftResidual A B γ : ZMod 5) = -γ := by
      intro γ
      rw [liftResidual_def, Int.cast_sub, hcong γ]
      simp
    exact card_reflectedWindow_good_ge (by decide) hB_le hhr β'

end Papers.arxiv_2409_16437
