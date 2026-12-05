module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
D. A. Caprio, F. Lenarduzzi, A. Messaoudi, and I. Tsokanos,
"Shadowing and Stability of Non-Invertible p-adic Dynamics", arXiv:2408.04779 (2026-04-29),
https://arxiv.org/abs/2408.04779. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_04779.LeftInverse
public import Papers.arxiv_2408_04779.RightInverse

import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Dilation, Contraction, and Independence Examples ($R_1, R_2$)

Concrete dynamical systems on $\mathbb{Z}_p$ and $\mathbb{Q}_p$ illustrating the main results and
witnessing joint non-vacuity and hypothesis independence:

1. **Dilation examples**: the shift dilation $S(x) = p^{-1} x$ on $\mathbb{Q}_p$ and the
   non-homeomorphic dilation $f(x) = \{p^{-1} x\}_p + \lfloor p^{-2} x \rfloor_p$ with contracting
   right inverses $R_a(x) = p \{x\}_p + a p + p^2 \lfloor x \rfloor_p$ ($a \in \{0, \dots, p-1\}$).
2. **Contraction examples**: affine contractions $R(x) = v x + w$ ($0 < \|v\|_p < 1$) on
   $\mathbb{Z}_p$ and $\mathbb{Q}_p$, and non-homeomorphic piecewise contractions
   $R(x) = u \{x\}_p + v \lfloor x \rfloor_p + w$ ($0 < \|v\|_p < \|u\|_p < 1$) on $\mathbb{Q}_p$.
3. **Hypothesis independence counterexamples**: left-invertible contractions $R_1$ (open image,
   neither bi-Lipschitz nor scaling) and $R_2$ (bi-Lipschitz, neither scaling nor open image).

## Main declarations

- `Dynamics.PadicNonInvertible.shiftPadic`, `Dynamics.PadicNonInvertible.shiftPadic_properties`
- `Dynamics.PadicNonInvertible.nonHomeoDilation`,
  `Dynamics.PadicNonInvertible.nonHomeoDilationRightInv`,
  `Dynamics.PadicNonInvertible.nonHomeoDilation_properties`
- `Dynamics.PadicNonInvertible.affineContraction_padicInt_stable`,
  `Dynamics.PadicNonInvertible.affineContraction_padic_stable`
- `Dynamics.PadicNonInvertible.piecewiseContraction`,
  `Dynamics.PadicNonInvertible.piecewiseContraction_properties`
- `Dynamics.PadicNonInvertible.exampleR1`, `Dynamics.PadicNonInvertible.exampleR1_properties`
- `Dynamics.PadicNonInvertible.exampleR2Int`, `Dynamics.PadicNonInvertible.exampleR2`,
  `Dynamics.PadicNonInvertible.exampleR2Int_properties`,
  `Dynamics.PadicNonInvertible.exampleR2_properties`

## Source correspondence

- `arXiv:2408.04779` (`arXiv:2408.04779`, 2026-04-29): Section 3
  (`\label{Sec_Main Results}`, and examples $R_1, R_2$).

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology

namespace Dynamics.PadicNonInvertible

/-! ### Shared $p$-adic digit and ultrametric norm helpers -/

section Helpers

variable {p : ℕ} [hp : Fact p.Prime]

private lemma p_pos_real : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos

private lemma p_gt_one_real : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt

private lemma inv_p_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr p_pos_real

private lemma inv_p_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p_gt_one_real

/-- The $p$-adic fractional part of $0 \in \mathbb{Q}_p$ is $0$. -/
lemma padicFract_zero_eq : padicFract (0 : ℚ_[p]) = 0 :=
  padicFract_of_norm_le_one (by simp)

/-- If $x, y \in \mathbb{Z}_p$ agree on digits $< k$ and differ at digit $k$, then
$\|x - y\|_p = p^{-k}$. -/
lemma padicInt_norm_sub_eq_pow_first_diff {x y : ℤ_[p]} {k : ℕ}
    (hlt : ∀ j < k, x.digit j = y.digit j) (hne : x.digit k ≠ y.digit k) :
    ‖x - y‖ = (p : ℝ) ^ (-(k : ℤ)) := by
  have happr_k : x.appr k = y.appr k := by
    rw [PadicInt.appr_eq_sum_digit_mul_pow, PadicInt.appr_eq_sum_digit_mul_pow]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hlt j (Finset.mem_range.mp hj)]
  have happr_succ : x.appr (k + 1) ≠ y.appr (k + 1) := by
    rw [PadicInt.appr_succ_eq_add_digit_mul_pow, PadicInt.appr_succ_eq_add_digit_mul_pow, happr_k]
    intro heq
    exact hne (mul_right_cancel₀ (pow_ne_zero k hp.out.ne_zero) (Nat.add_left_cancel heq))
  have hle : ‖x - y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    rw [show x - y = (x - (x.appr k : ℤ_[p])) - (y - (y.appr k : ℤ_[p])) by rw [happr_k]; abel,
      sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (PadicInt.norm_sub_appr_le x k)
      (by rw [norm_neg]; exact PadicInt.norm_sub_appr_le y k))
  have hgt : (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < ‖x - y‖ := by
    by_contra! hle1
    have hdvd : (p : ℤ_[p]) ^ (k + 1) ∣ x - y :=
      (Ideal.mem_span_singleton).mp ((PadicInt.norm_le_pow_iff_mem_span_pow (x - y) (k + 1)).mp
        (by simpa [Nat.cast_add, Nat.cast_one, neg_add] using hle1))
    have htz := (PadicInt.toZModPow_eq_iff_dvd_sub (k + 1)).mpr hdvd
    exact happr_succ (by
      rw [← PadicInt.val_toZModPow_eq_appr, ← PadicInt.val_toZModPow_eq_appr, htz])
  have hne0 : x - y ≠ 0 := by
    rintro h0; rw [h0, norm_zero] at hgt
    linarith [zpow_pos (p_pos_real (p := p)) (-((k + 1 : ℕ) : ℤ))]
  rw [PadicInt.norm_eq_zpow_neg_valuation hne0] at hle hgt ⊢
  have h1 := (zpow_le_zpow_iff_right₀ p_gt_one_real).mp hle
  have h2 := (zpow_lt_zpow_iff_right₀ p_gt_one_real).mp hgt
  have hval : (x - y).valuation = k := by omega
  rw [hval]

/-- If $\|x - y\|_p \le p^{-(n+1)}$ for $x, y \in \mathbb{Z}_p$, then $x$ and $y$ agree on
all digits $j \le n$. -/
lemma digit_eq_of_norm_sub_le_pow {x y : ℤ_[p]} {n : ℕ}
    (h : ‖x - y‖ ≤ (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) :
    ∀ j ≤ n, x.digit j = y.digit j := by
  intro j hj
  induction n generalizing j with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    have hdvd : (p : ℤ_[p]) ^ 1 ∣ x - y :=
      (Ideal.mem_span_singleton).mp ((PadicInt.norm_le_pow_iff_mem_span_pow (x - y) 1).mp h)
    rw [PadicInt.digit_zero, PadicInt.digit_zero, ← PadicInt.val_toZModPow_eq_appr,
      ← PadicInt.val_toZModPow_eq_appr, (PadicInt.toZModPow_eq_iff_dvd_sub 1).mpr hdvd]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · have hdvd : (p : ℤ_[p]) ^ (n + 2) ∣ x - y :=
        (Ideal.mem_span_singleton).mp
          ((PadicInt.norm_le_pow_iff_mem_span_pow (x - y) (n + 2)).mp h)
      have happr : x.appr (n + 2) = y.appr (n + 2) := by
        rw [← PadicInt.val_toZModPow_eq_appr, ← PadicInt.val_toZModPow_eq_appr,
          (PadicInt.toZModPow_eq_iff_dvd_sub (n + 2)).mpr hdvd]
      rw [PadicInt.digit_eq_appr_div, PadicInt.digit_eq_appr_div, happr]
    · have hle_n : ‖x - y‖ ≤ (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
        h.trans (zpow_le_zpow_right₀ p_gt_one_real.le (by omega))
      exact ih hle_n j (Nat.lt_succ_iff.mp hlt)

/-- Recovering the first two $p$-adic digits and double digit shift of $d_0 + d_1 p + p^2 w$
in $\mathbb{Z}_p$ for $d_0, d_1 < p$. -/
lemma decomp_two_digits_props {d₀ d₁ : ℕ} (hd₀ : d₀ < p) (hd₁ : d₁ < p) (w : ℤ_[p]) :
    let z : ℤ_[p] := (d₀ : ℤ_[p]) + (d₁ : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * w
    z.digit 0 = d₀ ∧ z.digit 1 = d₁ ∧ (PadicInt.digitShift (p := p))^[2] z = w := by
  intro z
  have hlt1 : d₀ + d₁ * p < p ^ 2 := by
    calc d₀ + d₁ * p < p + (p - 1) * p :=
          Nat.add_lt_add_of_lt_of_le hd₀ (Nat.mul_le_mul_right p (Nat.le_sub_one_of_lt hd₁))
      _ = p ^ 2 := by zify [hp.out.pos]; ring
  have hnorm2 : ‖z - ((d₀ + d₁ * p : ℕ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(2 : ℤ)) := by
    have hsub : z - ((d₀ + d₁ * p : ℕ) : ℤ_[p]) = (p : ℤ_[p]) ^ 2 * w := by
      dsimp only [z]; push_cast; ring
    rw [hsub, norm_mul, norm_pow, PadicInt.norm_p]
    simpa [zpow_neg, zpow_natCast] using
      mul_le_of_le_one_right (pow_nonneg inv_p_pos.le 2) (PadicInt.norm_le_one w)
  have happr2 : z.appr 2 = d₀ + d₁ * p := (PadicInt.appr_eq_iff_norm_sub_le z hlt1).mpr hnorm2
  have hd0' : z.digit 0 = d₀ := by
    have hnorm1 : ‖z - (d₀ : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
      have hsub : z - (d₀ : ℤ_[p]) = (p : ℤ_[p]) * ((d₁ : ℤ_[p]) + (p : ℤ_[p]) * w) := by
        dsimp only [z]; ring
      rw [hsub, norm_mul, PadicInt.norm_p]
      simpa [zpow_neg_one] using mul_le_of_le_one_right inv_p_pos.le (PadicInt.norm_le_one _)
    rw [PadicInt.digit_zero]
    exact (PadicInt.appr_eq_iff_norm_sub_le z (by simpa using hd₀)).mpr hnorm1
  have hd1' : z.digit 1 = d₁ := by
    rw [PadicInt.digit_eq_appr_div, pow_one, happr2, Nat.add_mul_div_right _ _ hp.out.pos,
      Nat.div_eq_of_lt hd₀, zero_add]
  have hsh : (PadicInt.digitShift (p := p))^[2] z = w := by
    have heq := PadicInt.eq_appr_add_pow_mul_iterate_digitShift z 2
    rw [happr2] at heq
    have hp0 : (p : ℤ_[p]) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    refine mul_left_cancel₀ hp0 ?_
    dsimp only [z] at heq; push_cast at heq
    linear_combination -heq
  exact ⟨hd0', hd1', hsh⟩

/-- Distinct elements $x \neq y$ in $\mathbb{Z}_p$ admit a least digit index $k$ at which
$x.\mathrm{digit}(k) \neq y.\mathrm{digit}(k)$. -/
lemma exists_first_diff_digit {x y : ℤ_[p]} (hxy : x ≠ y) :
    ∃ k : ℕ, (∀ j < k, x.digit j = y.digit j) ∧ x.digit k ≠ y.digit k := by
  have hex : ∃ k, x.digit k ≠ y.digit k := by
    by_contra! h
    exact hxy (PadicInt.ext_digit h)
  classical
  refine ⟨Nat.find hex, fun j hj ↦ not_not.mp (Nat.find_min hex hj), Nat.find_spec hex⟩

/-- Distinct $p$-adic fractional parts satisfy $p \le \|\{x\}_p - \{y\}_p\|_p$. -/
lemma norm_padicFract_sub_ge_p {x y : ℚ_[p]} (h : padicFract x ≠ padicFract y) :
    (p : ℝ) ≤ ‖padicFract x - padicFract y‖ := by
  have hgt : 1 < ‖padicFract x - padicFract y‖ := norm_padicFract_sub_gt_one h
  have hne0 : padicFract x - padicFract y ≠ 0 := by
    rintro h0; rw [h0, norm_zero] at hgt; linarith
  have hval : 1 ≤ -(padicFract x - padicFract y).valuation := by
    have hlt : (1 : ℝ) < (p : ℝ) ^ (-(padicFract x - padicFract y).valuation) := by
      rwa [← Padic.norm_eq_zpow_neg_valuation hne0]
    rw [← zpow_zero (p : ℝ)] at hlt
    exact (zpow_lt_zpow_iff_right₀ p_gt_one_real).mp hlt
  rw [Padic.norm_eq_zpow_neg_valuation hne0]
  simpa using zpow_le_zpow_right₀ p_gt_one_real.le hval

private lemma norm_p_mul_padicFract_sub_ge_one {x y : ℚ_[p]} (h : padicFract x ≠ padicFract y) :
    1 ≤ ‖(p : ℚ_[p]) * (padicFract x - padicFract y)‖ := by
  rw [norm_mul, Padic.norm_p]
  calc (1 : ℝ) = (p : ℝ)⁻¹ * p := (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)).symm
    _ ≤ (p : ℝ)⁻¹ * ‖padicFract x - padicFract y‖ :=
        mul_le_mul_of_nonneg_left (norm_padicFract_sub_ge_p h) inv_p_pos.le

/-- When $\{u\}_p \neq \{v\}_p$ and $g : \mathbb{Z}_p \to \mathbb{Z}_p$ has norm diameter $\le 1$,
the map $x \mapsto p \{x\}_p + p g(\lfloor x \rfloor_p)$ scales $\|u - v\|_p$ by $p^{-1}$. -/
lemma mul_p_add_of_biLipschitz_fract {u v : ℚ_[p]} {g : ℤ_[p] → ℤ_[p]}
    (hg : ∀ a b : ℤ_[p], ‖g a - g b‖ ≤ 1)
    (hfr : padicFract u ≠ padicFract v) :
    ‖((p : ℚ_[p]) * padicFract u + (p : ℚ_[p]) * (g (padicIntPart u) : ℚ_[p])) -
      ((p : ℚ_[p]) * padicFract v + (p : ℚ_[p]) * (g (padicIntPart v) : ℚ_[p]))‖ =
    (p : ℝ)⁻¹ * ‖u - v‖ := by
  have h1 : 1 ≤ ‖(p : ℚ_[p]) * (padicFract u - padicFract v)‖ :=
    norm_p_mul_padicFract_sub_ge_one hfr
  have h2 : ‖(p : ℚ_[p]) * ((g (padicIntPart u) - g (padicIntPart v) : ℤ_[p]) : ℚ_[p])‖ ≤
      (p : ℝ)⁻¹ := by
    rw [norm_mul, Padic.norm_p, PadicInt.norm_coe]
    exact mul_le_of_le_one_right inv_p_pos.le (hg _ _)
  have hlt : ‖(p : ℚ_[p]) * ((g (padicIntPart u) - g (padicIntPart v) : ℤ_[p]) : ℚ_[p])‖ <
      ‖(p : ℚ_[p]) * (padicFract u - padicFract v)‖ := h2.trans_lt (inv_p_lt_one.trans_le h1)
  have hdiff : ((p : ℚ_[p]) * padicFract u + (p : ℚ_[p]) * (g (padicIntPart u) : ℚ_[p])) -
      ((p : ℚ_[p]) * padicFract v + (p : ℚ_[p]) * (g (padicIntPart v) : ℚ_[p])) =
      (p : ℚ_[p]) * (padicFract u - padicFract v) +
      (p : ℚ_[p]) * ((g (padicIntPart u) - g (padicIntPart v) : ℤ_[p]) : ℚ_[p]) := by
    rw [PadicInt.coe_sub (g (padicIntPart u)) (g (padicIntPart v))]; ring
  rw [hdiff, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le,
    norm_mul, Padic.norm_p, norm_sub_eq_norm_padicFract_sub hfr]

/-- Fixing digit $k$ of the $p$-adic integer part $\lfloor y \rfloor_p$ defines an open subset of
$\mathbb{Q}_p$. -/
lemma isOpen_padicIntPart_digit_eq {k d : ℕ} :
    IsOpen { y : ℚ_[p] | (padicIntPart y).digit k = d } := by
  have hcont : Continuous fun y : ℚ_[p] ↦ (padicIntPart y).appr (k + 1) / p ^ k :=
    (continuous_of_discreteTopology (f := fun a : ℕ ↦ a / p ^ k)).comp
      ((PadicInt.continuous_appr (k + 1)).comp continuous_padicIntPart)
  have heq : { y : ℚ_[p] | (padicIntPart y).digit k = d } =
      (fun y : ℚ_[p] ↦ (padicIntPart y).appr (k + 1) / p ^ k) ⁻¹' {d} := by
    ext y; simp [PadicInt.digit_eq_appr_div]
  rw [heq]; exact (isOpen_discrete {d}).preimage hcont

/-- Multiplying a finite $p$-adic fractional part $m / p^{k'+1}$ by $p$ splits off its new
fractional part $(m \bmod p^{k'}) / p^{k'}$ and leading integer quotient $m / p^{k'}$. -/
lemma mul_p_padicFract_div_mod {x : ℚ_[p]} {k' m : ℕ}
    (hfx : padicFract x = (m : ℚ_[p]) / (p : ℚ_[p]) ^ (k' + 1)) :
    (p : ℚ_[p]) * padicFract x =
      ((m % p ^ k' : ℕ) : ℚ_[p]) / (p : ℚ_[p]) ^ k' + ((m / p ^ k' : ℕ) : ℚ_[p]) := by
  have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hm_eq : m = (m / p ^ k') * p ^ k' + m % p ^ k' := (Nat.div_add_mod' m (p ^ k')).symm
  rw [hfx, show (m : ℚ_[p]) = ((m / p ^ k' : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ k' +
    ((m % p ^ k' : ℕ) : ℚ_[p]) by exact_mod_cast hm_eq, pow_succ']
  field_simp [hpq]; ring

end Helpers

/-! ### Dilation examples: shift map $S$ and non-homeomorphic dilation $f$ -/

section DilationExamples

/-- Shift dilation $S(x) = p^{-1} x$ on $\mathbb{Q}_p$. -/
noncomputable def shiftPadic (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ_[p] := (p : ℚ_[p])⁻¹ * x

/-- $S(x) = p^{-1} x$ on $\mathbb{Q}_p$ satisfies the assumptions of
`theorem1_dilations_padic` and is shadowing, strongly Lipschitz structurally stable, and
topologically stable. -/
theorem shiftPadic_properties {p : ℕ} [hp : Fact p.Prime] :
    HasShadowing (shiftPadic p) ∧
      IsStronglyLipschitzStructurallyStable (shiftPadic p) ∧
      IsTopologicallyStable (shiftPadic p) := by
  let R : Unit → ℚ_[p] → ℚ_[p] := fun _ x ↦ (p : ℚ_[p]) * x
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hcont : Continuous (shiftPadic p) :=
    continuous_const.mul (continuous_id : Continuous (fun x : ℚ_[p] ↦ x))
  have hinv : ∀ _ : Unit, shiftPadic p ∘ R () = id := fun _ ↦ funext fun x ↦ by
    simp [shiftPadic, R, hp0]
  have hcontr : ∀ _ : Unit, IsContraction (R ()) := fun _ ↦
    isContraction_iff.mpr ⟨(p : ℝ)⁻¹, inv_p_pos.le, inv_p_lt_one, fun x y ↦ by
      rw [show R () x - R () y = (p : ℚ_[p]) * (x - y) by dsimp [R]; ring,
        norm_mul, Padic.norm_p]⟩
  have hcov : (⋃ i : Unit, Set.range (R i)) = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨(), (p : ℚ_[p])⁻¹ * y, by simp [R, hp0]⟩
  have hopen : ∀ i : Unit, IsOpen (Set.range (R i)) := fun _ ↦ by
    rw [show Set.range (R ()) = Set.univ from by ext y; exact ⟨fun _ ↦ trivial, fun _ ↦
      ⟨(p : ℚ_[p])⁻¹ * y, by simp [R, hp0]⟩⟩]
    exact isOpen_univ
  have hdisj : Pairwise (Disjoint on fun i : Unit ↦ Set.range (R i)) :=
    fun a b hab ↦ absurd (Subsingleton.elim a b) hab
  obtain ⟨hshad, hstab⟩ := theorem1_dilations_padic hcont hinv hcontr hcov
  exact ⟨hshad, hstab hopen hdisj⟩

/-- Non-homeomorphic dilation $f(x) = \{p^{-1} x\}_p + \lfloor p^{-2} x \rfloor_p$ on
$\mathbb{Q}_p$. -/
noncomputable def nonHomeoDilation (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ_[p] :=
  padicFract ((p : ℚ_[p])⁻¹ * x) + (padicIntPart ((p : ℚ_[p])⁻¹ ^ 2 * x) : ℚ_[p])

/-- Family of contracting right inverses $R_a(x) = p \{x\}_p + a p + p^2 \lfloor x \rfloor_p$
($a \in \{0, \dots, p - 1\}$) for `nonHomeoDilation`. -/
noncomputable def nonHomeoDilationRightInv (p : ℕ) [Fact p.Prime] (a : Fin p)
    (x : ℚ_[p]) : ℚ_[p] :=
  (p : ℚ_[p]) * padicFract x + (a.val : ℚ_[p]) * (p : ℚ_[p]) +
    (p : ℚ_[p]) ^ 2 * (padicIntPart x : ℚ_[p])

/-- `nonHomeoDilation` is continuous, not injective (hence not a homeomorphism), admits the open
pairwise-disjoint covering family of contracting right inverses `nonHomeoDilationRightInv`, and is
shadowing, strongly Lipschitz structurally stable, and topologically stable. -/
theorem nonHomeoDilation_properties {p : ℕ} [hp : Fact p.Prime] :
    Continuous (nonHomeoDilation p) ∧ ¬ Function.Injective (nonHomeoDilation p) ∧
      (∀ a : Fin p, nonHomeoDilation p ∘ nonHomeoDilationRightInv p a = id) ∧
      (∀ a : Fin p, IsContraction (nonHomeoDilationRightInv p a)) ∧
      (⋃ a : Fin p, Set.range (nonHomeoDilationRightInv p a)) = Set.univ ∧
      (∀ a : Fin p, IsOpen (Set.range (nonHomeoDilationRightInv p a))) ∧
      Pairwise (Disjoint on fun a : Fin p ↦ Set.range (nonHomeoDilationRightInv p a)) ∧
      HasShadowing (nonHomeoDilation p) ∧
      IsStronglyLipschitzStructurallyStable (nonHomeoDilation p) ∧
      IsTopologicallyStable (nonHomeoDilation p) := by
  have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hcont : Continuous (nonHomeoDilation p) :=
    (continuous_padicFract.comp (continuous_const.mul continuous_id)).add
      (continuous_subtype_val.comp
        (continuous_padicIntPart.comp
          (continuous_const.mul (continuous_id : Continuous (fun x : ℚ_[p] ↦ x)))))
  have hninj : ¬ Function.Injective (nonHomeoDilation p) := fun hinj ↦ by
    have h0 : nonHomeoDilation p 0 = 0 := by
      dsimp [nonHomeoDilation]
      rw [mul_zero, mul_zero, show (0 : ℚ_[p]) = ((0 : ℤ_[p]) : ℚ_[p]) from rfl,
        padicFract_coe, padicIntPart_coe, PadicInt.coe_zero, add_zero]
    have hp_val : nonHomeoDilation p (p : ℚ_[p]) = 0 := by
      have h1 : (p : ℚ_[p])⁻¹ * (p : ℚ_[p]) = ((1 : ℤ_[p]) : ℚ_[p]) := by
        rw [inv_mul_cancel₀ hpq]; rfl
      have h2 : (p : ℚ_[p])⁻¹ ^ 2 * (p : ℚ_[p]) =
          ((1 : ℕ) : ℚ_[p]) / (p : ℚ_[p]) ^ 1 + ((0 : ℤ_[p]) : ℚ_[p]) := by
        rw [sq, mul_assoc, inv_mul_cancel₀ hpq, mul_one, pow_one, Nat.cast_one, PadicInt.coe_zero,
          add_zero, one_div]
      have hzip2 : padicIntPart ((p : ℚ_[p])⁻¹ ^ 2 * (p : ℚ_[p])) = 0 :=
        (eq_padicFract_and_eq_padicIntPart (k := 1) (m := 1) (z := 0)
          (by simpa using hp.out.one_lt) h2).2
      dsimp [nonHomeoDilation]; rw [h1, hzip2, padicFract_coe, PadicInt.coe_zero, add_zero]
    exact hpq (hinj (hp_val.trans h0.symm))
  have hinv : ∀ a : Fin p, nonHomeoDilation p ∘ nonHomeoDilationRightInv p a = id := fun a ↦
      funext fun x ↦ by
    obtain ⟨k, m, hm, hfx⟩ := exists_nat_lt_pow_padicFract x
    dsimp only [Function.comp_def, nonHomeoDilation, nonHomeoDilationRightInv, id_eq]
    rcases k with _ | k'
    · have hfx0 : padicFract x = 0 := by simp [hfx, Nat.lt_one_iff.mp (by simpa using hm)]
      have hz1 : (p : ℚ_[p])⁻¹ * ((p : ℚ_[p]) * 0 + (a.val : ℚ_[p]) * (p : ℚ_[p]) +
          (p : ℚ_[p]) ^ 2 * (padicIntPart x : ℚ_[p])) =
          (((a.val : ℤ_[p]) + (p : ℤ_[p]) * padicIntPart x : ℤ_[p]) : ℚ_[p]) := by
        push_cast; field_simp [hpq]; ring
      have hz2 : (p : ℚ_[p])⁻¹ ^ 2 * ((p : ℚ_[p]) * 0 + (a.val : ℚ_[p]) * (p : ℚ_[p]) +
          (p : ℚ_[p]) ^ 2 * (padicIntPart x : ℚ_[p])) =
          (a.val : ℚ_[p]) / (p : ℚ_[p]) ^ 1 + (padicIntPart x : ℚ_[p]) := by
        rw [pow_one]; field_simp [hpq]; ring
      have hzip2 := (eq_padicFract_and_eq_padicIntPart (k := 1) (m := a.val)
        (z := padicIntPart x) (by simp) hz2).2
      rw [hfx0, hz1, padicFract_coe, zero_add, hzip2]
      have hsum := padicFract_add_padicIntPart x
      rw [hfx0, zero_add] at hsum; exact hsum
    · have hz1 : (p : ℚ_[p])⁻¹ * ((p : ℚ_[p]) * padicFract x + (a.val : ℚ_[p]) * (p : ℚ_[p]) +
          (p : ℚ_[p]) ^ 2 * (padicIntPart x : ℚ_[p])) =
          (m : ℚ_[p]) / (p : ℚ_[p]) ^ (k' + 1) +
            (((a.val : ℤ_[p]) + (p : ℤ_[p]) * padicIntPart x : ℤ_[p]) : ℚ_[p]) := by
        rw [hfx]; push_cast; field_simp [hpq]; ring
      have hm2_lt : m + a.val * p ^ (k' + 1) < p ^ (k' + 2) := by
        calc m + a.val * p ^ (k' + 1) < p ^ (k' + 1) + (p - 1) * p ^ (k' + 1) :=
              Nat.add_lt_add_of_lt_of_le hm
                (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt a.isLt))
          _ = p ^ (k' + 2) := by zify [hp.out.pos]; ring
      have hz2 : (p : ℚ_[p])⁻¹ ^ 2 * ((p : ℚ_[p]) * padicFract x + (a.val : ℚ_[p]) * (p : ℚ_[p]) +
          (p : ℚ_[p]) ^ 2 * (padicIntPart x : ℚ_[p])) =
          ((m + a.val * p ^ (k' + 1) : ℕ) : ℚ_[p]) / (p : ℚ_[p]) ^ (k' + 2) +
            (padicIntPart x : ℚ_[p]) := by
        rw [hfx]; push_cast; field_simp [hpq]; ring
      have h1 := (eq_padicFract_and_eq_padicIntPart hm hz1).1
      have h2 := (eq_padicFract_and_eq_padicIntPart hm2_lt hz2).2
      rw [h1, h2, ← hfx, padicFract_add_padicIntPart]
  have hcontr : ∀ a : Fin p, IsContraction (nonHomeoDilationRightInv p a) := fun a ↦ by
    refine isContraction_iff.mpr ⟨(p : ℝ)⁻¹, inv_p_pos.le, inv_p_lt_one, fun x y ↦ ?_⟩
    by_cases hfr : padicFract x = padicFract y
    · have hdiff : nonHomeoDilationRightInv p a x - nonHomeoDilationRightInv p a y =
          (p : ℚ_[p]) ^ 2 * ((padicIntPart x - padicIntPart y : ℤ_[p]) : ℚ_[p]) := by
        dsimp [nonHomeoDilationRightInv]
        rw [hfr]; ring
      rw [hdiff, norm_mul, norm_pow, Padic.norm_p, PadicInt.norm_coe,
        ← norm_sub_eq_norm_padicIntPart_sub hfr]
      exact mul_le_mul_of_nonneg_right
        (by rw [sq]; exact mul_le_of_le_one_right inv_p_pos.le inv_p_lt_one.le) (norm_nonneg _)
    · have hlt : ‖(p : ℚ_[p]) ^ 2 * ((padicIntPart x - padicIntPart y : ℤ_[p]) : ℚ_[p])‖ <
          ‖(p : ℚ_[p]) * (padicFract x - padicFract y)‖ := by
        have h1 : 1 ≤ ‖(p : ℚ_[p]) * (padicFract x - padicFract y)‖ :=
          norm_p_mul_padicFract_sub_ge_one hfr
        have h2 : ‖(p : ℚ_[p]) ^ 2 * ((padicIntPart x - padicIntPart y : ℤ_[p]) : ℚ_[p])‖ ≤
            (p : ℝ)⁻¹ ^ 2 := by
          rw [norm_mul, norm_pow, Padic.norm_p, PadicInt.norm_coe]
          exact mul_le_of_le_one_right (pow_nonneg inv_p_pos.le 2) (PadicInt.norm_le_one _)
        exact h2.trans_lt ((pow_lt_one₀ inv_p_pos.le inv_p_lt_one (by decide)).trans_le h1)
      have hdiff : nonHomeoDilationRightInv p a x - nonHomeoDilationRightInv p a y =
          (p : ℚ_[p]) * (padicFract x - padicFract y) +
          (p : ℚ_[p]) ^ 2 * ((padicIntPart x - padicIntPart y : ℤ_[p]) : ℚ_[p]) := by
        dsimp [nonHomeoDilationRightInv]; ring
      rw [hdiff, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le,
        norm_mul, Padic.norm_p, norm_sub_eq_norm_padicFract_sub hfr]
  have hrange : ∀ a : Fin p,
      Set.range (nonHomeoDilationRightInv p a) =
        { y : ℚ_[p] | (padicIntPart y).digit 1 = a.val } := by
    intro a; ext y; simp only [Set.mem_range, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨k, m, hm, hfx⟩ := exists_nat_lt_pow_padicFract x
      rcases k with _ | k'
      · have hfx0 : padicFract x = 0 := by simp [hfx, Nat.lt_one_iff.mp (by simpa using hm)]
        let zR : ℤ_[p] := (0 : ℤ_[p]) + (a.val : ℤ_[p]) * (p : ℤ_[p]) +
          (p : ℤ_[p]) ^ 2 * padicIntPart x
        have hzip := (eq_padicFract_and_eq_padicIntPart (k := 0) (m := 0) (by simp)
          (show nonHomeoDilationRightInv p a x = (0 : ℚ_[p]) / (p : ℚ_[p]) ^ 0 + (zR : ℚ_[p]) by
            simp [nonHomeoDilationRightInv, zR, hfx0])).2
        rw [hzip]; exact (decomp_two_digits_props hp.out.pos a.isLt (padicIntPart x)).2.1
      · let q := m / p ^ k'; let r := m % p ^ k'
        have hmul_fr := mul_p_padicFract_div_mod hfx
        let zR : ℤ_[p] := (q : ℤ_[p]) + (a.val : ℤ_[p]) * (p : ℤ_[p]) +
          (p : ℤ_[p]) ^ 2 * padicIntPart x
        have hzip := (eq_padicFract_and_eq_padicIntPart (Nat.mod_lt m (pow_pos hp.out.pos k'))
          (show nonHomeoDilationRightInv p a x = (r : ℚ_[p]) / (p : ℚ_[p]) ^ k' + (zR : ℚ_[p]) by
            dsimp [nonHomeoDilationRightInv]; rw [hmul_fr]; push_cast [zR]; ring)).2
        rw [hzip]
        exact (decomp_two_digits_props (Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hm))
          a.isLt (padicIntPart x)).2.1
    · intro ha
      obtain ⟨k, m, hm, hfy⟩ := exists_nat_lt_pow_padicFract y
      let d₀ := (padicIntPart y).digit 0
      let w := (PadicInt.digitShift (p := p))^[2] (padicIntPart y)
      let x : ℚ_[p] := (p : ℚ_[p])⁻¹ * (padicFract y + (d₀ : ℚ_[p])) + (w : ℚ_[p])
      have hx_num : m + d₀ * p ^ k < p ^ (k + 1) := by
        calc m + d₀ * p ^ k < p ^ k + (p - 1) * p ^ k :=
              Nat.add_lt_add_of_lt_of_le hm
                (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt ((padicIntPart y).digit_lt 0)))
          _ = p ^ (k + 1) := by zify [hp.out.pos]; ring
      have hx_eq : x = ((m + d₀ * p ^ k : ℕ) : ℚ_[p]) / (p : ℚ_[p]) ^ (k + 1) + (w : ℚ_[p]) := by
        dsimp [x]; rw [hfy, pow_succ']; push_cast; field_simp [hpq]
      obtain ⟨hfrx, hzipx⟩ := eq_padicFract_and_eq_padicIntPart (z := w) hx_num hx_eq
      refine ⟨x, ?_⟩
      dsimp only [nonHomeoDilationRightInv]
      rw [hfrx, hzipx,
        show (p : ℚ_[p]) * (((m + d₀ * p ^ k : ℕ) : ℚ_[p]) / (p : ℚ_[p]) ^ (k + 1)) =
          padicFract y + (d₀ : ℚ_[p]) by
          rw [hfy, pow_succ']; push_cast; field_simp [hpq]]
      have h1 : (padicIntPart y : ℚ_[p]) =
          (d₀ : ℚ_[p]) + (a.val : ℚ_[p]) * (p : ℚ_[p]) + (p : ℚ_[p]) ^ 2 * (w : ℚ_[p]) := by
        have h := PadicInt.eq_appr_add_pow_mul_iterate_digitShift (padicIntPart y) 2
        rw [PadicInt.appr_eq_sum_digit_mul_pow, Finset.sum_range_succ, Finset.sum_range_one,
          pow_zero, mul_one, pow_one, ha] at h
        have hq := congrArg ((↑) : ℤ_[p] → ℚ_[p]) h
        push_cast at hq
        linear_combination hq
      conv_rhs => rw [← padicFract_add_padicIntPart y, h1]
      ring
  have hcov : (⋃ a : Fin p, Set.range (nonHomeoDilationRightInv p a)) = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨⟨(padicIntPart y).digit 1, (padicIntPart y).digit_lt 1⟩, ?_⟩
    rw [hrange]; rfl
  have hopen : ∀ a : Fin p, IsOpen (Set.range (nonHomeoDilationRightInv p a)) := fun a ↦ by
    rw [hrange a]; exact isOpen_padicIntPart_digit_eq
  have hdisj : Pairwise (Disjoint on fun a : Fin p ↦ Set.range (nonHomeoDilationRightInv p a)) :=
    fun a b hab ↦ by
      dsimp only [Function.onFun]; rw [hrange a, hrange b, Set.disjoint_left]
      intro y hya hyb; exact hab (Fin.ext (hya.symm.trans hyb))
  obtain ⟨hshad, hstab⟩ := theorem1_dilations_padic hcont hinv hcontr hcov
  exact ⟨hcont, hninj, hinv, hcontr, hcov, hopen, hdisj, hshad, hstab hopen hdisj⟩

end DilationExamples

/-! ### Contraction examples: affine maps and piecewise $p$-adic contractions -/

section ContractionExamples

/-- Every affine contraction $R(x) = v x + w$ on $\mathbb{Z}_p$ ($v \neq 0$, $\|v\|_p < 1$)
is a bi-Lipschitz contraction with open range and hence strongly Lipschitz structurally stable. -/
theorem affineContraction_padicInt_stable {p : ℕ} [hp : Fact p.Prime] {v w : ℤ_[p]}
    (hv0 : v ≠ 0) (hv1 : ‖v‖ < 1) :
    IsStronglyLipschitzStructurallyStable (fun x : ℤ_[p] ↦ v * x + w) := by
  let R : ℤ_[p] → ℤ_[p] := fun x ↦ v * x + w
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hR : IsBiLipschitzContraction ‖v‖ ‖v‖ R :=
    isBiLipschitzContraction_iff.mpr ⟨hvpos, le_rfl, hv1, fun x y ↦ by
      rw [show R x - R y = v * (x - y) by dsimp [R]; ring, norm_mul]; exact ⟨le_rfl, le_rfl⟩⟩
  have hrange : Set.range R = Metric.closedBall w ‖v‖ := by
    ext z; simp only [Set.mem_range, Metric.mem_closedBall, dist_eq_norm]; refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      rw [show R x - w = v * x by dsimp [R]; ring, norm_mul]
      exact mul_le_of_le_one_right hvpos.le (PadicInt.norm_le_one x)
    · intro hz
      have hq : ‖((z - w : ℤ_[p]) : ℚ_[p]) / (v : ℚ_[p])‖ ≤ 1 := by
        rw [norm_div, PadicInt.norm_coe, PadicInt.norm_coe]
        exact (div_le_one hvpos).mpr hz
      refine ⟨⟨((z - w : ℤ_[p]) : ℚ_[p]) / (v : ℚ_[p]), hq⟩, PadicInt.ext ?_⟩
      have hvq : (v : ℚ_[p]) ≠ 0 := fun h ↦ hv0 (PadicInt.ext h)
      dsimp [R]
      change (v : ℚ_[p]) * (((z - w : ℤ_[p]) : ℚ_[p]) / (v : ℚ_[p])) + (w : ℚ_[p]) = (z : ℚ_[p])
      rw [mul_div_cancel₀ _ hvq, PadicInt.coe_sub, sub_add_cancel]
  have hopen : IsOpen (Set.range R) := by
    rw [hrange]; exact IsUltrametricDist.isOpen_closedBall w hvpos.ne'
  exact theorem3_contractions_padicInt hR hopen

/-- Every affine contraction $R(x) = v x + w$ on $\mathbb{Q}_p$ ($v \neq 0$, $\|v\|_p < 1$)
is a scaling bi-Lipschitz contraction with open range and hence strongly Lipschitz structurally
stable. -/
theorem affineContraction_padic_stable {p : ℕ} [Fact p.Prime] {v w : ℚ_[p]}
    (hv0 : v ≠ 0) (hv1 : ‖v‖ < 1) :
    IsStronglyLipschitzStructurallyStable (fun x : ℚ_[p] ↦ v * x + w) := by
  let R : ℚ_[p] → ℚ_[p] := fun x ↦ v * x + w
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hR : IsBiLipschitzContraction ‖v‖ ‖v‖ R :=
    isBiLipschitzContraction_iff.mpr ⟨hvpos, le_rfl, hv1, fun x y ↦ by
      rw [show R x - R y = v * (x - y) by dsimp [R]; ring, norm_mul]; exact ⟨le_rfl, le_rfl⟩⟩
  have hopen : IsOpen (Set.range R) := by
    rw [show Set.range R = Set.univ from by ext z; exact ⟨fun _ ↦ trivial, fun _ ↦
      ⟨(z - w) / v, by dsimp [R]; field_simp [hv0]; ring⟩⟩]
    exact isOpen_univ
  have hscal : IsScaling p R := isScaling_padic_iff.mpr fun x₁ x₂ y₁ y₂ hxy ↦ by
    rw [show R x₁ - R x₂ = v * (x₁ - x₂) by dsimp [R]; ring,
      show R y₁ - R y₂ = v * (y₁ - y₂) by dsimp [R]; ring, norm_mul, norm_mul, hxy]
  exact theorem3_contractions_padic hR hopen hscal

/-- Piecewise contraction $R(x) = u \{x\}_p + v \lfloor x \rfloor_p + w$ on $\mathbb{Q}_p$. -/
noncomputable def piecewiseContraction (p : ℕ) [Fact p.Prime] (u v w x : ℚ_[p]) : ℚ_[p] :=
  u * padicFract x + v * (padicIntPart x : ℚ_[p]) + w

/-- Whenever $0 < \|v\|_p < \|u\|_p < 1$, `piecewiseContraction p u v w` is a scaling bi-Lipschitz
contraction with open image on $\mathbb{Q}_p$ and hence strongly Lipschitz structurally stable;
taking $u = p, v = p^2, w = 0$ yields a non-surjective (hence non-homeomorphic) example. -/
theorem piecewiseContraction_properties {p : ℕ} [hp : Fact p.Prime] {u v w : ℚ_[p]}
    (hv0 : v ≠ 0) (hvu : ‖v‖ < ‖u‖) (hu1 : ‖u‖ < 1) :
    IsBiLipschitzContraction ‖v‖ ‖u‖ (piecewiseContraction p u v w) ∧
      IsOpen (Set.range (piecewiseContraction p u v w)) ∧
      IsScaling p (piecewiseContraction p u v w) ∧
      IsStronglyLipschitzStructurallyStable (piecewiseContraction p u v w) ∧
      ¬ Function.Surjective (piecewiseContraction p (p : ℚ_[p]) ((p : ℚ_[p]) ^ 2) 0) := by
  let R := piecewiseContraction p u v w
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hnorm : ∀ x y : ℚ_[p],
      ‖R x - R y‖ = (if ‖x - y‖ ≤ 1 then ‖v‖ else ‖u‖) * ‖x - y‖ := fun x y ↦ by
    by_cases hxy : ‖x - y‖ ≤ 1
    · have hfr : padicFract x = padicFract y := padicFract_eq_of_norm_sub_le_one hxy
      have hdiff : R x - R y = v * ((padicIntPart x - padicIntPart y : ℤ_[p]) : ℚ_[p]) := by
        dsimp [R, piecewiseContraction]
        rw [hfr]; ring
      rw [show (if ‖x - y‖ ≤ 1 then ‖v‖ else ‖u‖) = ‖v‖ by simp only [hxy, ↓reduceIte],
        hdiff, norm_mul, PadicInt.norm_coe, ← norm_sub_eq_norm_padicIntPart_sub hfr]
    · have hfr : padicFract x ≠ padicFract y := fun h ↦ hxy (by
        rw [norm_sub_eq_norm_padicIntPart_sub h]; exact PadicInt.norm_le_one _)
      have hgt1 : 1 < ‖padicFract x - padicFract y‖ := norm_padicFract_sub_gt_one hfr
      have hlt : ‖v * ((padicIntPart x - padicIntPart y : ℤ_[p]) : ℚ_[p])‖ <
          ‖u * (padicFract x - padicFract y)‖ := by
        rw [norm_mul, norm_mul, PadicInt.norm_coe]
        calc ‖v‖ * ‖padicIntPart x - padicIntPart y‖ ≤ ‖v‖ * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) hvpos.le
          _ = ‖v‖ := mul_one _
          _ < ‖u‖ := hvu
          _ < ‖u‖ * ‖padicFract x - padicFract y‖ :=
              lt_mul_of_one_lt_right (hvpos.trans hvu) hgt1
      have hdiff : R x - R y = u * (padicFract x - padicFract y) +
          v * ((padicIntPart x - padicIntPart y : ℤ_[p]) : ℚ_[p]) := by
        dsimp [R, piecewiseContraction]; ring
      rw [show (if ‖x - y‖ ≤ 1 then ‖v‖ else ‖u‖) = ‖u‖ by simp only [hxy, ↓reduceIte],
        hdiff, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le,
        norm_mul, norm_sub_eq_norm_padicFract_sub hfr]
  have hR : IsBiLipschitzContraction ‖v‖ ‖u‖ R :=
    isBiLipschitzContraction_iff.mpr ⟨hvpos, hvu.le, hu1, fun x y ↦ by
      rw [hnorm x y]; split_ifs
      · exact ⟨le_rfl, mul_le_mul_of_nonneg_right hvu.le (norm_nonneg _)⟩
      · exact ⟨mul_le_mul_of_nonneg_right hvu.le (norm_nonneg _), le_rfl⟩⟩
  have hopen : IsOpen (Set.range R) := Metric.isOpen_iff.mpr (by
    rintro _ ⟨x₀, rfl⟩
    refine ⟨‖v‖, hvpos, fun z hz ↦ ?_⟩
    have hq : ‖(z - R x₀) / v‖ ≤ 1 := by
      rw [norm_div, div_le_one hvpos]; exact (Metric.mem_ball.mp hz).le
    let w' : ℤ_[p] := padicIntPart x₀ + ⟨(z - R x₀) / v, hq⟩
    obtain ⟨k, m, hm, hfx⟩ := exists_nat_lt_pow_padicFract x₀
    let x := padicFract x₀ + (w' : ℚ_[p])
    obtain ⟨hfrx, hzipx⟩ := eq_padicFract_and_eq_padicIntPart (z := w') hm (by rw [← hfx])
    refine ⟨x, ?_⟩
    dsimp [R, piecewiseContraction]
    rw [hfrx, ← hfx, hzipx]
    have hcoe : (w' : ℚ_[p]) = (padicIntPart x₀ : ℚ_[p]) + (z - R x₀) / v := rfl
    rw [hcoe]; field_simp [hv0]; dsimp [R, piecewiseContraction]; ring)
  have hscal : IsScaling p R := isScaling_padic_iff.mpr fun x₁ x₂ y₁ y₂ hxy ↦ by
    rw [hnorm x₁ x₂, hnorm y₁ y₂, hxy]
  have hnsurj : ¬ Function.Surjective
      (piecewiseContraction p (p : ℚ_[p]) ((p : ℚ_[p]) ^ 2) 0) := fun hsurj ↦ by
    obtain ⟨x, hx⟩ := hsurj (p : ℚ_[p])
    obtain ⟨k, m, hm, hfx⟩ := exists_nat_lt_pow_padicFract x
    have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hdigit : (padicIntPart
        (piecewiseContraction p (p : ℚ_[p]) ((p : ℚ_[p]) ^ 2) 0 x)).digit 1 = 0 := by
      dsimp [piecewiseContraction]; rw [add_zero]
      rcases k with _ | k'
      · have hfx0 : padicFract x = 0 := by simp [hfx, Nat.lt_one_iff.mp (by simpa using hm)]
        let zR : ℤ_[p] :=
          (0 : ℤ_[p]) + (0 : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * padicIntPart x
        have hzip := (eq_padicFract_and_eq_padicIntPart (k := 0) (m := 0) (by simp)
          (show (p : ℚ_[p]) * padicFract x + (p : ℚ_[p]) ^ 2 * (padicIntPart x : ℚ_[p]) =
            (0 : ℚ_[p]) / (p : ℚ_[p]) ^ 0 + (zR : ℚ_[p]) by simp [zR, hfx0])).2
        rw [hzip]; exact (decomp_two_digits_props hp.out.pos hp.out.pos (padicIntPart x)).2.1
      · let q := m / p ^ k'; let r := m % p ^ k'
        have hmul_fr := mul_p_padicFract_div_mod hfx
        let zR : ℤ_[p] :=
          (q : ℤ_[p]) + (0 : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * padicIntPart x
        have hzip := (eq_padicFract_and_eq_padicIntPart (Nat.mod_lt m (pow_pos hp.out.pos k'))
          (show (p : ℚ_[p]) * padicFract x + (p : ℚ_[p]) ^ 2 * (padicIntPart x : ℚ_[p]) =
            (r : ℚ_[p]) / (p : ℚ_[p]) ^ k' + (zR : ℚ_[p]) by
            rw [hmul_fr]; push_cast [zR]; ring)).2
        rw [hzip]
        exact (decomp_two_digits_props (Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hm))
          hp.out.pos (padicIntPart x)).2.1
    rw [hx] at hdigit
    have hp_dig : (padicIntPart (p : ℚ_[p])).digit 1 = 1 := by
      have hp_eq : (p : ℚ_[p]) = (((0 : ℤ_[p]) + (1 : ℤ_[p]) * (p : ℤ_[p]) +
          (p : ℤ_[p]) ^ 2 * 0 : ℤ_[p]) : ℚ_[p]) := by push_cast; ring
      rw [hp_eq, padicIntPart_coe]
      exact (decomp_two_digits_props hp.out.pos hp.out.one_lt (0 : ℤ_[p])).2.1
    omega
  exact ⟨hR, hopen, hscal, theorem3_contractions_padic hR hopen hscal, hnsurj⟩

end ContractionExamples

/-! ### Independence counterexamples $R_1$ and $R_2$ -/

section CounterexamplesR1R2

private lemma norm_and_val_eq_of_padicFract_eq {p : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]}
    (hx : ¬ ‖x‖ ≤ 1) (hy : ¬ ‖y‖ ≤ 1) (hfr : padicFract x = padicFract y) :
    ‖x‖ = ‖y‖ ∧ x.valuation = y.valuation := by
  have hx_gt : 1 < ‖padicFract x‖ := by
    have hne : padicFract x ≠ 0 := (padicFract_eq_zero_iff x).not.mpr hx
    simpa [padicFract_zero_eq] using
      norm_padicFract_sub_gt_one (x := x) (y := 0) (by simpa [padicFract_zero_eq] using hne)
  have hle_x : ‖(padicIntPart x : ℚ_[p])‖ ≤ 1 := by
    rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hle_y : ‖(padicIntPart y : ℚ_[p])‖ ≤ 1 := by
    rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hnorm_eq : ‖x‖ = ‖y‖ := by
    rw [← padicFract_add_padicIntPart x, ← padicFract_add_padicIntPart y, hfr,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hle_x.trans_lt (by rwa [← hfr])).ne',
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hle_y.trans_lt (hfr ▸ hx_gt)).ne',
      max_eq_left (hle_x.trans (by rw [← hfr]; exact hx_gt.le)),
      max_eq_left (hle_y.trans (hfr ▸ hx_gt).le)]
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hval_eq : x.valuation = y.valuation := by
    have heq := hnorm_eq
    rw [Padic.norm_eq_zpow_neg_valuation hx0, Padic.norm_eq_zpow_neg_valuation hy0] at heq
    have := (zpow_right_injective₀ (p_pos_real (p := p)) (p_gt_one_real (p := p)).ne') heq
    omega
  exact ⟨hnorm_eq, hval_eq⟩

/-- Counterexample $R_1 : \mathbb{Q}_p \to \mathbb{Q}_p$: open image, left-invertible contraction,
neither bi-Lipschitz nor scaling. -/
noncomputable def exampleR1 (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ_[p] :=
  if ‖x‖ ≤ 1 then (p : ℚ_[p]) ^ 2 * x
  else (p : ℚ_[p]) * padicFract x +
    (p : ℚ_[p]) ^ ((-x.valuation).toNat + 1) * (padicIntPart x : ℚ_[p])

/-- $R_1$ is a left-invertible contraction on $\mathbb{Q}_p$ with open image that is neither
bi-Lipschitz nor $p$-scaling. -/
theorem exampleR1_properties {p : ℕ} [hp : Fact p.Prime] :
    IsContraction (exampleR1 p) ∧ (∃ L : ℚ_[p] → ℚ_[p], L ∘ exampleR1 p = id) ∧
      IsOpen (Set.range (exampleR1 p)) ∧
      (¬ ∃ c₁ c₂, IsBiLipschitzContraction c₁ c₂ (exampleR1 p)) ∧ ¬ IsScaling p (exampleR1 p) := by
  have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hk_ge_one : ∀ x : ℚ_[p], 1 < ‖x‖ → 1 ≤ (-x.valuation).toNat := fun x hx ↦ by
    have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
    have hval : x.valuation < 0 :=
      not_le.mp ((Padic.norm_le_one_iff_val_nonneg x).not.mp (not_le.mpr hx))
    omega
  have hnorm_tail : ∀ x : ℚ_[p], 1 < ‖x‖ →
      ‖(p : ℚ_[p]) ^ ((-x.valuation).toNat + 1)‖ ≤ (p : ℝ)⁻¹ ^ 2 := fun x hx ↦ by
    rw [norm_pow, Padic.norm_p]
    exact pow_le_pow_of_le_one inv_p_pos.le inv_p_lt_one.le (by have := hk_ge_one x hx; omega)
  have hinj : Function.Injective (exampleR1 p) := fun x y hxy ↦ by
    by_contra hne
    by_cases hx : ‖x‖ ≤ 1 <;> by_cases hy : ‖y‖ ≤ 1
    · dsimp [exampleR1] at hxy; simp only [hx, hy, ↓reduceIte] at hxy
      exact hne (mul_left_cancel₀ (pow_ne_zero 2 hpq) hxy)
    · have hfr : padicFract x ≠ padicFract y := by
        intro h; rw [padicFract_of_norm_le_one hx] at h
        exact hy ((padicFract_eq_zero_iff y).mp h.symm)
      have hy1 : 1 < ‖y‖ := lt_of_not_ge hy
      have h1 : 1 ≤ ‖(p : ℚ_[p]) * padicFract y‖ := by
        simpa [padicFract_zero_eq] using
          norm_p_mul_padicFract_sub_ge_one (x := y) (y := 0)
            (by simpa [padicFract_zero_eq, padicFract_of_norm_le_one hx] using hfr.symm)
      have h2 : ‖(p : ℚ_[p]) ^ 2 * x -
          (p : ℚ_[p]) ^ ((-y.valuation).toNat + 1) * (padicIntPart y : ℚ_[p])‖ ≤
          (p : ℝ)⁻¹ ^ 2 := by
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul, norm_pow, Padic.norm_p]
          exact mul_le_of_le_one_right (pow_nonneg inv_p_pos.le 2) hx
        · rw [norm_neg, norm_mul, PadicInt.norm_coe]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (PadicInt.norm_le_one _)).trans (hnorm_tail y hy1)
      have hlt : ‖(p : ℚ_[p]) ^ 2 * x -
          (p : ℚ_[p]) ^ ((-y.valuation).toNat + 1) * (padicIntPart y : ℚ_[p])‖ <
          ‖(p : ℚ_[p]) * padicFract y‖ :=
        h2.trans_lt ((pow_lt_one₀ inv_p_pos.le inv_p_lt_one (by decide)).trans_le h1)
      have hsub0 : exampleR1 p x - exampleR1 p y = 0 := sub_eq_zero.mpr hxy
      have hneq0 : ‖(p : ℚ_[p]) * padicFract y -
          ((p : ℚ_[p]) ^ 2 * x -
            (p : ℚ_[p]) ^ ((-y.valuation).toNat + 1) * (padicIntPart y : ℚ_[p]))‖ =
          ‖(p : ℚ_[p]) * padicFract y‖ := by
        rw [sub_eq_add_neg,
          IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact hlt.ne'),
          norm_neg, max_eq_left hlt.le]
      have hzero : ‖(p : ℚ_[p]) * padicFract y‖ = 0 := by
        rw [← hneq0]
        convert congrArg norm (congrArg Neg.neg hsub0) using 1
        · congr 1; dsimp [exampleR1]; simp only [hx, hy, ↓reduceIte]; ring
        · simp
      have hpos1 : (0 : ℝ) < 1 := one_pos
      linarith
    · have hfr : padicFract x ≠ padicFract y := by
        intro h; rw [padicFract_of_norm_le_one hy] at h
        exact hx ((padicFract_eq_zero_iff x).mp h)
      have hx1 : 1 < ‖x‖ := lt_of_not_ge hx
      have h1 : 1 ≤ ‖(p : ℚ_[p]) * padicFract x‖ := by
        simpa [padicFract_zero_eq] using
          norm_p_mul_padicFract_sub_ge_one (x := x) (y := 0)
            (by simpa [padicFract_zero_eq, padicFract_of_norm_le_one hy] using hfr)
      have h2 : ‖(p : ℚ_[p]) ^ ((-x.valuation).toNat + 1) * (padicIntPart x : ℚ_[p]) -
          (p : ℚ_[p]) ^ 2 * y‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul, PadicInt.norm_coe]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (PadicInt.norm_le_one _)).trans (hnorm_tail x hx1)
        · rw [norm_neg, norm_mul, norm_pow, Padic.norm_p]
          exact mul_le_of_le_one_right (pow_nonneg inv_p_pos.le 2) hy
      have hlt : ‖(p : ℚ_[p]) ^ ((-x.valuation).toNat + 1) * (padicIntPart x : ℚ_[p]) -
          (p : ℚ_[p]) ^ 2 * y‖ < ‖(p : ℚ_[p]) * padicFract x‖ :=
        h2.trans_lt ((pow_lt_one₀ inv_p_pos.le inv_p_lt_one (by decide)).trans_le h1)
      have hneq : exampleR1 p x - exampleR1 p y ≠ 0 := by
        intro h0; have hn : ‖exampleR1 p x - exampleR1 p y‖ = 0 := by rw [h0, norm_zero]
        have heq : ‖exampleR1 p x - exampleR1 p y‖ = ‖(p : ℚ_[p]) * padicFract x‖ := by
          rw [show exampleR1 p x - exampleR1 p y = (p : ℚ_[p]) * padicFract x +
              ((p : ℚ_[p]) ^ ((-x.valuation).toNat + 1) * (padicIntPart x : ℚ_[p]) -
                (p : ℚ_[p]) ^ 2 * y) by
              dsimp [exampleR1]; simp only [hx, hy, ↓reduceIte]; ring,
            IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
        have hpos1 : (0 : ℝ) < 1 := one_pos
        linarith
      exact hneq (sub_eq_zero.mpr hxy)
    · by_cases hfr : padicFract x = padicFract y
      · have hval_eq : x.valuation = y.valuation :=
          (norm_and_val_eq_of_padicFract_eq hx hy hfr).2
        dsimp [exampleR1] at hxy; simp only [hx, hy, ↓reduceIte, hfr, hval_eq] at hxy
        have hzip : padicIntPart x = padicIntPart y :=
          PadicInt.ext (mul_left_cancel₀ (pow_ne_zero _ hpq) (add_left_cancel hxy))
        exact hne (by
          rw [← padicFract_add_padicIntPart x, ← padicFract_add_padicIntPart y, hfr, hzip])
      · have h1 : 1 ≤ ‖(p : ℚ_[p]) * (padicFract x - padicFract y)‖ :=
          norm_p_mul_padicFract_sub_ge_one hfr
        have h2 : ‖(p : ℚ_[p]) ^ ((-x.valuation).toNat + 1) * (padicIntPart x : ℚ_[p]) -
            (p : ℚ_[p]) ^ ((-y.valuation).toNat + 1) * (padicIntPart y : ℚ_[p])‖ ≤
            (p : ℝ)⁻¹ ^ 2 := by
          rw [sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [norm_mul, PadicInt.norm_coe]
            exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans
              (hnorm_tail x (lt_of_not_ge hx))
          · rw [norm_neg, norm_mul, PadicInt.norm_coe]
            exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans
              (hnorm_tail y (lt_of_not_ge hy))
        have hlt : ‖(p : ℚ_[p]) ^ ((-x.valuation).toNat + 1) * (padicIntPart x : ℚ_[p]) -
            (p : ℚ_[p]) ^ ((-y.valuation).toNat + 1) * (padicIntPart y : ℚ_[p])‖ <
            ‖(p : ℚ_[p]) * (padicFract x - padicFract y)‖ :=
          h2.trans_lt ((pow_lt_one₀ inv_p_pos.le inv_p_lt_one (by decide)).trans_le h1)
        have hneq : exampleR1 p x - exampleR1 p y ≠ 0 := by
          intro h0; have hn : ‖exampleR1 p x - exampleR1 p y‖ = 0 := by rw [h0, norm_zero]
          have heq : ‖exampleR1 p x - exampleR1 p y‖ =
              ‖(p : ℚ_[p]) * (padicFract x - padicFract y)‖ := by
            rw [show exampleR1 p x - exampleR1 p y = (p : ℚ_[p]) * (padicFract x - padicFract y) +
                ((p : ℚ_[p]) ^ ((-x.valuation).toNat + 1) * (padicIntPart x : ℚ_[p]) -
                (p : ℚ_[p]) ^ ((-y.valuation).toNat + 1) * (padicIntPart y : ℚ_[p])) by
                dsimp [exampleR1]; simp only [hx, hy, ↓reduceIte]; ring,
              IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
          have hpos1 : (0 : ℝ) < 1 := one_pos
          linarith
        exact hneq (sub_eq_zero.mpr hxy)
  have hcontr : IsContraction (exampleR1 p) := by
    refine isContraction_iff.mpr ⟨(p : ℝ)⁻¹, inv_p_pos.le, inv_p_lt_one, fun x y ↦ ?_⟩
    by_cases hx : ‖x‖ ≤ 1 <;> by_cases hy : ‖y‖ ≤ 1
    · dsimp [exampleR1]; simp only [hx, hy, ↓reduceIte, ← mul_sub, norm_mul, norm_pow, Padic.norm_p]
      exact mul_le_mul_of_nonneg_right
        (by rw [sq]; exact mul_le_of_le_one_right inv_p_pos.le inv_p_lt_one.le) (norm_nonneg _)
    · have hy1 : 1 < ‖y‖ := lt_of_not_ge hy
      have hfr : padicFract x ≠ padicFract y := by
        intro h; rw [padicFract_of_norm_le_one hx] at h
        exact hy ((padicFract_eq_zero_iff y).mp h.symm)
      have h1 : 1 ≤ ‖(p : ℚ_[p]) * padicFract y‖ := by
        simpa [padicFract_zero_eq] using
          norm_p_mul_padicFract_sub_ge_one (x := y) (y := 0)
            (by simpa [padicFract_zero_eq, padicFract_of_norm_le_one hx] using hfr.symm)
      have h2 : ‖(p : ℚ_[p]) ^ 2 * x -
          (p : ℚ_[p]) ^ ((-y.valuation).toNat + 1) * (padicIntPart y : ℚ_[p])‖ ≤
          (p : ℝ)⁻¹ ^ 2 := by
        rw [sub_eq_add_neg]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul, norm_pow, Padic.norm_p]
          exact mul_le_of_le_one_right (pow_nonneg inv_p_pos.le 2) hx
        · rw [norm_neg, norm_mul, PadicInt.norm_coe]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (PadicInt.norm_le_one _)).trans (hnorm_tail y hy1)
      have hlt := h2.trans_lt ((pow_lt_one₀ inv_p_pos.le inv_p_lt_one (by decide)).trans_le h1)
      rw [show exampleR1 p x - exampleR1 p y = -(p : ℚ_[p]) * padicFract y +
          ((p : ℚ_[p]) ^ 2 * x -
            (p : ℚ_[p]) ^ ((-y.valuation).toNat + 1) * (padicIntPart y : ℚ_[p])) by
          dsimp [exampleR1]; simp only [hx, hy, ↓reduceIte]; ring,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [neg_mul, norm_neg]; exact hlt.ne'),
        neg_mul, norm_neg, max_eq_left hlt.le, norm_mul, Padic.norm_p,
        show padicFract y = padicFract y - padicFract x by
          rw [padicFract_of_norm_le_one hx, sub_zero],
        ← norm_sub_eq_norm_padicFract_sub hfr.symm, norm_sub_rev]
    · have hx1 : 1 < ‖x‖ := lt_of_not_ge hx
      have hfr : padicFract x ≠ padicFract y := by
        intro h; rw [padicFract_of_norm_le_one hy] at h
        exact hx ((padicFract_eq_zero_iff x).mp h)
      have h1 : 1 ≤ ‖(p : ℚ_[p]) * padicFract x‖ := by
        simpa [padicFract_zero_eq] using
          norm_p_mul_padicFract_sub_ge_one (x := x) (y := 0)
            (by simpa [padicFract_zero_eq, padicFract_of_norm_le_one hy] using hfr)
      have h2 : ‖(p : ℚ_[p]) ^ ((-x.valuation).toNat + 1) * (padicIntPart x : ℚ_[p]) -
          (p : ℚ_[p]) ^ 2 * y‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
        rw [sub_eq_add_neg]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul, PadicInt.norm_coe]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (PadicInt.norm_le_one _)).trans (hnorm_tail x hx1)
        · rw [norm_neg, norm_mul, norm_pow, Padic.norm_p]
          exact mul_le_of_le_one_right (pow_nonneg inv_p_pos.le 2) hy
      have hlt := h2.trans_lt ((pow_lt_one₀ inv_p_pos.le inv_p_lt_one (by decide)).trans_le h1)
      rw [show exampleR1 p x - exampleR1 p y = (p : ℚ_[p]) * padicFract x +
          ((p : ℚ_[p]) ^ ((-x.valuation).toNat + 1) * (padicIntPart x : ℚ_[p]) -
            (p : ℚ_[p]) ^ 2 * y) by
          dsimp [exampleR1]; simp only [hx, hy, ↓reduceIte]; ring,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le,
        norm_mul, Padic.norm_p,
        show padicFract x = padicFract x - padicFract y by
          rw [padicFract_of_norm_le_one hy, sub_zero],
        ← norm_sub_eq_norm_padicFract_sub hfr]
    · by_cases hfr : padicFract x = padicFract y
      · have hval_eq : x.valuation = y.valuation :=
          (norm_and_val_eq_of_padicFract_eq hx hy hfr).2
        have hdiff : exampleR1 p x - exampleR1 p y = (p : ℚ_[p]) ^ ((-x.valuation).toNat + 1) *
            ((padicIntPart x - padicIntPart y : ℤ_[p]) : ℚ_[p]) := by
          dsimp [exampleR1]; simp only [hx, hy, ↓reduceIte, hfr, hval_eq]; ring
        rw [hdiff, norm_mul, PadicInt.norm_coe, ← norm_sub_eq_norm_padicIntPart_sub hfr]
        exact mul_le_mul_of_nonneg_right
          ((hnorm_tail x (lt_of_not_ge hx)).trans
            (by rw [sq]; exact mul_le_of_le_one_right inv_p_pos.le inv_p_lt_one.le))
          (norm_nonneg _)
      · have h1 : 1 ≤ ‖(p : ℚ_[p]) * (padicFract x - padicFract y)‖ :=
          norm_p_mul_padicFract_sub_ge_one hfr
        have h2 : ‖(p : ℚ_[p]) ^ ((-x.valuation).toNat + 1) * (padicIntPart x : ℚ_[p]) -
            (p : ℚ_[p]) ^ ((-y.valuation).toNat + 1) * (padicIntPart y : ℚ_[p])‖ ≤
            (p : ℝ)⁻¹ ^ 2 := by
          rw [sub_eq_add_neg]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [norm_mul, PadicInt.norm_coe]
            exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans
              (hnorm_tail x (lt_of_not_ge hx))
          · rw [norm_neg, norm_mul, PadicInt.norm_coe]
            exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans
              (hnorm_tail y (lt_of_not_ge hy))
        have hlt := h2.trans_lt ((pow_lt_one₀ inv_p_pos.le inv_p_lt_one (by decide)).trans_le h1)
        rw [show exampleR1 p x - exampleR1 p y = (p : ℚ_[p]) * (padicFract x - padicFract y) +
            ((p : ℚ_[p]) ^ ((-x.valuation).toNat + 1) * (padicIntPart x : ℚ_[p]) -
            (p : ℚ_[p]) ^ ((-y.valuation).toNat + 1) * (padicIntPart y : ℚ_[p])) by
            dsimp [exampleR1]; simp only [hx, hy, ↓reduceIte]; ring,
          IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le,
          norm_mul, Padic.norm_p, norm_sub_eq_norm_padicFract_sub hfr]
  have hopen : IsOpen (Set.range (exampleR1 p)) := Metric.isOpen_iff.mpr (by
    rintro _ ⟨x₀, rfl⟩
    by_cases hx₀ : ‖x₀‖ ≤ 1
    · refine ⟨(p : ℝ)⁻¹ ^ 2, pow_pos inv_p_pos 2, fun z hz ↦ ?_⟩
      have hq : ‖(z - exampleR1 p x₀) / (p : ℚ_[p]) ^ 2‖ ≤ 1 := by
        rw [norm_div, norm_pow, Padic.norm_p, div_le_one (pow_pos inv_p_pos 2)]
        exact (Metric.mem_ball.mp hz).le
      let y := x₀ + (z - exampleR1 p x₀) / (p : ℚ_[p]) ^ 2
      have hy : ‖y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx₀ hq)
      refine ⟨y, ?_⟩
      dsimp [exampleR1]; simp only [hy, ↓reduceIte]
      have hpow : (p : ℚ_[p]) ^ 2 ≠ 0 := pow_ne_zero 2 hpq
      dsimp [y, exampleR1]; simp only [hx₀, ↓reduceIte]; field_simp [hpow]; ring
    · let k := (-x₀.valuation).toNat
      have hk1 : 1 ≤ k := hk_ge_one x₀ (lt_of_not_ge hx₀)
      refine ⟨(p : ℝ)⁻¹ ^ (k + 1), pow_pos inv_p_pos (k + 1), fun z hz ↦ ?_⟩
      have hq : ‖(z - exampleR1 p x₀) / (p : ℚ_[p]) ^ (k + 1)‖ ≤ 1 := by
        rw [norm_div, norm_pow, Padic.norm_p, div_le_one (pow_pos inv_p_pos (k + 1))]
        exact (Metric.mem_ball.mp hz).le
      let w : ℤ_[p] := padicIntPart x₀ + ⟨(z - exampleR1 p x₀) / (p : ℚ_[p]) ^ (k + 1), hq⟩
      obtain ⟨k₀, m, hm, hfx⟩ := exists_nat_lt_pow_padicFract x₀
      let y := padicFract x₀ + (w : ℚ_[p])
      obtain ⟨hfry, hzipy⟩ := eq_padicFract_and_eq_padicIntPart (z := w) hm (by rw [← hfx])
      have hfrx0_ne : padicFract x₀ ≠ 0 := (padicFract_eq_zero_iff x₀).not.mpr hx₀
      have hfrx0_gt : 1 < ‖padicFract x₀‖ := by
        simpa [padicFract_zero_eq] using
          norm_padicFract_sub_gt_one (x := x₀) (y := 0)
            (by simpa [padicFract_zero_eq] using hfrx0_ne)
      have hle_x0 : ‖(padicIntPart x₀ : ℚ_[p])‖ ≤ 1 := by
        rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one _
      have hle_w : ‖(w : ℚ_[p])‖ ≤ 1 := by
        rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one _
      have hny : ‖y‖ = ‖x₀‖ := by
        have hx0_norm : ‖x₀‖ = ‖padicFract x₀‖ := by
          conv_lhs => rw [← padicFract_add_padicIntPart x₀]
          rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hle_x0.trans_lt hfrx0_gt).ne',
            max_eq_left (hle_x0.trans hfrx0_gt.le)]
        dsimp [y]
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hle_w.trans_lt hfrx0_gt).ne',
          max_eq_left (hle_w.trans hfrx0_gt.le), hx0_norm]
      have hy_gt : ¬ ‖y‖ ≤ 1 := by rwa [hny]
      have hy_val : y.valuation = x₀.valuation := by
        have hx00 : x₀ ≠ 0 := by rintro rfl; simp at hx₀
        have hy00 : y ≠ 0 := by intro h0; rw [h0, norm_zero] at hy_gt; norm_num at hy_gt
        rw [Padic.norm_eq_zpow_neg_valuation hy00, Padic.norm_eq_zpow_neg_valuation hx00] at hny
        have := (zpow_right_injective₀ p_pos_real p_gt_one_real.ne') hny
        omega
      refine ⟨y, ?_⟩
      dsimp [exampleR1]; simp only [hy_gt, ↓reduceIte, hy_val]
      rw [hfry, ← hfx, hzipy]
      have hpow : (p : ℚ_[p]) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hpq
      change (p : ℚ_[p]) * padicFract x₀ + (p : ℚ_[p]) ^ (k + 1) *
        ((padicIntPart x₀ : ℚ_[p]) + (z - exampleR1 p x₀) / (p : ℚ_[p]) ^ (k + 1)) = z
      dsimp [exampleR1]; simp only [hx₀, ↓reduceIte]; field_simp [hpow]; ring)
  have hnbilip : ¬ ∃ c₁ c₂, IsBiLipschitzContraction c₁ c₂ (exampleR1 p) := by
    rintro ⟨c₁, c₂, hbilip⟩
    obtain ⟨hc₁, _, _, hlip⟩ := isBiLipschitzContraction_iff.mp hbilip
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hc₁ (inv_p_lt_one (p := p))
    let m := k + 1
    let x : ℚ_[p] := (p : ℚ_[p])⁻¹ ^ m
    let y : ℚ_[p] := x + 1
    have hx_norm : ‖x‖ = (p : ℝ) ^ (m : ℤ) := by
      dsimp [x]; rw [norm_pow, norm_inv, Padic.norm_p, inv_inv, zpow_natCast]
    have hx_not : ¬ ‖x‖ ≤ 1 := by
      rw [hx_norm, not_le]; exact one_lt_zpow₀ p_gt_one_real (by omega)
    have hy_norm : ‖y‖ = (p : ℝ) ^ (m : ℤ) := by
      dsimp [y]; rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [norm_one, hx_norm]; exact (one_lt_zpow₀ p_gt_one_real (by omega)).ne'),
        max_eq_left (by rw [norm_one, hx_norm]; exact (one_lt_zpow₀ p_gt_one_real (by omega)).le),
        hx_norm]
    have hy_not : ¬ ‖y‖ ≤ 1 := by rw [hy_norm, ← hx_norm]; exact hx_not
    have hx_eq1 : x = ((1 : ℕ) : ℚ_[p]) / (p : ℚ_[p]) ^ m + ((0 : ℤ_[p]) : ℚ_[p]) := by
      simp [x, inv_pow]
    have hfr_x : padicFract x = x := by
      rw [(eq_padicFract_and_eq_padicIntPart (x := x) (z := 0) (k := m) (m := 1)
        (one_lt_pow₀ hp.out.one_lt (by omega)) hx_eq1).1, hx_eq1, PadicInt.coe_zero, add_zero]
    have hzip_x : padicIntPart x = 0 :=
      (eq_padicFract_and_eq_padicIntPart (x := x) (z := 0) (k := m) (m := 1)
        (one_lt_pow₀ hp.out.one_lt (by omega)) hx_eq1).2
    have hfr_y : padicFract y = x := by
      simpa [y, hfr_x] using padicFract_add_coe x 1
    have hzip_y : padicIntPart y = 1 := by
      simpa [y, hzip_x] using padicIntPart_add_coe x 1
    have hval_x : x.valuation = -(m : ℤ) := by
      dsimp [x]; rw [inv_pow, Padic.valuation_inv, Padic.valuation_pow, Padic.valuation_p, mul_one]
    have hval_y : y.valuation = -(m : ℤ) := by
      have hy0 : y ≠ 0 := by
        rintro h0; rw [h0, norm_zero] at hy_norm; linarith [zpow_pos (p_pos_real (p := p)) (m : ℤ)]
      have hy_val_eq := hy_norm
      rw [Padic.norm_eq_zpow_neg_valuation hy0] at hy_val_eq
      have := (zpow_right_injective₀ p_pos_real p_gt_one_real.ne') hy_val_eq
      omega
    have hdiff_R : ‖exampleR1 p y - exampleR1 p x‖ = (p : ℝ)⁻¹ ^ (m + 1) := by
      dsimp [exampleR1]
      simp only [hy_not, hx_not, ↓reduceIte, hfr_x, hfr_y, hzip_x, hzip_y, hval_x, hval_y]
      have hto : (-(-(m : ℤ))).toNat = m := by omega
      rw [hto, PadicInt.coe_zero, PadicInt.coe_one, mul_zero, add_zero, mul_one,
        add_sub_cancel_left, norm_pow, Padic.norm_p]
    have hbd := (hlip y x).1
    rw [hdiff_R, show y - x = 1 by simp [y], norm_one, mul_one] at hbd
    have hlt' : (p : ℝ)⁻¹ ^ (m + 1) < (p : ℝ)⁻¹ ^ k :=
      pow_lt_pow_right_of_lt_one₀ inv_p_pos inv_p_lt_one (by omega)
    linarith
  have hnscal : ¬ IsScaling p (exampleR1 p) := fun hsc ↦ by
    have h := isScaling_padic_iff.mp hsc 0 1 ((p : ℚ_[p])⁻¹ ^ 2) ((p : ℚ_[p])⁻¹ ^ 2 + 1)
      (by simp)
    have h01 : exampleR1 p 0 - exampleR1 p 1 = -(p : ℚ_[p]) ^ 2 := by
      dsimp [exampleR1]; simp only [norm_zero, zero_le_one, norm_one, le_refl, ↓reduceIte,
        mul_zero, zero_sub, mul_one]
    let x : ℚ_[p] := (p : ℚ_[p])⁻¹ ^ 2; let y : ℚ_[p] := x + 1
    have hx_norm : ‖x‖ = (p : ℝ) ^ (2 : ℤ) := by
      dsimp [x]; rw [norm_pow, norm_inv, Padic.norm_p, inv_inv]; norm_cast
    have hx_not : ¬ ‖x‖ ≤ 1 := by
      rw [hx_norm, not_le]; exact one_lt_zpow₀ p_gt_one_real (by decide)
    have hy_norm : ‖y‖ = (p : ℝ) ^ (2 : ℤ) := by
      dsimp [y]; rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [norm_one, hx_norm]; exact (one_lt_zpow₀ p_gt_one_real (by decide)).ne'),
        max_eq_left (by rw [norm_one, hx_norm]; exact (one_lt_zpow₀ p_gt_one_real (by decide)).le),
        hx_norm]
    have hy_not : ¬ ‖y‖ ≤ 1 := by rw [hy_norm, ← hx_norm]; exact hx_not
    have hx_eq1 : x = ((1 : ℕ) : ℚ_[p]) / (p : ℚ_[p]) ^ 2 + ((0 : ℤ_[p]) : ℚ_[p]) := by
      simp [x, inv_pow]
    have hfr_x : padicFract x = x := by
      rw [(eq_padicFract_and_eq_padicIntPart (x := x) (z := 0) (k := 2) (m := 1)
        (one_lt_pow₀ hp.out.one_lt (by decide)) hx_eq1).1, hx_eq1, PadicInt.coe_zero, add_zero]
    have hzip_x : padicIntPart x = 0 :=
      (eq_padicFract_and_eq_padicIntPart (x := x) (z := 0) (k := 2) (m := 1)
        (one_lt_pow₀ hp.out.one_lt (by decide)) hx_eq1).2
    have hval_x : x.valuation = -2 := by
      dsimp [x]; rw [inv_pow, Padic.valuation_inv, Padic.valuation_pow, Padic.valuation_p]; norm_num
    have hval_y : y.valuation = -2 := by
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hy_norm; linarith [zpow_pos (p_pos_real (p := p)) (2 : ℤ)]
      have hy_val_eq := hy_norm
      rw [Padic.norm_eq_zpow_neg_valuation hy0] at hy_val_eq
      have := (zpow_right_injective₀ p_pos_real p_gt_one_real.ne') hy_val_eq
      omega
    have hxy' : exampleR1 p x - exampleR1 p y = -(p : ℚ_[p]) ^ 3 := by
      dsimp [exampleR1]
      simp only [hx_not, hy_not, ↓reduceIte,
        show padicFract y = x from by simpa [y, hfr_x] using padicFract_add_coe x 1,
        show padicIntPart y = 1 from by simpa [y, hzip_x] using padicIntPart_add_coe x 1,
        hfr_x, hzip_x, hval_x, hval_y]
      rw [show (-(-2 : ℤ)).toNat + 1 = 3 by decide, PadicInt.coe_zero, PadicInt.coe_one,
        mul_zero, add_zero, mul_one]
      ring
    rw [h01, hxy', norm_neg, norm_neg, norm_pow, norm_pow, Padic.norm_p] at h
    have hlt23 : (p : ℝ)⁻¹ ^ 3 < (p : ℝ)⁻¹ ^ 2 :=
      pow_lt_pow_right_of_lt_one₀ inv_p_pos inv_p_lt_one (by decide)
    exact hlt23.ne' h
  exact ⟨hcontr, ⟨Function.invFun (exampleR1 p), funext (Function.leftInverse_invFun hinj)⟩,
    hopen, hnbilip, hnscal⟩

private noncomputable def firstPMinusOneIdx {p : ℕ} [Fact p.Prime] {u : ℤ_[p]}
    (h : ∃ j, u.digit j = p - 1) : ℕ :=
  @Nat.find (fun j ↦ u.digit j = p - 1) (fun _ ↦ Classical.propDecidable _) h

private lemma firstPMinusOneIdx_spec {p : ℕ} [Fact p.Prime] {u : ℤ_[p]}
    (h : ∃ j, u.digit j = p - 1) : u.digit (firstPMinusOneIdx h) = p - 1 :=
  @Nat.find_spec (fun j ↦ u.digit j = p - 1) (fun _ ↦ Classical.propDecidable _) h

private lemma firstPMinusOneIdx_min {p : ℕ} [Fact p.Prime] {u : ℤ_[p]}
    (h : ∃ j, u.digit j = p - 1) {j : ℕ} (hj : u.digit j = p - 1) :
    firstPMinusOneIdx h ≤ j :=
  @Nat.find_min' (fun j ↦ u.digit j = p - 1) (fun _ ↦ Classical.propDecidable _) h j hj

private noncomputable def insertPMinusOneDigits (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) (i : ℕ) : ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ j, u.digit j = p - 1 then
    let t := Nat.find h
    if i ≤ t then u.digit i else if i = t + 1 then p - 1 else u.digit (i - 1)
  else u.digit i

private lemma insertPMinusOneDigits_lt {p : ℕ} [hp : Fact p.Prime] (u : ℤ_[p]) (i : ℕ) :
    insertPMinusOneDigits p u i < p := by
  dsimp [insertPMinusOneDigits]
  split_ifs
  · exact u.digit_lt _
  · exact Nat.sub_lt hp.out.pos one_pos
  · exact u.digit_lt _
  · exact u.digit_lt _

/-- Auxiliary digit-insertion map used in $R_2$ on $\mathbb{Z}_p$ and $\mathbb{Q}_p$. -/
private noncomputable def insertPMinusOne (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) : ℤ_[p] :=
  ∑' i : ℕ, (insertPMinusOneDigits p u i : ℤ_[p]) * (p : ℤ_[p]) ^ i

private lemma digit_insertPMinusOne {p : ℕ} [Fact p.Prime] (u : ℤ_[p]) (i : ℕ) :
    (insertPMinusOne p u).digit i = insertPMinusOneDigits p u i :=
  PadicInt.digit_tsum_natCast_mul_pow (insertPMinusOneDigits_lt u) i

private lemma insertPMinusOneDigits_of_le {p : ℕ} [Fact p.Prime] {u : ℤ_[p]}
    (h : ∃ j, u.digit j = p - 1) {i : ℕ} (hi : i ≤ firstPMinusOneIdx h) :
    insertPMinusOneDigits p u i = u.digit i := by
  dsimp [insertPMinusOneDigits, firstPMinusOneIdx] at hi ⊢
  rw [dite_eq_left h, ite_eq_left hi]

private lemma insertPMinusOneDigits_of_eq_succ {p : ℕ} [Fact p.Prime] {u : ℤ_[p]}
    (h : ∃ j, u.digit j = p - 1) {i : ℕ} (hi : i = firstPMinusOneIdx h + 1) :
    insertPMinusOneDigits p u i = p - 1 := by
  dsimp [insertPMinusOneDigits, firstPMinusOneIdx] at hi ⊢
  rw [dite_eq_left h, ite_eq_right (by omega), ite_eq_left hi]

private lemma insertPMinusOneDigits_of_gt {p : ℕ} [Fact p.Prime] {u : ℤ_[p]}
    (h : ∃ j, u.digit j = p - 1) {i : ℕ} (hi : firstPMinusOneIdx h + 1 < i) :
    insertPMinusOneDigits p u i = u.digit (i - 1) := by
  dsimp [insertPMinusOneDigits, firstPMinusOneIdx] at hi ⊢
  rw [dite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma insertPMinusOneDigits_eq_of_not_exists {p : ℕ} [Fact p.Prime] {u : ℤ_[p]}
    (h : ¬ ∃ j, u.digit j = p - 1) (i : ℕ) :
    insertPMinusOneDigits p u i = u.digit i := by
  dsimp [insertPMinusOneDigits]
  exact dite_eq_right h

private lemma insertPMinusOne_zero {p : ℕ} [hp : Fact p.Prime] :
    insertPMinusOne p (0 : ℤ_[p]) = 0 := PadicInt.ext_digit fun i ↦ by
  have hnot : ¬ ∃ j, (0 : ℤ_[p]).digit j = p - 1 := by
    rintro ⟨j, hj⟩; rw [PadicInt.zero_digit] at hj; have := hp.out.one_lt; omega
  rw [digit_insertPMinusOne, insertPMinusOneDigits_eq_of_not_exists hnot, PadicInt.zero_digit]

private lemma insertPMinusOne_biLipschitz {p : ℕ} [hp : Fact p.Prime] (u v : ℤ_[p]) :
    (p : ℝ)⁻¹ * ‖u - v‖ ≤ ‖insertPMinusOne p u - insertPMinusOne p v‖ ∧
      ‖insertPMinusOne p u - insertPMinusOne p v‖ ≤ ‖u - v‖ := by
  classical
  by_cases huv : u = v
  · subst huv; simp
  · obtain ⟨k, hlt, hne⟩ := exists_first_diff_digit huv
    have hnorm_uv : ‖u - v‖ = (p : ℝ) ^ (-(k : ℤ)) := padicInt_norm_sub_eq_pow_first_diff hlt hne
    by_cases hpre : ∃ j < k, u.digit j = p - 1
    · have hex_u : ∃ j, u.digit j = p - 1 := ⟨hpre.choose, hpre.choose_spec.2⟩
      have hex_v : ∃ j, v.digit j = p - 1 :=
        ⟨hpre.choose, (hlt hpre.choose hpre.choose_spec.1).symm.trans hpre.choose_spec.2⟩
      let tu := firstPMinusOneIdx hex_u
      let tv := firstPMinusOneIdx hex_v
      have htu_lt : tu < k :=
        (firstPMinusOneIdx_min hex_u hpre.choose_spec.2).trans_lt hpre.choose_spec.1
      have htv_eq : tv = tu := by
        have htv_le : tv ≤ tu :=
          firstPMinusOneIdx_min hex_v ((hlt tu htu_lt).symm.trans (firstPMinusOneIdx_spec hex_u))
        have htv_lt : tv < k := htv_le.trans_lt htu_lt
        exact le_antisymm htv_le
          (firstPMinusOneIdx_min hex_u ((hlt tv htv_lt).trans (firstPMinusOneIdx_spec hex_v)))
      have hagree : ∀ j < k + 1,
          (insertPMinusOne p u).digit j = (insertPMinusOne p v).digit j := by
        intro j hj
        rw [digit_insertPMinusOne, digit_insertPMinusOne]
        by_cases hjt : j ≤ tu
        · rw [insertPMinusOneDigits_of_le hex_u hjt,
            insertPMinusOneDigits_of_le hex_v (show j ≤ tv by rw [htv_eq]; exact hjt)]
          exact hlt j (hjt.trans_lt htu_lt)
        · by_cases hj1 : j = tu + 1
          · rw [insertPMinusOneDigits_of_eq_succ hex_u hj1,
              insertPMinusOneDigits_of_eq_succ hex_v (show j = tv + 1 by rw [htv_eq]; exact hj1)]
          · rw [insertPMinusOneDigits_of_gt hex_u (by omega),
              insertPMinusOneDigits_of_gt hex_v (by omega)]
            exact hlt (j - 1) (by omega)
      have hdiff : (insertPMinusOne p u).digit (k + 1) ≠ (insertPMinusOne p v).digit (k + 1) := by
        rw [digit_insertPMinusOne, digit_insertPMinusOne,
          insertPMinusOneDigits_of_gt hex_u (by omega),
          insertPMinusOneDigits_of_gt hex_v (by omega), Nat.add_sub_cancel]
        exact hne
      have heq := padicInt_norm_sub_eq_pow_first_diff hagree hdiff
      rw [heq, hnorm_uv, Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ p_pos_real.ne',
        zpow_neg_one, mul_comm _ (p : ℝ)⁻¹]
      exact ⟨le_rfl, mul_le_of_le_one_left (zpow_nonneg p_pos_real.le _) inv_p_lt_one.le⟩
    · have heval : ∀ w : ℤ_[p], (∀ j < k, w.digit j = u.digit j) →
          ∀ j ≤ k, (insertPMinusOne p w).digit j = w.digit j := fun w hw_eq j hj ↦ by
        rw [digit_insertPMinusOne]
        by_cases h : ∃ i, w.digit i = p - 1
        · have hkt : k ≤ firstPMinusOneIdx h := by
            by_contra! hlt_k
            exact hpre ⟨firstPMinusOneIdx h, hlt_k,
              (hw_eq _ hlt_k).symm.trans (firstPMinusOneIdx_spec h)⟩
          exact insertPMinusOneDigits_of_le h (hj.trans hkt)
        · exact insertPMinusOneDigits_eq_of_not_exists h j
      have hagree : ∀ j < k, (insertPMinusOne p u).digit j = (insertPMinusOne p v).digit j :=
        fun j hj ↦ by
          rw [heval u (fun _ _ ↦ rfl) j hj.le, heval v (fun i hi ↦ (hlt i hi).symm) j hj.le]
          exact hlt j hj
      have hdiff : (insertPMinusOne p u).digit k ≠ (insertPMinusOne p v).digit k := by
        rw [heval u (fun _ _ ↦ rfl) k le_rfl, heval v (fun i hi ↦ (hlt i hi).symm) k le_rfl]
        exact hne
      have heq := padicInt_norm_sub_eq_pow_first_diff hagree hdiff
      rw [heq, hnorm_uv]
      exact ⟨mul_le_of_le_one_left (zpow_nonneg p_pos_real.le _) inv_p_lt_one.le, le_rfl⟩

/-- Counterexample $R_2 : \mathbb{Z}_p \to \mathbb{Z}_p$: bi-Lipschitz contraction, neither scaling
nor having an open image. -/
noncomputable def exampleR2Int (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) : ℤ_[p] :=
  (p : ℤ_[p]) * insertPMinusOne p u

/-- Counterexample $R_2 : \mathbb{Q}_p \to \mathbb{Q}_p$: bi-Lipschitz contraction, neither scaling
nor having an open image. -/
noncomputable def exampleR2 (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ_[p] :=
  (p : ℚ_[p]) * padicFract x + (p : ℚ_[p]) * (insertPMinusOne p (padicIntPart x) : ℚ_[p])

private lemma not_mem_range_insertPMinusOne {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    ((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ k ∉ Set.range (insertPMinusOne p) := by
  classical
  rintro ⟨u, hu⟩
  let y : ℤ_[p] := ((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ k
  have hyd : ∀ i : ℕ, y.digit i = if i = k then p - 1 else 0 := fun i ↦ by
    have heq : y = ∑' n : ℕ, ((if n = k then p - 1 else 0 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ n := by
      rw [tsum_eq_single k (fun b hb ↦ by simp [hb])]; simp [y]
    rw [heq]; exact PadicInt.digit_tsum_natCast_mul_pow (fun n ↦ by
      split_ifs
      · exact Nat.sub_lt hp.out.pos one_pos
      · exact hp.out.pos) i
  have hdk : (insertPMinusOne p u).digit k = p - 1 := by rw [hu, hyd k]; simp
  have hdk1 : (insertPMinusOne p u).digit (k + 1) = 0 := by rw [hu, hyd (k + 1)]; simp
  rw [digit_insertPMinusOne] at hdk hdk1
  by_cases hex : ∃ j, u.digit j = p - 1
  · let t := firstPMinusOneIdx hex
    have hp1 : 1 ≤ p - 1 := Nat.le_sub_one_of_lt hp.out.one_lt
    by_cases hkt : k ≤ t
    · rw [insertPMinusOneDigits_of_le hex hkt] at hdk
      have htk : t = k := le_antisymm (firstPMinusOneIdx_min hex hdk) hkt
      rw [insertPMinusOneDigits_of_eq_succ hex (by omega)] at hdk1
      omega
    · have hdig_t : u.digit t = p - 1 := firstPMinusOneIdx_spec hex
      by_cases hkt1 : k = t + 1
      · have hdig_eq : y.digit t = (insertPMinusOne p u).digit t := by rw [hu]
        rw [hyd t, ite_eq_right (by omega), digit_insertPMinusOne,
          insertPMinusOneDigits_of_le hex le_rfl, hdig_t] at hdig_eq
        omega
      · have hdig_eq : y.digit (t + 1) = (insertPMinusOne p u).digit (t + 1) := by rw [hu]
        rw [hyd (t + 1), ite_eq_right (by omega), digit_insertPMinusOne,
          insertPMinusOneDigits_of_eq_succ hex rfl] at hdig_eq
        omega
  · rw [insertPMinusOneDigits_eq_of_not_exists hex] at hdk
    exact hex ⟨k, hdk⟩

/-- $R_2$ on $\mathbb{Z}_p$ is a left-invertible $(p^{-2}, p^{-1})$-bi-Lipschitz contraction that is
neither $p$-scaling nor open-range. -/
theorem exampleR2Int_properties {p : ℕ} [hp : Fact p.Prime] :
    IsBiLipschitzContraction ((p : ℝ)⁻¹ ^ 2) (p : ℝ)⁻¹ (exampleR2Int p) ∧
      (∃ L : ℤ_[p] → ℤ_[p], L ∘ exampleR2Int p = id) ∧
      ¬ IsOpen (Set.range (exampleR2Int p)) ∧ ¬ IsScaling p (exampleR2Int p) := by
  classical
  have hbilip : IsBiLipschitzContraction ((p : ℝ)⁻¹ ^ 2) (p : ℝ)⁻¹ (exampleR2Int p) := by
    refine isBiLipschitzContraction_iff.mpr ⟨pow_pos inv_p_pos 2,
      by rw [sq]; exact mul_le_of_le_one_right inv_p_pos.le inv_p_lt_one.le, inv_p_lt_one,
      fun u v ↦ ?_⟩
    rw [show exampleR2Int p u - exampleR2Int p v =
        (p : ℤ_[p]) * (insertPMinusOne p u - insertPMinusOne p v)
        by dsimp [exampleR2Int]; ring, norm_mul, PadicInt.norm_p]
    obtain ⟨h1, h2⟩ := insertPMinusOne_biLipschitz u v
    exact ⟨by rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 inv_p_pos.le,
      mul_le_mul_of_nonneg_left h2 inv_p_pos.le⟩
  have hnopen : ¬ IsOpen (Set.range (exampleR2Int p)) := fun hopen ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0
      ⟨0, by simp [exampleR2Int, insertPMinusOne_zero]⟩
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hr
    let y : ℤ_[p] := (p : ℤ_[p]) * (((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ k)
    have hy_ball : y ∈ Metric.ball (0 : ℤ_[p]) r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_mul, PadicInt.norm_p, norm_mul, norm_pow,
        PadicInt.norm_p, PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.out.one_lt)
            (Nat.sub_lt hp.out.pos one_pos))), one_mul]
      exact (mul_le_of_le_one_left (pow_nonneg inv_p_pos.le k) inv_p_lt_one.le).trans_lt
        (by simpa [zpow_neg, zpow_natCast] using hk)
    obtain ⟨u, hu⟩ := hball hy_ball
    exact not_mem_range_insertPMinusOne k
      ⟨u, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) hu⟩
  have hnscal : ¬ IsScaling p (exampleR2Int p) := fun hsc ↦ by
    have hnorm1 : ‖(0 : ℤ_[p]) - (p : ℤ_[p])‖ =
        ‖((p - 1 : ℕ) : ℤ_[p]) - (((p - 1 : ℕ) : ℤ_[p]) + (p : ℤ_[p]))‖ := by
      simp [norm_neg, PadicInt.norm_p]
    have h := isScaling_padicInt_iff.mp hsc 0 (p : ℤ_[p]) ((p - 1 : ℕ) : ℤ_[p])
      (((p - 1 : ℕ) : ℤ_[p]) + (p : ℤ_[p])) hnorm1
    have hp_dig : ∀ j : ℕ, (p : ℤ_[p]).digit j = if j = 1 then 1 else 0 := fun j ↦ by
      have heq : (p : ℤ_[p]) =
          ∑' n : ℕ, ((if n = 1 then 1 else 0 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ n := by
        rw [tsum_eq_single 1 (fun b hb ↦ by simp [hb])]; simp
      rw [heq]; exact PadicInt.digit_tsum_natCast_mul_pow (fun n ↦ by
        split_ifs
        · exact hp.out.one_lt
        · exact hp.out.pos) j
    have h0_ins : ∀ j : ℕ, (insertPMinusOne p (0 : ℤ_[p])).digit j = 0 := fun j ↦ by
      rw [insertPMinusOne_zero, PadicInt.zero_digit]
    have hp_ins0 : (insertPMinusOne p (p : ℤ_[p])).digit 0 = 0 := by
      rw [digit_insertPMinusOne]
      by_cases hex : ∃ j, (p : ℤ_[p]).digit j = p - 1
      · rw [insertPMinusOneDigits_of_le hex (Nat.zero_le _), hp_dig 0, ite_eq_right zero_ne_one]
      · rw [insertPMinusOneDigits_eq_of_not_exists hex, hp_dig 0, ite_eq_right zero_ne_one]
    have hp_ins1 : (insertPMinusOne p (p : ℤ_[p])).digit 1 = 1 := by
      rw [digit_insertPMinusOne]
      by_cases hex : ∃ j, (p : ℤ_[p]).digit j = p - 1
      · have hne0 : (p : ℤ_[p]).digit 0 ≠ p - 1 := by
          rw [hp_dig 0, ite_eq_right zero_ne_one]; have := hp.out.one_lt; omega
        have ht1 : 1 ≤ firstPMinusOneIdx hex := by
          by_contra! hlt
          have h0f : firstPMinusOneIdx hex = 0 := by omega
          exact hne0 (h0f ▸ firstPMinusOneIdx_spec hex)
        rw [insertPMinusOneDigits_of_le hex ht1, hp_dig 1, ite_eq_left rfl]
      · rw [insertPMinusOneDigits_eq_of_not_exists hex, hp_dig 1, ite_eq_left rfl]
    have heq1 : ‖insertPMinusOne p (0 : ℤ_[p]) - insertPMinusOne p (p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
      have hd := padicInt_norm_sub_eq_pow_first_diff
        (x := insertPMinusOne p 0) (y := insertPMinusOne p (p : ℤ_[p])) (k := 1)
        (fun j hj ↦ by obtain rfl : j = 0 := (by omega); rw [h0_ins, hp_ins0])
        (by rw [h0_ins, hp_ins1]; exact zero_ne_one)
      simpa [zpow_neg_one] using hd
    let u₁ : ℤ_[p] := ((p - 1 : ℕ) : ℤ_[p])
    let u₂ : ℤ_[p] := u₁ + (p : ℤ_[p])
    have hu₁_dig0 : u₁.digit 0 = p - 1 := by
      rw [PadicInt.digit_zero, PadicInt.appr_natCast, pow_one,
        Nat.mod_eq_of_lt (Nat.sub_lt hp.out.pos one_pos)]
    have hu₂_dig0 : u₂.digit 0 = p - 1 := by
      rw [PadicInt.digit_zero, ← PadicInt.val_toZModPow_eq_appr,
        show u₂.toZModPow 1 = u₁.toZModPow 1 from
          (PadicInt.toZModPow_eq_iff_dvd_sub 1).mpr ⟨-1, by simp [u₂]⟩,
        PadicInt.val_toZModPow_eq_appr, ← PadicInt.digit_zero, hu₁_dig0]
    have hu₂_dig1 : u₂.digit 1 = 1 := by
      have heq : u₂ =
          ((p - 1 : ℕ) : ℤ_[p]) + ((1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * 0 := by
        simp [u₂, u₁]
      rw [heq]; exact (decomp_two_digits_props (Nat.sub_lt hp.out.pos one_pos) hp.out.one_lt 0).2.1
    have hu₁_dig1 : u₁.digit 1 = 0 := by
      have heq : u₁ =
          ((p - 1 : ℕ) : ℤ_[p]) + ((0 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * 0 := by
        simp [u₁]
      rw [heq]; exact (decomp_two_digits_props (Nat.sub_lt hp.out.pos one_pos) hp.out.pos 0).2.1
    have heq2 : ‖insertPMinusOne p u₁ - insertPMinusOne p u₂‖ = (p : ℝ)⁻¹ ^ 2 := by
      have hex1 : ∃ j, u₁.digit j = p - 1 := ⟨0, hu₁_dig0⟩
      have hex2 : ∃ j, u₂.digit j = p - 1 := ⟨0, hu₂_dig0⟩
      have ht1 : firstPMinusOneIdx hex1 = 0 := Nat.le_zero.mp (firstPMinusOneIdx_min hex1 hu₁_dig0)
      have ht2 : firstPMinusOneIdx hex2 = 0 := Nat.le_zero.mp (firstPMinusOneIdx_min hex2 hu₂_dig0)
      have h0 : (insertPMinusOne p u₁).digit 0 = (insertPMinusOne p u₂).digit 0 := by
        rw [digit_insertPMinusOne, digit_insertPMinusOne,
          insertPMinusOneDigits_of_le hex1 (Nat.zero_le _),
          insertPMinusOneDigits_of_le hex2 (Nat.zero_le _), hu₁_dig0, hu₂_dig0]
      have h1 : (insertPMinusOne p u₁).digit 1 = (insertPMinusOne p u₂).digit 1 := by
        rw [digit_insertPMinusOne, digit_insertPMinusOne,
          insertPMinusOneDigits_of_eq_succ hex1 (by omega),
          insertPMinusOneDigits_of_eq_succ hex2 (by omega)]
      have h2 : (insertPMinusOne p u₁).digit 2 ≠ (insertPMinusOne p u₂).digit 2 := by
        rw [digit_insertPMinusOne, digit_insertPMinusOne,
          insertPMinusOneDigits_of_gt hex1 (by omega),
          insertPMinusOneDigits_of_gt hex2 (by omega), hu₁_dig1, hu₂_dig1]
        exact zero_ne_one
      have hd := padicInt_norm_sub_eq_pow_first_diff
        (x := insertPMinusOne p u₁) (y := insertPMinusOne p u₂) (k := 2)
        (fun j hj ↦ match j with
          | 0 => h0
          | 1 => h1
          | j + 2 => False.elim (by omega)) h2
      simpa [zpow_neg, zpow_natCast] using hd
    rw [show exampleR2Int p 0 - exampleR2Int p p =
          (p : ℤ_[p]) * (insertPMinusOne p 0 - insertPMinusOne p p)
        by dsimp [exampleR2Int]; ring,
      show exampleR2Int p u₁ - exampleR2Int p u₂ =
          (p : ℤ_[p]) * (insertPMinusOne p u₁ - insertPMinusOne p u₂)
        by dsimp [exampleR2Int]; ring,
      norm_mul, norm_mul, PadicInt.norm_p, heq1, heq2] at h
    have hlt : (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ 2 < (p : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
      mul_lt_mul_of_pos_left
        (by rw [sq]; exact mul_lt_of_lt_one_left inv_p_pos inv_p_lt_one) inv_p_pos
    exact hlt.ne' h
  exact ⟨hbilip,
    ⟨Function.invFun (exampleR2Int p), funext (Function.leftInverse_invFun hbilip.injective)⟩,
    hnopen, hnscal⟩

/-- $R_2$ on $\mathbb{Q}_p$ is a left-invertible $(p^{-2}, p^{-1})$-bi-Lipschitz contraction that is
neither $p$-scaling nor open-range. -/
theorem exampleR2_properties {p : ℕ} [hp : Fact p.Prime] :
    IsBiLipschitzContraction ((p : ℝ)⁻¹ ^ 2) (p : ℝ)⁻¹ (exampleR2 p) ∧
      (∃ L : ℚ_[p] → ℚ_[p], L ∘ exampleR2 p = id) ∧
      ¬ IsOpen (Set.range (exampleR2 p)) ∧ ¬ IsScaling p (exampleR2 p) := by
  have hbilip : IsBiLipschitzContraction ((p : ℝ)⁻¹ ^ 2) (p : ℝ)⁻¹ (exampleR2 p) := by
    refine isBiLipschitzContraction_iff.mpr ⟨pow_pos inv_p_pos 2,
      by rw [sq]; exact mul_le_of_le_one_right inv_p_pos.le inv_p_lt_one.le, inv_p_lt_one,
      fun x y ↦ ?_⟩
    by_cases hfr : padicFract x = padicFract y
    · have hdiff : exampleR2 p x - exampleR2 p y =
          (p : ℚ_[p]) * ((insertPMinusOne p (padicIntPart x) -
            insertPMinusOne p (padicIntPart y) : ℤ_[p]) : ℚ_[p]) := by
        dsimp [exampleR2]; rw [hfr]; ring
      rw [hdiff, norm_mul, Padic.norm_p, PadicInt.norm_coe, norm_sub_eq_norm_padicIntPart_sub hfr]
      obtain ⟨h1, h2⟩ := insertPMinusOne_biLipschitz (padicIntPart x) (padicIntPart y)
      exact ⟨by rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 inv_p_pos.le,
        mul_le_mul_of_nonneg_left h2 inv_p_pos.le⟩
    · dsimp [exampleR2]
      rw [mul_p_add_of_biLipschitz_fract (fun _ _ ↦ PadicInt.norm_le_one _) hfr]
      exact ⟨mul_le_mul_of_nonneg_right
        (by rw [sq]; exact mul_le_of_le_one_right inv_p_pos.le inv_p_lt_one.le) (norm_nonneg _),
        le_rfl⟩
  have hnopen : ¬ IsOpen (Set.range (exampleR2 p)) := fun hopen ↦ by
    have hzero_mem : (0 : ℚ_[p]) ∈ Set.range (exampleR2 p) := ⟨0, by
      dsimp [exampleR2]
      rw [show (0 : ℚ_[p]) = ((0 : ℤ_[p]) : ℚ_[p]) from rfl, padicFract_coe, padicIntPart_coe,
        insertPMinusOne_zero, PadicInt.coe_zero, mul_zero, add_zero]⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero_mem
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hr
    let yInt : ℤ_[p] := ((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ k
    let y : ℚ_[p] := (p : ℚ_[p]) * (yInt : ℚ_[p])
    have hy_ball : y ∈ Metric.ball (0 : ℚ_[p]) r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_mul, Padic.norm_p, PadicInt.norm_coe,
        norm_mul, norm_pow, PadicInt.norm_p, PadicInt.norm_natCast_eq_one_iff.mpr
          (hp.out.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.out.one_lt)
              (Nat.sub_lt hp.out.pos one_pos))), one_mul]
      exact (mul_le_of_le_one_left (pow_nonneg inv_p_pos.le k) inv_p_lt_one.le).trans_lt
        (by simpa [zpow_neg, zpow_natCast] using hk)
    obtain ⟨x, hx⟩ := hball hy_ball
    have hx_fr : padicFract x = 0 := by
      by_contra hne
      have hy_lt1 : ‖y‖ < 1 := by
        rw [norm_mul, Padic.norm_p, PadicInt.norm_coe]
        exact (mul_le_of_le_one_right inv_p_pos.le (PadicInt.norm_le_one _)).trans_lt inv_p_lt_one
      have hfr0 : padicFract x ≠ padicFract 0 := by rwa [padicFract_zero_eq]
      have heq_norm : ‖exampleR2 p x‖ = (p : ℝ)⁻¹ * ‖x‖ := by
        have h := mul_p_add_of_biLipschitz_fract (u := x) (v := 0) (g := insertPMinusOne p)
          (fun _ _ ↦ PadicInt.norm_le_one _) hfr0
        have h0eq : (p : ℚ_[p]) * padicFract (0 : ℚ_[p]) +
            (p : ℚ_[p]) * (insertPMinusOne p (padicIntPart (0 : ℚ_[p])) : ℚ_[p]) = 0 := by
          rw [show (0 : ℚ_[p]) = ((0 : ℤ_[p]) : ℚ_[p]) from rfl, padicFract_coe,
            padicIntPart_coe, insertPMinusOne_zero, PadicInt.coe_zero, mul_zero, add_zero]
        rw [h0eq, sub_zero, sub_zero] at h
        exact h
      have hge_x : (p : ℝ) ≤ ‖x‖ := by
        have h := norm_padicFract_sub_ge_p hfr0
        rwa [← norm_sub_eq_norm_padicFract_sub hfr0, sub_zero] at h
      have hge_R : 1 ≤ ‖exampleR2 p x‖ := by
        rw [heq_norm]
        calc (1 : ℝ) = (p : ℝ)⁻¹ * p := (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)).symm
          _ ≤ (p : ℝ)⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hge_x inv_p_pos.le
      rw [hx] at hge_R
      exact (hy_lt1.trans_le hge_R).false
    dsimp [exampleR2] at hx; rw [hx_fr, mul_zero, zero_add] at hx
    have hzip : insertPMinusOne p (padicIntPart x) = yInt :=
      PadicInt.ext (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) hx)
    exact not_mem_range_insertPMinusOne k ⟨padicIntPart x, hzip⟩
  have hnscal : ¬ IsScaling p (exampleR2 p) := fun hsc ↦ by
    have hcoe : ∀ u : ℤ_[p], exampleR2 p (u : ℚ_[p]) = (exampleR2Int p u : ℚ_[p]) := fun u ↦ by
      dsimp [exampleR2, exampleR2Int]
      rw [padicFract_coe, padicIntPart_coe, mul_zero, zero_add]
    exact (exampleR2Int_properties (p := p)).2.2.2 (isScaling_padicInt_iff.mpr
        fun u₁ u₂ v₁ v₂ huv ↦ by
      have h1 : ‖(u₁ : ℚ_[p]) - (u₂ : ℚ_[p])‖ = ‖(v₁ : ℚ_[p]) - (v₂ : ℚ_[p])‖ := by
        rw [← PadicInt.coe_sub u₁ u₂, ← PadicInt.coe_sub v₁ v₂, PadicInt.norm_coe,
          PadicInt.norm_coe]
        exact huv
      have h2 := isScaling_padic_iff.mp hsc (u₁ : ℚ_[p]) (u₂ : ℚ_[p]) (v₁ : ℚ_[p]) (v₂ : ℚ_[p]) h1
      rw [hcoe u₁, hcoe u₂, hcoe v₁, hcoe v₂, ← PadicInt.coe_sub (exampleR2Int p u₁),
        ← PadicInt.coe_sub (exampleR2Int p v₁), PadicInt.norm_coe, PadicInt.norm_coe] at h2
      exact h2)
  exact ⟨hbilip,
    ⟨Function.invFun (exampleR2 p), funext (Function.leftInverse_invFun hbilip.injective)⟩,
    hnopen, hnscal⟩

end CounterexamplesR1R2

end Dynamics.PadicNonInvertible
