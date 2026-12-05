module
/- Source paper attribution (adapted work):
   Adapted from Filip Gawron, Maciej Ulas (https://arxiv.org/abs/2401.17386v1); copyright (c) 2024
   the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2401_17386/README.md. -/
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Basic.Real.Sign
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2401_17386.Identities
import PaperLib.Algebra.LinearRecurrence.Basic
import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
/-!
# Non-Periodicity of Signs for Rational Generating Functions and Alternating Composition Moments
This module establishes the eventual non-periodicity of the sign sequence of Taylor coefficients
of rational generating functions with a dominant non-real pole whose argument is not a rational
multiple of $\pi$, and applies this criterion to the characteristic ratio series for
$A = \{1, 2, 3\}$ and the alternating weighted composition moment sums $S_{A, 0}(n)$ for
$A = \{2, 3\}$ and $A = \{1, 4\}$.
## Main declarations
- `Combinatorics.IsEventuallyPeriodic`, `Combinatorics.isEventuallyPeriodic_def`,
  `Combinatorics.isEventuallyPeriodic_iff`, `Combinatorics.IsEventuallyPeriodic.comp_left`,
  `Combinatorics.IsEventuallyPeriodic.exists_mul_eq`: eventual periodicity and arithmetic
  subsequences.
- `Combinatorics.exists_ge_abs_mul_add_sub_lt_of_irrational`,
  `Combinatorics.exists_ge_two_mul_re_gt_one_and_lt_neg_one`: tail-density Kronecker lemma on
  $\mathbb{R}/\mathbb{Z}$ and unit-circle real-part oscillation.
- `Combinatorics.not_isEventuallyPeriodic_sign_mul_inv_poly`,
  `Combinatorics.not_isEventuallyPeriodic_sign_inv_poly`,
  `Combinatorics.not_isEventuallyPeriodic_sign_coeff_inv_poly`: non-periodicity of coefficient
  signs for $r(x)/p(x)$ and $1/p(x)$ with a dominant non-real pole of irrational angle.
- `Combinatorics.not_isEventuallyPeriodic_sign_charRatio_one_two_three`: Remark 2.5 for
  $A = \{1, 2, 3\}$.
- `Combinatorics.not_pow_eq_one_of_add_inv_isRoot_of_all_real`,
  `Combinatorics.not_isEventuallyPeriodic_sign_altMomentSum_two_three`,
  `Combinatorics.not_isEventuallyPeriodic_intSign_altMomentSum_two_three`,
  `Combinatorics.not_isEventuallyPeriodic_sign_altMomentSum_one_four`,
  `Combinatorics.not_isEventuallyPeriodic_intSign_altMomentSum_one_four`: Galois conjugate
  criterion and Corollary 3.10 for $A = \{2, 3\}$ and $A = \{1, 4\}$.
- `Combinatorics.cyclotomic_five_root_counterexample_for_deg_le_twelve`: witness showing
  $[\mathbb{Q}(\zeta) : \mathbb{Q}] \le 12$ and $\zeta^{12} \ne 1$ do not exclude $\zeta^5 = 1$.

## Source correspondence

Source: `main.tex` (`arXiv:2401.17386`), Sections `\label{sec2}`
and `\label{sec3}`: Remark 2.5 (`main.tex:296`), Theorem `\label{negthm}` (`main.tex:423-466`),
and Corollary 3.10 (`main.tex:467-472`).
-/

@[expose] public section

open scoped Polynomial PowerSeries ComplexConjugate IntermediateField

namespace Papers.arxiv_2401_17386.Combinatorics

/-! ### Eventual periodicity predicate -/

section EventualPeriodicity

/-- A sequence `s : ℕ → α` is eventually periodic if there exist a threshold `N : ℕ` and a
positive period `d : ℕ` such that `s (n + d) = s n` for all `n ≥ N`. -/
def IsEventuallyPeriodic {α : Type*} (s : ℕ → α) : Prop :=
  ∃ N d : ℕ, 0 < d ∧ ∀ n, N ≤ n → s (n + d) = s n

/-- Definitional unfolding of `Combinatorics.IsEventuallyPeriodic`. -/
theorem isEventuallyPeriodic_def {α : Type*} (s : ℕ → α) :
    IsEventuallyPeriodic s = (∃ N d : ℕ, 0 < d ∧ ∀ n, N ≤ n → s (n + d) = s n) := rfl

/-- Characterization of `Combinatorics.IsEventuallyPeriodic`. -/
@[simp, grind =]
theorem isEventuallyPeriodic_iff {α : Type*} (s : ℕ → α) :
    IsEventuallyPeriodic s ↔ ∃ N d : ℕ, 0 < d ∧ ∀ n, N ≤ n → s (n + d) = s n := Iff.rfl

/-- Post-composition preserves eventual periodicity. -/
theorem IsEventuallyPeriodic.comp_left {α β : Type*} {s : ℕ → α} (hs : IsEventuallyPeriodic s)
    (f : α → β) : IsEventuallyPeriodic (f ∘ s) := by
  rcases hs with ⟨N, d, hd, hs⟩; exact ⟨N, d, hd, fun n hn ↦ congrArg f (hs n hn)⟩

/-- If `s : ℕ → α` is eventually periodic, then there exist `N : ℕ` and `0 < d` such that `s` is
constant along multiples `k * d` for all `k ≥ N`. -/
theorem IsEventuallyPeriodic.exists_mul_eq {α : Type*} {s : ℕ → α}
    (hs : IsEventuallyPeriodic s) :
    ∃ N d : ℕ, 0 < d ∧ ∀ k, N ≤ k → s (k * d) = s (N * d) := by
  rcases hs with ⟨N, d, hd, hs⟩; refine ⟨N, d, hd, fun k hk ↦ ?_⟩
  suffices hstep : ∀ m : ℕ, s (N * d + m * d) = s (N * d) by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [add_mul]; exact hstep m
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    rw [add_mul, one_mul, ← add_assoc, hs (N * d + m * d)
      (by have := Nat.le_mul_of_pos_right N hd; omega), ih]

end EventualPeriodicity

/-! ### Kronecker tail-density lemma and unit-circle real-part oscillation -/

section KroneckerOscillation

private lemma exists_pos_nat_abs_mul_sub_int_lt_of_irrational {α : ℝ} (hα : Irrational α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (p : ℤ), 1 ≤ q ∧ |(q : ℝ) * α - (p : ℝ)| < ε ∧ (q : ℝ) * α - (p : ℝ) ≠ 0 := by
  let M : ℕ := Nat.floor (1 / ε) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hinv_lt : 1 / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hM_pos]
    have hM_gt : 1 / ε < (M : ℝ) := by dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _
    calc (1 : ℝ) = (1 / ε) * ε := (div_mul_cancel₀ 1 hε.ne').symm
      _ < (M : ℝ) * ε := mul_lt_mul_of_pos_right hM_gt hε
      _ = ε * (M : ℝ) := mul_comm _ _
  let f : Fin (M + 1) → Fin M := fun i ↦ ⟨Nat.floor (Int.fract ((i : ℝ) * α) * M),
    Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hM_pos.le) |>.mpr
      (by simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one ((i : ℝ) * α)) hM_pos)⟩
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hij.symm hf.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_iff.mpr hij.symm))
  let q : ℕ := (j : ℕ) - (i : ℕ); let p : ℤ := ⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋
  have hfl : Nat.floor (Int.fract ((i : ℝ) * α) * M) =
      Nat.floor (Int.fract ((j : ℝ) * α) * M) := congrArg Fin.val hf
  let b : ℕ := Nat.floor (Int.fract ((i : ℝ) * α) * M)
  have hdiff_mul : |Int.fract ((j : ℝ) * α) * M - Int.fract ((i : ℝ) * α) * M| < 1 := by
    have hi_lo := Nat.floor_le (mul_nonneg (Int.fract_nonneg ((i : ℝ) * α)) hM_pos.le)
    have hi_hi := Nat.lt_floor_add_one (Int.fract ((i : ℝ) * α) * M)
    have hj_lo := hfl ▸ Nat.floor_le (mul_nonneg (Int.fract_nonneg ((j : ℝ) * α)) hM_pos.le)
    have hj_hi := hfl ▸ Nat.lt_floor_add_one (Int.fract ((j : ℝ) * α) * M)
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hfract_diff : Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α) = (q : ℝ) * α - (p : ℝ) := by
    rw [show (q : ℝ) = (j : ℝ) - (i : ℝ) from by rw [Nat.cast_sub hlt.le]]
    simp only [Int.fract, p, Int.cast_sub]; ring
  rw [← sub_mul, hfract_diff, abs_mul, abs_of_pos hM_pos] at hdiff_mul
  refine ⟨q, p, Nat.sub_pos_of_lt hlt, ((lt_div_iff₀ hM_pos).mpr hdiff_mul).trans hinv_lt, ?_⟩
  intro h0; exact (irrational_iff_ne_rational α).mp hα p q (by omega)
    (by push_cast; exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (by omega)) (by linarith))

private lemma exists_nat_floor_fract_mul_sub_lt {δ ε y : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ∃ r : ℕ, |Int.fract y - (r : ℝ) * δ| < ε := by
  let r : ℕ := Nat.floor (Int.fract y / δ)
  have hr_lo := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (Int.fract_nonneg y) hδ.le))
  have hr_hi : Int.fract y < (r : ℝ) * δ + δ := by
    linarith [(div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (Int.fract y / δ))]
  exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- **Tail-density Kronecker lemma on `ℝ / ℤ`**: for an irrational `α : ℝ`, arbitrary shift
`β : ℝ`, target `t : ℝ`, lower index bound `K : ℕ`, and tolerance `ε > 0`, there exist `m ≥ K`
and `k : ℤ` such that `|(m : ℝ) * α + β - (t + k)| < ε`. -/
theorem exists_ge_abs_mul_add_sub_lt_of_irrational {α : ℝ} (hα : Irrational α)
    (β t : ℝ) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (k : ℤ), K ≤ m ∧ |(m : ℝ) * α + β - (t + k)| < ε := by
  obtain ⟨q, p, _, hδ_lt, hδ_ne⟩ := exists_pos_nat_abs_mul_sub_int_lt_of_irrational hα hε
  set δ : ℝ := (q : ℝ) * α - (p : ℝ)
  rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
  · set y : ℝ := (K : ℝ) * α + β - t
    obtain ⟨r, hr⟩ := exists_nat_floor_fract_mul_sub_lt (y := y)
      (neg_pos.mpr hδ_neg) (by rw [abs_of_neg hδ_neg] at hδ_lt; exact hδ_lt)
    refine ⟨K + r * q, ⌊y⌋ + (r : ℤ) * p, Nat.le_add_right K (r * q), ?_⟩
    have hy := (Int.fract_add_floor y).symm
    rwa [show ((K + r * q : ℕ) : ℝ) * α + β - (t + ((⌊y⌋ + (r : ℤ) * p : ℤ) : ℝ)) =
      Int.fract y - (r : ℝ) * (-δ) by push_cast; dsimp only [δ, y] at hy ⊢; linarith]
  · set y : ℝ := t - ((K : ℝ) * α + β)
    obtain ⟨r, hr⟩ := exists_nat_floor_fract_mul_sub_lt (y := y) hδ_pos
      (by rw [abs_of_pos hδ_pos] at hδ_lt; exact hδ_lt)
    refine ⟨K + r * q, (r : ℤ) * p - ⌊y⌋, Nat.le_add_right K (r * q), ?_⟩
    have hy := (Int.fract_add_floor y).symm
    rwa [show ((K + r * q : ℕ) : ℝ) * α + β - (t + (((r : ℤ) * p - ⌊y⌋ : ℤ) : ℝ)) =
      -(Int.fract y - (r : ℝ) * δ) by push_cast; dsimp only [δ, y] at hy ⊢; linarith, abs_neg]

private lemma arg_ne_rat_mul_pi_of_not_pow_eq_one {z : ℂ} (hz0 : z ≠ 0)
    (hnot : ∀ N : ℕ, 1 ≤ N → (z / (‖z‖ : ℂ)) ^ N ≠ 1) :
    ∀ q : ℚ, z.arg ≠ (q : ℝ) * Real.pi := by
  intro q hq; let ζ : ℂ := z / (‖z‖ : ℂ)
  have hnorm0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
  have hζ_exp : ζ = Complex.exp ((z.arg : ℂ) * Complex.I) := by
    dsimp only [ζ]; rw [div_eq_iff hnorm0, mul_comm, Complex.norm_mul_exp_arg_mul_I z]
  have hpow : ζ ^ (2 * q.den) = 1 := by
    rw [hζ_exp, ← Complex.exp_nat_mul]
    have hq_mul : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
    have hreal : ((2 * q.den : ℕ) : ℝ) * ((q : ℝ) * Real.pi) = (q.num : ℝ) * (2 * Real.pi) := by
      push_cast; calc 2 * (q.den : ℝ) * ((q : ℝ) * Real.pi)
          = 2 * ((q : ℝ) * (q.den : ℝ)) * Real.pi := by ring
        _ = (q.num : ℝ) * (2 * Real.pi) := by rw [hq_mul]; ring
    rw [show ((2 * q.den : ℕ) : ℂ) * ((z.arg : ℂ) * Complex.I) =
      ((q.num : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      rw [hq]; simpa [mul_assoc] using congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hreal]
    exact Complex.exp_int_mul_two_pi_mul_I q.num
  exact hnot (2 * q.den) (by have := q.den_pos; omega) hpow

/-- For unit complex numbers `c₀` and `ζ` such that `ζ.arg` is not a rational multiple of `π`,
and any positive step `d : ℕ` and threshold `K : ℕ`, there exist `m₁ ≥ K` with
`1 < 2 * (c₀ * ζ ^ (m₁ * d)).re` and `m₂ ≥ K` with `2 * (c₀ * ζ ^ (m₂ * d)).re < -1`. -/
theorem exists_ge_two_mul_re_gt_one_and_lt_neg_one {c₀ ζ : ℂ} (hc₀ : ‖c₀‖ = 1) (hζ : ‖ζ‖ = 1)
    (hζ_arg : ∀ q : ℚ, ζ.arg ≠ (q : ℝ) * Real.pi) {d : ℕ} (hd : 0 < d) (K : ℕ) :
    (∃ m₁ : ℕ, K ≤ m₁ ∧ 1 < 2 * (c₀ * ζ ^ (m₁ * d)).re) ∧
      (∃ m₂ : ℕ, K ≤ m₂ ∧ 2 * (c₀ * ζ ^ (m₂ * d)).re < -1) := by
  let α₀ : ℝ := ζ.arg / (2 * Real.pi); let α : ℝ := (d : ℝ) * α₀
  let β : ℝ := c₀.arg / (2 * Real.pi)
  have hpi2 : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hα₀ : Irrational α₀ := by
    rintro ⟨q, hq⟩; apply hζ_arg (2 * q)
    have h' : ζ.arg = (q : ℝ) * (2 * Real.pi) := (div_eq_iff hpi2).mp hq.symm; push_cast; linarith
  have hα : Irrational α := by
    rintro ⟨q, hq⟩; apply hα₀; refine ⟨q / d, ?_⟩
    push_cast; rw [div_eq_iff (Nat.cast_ne_zero.mpr hd.ne'), mul_comm, hq]
  have hre (m : ℕ) : (c₀ * ζ ^ (m * d)).re = Real.cos (2 * Real.pi * ((m : ℝ) * α + β)) := by
    rw [show c₀ = Complex.exp ((c₀.arg : ℂ) * Complex.I) by
        simpa [hc₀] using (Complex.norm_mul_exp_arg_mul_I c₀).symm,
      show ζ = Complex.exp ((ζ.arg : ℂ) * Complex.I) by
        simpa [hζ] using (Complex.norm_mul_exp_arg_mul_I ζ).symm,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hreal : c₀.arg + (m * d : ℕ) * ζ.arg = 2 * Real.pi * ((m : ℝ) * α + β) := by
      dsimp only [α, α₀, β]; push_cast; field_simp [hpi2]; ring
    rw [show (c₀.arg : ℂ) * Complex.I + ↑(m * d) * ((ζ.arg : ℂ) * Complex.I) =
      ((2 * Real.pi * ((m : ℝ) * α + β) : ℝ) : ℂ) * Complex.I by
      simpa [add_mul, mul_assoc] using congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hreal,
      Complex.exp_ofReal_mul_I_re]
  have hpi_bound : 2 * Real.pi * (1 / 25 : ℝ) < 1 / 3 := by linarith [Real.pi_lt_four]
  refine ⟨?_, ?_⟩
  · obtain ⟨m₁, k₁, hm₁_ge, hm₁_lt⟩ :=
      exists_ge_abs_mul_add_sub_lt_of_irrational hα β 0 K (by norm_num : (0 : ℝ) < 1 / 25)
    have hdiff₁ : |2 * Real.pi * ((m₁ : ℝ) * α + β) - (k₁ : ℝ) * (2 * Real.pi)| < 1 / 3 := by
      rw [show 2 * Real.pi * ((m₁ : ℝ) * α + β) - (k₁ : ℝ) * (2 * Real.pi) =
        2 * Real.pi * ((m₁ : ℝ) * α + β - (0 + k₁)) by ring, abs_mul, abs_of_pos Real.two_pi_pos]
      exact (mul_lt_mul_of_pos_left hm₁_lt Real.two_pi_pos).trans hpi_bound
    have hcos := Real.abs_cos_sub_cos_le (2 * Real.pi * ((m₁ : ℝ) * α + β))
      ((k₁ : ℝ) * (2 * Real.pi))
    rw [Real.cos_int_mul_two_pi] at hcos
    refine ⟨m₁, hm₁_ge, ?_⟩; rw [hre m₁]; linarith [(abs_lt.mp (hcos.trans_lt hdiff₁)).1]
  · obtain ⟨m₂, k₂, hm₂_ge, hm₂_lt⟩ :=
      exists_ge_abs_mul_add_sub_lt_of_irrational hα β (1 / 2) K (by norm_num : (0 : ℝ) < 1 / 25)
    have hdiff₂ :
        |2 * Real.pi * ((m₂ : ℝ) * α + β) - ((k₂ : ℝ) * (2 * Real.pi) + Real.pi)| < 1 / 3 := by
      rw [show 2 * Real.pi * ((m₂ : ℝ) * α + β) - ((k₂ : ℝ) * (2 * Real.pi) + Real.pi) =
        2 * Real.pi * ((m₂ : ℝ) * α + β - (1 / 2 + k₂)) by ring, abs_mul,
        abs_of_pos Real.two_pi_pos]
      exact (mul_lt_mul_of_pos_left hm₂_lt Real.two_pi_pos).trans hpi_bound
    have hcos := Real.abs_cos_sub_cos_le (2 * Real.pi * ((m₂ : ℝ) * α + β))
      ((k₂ : ℝ) * (2 * Real.pi) + Real.pi)
    rw [Real.cos_add_pi, Real.cos_int_mul_two_pi] at hcos
    refine ⟨m₂, hm₂_ge, ?_⟩; rw [hre m₂]; linarith [(abs_lt.mp (hcos.trans_lt hdiff₂)).2]

end KroneckerOscillation

/-! ### Non-periodicity for rational generating functions (Theorem 3.9 and generalization) -/

section RationalGeneratingFunctions

private lemma powerSeries_map_coe_poly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (p : R[X]) : PowerSeries.map f (p : R⟦X⟧) = ((p.map f : S[X]) : S⟦X⟧) := by
  ext n; simp [Polynomial.coeff_coe, Polynomial.coeff_map]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simpa only [Finset.sum_cons, add_zero] using (hf a (Finset.mem_cons_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma reverse_prod_X_sub_C_pow {ι : Type*} (S : Finset ι) (ω : ι → ℂ) (α : ι → ℕ) :
    (∏ i ∈ S, (Polynomial.X - Polynomial.C (ω i)) ^ α i).reverse =
      ∏ i ∈ S, (1 - Polynomial.C (ω i) * Polynomial.X) ^ α i := by
  classical
  have hlin (z : ℂ) :
      (Polynomial.X - Polynomial.C z).reverse = 1 - Polynomial.C z * Polynomial.X := by
    ext k; rw [Polynomial.coeff_reverse, Polynomial.natDegree_X_sub_C]
    rcases k with _ | _ | k
    · simp [Polynomial.revAt_le]
    · simp [Polynomial.revAt_le, Polynomial.coeff_one]
    · simp [Polynomial.revAt_eq_self_of_lt (by omega : 1 < k + 2), Polynomial.coeff_one,
        Polynomial.coeff_X]
  have hpow (f : ℂ[X]) (n : ℕ) : (f ^ n).reverse = f.reverse ^ n := by
    induction n with
    | zero => simp [Polynomial.reverse]
    | succ n ih => rw [pow_succ, Polynomial.reverse_mul_of_domain, ih, ← pow_succ]
  induction S using Finset.induction with
  | empty => simp [Polynomial.reverse]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Polynomial.reverse_mul_of_domain, ih, hpow, hlin,
      Finset.prod_insert hi]

private lemma prod_X_sub_C_pow_monic {ι : Type*} (S : Finset ι) (ω : ι → ℂ) (α : ι → ℕ) :
    (∏ i ∈ S, (Polynomial.X - Polynomial.C (ω i)) ^ α i).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (ω i)).pow (α i)

private lemma prod_X_sub_C_pow_coeff_zero_ne_zero {ι : Type*} (S : Finset ι) (ω : ι → ℂ)
    (α : ι → ℕ) (hω : ∀ i ∈ S, ω i ≠ 0) :
    (∏ i ∈ S, (Polynomial.X - Polynomial.C (ω i)) ^ α i).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
    simp [pow_ne_zero _ (neg_ne_zero.mpr (hω i hi))]

private lemma mem_roots_prod_X_sub_C_pow_iff {ι : Type*} (S : Finset ι) (ω : ι → ℂ)
    (α : ι → ℕ) (hα : ∀ i ∈ S, 1 ≤ α i) (θ : ℂ) :
    θ ∈ (∏ i ∈ S, (Polynomial.X - Polynomial.C (ω i)) ^ α i).roots.toFinset ↔
      ∃ i ∈ S, ω i = θ := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (prod_X_sub_C_pow_monic S ω α).ne_zero,
    Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, hzero⟩
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      at hzero
    refine ⟨i, hi, (sub_eq_zero.mp ?_).symm⟩; by_contra hne; exact pow_ne_zero _ hne hzero
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, by simp [show α i ≠ 0 by have := hα i hi; omega]⟩

private lemma rootMultiplicity_prod_X_sub_C_pow {ι : Type*} (S : Finset ι) (ω : ι → ℂ)
    (hω : Function.Injective ω) (α : ι → ℕ) {i : ι} (hi : i ∈ S) :
    (∏ j ∈ S, (Polynomial.X - Polynomial.C (ω j)) ^ α j).rootMultiplicity (ω i) = α i := by
  classical
  let Q : ℂ[X] := ∏ j ∈ S, (Polynomial.X - Polynomial.C (ω j)) ^ α j
  let R : ℂ[X] := ∏ j ∈ S.erase i, (Polynomial.X - Polynomial.C (ω j)) ^ α j
  have hQ_eq : Q = (Polynomial.X - Polynomial.C (ω i)) ^ α i * R :=
    (Finset.mul_prod_erase S (fun j ↦ (Polynomial.X - Polynomial.C (ω j)) ^ α j) hi).symm
  have hR_not_root : ¬ R.IsRoot (ω i) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    rintro ⟨j, hj, hzero⟩
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      at hzero
    apply (Finset.mem_erase.mp hj).1; apply hω; by_contra hne
    exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hne)) hzero
  rw [show (∏ j ∈ S, (Polynomial.X - Polynomial.C (ω j)) ^ α j) = Q from rfl, hQ_eq,
    Polynomial.rootMultiplicity_mul (hQ_eq ▸ (prod_X_sub_C_pow_monic S ω α).ne_zero),
    Polynomial.rootMultiplicity_X_sub_C_pow, Polynomial.rootMultiplicity_eq_zero hR_not_root,
    add_zero]

private lemma conj_eval_poly (f : ℂ[X]) (z : ℂ) :
    (f.map (starRingEnd ℂ)).eval (starRingEnd ℂ z) = starRingEnd ℂ (f.eval z) := by
  rw [Polynomial.eval_map]; simp

private lemma conj_coeff_poly_of_real_sol {E : LinearRecurrence ℂ}
    (hE_conj : E.charPoly.map (starRingEnd ℂ) = E.charPoly) (hE0 : E.charPoly.coeff 0 ≠ 0)
    {a' : ℕ → ℝ} {P : ℂ → ℂ[X]}
    (hPeq : ∀ k : ℕ, (a' k : ℂ) =
      ∑ θ ∈ E.charPoly.roots.toFinset, (P θ).eval (k : ℂ) * θ ^ k) :
    ∀ θ ∈ E.charPoly.roots.toFinset, P (starRingEnd ℂ θ) = (P θ).map (starRingEnd ℂ) := by
  classical
  set s := E.charPoly.roots.toFinset; have hE_ne : E.charPoly ≠ 0 := E.charPoly_monic.ne_zero
  have hs_ne_zero : ∀ θ ∈ s, θ ≠ 0 := fun θ hθ h0 ↦ hE0 <| by
    have hrt := (Polynomial.mem_roots hE_ne).mp (Multiset.mem_toFinset.mp hθ)
    rwa [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero] at hrt
  have hs_conj : ∀ θ ∈ s, starRingEnd ℂ θ ∈ s := fun θ hθ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hE_ne, Polynomial.IsRoot.def, ← hE_conj,
      conj_eval_poly, (Polynomial.mem_roots hE_ne).mp (Multiset.mem_toFinset.mp hθ), map_zero]
  have hsum_eq : ∀ k : ℕ, ∑ θ ∈ s, (P θ).eval (k : ℂ) * θ ^ k =
      ∑ θ ∈ s, ((P (starRingEnd ℂ θ)).map (starRingEnd ℂ)).eval (k : ℂ) * θ ^ k := by
    intro k; have hRHS := congrArg (starRingEnd ℂ) (hPeq k)
    rw [Complex.conj_ofReal, map_sum] at hRHS
    have hconj_sum : (∑ θ ∈ s, starRingEnd ℂ ((P θ).eval (k : ℂ) * θ ^ k)) =
        ∑ θ ∈ s, ((P (starRingEnd ℂ θ)).map (starRingEnd ℂ)).eval (k : ℂ) * θ ^ k := by
      refine Finset.sum_bij (fun θ _ ↦ starRingEnd ℂ θ) hs_conj
        (fun _ _ _ _ h ↦ (starRingEnd ℂ).injective h)
        (fun θ hθ ↦ ⟨starRingEnd ℂ θ, hs_conj θ hθ, Complex.conj_conj θ⟩) (fun θ _ ↦ ?_)
      have hkc : starRingEnd ℂ (k : ℂ) = (k : ℂ) := by simp
      rw [map_mul, map_pow, Complex.conj_conj, ← conj_eval_poly (P θ) (k : ℂ), hkc]
    rw [← hPeq k, hRHS, hconj_sum]
  have huniq := (TauCeti.sum_eval_mul_pow_eq_iff hs_ne_zero).mp hsum_eq
  intro θ hθ; simpa only [Complex.conj_conj] using huniq (starRingEnd ℂ θ) (hs_conj θ hθ)

private lemma P_omega0_ne_zero_of_eval_ne_zero {ρ : ℕ}
    {p r' : ℝ[X]} {c : ℂ} {S₀ : Finset (Fin (ρ + 1))} {ω : Fin (ρ + 1) → ℂ} {α : Fin (ρ + 1) → ℕ}
    (h0_mem : 0 ∈ S₀) (hS₀ : ∀ i ∈ S₀, ω i ≠ 0) (hω_inj : Function.Injective ω)
    (hα_pos : ∀ i, 1 ≤ α i)
    (hp_eq : p.map (algebraMap ℝ ℂ) =
      Polynomial.C c * ∏ i ∈ S₀, (1 - Polynomial.C (ω i) * Polynomial.X) ^ α i)
    (hr' : (r'.map (algebraMap ℝ ℂ)).eval (ω 0)⁻¹ ≠ 0) {a' : ℕ → ℝ}
    (ha' : (p : ℝ⟦X⟧) * PowerSeries.mk a' = (r' : ℝ⟦X⟧)) {P : ℂ → ℂ[X]}
    (hPdeg : ∀ θ ∈ (∏ i ∈ S₀, (Polynomial.X - Polynomial.C (ω i)) ^ α i).roots,
      (P θ).degree < (∏ i ∈ S₀, (Polynomial.X - Polynomial.C (ω i)) ^ α i).rootMultiplicity θ)
    (hPeq : ∀ k : ℕ, (a' k : ℂ) =
      ∑ θ ∈ (∏ i ∈ S₀, (Polynomial.X - Polynomial.C (ω i)) ^ α i).roots.toFinset,
        (P θ).eval (k : ℂ) * θ ^ k) :
    P (ω 0) ≠ 0 := by
  classical
  intro hP0
  let Q : ℂ[X] := ∏ i ∈ S₀, (Polynomial.X - Polynomial.C (ω i)) ^ α i
  let g : ℂ[X] := ∏ i ∈ S₀.erase 0, (Polynomial.X - Polynomial.C (ω i)) ^ α i
  let Eg : LinearRecurrence ℂ := LinearRecurrence.ofMonic g
  have hg_monic : g.Monic := prod_X_sub_C_pow_monic (S₀.erase 0) ω α
  have hg0 : g.coeff 0 ≠ 0 := prod_X_sub_C_pow_coeff_zero_ne_zero (S₀.erase 0) ω α
    fun i hi ↦ hS₀ i (Finset.erase_subset 0 S₀ hi)
  have hEg_char : Eg.charPoly = g := LinearRecurrence.charPoly_ofMonic hg_monic
  have hQ_roots : Q.roots.toFinset = insert (ω 0) g.roots.toFinset := by
    ext θ; rw [Finset.mem_insert, mem_roots_prod_X_sub_C_pow_iff S₀ ω α (fun i _ ↦ hα_pos i),
      mem_roots_prod_X_sub_C_pow_iff (S₀.erase 0) ω α (fun i _ ↦ hα_pos i)]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, rfl⟩; rcases eq_or_ne i 0 with rfl | hne
      exacts [Or.inl rfl, Or.inr ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩, rfl⟩]
    · rintro (rfl | ⟨i, hi, rfl⟩)
      exacts [⟨0, h0_mem, rfl⟩, ⟨i, Finset.erase_subset 0 S₀ hi, rfl⟩]
  have hω0_not_mem : ω 0 ∉ g.roots.toFinset := by
    rw [mem_roots_prod_X_sub_C_pow_iff (S₀.erase 0) ω α (fun i _ ↦ hα_pos i)]
    rintro ⟨i, hi, hi0⟩; exact (Finset.mem_erase.mp hi).1 (hω_inj hi0)
  have hg_sol : Eg.IsSolution ((algebraMap ℝ ℂ) ∘ a') := by
    rw [LinearRecurrence.isSolution_iff_exists_eq_sum_eval_mul_pow Eg (IsAlgClosed.splits _)
      (by rwa [hEg_char])]
    refine ⟨P, fun θ hθ ↦ ?_, fun k ↦ ?_⟩
    · rw [hEg_char] at hθ ⊢
      obtain ⟨i, hi, rfl⟩ := (mem_roots_prod_X_sub_C_pow_iff (S₀.erase 0) ω α
        (fun i _ ↦ hα_pos i) θ).mp (Multiset.mem_toFinset.mpr hθ)
      have hiS₀ := Finset.erase_subset 0 S₀ hi
      rw [rootMultiplicity_prod_X_sub_C_pow (S₀.erase 0) ω hω_inj α hi,
        ← rootMultiplicity_prod_X_sub_C_pow S₀ ω hω_inj α hiS₀]
      exact hPdeg (ω i) (Multiset.mem_toFinset.mp <|
        (mem_roots_prod_X_sub_C_pow_iff S₀ ω α (fun j _ ↦ hα_pos j) (ω i)).mpr ⟨i, hiS₀, rfl⟩)
    · rw [hEg_char]; have hk := hPeq k
      rwa [hQ_roots, Finset.sum_insert hω0_not_mem, hP0, Polynomial.eval_zero, zero_mul,
        zero_add] at hk
  let R : ℂ[X] := Eg.numeratorPoly ((algebraMap ℝ ℂ) ∘ a')
  have hEg_denom :
      Eg.denomPoly = ∏ i ∈ S₀.erase 0, (1 - Polynomial.C (ω i) * Polynomial.X) ^ α i := by
    rw [LinearRecurrence.denomPoly_eq_reflect, LinearRecurrence.ofMonic_order, hEg_char]
    exact reverse_prod_X_sub_C_pow (S₀.erase 0) ω α
  have hpoly_eq : r'.map (algebraMap ℝ ℂ) =
      Polynomial.C c * (1 - Polynomial.C (ω 0) * Polynomial.X) ^ α 0 * R := by
    have hseries_p : ((p.map (algebraMap ℝ ℂ) : ℂ[X]) : ℂ⟦X⟧) *
          PowerSeries.mk ((algebraMap ℝ ℂ) ∘ a') = ((r'.map (algebraMap ℝ ℂ) : ℂ[X]) : ℂ⟦X⟧) := by
      have hmap := congrArg (PowerSeries.map (algebraMap ℝ ℂ)) ha'
      rw [map_mul, powerSeries_map_coe_poly, powerSeries_map_coe_poly] at hmap
      rwa [show PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.mk a') =
        PowerSeries.mk ((algebraMap ℝ ℂ) ∘ a') by ext k; simp] at hmap
    apply Polynomial.coe_inj.mp
    rw [← hseries_p, show p.map (algebraMap ℝ ℂ) = Polynomial.C c *
        (1 - Polynomial.C (ω 0) * Polynomial.X) ^ α 0 * Eg.denomPoly by
      rw [hEg_denom, mul_assoc, hp_eq]; congr 1
      exact (Finset.mul_prod_erase S₀ (fun i ↦ (1 - Polynomial.C (ω i) * Polynomial.X) ^ α i)
        h0_mem).symm,
      Polynomial.coe_mul, Polynomial.coe_mul, mul_assoc,
      (Eg.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly _).mp hg_sol,
      ← Polynomial.coe_mul, ← Polynomial.coe_mul]
  exact hr' (by rw [hpoly_eq]; simp [mul_inv_cancel₀ (hS₀ 0 h0_mem),
    show α 0 ≠ 0 by have := hα_pos 0; omega])

private lemma tendsto_lower_deg_rem {P₀ : ℂ[X]} {ω0 b : ℂ} (hb : 0 < ‖b‖) (hω0 : 0 < ‖ω0‖) :
    let n := P₀.natDegree
    let R : ℂ[X] := ∑ j ∈ Finset.range n, Polynomial.C (P₀.coeff j) * Polynomial.X ^ j
    Filter.Tendsto
      (fun k : ℕ ↦ 2 * (R.eval (k : ℂ) * ω0 ^ k).re / (‖b‖ * ‖ω0‖ ^ k * (k : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
  intro n R
  have hgR_lim : Filter.Tendsto
      (fun k : ℕ ↦ (2 / ‖b‖) * ∑ j ∈ Finset.range n, ‖P₀.coeff j‖ * ((k : ℝ)⁻¹) ^ (n - j))
      Filter.atTop (nhds 0) := by
    have hsum_lim := tendsto_finset_sum_zero (Finset.range n)
      (fun j k ↦ ‖P₀.coeff j‖ * ((k : ℝ)⁻¹) ^ (n - j)) fun j hj ↦ by
        have hj_lt : j < n := Finset.mem_range.mp hj
        have hpow : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ (n - j)) Filter.atTop (nhds 0) := by
          rw [← zero_pow (by omega : n - j ≠ 0)]
          exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow (n - j)
        simpa only [mul_zero] using hpow.const_mul ‖P₀.coeff j‖
    simpa only [mul_zero] using hsum_lim.const_mul (2 / ‖b‖)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hgR_lim
  refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hD_pos : 0 < ‖b‖ * ‖ω0‖ ^ k * (k : ℝ) ^ n := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hD_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hre_le : |(R.eval (k : ℂ) * ω0 ^ k).re| ≤ ‖R.eval (k : ℂ)‖ * ‖ω0‖ ^ k := by
    simpa only [norm_mul, norm_pow] using Complex.abs_re_le_norm (R.eval (k : ℂ) * ω0 ^ k)
  have hR_le : ‖R.eval (k : ℂ)‖ ≤ ∑ j ∈ Finset.range n, ‖P₀.coeff j‖ * (k : ℝ) ^ j := by
    dsimp only [R]; simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
  calc 2 * |(R.eval (k : ℂ) * ω0 ^ k).re| / (‖b‖ * ‖ω0‖ ^ k * (k : ℝ) ^ n)
      ≤ (2 / ‖b‖) * (‖R.eval (k : ℂ)‖ / (k : ℝ) ^ n) := by
        refine (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hre_le (by norm_num : (0 : ℝ) ≤ 2)) hD_pos.le).trans_eq ?_
        field_simp [hb.ne', pow_ne_zero k hω0.ne', hk_pos.ne']
    _ ≤ (2 / ‖b‖) * ∑ j ∈ Finset.range n, ‖P₀.coeff j‖ * ((k : ℝ)⁻¹) ^ (n - j) := by
        refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hR_le
          (pow_pos hk_pos n).le).trans_eq ?_) (by positivity)
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hkn : (k : ℝ) ^ n = (k : ℝ) ^ j * (k : ℝ) ^ (n - j) := by
          rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_range.mp hj).le]
        rw [mul_div_assoc, inv_pow, div_eq_mul_inv, hkn, mul_inv]; field_simp [hk_pos.ne']

private lemma tendsto_subdominant_rem {S₁ : Finset ℂ} {P : ℂ → ℂ[X]} {ω0 b : ℂ} (n : ℕ)
    (hb : 0 < ‖b‖) (hω0 : 0 < ‖ω0‖) (hsub : ∀ θ ∈ S₁, ‖θ‖ < ‖ω0‖) :
    Filter.Tendsto (fun k : ℕ ↦
      (∑ θ ∈ S₁, (P θ).eval (k : ℂ) * θ ^ k).re / (‖b‖ * ‖ω0‖ ^ k * (k : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
  have hgS_lim : Filter.Tendsto
      (fun k : ℕ ↦ ∑ θ ∈ S₁, ∑ j ∈ Finset.range ((P θ).natDegree + 1),
        (‖(P θ).coeff j‖ / ‖b‖) * ((k : ℝ) ^ j * (‖θ‖ / ‖ω0‖) ^ k))
      Filter.atTop (nhds 0) :=
    tendsto_finset_sum_zero S₁ _ fun θ hθ ↦ tendsto_finset_sum_zero _ _ fun j _ ↦ by
      simpa only [mul_zero] using (tendsto_pow_const_mul_const_pow_of_lt_one j
        (div_nonneg (norm_nonneg θ) hω0.le) ((div_lt_one hω0).mpr (hsub θ hθ))).const_mul
        (‖(P θ).coeff j‖ / ‖b‖)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hgS_lim
  refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hk : (1 : ℝ) ≤ (k : ℝ))
  have hD_pos : 0 < ‖b‖ * ‖ω0‖ ^ k * (k : ℝ) ^ n := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hD_pos]
  refine (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans <| (norm_sum_le _ _).trans_eq
    <| Finset.sum_congr rfl fun θ _ ↦ by rw [norm_mul, norm_pow]) hD_pos.le).trans ?_
  rw [Finset.sum_div]; refine Finset.sum_le_sum fun θ _ ↦ ?_
  have hPθ_le : ‖(P θ).eval (k : ℂ)‖ ≤
      ∑ j ∈ Finset.range ((P θ).natDegree + 1), ‖(P θ).coeff j‖ * (k : ℝ) ^ j := by
    rw [Polynomial.eval_eq_sum_range]
    exact (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
  calc ‖(P θ).eval (k : ℂ)‖ * ‖θ‖ ^ k / (‖b‖ * ‖ω0‖ ^ k * (k : ℝ) ^ n)
      ≤ ‖(P θ).eval (k : ℂ)‖ * ‖θ‖ ^ k / (‖b‖ * ‖ω0‖ ^ k) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hk_ge_one (by positivity))
    _ ≤ (∑ j ∈ Finset.range ((P θ).natDegree + 1), ‖(P θ).coeff j‖ * (k : ℝ) ^ j) * ‖θ‖ ^ k /
          (‖b‖ * ‖ω0‖ ^ k) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hPθ_le (pow_nonneg (norm_nonneg _) _)) (by positivity)
    _ = ∑ j ∈ Finset.range ((P θ).natDegree + 1),
          (‖(P θ).coeff j‖ / ‖b‖) * ((k : ℝ) ^ j * (‖θ‖ / ‖ω0‖) ^ k) := by
        rw [Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [div_pow]; field_simp [hb.ne', pow_ne_zero k hω0.ne']

private lemma tendsto_div_asymptotic_sub_two_re
    {Q : ℂ[X]} {ω0 : ℂ} {P : ℂ → ℂ[X]} {a' : ℕ → ℝ}
    (hω0_mem : ω0 ∈ Q.roots.toFinset) (hconj_mem : starRingEnd ℂ ω0 ∈ Q.roots.toFinset)
    (hω0_im : ω0.im ≠ 0) (hP0 : P ω0 ≠ 0)
    (hP_conj : P (starRingEnd ℂ ω0) = (P ω0).map (starRingEnd ℂ))
    (hmax : ∀ θ ∈ Q.roots.toFinset, θ ≠ ω0 → θ ≠ starRingEnd ℂ ω0 → ‖θ‖ < ‖ω0‖)
    (hPeq : ∀ k : ℕ, (a' k : ℂ) = ∑ θ ∈ Q.roots.toFinset, (P θ).eval (k : ℂ) * θ ^ k) :
    Filter.Tendsto (fun k : ℕ ↦ a' k / (‖(P ω0).leadingCoeff‖ * ‖ω0‖ ^ k *
      (k : ℝ) ^ (P ω0).natDegree) - 2 * (((P ω0).leadingCoeff / (‖(P ω0).leadingCoeff‖ : ℂ)) *
      (ω0 / (‖ω0‖ : ℂ)) ^ k).re) Filter.atTop (nhds 0) := by
  classical
  set b := (P ω0).leadingCoeff; set n := (P ω0).natDegree
  set c₀ := b / (‖b‖ : ℂ); set ζ := ω0 / (‖ω0‖ : ℂ)
  have hb_norm_pos : 0 < ‖b‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  have hω0_ne : ω0 ≠ 0 := fun h0 ↦ hω0_im (by rw [h0, Complex.zero_im])
  have hω0_norm_pos : 0 < ‖ω0‖ := norm_pos_iff.mpr hω0_ne
  have hconj_ne : starRingEnd ℂ ω0 ≠ ω0 := fun h ↦ by
    have him := congrArg Complex.im h; simp only [Complex.conj_im] at him
    exact hω0_im (by linarith)
  set S₁ : Finset ℂ := (Q.roots.toFinset.erase ω0).erase (starRingEnd ℂ ω0)
  let R : ℂ[X] := ∑ j ∈ Finset.range n, Polynomial.C ((P ω0).coeff j) * Polynomial.X ^ j
  have hP_eval (k : ℕ) : (P ω0).eval (k : ℂ) = b * (k : ℂ) ^ n + R.eval (k : ℂ) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
    simp only [R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, b, n, Polynomial.leadingCoeff]; ring
  have hre_eq (k : ℕ) (hk : 1 ≤ k) :
      a' k / (‖b‖ * ‖ω0‖ ^ k * (k : ℝ) ^ n) - 2 * (c₀ * ζ ^ k).re =
        2 * (R.eval (k : ℂ) * ω0 ^ k).re / (‖b‖ * ‖ω0‖ ^ k * (k : ℝ) ^ n) +
          (∑ θ ∈ S₁, (P θ).eval (k : ℂ) * θ ^ k).re / (‖b‖ * ‖ω0‖ ^ k * (k : ℝ) ^ n) := by
    have hsplit_sum : (a' k : ℂ) = (P ω0).eval (k : ℂ) * ω0 ^ k +
        (P (starRingEnd ℂ ω0)).eval (k : ℂ) * (starRingEnd ℂ ω0) ^ k +
        ∑ θ ∈ S₁, (P θ).eval (k : ℂ) * θ ^ k := by
      rw [hPeq k, ← Finset.add_sum_erase _ _ hω0_mem,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hconj_ne, hconj_mem⟩)]; ring
    have ha_re : a' k =
        2 * ((P ω0).eval (k : ℂ) * ω0 ^ k).re + (∑ θ ∈ S₁, (P θ).eval (k : ℂ) * θ ^ k).re := by
      have hc := congrArg Complex.re hsplit_sum
      have hconj_term : (P (starRingEnd ℂ ω0)).eval (k : ℂ) * (starRingEnd ℂ ω0) ^ k =
          starRingEnd ℂ ((P ω0).eval (k : ℂ) * ω0 ^ k) := by
        rw [hP_conj, map_mul, map_pow, ← conj_eval_poly (P ω0) (k : ℂ),
          show starRingEnd ℂ (k : ℂ) = (k : ℂ) by simp]
      rw [hconj_term, add_assoc, Complex.add_re, Complex.add_re, Complex.conj_re,
        Complex.ofReal_re] at hc; linarith
    have hlead_re : (b * (k : ℂ) ^ n * ω0 ^ k).re / (‖b‖ * ‖ω0‖ ^ k * (k : ℝ) ^ n) =
        (c₀ * ζ ^ k).re := by
      simpa only [Complex.div_ofReal_re] using congrArg Complex.re (show
        b * (k : ℂ) ^ n * ω0 ^ k / ((‖b‖ * ‖ω0‖ ^ k * (k : ℝ) ^ n : ℝ) : ℂ) = c₀ * ζ ^ k by
        dsimp only [c₀, ζ]; push_cast; rw [div_pow]
        field_simp [Complex.ofReal_ne_zero.mpr hb_norm_pos.ne',
          pow_ne_zero k (Complex.ofReal_ne_zero.mpr hω0_norm_pos.ne'),
          pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega) : (k : ℂ) ≠ 0)])
    rw [ha_re, hP_eval k, add_mul, Complex.add_re, ← hlead_re]; ring
  have hsum := (tendsto_lower_deg_rem (P₀ := P ω0) hb_norm_pos hω0_norm_pos).add
    (tendsto_subdominant_rem (S₁ := S₁) (P := P) n hb_norm_pos hω0_norm_pos
      fun θ hθ ↦ hmax θ (Finset.erase_subset _ _ (Finset.erase_subset _ _ hθ))
        (Finset.mem_erase.mp (Finset.erase_subset _ _ hθ)).1 (Finset.mem_erase.mp hθ).1)
  rw [add_zero] at hsum
  exact hsum.congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk; exact (hre_eq k hk).symm)

private lemma not_isEventuallyPeriodic_of_tendsto_two_re {a : ℕ → ℝ} {b ω0 : ℂ} {n : ℕ}
    (hb : b ≠ 0) (hω0 : ω0 ≠ 0) (hω0_arg : ∀ q : ℚ, ω0.arg ≠ (q : ℝ) * Real.pi)
    (htend : Filter.Tendsto (fun k : ℕ ↦ a k / (‖b‖ * ‖ω0‖ ^ k * (k : ℝ) ^ n) -
      2 * ((b / (‖b‖ : ℂ)) * (ω0 / (‖ω0‖ : ℂ)) ^ k).re) Filter.atTop (nhds 0)) :
    ¬ IsEventuallyPeriodic (fun k ↦ Real.sign (a k)) := by
  let c₀ := b / (‖b‖ : ℂ); let ζ := ω0 / (‖ω0‖ : ℂ)
  have hc₀_norm : ‖c₀‖ = 1 := by
    dsimp only [c₀]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr hb)]
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr hω0)]
  have hζ_arg : ∀ q : ℚ, ζ.arg ≠ (q : ℝ) * Real.pi := by
    rw [show ζ.arg = ω0.arg by
      dsimp only [ζ]; rw [div_eq_inv_mul, ← Complex.ofReal_inv]
      exact Complex.arg_real_mul ω0 (inv_pos.mpr (norm_pos_iff.mpr hω0))]; exact hω0_arg
  intro hper; obtain ⟨N, d, hd_pos, hconst⟩ := hper.exists_mul_eq
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds 0
    (by norm_num : (0 : ℝ) < 1 / 2)))
  let K : ℕ := max N (max K₀ 1)
  obtain ⟨⟨m₁, hm₁_ge, hm₁_re⟩, ⟨m₂, hm₂_ge, hm₂_re⟩⟩ :=
    exists_ge_two_mul_re_gt_one_and_lt_neg_one hc₀_norm hζ_norm hζ_arg hd_pos K
  have hD_pos (m : ℕ) (hm : K ≤ m) : 0 < ‖b‖ * ‖ω0‖ ^ (m * d) * (↑(m * d) : ℝ) ^ n := by
    have : 1 ≤ m * d := by
      have := Nat.le_mul_of_pos_right m hd_pos
      have := (le_max_right K₀ 1).trans (le_max_right N _); omega
    have := norm_pos_iff.mpr hb; have := norm_pos_iff.mpr hω0
    have : (0 : ℝ) < (↑(m * d) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have hK₀_mul (m : ℕ) (hm : K ≤ m) : K₀ ≤ m * d := by
    have := Nat.le_mul_of_pos_right m hd_pos
    have := (le_max_left K₀ 1).trans (le_max_right N _); omega
  have hsign1 : Real.sign (a (m₁ * d)) = 1 := by
    have hball := hK₀ (m₁ * d) (hK₀_mul m₁ hm₁_ge); rw [Real.dist_eq, sub_zero, abs_lt] at hball
    exact Real.sign_of_pos ((div_pos_iff_of_pos_right (hD_pos m₁ hm₁_ge)).mp (by linarith))
  have hsign2 : Real.sign (a (m₂ * d)) = -1 := by
    have hball := hK₀ (m₂ * d) (hK₀_mul m₂ hm₂_ge); rw [Real.dist_eq, sub_zero, abs_lt] at hball
    exact Real.sign_of_neg ((div_neg_iff.mp (by linarith)).elim
      (fun h ↦ absurd (hD_pos m₂ hm₂_ge) h.2.not_gt) (fun h ↦ h.1))
  have heq : Real.sign (a (m₁ * d)) = Real.sign (a (m₂ * d)) :=
    (hconst m₁ ((le_max_left N _).trans hm₁_ge)).trans
      (hconst m₂ ((le_max_left N _).trans hm₂_ge)).symm
  rw [hsign1, hsign2] at heq; norm_num at heq

/-- **Sign non-periodicity for rational generating functions**: let `p, r : ℝ[X]` with `p ≠ 0`,
suppose `p` factors over `ℂ` as `c * ∏ i, (1 - ω i * X) ^ α i` with injective `ω` and `1 ≤ α i`,
where `ω 0` is non-real, `arg (ω 0) ∉ ℚ * π`, `‖ω i‖ < ‖ω 0‖` for all `ω i ≠ ω 0, conj (ω 0)`,
and `r((ω 0)⁻¹) ≠ 0`. If `p(X) * ∑ a_k X^k = r(X)` in `ℝ⟦X⟧`, then `(Real.sign (a k))` is not
eventually periodic. -/
theorem not_isEventuallyPeriodic_sign_mul_inv_poly {p r : ℝ[X]} (hp : p ≠ 0) {ρ : ℕ} {c : ℂ}
    {ω : Fin (ρ + 1) → ℂ} {α : Fin (ρ + 1) → ℕ}
    (hω_inj : Function.Injective ω) (hα_pos : ∀ i, 1 ≤ α i)
    (hp_eq : p.map (algebraMap ℝ ℂ) =
      Polynomial.C c * ∏ i : Fin (ρ + 1), (1 - Polynomial.C (ω i) * Polynomial.X) ^ α i)
    (hω0_im : (ω 0).im ≠ 0) (hω0_arg : ∀ q : ℚ, (ω 0).arg ≠ (q : ℝ) * Real.pi)
    (hmax : ∀ i : Fin (ρ + 1), ω i ≠ ω 0 → ω i ≠ starRingEnd ℂ (ω 0) → ‖ω i‖ < ‖ω 0‖)
    (hr : (r.map (algebraMap ℝ ℂ)).eval (ω 0)⁻¹ ≠ 0)
    {a : ℕ → ℝ} (ha : (p : ℝ⟦X⟧) * PowerSeries.mk a = (r : ℝ⟦X⟧)) :
    ¬ IsEventuallyPeriodic (fun k ↦ Real.sign (a k)) := by
  classical
  have hω0_ne : ω 0 ≠ 0 := fun h0 ↦ hω0_im (by rw [h0, Complex.zero_im])
  let S₀ : Finset (Fin (ρ + 1)) := Finset.univ.filter fun i ↦ ω i ≠ 0
  have h0_mem : 0 ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hω0_ne⟩
  have hS₀ : ∀ i ∈ S₀, ω i ≠ 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hp_S₀ : p.map (algebraMap ℝ ℂ) =
      Polynomial.C c * ∏ i ∈ S₀, (1 - Polynomial.C (ω i) * Polynomial.X) ^ α i := by
    rw [hp_eq]; congr 1; symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    have hi0 : ω i = 0 := by_contra fun hne ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [hi0]
  have hc_ne : c ≠ 0 := fun hc0 ↦
    hp (Polynomial.map_injective _ (algebraMap ℝ ℂ).injective (by simp [hp_S₀, hc0]))
  let Q : ℂ[X] := ∏ i ∈ S₀, (Polynomial.X - Polynomial.C (ω i)) ^ α i
  let E : LinearRecurrence ℂ := LinearRecurrence.ofMonic Q
  have hQ_monic : Q.Monic := prod_X_sub_C_pow_monic S₀ ω α
  have hQ0 : Q.coeff 0 ≠ 0 := prod_X_sub_C_pow_coeff_zero_ne_zero S₀ ω α hS₀
  have hE_char : E.charPoly = Q := LinearRecurrence.charPoly_ofMonic hQ_monic
  have hE_denom : E.denomPoly = ∏ i ∈ S₀, (1 - Polynomial.C (ω i) * Polynomial.X) ^ α i := by
    rw [LinearRecurrence.denomPoly_eq_reflect, LinearRecurrence.ofMonic_order, hE_char]
    exact reverse_prod_X_sub_C_pow S₀ ω α
  have hp_natDeg : p.natDegree = Q.natDegree := by
    have htrail : Q.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hQ0)
    have hdeg : E.denomPoly.natDegree = Q.natDegree := by
      rw [LinearRecurrence.denomPoly_eq_reflect, LinearRecurrence.ofMonic_order, hE_char]
      change Q.reverse.natDegree = Q.natDegree
      rw [Polynomial.reverse_natDegree, htrail, Nat.sub_zero]
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hp_S₀,
      ← hE_denom, Polynomial.natDegree_C_mul hc_ne, hdeg]
  let q : ℝ[X] := r / p; let r' : ℝ[X] := r % p
  have hr_eq : p * q + r' = r := EuclideanDomain.div_add_mod r p
  let a' : ℕ → ℝ := fun k ↦ a k - q.coeff k
  have ha'_eq : (p : ℝ⟦X⟧) * PowerSeries.mk a' = (r' : ℝ⟦X⟧) := by
    rw [show PowerSeries.mk a' = PowerSeries.mk a - (q : ℝ⟦X⟧) by
      ext k; simp [a', Polynomial.coeff_coe], mul_sub, ha, ← Polynomial.coe_mul, ← hr_eq,
      Polynomial.coe_add, add_sub_cancel_left]
  have hr'_eval : (r'.map (algebraMap ℝ ℂ)).eval (ω 0)⁻¹ ≠ 0 := by
    have hp_eval : (p.map (algebraMap ℝ ℂ)).eval (ω 0)⁻¹ = 0 := by
      rw [hp_S₀, Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_eq_zero_iff.mpr]
      · rw [mul_zero]
      · exact ⟨0, h0_mem, by simp [mul_inv_cancel₀ hω0_ne, show α 0 ≠ 0 by have := hα_pos 0; omega]⟩
    have hev := congrArg (fun f : ℝ[X] ↦ (f.map (algebraMap ℝ ℂ)).eval (ω 0)⁻¹) hr_eq
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      hp_eval, zero_mul, zero_add] at hev; rwa [hev]
  have hE_sol : E.IsSolution ((algebraMap ℝ ℂ) ∘ a') := by
    rw [LinearRecurrence.isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq]
    refine ⟨Polynomial.C c⁻¹ * r'.map (algebraMap ℝ ℂ), ?_, ?_⟩
    · have hp_deg : p.degree = (E.order : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hp, hp_natDeg, LinearRecurrence.ofMonic_order]
      rw [Polynomial.degree_C_mul (inv_ne_zero hc_ne)]
      exact Polynomial.degree_map_le.trans_lt (hp_deg ▸ Polynomial.degree_mod_lt r hp)
    · have hmap := congrArg (PowerSeries.map (algebraMap ℝ ℂ)) ha'_eq
      rw [map_mul, powerSeries_map_coe_poly, powerSeries_map_coe_poly,
        show PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.mk a') =
          PowerSeries.mk ((algebraMap ℝ ℂ) ∘ a') by ext k; simp, hp_S₀, ← hE_denom,
        Polynomial.coe_mul] at hmap
      have hmul := congrArg (((Polynomial.C c⁻¹ : ℂ[X]) : ℂ⟦X⟧) * ·) hmap
      rwa [← mul_assoc, ← mul_assoc, ← Polynomial.coe_mul, ← Polynomial.C_mul,
        inv_mul_cancel₀ hc_ne, map_one, Polynomial.coe_one, one_mul, ← Polynomial.coe_mul] at hmul
  obtain ⟨P, hPdeg, hPeq⟩ :=
    E.exists_eq_sum_eval_mul_pow (IsAlgClosed.splits _) (by rwa [hE_char]) hE_sol
  rw [hE_char] at hPdeg hPeq
  have hE_denom_conj : E.denomPoly.map (starRingEnd ℂ) = E.denomPoly := by
    have hc_real : starRingEnd ℂ c = c := by
      have h0 := congrArg (fun f : ℂ[X] ↦ f.coeff 0) hp_S₀
      have hprod0 : (∏ i ∈ S₀, (1 - Polynomial.C (ω i) * Polynomial.X) ^ α i).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
        exact Finset.prod_eq_one fun i _ ↦ by simp
      rw [Polynomial.coeff_C_mul, hprod0, mul_one, Polynomial.coeff_map] at h0
      exact h0 ▸ Complex.conj_ofReal _
    rw [show E.denomPoly = Polynomial.C c⁻¹ * p.map (algebraMap ℝ ℂ) by
      rw [hp_S₀, ← hE_denom, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, map_one,
        one_mul], Polynomial.map_mul, Polynomial.map_C, map_inv₀, hc_real,
      Polynomial.map_map]; congr 2; ext x; simp
  have hE_conj : E.charPoly.map (starRingEnd ℂ) = E.charPoly := by
    rw [hE_char, show Q = E.denomPoly.reflect Q.natDegree by
      rw [LinearRecurrence.denomPoly_eq_reflect, LinearRecurrence.ofMonic_order, hE_char,
        Polynomial.reflect_reflect], ← Polynomial.reflect_map, hE_denom_conj]
  have hP_conj := conj_coeff_poly_of_real_sol hE_conj (by rwa [hE_char])
    (fun k ↦ by rw [hE_char]; exact hPeq k)
  have hPeq' : ∀ k : ℕ, (a' k : ℂ) = ∑ θ ∈ Q.roots.toFinset, (P θ).eval (k : ℂ) * θ ^ k :=
    fun k ↦ hPeq k
  have hP0_ne : P (ω 0) ≠ 0 :=
    P_omega0_ne_zero_of_eval_ne_zero h0_mem hS₀ hω_inj hα_pos hp_S₀ hr'_eval ha'_eq hPdeg hPeq'
  have hω0_mem : ω 0 ∈ Q.roots.toFinset :=
    (mem_roots_prod_X_sub_C_pow_iff S₀ ω α (fun i _ ↦ hα_pos i) (ω 0)).mpr ⟨0, h0_mem, rfl⟩
  have hconj_mem : starRingEnd ℂ (ω 0) ∈ Q.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_monic.ne_zero).mpr <| by
      have hQ_conj : Q.map (starRingEnd ℂ) = Q := hE_char ▸ hE_conj
      rw [Polynomial.IsRoot.def, ← hQ_conj, conj_eval_poly,
        (Polynomial.mem_roots hQ_monic.ne_zero).mp (Multiset.mem_toFinset.mp hω0_mem), map_zero])
  have hmax_roots : ∀ θ ∈ Q.roots.toFinset, θ ≠ ω 0 → θ ≠ starRingEnd ℂ (ω 0) → ‖θ‖ < ‖ω 0‖ := by
    intro θ hθ hne0 hne1
    obtain ⟨i, _, rfl⟩ := (mem_roots_prod_X_sub_C_pow_iff S₀ ω α (fun i _ ↦ hα_pos i) θ).mp hθ
    exact hmax i hne0 hne1
  refine not_isEventuallyPeriodic_of_tendsto_two_re (b := (P (ω 0)).leadingCoeff)
    (n := (P (ω 0)).natDegree) (Polynomial.leadingCoeff_ne_zero.mpr hP0_ne) hω0_ne hω0_arg <|
    (tendsto_div_asymptotic_sub_two_re hω0_mem hconj_mem hω0_im hP0_ne
      (hP_conj (ω 0) (by rwa [hE_char])) hmax_roots hPeq').congr' ?_
  filter_upwards [Filter.eventually_gt_atTop q.natDegree] with k hk
  simp only [a', Polynomial.coeff_eq_zero_of_natDegree_lt hk, sub_zero]

/-- **Sign non-periodicity for reciprocal polynomials**: let `p : ℝ[X]` be a nonzero polynomial
factoring over `ℂ` as `c * ∏ i, (1 - ω i * X) ^ α i` with injective `ω` and `1 ≤ α i`, where
`ω 0` is non-real, `arg (ω 0) ∉ ℚ * π`, and `‖ω i‖ < ‖ω 0‖` for all `ω i ≠ ω 0, conj (ω 0)`. If
`(p : ℝ⟦X⟧) * PowerSeries.mk a = 1`, then `(Real.sign (a k))` is not eventually periodic. -/
theorem not_isEventuallyPeriodic_sign_inv_poly {p : ℝ[X]} (hp : p ≠ 0) {ρ : ℕ} {c : ℂ}
    {ω : Fin (ρ + 1) → ℂ} {α : Fin (ρ + 1) → ℕ}
    (hω_inj : Function.Injective ω) (hα_pos : ∀ i, 1 ≤ α i)
    (hp_eq : p.map (algebraMap ℝ ℂ) =
      Polynomial.C c * ∏ i : Fin (ρ + 1), (1 - Polynomial.C (ω i) * Polynomial.X) ^ α i)
    (hω0_im : (ω 0).im ≠ 0) (hω0_arg : ∀ q : ℚ, (ω 0).arg ≠ (q : ℝ) * Real.pi)
    (hmax : ∀ i : Fin (ρ + 1), ω i ≠ ω 0 → ω i ≠ starRingEnd ℂ (ω 0) → ‖ω i‖ < ‖ω 0‖)
    {a : ℕ → ℝ} (ha : (p : ℝ⟦X⟧) * PowerSeries.mk a = 1) :
    ¬ IsEventuallyPeriodic (fun k ↦ Real.sign (a k)) :=
  not_isEventuallyPeriodic_sign_mul_inv_poly (r := 1) hp hω_inj hα_pos hp_eq hω0_im hω0_arg hmax
    (by simp) (by simpa using ha)

/-- Direct inverse power-series formulation of reciprocal-polynomial sign non-periodicity: under the
same hypotheses on `p`, the sign sequence `k ↦ Real.sign (PowerSeries.coeff k (p : ℝ⟦X⟧)⁻¹)` is
not eventually periodic. -/
theorem not_isEventuallyPeriodic_sign_coeff_inv_poly {p : ℝ[X]} (hp : p ≠ 0) {ρ : ℕ} {c : ℂ}
    {ω : Fin (ρ + 1) → ℂ} {α : Fin (ρ + 1) → ℕ}
    (hω_inj : Function.Injective ω) (hα_pos : ∀ i, 1 ≤ α i)
    (hp_eq : p.map (algebraMap ℝ ℂ) =
      Polynomial.C c * ∏ i : Fin (ρ + 1), (1 - Polynomial.C (ω i) * Polynomial.X) ^ α i)
    (hω0_im : (ω 0).im ≠ 0) (hω0_arg : ∀ q : ℚ, (ω 0).arg ≠ (q : ℝ) * Real.pi)
    (hmax : ∀ i : Fin (ρ + 1), ω i ≠ ω 0 → ω i ≠ starRingEnd ℂ (ω 0) → ‖ω i‖ < ‖ω 0‖) :
    ¬ IsEventuallyPeriodic (fun k ↦ Real.sign (PowerSeries.coeff k (p : ℝ⟦X⟧)⁻¹)) := by
  have hc_ne : c ≠ 0 := fun hc0 ↦
    hp (Polynomial.map_injective _ (algebraMap ℝ ℂ).injective (by simp [hp_eq, hc0]))
  have hp0 : PowerSeries.constantCoeff (p : ℝ⟦X⟧) ≠ 0 := fun h0 ↦ by
    have hmap0 : (p.map (algebraMap ℝ ℂ)).coeff 0 = 0 := by
      simp [show p.coeff 0 = 0 by simpa [Polynomial.constantCoeff_coe] using h0]
    have hprod0 : (∏ i : Fin (ρ + 1), (1 - Polynomial.C (ω i) * Polynomial.X) ^ α i).coeff 0 =
        1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      exact Finset.prod_eq_one fun i _ ↦ by simp
    rw [hp_eq, Polynomial.coeff_C_mul, hprod0, mul_one] at hmap0; exact hc_ne hmap0
  exact not_isEventuallyPeriodic_sign_inv_poly hp hω_inj hα_pos hp_eq hω0_im hω0_arg hmax (by
    rw [show PowerSeries.mk (fun k ↦ PowerSeries.coeff k (p : ℝ⟦X⟧)⁻¹) = (p : ℝ⟦X⟧)⁻¹ by
      ext k; simp]; exact PowerSeries.mul_inv_cancel (p : ℝ⟦X⟧) hp0)

end RationalGeneratingFunctions

/-! ### Remark 2.5: non-periodicity for `A = {1, 2, 3}` -/

section RemarkTwoFive

/-- The sign sequence of the Taylor coefficients of `charRatioSeries ℝ {1, 2, 3}` is not
eventually periodic. -/
theorem not_isEventuallyPeriodic_sign_charRatio_one_two_three :
    ¬ IsEventuallyPeriodic
      (fun n ↦ Real.sign (PowerSeries.coeff n (charRatioSeries ℝ ({1, 2, 3} : Set ℕ)))) := by
  let p : ℝ[X] := 1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2
  let r : ℝ[X] := 1 + Polynomial.X + Polynomial.X ^ 2
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun f : ℝ[X] ↦ f.coeff 0) h0; simp [p] at hc
  let ω₀ : ℂ := -1 + Complex.I * (Real.sqrt 2 : ℂ)
  let ω₁ : ℂ := -1 - Complex.I * (Real.sqrt 2 : ℂ)
  let ω : Fin 2 → ℂ := ![ω₀, ω₁]
  have hω0_im : (ω 0).im ≠ 0 := by simp [ω, ω₀, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hω_inj : Function.Injective ω := by
    have hpos : 0 < Real.sqrt 2 := by positivity
    intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
    all_goals (have him := congrArg Complex.im hij; simp [ω, ω₀, ω₁] at him; linarith)
  have hp_eq : p.map (algebraMap ℝ ℂ) =
      Polynomial.C (1 : ℂ) * ∏ i : Fin 2, (1 - Polynomial.C (ω i) * Polynomial.X) ^ 1 := by
    rw [Fin.prod_univ_two]; simp only [pow_one, map_one, one_mul, ω, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hsum : ω₀ + ω₁ = -2 := by dsimp only [ω₀, ω₁]; ring
    have hprod : ω₀ * ω₁ = 3 := by
      dsimp only [ω₀, ω₁]; rw [show (-1 + Complex.I * ↑(Real.sqrt 2)) *
        (-1 - Complex.I * ↑(Real.sqrt 2)) = 1 - Complex.I ^ 2 * (Real.sqrt 2 : ℂ) ^ 2 by ring,
        Complex.I_sq, show (Real.sqrt 2 : ℂ) ^ 2 = 2 by
          exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [show p.map (algebraMap ℝ ℂ) = 1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 by simp [p]]
    calc 1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2
        = 1 - Polynomial.C (ω₀ + ω₁) * Polynomial.X +
            Polynomial.C (ω₀ * ω₁) * Polynomial.X ^ 2 := by
          rw [hsum, hprod]; simp only [map_neg, map_ofNat]; ring
      _ = (1 - Polynomial.C ω₀ * Polynomial.X) * (1 - Polynomial.C ω₁ * Polynomial.X) := by
          rw [map_add, map_mul]; ring
  have hω0_norm : ‖ω₀‖ = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg ω₀), Complex.sq_norm]; congr 1
    simp only [ω₀, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hω0_ne : ω₀ ≠ 0 := fun h0 ↦ hω0_im (by simp [ω, h0])
  have hnot_root_unity : ∀ N : ℕ, 1 ≤ N → (ω₀ / (‖ω₀‖ : ℂ)) ^ N ≠ 1 := by
    intro N hN hpow; let ζ : ℂ := ω₀ / (‖ω₀‖ : ℂ)
    have hζ_int : IsIntegral ℤ ζ :=
      ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [ζ, hpow]⟩
    have hζ_inv : ζ⁻¹ = ζ ^ (N - 1) := inv_eq_of_mul_eq_one_right <| by
      rw [← pow_succ', Nat.sub_add_cancel hN, hpow]
    have hsum_int : IsIntegral ℤ ((ζ + ζ⁻¹) ^ 2) := (hζ_int.add (hζ_inv ▸ hζ_int.pow (N - 1))).pow 2
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp only [ζ]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hω0_ne)]
    rw [Complex.inv_eq_conj hζ_norm, Complex.add_conj, show ζ.re = -1 / Real.sqrt 3 by
      dsimp only [ζ]; rw [hω0_norm, Complex.div_ofReal_re]; simp [ω₀]] at hsum_int
    push_cast at hsum_int; rw [mul_pow, div_pow, neg_sq, one_pow,
      show (Real.sqrt 3 : ℂ) ^ 2 = 3 by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      show (2 : ℂ) ^ 2 * (1 / 3) = ((4 / 3 : ℚ) : ℂ) by push_cast; ring] at hsum_int
    obtain ⟨m, hm⟩ := hsum_int.mem_range_ratCast_iff.mp ⟨4 / 3, rfl⟩
    have hden := congrArg Rat.den (by exact_mod_cast hm : (m : ℚ) = 4 / 3); norm_num at hden
  have hmax : ∀ i : Fin 2, ω i ≠ ω 0 → ω i ≠ starRingEnd ℂ (ω 0) → ‖ω i‖ < ‖ω 0‖ := by
    intro i hi0 hi1; fin_cases i
    · exact absurd rfl hi0
    · exfalso; apply hi1; simp only [ω, Matrix.cons_val_zero, ω₀, ω₁]
      rw [map_add, map_neg, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
      simp [sub_eq_add_neg]
  have hr_eval : (r.map (algebraMap ℝ ℂ)).eval (ω 0)⁻¹ ≠ 0 := by
    have hp_eval : (p.map (algebraMap ℝ ℂ)).eval (ω 0)⁻¹ = 0 := by
      rw [hp_eq, Fin.prod_univ_two]; simp [ω, mul_inv_cancel₀ hω0_ne]
    intro hr0
    have hdiff : (ω 0)⁻¹ * (1 + 2 * (ω 0)⁻¹) = 0 := by
      linear_combination (by simpa [p] using hp_eval : 1 + 2 * (ω 0)⁻¹ + 3 * ((ω 0)⁻¹) ^ 2 = 0) -
        (by simpa [r] using hr0 : 1 + (ω 0)⁻¹ + ((ω 0)⁻¹) ^ 2 = 0)
    rcases mul_eq_zero.mp hdiff with hinv | hlin
    · exact inv_ne_zero hω0_ne hinv
    · have hmul : ω 0 + 2 = 0 := by
        have h := congrArg (· * ω 0) hlin; simp only [add_mul, one_mul, zero_mul] at h
        have hω0_ne' : ω 0 ≠ 0 := hω0_ne
        rwa [mul_assoc, inv_mul_cancel₀ hω0_ne', mul_one] at h
      have him := congrArg Complex.im hmul
      simp only [Complex.add_im, Complex.zero_im, show Complex.im 2 = 0 from rfl, add_zero] at him
      have hω_im : (ω 0).im = Real.sqrt 2 := by simp [ω, ω₀]
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have ha : (p : ℝ⟦X⟧) *
      PowerSeries.mk (fun n ↦ PowerSeries.coeff n (charRatioSeries ℝ ({1, 2, 3} : Set ℕ))) =
      (r : ℝ⟦X⟧) := by
    rw [show PowerSeries.mk (fun n ↦ PowerSeries.coeff n (charRatioSeries ℝ ({1, 2, 3} : Set ℕ))) =
      charRatioSeries ℝ ({1, 2, 3} : Set ℕ) by ext n; simp, charRatioSeries_one_two_three ℝ]
    have h2 : ((2 : ℝ[X]) : ℝ⟦X⟧) = 2 := map_ofNat Polynomial.coeToPowerSeries.ringHom 2
    have h3 : ((3 : ℝ[X]) : ℝ⟦X⟧) = 3 := map_ofNat Polynomial.coeToPowerSeries.ringHom 3
    have hunit : IsUnit (1 + 2 * PowerSeries.X + 3 * PowerSeries.X ^ 2 : ℝ⟦X⟧) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [one_ne_zero]
    rw [show (p : ℝ⟦X⟧) = 1 + 2 * PowerSeries.X + 3 * PowerSeries.X ^ 2 by
      simp only [p, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_X,
        Polynomial.coe_pow, h2, h3],
      show (r : ℝ⟦X⟧) = 1 + PowerSeries.X + PowerSeries.X ^ 2 by simp [r], mul_left_comm,
      Ring.mul_inverse_cancel _ hunit, mul_one]
  exact not_isEventuallyPeriodic_sign_mul_inv_poly hp_ne hω_inj (fun _ ↦ le_rfl) hp_eq hω0_im
    (arg_ne_rat_mul_pi_of_not_pow_eq_one hω0_ne hnot_root_unity) hmax hr_eval ha

end RemarkTwoFive

/-! ### Galois conjugate criterion, Corollary 3.10, and Erratum 3 witness -/

section CorollaryThreeTen

/-- If `ξ : ℂ` and `minpoly ℚ (ξ + ξ⁻¹)` has a non-real complex root `w`, then `ξ` is not a root
of unity (`ξ ^ N ≠ 1` for all `1 ≤ N`). -/
theorem not_pow_eq_one_of_add_inv_isRoot_of_all_real {ξ : ℂ}
    {w : ℂ} (hw : Polynomial.aeval w (minpoly ℚ (ξ + ξ⁻¹)) = 0) (hw_im : w.im ≠ 0) :
    ∀ N : ℕ, 1 ≤ N → ξ ^ N ≠ 1 := by
  intro N hN hξ_pow; let pN : ℚ[X] := Polynomial.X ^ N - 1
  have hpN_ne : pN ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hN 1
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (pN.rootSet ℂ)
  have hsf : Polynomial.IsSplittingField ℚ K pN :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hnorm : Normal ℚ K := Normal.of_isSplittingField pN
  have hξ_mem : ξ ∈ K := IntermediateField.subset_adjoin _ _ <|
    (Polynomial.mem_rootSet_of_ne hpN_ne).mpr (by simp [pN, hξ_pow])
  let ξK : K := ⟨ξ, hξ_mem⟩; let uK : K := ξK + ξK⁻¹
  have hξ_int : IsIntegral ℚ ξ :=
    ⟨pN, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [pN, hξ_pow]⟩
  have hξ_inv : ξ⁻¹ = ξ ^ (N - 1) := inv_eq_of_mul_eq_one_right <| by
    rw [← pow_succ', Nat.sub_add_cancel hN, hξ_pow]
  have hu_int : IsIntegral ℚ (ξ + ξ⁻¹) := hξ_int.add (hξ_inv ▸ hξ_int.pow (N - 1))
  have hmin : minpoly ℚ uK = minpoly ℚ (ξ + ξ⁻¹) :=
    (minpoly.algebraMap_eq (A := ℚ) (B := K) (B' := ℂ) (algebraMap K ℂ).injective uK).symm
  have huK_int : IsIntegral ℚ uK := ⟨minpoly ℚ (ξ + ξ⁻¹), minpoly.monic hu_int, by
    rw [← hmin]; exact minpoly.aeval ℚ uK⟩
  have hw_mem_roots : w ∈ ((minpoly ℚ uK).map (algebraMap ℚ K)).roots.map (algebraMap K ℂ) := by
    rw [← Polynomial.Splits.roots_map (hnorm.splits uK) (algebraMap K ℂ), Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq ℚ K ℂ, hmin,
      Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hu_int)),
      Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]; exact hw
  obtain ⟨wK, hwK_root, hwK_eq⟩ := Multiset.mem_map.mp hw_mem_roots
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ) (L := K) huK_int.isAlgebraic (by
    rw [← Polynomial.eval_map_algebraMap]
    exact (Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero huK_int))).mp hwK_root)
  let η : ℂ := (algebraMap K ℂ) (σ ξK)
  have hη_pow : η ^ N = 1 := by
    have hσ_pow : (σ ξK) ^ N = 1 := by
      rw [← map_pow, show ξK ^ N = 1 from Subtype.ext hξ_pow, map_one]
    simpa only [η, ← map_pow, map_one] using congrArg (algebraMap K ℂ) hσ_pow
  have hη_norm : ‖η‖ = 1 := (pow_left_inj₀ (norm_nonneg η) zero_le_one
    (Nat.ne_of_gt hN)).mp (by rw [← norm_pow, hη_pow, norm_one, one_pow])
  have hw_eq : w = η + starRingEnd ℂ η := by
    rw [← hwK_eq, ← hσ]; simp only [uK, map_add, map_inv₀, η, Complex.inv_eq_conj hη_norm]
  exact hw_im (by rw [hw_eq.trans (Complex.add_conj η), Complex.ofReal_im])

private lemma altMomentSum_series_eq_one (A : Set ℕ) :
    (1 + charSeries ℝ A) * PowerSeries.mk (fun n ↦ (altMomentSum A 0 n : ℝ)) = 1 := by
  have h := one_sub_C_mul_charSeries_mul_map_compBivarSeries ℝ A (-1)
  rw [map_evalRingHom_neg_one_compBivarSeries] at h
  simpa only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add] using h

private lemma not_isEventuallyPeriodic_intSign_of_realSign {s : ℕ → ℤ}
    (h : ¬ IsEventuallyPeriodic (fun n ↦ Real.sign (s n : ℝ))) :
    ¬ IsEventuallyPeriodic (fun n ↦ Int.sign (s n)) := by
  intro hper; apply h; convert hper.comp_left (Int.cast : ℤ → ℝ) using 1
  ext n; exact Real.sign_intCast (s n)

private lemma complex_quadratic_conj_factor {b c : ℝ} (h : b ^ 2 < 4 * c) :
    ∃ z : ℂ, 0 < z.im ∧ z + starRingEnd ℂ z = (-b : ℂ) ∧ z * starRingEnd ℂ z = (c : ℂ) ∧
      ‖z‖ ^ 2 = c ∧ (1 - Polynomial.C z⁻¹ * Polynomial.X) *
        (1 - Polynomial.C (starRingEnd ℂ z)⁻¹ * Polynomial.X) =
      1 + Polynomial.C ((b / c : ℝ) : ℂ) * Polynomial.X +
        Polynomial.C ((c⁻¹ : ℝ) : ℂ) * Polynomial.X ^ 2 := by
  have hdisc : 0 < 4 * c - b ^ 2 := by linarith
  let s : ℝ := Real.sqrt (4 * c - b ^ 2)
  let z : ℂ := ((-b / 2 : ℝ) : ℂ) + Complex.I * ((s / 2 : ℝ) : ℂ)
  have hs_sq : (s : ℂ) ^ 2 = ((4 * c - b ^ 2 : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt hdisc.le
  have hz_im : 0 < z.im := by
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_add, zero_mul, one_mul]; linarith [Real.sqrt_pos.mpr hdisc]
  have hz_conj : starRingEnd ℂ z = ((-b / 2 : ℝ) : ℂ) - Complex.I * ((s / 2 : ℝ) : ℂ) := by
    simp only [z, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hz_sum : z + starRingEnd ℂ z = (-b : ℂ) := by rw [hz_conj]; dsimp only [z]; push_cast; ring
  have hz_prod : z * starRingEnd ℂ z = (c : ℂ) := by
    rw [hz_conj]; dsimp only [z]
    calc (((-b / 2 : ℝ) : ℂ) + Complex.I * ((s / 2 : ℝ) : ℂ)) *
          (((-b / 2 : ℝ) : ℂ) - Complex.I * ((s / 2 : ℝ) : ℂ))
        = (b : ℂ) ^ 2 / 4 - Complex.I ^ 2 * ((s : ℂ) ^ 2 / 4) := by push_cast; ring
      _ = (c : ℂ) := by rw [Complex.I_sq, hs_sq]; push_cast; ring
  have hz_norm : ‖z‖ ^ 2 = c := Complex.ofReal_injective
    ((by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] :
      z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ)).symm.trans hz_prod)
  have hz_ne : z ≠ 0 := fun h0 ↦ hz_im.ne' (by rw [h0, Complex.zero_im])
  have hcz_ne : starRingEnd ℂ z ≠ 0 := by simpa using hz_ne
  have hinv_sum : z⁻¹ + (starRingEnd ℂ z)⁻¹ = -((b / c : ℝ) : ℂ) := by
    rw [inv_eq_one_div, inv_eq_one_div, div_add_div _ _ hz_ne hcz_ne, one_mul, mul_one,
      add_comm (starRingEnd ℂ z) z, hz_sum, hz_prod]; push_cast; ring
  have hinv_prod : z⁻¹ * (starRingEnd ℂ z)⁻¹ = ((c⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, hz_prod]; push_cast; rfl
  have hfac : (1 - Polynomial.C z⁻¹ * Polynomial.X) *
        (1 - Polynomial.C (starRingEnd ℂ z)⁻¹ * Polynomial.X) =
      1 + Polynomial.C ((b / c : ℝ) : ℂ) * Polynomial.X +
        Polynomial.C ((c⁻¹ : ℝ) : ℂ) * Polynomial.X ^ 2 := by
    calc (1 - Polynomial.C z⁻¹ * Polynomial.X) *
          (1 - Polynomial.C (starRingEnd ℂ z)⁻¹ * Polynomial.X)
        = 1 - (Polynomial.C z⁻¹ + Polynomial.C (starRingEnd ℂ z)⁻¹) * Polynomial.X +
            (Polynomial.C z⁻¹ * Polynomial.C (starRingEnd ℂ z)⁻¹) * Polynomial.X ^ 2 := by ring
      _ = 1 + Polynomial.C ((b / c : ℝ) : ℂ) * Polynomial.X +
            Polynomial.C ((c⁻¹ : ℝ) : ℂ) * Polynomial.X ^ 2 := by
          rw [← Polynomial.C_add, ← Polynomial.C_mul, hinv_sum, hinv_prod, map_neg]; ring
  exact ⟨z, hz_im, hz_sum, hz_prod, hz_norm, hfac⟩

private lemma arg_ne_rat_mul_pi_of_inv_conj_not_pow {z : ℂ} (hz0 : z ≠ 0)
    (hnot : ∀ N : ℕ, 1 ≤ N → (starRingEnd ℂ z / z) ^ N ≠ 1) :
    ∀ q : ℚ, (z⁻¹).arg ≠ (q : ℝ) * Real.pi := by
  refine arg_ne_rat_mul_pi_of_not_pow_eq_one (inv_ne_zero hz0) fun N hN hpow ↦ hnot N hN ?_
  have hsq : ((z⁻¹) / (‖z⁻¹‖ : ℂ)) ^ 2 = starRingEnd ℂ z / z := by
    rw [norm_inv, Complex.ofReal_inv, div_inv_eq_mul, inv_mul_eq_div, div_pow,
      show (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]]
    field_simp [hz0, (by simpa using hz0 : starRingEnd ℂ z ≠ 0)]
  rw [← hsq, ← pow_mul, mul_comm 2 N, pow_mul, hpow, one_pow]

private lemma inv_im_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) : (z⁻¹).im < 0 := by
  rw [Complex.inv_im]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hz)
    (Complex.normSq_pos.mpr fun h0 ↦ hz.ne' (by rw [h0, Complex.zero_im]))

private lemma exists_root_Ioo_of_neg_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (ha : f a < 0) (hb : 0 < f b) :
    ∃ x : ℝ, x ∈ Set.Ioo a b ∧ f x = 0 := by
  obtain ⟨x, hx_icc, hx_eq⟩ := intermediate_value_Icc hab hcont ⟨ha.le, hb.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx_icc.1 (fun h ↦ ha.ne (h ▸ hx_eq)),
    lt_of_le_of_ne hx_icc.2 (fun h ↦ hb.ne' (h ▸ hx_eq))⟩, hx_eq⟩

private lemma cubic_natDegree_eq_three {R : Type*} [CommRing R] [Nontrivial R] (a₂ a₁ a₀ : R) :
    (Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
      Polynomial.C a₀).natDegree = 3 ∧
    (Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀).degree <
      ((3 : ℕ) : WithBot ℕ) := by
  have hlt : (Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
      Polynomial.C a₀).degree < ((3 : ℕ) : WithBot ℕ) :=
    ((Polynomial.degree_add_le _ _).trans <| max_le
      ((Polynomial.degree_add_le _ _).trans <| max_le (Polynomial.degree_C_mul_X_pow_le 2 _)
        ((Polynomial.degree_C_mul_X_le _).trans (by simp)))
      (Polynomial.degree_C_le.trans (by simp))).trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  refine ⟨Polynomial.natDegree_eq_of_degree_eq_some ?_, hlt⟩
  rw [add_assoc (Polynomial.X ^ 3), add_assoc (Polynomial.X ^ 3),
    Polynomial.degree_add_eq_left_of_degree_lt]
  · exact Polynomial.degree_X_pow 3
  · rw [Polynomial.degree_X_pow]; exact hlt

private lemma irreducible_monic_cubic_of_no_int_root (a₂ a₁ a₀ : ℤ)
    (hno : ∀ n : ℤ, n ∣ a₀ → n ^ 3 + a₂ * n ^ 2 + a₁ * n + a₀ ≠ 0) :
    Irreducible (Polynomial.X ^ 3 + Polynomial.C (a₂ : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (a₁ : ℚ) * Polynomial.X + Polynomial.C (a₀ : ℚ)) := by
  let f : ℚ[X] := Polynomial.X ^ 3 + Polynomial.C (a₂ : ℚ) * Polynomial.X ^ 2 +
    Polynomial.C (a₁ : ℚ) * Polynomial.X + Polynomial.C (a₀ : ℚ)
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [Finset.mem_Icc, (cubic_natDegree_eq_three (a₂ : ℚ) (a₁ : ℚ) (a₀ : ℚ)).1]; decide
  · intro q hq
    let fZ : ℤ[X] := Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
      Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
    have hfZ_monic : fZ.Monic := by
      simpa [fZ, add_assoc] using Polynomial.monic_X_pow_add
        (cubic_natDegree_eq_three a₂ a₁ a₀).2
    have haev : Polynomial.aeval q fZ = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        show fZ.map (algebraMap ℤ ℚ) = f by simp [fZ, f]]; exact hq
    obtain ⟨n, rfl, hn_dvd⟩ := exists_integer_of_is_root_of_monic hfZ_monic haev
    rw [show fZ.coeff 0 = a₀ by simp [fZ]] at hn_dvd
    exact hno n hn_dvd (by
      have h : (n : ℚ) ^ 3 + (a₂ : ℚ) * (n : ℚ) ^ 2 + (a₁ : ℚ) * (n : ℚ) + (a₀ : ℚ) = 0 := by
        simpa [fZ] using haev
      exact_mod_cast h)

private lemma conj_div_add_inv_eq {z : ℂ} (hz : z ≠ 0) :
    (starRingEnd ℂ z / z) + (starRingEnd ℂ z / z)⁻¹ =
      ((z + starRingEnd ℂ z) ^ 2 - 2 * (z * starRingEnd ℂ z)) / (z * starRingEnd ℂ z) := by
  have hcz : starRingEnd ℂ z ≠ 0 := by simpa using hz
  rw [inv_div, div_add_div _ _ hz hcz, ← sq, ← sq]; congr 1; ring

private lemma poly_two_three_factor_and_nonreal_conj :
    ∃ ω : Fin 3 → ℂ, Function.Injective ω ∧
      ((1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 : ℝ[X]).map (algebraMap ℝ ℂ) =
        Polynomial.C 1 * ∏ i : Fin 3, (1 - Polynomial.C (ω i) * Polynomial.X) ^ 1) ∧
      (ω 0).im ≠ 0 ∧ (∀ q : ℚ, (ω 0).arg ≠ (q : ℝ) * Real.pi) ∧
      (∀ i : Fin 3, ω i ≠ ω 0 → ω i ≠ starRingEnd ℂ (ω 0) → ‖ω i‖ < ‖ω 0‖) := by
  obtain ⟨t, ⟨ht_gt, ht_lt⟩, ht_eq⟩ := exists_root_Ioo_of_neg_pos (f := fun x ↦ x ^ 3 + x ^ 2 + 1)
    (by norm_num : (-2 : ℝ) ≤ -1) (by fun_prop) (by norm_num) (by norm_num)
  have ht2_pos : 0 < t ^ 2 + t := by nlinarith
  obtain ⟨z, hz_im, hz_sum, hz_prod, hz_norm_sq, hqfac⟩ :=
    complex_quadratic_conj_factor (b := t + 1) (c := t ^ 2 + t) (by nlinarith)
  have hz_ne : z ≠ 0 := fun h0 ↦ hz_im.ne' (by rw [h0, Complex.zero_im])
  have hnorm_lt : ‖(t : ℂ)⁻¹‖ < ‖z⁻¹‖ := by
    have hz_sq_lt : ‖z‖ ^ 2 < 1 := by
      rw [hz_norm_sq, eq_inv_of_mul_eq_one_left
        (by linear_combination -ht_eq : (t ^ 2 + t) * (-t) = 1)]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    have htz : ‖z‖ < ‖(t : ℂ)‖ := by
      have : 1 < ‖(t : ℂ)‖ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; nlinarith
      nlinarith [norm_nonneg z, norm_nonneg (t : ℂ)]
    rw [norm_inv, norm_inv]; exact inv_strictAnti₀ (norm_pos_iff.mpr hz_ne) htz
  let ω : Fin 3 → ℂ := ![z⁻¹, (starRingEnd ℂ z)⁻¹, (t : ℂ)⁻¹]
  have hω_inj : Function.Injective ω := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp only [ω] at hij
    all_goals first | rfl |
      (have h := congrArg Complex.im (inv_injective hij); simp at h; linarith)
  have hp_eq : (1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 : ℝ[X]).map (algebraMap ℝ ℂ) =
      Polynomial.C 1 * ∏ i : Fin 3, (1 - Polynomial.C (ω i) * Polynomial.X) ^ 1 := by
    rw [Fin.prod_univ_three]; simp only [pow_one, map_one, one_mul, ω, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hqfac]
    rw [show ((t + 1) / (t ^ 2 + t) : ℝ) = t⁻¹ by
        field_simp [show t ≠ 0 by linarith, (by linarith : t + 1 ≠ 0)],
      show ((t ^ 2 + t)⁻¹ : ℝ) = -t from
        inv_eq_of_mul_eq_one_right (by linear_combination -ht_eq : (t ^ 2 + t) * (-t) = 1),
      show (1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 : ℝ[X]).map (algebraMap ℝ ℂ) =
        1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 by simp]; push_cast
    rw [show (1 + Polynomial.C (t : ℂ)⁻¹ * Polynomial.X +
          Polynomial.C (-(t : ℂ)) * Polynomial.X ^ 2) *
          (1 - Polynomial.C (t : ℂ)⁻¹ * Polynomial.X) =
        1 + Polynomial.C (-(t : ℂ) - (t : ℂ)⁻¹ * (t : ℂ)⁻¹) * Polynomial.X ^ 2 +
          Polynomial.C ((t : ℂ) * (t : ℂ)⁻¹) * Polynomial.X ^ 3 by
        simp only [map_neg, map_sub, map_mul]; ring,
      show -(t : ℂ) - (t : ℂ)⁻¹ * (t : ℂ)⁻¹ = 1 by
        have htC : (t : ℂ) ^ 3 + (t : ℂ) ^ 2 + 1 = 0 := by exact_mod_cast ht_eq
        field_simp [Complex.ofReal_ne_zero.mpr (by linarith : t ≠ 0)]; linear_combination -htC,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith))]
    simp only [map_one, one_mul]
  let ξ : ℂ := starRingEnd ℂ z / z; let u_real : ℝ := -t ^ 2 - t - 1
  have hu_eq : ξ + ξ⁻¹ = (u_real : ℂ) := by
    dsimp only [ξ, u_real]; rw [conj_div_add_inv_eq hz_ne, hz_sum, hz_prod,
      show ((-((t + 1 : ℝ) : ℂ)) ^ 2 - 2 * ((t ^ 2 + t : ℝ) : ℂ)) = ((1 - t ^ 2 : ℝ) : ℂ) by
        push_cast; ring, div_eq_iff (Complex.ofReal_ne_zero.mpr ht2_pos.ne')]
    exact_mod_cast (by linear_combination (t + 1) * ht_eq :
      1 - t ^ 2 = (-t ^ 2 - t - 1) * (t ^ 2 + t))
  let f₁ : ℚ[X] := Polynomial.X ^ 3 + Polynomial.C (3 : ℚ) * Polynomial.X ^ 2 +
    Polynomial.C (4 : ℚ) * Polynomial.X + Polynomial.C (3 : ℚ)
  have hf₁_monic : f₁.Monic := by
    simpa [f₁, add_assoc] using Polynomial.monic_X_pow_add (cubic_natDegree_eq_three (3 : ℚ) 4 3).2
  have hf₁_irred : Irreducible f₁ :=
    irreducible_monic_cubic_of_no_int_root 3 4 3 fun n hn h0 ↦ by
      have : n.natAbs ≤ 3 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hn)
      rcases (by omega : n = -3 ∨ n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at h0
  have hu_root : Polynomial.aeval (ξ + ξ⁻¹) f₁ = 0 := by
    rw [hu_eq]
    have hs3 : (t ^ 2 + t) ^ 3 + (t ^ 2 + t) - 1 = 0 := by
      linear_combination (t ^ 3 + 2 * t ^ 2 + t - 1) * ht_eq
    have hC : (u_real : ℂ) ^ 3 + 3 * (u_real : ℂ) ^ 2 + 4 * (u_real : ℂ) + 3 = 0 := by
      exact_mod_cast (by dsimp only [u_real]; linear_combination -hs3 :
        u_real ^ 3 + 3 * u_real ^ 2 + 4 * u_real + 3 = 0)
    simpa [f₁] using hC
  obtain ⟨w, hw_im, hw_sum, hw_prod, _, _⟩ := complex_quadratic_conj_factor (b := u_real + 3)
    (c := u_real ^ 2 + 3 * u_real + 4) (by nlinarith)
  have hw_aeval : Polynomial.aeval w (minpoly ℚ (ξ + ξ⁻¹)) = 0 := by
    rw [(minpoly.eq_of_irreducible_of_monic hf₁_irred hu_root hf₁_monic).symm]
    have hquad : w ^ 2 + ((u_real : ℂ) + 3) * w +
        ((u_real : ℂ) ^ 2 + 3 * (u_real : ℂ) + 4) = 0 := by
      have h : w ^ 2 + ((u_real + 3 : ℝ) : ℂ) * w +
          ((u_real ^ 2 + 3 * u_real + 4 : ℝ) : ℂ) = 0 := by
        linear_combination w * hw_sum - hw_prod
      push_cast at h; exact h
    have hu_C : (u_real : ℂ) ^ 3 + 3 * (u_real : ℂ) ^ 2 + 4 * (u_real : ℂ) + 3 = 0 := by
      simpa [f₁, hu_eq] using hu_root
    simp only [f₁, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]
    norm_num; linear_combination (w - (u_real : ℂ)) * hquad + hu_C
  refine ⟨ω, hω_inj, hp_eq, (inv_im_neg_of_im_pos hz_im).ne,
    arg_ne_rat_mul_pi_of_inv_conj_not_pow hz_ne
      (not_pow_eq_one_of_add_inv_isRoot_of_all_real hw_aeval hw_im.ne'), fun i hi0 hi1 ↦ ?_⟩
  fin_cases i
  · exact absurd rfl hi0
  · exact absurd (by simp [ω]) hi1
  · exact hnorm_lt

/-- For `A = {2, 3}`, the real sign sequence `n ↦ Real.sign (altMomentSum {2, 3} 0 n : ℝ)` is
not eventually periodic. -/
theorem not_isEventuallyPeriodic_sign_altMomentSum_two_three :
    ¬ IsEventuallyPeriodic (fun n ↦ Real.sign (altMomentSum ({2, 3} : Set ℕ) 0 n : ℝ)) := by
  obtain ⟨ω, hω_inj, hp_eq, hω0_im, hω0_arg, hmax⟩ := poly_two_three_factor_and_nonreal_conj
  let p : ℝ[X] := 1 + Polynomial.X ^ 2 + Polynomial.X ^ 3
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun f : ℝ[X] ↦ f.coeff 0) h0; simp [p] at hc
  exact not_isEventuallyPeriodic_sign_inv_poly hp_ne hω_inj (fun _ ↦ le_rfl) hp_eq hω0_im
    hω0_arg hmax (by
      rw [show (p : ℝ⟦X⟧) = 1 + charSeries ℝ ({2, 3} : Set ℕ) by
        ext m; rcases m with _ | _ | _ | _ | m <;>
          simp [p, coeff_charSeries, PowerSeries.coeff_X_pow]]
      exact altMomentSum_series_eq_one {2, 3})

/-- For `A = {2, 3}`, the integer sign sequence `n ↦ Int.sign (altMomentSum {2, 3} 0 n)` is
not eventually periodic. -/
theorem not_isEventuallyPeriodic_intSign_altMomentSum_two_three :
    ¬ IsEventuallyPeriodic (fun n ↦ Int.sign (altMomentSum ({2, 3} : Set ℕ) 0 n)) :=
  not_isEventuallyPeriodic_intSign_of_realSign not_isEventuallyPeriodic_sign_altMomentSum_two_three

private lemma poly_one_four_pos_on_real (x : ℝ) : 0 < x ^ 4 + x + 1 := by
  rw [show x ^ 4 + x + 1 = (x ^ 2 - 1 / 2) ^ 2 + (x + 1 / 2) ^ 2 + 1 / 2 by ring]; positivity

private lemma at_most_two_real_roots_g {x₁ x₂ x₃ : ℝ}
    (h1 : (x₁ + 2) ^ 2 * x₁ ^ 4 - (x₁ + 1) ^ 3 = 0)
    (h2 : (x₂ + 2) ^ 2 * x₂ ^ 4 - (x₂ + 1) ^ 3 = 0)
    (h3 : (x₃ + 2) ^ 2 * x₃ ^ 4 - (x₃ + 1) ^ 3 = 0) :
    x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ := by
  have hdom {x : ℝ} (hx : (x + 2) ^ 2 * x ^ 4 - (x + 1) ^ 3 = 0) : -1 < x ∧ x ≠ 0 := by
    refine ⟨?_, fun h0 ↦ by rw [h0] at hx; norm_num at hx⟩
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
    · norm_num at hx
    · have hx1 : x + 1 < 0 := by linarith
      have hx2 : 0 < (x + 1) ^ 2 := sq_pos_of_ne_zero hx1.ne
      have hpow3 : (x + 1) ^ 3 < 0 := by nlinarith
      have hpow4 : 0 ≤ (x + 2) ^ 2 * x ^ 4 := by positivity
      linarith
  have hW_eq {x : ℝ} (hx : (x + 2) ^ 2 * x ^ 4 - (x + 1) ^ 3 = 0) :
      4 < (x + 1) + (x + 1)⁻¹ + 2 ∧
        ((x + 1) + (x + 1)⁻¹ + 2) * (((x + 1) + (x + 1)⁻¹ + 2) - 4) ^ 2 = 1 := by
    obtain ⟨hx_gt, hx_ne⟩ := hdom hx; have hv_pos : 0 < x + 1 := by linarith
    set W := (x + 1) + (x + 1)⁻¹ + 2
    have hW4 : W - 4 = x ^ 2 / (x + 1) := by dsimp only [W]; field_simp [hv_pos.ne']; ring
    have hW_form : W = (x + 2) ^ 2 / (x + 1) := by dsimp only [W]; field_simp [hv_pos.ne']; ring
    have hcub : (x + 1) ^ 3 = (x + 2) ^ 2 * x ^ 4 := by linarith
    refine ⟨by linarith [div_pos (sq_pos_of_ne_zero hx_ne) hv_pos], ?_⟩
    nth_rw 1 [hW_form]; rw [hW4]; field_simp [hv_pos.ne']; nlinarith
  have hinj_same_sign {a b : ℝ} (ha : (a + 2) ^ 2 * a ^ 4 - (a + 1) ^ 3 = 0)
      (hb : (b + 2) ^ 2 * b ^ 4 - (b + 1) ^ 3 = 0)
      (hsgn : (a < 0 ∧ b < 0) ∨ (0 < a ∧ 0 < b)) : a = b := by
    obtain ⟨ha_gt, _⟩ := hdom ha; obtain ⟨hb_gt, _⟩ := hdom hb
    obtain ⟨ha4, ha_eq⟩ := hW_eq ha; obtain ⟨hb4, hb_eq⟩ := hW_eq hb
    set Wa := (a + 1) + (a + 1)⁻¹ + 2; set Wb := (b + 1) + (b + 1)⁻¹ + 2
    have hW : Wa = Wb := by
      rcases lt_trichotomy Wa Wb with hlt | heq | hgt
      · have : (Wa - 4) ^ 2 < (Wb - 4) ^ 2 := by nlinarith
        have : Wa * (Wa - 4) ^ 2 < Wb * (Wb - 4) ^ 2 := by nlinarith
        linarith
      · exact heq
      · have : (Wb - 4) ^ 2 < (Wa - 4) ^ 2 := by nlinarith
        have : Wb * (Wb - 4) ^ 2 < Wa * (Wa - 4) ^ 2 := by nlinarith
        linarith
    have hmul : (a - b) * ((a + 1) * (b + 1) - 1) = 0 := by
      have h' := congrArg (· * ((a + 1) * (b + 1)))
        (by linarith : (a + 1) + (a + 1)⁻¹ = (b + 1) + (b + 1)⁻¹)
      field_simp [show a + 1 ≠ 0 by linarith, show b + 1 ≠ 0 by linarith] at h'
      linear_combination h'
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · exfalso; rcases hsgn with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
  rcases lt_or_gt_of_ne (hdom h1).2 with hx1 | hx1 <;>
    rcases lt_or_gt_of_ne (hdom h2).2 with hx2 | hx2 <;>
    rcases lt_or_gt_of_ne (hdom h3).2 with hx3 | hx3
  all_goals first | exact Or.inl (hinj_same_sign h1 h2 (by tauto)) |
    exact Or.inr (Or.inl (hinj_same_sign h1 h3 (by tauto))) |
    exact Or.inr (Or.inr (hinj_same_sign h2 h3 (by tauto)))

private lemma exists_nonreal_root_minpoly_one_four {y b : ℝ} (hy_eq : y ^ 3 - 4 * y - 1 = 0)
    (hb_pos : 0 < b) (hb_sum : b + b⁻¹ = y) {u : ℂ} (hu_eq : u = ((b⁻¹ ^ 2 - 1 : ℝ) : ℂ)) :
    ∃ w_rt : ℂ, Polynomial.aeval w_rt (minpoly ℚ u) = 0 ∧ w_rt.im ≠ 0 := by
  let gQ : ℚ[X] := (Polynomial.X + 2) ^ 2 * Polynomial.X ^ 4 - (Polynomial.X + 1) ^ 3
  let hW : ℚ[X] := Polynomial.X ^ 3 + Polynomial.C (-8 : ℚ) * Polynomial.X ^ 2 +
    Polynomial.C (16 : ℚ) * Polynomial.X + Polynomial.C (-1 : ℚ)
  let w₀ : ℂ := (u + 1) + (u + 1)⁻¹ + 2
  have hu1_ne : u + 1 ≠ 0 := by
    rw [hu_eq, show ((b⁻¹ ^ 2 - 1 : ℝ) : ℂ) + 1 = ((b⁻¹ ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hb_pos.ne'))
  have hw₀_eq : w₀ = ((y ^ 2 : ℝ) : ℂ) := by
    rw [show w₀ = ((b⁻¹ ^ 2 : ℝ) : ℂ) + ((b⁻¹ ^ 2 : ℝ) : ℂ)⁻¹ + 2 by
      dsimp only [w₀]; rw [hu_eq]; push_cast; ring]
    exact_mod_cast (by rw [← hb_sum]; field_simp [hb_pos.ne']; ring :
      b⁻¹ ^ 2 + (b⁻¹ ^ 2)⁻¹ + 2 = y ^ 2)
  have hw₀_mem : w₀ ∈ ℚ⟮u⟯ := by
    have hu1_mem : u + 1 ∈ ℚ⟮u⟯ :=
      add_mem (IntermediateField.mem_adjoin_simple_self ℚ u) (one_mem ℚ⟮u⟯)
    exact add_mem (add_mem hu1_mem (inv_mem hu1_mem)) (ofNat_mem ℚ⟮u⟯ 2)
  have hhW_monic : hW.Monic := by
    simpa [hW, add_assoc] using Polynomial.monic_X_pow_add
      (cubic_natDegree_eq_three (-8 : ℚ) 16 (-1)).2
  have hhW_irred : Irreducible hW :=
    irreducible_monic_cubic_of_no_int_root (-8) 16 (-1) fun n hn h0 ↦ by
      have : n.natAbs = 1 := Nat.dvd_one.mp (by simpa using Int.natAbs_dvd_natAbs.mpr hn)
      rcases (by omega : n = -1 ∨ n = 1) with rfl | rfl <;> norm_num at h0
  have hw₀_aeval : Polynomial.aeval w₀ hW = 0 := by
    rw [hw₀_eq]
    have hC : ((y : ℂ) ^ 2) ^ 3 - 8 * ((y : ℂ) ^ 2) ^ 2 + 16 * ((y : ℂ) ^ 2) - 1 = 0 := by
      exact_mod_cast (by linear_combination (y ^ 3 - 4 * y + 1) * hy_eq :
        (y ^ 2) ^ 3 - 8 * (y ^ 2) ^ 2 + 16 * (y ^ 2) - 1 = 0)
    simp only [hW, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]
    push_cast; linear_combination hC
  have hu_aeval : Polynomial.aeval u gQ = 0 := by
    have hrel : (u + 1) ^ 3 * (w₀ ^ 3 - 8 * w₀ ^ 2 + 16 * w₀ - 1) =
        (u + 2) ^ 2 * u ^ 4 - (u + 1) ^ 3 := by dsimp only [w₀]; field_simp [hu1_ne]; ring
    have hw₀_C : w₀ ^ 3 - 8 * w₀ ^ 2 + 16 * w₀ - 1 = 0 := by
      have h := hw₀_aeval
      simp only [hW, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]
        at h; push_cast at h; linear_combination h
    rw [hw₀_C, mul_zero] at hrel
    simpa only [gQ, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
      using hrel.symm
  have hu_int : IsIntegral ℚ u :=
    ⟨gQ * Polynomial.C gQ.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv (fun h0 ↦ by
      have hc := congrArg (fun f : ℚ[X] ↦ f.coeff 0) h0
      simp [gQ, Polynomial.coeff_zero_eq_eval_zero] at hc), by
      rw [Polynomial.eval₂_mul, ← Polynomial.aeval_def, hu_aeval, zero_mul]⟩
  have hdeg_ge : 3 ≤ (minpoly ℚ u).natDegree := by
    let wK : ℚ⟮u⟯ := ⟨w₀, hw₀_mem⟩
    have hwK_int : IsIntegral ℚ wK := ⟨hW, hhW_monic, by
      apply (algebraMap ℚ⟮u⟯ ℂ).injective; rw [map_zero]
      exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℚ⟮u⟯ ℂ) wK hW).symm.trans
        hw₀_aeval⟩
    have hmin_w : minpoly ℚ wK = hW := by
      rw [← minpoly.algebraMap_eq (A := ℚ) (B := ℚ⟮u⟯) (B' := ℂ) (algebraMap ℚ⟮u⟯ ℂ).injective wK]
      exact (minpoly.eq_of_irreducible_of_monic hhW_irred hw₀_aeval hhW_monic).symm
    have hdvd := minpoly.degree_dvd (K := ℚ) hwK_int
    rw [IntermediateField.adjoin.finrank hu_int, hmin_w,
      (cubic_natDegree_eq_three (-8 : ℚ) 16 (-1)).1] at hdvd
    exact Nat.le_of_dvd (minpoly.natDegree_pos hu_int) hdvd
  by_contra hnone; push Not at hnone
  let μ := minpoly ℚ u; let μℂ := μ.map (algebraMap ℚ ℂ)
  have hμℂ_card : 3 ≤ μℂ.roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup
        (Polynomial.nodup_roots (minpoly.irreducible hu_int).separable.map),
      ← (IsAlgClosed.splits μℂ).natDegree_eq_card_roots,
      (minpoly.monic hu_int).natDegree_map (algebraMap ℚ ℂ)]
    exact hdeg_ge
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < μℂ.roots.toFinset.card)
  obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hw₁]; omega : 0 < (μℂ.roots.toFinset.erase w₁).card)
  obtain ⟨w₃, hw₃⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hw₂, Finset.card_erase_of_mem hw₁]; omega :
    0 < ((μℂ.roots.toFinset.erase w₁).erase w₂).card)
  have hw₂_mem := Finset.erase_subset _ _ hw₂
  have hw₃_mem := Finset.erase_subset _ _ (Finset.erase_subset _ _ hw₃)
  have h_aeval (w_rt : ℂ) (hw_mem : w_rt ∈ μℂ.roots.toFinset) : Polynomial.aeval w_rt μ = 0 := by
    rw [← Polynomial.eval_map_algebraMap]
    exact (Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hu_int))).mp
      (Multiset.mem_toFinset.mp hw_mem)
  have hroot_real (w_rt : ℂ) (hw_mem : w_rt ∈ μℂ.roots.toFinset) :
      (w_rt.re + 2) ^ 2 * w_rt.re ^ 4 - (w_rt.re + 1) ^ 3 = 0 := by
    have haev := h_aeval w_rt hw_mem
    have hg_zero : Polynomial.aeval w_rt gQ = 0 := by
      obtain ⟨q', hq'⟩ := minpoly.dvd ℚ u hu_aeval; rw [hq', map_mul, haev, zero_mul]
    rw [← show (w_rt.re : ℂ) = w_rt from Complex.ext rfl (by simp [hnone w_rt haev])] at hg_zero
    simp only [gQ, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.aeval_X] at hg_zero; exact_mod_cast hg_zero
  have h_eq_of_re {a b : ℂ} (ha : a ∈ μℂ.roots.toFinset) (hb : b ∈ μℂ.roots.toFinset)
      (hre : a.re = b.re) : a = b :=
    Complex.ext hre ((hnone a (h_aeval a ha)).trans (hnone b (h_aeval b hb)).symm)
  rcases at_most_two_real_roots_g (hroot_real w₁ hw₁) (hroot_real w₂ hw₂_mem)
      (hroot_real w₃ hw₃_mem) with heq | heq | heq
  · exact (Finset.mem_erase.mp hw₂).1.symm (h_eq_of_re hw₁ hw₂_mem heq)
  · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hw₃).2).1.symm (h_eq_of_re hw₁ hw₃_mem heq)
  · exact (Finset.mem_erase.mp hw₃).1.symm (h_eq_of_re hw₂_mem hw₃_mem heq)

private lemma poly_one_four_factor_and_nonreal_conj :
    ∃ ω : Fin 4 → ℂ, Function.Injective ω ∧
      ((1 + Polynomial.X + Polynomial.X ^ 4 : ℝ[X]).map (algebraMap ℝ ℂ) =
        Polynomial.C 1 * ∏ i : Fin 4, (1 - Polynomial.C (ω i) * Polynomial.X) ^ 1) ∧
      (ω 0).im ≠ 0 ∧ (∀ q : ℚ, (ω 0).arg ≠ (q : ℝ) * Real.pi) ∧
      (∀ i : Fin 4, ω i ≠ ω 0 → ω i ≠ starRingEnd ℂ (ω 0) → ‖ω i‖ < ‖ω 0‖) := by
  obtain ⟨y, ⟨hy_gt, hy_lt⟩, hy_eq⟩ := exists_root_Ioo_of_neg_pos (f := fun y ↦ y ^ 3 - 4 * y - 1)
    (by norm_num : (2 : ℝ) ≤ 3) (by fun_prop) (by norm_num) (by norm_num)
  let a : ℝ := Real.sqrt y; have ha_sq : a ^ 2 = y := Real.sq_sqrt (by linarith)
  have hy4_pos : 0 < y ^ 2 - 4 := by nlinarith
  let b : ℝ := (y - Real.sqrt (y ^ 2 - 4)) / 2; let b_inv : ℝ := (y + Real.sqrt (y ^ 2 - 4)) / 2
  have hb_mul : b * b_inv = 1 := by
    dsimp only [b, b_inv]; have := Real.sq_sqrt hy4_pos.le; nlinarith
  have hb_pos : 0 < b := by
    dsimp only [b]; linarith [show Real.sqrt (y ^ 2 - 4) < y by
      nth_rw 2 [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ y)]
      exact Real.sqrt_lt_sqrt hy4_pos.le (by linarith)]
  have hb_inv_eq : b⁻¹ = b_inv := inv_eq_of_mul_eq_one_right hb_mul
  have hb_lt_binv : b < b⁻¹ := by
    rw [hb_inv_eq]; dsimp only [b, b_inv]; linarith [Real.sqrt_pos.mpr hy4_pos]
  have hb_sum : b + b⁻¹ = y := by rw [hb_inv_eq]; dsimp only [b, b_inv]; ring
  have hab_diff : a * (b⁻¹ - b) = 1 := by
    rw [show b⁻¹ - b = Real.sqrt (y ^ 2 - 4) by rw [hb_inv_eq]; dsimp only [b, b_inv]; ring]
    dsimp only [a]; rw [← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ y),
      show y * (y ^ 2 - 4) = 1 by linear_combination hy_eq, Real.sqrt_one]
  have ha2_lt_4b : a ^ 2 < 4 * b := by
    by_contra hge; have hle : 4 * b ≤ a ^ 2 := not_lt.mp hge
    let x₀ : ℝ := (-a + Real.sqrt (a ^ 2 - 4 * b)) / 2
    have hquad0 : x₀ ^ 2 + a * x₀ + b = 0 := by
      dsimp only [x₀]; have := Real.sq_sqrt (by linarith : 0 ≤ a ^ 2 - 4 * b); nlinarith
    have hfac_real : (x₀ ^ 2 + a * x₀ + b) * (x₀ ^ 2 - a * x₀ + b⁻¹) = x₀ ^ 4 + x₀ + 1 := by
      rw [show (x₀ ^ 2 + a * x₀ + b) * (x₀ ^ 2 - a * x₀ + b⁻¹) =
          x₀ ^ 4 + (b + b⁻¹ - a ^ 2) * x₀ ^ 2 + a * (b⁻¹ - b) * x₀ + b * b⁻¹ by ring,
        hb_sum, ha_sq, sub_self, zero_mul, add_zero, hab_diff, one_mul, hb_inv_eq, hb_mul]
    rw [hquad0, zero_mul] at hfac_real; exact (poly_one_four_pos_on_real x₀).ne' hfac_real.symm
  obtain ⟨z, hz_im, hz_sum, hz_prod, hz_norm_sq, hz_fac⟩ :=
    complex_quadratic_conj_factor (b := a) (c := b) ha2_lt_4b
  obtain ⟨w, hw_im, _, _, hw_norm_sq, hw_fac⟩ :=
    complex_quadratic_conj_factor (b := -a) (c := b⁻¹) (by rw [neg_sq, ha_sq, ← hb_sum]; linarith)
  have hz_ne : z ≠ 0 := fun h0 ↦ hz_im.ne' (by rw [h0, Complex.zero_im])
  have hnorm_lt : ‖w⁻¹‖ < ‖z⁻¹‖ := by
    have hzw : ‖z‖ < ‖w‖ := by nlinarith [norm_nonneg z, norm_nonneg w]
    rw [norm_inv, norm_inv]; exact inv_strictAnti₀ (norm_pos_iff.mpr hz_ne) hzw
  let ω : Fin 4 → ℂ := ![z⁻¹, (starRingEnd ℂ z)⁻¹, w⁻¹, (starRingEnd ℂ w)⁻¹]
  have hω_inj : Function.Injective ω := by
    intro i j hij; have hinv := @inv_injective ℂ _
    fin_cases i <;> fin_cases j <;> simp only [ω] at hij
    all_goals first | rfl |
      (have h := congrArg Complex.im (hinv hij); simp at h; linarith) |
      (have h := congrArg (fun x : ℂ ↦ ‖x‖ ^ 2) (hinv hij)
       simp [hz_norm_sq, hw_norm_sq] at h; linarith)
  have hp_eq : (1 + Polynomial.X + Polynomial.X ^ 4 : ℝ[X]).map (algebraMap ℝ ℂ) =
      Polynomial.C 1 * ∏ i : Fin 4, (1 - Polynomial.C (ω i) * Polynomial.X) ^ 1 := by
    rw [Fin.prod_univ_four]; simp only [pow_one, map_one, one_mul, ω, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val,
      ← mul_assoc _ _ (1 - Polynomial.C (starRingEnd ℂ w)⁻¹ * Polynomial.X)]
    rw [mul_assoc _ (1 - Polynomial.C w⁻¹ * Polynomial.X), hz_fac, hw_fac,
      show ((-a / b⁻¹ : ℝ)) = -a * b by rw [div_inv_eq_mul], show ((b⁻¹⁻¹ : ℝ)) = b from inv_inv b,
      show (1 + Polynomial.X + Polynomial.X ^ 4 : ℝ[X]).map (algebraMap ℝ ℂ) =
        1 + Polynomial.X + Polynomial.X ^ 4 by simp]
    rw [show (1 + Polynomial.C ((a / b : ℝ) : ℂ) * Polynomial.X +
          Polynomial.C ((b⁻¹ : ℝ) : ℂ) * Polynomial.X ^ 2) *
        (1 + Polynomial.C ((-a * b : ℝ) : ℂ) * Polynomial.X +
          Polynomial.C ((b : ℝ) : ℂ) * Polynomial.X ^ 2) =
      1 + Polynomial.C ((a / b - a * b : ℝ) : ℂ) * Polynomial.X +
        Polynomial.C ((b⁻¹ + b - (a / b) * (a * b) : ℝ) : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C ((b⁻¹ * (-a * b) + (a / b) * b : ℝ) : ℂ) * Polynomial.X ^ 3 +
        Polynomial.C ((b⁻¹ * b : ℝ) : ℂ) * Polynomial.X ^ 4 by
      push_cast; simp only [map_add, map_sub, map_mul, map_neg]; ring]
    rw [show (((a / b - a * b : ℝ) : ℂ)) = 1 by
        exact_mod_cast (show a / b - a * b = 1 by rw [div_eq_mul_inv, ← mul_sub]; exact hab_diff),
      show (((b⁻¹ + b - (a / b) * (a * b) : ℝ) : ℂ)) = 0 by
        exact_mod_cast (show b⁻¹ + b - (a / b) * (a * b) = 0 by
          rw [add_comm b⁻¹ b, hb_sum, show (a / b) * (a * b) = a ^ 2 by field_simp [hb_pos.ne'],
            ha_sq, sub_self]),
      show (((b⁻¹ * (-a * b) + (a / b) * b : ℝ) : ℂ)) = 0 by
        exact_mod_cast (show b⁻¹ * (-a * b) + (a / b) * b = 0 by field_simp [hb_pos.ne']; ring),
      show (((b⁻¹ * b : ℝ) : ℂ)) = 1 by
        exact_mod_cast (show b⁻¹ * b = 1 by rw [mul_comm, hb_inv_eq, hb_mul])]
    simp
  let ξ : ℂ := starRingEnd ℂ z / z; let u := ξ + ξ⁻¹
  have hu_eq : u = ((b⁻¹ ^ 2 - 1 : ℝ) : ℂ) := by
    dsimp only [u, ξ]; rw [conj_div_add_inv_eq hz_ne, hz_sum, hz_prod]
    have ha2 : (a : ℂ) ^ 2 = (y : ℂ) := by exact_mod_cast ha_sq
    rw [show (-(a : ℂ)) ^ 2 - 2 * (b : ℂ) = ((y - 2 * b : ℝ) : ℂ) by
        rw [neg_sq, ha2]; push_cast; ring,
      div_eq_iff (Complex.ofReal_ne_zero.mpr hb_pos.ne')]
    exact_mod_cast (by rw [← hb_sum]; field_simp [hb_pos.ne']; ring :
      y - 2 * b = (b⁻¹ ^ 2 - 1) * b)
  obtain ⟨w_rt, hw_rt_aeval, hw_rt_im⟩ :=
    exists_nonreal_root_minpoly_one_four hy_eq hb_pos hb_sum hu_eq
  refine ⟨ω, hω_inj, hp_eq, (inv_im_neg_of_im_pos hz_im).ne,
    arg_ne_rat_mul_pi_of_inv_conj_not_pow hz_ne
      (not_pow_eq_one_of_add_inv_isRoot_of_all_real hw_rt_aeval hw_rt_im), fun i hi0 hi1 ↦ ?_⟩
  fin_cases i
  · exact absurd rfl hi0
  · exact absurd (by simp [ω]) hi1
  · exact hnorm_lt
  · simpa [ω, norm_inv, Complex.norm_conj] using hnorm_lt

/-- For `A = {1, 4}`, the real sign sequence `n ↦ Real.sign (altMomentSum {1, 4} 0 n : ℝ)` is
not eventually periodic. -/
theorem not_isEventuallyPeriodic_sign_altMomentSum_one_four :
    ¬ IsEventuallyPeriodic (fun n ↦ Real.sign (altMomentSum ({1, 4} : Set ℕ) 0 n : ℝ)) := by
  obtain ⟨ω, hω_inj, hp_eq, hω0_im, hω0_arg, hmax⟩ := poly_one_four_factor_and_nonreal_conj
  let p : ℝ[X] := 1 + Polynomial.X + Polynomial.X ^ 4
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun f : ℝ[X] ↦ f.coeff 0) h0; simp [p] at hc
  exact not_isEventuallyPeriodic_sign_inv_poly hp_ne hω_inj (fun _ ↦ le_rfl) hp_eq hω0_im
    hω0_arg hmax (by
      rw [show (p : ℝ⟦X⟧) = 1 + charSeries ℝ ({1, 4} : Set ℕ) by
        ext m; rcases m with _ | _ | _ | _ | _ | m <;>
          simp [p, coeff_charSeries, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]]
      exact altMomentSum_series_eq_one {1, 4})

/-- For `A = {1, 4}`, the integer sign sequence `n ↦ Int.sign (altMomentSum {1, 4} 0 n)` is
not eventually periodic. -/
theorem not_isEventuallyPeriodic_intSign_altMomentSum_one_four :
    ¬ IsEventuallyPeriodic (fun n ↦ Int.sign (altMomentSum ({1, 4} : Set ℕ) 0 n)) :=
  not_isEventuallyPeriodic_intSign_of_realSign not_isEventuallyPeriodic_sign_altMomentSum_one_four

/-- Counterexample showing that `[ℚ⟮ζ⟯ : ℚ] ≤ 12` and `ζ ^ 12 ≠ 1` do not rule out `ζ` being a
root of unity: for `ζ = exp (2πi / 5)`, we have `‖ζ‖ = 1`, `ζ.im ≠ 0`,
`Module.finrank ℚ ℚ⟮ζ⟯ ≤ 12` (in fact `4`), `ζ ^ 12 ≠ 1`, and yet `ζ ^ 5 = 1`. -/
theorem cyclotomic_five_root_counterexample_for_deg_le_twelve :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
    ‖ζ‖ = 1 ∧ ζ.im ≠ 0 ∧ Module.finrank ℚ ℚ⟮ζ⟯ ≤ 12 ∧ ζ ^ 12 ≠ 1 ∧ ζ ^ 5 = 1 := by
  intro ζ
  have hζ_arg : ζ = Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [ζ]; push_cast; ring_nf
  have hpow5 : ζ ^ 5 = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; push_cast
    rw [show (5 : ℂ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I
  refine ⟨by rw [hζ_arg]; exact Complex.norm_exp_ofReal_mul_I _,
    by rw [hζ_arg, Complex.exp_ofReal_mul_I_im]
       exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne',
    by have hprim : IsPrimitiveRoot ζ 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
       have hint : IsIntegral ℚ ζ := ⟨Polynomial.X ^ 5 - 1,
         Polynomial.monic_X_pow_sub_C 1 (by decide), by simp [hpow5]⟩
       rw [IntermediateField.adjoin.finrank hint,
         (Polynomial.cyclotomic_eq_minpoly_rat hprim (by decide)).symm,
         Polynomial.natDegree_cyclotomic]; decide,
    fun h12 ↦ ?_, hpow5⟩
  have h2 : ζ ^ 2 = 1 := by
    calc ζ ^ 2 = ζ ^ 2 * (ζ ^ 5) ^ 2 := by rw [hpow5, one_pow, mul_one]
      _ = ζ ^ 12 := by ring
      _ = 1 := h12
  have h2_im : (ζ ^ 2).im = Real.sin (4 * Real.pi / 5) := by
    rw [show ζ ^ 2 = Complex.exp (((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]; push_cast; ring_nf, Complex.exp_ofReal_mul_I_im]
  linarith [Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos] :
    4 * Real.pi / 5 < Real.pi), show (ζ ^ 2).im = 0 by rw [h2, Complex.one_im]]

end CorollaryThreeTen

end Papers.arxiv_2401_17386.Combinatorics
