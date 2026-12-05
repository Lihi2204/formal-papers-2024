module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Jacek Miȩkisz, "On
   non-stability of one-dimensional non-periodic ground states", arXiv:2401.11594 (v1),
   https://arxiv.org/abs/2401.11594. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11594.Defs
public import Papers.arxiv_2401_11594.StrictBoundary
public import Papers.arxiv_2401_11594.Toeplitz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Instability of the Toeplitz Period-Doubling Ground State (Theorem 3.1)

This module formalizes the instability proof and Theorem 3.1 (`main.tex:201–246`) of Głodkowski
and Miękisz (`arXiv:2401.11594v1`), proved under standard Lean axioms:

* power-law tail energy bounds (equations (3.1)–(3.2), `toeplitzTailEnergy`,
  `toeplitzTailEnergy_lt_add`, `toeplitzTailEnergy_lt`, `toeplitzTailEnergy_four_pow_lt`,
  `two_mul_sum_Icc_inv_mul_four_pow_lt`, `two_mul_sum_Icc_toeplitzTailEnergy_lt`),
* the cancellation lemma showing that the Toeplitz patch excitation `Y` agrees with
  `toeplitzConfig` at every site of sublattice level `≤ 2 * n₀`
  (`patchExcitation_toeplitzConfig_eq_of_level_le`),
* the exact two-body interaction energy bound `twoBodyPatchEnergyDiff_toeplitzConfig_le` by
  `toeplitzPatchEnergyBound`, together with its $O(L^{2 - \alpha} / 4^{n_0})$ upper bound
  for $1 < \alpha < 2$ (`toeplitzPatchEnergyBound_lt`, `twoBodyPatchEnergyDiff_toeplitzConfig_lt`),
* minimal scale threshold selection `toeplitzThreshold` (equations (3.3)–(3.4),
  `toeplitzThreshold_spec`, `toeplitzThreshold_lt_logb`, `exists_toeplitz_threshold_excess`),
* Theorem 3.1 (`toeplitz_instability` and `toeplitz_instability_relativeHamiltonian`), proving
  instability of the Toeplitz ground state for all $\alpha > 1$ and all chemical potentials
  $\mu > 0$ favoring the presence of particles.

## Main declarations

* `Papers.arxiv_2401_11594.toeplitzTailEnergy`
* `Papers.arxiv_2401_11594.toeplitzTailEnergy_lt_add`
* `Papers.arxiv_2401_11594.toeplitzTailEnergy_lt`
* `Papers.arxiv_2401_11594.toeplitzTailEnergy_four_pow_lt`
* `Papers.arxiv_2401_11594.two_mul_sum_Icc_toeplitzTailEnergy_lt`
* `Papers.arxiv_2401_11594.patchExcitation_toeplitzConfig_eq_of_level_le`
* `Papers.arxiv_2401_11594.toeplitzPatchEnergyBound`
* `Papers.arxiv_2401_11594.twoBodyPatchEnergyDiff_toeplitzConfig_le`
* `Papers.arxiv_2401_11594.toeplitzPatchEnergyBound_lt`
* `Papers.arxiv_2401_11594.twoBodyPatchEnergyDiff_toeplitzConfig_lt`
* `Papers.arxiv_2401_11594.toeplitzThreshold`
* `Papers.arxiv_2401_11594.toeplitzThreshold_lt_logb`
* `Papers.arxiv_2401_11594.toeplitzRelativeHamiltonian`
* `Papers.arxiv_2401_11594.toeplitz_instability_relativeHamiltonian`
* `Papers.arxiv_2401_11594.toeplitz_instability`

## Source correspondence

* `main.tex`, Section 3, lines 201–246 (Theorem 3.1 and
  equations (3.1)–(3.4)).
-/

public section

namespace Papers.arxiv_2401_11594

open Filter Topology

/-! ### Section 3.1: Power-Law Tail Energy Bounds (Equations (3.1)–(3.2)) -/

/-- Power-law tail energy $\sum_{k=m}^\infty \frac{1}{k^\alpha} = \sum_{k=0}^\infty
\frac{1}{(m + k)^\alpha}$ for distance offset `m` (`main.tex:216–218`, equation (3.1)). -/
noncomputable def toeplitzTailEnergy (α : ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / ((m + k : ℕ) : ℝ) ^ α

theorem toeplitzTailEnergy_def (α : ℝ) (m : ℕ) :
    toeplitzTailEnergy α m = ∑' k : ℕ, 1 / ((m + k : ℕ) : ℝ) ^ α := by
  rfl

theorem toeplitzTailEnergy_nonneg (α : ℝ) (m : ℕ) : 0 ≤ toeplitzTailEnergy α m := by
  rw [toeplitzTailEnergy_def]
  exact tsum_nonneg fun _ ↦ by positivity

/-- For $\alpha > 1$, `toeplitzTailEnergy α m` is antitone on $m \ge 1$. -/
theorem toeplitzTailEnergy_antitone {α : ℝ} (hα : 1 < α) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂) :
    toeplitzTailEnergy α m₂ ≤ toeplitzTailEnergy α m₁ := by
  rw [toeplitzTailEnergy_def, toeplitzTailEnergy_def]
  refine (summable_longRangeBoundaryTerm hα (hm₁.trans hle)).tsum_le_tsum ?_
    (summable_longRangeBoundaryTerm hα hm₁)
  intro k
  have hpos : (0 : ℝ) < ((m₁ + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((m₁ + k : ℕ) : ℝ) ≤ ((m₂ + k : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hrpow : ((m₁ + k : ℕ) : ℝ) ^ α ≤ ((m₂ + k : ℕ) : ℝ) ^ α :=
    Real.rpow_le_rpow hpos.le hcast (by linarith)
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos α) hrpow

/-- For $1 < \alpha_1 \le \alpha_2$ and $m \ge 1$,
`toeplitzTailEnergy α₂ m ≤ toeplitzTailEnergy α₁ m`. -/
theorem toeplitzTailEnergy_anti_exponent {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα : α₁ ≤ α₂)
    {m : ℕ} (hm : 1 ≤ m) :
    toeplitzTailEnergy α₂ m ≤ toeplitzTailEnergy α₁ m := by
  rw [toeplitzTailEnergy_def, toeplitzTailEnergy_def]
  refine (summable_longRangeBoundaryTerm (hα₁.trans_le hα) hm).tsum_le_tsum ?_
    (summable_longRangeBoundaryTerm hα₁ hm)
  intro k
  have hge : (1 : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + k)
  have hpos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by linarith
  have hrpow : ((m + k : ℕ) : ℝ) ^ α₁ ≤ ((m + k : ℕ) : ℝ) ^ α₂ :=
    Real.rpow_le_rpow_of_exponent_le hge hα
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos α₁) hrpow

/-- Sharp tail series bound for all $\alpha > 1$ and $m \ge 1$:
$$\sum_{k=m}^\infty \frac{1}{k^\alpha} < \frac{1}{m^\alpha} +
\frac{1}{(\alpha - 1) m^{\alpha - 1}}.$$ -/
theorem toeplitzTailEnergy_lt_add {α : ℝ} (hα : 1 < α) {m : ℕ} (hm : 1 ≤ m) :
    toeplitzTailEnergy α m < 1 / (m : ℝ) ^ α + 1 / ((α - 1) * (m : ℝ) ^ (α - 1)) := by
  rw [toeplitzTailEnergy_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrew : (m : ℝ) ^ (1 - α) / (α - 1) = 1 / ((α - 1) * (m : ℝ) ^ (α - 1)) := by
    have hrpow : (m : ℝ) ^ (1 - α) = ((m : ℝ) ^ (α - 1))⁻¹ := by
      rw [← Real.rpow_neg hm_pos.le, show -(α - 1) = 1 - α by ring]
    rw [hrpow, one_div, mul_inv, div_eq_mul_inv, mul_comm]
  linarith [tsum_longRangeBoundaryTerm_lt hα hm]

/-- Equation (3.1) (`main.tex:216–218`) under the sharp condition $\alpha - 1 \le m$: for
$\alpha > 1$ and $m \ge 1$ with $\alpha - 1 \le m$,
$$\sum_{k=m}^\infty \frac{1}{k^\alpha} < \frac{2}{(\alpha - 1) m^{\alpha - 1}}.$$ -/
theorem toeplitzTailEnergy_lt_of_sub_one_le {α : ℝ} (hα : 1 < α) {m : ℕ} (hm : 1 ≤ m)
    (hαm : α - 1 ≤ (m : ℝ)) :
    toeplitzTailEnergy α m < 2 / ((α - 1) * (m : ℝ) ^ (α - 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hα_pos : 0 < α - 1 := by linarith
  have hsplit : (m : ℝ) ^ α = (m : ℝ) * (m : ℝ) ^ (α - 1) := by
    rw [← Real.rpow_one_add' hm_pos.le (by linarith)]
    congr 1; ring
  have hle : 1 / (m : ℝ) ^ α ≤ 1 / ((α - 1) * (m : ℝ) ^ (α - 1)) := by
    rw [hsplit]
    have hmul : (α - 1) * (m : ℝ) ^ (α - 1) ≤ (m : ℝ) * (m : ℝ) ^ (α - 1) :=
      mul_le_mul_of_nonneg_right hαm (Real.rpow_nonneg hm_pos.le _)
    exact one_div_le_one_div_of_le (mul_pos hα_pos (Real.rpow_pos_of_pos hm_pos _)) hmul
  have hadd := toeplitzTailEnergy_lt_add hα hm
  have htwo : 1 / ((α - 1) * (m : ℝ) ^ (α - 1)) + 1 / ((α - 1) * (m : ℝ) ^ (α - 1)) =
      2 / ((α - 1) * (m : ℝ) ^ (α - 1)) := by ring
  linarith

/-- Equation (3.1) (`main.tex:216–218`): for $1 < \alpha < 2$ and $m \ge 1$,
$$\sum_{k=m}^\infty \frac{1}{k^\alpha} < \frac{2}{(\alpha - 1) m^{\alpha - 1}}.$$ -/
theorem toeplitzTailEnergy_lt {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {m : ℕ} (hm : 1 ≤ m) :
    toeplitzTailEnergy α m < 2 / ((α - 1) * (m : ℝ) ^ (α - 1)) :=
  toeplitzTailEnergy_lt_of_sub_one_le hα1 hm (by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    linarith)

/-- Equation (3.1) (`main.tex:216–218`) evaluated at $m = 4^n$: for $1 < \alpha < 2$ and all
$n \in \mathbb{N}$,
$$\sum_{k=4^n}^\infty \frac{1}{k^\alpha} < \frac{2}{(\alpha - 1) (4^n)^{\alpha - 1}}.$$ -/
theorem toeplitzTailEnergy_four_pow_lt {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (n : ℕ) :
    toeplitzTailEnergy α (4 ^ n) < 2 / ((α - 1) * ((4 : ℝ) ^ n) ^ (α - 1)) := by
  have h4 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  simpa using toeplitzTailEnergy_lt hα1 hα2 h4

private theorem rpow_step_between_one_two {α r : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hr : 0 ≤ r) :
    1 / (r + 1) ^ (α - 1) < ((r + 1) ^ (2 - α) - r ^ (2 - α)) / (2 - α) := by
  have h2α_pos : 0 < 2 - α := by linarith
  have h2α_ne : 2 - α ≠ 0 := h2α_pos.ne'
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (2 - α) / (2 - α)) (Set.Icc r (r + 1)) :=
    ((Real.continuous_rpow_const h2α_pos.le).div_const (2 - α)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo r (r + 1),
      HasDerivAt (fun t : ℝ ↦ t ^ (2 - α) / (2 - α)) (x ^ (1 - α)) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hd := (Real.hasDerivAt_rpow_const (p := 2 - α) (Or.inl hx_pos.ne')).div_const (2 - α)
    rwa [show 2 - α - 1 = 1 - α by ring, mul_div_cancel_left₀ _ h2α_ne] at hd
  rcases exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (2 - α) / (2 - α)) (fun x ↦ x ^ (1 - α))
      (by linarith : r < r + 1) hcont hderiv with ⟨c, hc, hslope⟩
  rw [add_sub_cancel_left, div_one, ← sub_div] at hslope
  have hc_pos : 0 < c := by linarith [hc.1]
  rw [← hslope, one_div, show c ^ (1 - α) = (c ^ (α - 1))⁻¹ by
    rw [← Real.rpow_neg hc_pos.le, show -(α - 1) = 1 - α by ring]]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hc_pos (α - 1))
    (Real.rpow_lt_rpow hc_pos.le hc.2 (by linarith))

/-- Integral comparison bound for $\sum_{k=1}^M k^{1 - \alpha}$ when $1 < \alpha < 2$ and
$M \ge 1$:
$$\sum_{k=1}^M \frac{1}{k^{\alpha - 1}} < \frac{M^{2 - \alpha}}{2 - \alpha}.$$ -/
theorem sum_Icc_inv_rpow_sub_one_lt {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, 1 / (k : ℝ) ^ (α - 1) < (M : ℝ) ^ (2 - α) / (2 - α) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction m with
  | zero =>
    have hstep := rpow_step_between_one_two hα1 hα2 (r := 0) le_rfl
    have hzero : (0 : ℝ) ^ (2 - α) = 0 := Real.zero_rpow (by linarith)
    simpa [hzero] using hstep
  | succ m ih =>
    have ih' := ih (by omega)
    have hIcc : Finset.Icc 1 (1 + (m + 1)) = insert (1 + m + 1) (Finset.Icc 1 (1 + m)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep := rpow_step_between_one_two hα1 hα2 (r := ((1 + m : ℕ) : ℝ)) (Nat.cast_nonneg _)
    have hcast1 : ((1 + m + 1 : ℕ) : ℝ) = ((1 + m : ℕ) : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((1 + (m + 1) : ℕ) : ℝ) = ((1 + m : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast1, hcast2]
    rw [sub_div] at hstep
    linarith

/-- Equation (3.2) power-sum bound (`main.tex:222–226`): for $1 < \alpha < 2$, $M \ge 1$, and
$n \in \mathbb{N}$,
$$2 \sum_{k=1}^M \frac{1}{(k \cdot 4^n)^{\alpha - 1}} <
\frac{2 (M \cdot 4^n)^{2 - \alpha}}{(2 - \alpha) 4^n}.$$ -/
theorem two_mul_sum_Icc_inv_mul_four_pow_lt {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 M, 1 / ((k * 4 ^ n : ℕ) : ℝ) ^ (α - 1) <
      2 * ((M * 4 ^ n : ℕ) : ℝ) ^ (2 - α) / ((2 - α) * (4 : ℝ) ^ n) := by
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hsum_eq : ∑ k ∈ Finset.Icc 1 M, 1 / ((k * 4 ^ n : ℕ) : ℝ) ^ (α - 1) =
      (1 / ((4 : ℝ) ^ n) ^ (α - 1)) * ∑ k ∈ Finset.Icc 1 M, 1 / (k : ℝ) ^ (α - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.mul_rpow (Nat.cast_nonneg k) h4_pos.le]
    ring
  rw [hsum_eq]
  have hbase := sum_Icc_inv_rpow_sub_one_lt hα1 hα2 hM
  have hfactor_pos : 0 < 2 * (1 / ((4 : ℝ) ^ n) ^ (α - 1)) := by positivity
  have hmul : 2 * (1 / ((4 : ℝ) ^ n) ^ (α - 1)) * ∑ k ∈ Finset.Icc 1 M, 1 / (k : ℝ) ^ (α - 1) <
      2 * (1 / ((4 : ℝ) ^ n) ^ (α - 1)) * ((M : ℝ) ^ (2 - α) / (2 - α)) :=
    mul_lt_mul_of_pos_left hbase hfactor_pos
  have hrew : 2 * (1 / ((4 : ℝ) ^ n) ^ (α - 1)) * ((M : ℝ) ^ (2 - α) / (2 - α)) =
      2 * ((M * 4 ^ n : ℕ) : ℝ) ^ (2 - α) / ((2 - α) * (4 : ℝ) ^ n) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.mul_rpow (Nat.cast_nonneg M) h4_pos.le]
    have hexp : ((4 : ℝ) ^ n) ^ (2 - α) * ((4 : ℝ) ^ n) ^ (α - 1) = (4 : ℝ) ^ n := by
      rw [← Real.rpow_add h4_pos, show (2 - α) + (α - 1) = 1 by ring, Real.rpow_one]
    have hne1 : ((4 : ℝ) ^ n) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos h4_pos _).ne'
    have hne2 : (2 - α) ≠ 0 := by linarith
    have hne3 : (4 : ℝ) ^ n ≠ 0 := h4_pos.ne'
    field_simp [hne1, hne2, hne3]
    rw [mul_comm, hexp]
  linarith

/-- Equation (3.2) full tail-sum bound (`main.tex:222–226`): for $1 < \alpha < 2$, $M \ge 1$, and
$n \in \mathbb{N}$,
$$2 \sum_{k=1}^M \mathrm{toeplitzTailEnergy}(\alpha, k \cdot 4^n) <
\frac{4 (M \cdot 4^n)^{2 - \alpha}}{(\alpha - 1)(2 - \alpha) 4^n}.$$ -/
theorem two_mul_sum_Icc_toeplitzTailEnergy_lt {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 M, toeplitzTailEnergy α (k * 4 ^ n) <
      4 * ((M * 4 ^ n : ℕ) : ℝ) ^ (2 - α) / ((α - 1) * (2 - α) * (4 : ℝ) ^ n) := by
  have hnonempty : (Finset.Icc 1 M).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
  have hsum_lt : ∑ k ∈ Finset.Icc 1 M, toeplitzTailEnergy α (k * 4 ^ n) <
      ∑ k ∈ Finset.Icc 1 M, 2 / ((α - 1) * ((k * 4 ^ n : ℕ) : ℝ) ^ (α - 1)) := by
    refine Finset.sum_lt_sum_of_nonempty hnonempty fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h4 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
    exact toeplitzTailEnergy_lt hα1 hα2 (Nat.mul_pos hk1 h4)
  have hfactor : ∑ k ∈ Finset.Icc 1 M, 2 / ((α - 1) * ((k * 4 ^ n : ℕ) : ℝ) ^ (α - 1)) =
      (1 / (α - 1)) * (2 * ∑ k ∈ Finset.Icc 1 M, 1 / ((k * 4 ^ n : ℕ) : ℝ) ^ (α - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_mul_eq_div_div]
    ring
  have hstep := two_mul_sum_Icc_inv_mul_four_pow_lt hα1 hα2 hM n
  have hα_pos : 0 < 1 / (α - 1) := div_pos one_pos (by linarith)
  have hbound : 2 * ∑ k ∈ Finset.Icc 1 M, toeplitzTailEnergy α (k * 4 ^ n) <
      2 * ((1 / (α - 1)) *
        (2 * ((M * 4 ^ n : ℕ) : ℝ) ^ (2 - α) / ((2 - α) * (4 : ℝ) ^ n))) := by
    have h1 : 2 * ∑ k ∈ Finset.Icc 1 M, toeplitzTailEnergy α (k * 4 ^ n) <
        2 * ∑ k ∈ Finset.Icc 1 M, 2 / ((α - 1) * ((k * 4 ^ n : ℕ) : ℝ) ^ (α - 1)) :=
      mul_lt_mul_of_pos_left hsum_lt two_pos
    rw [hfactor] at h1
    have h2 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hstep hα_pos) two_pos
    exact h1.trans h2
  refine hbound.trans_eq ?_
  have hne1 : α - 1 ≠ 0 := by linarith
  have hne2 : 2 - α ≠ 0 := by linarith
  have hne3 : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3]
  ring

/-! ### Section 3.2: Cancellation Lemma and Exact Two-Body Energy Bound -/

/-- Key cancellation lemma (`main.tex:210–211`): for $n_0 \le K$, the patch excitation
$Y = \mathrm{patchExcitation}\ \mathrm{toeplitzConfig}\ (\mathrm{toeplitzShift}\ K\ n_0)\ 0\
(\mathrm{toeplitzSegmentLength}\ K)$ agrees with `toeplitzConfig` at every site $i \in \mathbb{Z}$
whose sublattice level satisfies `toeplitzLevel i ≤ 2 * n₀`. -/
theorem patchExcitation_toeplitzConfig_eq_of_level_le {K n₀ : ℕ} (hn₀ : n₀ ≤ K) {i : ℤ}
    (hlev : toeplitzLevel i ≤ 2 * n₀) :
    patchExcitation toeplitzConfig (toeplitzShift K n₀) 0 (toeplitzSegmentLength K) i =
      toeplitzConfig i := by
  set a := toeplitzShift K n₀
  set L := toeplitzSegmentLength K
  by_cases hmem : a ≤ i ∧ i < a + (L : ℤ)
  · rw [patchExcitation_of_mem toeplitzConfig a 0 L hmem.1 hmem.2, zero_add,
      toeplitzConfig_def, toeplitzConfig_def]
    have hpow : (2 : ℤ) ^ (2 * n₀) = (4 ^ n₀ : ℤ) := by
      calc (2 : ℤ) ^ (2 * n₀) = ((2 ^ 2 : ℤ) ^ n₀) := by rw [pow_mul]
        _ = (4 ^ n₀ : ℤ) := by norm_num
    have hdvd : (2 : ℤ) ^ (2 * n₀) ∣ -a := by
      rw [hpow]
      exact (four_pow_dvd_toeplitzShift hn₀).neg_right
    have hlevel := toeplitzLevel_add_of_dvd hlev hdvd
    rw [show i + -a = i - a by ring] at hlevel
    rw [hlevel]
  · exact patchExcitation_of_not_mem toeplitzConfig a 0 L hmem

private noncomputable def tailIndicator (α : ℝ) (d r : ℕ) : ℝ :=
  if d ≤ r then 1 / (r : ℝ) ^ α else 0

private theorem tailIndicator_nonneg (α : ℝ) (d r : ℕ) : 0 ≤ tailIndicator α d r := by
  unfold tailIndicator
  split_ifs
  · positivity
  · exact le_rfl

private theorem summable_tailIndicator {α : ℝ} (hα : 1 < α) (d : ℕ) :
    Summable (fun k : ℕ ↦ tailIndicator α d (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ tailIndicator_nonneg α d (k + 1)) ?_
    (summable_longRangeBoundaryTerm hα (le_refl 1))
  intro k
  unfold tailIndicator
  split_ifs
  · rw [show (1 + k : ℕ) = k + 1 by omega]
  · positivity

private theorem tsum_tailIndicator {α : ℝ} (hα : 1 < α) {d : ℕ} (hd : 1 ≤ d) :
    (∑' k : ℕ, tailIndicator α d (k + 1)) = toeplitzTailEnergy α d := by
  have hsum := summable_tailIndicator hα d
  rw [← hsum.sum_add_tsum_nat_add (d - 1)]
  have hzero : ∑ k ∈ Finset.range (d - 1), tailIndicator α d (k + 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : k < d - 1 := Finset.mem_range.mp hk
    unfold tailIndicator
    rw [ite_eq_right_iff.mpr (by omega)]
  rw [hzero, zero_add, toeplitzTailEnergy_def]
  congr 1; ext k
  unfold tailIndicator
  have hge : d ≤ k + (d - 1) + 1 := by omega
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hge).elim), show k + (d - 1) + 1 = d + k by omega]

private theorem two_mul_lt_toeplitzLevel_iff_dvd (n₀ : ℕ) (x : ℤ) :
    2 * n₀ < toeplitzLevel x ↔ (4 ^ n₀ : ℤ) ∣ 3 * x + 2 := by
  have hne : (3 * x + 2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have hpow : ((4 ^ n₀ : ℤ)).natAbs = 2 ^ (2 * n₀) := by
    have hnat : 4 ^ n₀ = 2 ^ (2 * n₀) := by
      calc 4 ^ n₀ = (2 ^ 2) ^ n₀ := by rfl
        _ = 2 ^ (2 * n₀) := by rw [← pow_mul]
    simpa [Int.natAbs_pow] using hnat
  rw [toeplitzLevel_def, ← Int.natAbs_dvd_natAbs, hpow,
    Nat.pow_dvd_iff_le_multiplicity (by decide) hne, ← Nat.padicValNat_def]
  omega

private theorem four_pow_dvd_of_dvd_three_mul' {k : ℕ} {x : ℤ}
    (h : (4 ^ k : ℤ) ∣ 3 * x) : (4 ^ k : ℤ) ∣ x := by
  have hcop : IsCoprime (4 ^ k : ℤ) 3 := by
    have h43 : IsCoprime (4 : ℤ) 3 := ⟨1, -1, by norm_num⟩
    exact h43.pow_left
  exact hcop.dvd_of_dvd_mul_left h

private theorem four_pow_mod_three (t : ℕ) : 4 ^ t % 3 = 1 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem toeplitzHighLevel_finset_eq {K n₀ : ℕ} (hn₀ : n₀ ≤ K) :
    (Finset.Ico (toeplitzShift K n₀) (toeplitzShift K n₀ + (toeplitzSegmentLength K : ℤ))).filter
      (fun i : ℤ ↦ 2 * n₀ < toeplitzLevel i) =
    (Finset.range ((4 ^ (K + 1 - n₀) - 1) / 3)).image
      (fun m : ℕ ↦ toeplitzShift K n₀ + ((toeplitzOffset n₀ + m * 4 ^ n₀ : ℕ) : ℤ)) := by
  set a := toeplitzShift K n₀
  set L := toeplitzSegmentLength K
  set M := (4 ^ (K + 1 - n₀) - 1) / 3
  have hpow_n0_pos : 1 ≤ 4 ^ n₀ := Nat.one_le_pow n₀ 4 (by decide)
  have hpow_diff_pos : 1 ≤ 4 ^ (K + 1 - n₀) := Nat.one_le_pow _ 4 (by decide)
  have hM3 : 3 * M = 4 ^ (K + 1 - n₀) - 1 := by
    have hmod := four_pow_mod_three (K + 1 - n₀)
    dsimp [M]; omega
  have hpow_prod : 4 ^ (K + 1 - n₀) * 4 ^ n₀ = 4 ^ (K + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hL3 : 3 * L = 4 ^ (K + 1) - 1 := three_mul_toeplitzSegmentLength K
  have hs3 : 3 * toeplitzOffset n₀ = 2 * (4 ^ n₀ - 1) := three_mul_toeplitzOffset n₀
  have hs_lt : toeplitzOffset n₀ < 4 ^ n₀ := by omega
  have hdvd_a : (4 ^ n₀ : ℤ) ∣ a := four_pow_dvd_toeplitzShift hn₀
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range,
    two_mul_lt_toeplitzLevel_iff_dvd]
  constructor
  · rintro ⟨⟨hi1, hi2⟩, hdvd⟩
    set j : ℕ := (i - a).toNat
    have hj_eq : i = a + (j : ℤ) := by omega
    have hj_lt : j < L := by omega
    have hdvd_j : (4 ^ n₀ : ℤ) ∣ (j : ℤ) - (toeplitzOffset n₀ : ℤ) := by
      apply four_pow_dvd_of_dvd_three_mul'
      have h1 : 3 * i + 2 = 3 * a + (3 * (j : ℤ) + 2) := by rw [hj_eq]; ring
      rw [h1] at hdvd
      have hdvd_3j2 : (4 ^ n₀ : ℤ) ∣ 3 * (j : ℤ) + 2 :=
        (dvd_add_right (dvd_mul_of_dvd_right hdvd_a 3)).mp hdvd
      have hs2 : 3 * (toeplitzOffset n₀ : ℤ) + 2 = 2 * (4 ^ n₀ : ℤ) := by
        have hnat : 3 * toeplitzOffset n₀ + 2 = 2 * 4 ^ n₀ := by omega
        exact_mod_cast hnat
      have hdiff : 3 * ((j : ℤ) - (toeplitzOffset n₀ : ℤ)) =
          (3 * (j : ℤ) + 2) - 2 * (4 ^ n₀ : ℤ) := by linarith
      rw [hdiff]
      exact dvd_sub hdvd_3j2 (dvd_mul_left _ _)
    rcases hdvd_j with ⟨q, hq⟩
    have hq_nonneg : 0 ≤ q := by
      by_contra hlt
      have hle : q ≤ -1 := by omega
      have hmul : (4 ^ n₀ : ℤ) * q ≤ -(4 ^ n₀ : ℤ) := by
        have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℤ) ≤ (4 ^ n₀ : ℤ))
        linarith
      have hs_int : (toeplitzOffset n₀ : ℤ) < (4 ^ n₀ : ℤ) := by exact_mod_cast hs_lt
      linarith
    lift q to ℕ using hq_nonneg
    have hj_form : j = toeplitzOffset n₀ + q * 4 ^ n₀ := by
      have hcast : (j : ℤ) = ((toeplitzOffset n₀ + q * 4 ^ n₀ : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast hcast
    refine ⟨q, ?_, by rw [← hj_form, ← hj_eq]⟩
    by_contra hqM
    have hq_ge : M ≤ q := by omega
    have h3q : 4 ^ (K + 1 - n₀) + 1 ≤ 3 * q + 2 := by omega
    have hmul := Nat.mul_le_mul_right (4 ^ n₀) h3q
    rw [right_distrib, right_distrib, one_mul, hpow_prod] at hmul
    have h3q_assoc : (3 * q) * 4 ^ n₀ = 3 * (q * 4 ^ n₀) := by ring
    omega
  · rintro ⟨m, hm, rfl⟩
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h3m : 3 * m + 2 ≤ 4 ^ (K + 1 - n₀) := by omega
      have hmul := Nat.mul_le_mul_right (4 ^ n₀) h3m
      rw [right_distrib, hpow_prod] at hmul
      have h3m_assoc : (3 * m) * 4 ^ n₀ = 3 * (m * 4 ^ n₀) := by ring
      have hlt_nat : toeplitzOffset n₀ + m * 4 ^ n₀ < L := by omega
      have hlt_int : ((toeplitzOffset n₀ + m * 4 ^ n₀ : ℕ) : ℤ) < (L : ℤ) := by
        exact_mod_cast hlt_nat
      linarith
    · have hs2 : 3 * (toeplitzOffset n₀ : ℤ) + 2 = 2 * (4 ^ n₀ : ℤ) := by
        have hnat : 3 * toeplitzOffset n₀ + 2 = 2 * 4 ^ n₀ := by omega
        exact_mod_cast hnat
      have hrew : 3 * (a + ((toeplitzOffset n₀ + m * 4 ^ n₀ : ℕ) : ℤ)) + 2 =
          3 * a + (2 + 3 * (m : ℤ)) * (4 ^ n₀ : ℤ) := by
        push_cast; linarith
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_right hdvd_a 3) (dvd_mul_left _ _)

/-- Explicit upper bound on the Toeplitz patch interaction energy for parameters `α`, `K`, `n₀`,
equal to twice the sum of power-law tail energies over the distances of all high-level sites
($\mathrm{toeplitzLevel} > 2 n_0$) to the patch boundary (`main.tex:220–226`). -/
noncomputable def toeplitzPatchEnergyBound (α : ℝ) (K n₀ : ℕ) : ℝ :=
  2 * ∑ m ∈ Finset.range ((4 ^ (K + 1 - n₀) - 1) / 3),
    toeplitzTailEnergy α (toeplitzOffset n₀ + 1 + m * 4 ^ n₀)

theorem toeplitzPatchEnergyBound_def (α : ℝ) (K n₀ : ℕ) :
    toeplitzPatchEnergyBound α K n₀ =
      2 * ∑ m ∈ Finset.range ((4 ^ (K + 1 - n₀) - 1) / 3),
        toeplitzTailEnergy α (toeplitzOffset n₀ + 1 + m * 4 ^ n₀) := by
  rfl

/-- For $1 < \alpha_1 \le \alpha_2$, `toeplitzPatchEnergyBound α₂ K n₀ ≤ toeplitzPatchEnergyBound
α₁ K n₀`. -/
theorem toeplitzPatchEnergyBound_anti_exponent {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα : α₁ ≤ α₂)
    (K n₀ : ℕ) :
    toeplitzPatchEnergyBound α₂ K n₀ ≤ toeplitzPatchEnergyBound α₁ K n₀ := by
  rw [toeplitzPatchEnergyBound_def, toeplitzPatchEnergyBound_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) two_pos.le
  exact toeplitzTailEnergy_anti_exponent hα₁ hα (by omega)

private theorem twoBodyDistanceEnergyDiff_toeplitzConfig_le_sum {V : ℕ → Bool → Bool → ℝ} {α : ℝ}
    (hV_le : ∀ r ≥ 1, ∀ u v, V r u v ≤ 1 / (r : ℝ) ^ α)
    (hX_gs : ∀ r ≥ 1, ∀ i : ℤ, V r (toeplitzConfig i) (toeplitzConfig (i + (r : ℤ))) = 0)
    {K n₀ : ℕ} (hn₀ : n₀ ≤ K) {r : ℕ} (hr : 1 ≤ r) :
    let a := toeplitzShift K n₀
    let L := toeplitzSegmentLength K
    let D := (Finset.Ico a (a + (L : ℤ))).filter (fun i : ℤ ↦ 2 * n₀ < toeplitzLevel i)
    twoBodyDistanceEnergyDiff V toeplitzConfig a 0 L r ≤
      ∑ i ∈ D, (tailIndicator α ((i - a).toNat + 1) r +
        tailIndicator α ((a + (L : ℤ) - i).toNat) r) := by
  dsimp only
  set a := toeplitzShift K n₀
  set L := toeplitzSegmentLength K
  set Y := patchExcitation toeplitzConfig a 0 L
  set D := (Finset.Ico a (a + (L : ℤ))).filter (fun i : ℤ ↦ 2 * n₀ < toeplitzLevel i)
  rw [twoBodyDistanceEnergyDiff_def, Finset.sum_add_distrib]
  have hsplit : Finset.Ico (a - (r : ℤ)) (a + (L : ℤ)) =
      Finset.Ico (a - (r : ℤ)) a ∪ Finset.Ico a (a + (L : ℤ)) :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  refine add_le_add ?_ ?_
  · have hbij : ∑ i ∈ Finset.Ico (a - (r : ℤ)) a,
        (V r (Y i) (Y (i + (r : ℤ))) - V r (toeplitzConfig i) (toeplitzConfig (i + (r : ℤ)))) =
        ∑ j ∈ Finset.Ico a (a + (r : ℤ)), V r (Y (j - (r : ℤ))) (Y j) := by
      refine Finset.sum_bij (fun i _ ↦ i + (r : ℤ)) ?_ (fun _ _ _ _ h ↦ by omega) ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj ⊢
        exact ⟨j - (r : ℤ), by omega, by ring⟩
      · intro i _
        rw [hX_gs r hr i, sub_zero, show i + (r : ℤ) - (r : ℤ) = i by ring]
    rw [hbij]
    have hzero : ∀ j ∈ Finset.Ico a (a + (r : ℤ)), j ∉ D → V r (Y (j - (r : ℤ))) (Y j) = 0 := by
      intro j hj hnotD
      simp only [Finset.mem_Ico] at hj
      have hleft : Y (j - (r : ℤ)) = toeplitzConfig (j - (r : ℤ)) :=
        patchExcitation_of_not_mem toeplitzConfig a 0 L (by omega)
      have hright : Y j = toeplitzConfig j := by
        by_cases hjL : j < a + (L : ℤ)
        · have hlev : toeplitzLevel j ≤ 2 * n₀ := by
            by_contra hgt
            exact hnotD (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj.1, hjL⟩, by omega⟩)
          exact patchExcitation_toeplitzConfig_eq_of_level_le hn₀ hlev
        · exact patchExcitation_of_not_mem toeplitzConfig a 0 L (by omega)
      rw [hleft, hright]
      have hgs := hX_gs r hr (j - (r : ℤ))
      rwa [show j - (r : ℤ) + (r : ℤ) = j by ring] at hgs
    calc ∑ j ∈ Finset.Ico a (a + (r : ℤ)), V r (Y (j - (r : ℤ))) (Y j)
        = ∑ j ∈ Finset.Ico a (a + (r : ℤ)) ∩ D, V r (Y (j - (r : ℤ))) (Y j) := by
          refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
          exact fun j hj hnot ↦ hzero j hj fun hD ↦ hnot (Finset.mem_inter.mpr ⟨hj, hD⟩)
      _ ≤ ∑ j ∈ Finset.Ico a (a + (r : ℤ)) ∩ D, tailIndicator α ((j - a).toNat + 1) r := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_ico := Finset.mem_Ico.mp (Finset.mem_inter.mp hj).1
          unfold tailIndicator
          rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)]
          exact hV_le r hr _ _
      _ ≤ ∑ j ∈ D, tailIndicator α ((j - a).toNat + 1) r :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ ↦ tailIndicator_nonneg α _ r
  · have hzero : ∀ i ∈ Finset.Ico a (a + (L : ℤ)), i ∉ D →
        V r (Y i) (Y (i + (r : ℤ))) -
          V r (toeplitzConfig i) (toeplitzConfig (i + (r : ℤ))) = 0 := by
      intro i hi hnotD
      simp only [Finset.mem_Ico] at hi
      have hlev : toeplitzLevel i ≤ 2 * n₀ := by
        by_contra hgt
        exact hnotD (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hi, by omega⟩)
      dsimp only [Y]
      by_cases hir : i + (r : ℤ) < a + (L : ℤ)
      · rw [patchExcitation_of_mem toeplitzConfig a 0 L hi.1 hi.2,
          patchExcitation_of_mem toeplitzConfig a 0 L (by omega) hir, zero_add, zero_add,
          show i + (r : ℤ) - a = (i - a) + (r : ℤ) by ring,
          hX_gs r hr (i - a), hX_gs r hr i, sub_self]
      · rw [patchExcitation_toeplitzConfig_eq_of_level_le hn₀ hlev,
          patchExcitation_of_not_mem toeplitzConfig a 0 L (by omega), sub_self]
    calc ∑ i ∈ Finset.Ico a (a + (L : ℤ)),
            (V r (Y i) (Y (i + (r : ℤ))) - V r (toeplitzConfig i) (toeplitzConfig (i + (r : ℤ))))
        = ∑ i ∈ D,
            (V r (Y i) (Y (i + (r : ℤ))) -
              V r (toeplitzConfig i) (toeplitzConfig (i + (r : ℤ)))) := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
          exact fun i hi hnot ↦ hzero i hi hnot
      _ ≤ ∑ i ∈ D, tailIndicator α ((a + (L : ℤ) - i).toNat) r := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
          rw [hX_gs r hr i, sub_zero]
          unfold tailIndicator
          split_ifs with hle
          · exact hV_le r hr _ _
          · have hir : i + (r : ℤ) < a + (L : ℤ) := by omega
            dsimp only [Y]
            rw [patchExcitation_of_mem toeplitzConfig a 0 L hi_ico.1 hi_ico.2,
              patchExcitation_of_mem toeplitzConfig a 0 L (by omega) hir, zero_add, zero_add,
              show i + (r : ℤ) - a = (i - a) + (r : ℤ) by ring, hX_gs r hr (i - a)]

/-- Exact two-body interaction energy bound for the Toeplitz patch excitation (`main.tex:213–226`):
for ALL $\alpha > 1$, $n_0 \le K$, and any non-frustrated two-body interaction $V$ decaying as
$1 / r^\alpha$ on which `toeplitzConfig` has zero interaction energy,
$$\mathrm{twoBodyPatchEnergyDiff}\ V\ \mathrm{toeplitzConfig}\ (\mathrm{toeplitzShift}\ K\ n_0)\
0\ (\mathrm{toeplitzSegmentLength}\ K) \le \mathrm{toeplitzPatchEnergyBound}\ \alpha\ K\ n_0.$$ -/
theorem twoBodyPatchEnergyDiff_toeplitzConfig_le {V : ℕ → Bool → Bool → ℝ} {α : ℝ}
    (hα : 1 < α)
    (hV_nonneg : ∀ r ≥ 1, ∀ u v, 0 ≤ V r u v)
    (hV_le : ∀ r ≥ 1, ∀ u v, V r u v ≤ 1 / (r : ℝ) ^ α)
    (hX_gs : ∀ r ≥ 1, ∀ i : ℤ, V r (toeplitzConfig i) (toeplitzConfig (i + (r : ℤ))) = 0)
    {K n₀ : ℕ} (hn₀ : n₀ ≤ K) :
    twoBodyPatchEnergyDiff V toeplitzConfig (toeplitzShift K n₀) 0 (toeplitzSegmentLength K) ≤
      toeplitzPatchEnergyBound α K n₀ := by
  set a := toeplitzShift K n₀
  set L := toeplitzSegmentLength K
  set M := (4 ^ (K + 1 - n₀) - 1) / 3
  set D := (Finset.Ico a (a + (L : ℤ))).filter (fun i : ℤ ↦ 2 * n₀ < toeplitzLevel i)
  let g : ℕ → ℝ := fun r ↦ twoBodyDistanceEnergyDiff V toeplitzConfig a 0 L r
  let h : ℕ → ℝ := fun r ↦ ∑ i ∈ D, (tailIndicator α ((i - a).toNat + 1) r +
    tailIndicator α ((a + (L : ℤ) - i).toNat) r)
  have hD_pos : ∀ i ∈ D, 1 ≤ (a + (L : ℤ) - i).toNat := by
    intro i hi
    have hi_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
    omega
  have hsum_h : Summable (fun k : ℕ ↦ h (k + 1)) := by
    refine summable_sum fun i _ ↦ ?_
    exact (summable_tailIndicator hα _).add (summable_tailIndicator hα _)
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g (k + 1) := by
    intro k
    dsimp [g]
    rw [twoBodyDistanceEnergyDiff_def]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [hX_gs (k + 1) (by omega) i, sub_zero]
    exact hV_nonneg (k + 1) (by omega) _ _
  have hg_le_h : ∀ k : ℕ, g (k + 1) ≤ h (k + 1) := fun k ↦
    twoBodyDistanceEnergyDiff_toeplitzConfig_le_sum hV_le hX_gs hn₀ (by omega)
  have hsum_g : Summable (fun k : ℕ ↦ g (k + 1)) :=
    Summable.of_nonneg_of_le hg_nonneg hg_le_h hsum_h
  have hpatch_eq : twoBodyPatchEnergyDiff V toeplitzConfig a 0 L = ∑' k : ℕ, g (k + 1) := by
    rw [twoBodyPatchEnergyDiff_def, ← hsum_g.sum_add_tsum_nat_add L]
    congr 1
    · refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
      · simp only [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
        exact ⟨k + 1, by omega, by omega⟩
      · intro r hr; simp only [Finset.mem_Icc] at hr
        dsimp [g]; congr 1; omega
    · congr 1; ext k; dsimp [g]; congr 1; omega
  have htsum_h : (∑' k : ℕ, h (k + 1)) =
      ∑ i ∈ D, (toeplitzTailEnergy α ((i - a).toNat + 1) +
        toeplitzTailEnergy α ((a + (L : ℤ) - i).toNat)) := by
    have h1 : (∑' k : ℕ, h (k + 1)) =
        ∑ i ∈ D, ∑' k : ℕ, (tailIndicator α ((i - a).toNat + 1) (k + 1) +
          tailIndicator α ((a + (L : ℤ) - i).toNat) (k + 1)) := by
      simpa [h] using Summable.tsum_finsetSum (s := D)
        (f := fun i k ↦ tailIndicator α ((i - a).toNat + 1) (k + 1) +
          tailIndicator α ((a + (L : ℤ) - i).toNat) (k + 1))
        (fun i _ ↦ (summable_tailIndicator hα _).add (summable_tailIndicator hα _))
    rw [h1]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(summable_tailIndicator hα _).tsum_add (summable_tailIndicator hα _),
      tsum_tailIndicator hα (by omega), tsum_tailIndicator hα (hD_pos i hi)]
  have hD_sum : ∑ i ∈ D, (toeplitzTailEnergy α ((i - a).toNat + 1) +
      toeplitzTailEnergy α ((a + (L : ℤ) - i).toNat)) = toeplitzPatchEnergyBound α K n₀ := by
    rw [toeplitzPatchEnergyBound_def, show D = (Finset.range M).image
        (fun m : ℕ ↦ a + ((toeplitzOffset n₀ + m * 4 ^ n₀ : ℕ) : ℤ)) from
      toeplitzHighLevel_finset_eq hn₀]
    have hinj : Function.Injective
        (fun m : ℕ ↦ a + ((toeplitzOffset n₀ + m * 4 ^ n₀ : ℕ) : ℤ)) := by
      intro m₁ m₂ heq
      have h4 : 0 < 4 ^ n₀ := Nat.pos_of_ne_zero (by positivity)
      have hnat : toeplitzOffset n₀ + m₁ * 4 ^ n₀ = toeplitzOffset n₀ + m₂ * 4 ^ n₀ := by
        exact_mod_cast add_left_cancel heq
      exact Nat.eq_of_mul_eq_mul_right h4 (Nat.add_left_cancel hnat)
    rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ hinj h), Finset.sum_add_distrib]
    have hleft : ∑ m ∈ Finset.range M,
        toeplitzTailEnergy α ((a + ((toeplitzOffset n₀ + m * 4 ^ n₀ : ℕ) : ℤ) - a).toNat + 1) =
        ∑ m ∈ Finset.range M, toeplitzTailEnergy α (toeplitzOffset n₀ + 1 + m * 4 ^ n₀) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1; omega
    have hpow_n0_pos : 1 ≤ 4 ^ n₀ := Nat.one_le_pow n₀ 4 (by decide)
    have hpow_prod : 4 ^ (K + 1 - n₀) * 4 ^ n₀ = 4 ^ (K + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hM3 : 3 * M = 4 ^ (K + 1 - n₀) - 1 := by
      have hmod := four_pow_mod_three (K + 1 - n₀)
      dsimp [M]; omega
    have hL3 : 3 * L = 4 ^ (K + 1) - 1 := three_mul_toeplitzSegmentLength K
    have hs3 : 3 * toeplitzOffset n₀ = 2 * (4 ^ n₀ - 1) := three_mul_toeplitzOffset n₀
    have hright : ∑ m ∈ Finset.range M,
        toeplitzTailEnergy α
          ((a + (L : ℤ) - (a + ((toeplitzOffset n₀ + m * 4 ^ n₀ : ℕ) : ℤ))).toNat) =
        ∑ m ∈ Finset.range M, toeplitzTailEnergy α (toeplitzOffset n₀ + 1 + m * 4 ^ n₀) := by
      refine Finset.sum_bij (fun m _ ↦ M - 1 - m) ?_ (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_) ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
      · simp only [Finset.mem_range] at hm₁ hm₂; omega
      · intro m hm; simp only [Finset.mem_range] at hm ⊢
        exact ⟨M - 1 - m, by omega, by omega⟩
      · intro m hm
        have hm' : m < M := Finset.mem_range.mp hm
        congr 1
        have hnat : L - (toeplitzOffset n₀ + m * 4 ^ n₀) =
            toeplitzOffset n₀ + 1 + (M - 1 - m) * 4 ^ n₀ := by
          have h3m_add : (3 * M + 1) * 4 ^ n₀ = 4 ^ (K + 1) := by
            have h1 : 1 ≤ 4 ^ (K + 1 - n₀) := Nat.one_le_pow _ 4 (by decide)
            rw [show 3 * M + 1 = 4 ^ (K + 1 - n₀) by omega, hpow_prod]
          have h3sub : (M - 1 - m) * 4 ^ n₀ + (m + 1) * 4 ^ n₀ = M * 4 ^ n₀ := by
            rw [← add_mul, show M - 1 - m + (m + 1) = M by omega]
          have h3L_eq : 3 * (toeplitzOffset n₀ + 1 + (M - 1 - m) * 4 ^ n₀) +
              3 * (toeplitzOffset n₀ + m * 4 ^ n₀) = 3 * L := by
            have hdist1 : (3 * M + 1) * 4 ^ n₀ = 3 * (M * 4 ^ n₀) + 4 ^ n₀ := by ring
            have hdist2 : (m + 1) * 4 ^ n₀ = m * 4 ^ n₀ + 4 ^ n₀ := by ring
            omega
          omega
        omega
    rw [hleft, hright, two_mul]
  rw [hpatch_eq, ← hD_sum, ← htsum_h]
  exact hsum_g.tsum_le_tsum hg_le_h hsum_h

/-- For $1 < \alpha < 2$ and $n_0 \le K$, the explicit Toeplitz patch energy bound satisfies
$$\mathrm{toeplitzPatchEnergyBound}(\alpha, K, n_0) <
\frac{6 \cdot (\mathrm{toeplitzSegmentLength}\ K)^{2 - \alpha}}{(\alpha - 1)(2 - \alpha) 4^{n_0}}$$
(`main.tex:222–226`, equation (3.2)). -/
theorem toeplitzPatchEnergyBound_lt {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    {K n₀ : ℕ} (hn₀ : n₀ ≤ K) :
    toeplitzPatchEnergyBound α K n₀ <
      6 * (toeplitzSegmentLength K : ℝ) ^ (2 - α) /
        ((α - 1) * (2 - α) * (4 : ℝ) ^ n₀) := by
  set L := toeplitzSegmentLength K
  set M := (4 ^ (K + 1 - n₀) - 1) / 3
  have hpow_n0_pos : 1 ≤ 4 ^ n₀ := Nat.one_le_pow n₀ 4 (by decide)
  have hpow_diff : 4 ≤ 4 ^ (K + 1 - n₀) :=
    le_trans (by decide : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hM3 : 3 * M = 4 ^ (K + 1 - n₀) - 1 := by
    have hmod := four_pow_mod_three (K + 1 - n₀)
    dsimp [M]; omega
  have hM1 : 1 ≤ M := by omega
  have hpow_prod : 4 ^ (K + 1 - n₀) * 4 ^ n₀ = 4 ^ (K + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hML : M * 4 ^ n₀ ≤ L := by
    have hL3 := three_mul_toeplitzSegmentLength K
    have hmul : (3 * M) * 4 ^ n₀ = (4 ^ (K + 1 - n₀) - 1) * 4 ^ n₀ := by rw [hM3]
    rw [Nat.sub_mul, one_mul, hpow_prod] at hmul
    have hassoc : (3 * M) * 4 ^ n₀ = 3 * (M * 4 ^ n₀) := by ring
    omega
  have hs3 : 3 * toeplitzOffset n₀ = 2 * (4 ^ n₀ - 1) := three_mul_toeplitzOffset n₀
  have htwo_thirds : (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) ^ (α - 1) := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 2 / 3)
      (by norm_num : (2 / 3 : ℝ) ≤ 1) (by linarith : α - 1 ≤ 1)
    simpa using h1
  have hsum_term : ∑ m ∈ Finset.range M,
      toeplitzTailEnergy α (toeplitzOffset n₀ + 1 + m * 4 ^ n₀) <
      ∑ k ∈ Finset.Icc 1 M, 3 / ((α - 1) * ((k * 4 ^ n₀ : ℕ) : ℝ) ^ (α - 1)) := by
    have hbij : ∑ m ∈ Finset.range M,
        toeplitzTailEnergy α (toeplitzOffset n₀ + 1 + m * 4 ^ n₀) =
        ∑ k ∈ Finset.Icc 1 M,
          toeplitzTailEnergy α (toeplitzOffset n₀ + 1 + (k - 1) * 4 ^ n₀) := by
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ ?_
      · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        exact ⟨k - 1, by omega, by omega⟩
      · intro m _; rfl
    rw [hbij]
    refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩⟩ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    set d : ℕ := toeplitzOffset n₀ + 1 + (k - 1) * 4 ^ n₀
    have hd_lt := toeplitzTailEnergy_lt hα1 hα2 (m := d) (by omega)
    refine hd_lt.trans_le ?_
    have hd_nat : 2 * (k * 4 ^ n₀) ≤ 3 * d := by
      have hkm : k * 4 ^ n₀ = (k - 1) * 4 ^ n₀ + 4 ^ n₀ := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, add_mul, one_mul]
      dsimp [d]; omega
    have hd_real : (2 / 3 : ℝ) * ((k * 4 ^ n₀ : ℕ) : ℝ) ≤ (d : ℝ) := by
      have hcast : (2 : ℝ) * ((k * 4 ^ n₀ : ℕ) : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast hd_nat
      linarith
    have hk4_pos : (0 : ℝ) < ((k * 4 ^ n₀ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hk1 hpow_n0_pos)
    have hrpow_ge : (2 / 3 : ℝ) * ((k * 4 ^ n₀ : ℕ) : ℝ) ^ (α - 1) ≤ (d : ℝ) ^ (α - 1) := by
      calc (2 / 3 : ℝ) * ((k * 4 ^ n₀ : ℕ) : ℝ) ^ (α - 1)
          ≤ (2 / 3 : ℝ) ^ (α - 1) * ((k * 4 ^ n₀ : ℕ) : ℝ) ^ (α - 1) :=
            mul_le_mul_of_nonneg_right htwo_thirds (Real.rpow_nonneg hk4_pos.le _)
        _ = ((2 / 3 : ℝ) * ((k * 4 ^ n₀ : ℕ) : ℝ)) ^ (α - 1) :=
            (Real.mul_rpow (by norm_num) hk4_pos.le).symm
        _ ≤ (d : ℝ) ^ (α - 1) :=
            Real.rpow_le_rpow (by positivity) hd_real (by linarith)
    have hα_pos : 0 < α - 1 := by linarith
    have hden_pos : 0 < (α - 1) * ((2 / 3 : ℝ) * ((k * 4 ^ n₀ : ℕ) : ℝ) ^ (α - 1)) := by
      positivity
    have hden_le : (α - 1) * ((2 / 3 : ℝ) * ((k * 4 ^ n₀ : ℕ) : ℝ) ^ (α - 1)) ≤
        (α - 1) * (d : ℝ) ^ (α - 1) := mul_le_mul_of_nonneg_left hrpow_ge hα_pos.le
    calc 2 / ((α - 1) * (d : ℝ) ^ (α - 1))
        ≤ 2 / ((α - 1) * ((2 / 3 : ℝ) * ((k * 4 ^ n₀ : ℕ) : ℝ) ^ (α - 1))) :=
          div_le_div_of_nonneg_left two_pos.le hden_pos hden_le
      _ = 3 / ((α - 1) * ((k * 4 ^ n₀ : ℕ) : ℝ) ^ (α - 1)) := by
          have hne : ((k * 4 ^ n₀ : ℕ) : ℝ) ^ (α - 1) ≠ 0 :=
            (Real.rpow_pos_of_pos hk4_pos _).ne'
          field_simp [hα_pos.ne', hne]
  rw [toeplitzPatchEnergyBound_def]
  have hfactor : 2 * ∑ k ∈ Finset.Icc 1 M, 3 / ((α - 1) * ((k * 4 ^ n₀ : ℕ) : ℝ) ^ (α - 1)) =
      (3 / (α - 1)) * (2 * ∑ k ∈ Finset.Icc 1 M, 1 / ((k * 4 ^ n₀ : ℕ) : ℝ) ^ (α - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_mul_eq_div_div]
    ring
  have hstep := two_mul_sum_Icc_inv_mul_four_pow_lt hα1 hα2 hM1 n₀
  have h1 : 2 * ∑ m ∈ Finset.range M,
      toeplitzTailEnergy α (toeplitzOffset n₀ + 1 + m * 4 ^ n₀) <
      (3 / (α - 1)) * (2 * ((M * 4 ^ n₀ : ℕ) : ℝ) ^ (2 - α) / ((2 - α) * (4 : ℝ) ^ n₀)) := by
    have ha := mul_lt_mul_of_pos_left hsum_term two_pos
    rw [hfactor] at ha
    have hpos3 : 0 < 3 / (α - 1) := div_pos (by norm_num) (by linarith)
    have hb := mul_lt_mul_of_pos_left hstep hpos3
    exact ha.trans hb
  have hML_rpow : ((M * 4 ^ n₀ : ℕ) : ℝ) ^ (2 - α) ≤ (L : ℝ) ^ (2 - α) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hML) (by linarith)
  have h2 : (3 / (α - 1)) * (2 * ((M * 4 ^ n₀ : ℕ) : ℝ) ^ (2 - α) / ((2 - α) * (4 : ℝ) ^ n₀)) ≤
      6 * (L : ℝ) ^ (2 - α) / ((α - 1) * (2 - α) * (4 : ℝ) ^ n₀) := by
    have hrew : (3 / (α - 1)) *
        (2 * ((M * 4 ^ n₀ : ℕ) : ℝ) ^ (2 - α) / ((2 - α) * (4 : ℝ) ^ n₀)) =
        6 * ((M * 4 ^ n₀ : ℕ) : ℝ) ^ (2 - α) / ((α - 1) * (2 - α) * (4 : ℝ) ^ n₀) := by
      have hne1 : α - 1 ≠ 0 := by linarith
      have hne2 : 2 - α ≠ 0 := by linarith
      have hne3 : (4 : ℝ) ^ n₀ ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]
      ring
    rw [hrew]
    have hden_pos : 0 < (α - 1) * (2 - α) * (4 : ℝ) ^ n₀ := by
      have : 0 < α - 1 := by linarith
      have : 0 < 2 - α := by linarith
      positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hML_rpow (by norm_num)) hden_pos.le
  exact h1.trans_le h2

/-- Combined two-body patch interaction energy bound (`main.tex:222–226`): for $1 < \alpha < 2$,
$n_0 \le K$, and any non-frustrated two-body interaction $V$ decaying as $1 / r^\alpha$ with
`toeplitzConfig` at zero energy,
$$\mathrm{twoBodyPatchEnergyDiff}\ V\ \mathrm{toeplitzConfig}\ (\mathrm{toeplitzShift}\ K\ n_0)\
0\ (\mathrm{toeplitzSegmentLength}\ K) <
\frac{6 \cdot (\mathrm{toeplitzSegmentLength}\ K)^{2 - \alpha}}{(\alpha - 1)(2 - \alpha) 4^{n_0}}.
$$ -/
theorem twoBodyPatchEnergyDiff_toeplitzConfig_lt {V : ℕ → Bool → Bool → ℝ} {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2)
    (hV_nonneg : ∀ r ≥ 1, ∀ u v, 0 ≤ V r u v)
    (hV_le : ∀ r ≥ 1, ∀ u v, V r u v ≤ 1 / (r : ℝ) ^ α)
    (hX_gs : ∀ r ≥ 1, ∀ i : ℤ, V r (toeplitzConfig i) (toeplitzConfig (i + (r : ℤ))) = 0)
    {K n₀ : ℕ} (hn₀ : n₀ ≤ K) :
    twoBodyPatchEnergyDiff V toeplitzConfig (toeplitzShift K n₀) 0 (toeplitzSegmentLength K) <
      6 * (toeplitzSegmentLength K : ℝ) ^ (2 - α) /
        ((α - 1) * (2 - α) * (4 : ℝ) ^ n₀) :=
  (twoBodyPatchEnergyDiff_toeplitzConfig_le hα1 hV_nonneg hV_le hX_gs hn₀).trans_lt
    (toeplitzPatchEnergyBound_lt hα1 hα2 hn₀)

/-! ### Section 3.3: Minimal Scale Threshold Selection (Equations (3.3)–(3.4)) -/

/-- Minimal scale $n_0 \in \mathbb{N}$ such that
$\frac{c \cdot L^{2 - \alpha}}{(\alpha - 1)(2 - \alpha) 4^{n_0}} < 1$
(`main.tex:228–234`, equation (3.3), with $c = 4$ in the paper's display and $c = 6$ for the
exact two-body energy bound). -/
noncomputable def toeplitzThreshold (c α : ℝ) (L : ℕ) : ℕ := by
  classical
  exact if h : ∃ n₀ : ℕ, c * (L : ℝ) ^ (2 - α) / ((α - 1) * (2 - α) * (4 : ℝ) ^ n₀) < 1 then
    Nat.find h
  else 0

private theorem exists_toeplitzThreshold (c α : ℝ) (L : ℕ) :
    ∃ n₀ : ℕ, c * (L : ℝ) ^ (2 - α) / ((α - 1) * (2 - α) * (4 : ℝ) ^ n₀) < 1 := by
  set A : ℝ := max (c * (L : ℝ) ^ (2 - α) / ((α - 1) * (2 - α))) 0
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt A
  refine ⟨n₀, ?_⟩
  have h4n : (n₀ : ℝ) < (4 : ℝ) ^ n₀ := by
    have hnat : n₀ < 4 ^ n₀ := Nat.lt_pow_self (by decide : 1 < 4)
    exact_mod_cast hnat
  have hA_lt : c * (L : ℝ) ^ (2 - α) / ((α - 1) * (2 - α)) < (4 : ℝ) ^ n₀ :=
    (le_max_left _ 0).trans_lt (hn₀.trans h4n)
  have hrew : c * (L : ℝ) ^ (2 - α) / ((α - 1) * (2 - α) * (4 : ℝ) ^ n₀) =
      (c * (L : ℝ) ^ (2 - α) / ((α - 1) * (2 - α))) / (4 : ℝ) ^ n₀ := by
    rw [div_div]
  rw [hrew, div_lt_one (by positivity : (0 : ℝ) < (4 : ℝ) ^ n₀)]
  exact hA_lt

/-- Equation (3.3) (`main.tex:230–232`): at $n_0 = \mathrm{toeplitzThreshold}(c, \alpha, L)$,
$$\frac{c \cdot L^{2 - \alpha}}{(\alpha - 1)(2 - \alpha) 4^{n_0}} < 1.$$ -/
theorem toeplitzThreshold_spec (c α : ℝ) (L : ℕ) :
    c * (L : ℝ) ^ (2 - α) / ((α - 1) * (2 - α) * (4 : ℝ) ^ toeplitzThreshold c α L) < 1 := by
  classical
  have hex := exists_toeplitzThreshold c α L
  unfold toeplitzThreshold
  split_ifs with h
  · exact Nat.find_spec h
  · exact (h hex).elim

/-- Equation (3.3)–(3.4) upper bound (`main.tex:234`): for $0 < c \le 6$, $1 < \alpha < 2$, and
$L \ge 1$, the minimal threshold satisfies
$$n_0 < (2 - \alpha) \log_4 L - \log_4((\alpha - 1)(2 - \alpha)) + 3.$$ -/
theorem toeplitzThreshold_lt_logb {c α : ℝ} (hc0 : 0 < c) (hc6 : c ≤ 6)
    (hα1 : 1 < α) (hα2 : α < 2) {L : ℕ} (hL : 1 ≤ L) :
    (toeplitzThreshold c α L : ℝ) <
      (2 - α) * Real.logb 4 (L : ℝ) - Real.logb 4 ((α - 1) * (2 - α)) + 3 := by
  classical
  have hex := exists_toeplitzThreshold c α L
  set n₀ := toeplitzThreshold c α L
  have hn₀_def : n₀ = Nat.find hex := by
    dsimp [n₀]; unfold toeplitzThreshold
    split_ifs with h
    · rfl
    · exact (h hex).elim
  have h4_gt : (1 : ℝ) < 4 := by norm_num
  have hα_prod_pos : 0 < (α - 1) * (2 - α) := mul_pos (by linarith) (by linarith)
  have hα_prod_lt : (α - 1) * (2 - α) < 1 := by nlinarith
  have hlog_neg : Real.logb 4 ((α - 1) * (2 - α)) < 0 :=
    Real.logb_neg h4_gt hα_prod_pos hα_prod_lt
  have hL_ge : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
  have hlogL_nonneg : 0 ≤ Real.logb 4 (L : ℝ) := Real.logb_nonneg h4_gt hL_ge
  rcases Nat.eq_zero_or_pos n₀ with hn₀0 | hn₀_pos
  · rw [hn₀0, Nat.cast_zero]
    have hmul_nonneg : 0 ≤ (2 - α) * Real.logb 4 (L : ℝ) :=
      mul_nonneg (by linarith) hlogL_nonneg
    linarith
  · have hmin : ¬ (c * (L : ℝ) ^ (2 - α) / ((α - 1) * (2 - α) * (4 : ℝ) ^ (n₀ - 1)) < 1) := by
      have hlt : n₀ - 1 < Nat.find hex := by omega
      exact Nat.find_min hex hlt
    push Not at hmin
    have hden_pos : 0 < (α - 1) * (2 - α) * (4 : ℝ) ^ (n₀ - 1) := by positivity
    have hle : (α - 1) * (2 - α) * (4 : ℝ) ^ (n₀ - 1) ≤ c * (L : ℝ) ^ (2 - α) :=
      (one_le_div hden_pos).mp hmin
    have hpow_le : (4 : ℝ) ^ (n₀ - 1) ≤ c * (L : ℝ) ^ (2 - α) / ((α - 1) * (2 - α)) := by
      rw [le_div_iff₀ hα_prod_pos]; linarith
    have hlog_le := Real.logb_le_logb_of_le h4_gt (by positivity : (0 : ℝ) < (4 : ℝ) ^ (n₀ - 1))
      hpow_le
    rw [Real.logb_pow, Real.logb_self_eq_one h4_gt, mul_one,
      Real.logb_div (by positivity) hα_prod_pos.ne',
      Real.logb_mul hc0.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos (by linarith : (0 : ℝ) < (L : ℝ))] at hlog_le
    have hlogc : Real.logb 4 c < 2 := by
      have h1 : Real.logb 4 c < Real.logb 4 ((4 : ℝ) ^ (2 : ℕ)) :=
        Real.logb_lt_logb h4_gt hc0 (by norm_num; linarith)
      rwa [Real.logb_pow, Real.logb_self_eq_one h4_gt, mul_one, Nat.cast_ofNat] at h1
    have hcast : ((n₀ - 1 : ℕ) : ℝ) = (n₀ : ℝ) - 1 := by simpa using Nat.cast_sub hn₀_pos
    rw [hcast] at hlog_le
    linarith

/-- The Toeplitz segment length $L = \frac{4^{K+1} - 1}{3}$ satisfies
$K \le \log_4 L < K + 1$. -/
theorem logb_four_toeplitzSegmentLength_bounds (K : ℕ) :
    (K : ℝ) ≤ Real.logb 4 (toeplitzSegmentLength K : ℝ) ∧
      Real.logb 4 (toeplitzSegmentLength K : ℝ) < (K : ℝ) + 1 := by
  have hL3 := three_mul_toeplitzSegmentLength K
  have h4K_pos : 1 ≤ 4 ^ K := Nat.one_le_pow K 4 (by decide)
  have h4K_succ : 4 ^ (K + 1) = 4 * 4 ^ K := by rw [pow_succ']
  have hle_nat : 4 ^ K ≤ toeplitzSegmentLength K := by omega
  have hlt_nat : toeplitzSegmentLength K < 4 ^ (K + 1) := by omega
  have h4_gt : (1 : ℝ) < 4 := by norm_num
  have hle_real : (4 : ℝ) ^ K ≤ (toeplitzSegmentLength K : ℝ) := by exact_mod_cast hle_nat
  have hlt_real : (toeplitzSegmentLength K : ℝ) < (4 : ℝ) ^ (K + 1) := by exact_mod_cast hlt_nat
  have hL_pos : (0 : ℝ) < (toeplitzSegmentLength K : ℝ) := by
    exact_mod_cast (by omega : 0 < toeplitzSegmentLength K)
  constructor
  · have h := Real.logb_le_logb_of_le h4_gt (by positivity : (0 : ℝ) < (4 : ℝ) ^ K) hle_real
    rwa [Real.logb_pow, Real.logb_self_eq_one h4_gt, mul_one] at h
  · have h := Real.logb_lt_logb h4_gt hL_pos hlt_real
    rwa [Real.logb_pow, Real.logb_self_eq_one h4_gt, mul_one, Nat.cast_add, Nat.cast_one] at h

/-- Equations (3.3)–(3.4) (`main.tex:228–242`): for any $1 < \alpha < 2$ and any target particle
excess $B \in \mathbb{R}$, there exist $K, n_0 \in \mathbb{N}$ with $n_0 \le K$ such that
`toeplitzPatchEnergyBound α K n₀ < 1`, the excess $(K : \mathbb{R}) - (n_0 : \mathbb{R})$ exceeds
$\frac{\alpha - 1}{2} \log_4(\mathrm{toeplitzSegmentLength}\ K)$, and
$B < (K : \mathbb{R}) - (n_0 : \mathbb{R})$. -/
theorem exists_toeplitz_threshold_excess {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (B : ℝ) :
    ∃ K n₀ : ℕ,
      n₀ ≤ K ∧
      toeplitzPatchEnergyBound α K n₀ < 1 ∧
      (α - 1) / 2 * Real.logb 4 (toeplitzSegmentLength K : ℝ) < (K : ℝ) - (n₀ : ℝ) ∧
      B < (K : ℝ) - (n₀ : ℝ) := by
  have hε_pos : 0 < (α - 1) / 2 := by linarith
  set C₀ : ℝ := 4 - Real.logb 4 ((α - 1) * (2 - α))
  obtain ⟨K, hK⟩ := exists_nat_gt (max (C₀ / ((α - 1) / 2)) (max (B / ((α - 1) / 2)) 0))
  have hK1 : C₀ / ((α - 1) / 2) < (K : ℝ) := (le_max_left _ _).trans_lt hK
  have hK2 : B / ((α - 1) / 2) < (K : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hK
  have hK0 : (0 : ℝ) < (K : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hK
  set L := toeplitzSegmentLength K
  have hL1 : 1 ≤ L := by
    have h := three_mul_toeplitzSegmentLength K
    have h4 : 4 ≤ 4 ^ (K + 1) := by
      rw [pow_succ']
      have := Nat.one_le_pow K 4 (by decide)
      omega
    omega
  set n₀ := toeplitzThreshold 6 α L
  have hlog_bounds := logb_four_toeplitzSegmentLength_bounds K
  have hn₀_lt := toeplitzThreshold_lt_logb (by norm_num : (0 : ℝ) < 6) le_rfl hα1 hα2 hL1
  have hC₀_lt : C₀ < (α - 1) / 2 * (K : ℝ) := by
    have := (div_lt_iff₀ hε_pos).mp hK1
    linarith
  have hB_lt : B < (α - 1) / 2 * (K : ℝ) := by
    have := (div_lt_iff₀ hε_pos).mp hK2
    linarith
  have hexcess_log : (α - 1) / 2 * Real.logb 4 (L : ℝ) < (K : ℝ) - (n₀ : ℝ) := by
    have hlog_sub : (α - 1) / 2 * Real.logb 4 (L : ℝ) <
        (α - 1) * Real.logb 4 (L : ℝ) + Real.logb 4 ((α - 1) * (2 - α)) - 4 := by
      have hmul : (α - 1) / 2 * (K : ℝ) ≤ (α - 1) / 2 * Real.logb 4 (L : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_bounds.1 hε_pos.le
      dsimp [C₀] at hC₀_lt
      linarith
    have hK_log : (α - 1) * Real.logb 4 (L : ℝ) + Real.logb 4 ((α - 1) * (2 - α)) - 4 <
        (K : ℝ) - (n₀ : ℝ) := by
      have h1 : Real.logb 4 (L : ℝ) - 1 < (K : ℝ) := by linarith [hlog_bounds.2]
      linarith
    exact hlog_sub.trans hK_log
  have hexcess_K : (α - 1) / 2 * (K : ℝ) < (K : ℝ) - (n₀ : ℝ) :=
    (mul_le_mul_of_nonneg_left hlog_bounds.1 hε_pos.le).trans_lt hexcess_log
  have hn₀_le : n₀ ≤ K := by
    have hpos : (0 : ℝ) < (K : ℝ) - (n₀ : ℝ) := (mul_pos hε_pos hK0).trans hexcess_K
    have hlt : (n₀ : ℝ) < (K : ℝ) := by linarith
    exact_mod_cast hlt.le
  have henergy : toeplitzPatchEnergyBound α K n₀ < 1 :=
    (toeplitzPatchEnergyBound_lt hα1 hα2 hn₀_le).trans (toeplitzThreshold_spec 6 α L)
  exact ⟨K, n₀, hn₀_le, henergy, hexcess_log, hB_lt.trans hexcess_K⟩

/-! ### Section 3.4: Theorem 3.1 (Instability of the Toeplitz Ground State) -/

/-- Relative Hamiltonian upper bound $H_{\mathrm{To}}(K, n_0)$ for patching `toeplitzConfig` on
$W = [0, L)$ onto $V = [a, a + L)$ with $a = \mathrm{toeplitzShift}(K, n_0)$ and
$L = \mathrm{toeplitzSegmentLength}(K)$ under a chemical potential $\mu$ favoring particles
(`main.tex:209–245`). -/
noncomputable def toeplitzRelativeHamiltonian (α μ : ℝ) (K n₀ : ℕ) : ℝ :=
  toeplitzPatchEnergyBound α K n₀ -
    μ * ((segmentParticleCount toeplitzConfig 0 (toeplitzSegmentLength K) : ℝ) -
      (segmentParticleCount toeplitzConfig (toeplitzShift K n₀) (toeplitzSegmentLength K) : ℝ))

theorem toeplitzRelativeHamiltonian_def (α μ : ℝ) (K n₀ : ℕ) :
    toeplitzRelativeHamiltonian α μ K n₀ =
      toeplitzPatchEnergyBound α K n₀ -
        μ * ((segmentParticleCount toeplitzConfig 0 (toeplitzSegmentLength K) : ℝ) -
          (segmentParticleCount toeplitzConfig (toeplitzShift K n₀)
            (toeplitzSegmentLength K) : ℝ)) := by
  rfl

/-- Theorem 3.1 (`main.tex:204–246`, explicit relative-Hamiltonian upper-bound form): for ALL
$\alpha > 1$ and ALL chemical potentials $\mu > 0$, there exist $K, n_0 \in \mathbb{N}$ with
$n_0 \le K$ such that the finite patch excitation
$Y = \mathrm{patchExcitation}\ \mathrm{toeplitzConfig}\ (\mathrm{toeplitzShift}\ K\ n_0)\ 0\
(\mathrm{toeplitzSegmentLength}\ K)$ has strictly more particles than `toeplitzConfig` on
$V = [a, a + L)$ and strictly negative relative Hamiltonian upper bound
`toeplitzRelativeHamiltonian α μ K n₀ < 0`. -/
theorem toeplitz_instability_relativeHamiltonian {α μ : ℝ} (hα : 1 < α) (hμ : 0 < μ) :
    ∃ K n₀ : ℕ,
      n₀ ≤ K ∧
      1 ≤ toeplitzSegmentLength K ∧
      IsFiniteExcitation toeplitzConfig
        (patchExcitation toeplitzConfig (toeplitzShift K n₀) 0 (toeplitzSegmentLength K)) ∧
      segmentParticleCount toeplitzConfig (toeplitzShift K n₀) (toeplitzSegmentLength K) <
        segmentParticleCount
          (patchExcitation toeplitzConfig (toeplitzShift K n₀) 0 (toeplitzSegmentLength K))
          (toeplitzShift K n₀) (toeplitzSegmentLength K) ∧
      toeplitzRelativeHamiltonian α μ K n₀ < 0 := by
  set α' : ℝ := min α (3 / 2)
  have hα'1 : 1 < α' := lt_min hα (by norm_num)
  have hα'2 : α' < 2 := (min_le_right α (3 / 2)).trans_lt (by norm_num)
  have hα'_le : α' ≤ α := min_le_left α (3 / 2)
  rcases exists_toeplitz_threshold_excess hα'1 hα'2 (1 / μ) with
    ⟨K, n₀, hn₀, henergy', _, hexcess⟩
  have hL1 : 1 ≤ toeplitzSegmentLength K := by
    have h := three_mul_toeplitzSegmentLength K
    have h4 : 4 ≤ 4 ^ (K + 1) := by
      rw [pow_succ']
      have := Nat.one_le_pow K 4 (by decide)
      omega
    omega
  have hn₀_lt : n₀ < K := by
    have hpos : (0 : ℝ) < (K : ℝ) - (n₀ : ℝ) := (div_pos one_pos hμ).trans hexcess
    exact_mod_cast sub_pos.mp hpos
  have hdiff_nat := sub_le_segmentParticleCount_toeplitzConfig_sub K n₀ hn₀
  have hdiff_real : (K : ℝ) - (n₀ : ℝ) ≤
      (segmentParticleCount toeplitzConfig 0 (toeplitzSegmentLength K) : ℝ) -
        (segmentParticleCount toeplitzConfig (toeplitzShift K n₀)
          (toeplitzSegmentLength K) : ℝ) := by
    have hadd : (K - n₀) +
        segmentParticleCount toeplitzConfig (toeplitzShift K n₀) (toeplitzSegmentLength K) ≤
        segmentParticleCount toeplitzConfig 0 (toeplitzSegmentLength K) := by omega
    have hadd_r : ((K - n₀ : ℕ) : ℝ) +
        (segmentParticleCount toeplitzConfig (toeplitzShift K n₀) (toeplitzSegmentLength K) : ℝ) ≤
        (segmentParticleCount toeplitzConfig 0 (toeplitzSegmentLength K) : ℝ) := by
      exact_mod_cast hadd
    rw [Nat.cast_sub hn₀] at hadd_r
    linarith
  have h1μ_lt : 1 / μ <
      (segmentParticleCount toeplitzConfig 0 (toeplitzSegmentLength K) : ℝ) -
        (segmentParticleCount toeplitzConfig (toeplitzShift K n₀) (toeplitzSegmentLength K) : ℝ) :=
    hexcess.trans_le hdiff_real
  have hcount : segmentParticleCount toeplitzConfig (toeplitzShift K n₀) (toeplitzSegmentLength K) <
      segmentParticleCount
        (patchExcitation toeplitzConfig (toeplitzShift K n₀) 0 (toeplitzSegmentLength K))
        (toeplitzShift K n₀) (toeplitzSegmentLength K) := by
    rw [segmentParticleCount_patchExcitation_self]
    have hpos : (0 : ℝ) <
        (segmentParticleCount toeplitzConfig 0 (toeplitzSegmentLength K) : ℝ) -
          (segmentParticleCount toeplitzConfig (toeplitzShift K n₀)
            (toeplitzSegmentLength K) : ℝ) :=
      (div_pos one_pos hμ).trans h1μ_lt
    exact_mod_cast sub_pos.mp hpos
  have henergy : toeplitzPatchEnergyBound α K n₀ < 1 :=
    (toeplitzPatchEnergyBound_anti_exponent hα'1 hα'_le K n₀).trans_lt henergy'
  have hμ_gain : 1 < μ *
      ((segmentParticleCount toeplitzConfig 0 (toeplitzSegmentLength K) : ℝ) -
        (segmentParticleCount toeplitzConfig (toeplitzShift K n₀)
          (toeplitzSegmentLength K) : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_left h1μ_lt hμ
    rwa [mul_one_div_cancel hμ.ne'] at hmul
  refine ⟨K, n₀, hn₀, hL1,
    isFiniteExcitation_patchExcitation toeplitzConfig (toeplitzShift K n₀) 0
      (toeplitzSegmentLength K),
    hcount, ?_⟩
  rw [toeplitzRelativeHamiltonian_def]
  linarith

/-- Theorem 3.1 (`main.tex:204–246`): the Toeplitz period-doubling ground state is unstable against
an arbitrarily small chemical potential $\mu > 0$ favoring particles for ANY power-law exponent
$\alpha > 1$ and ANY non-frustrated two-body interaction $V$ decaying as $1 / r^\alpha$ on which
`toeplitzConfig` has zero interaction energy. -/
theorem toeplitz_instability {V : ℕ → Bool → Bool → ℝ} {α μ : ℝ}
    (hα : 1 < α) (hμ : 0 < μ)
    (hV_nonneg : ∀ r ≥ 1, ∀ u v, 0 ≤ V r u v)
    (hV_le : ∀ r ≥ 1, ∀ u v, V r u v ≤ 1 / (r : ℝ) ^ α)
    (hX_gs : ∀ r ≥ 1, ∀ i : ℤ, V r (toeplitzConfig i) (toeplitzConfig (i + (r : ℤ))) = 0) :
    ∃ K n₀ : ℕ,
      n₀ ≤ K ∧
      1 ≤ toeplitzSegmentLength K ∧
      IsFiniteExcitation toeplitzConfig
        (patchExcitation toeplitzConfig (toeplitzShift K n₀) 0 (toeplitzSegmentLength K)) ∧
      segmentParticleCount toeplitzConfig (toeplitzShift K n₀) (toeplitzSegmentLength K) <
        segmentParticleCount
          (patchExcitation toeplitzConfig (toeplitzShift K n₀) 0 (toeplitzSegmentLength K))
          (toeplitzShift K n₀) (toeplitzSegmentLength K) ∧
      twoBodyPatchEnergyDiff V toeplitzConfig (toeplitzShift K n₀) 0 (toeplitzSegmentLength K) -
        μ * ((segmentParticleCount
            (patchExcitation toeplitzConfig (toeplitzShift K n₀) 0 (toeplitzSegmentLength K))
            (toeplitzShift K n₀) (toeplitzSegmentLength K) : ℝ) -
          (segmentParticleCount toeplitzConfig (toeplitzShift K n₀)
            (toeplitzSegmentLength K) : ℝ)) < 0 := by
  rcases toeplitz_instability_relativeHamiltonian hα hμ with
    ⟨K, n₀, hn₀, hL1, hfin, hcount, hham⟩
  refine ⟨K, n₀, hn₀, hL1, hfin, hcount, ?_⟩
  rw [segmentParticleCount_patchExcitation_self]
  rw [toeplitzRelativeHamiltonian_def] at hham
  have hE := twoBodyPatchEnergyDiff_toeplitzConfig_le hα hV_nonneg hV_le hX_gs hn₀
  linarith

end Papers.arxiv_2401_11594
