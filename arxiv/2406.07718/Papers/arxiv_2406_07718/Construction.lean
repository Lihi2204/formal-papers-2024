module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jakob Führer, "Non-spherical
   sets versus lines in Euclidean Ramsey theory", arXiv:2406.07718,
   https://arxiv.org/abs/2406.07718v1, DOI: https://doi.org/10.4153/S0008439525101082. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.EuclideanRamsey
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Countable

/-!
# The Conlon–Führer Euclidean Coloring Construction and Exclusion of Red Copies

Formalization of the explicit two-coloring construction and the exclusion of monochromatic red
isometric copies of a finite non-cospherical configuration from Sections 2.1 and 2.2 of David
Conlon and Jakob Führer, *Non-spherical sets versus lines in Euclidean Ramsey theory*
(`arXiv:2406.07718`).

Given a finite non-cospherical set `X ⊆ EuclideanSpace ℝ (Fin d)`:
1. **Floor and fractional-part congruence bridge**: for every positive integer `p` and real `u`,
   `Int.fract (u / p) = (((⌊u⌋ % p) + Int.fract u) / p)`, so `Int.fract (u / p) < 1 / p` holds if
   and only if `⌊u⌋ % p = 0`.
2. **Conlon–Führer two-coloring**: `conlonFuhrerColoring a p n` colors each
   `x : EuclideanSpace ℝ (Fin n)` with `0` (red) when `⌊a k * ‖x‖ ^ 2⌋ % p = 0` for all `k` and
   `1` (blue) otherwise.
3. **Irrationality after rescaling**: every finite real weight tuple `c : Fin s → ℝ` admits a
   positive scalar `μ > 0` moving `1` outside the `ℚ`-span of `μ • c`; for any `ℚ`-linearly
   independent tuple `a : Fin r → ℝ` whose `ℚ`-span excludes `1`, every nonzero integer combination
   `∑ k, h k * a k` (and its division by `p ≥ 1`) is irrational.
4. **Exclusion of red copies and full parameter package**: rounding errors in the copy-invariant
   weighted squared-norm identity `∑ j, ∑ k, q j k * a k * ‖x j‖ ^ 2 = B'` preclude all points of
   any isometric copy `Y` of `X` from receiving color `0` whenever `∑ j, ∑ k, |q j k| < B'` and
   `2 * B' < p`.

## Main declarations

* `Papers.arxiv_2406_07718.fract_div_natCast_eq`,
  `Papers.arxiv_2406_07718.fract_div_natCast_lt_inv_iff_floor_emod_eq_zero`.
* `Papers.arxiv_2406_07718.conlonFuhrerColoring`,
  `Papers.arxiv_2406_07718.conlonFuhrerColoring_def`,
  `Papers.arxiv_2406_07718.conlonFuhrerColoring_eq_zero_iff`,
  `Papers.arxiv_2406_07718.conlonFuhrerColoring_eq_one_iff`,
  `Papers.arxiv_2406_07718.conlonFuhrerColoring_eq_zero_iff_fract_lt`.
* `Papers.arxiv_2406_07718.exists_pos_mul_notMem_span_rat`,
  `Papers.arxiv_2406_07718.irrational_sum_intCast_mul_of_linearIndependent`,
  `Papers.arxiv_2406_07718.irrational_sum_intCast_mul_div_natCast_of_linearIndependent`.
* `Papers.arxiv_2406_07718.not_forall_floor_emod_eq_zero_of_weighted_sq_eq`,
  `Papers.arxiv_2406_07718.not_exists_areCongruent_conlonFuhrerColoring_eq_zero`,
  `Papers.arxiv_2406_07718.exists_conlonFuhrer_construction_of_not_cospherical`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.07718`):
* Section 2.1 ("The construction") and `\label{non-spherical_eq}`:
  `fract_div_natCast_eq`, `fract_div_natCast_lt_inv_iff_floor_emod_eq_zero`,
  `conlonFuhrerColoring`, `conlonFuhrerColoring_eq_zero_iff_fract_lt`,
  `exists_pos_mul_notMem_span_rat`, `irrational_sum_intCast_mul_of_linearIndependent`,
  `irrational_sum_intCast_mul_div_natCast_of_linearIndependent`, and
  `exists_conlonFuhrer_construction_of_not_cospherical`.
* Section 2.2 ("No red copy of $X$"):
  `not_forall_floor_emod_eq_zero_of_weighted_sq_eq` and
  `not_exists_areCongruent_conlonFuhrerColoring_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_07718

/-! ## Section 1: Floor and Fractional-Part Congruence Bridge -/

section FloorFractBridge

/-- For every positive natural number `p` and real number `u`, the fractional part of `u / p`
equals `(((⌊u⌋ % p) + Int.fract u) / p)` using the nonnegative Euclidean remainder of `⌊u⌋` modulo
`p`. -/
theorem fract_div_natCast_eq {p : ℕ} (hp : 1 ≤ p) (u : ℝ) :
    Int.fract (u / (p : ℝ)) = (((⌊u⌋ % (p : ℤ) : ℤ) : ℝ) + Int.fract u) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_zpos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (by omega)
  have hrem_nonneg : 0 ≤ ⌊u⌋ % (p : ℤ) := Int.emod_nonneg _ hp_zpos.ne'
  have hrem_lt : ⌊u⌋ % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hp_zpos
  refine Int.fract_eq_iff.mpr ⟨?_, ?_, ⌊u⌋ / (p : ℤ), ?_⟩
  · have hrem_r : (0 : ℝ) ≤ ((⌊u⌋ % (p : ℤ) : ℤ) : ℝ) := by exact_mod_cast hrem_nonneg
    exact div_nonneg (add_nonneg hrem_r (Int.fract_nonneg u)) hp_pos.le
  · rw [div_lt_one hp_pos]
    have hrem_le : ((⌊u⌋ % (p : ℤ) : ℤ) : ℝ) + 1 ≤ (p : ℝ) := by
      have hz : ⌊u⌋ % (p : ℤ) + 1 ≤ (p : ℤ) := hrem_lt
      exact_mod_cast hz
    linarith [Int.fract_lt_one u]
  · have hdiv : (⌊u⌋ : ℝ) - ((⌊u⌋ % (p : ℤ) : ℤ) : ℝ) =
        (p : ℝ) * ((⌊u⌋ / (p : ℤ) : ℤ) : ℝ) := by
      have hz : (p : ℤ) * (⌊u⌋ / (p : ℤ)) + ⌊u⌋ % (p : ℤ) = ⌊u⌋ := Int.mul_ediv_add_emod ⌊u⌋ p
      have hzr : (p : ℝ) * ((⌊u⌋ / (p : ℤ) : ℤ) : ℝ) + ((⌊u⌋ % (p : ℤ) : ℤ) : ℝ) = (⌊u⌋ : ℝ) := by
        exact_mod_cast hz
      linarith
    have hu : u = (⌊u⌋ : ℝ) + Int.fract u := (Int.floor_add_fract u).symm
    rw [← sub_div, div_eq_iff hp_pos.ne']
    linarith

/-- For a positive natural number `p` and real number `u`, the fractional part of `u / p` is
strictly less than `1 / p` if and only if `⌊u⌋` is congruent to `0` modulo `p`. -/
theorem fract_div_natCast_lt_inv_iff_floor_emod_eq_zero {p : ℕ} (hp : 1 ≤ p) (u : ℝ) :
    Int.fract (u / (p : ℝ)) < 1 / (p : ℝ) ↔ ⌊u⌋ % (p : ℤ) = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_zpos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (by omega)
  rw [fract_div_natCast_eq hp u, div_lt_div_iff_of_pos_right hp_pos]
  constructor
  · intro hlt
    have hrem_lt_one : ((⌊u⌋ % (p : ℤ) : ℤ) : ℝ) < 1 := by linarith [Int.fract_nonneg u]
    have hrem_lt_one_z : ⌊u⌋ % (p : ℤ) < 1 := by exact_mod_cast hrem_lt_one
    have hrem_nonneg : 0 ≤ ⌊u⌋ % (p : ℤ) := Int.emod_nonneg _ hp_zpos.ne'
    omega
  · intro hzero
    rw [hzero, Int.cast_zero, zero_add]
    exact Int.fract_lt_one u

end FloorFractBridge

/-! ## Section 2: Conlon–Führer Coloring, Rational Rescaling, and Red-Copy Exclusion -/

section Coloring

/-- The Conlon–Führer two-coloring of `EuclideanSpace ℝ (Fin n)` with real scaling tuple
`a : Fin r → ℝ` and modulus `p : ℕ`, assigning color `0` (red) when
`⌊a k * ‖x‖ ^ 2⌋ % (p : ℤ) = 0` for all `k : Fin r`, and color `1` (blue) otherwise. -/
noncomputable def conlonFuhrerColoring {r : ℕ} (a : Fin r → ℝ) (p n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin 2 :=
  if ∀ k : Fin r, ⌊a k * ‖x‖ ^ 2⌋ % (p : ℤ) = 0 then 0 else 1

/-- Definitional equality for `conlonFuhrerColoring`. -/
theorem conlonFuhrerColoring_def {r : ℕ} (a : Fin r → ℝ) (p n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    conlonFuhrerColoring a p n x =
      if ∀ k : Fin r, ⌊a k * ‖x‖ ^ 2⌋ % (p : ℤ) = 0 then 0 else 1 := by
  rfl

@[simp, grind =]
theorem conlonFuhrerColoring_eq_zero_iff {r p n : ℕ} {a : Fin r → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    conlonFuhrerColoring a p n x = 0 ↔ ∀ k : Fin r, ⌊a k * ‖x‖ ^ 2⌋ % (p : ℤ) = 0 := by
  rw [conlonFuhrerColoring_def]
  split_ifs with h
  · simp only [true_iff]
    exact h
  · simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, false_iff]
    exact h

@[simp, grind =]
theorem conlonFuhrerColoring_eq_one_iff {r p n : ℕ} {a : Fin r → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    conlonFuhrerColoring a p n x = 1 ↔ ∃ k : Fin r, ⌊a k * ‖x‖ ^ 2⌋ % (p : ℤ) ≠ 0 := by
  rw [conlonFuhrerColoring_def]
  split_ifs with h
  · simp only [Fin.zero_eq_one_iff, Nat.reduceEqDiff, false_iff, not_exists, Classical.not_not]
    exact h
  · simp only [true_iff]
    push Not at h
    exact h

/-- For `1 ≤ p`, a point `x` receives color `0` (red) under `conlonFuhrerColoring` if and only if
`Int.fract (a k * ‖x‖ ^ 2 / p) < 1 / p` for every coordinate `k : Fin r`. -/
theorem conlonFuhrerColoring_eq_zero_iff_fract_lt {r p n : ℕ} {a : Fin r → ℝ} (hp : 1 ≤ p)
    {x : EuclideanSpace ℝ (Fin n)} :
    conlonFuhrerColoring a p n x = 0 ↔
      ∀ k : Fin r, Int.fract (a k * ‖x‖ ^ 2 / (p : ℝ)) < 1 / (p : ℝ) := by
  rw [conlonFuhrerColoring_eq_zero_iff]
  exact forall_congr' fun k ↦ (fract_div_natCast_lt_inv_iff_floor_emod_eq_zero hp _).symm

end Coloring

section IrrationalityAndRescaling

private lemma not_countable_Ioi_zero : ¬ (Set.Ioi (0 : ℝ)).Countable := by
  intro hcnt
  have huniv : (Set.univ : Set ℝ).Countable := by
    refine ((Set.countable_singleton (0 : ℝ)).union (hcnt.union (hcnt.image Neg.neg))).mono ?_
    intro x _
    rcases lt_trichotomy 0 x with hpos | rfl | hneg
    · exact Or.inr (Or.inl hpos)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨-x, neg_pos.mpr hneg, neg_neg x⟩)
  exact Cardinal.not_countable_real huniv

/-- Every finite real tuple `c : Fin s → ℝ` admits a positive rescaling factor `μ > 0` lying
outside the `ℚ`-span of `c` such that `1` does not belong to the `ℚ`-span of `fun j ↦ μ * c j`. -/
theorem exists_pos_mul_notMem_span_rat {s : ℕ} (c : Fin s → ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ μ ∉ Submodule.span ℚ (Set.range c) ∧
      (1 : ℝ) ∉ Submodule.span ℚ (Set.range fun j ↦ μ * c j) := by
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range c)
  have hV_cnt : (V : Set ℝ).Countable := Set.countable_coe_iff.mp (inferInstanceAs (Countable V))
  let bad : Set ℝ := (V : Set ℝ) ∪ Inv.inv '' (V : Set ℝ)
  have hbad_cnt : bad.Countable := hV_cnt.union (hV_cnt.image Inv.inv)
  have hnot_sub : ¬ Set.Ioi (0 : ℝ) ⊆ bad := fun hsub ↦ not_countable_Ioi_zero (hbad_cnt.mono hsub)
  obtain ⟨μ, hμ_pos, hμ_not_bad⟩ := Set.not_subset.mp hnot_sub
  have hμ_pos' : 0 < μ := hμ_pos
  have hμ_notMem : μ ∉ V := fun hμV ↦ hμ_not_bad (Or.inl hμV)
  have hμ_inv_notMem : μ⁻¹ ∉ V := fun hinvV ↦
    hμ_not_bad (Or.inr ⟨μ⁻¹, hinvV, inv_inv μ⟩)
  refine ⟨μ, hμ_pos', hμ_notMem, fun h1_mem ↦ hμ_inv_notMem ?_⟩
  have hmul_mem : ∀ u ∈ Submodule.span ℚ (Set.range fun j ↦ μ * c j), μ⁻¹ * u ∈ V := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨j, rfl⟩
      rw [inv_mul_cancel_left₀ hμ_pos'.ne']
      exact Submodule.subset_span (Set.mem_range_self j)
    · simp only [mul_zero]
      exact V.zero_mem
    · intro x y _ _ hx hy
      rw [mul_add]
      exact V.add_mem hx hy
    · intro q x _ hx
      have hsmul : μ⁻¹ * (q • x) = q • (μ⁻¹ * x) := by
        simp only [Rat.smul_def, mul_left_comm]
      rw [hsmul]
      exact V.smul_mem q hx
  simpa only [mul_one] using hmul_mem 1 h1_mem

/-- If `a : Fin r → ℝ` is `ℚ`-linearly independent and `1` lies outside its `ℚ`-span, then every
nonzero integer linear combination `∑ k, (h k : ℝ) * a k` is irrational. -/
theorem irrational_sum_intCast_mul_of_linearIndependent {r : ℕ} {a : Fin r → ℝ}
    (hli : LinearIndependent ℚ a) (h1 : (1 : ℝ) ∉ Submodule.span ℚ (Set.range a))
    {h : Fin r → ℤ} (hh : h ≠ 0) :
    Irrational (∑ k : Fin r, (h k : ℝ) * a k) := by
  rintro ⟨q, hq⟩
  have hsum_smul : (∑ k : Fin r, (h k : ℝ) * a k) = ∑ k : Fin r, (h k : ℚ) • a k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Rat.smul_def, Rat.cast_intCast]
  have hq_mem : (q : ℝ) ∈ Submodule.span ℚ (Set.range a) := by
    rw [hq, hsum_smul]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ (h k : ℚ) (Submodule.subset_span (Set.mem_range_self k))
  rcases eq_or_ne q 0 with rfl | hq_ne
  · have hzero : ∑ k : Fin r, (h k : ℚ) • a k = 0 := by
      rw [← hsum_smul, ← hq, Rat.cast_zero]
    have hall : ∀ k : Fin r, (h k : ℚ) = 0 :=
      Fintype.linearIndependent_iff.mp hli (fun k ↦ h k) hzero
    exact hh (funext fun k ↦ Int.cast_eq_zero.mp (hall k))
  · refine h1 ?_
    have hunit := Submodule.smul_mem (Submodule.span ℚ (Set.range a)) q⁻¹ hq_mem
    have hinv_mul : q⁻¹ • (q : ℝ) = (1 : ℝ) := by
      rw [Rat.smul_def, ← Rat.cast_mul, inv_mul_cancel₀ hq_ne, Rat.cast_one]
    rwa [hinv_mul] at hunit

/-- If `1 ≤ p`, `a : Fin r → ℝ` is `ℚ`-linearly independent, and `1` lies outside the `ℚ`-span of
`a`, then every nonzero integer linear combination `∑ k, (h k : ℝ) * (a k / p)` is irrational. -/
theorem irrational_sum_intCast_mul_div_natCast_of_linearIndependent {r p : ℕ} {a : Fin r → ℝ}
    (hp : 1 ≤ p) (hli : LinearIndependent ℚ a) (h1 : (1 : ℝ) ∉ Submodule.span ℚ (Set.range a))
    {h : Fin r → ℤ} (hh : h ≠ 0) :
    Irrational (∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ))) := by
  have hdiv : (∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ))) =
      (∑ k : Fin r, (h k : ℝ) * a k) / (p : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_div_assoc _ _ _).symm
  rw [hdiv]
  exact (irrational_sum_intCast_mul_of_linearIndependent hli h1 hh).div_natCast (by omega)

end IrrationalityAndRescaling

section NoRedCopy

/-- If `∑ j, ∑ k, q j k * a k * ‖x j‖ ^ 2 = B'` with `∑ j, ∑ k, |q j k| < B'` and `2 * B' < p`,
then it is impossible for every floor `⌊a k * ‖x j‖ ^ 2⌋` to be divisible by `p`. -/
theorem not_forall_floor_emod_eq_zero_of_weighted_sq_eq {s r p : ℕ} {q : Fin s → Fin r → ℤ}
    {a : Fin r → ℝ} {B' : ℝ} {E : Type*} [SeminormedAddCommGroup E] {x : Fin s → E}
    (hsum : ∑ j : Fin s, ∑ k : Fin r, (q j k : ℝ) * a k * ‖x j‖ ^ 2 = B')
    (hB' : (∑ j : Fin s, ∑ k : Fin r, |(q j k : ℝ)|) < B') (hp : 2 * B' < (p : ℝ)) :
    ¬ ∀ j : Fin s, ∀ k : Fin r, ⌊a k * ‖x j‖ ^ 2⌋ % (p : ℤ) = 0 := by
  intro hred
  let S : ℤ := ∑ j : Fin s, ∑ k : Fin r, q j k * ⌊a k * ‖x j‖ ^ 2⌋
  have hdvd_S : (p : ℤ) ∣ S :=
    Finset.dvd_sum fun j _ ↦ Finset.dvd_sum fun k _ ↦
      dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (hred j k)) (q j k)
  let θ : Fin s → Fin r → ℝ := fun j k ↦ Int.fract (a k * ‖x j‖ ^ 2)
  have hdiff_eq : B' - (S : ℝ) = ∑ j : Fin s, ∑ k : Fin r, (q j k : ℝ) * θ j k := by
    rw [← hsum]
    dsimp only [S, θ, Int.fract]
    push_cast
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hdiff_le : |B' - (S : ℝ)| ≤ ∑ j : Fin s, ∑ k : Fin r, |(q j k : ℝ)| := by
    rw [hdiff_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hθ_abs : |θ j k| = θ j k := abs_of_nonneg (Int.fract_nonneg _)
    rw [abs_mul, hθ_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le
  have hdiff_lt : |B' - (S : ℝ)| < B' := hdiff_le.trans_lt hB'
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hdiff_lt
  have hp_z : 2 * B' < ((p : ℤ) : ℝ) := by exact_mod_cast hp
  have hS_pos : 0 < S := Int.cast_pos (R := ℝ).mp (by linarith)
  have hS_lt_p : S < (p : ℤ) := Int.cast_lt (R := ℝ).mp (by linarith)
  exact not_le_of_gt hS_lt_p (Int.le_of_dvd hS_pos hdvd_S)

/-- Under the copy-invariant weighted squared-norm equation with `∑ j, ∑ k, |q j k| < B'` and
`2 * B' < p`, no `EuclideanSpace ℝ (Fin n)` contains a monochromatic color-`0` (red) isometric copy
of `X` under `conlonFuhrerColoring`. -/
theorem not_exists_areCongruent_conlonFuhrerColoring_eq_zero {d s r p : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {q : Fin s → Fin r → ℤ} {a : Fin r → ℝ} {B' : ℝ}
    (hB' : (∑ j : Fin s, ∑ k : Fin r, |(q j k : ℝ)|) < B') (hp : 2 * B' < (p : ℝ))
    (hcopy : ∀ (n : ℕ) {Y : Set (EuclideanSpace ℝ (Fin n))}, X.AreCongruent Y →
      ∃ x : Fin s ↪ EuclideanSpace ℝ (Fin n), Set.range x = Y ∧
        ∑ j : Fin s, ∑ k : Fin r, (q j k : ℝ) * a k * ‖x j‖ ^ 2 = B')
    (n : ℕ) :
    ¬ ∃ Y : Set (EuclideanSpace ℝ (Fin n)),
      X.AreCongruent Y ∧ ∀ y ∈ Y, conlonFuhrerColoring a p n y = 0 := by
  rintro ⟨Y, hXY, hred⟩
  obtain ⟨x, hx_range, hx_sum⟩ := hcopy n hXY
  refine not_forall_floor_emod_eq_zero_of_weighted_sq_eq hx_sum hB' hp fun j k ↦ ?_
  have hxj : x j ∈ Y := hx_range ▸ Set.mem_range_self j
  exact (conlonFuhrerColoring_eq_zero_iff.mp (hred (x j) hxj)) k

end NoRedCopy

section ConstructionPackage

private lemma exists_int_basis_decomp {s : ℕ} (c : Fin s → ℝ) (hc_ne : ∃ j : Fin s, c j ≠ 0) :
    ∃ (r D : ℕ) (b : Fin r → ℝ) (q : Fin s → Fin r → ℤ),
      1 ≤ r ∧ 0 < D ∧ LinearIndependent ℚ b ∧
      Submodule.span ℚ (Set.range b) ≤ Submodule.span ℚ (Set.range c) ∧
      ∀ j : Fin s, (D : ℝ) * c j = ∑ k : Fin r, (q j k : ℝ) * b k := by
  classical
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range c)
  have : Module.Finite ℚ V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range c))
  let r : ℕ := Module.finrank ℚ V
  let bV : Module.Basis (Fin r) ℚ V := Module.finBasis ℚ V
  let b : Fin r → ℝ := fun k ↦ (bV k : ℝ)
  let cV : Fin s → V := fun j ↦ ⟨c j, Submodule.subset_span (Set.mem_range_self j)⟩
  let rCoord : Fin s → Fin r → ℚ := fun j k ↦ bV.repr (cV j) k
  have hc_decomp : ∀ j : Fin s, c j = ∑ k : Fin r, (rCoord j k : ℝ) * b k := fun j ↦ by
    have hj : V.subtype (∑ k : Fin r, rCoord j k • bV k) = c j :=
      congrArg Subtype.val (bV.sum_repr (cV j))
    rw [← hj, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [b, Rat.smul_def]
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    obtain ⟨j₀, hj₀⟩ := hc_ne
    have hzero : c j₀ = 0 := by
      rw [hc_decomp j₀]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      exact (Fin.elim0 (hr_eq ▸ k))
    exact hj₀ hzero
  have hb_li : LinearIndependent ℚ b := bV.linearIndependent.map' V.subtype V.ker_subtype
  have hb_span : Submodule.span ℚ (Set.range b) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact (bV k).2
  let D : ℕ := ∏ j : Fin s, ∏ k : Fin r, (rCoord j k).den
  have hD_pos : 0 < D :=
    Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k _ ↦ Rat.den_pos (rCoord j k)
  let q : Fin s → Fin r → ℤ := fun j k ↦ (rCoord j k).num * ((D / (rCoord j k).den : ℕ) : ℤ)
  have hq_rat : ∀ j : Fin s, ∀ k : Fin r, (q j k : ℚ) = (D : ℚ) * rCoord j k := fun j k ↦ by
    have hdvd₁ : (rCoord j k).den ∣ ∏ k' : Fin r, (rCoord j k').den :=
      Finset.dvd_prod_of_mem (fun k' ↦ (rCoord j k').den) (Finset.mem_univ k)
    have hdvd₂ : (∏ k' : Fin r, (rCoord j k').den) ∣ D :=
      Finset.dvd_prod_of_mem (fun j' ↦ ∏ k' : Fin r, (rCoord j' k').den) (Finset.mem_univ j)
    have hdvd : (rCoord j k).den ∣ D := dvd_trans hdvd₁ hdvd₂
    have hmul : ((rCoord j k).den : ℚ) * ((D / (rCoord j k).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    calc
      (q j k : ℚ) = ((rCoord j k).num : ℚ) * ((D / (rCoord j k).den : ℕ) : ℚ) := by
            simp only [q, Int.cast_mul, Int.cast_natCast]
      _ = (rCoord j k * ((rCoord j k).den : ℚ)) * ((D / (rCoord j k).den : ℕ) : ℚ) := by
            rw [Rat.mul_den_eq_num]
      _ = rCoord j k * (((rCoord j k).den : ℚ) * ((D / (rCoord j k).den : ℕ) : ℚ)) :=
            mul_assoc _ _ _
      _ = (D : ℚ) * rCoord j k := by rw [hmul, mul_comm]
  have hq_real : ∀ j : Fin s, ∀ k : Fin r, (q j k : ℝ) = (D : ℝ) * (rCoord j k : ℝ) :=
    fun j k ↦ by exact_mod_cast hq_rat j k
  refine ⟨r, D, b, q, hr_pos, hD_pos, hb_li, hb_span, fun j ↦ ?_⟩
  rw [hc_decomp j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← hq_real j k]

/-- **Conlon–Führer Coloring Construction**: for every finite non-cospherical set
`X ⊆ EuclideanSpace ℝ (Fin d)`, there exist positive dimensions and scaling parameters
`s, r, M, p : ℕ` with `1 ≤ r`, `1 ≤ M`, and `Nat.Prime p`, integer coordinates
`q : Fin s → Fin r → ℤ`, `ℚ`-linearly independent real weights `a : Fin r → ℝ` whose `ℚ`-span
excludes `1`, and `B' : ℝ` satisfying `∑ j, ∑ k, |q j k| < B'`, `2 * B' < p`, irrationality of all
nonzero integer combinations of `a`, the copy-invariant squared-norm equation across all Euclidean
dimensions `n`, and absence of color-`0` (red) congruent copies of `X` under
`conlonFuhrerColoring`. -/
theorem exists_conlonFuhrer_construction_of_not_cospherical {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hfin : X.Finite)
    (hns : ¬ EuclideanGeometry.Cospherical X) :
    ∃ (s r M p : ℕ) (q : Fin s → Fin r → ℤ) (a : Fin r → ℝ) (B' : ℝ),
      1 ≤ r ∧ 1 ≤ M ∧ Nat.Prime p ∧
      (∑ j : Fin s, ∑ k : Fin r, |(q j k : ℝ)|) < B' ∧
      2 * B' < (p : ℝ) ∧
      LinearIndependent ℚ a ∧
      (1 : ℝ) ∉ Submodule.span ℚ (Set.range a) ∧
      (∀ h : Fin r → ℤ, h ≠ 0 → Irrational (∑ k : Fin r, (h k : ℝ) * a k)) ∧
      (∀ (n : ℕ) {Y : Set (EuclideanSpace ℝ (Fin n))}, X.AreCongruent Y →
        ∃ x : Fin s ↪ EuclideanSpace ℝ (Fin n), Set.range x = Y ∧
          ∑ j : Fin s, ∑ k : Fin r, (q j k : ℝ) * a k * ‖x j‖ ^ 2 = B') ∧
      (∀ n : ℕ, ¬ ∃ Y : Set (EuclideanSpace ℝ (Fin n)),
        X.AreCongruent Y ∧ ∀ y ∈ Y, conlonFuhrerColoring a p n y = 0) := by
  obtain ⟨s, _, c₀, B₀, _, hB₀_pos, _, _, hcopy₀⟩ :=
    EuclideanGeometry.exists_zeroSum_sq_norm_areCongruent_of_not_cospherical.{0} hfin hns
  obtain ⟨μ, hμ_pos, _, h1_notMem_c⟩ := exists_pos_mul_notMem_span_rat c₀
  let c : Fin s → ℝ := fun j ↦ μ * c₀ j
  have hc_ne : ∃ j : Fin s, c j ≠ 0 := by
    by_contra hzero
    push Not at hzero
    obtain ⟨x₀, _, _, hx₀_sum⟩ := hcopy₀ (Set.AreCongruent.refl X)
    have hμB₀ : μ * B₀ = 0 := by
      rw [← hx₀_sum, Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← mul_assoc]
      change c j * ‖x₀ j‖ ^ 2 = 0
      rw [hzero j, zero_mul]
    linarith [mul_pos hμ_pos hB₀_pos]
  obtain ⟨r, D, b, q, hr_one, hD_pos, hb_li, hb_span, hc_decomp⟩ := exists_int_basis_decomp c hc_ne
  let B : ℝ := (D : ℝ) * (μ * B₀)
  have hB_pos : 0 < B := mul_pos (Nat.cast_pos.mpr hD_pos) (mul_pos hμ_pos hB₀_pos)
  let Q : ℝ := ∑ j : Fin s, ∑ k : Fin r, |(q j k : ℝ)|
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max 0 (Q / B))
  have hM_pos_real : 0 < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
  have hM_pos : 0 < M := Nat.cast_pos.mp hM_pos_real
  have hM_one : 1 ≤ M := hM_pos
  let B' : ℝ := (M : ℝ) * B
  have hB'_gt : Q < B' := (div_lt_iff₀ hB_pos).mp (lt_of_le_of_lt (le_max_right _ _) hM_gt)
  let a : Fin r → ℝ := fun k ↦ (M : ℝ) * b k
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (2 * B')
  obtain ⟨p, hN₀_le_p, hp_prime⟩ := Nat.exists_infinite_primes N₀
  have hp_gt : 2 * B' < (p : ℝ) := hN₀_gt.trans_le (Nat.cast_le.mpr hN₀_le_p)
  have hM_rat_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have ha_li : LinearIndependent ℚ a := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ k : Fin r, (g k * (M : ℚ)) • b k = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [a, Rat.smul_def, Rat.cast_mul, Rat.cast_natCast, mul_assoc]
    intro k
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hb_li _ hg' k)).resolve_right hM_rat_ne
  have h1_notMem_a : (1 : ℝ) ∉ Submodule.span ℚ (Set.range a) := by
    intro h1a
    refine h1_notMem_c (hb_span ?_)
    have ha_sub : Submodule.span ℚ (Set.range a) ≤ Submodule.span ℚ (Set.range b) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hak : a k = (M : ℚ) • b k := by simp only [a, Rat.smul_def, Rat.cast_natCast]
      rw [hak]
      exact Submodule.smul_mem _ (M : ℚ) (Submodule.subset_span (Set.mem_range_self k))
    exact ha_sub h1a
  have hcopy : ∀ (n : ℕ) {Y : Set (EuclideanSpace ℝ (Fin n))}, X.AreCongruent Y →
      ∃ x : Fin s ↪ EuclideanSpace ℝ (Fin n), Set.range x = Y ∧
        ∑ j : Fin s, ∑ k : Fin r, (q j k : ℝ) * a k * ‖x j‖ ^ 2 = B' := by
    intro n Y hXY
    obtain ⟨x, hx_range, _, hx_sum⟩ := hcopy₀ hXY
    refine ⟨x, hx_range, ?_⟩
    calc
      ∑ j : Fin s, ∑ k : Fin r, (q j k : ℝ) * a k * ‖x j‖ ^ 2
          = ∑ j : Fin s, (M : ℝ) * ((D : ℝ) * c j) * ‖x j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hc_decomp j, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [a]; ring
      _ = (M : ℝ) * ((D : ℝ) * (μ * ∑ j : Fin s, c₀ j * ‖x j‖ ^ 2)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; ring
      _ = B' := by rw [hx_sum]
  refine ⟨s, r, M, p, q, a, B', hr_one, hM_one, hp_prime, hB'_gt, hp_gt, ha_li, h1_notMem_a,
    fun h hh ↦ irrational_sum_intCast_mul_of_linearIndependent ha_li h1_notMem_a hh,
    hcopy, not_exists_areCongruent_conlonFuhrerColoring_eq_zero hB'_gt hp_gt hcopy⟩

end ConstructionPackage

end Papers.arxiv_2406_07718
