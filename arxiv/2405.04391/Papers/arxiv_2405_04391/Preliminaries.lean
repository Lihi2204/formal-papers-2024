module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Karam, "On small densities defined without pseudorandomness", arXiv:2405.04391 (v1),
   https://arxiv.org/abs/2405.04391. Original paper copyright (c) 2024 Thomas Karam, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.CubeEquidistribution
public import PaperLib.Combinatorics.Additive.CubeAnticoncentration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries on Mod-`p` Linear Forms, Support Distance, and Optimality Bounds

This module formalizes Section 1 (`lines 95–180`) of Thomas Karam, *On small densities defined
without pseudorandomness* (`arXiv:2405.04391v1`), building on
`PaperLib.Combinatorics.Additive.{CubeLinearForm,SumsetThreshold}` and
`PaperLib.Combinatorics.Additive.{CubeAnticoncentration,CubeEquidistribution}`. It introduces
the coordinate support metric and support balls on `ZMod p`-linear forms, records the paper-level
Fourier equidistribution, Cauchy–Davenport sumset-threshold, and minimum nonzero fiber
probability bounds, establishes both unshifted and translation-invariant optimality constructions
at pairwise support distance `2 * L - 2`, and proves the inverse-power Boolean-cube density lower
bound for full linear spans of disjoint-support forms.

All declarations in this module live in `Papers.arxiv_2405_04391`.

## Main declarations

* `supportDist`, `supportDist_def`, `supportBall`, `supportBall_def`, `mem_supportBall_iff`,
  `supportDist_self`, `supportDist_symm`, `supportDist_triangle`, `supportDist_eq_zero_iff`,
  `supportDist_of_disjoint`.
* `prop_equidistribution_cube`, `prop_equidistribution_cube_bool`.
* `sumsetThreshold_ineq`, `transSumsetThreshold_ineq`, `sumsetThreshold_eq_of_image_range`,
  `sumsetThreshold_image_range`.
* `prop_nonzero_prob_lower_bound`, `prop_nonzero_prob_lower_bound_of_card_eq_one`,
  `prop_nonzero_prob_lower_bound_of_nonempty`.
* `exists_disjoint_support_sub_of_sumsetThreshold`, `exists_separated_sub_of_transSumsetThreshold`.
* `supportDist_sum_smul_ge_of_disjoint`, `forall_sum_smul_eq_zero_iff`,
  `cubeDensity_bool_sum_smul_eq_zero_ge`, `powerLowerBound_boolCube_of_disjoint`,
  `exists_powerLowerBound_boolCube`.

## Source correspondence

* Section 1.1, Proposition `\ref{equidistribution for k-tuples of mod-p forms}`:
  `prop_equidistribution_cube`, `prop_equidistribution_cube_bool`.
* Section 1.2, equation `\eqref{inequality on L}` and equality remark (`lines 128–135`):
  `sumsetThreshold_ineq`, `transSumsetThreshold_ineq`, `sumsetThreshold_eq_of_image_range`,
  `sumsetThreshold_image_range`.
* Section 1.2, optimality remark for Theorem `\ref{Main result}` (`line 155`):
  `exists_disjoint_support_sub_of_sumsetThreshold`, `exists_separated_sub_of_transSumsetThreshold`.
* Section 1.2, Proposition `\ref{Lower bound on non-zero probabilities}` (`line 161`):
  `prop_nonzero_prob_lower_bound`, `prop_nonzero_prob_lower_bound_of_card_eq_one`,
  `prop_nonzero_prob_lower_bound_of_nonempty`.
* Section 1.2, Example `\ref{Conclusion not too far from optimal bounds in main theorem}`
  (`lines 165–169`): `powerLowerBound_boolCube_of_disjoint`, `exists_powerLowerBound_boolCube`.
* Section 1.2, support distance and balls (`line 179`): `supportDist`, `supportBall`.

## Formalization Notes

* In Proposition `\ref{equidistribution for k-tuples of mod-p forms}` (`line 105` of
  `arXiv:2405.04391v1`), the display writes $x \in \{0, 1\}^n$ after introducing $S \subseteq
  \mathbb{F}_p$ with $|S| \ge 2$, while the proof (`line 111`) establishes the bound on $S^n$;
  both `prop_equidistribution_cube` ($S^n$) and `prop_equidistribution_cube_bool` ($\{0, 1\}^n$)
  are formalized here.
* In the optimality remark (`line 155` of `arXiv:2405.04391v1`), forming $L(S, E) - 1$ summands
  requires $1 \le L(S, E)$ (`exists_disjoint_support_sub_of_sumsetThreshold`), whereas $L(S, E) = 0$
  when $0 \in S$ and $0 \notin E$; for arbitrary nonempty $E \subsetneq \mathbb{F}_p$, adding a
  shared coordinate offset realizes $L^*(S, E) \ge 1$ at pairwise support distance
  $2 L^*(S, E) - 2$ with cube density at least $|S|^{-1}$
  (`exists_separated_sub_of_transSumsetThreshold`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_04391

open Function LinearMap
open scoped BigOperators Pointwise

/-! ### Support Distance and Support Balls on Mod-`p` Linear Forms -/

section SupportDist

variable {p n : ℕ}

/-- The coordinate support distance between two `ZMod p`-linear forms `φ` and `ψ`, defined as the
cardinality of `(φ - ψ).zmodSupport`. -/
def supportDist (φ ψ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) : ℕ :=
  (φ - ψ).zmodSupport.card

/-- Definitional unfolding of `supportDist`. -/
theorem supportDist_def (φ ψ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist φ ψ = (φ - ψ).zmodSupport.card := by rfl

/-- The closed ball of radius `r` centered at `φ₀` with respect to `supportDist`. -/
def supportBall (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (r : ℕ) :
    Set ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :=
  {φ | supportDist φ φ₀ ≤ r}

/-- Definitional unfolding of `supportBall`. -/
theorem supportBall_def (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (r : ℕ) :
    supportBall φ₀ r = {φ | supportDist φ φ₀ ≤ r} := by rfl

/-- Membership characterization for `supportBall`. -/
@[simp, grind =]
theorem mem_supportBall_iff {φ φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p} {r : ℕ} :
    φ ∈ supportBall φ₀ r ↔ supportDist φ φ₀ ≤ r := by
  rw [supportBall_def]; rfl

/-- The support distance from any linear form to itself is `0`. -/
@[simp]
theorem supportDist_self (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) : supportDist φ φ = 0 := by
  rw [supportDist_def, sub_self, zmodSupport_zero, Finset.card_empty]

/-- Symmetry of `supportDist`. -/
theorem supportDist_symm (φ ψ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist φ ψ = supportDist ψ φ := by
  rw [supportDist_def, supportDist_def, ← neg_sub ψ φ, zmodSupport_neg]

/-- Triangle inequality for `supportDist`. -/
theorem supportDist_triangle (φ ψ χ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist φ χ ≤ supportDist φ ψ + supportDist ψ χ := by
  rw [supportDist_def, supportDist_def, supportDist_def, show φ - χ = (φ - ψ) + (ψ - χ) by abel]
  exact card_zmodSupport_add_le (φ - ψ) (ψ - χ)

/-- Two linear forms have support distance `0` if and only if they are equal. -/
@[simp]
theorem supportDist_eq_zero_iff {φ ψ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p} :
    supportDist φ ψ = 0 ↔ φ = ψ := by
  rw [supportDist_def, Finset.card_eq_zero, zmodSupport_eq_empty_iff, sub_eq_zero]

/-- Support distance to `0` equals coordinate support cardinality. -/
@[simp] theorem supportDist_zero_right (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist φ 0 = φ.zmodSupport.card := by rw [supportDist_def, sub_zero]

/-- Support distance from `0` equals coordinate support cardinality. -/
@[simp] theorem supportDist_zero_left (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist 0 φ = φ.zmodSupport.card := by rw [supportDist_def, zero_sub, zmodSupport_neg]

/-- Left translation invariance of `supportDist`. -/
@[simp] theorem supportDist_add_left (χ φ ψ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist (χ + φ) (χ + ψ) = supportDist φ ψ := by
  rw [supportDist_def, supportDist_def, add_sub_add_left_eq_sub]

/-- Right translation invariance of `supportDist`. -/
@[simp] theorem supportDist_add_right (φ ψ χ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist (φ + χ) (ψ + χ) = supportDist φ ψ := by
  rw [supportDist_def, supportDist_def, add_sub_add_right_eq_sub]

/-- If `φ` and `ψ` have disjoint coordinate supports, then the support of `φ - ψ` is the union
of their supports. -/
theorem zmodSupport_sub_of_disjoint {φ ψ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (h : Disjoint φ.zmodSupport ψ.zmodSupport) :
    (φ - ψ).zmodSupport = φ.zmodSupport ∪ ψ.zmodSupport := by
  refine Finset.Subset.antisymm (zmodSupport_sub_subset φ ψ) fun i hi ↦ ?_
  rw [Finset.mem_union] at hi; rw [mem_zmodSupport_iff, LinearMap.sub_apply]
  rcases hi with hiφ | hiψ
  · have hiψ0 : ψ (Pi.single i 1) = 0 :=
      not_ne_iff.mp ((mem_zmodSupport_iff ψ i).not.mp (Finset.disjoint_left.mp h hiφ))
    rw [hiψ0, sub_zero]; exact (mem_zmodSupport_iff φ i).mp hiφ
  · have hiφ0 : φ (Pi.single i 1) = 0 :=
      not_ne_iff.mp ((mem_zmodSupport_iff φ i).not.mp (Finset.disjoint_right.mp h hiψ))
    rw [hiφ0, zero_sub, neg_ne_zero]; exact (mem_zmodSupport_iff ψ i).mp hiψ

/-- If `φ` and `ψ` have disjoint coordinate supports, their support distance equals the sum of
their support cardinalities. -/
theorem supportDist_of_disjoint {φ ψ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (h : Disjoint φ.zmodSupport ψ.zmodSupport) :
    supportDist φ ψ = φ.zmodSupport.card + ψ.zmodSupport.card := by
  rw [supportDist_def, zmodSupport_sub_of_disjoint h, Finset.card_union_of_disjoint h]

/-- Every linear form belongs to the closed support ball of radius `r` centered at itself. -/
theorem self_mem_supportBall (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (r : ℕ) :
    φ₀ ∈ supportBall φ₀ r := by simp

/-- Monotonicity of `supportBall` in the radius. -/
theorem supportBall_mono {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p} {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : supportBall φ₀ r₁ ⊆ supportBall φ₀ r₂ :=
  fun _ hφ ↦ (mem_supportBall_iff.mp hφ).trans h

/-- The closed support ball of radius `0` centered at `φ₀` is the singleton `{φ₀}`. -/
theorem supportBall_zero (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportBall φ₀ 0 = {φ₀} := by ext φ; simp

end SupportDist

/-! ### Fourier Equidistribution and Nonzero Fiber Probability Bounds -/

section PreliminaryPropositions

/-- Fourier equidistribution bound on `S ^ n` (`2 ≤ S.card`) for an `r`-separated `k`-tuple of
`ZMod p`-linear forms. -/
theorem prop_equidistribution_cube {p n k r : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card) {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsep : LinearMap.IsSeparated r φ) (y : Fin k → ZMod p) :
    |Finset.cubeDensity S (fun x ↦ ∀ i, φ i x = y i) - (p : ℝ)⁻¹ ^ k| ≤
      (1 - (p : ℝ)⁻¹ ^ 2) ^ r :=
  abs_cubeDensity_sub_inv_pow_le hS hsep y

/-- Fourier equidistribution bound on `{0, 1} ^ n` for an `r`-separated `k`-tuple of
`ZMod p`-linear forms. -/
theorem prop_equidistribution_cube_bool {p n k r : ℕ} [Fact p.Prime]
    {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsep : LinearMap.IsSeparated r φ) (y : Fin k → ZMod p) :
    |Finset.cubeDensity ({0, 1} : Finset (ZMod p)) (fun x ↦ ∀ i, φ i x = y i) -
        (p : ℝ)⁻¹ ^ k| ≤ (1 - (p : ℝ)⁻¹ ^ 2) ^ r :=
  abs_cubeDensity_bool_sub_inv_pow_le hsep y

/-- Lower bound dichotomy for nonzero fiber probabilities on `S ^ n` when `2 ≤ S.card`. -/
theorem prop_nonzero_prob_lower_bound {p n : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ S.card) (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (y : ZMod p) :
    Finset.cubeDensity S (fun x ↦ φ x = y) = 0 ∨
      Finset.minNonzeroCubeProb p S ≤ Finset.cubeDensity S (fun x ↦ φ x = y) :=
  cubeDensity_eq_zero_or_ge hS φ y

/-- Singleton-alphabet case (`S.card = 1`) of the fiber probability dichotomy (`0` or `1`). -/
theorem prop_nonzero_prob_lower_bound_of_card_eq_one {p n : ℕ} {S : Finset (ZMod p)}
    (hS : S.card = 1) (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (y : ZMod p) :
    Finset.cubeDensity S (fun x ↦ φ x = y) = 0 ∨ Finset.cubeDensity S (fun x ↦ φ x = y) = 1 :=
  cubeDensity_eq_zero_or_one_of_card_eq_one hS φ y

/-- Unified fiber probability dichotomy for any nonempty alphabet `S ⊆ ZMod p`. -/
theorem prop_nonzero_prob_lower_bound_of_nonempty {p n : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : S.Nonempty) (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (y : ZMod p) :
    Finset.cubeDensity S (fun x ↦ φ x = y) = 0 ∨
      (if 2 ≤ S.card then Finset.minNonzeroCubeProb p S else 1) ≤
        Finset.cubeDensity S (fun x ↦ φ x = y) := by
  by_cases hS2 : 2 ≤ S.card
  · simpa [hS2] using prop_nonzero_prob_lower_bound hS2 φ y
  · have hS1 : S.card = 1 := by have := hS.card_pos; omega
    rcases prop_nonzero_prob_lower_bound_of_card_eq_one hS1 φ y with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by simp [hS2, h1])

end PreliminaryPropositions

/-! ### Cauchy–Davenport Sumset Threshold Inequalities and Equality Witnesses -/

section SumsetThresholdIneq

/-- Cauchy–Davenport upper bound chain on `Finset.sumsetThreshold`: for any `S : Finset (ZMod p)`
and nonempty `E : Finset (ZMod p)`,
`Finset.sumsetThreshold S E ≤ (E.card - 1) / (S.card - 1) + 1 ≤ E.card`. -/
theorem sumsetThreshold_ineq {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    {E : Finset (ZMod p)} (hE : E.Nonempty) :
    Finset.sumsetThreshold S E ≤ (E.card - 1) / (S.card - 1) + 1 ∧
      (E.card - 1) / (S.card - 1) + 1 ≤ E.card := by
  refine ⟨by simpa [hE] using Finset.sumsetThreshold_le S E, ?_⟩
  have hpos : 1 ≤ E.card := hE.card_pos
  have hdiv : (E.card - 1) / (S.card - 1) ≤ E.card - 1 := Nat.div_le_self _ _
  omega

/-- Cauchy–Davenport upper bound chain on `Finset.transSumsetThreshold`: for any
`S : Finset (ZMod p)` and nonempty `E : Finset (ZMod p)`,
`Finset.transSumsetThreshold S E ≤ (E.card - 1) / (S.card - 1) + 1 ≤ E.card`. -/
theorem transSumsetThreshold_ineq {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    {E : Finset (ZMod p)} (hE : E.Nonempty) :
    Finset.transSumsetThreshold S E ≤ (E.card - 1) / (S.card - 1) + 1 ∧
      (E.card - 1) / (S.card - 1) + 1 ≤ E.card :=
  ⟨by simpa [hE] using Finset.transSumsetThreshold_le S E, (sumsetThreshold_ineq S hE).2⟩

private lemma mem_sum_one_smul_image_range {p s : ℕ} :
    ∀ {m : ℕ} {z : ZMod p},
      z ∈ ∑ _i : Fin m, (1 : ZMod p) • (Finset.range s).image (Nat.cast : ℕ → ZMod p) →
        ∃ a : ℕ, a ≤ m * (s - 1) ∧ z = (a : ZMod p)
  | 0, z, hz => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_zero] at hz
    exact ⟨0, Nat.zero_le _, by simp [hz]⟩
  | m + 1, z, hz => by
    rw [Fin.sum_univ_castSucc] at hz
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨a₁, ha₁, rfl⟩ := mem_sum_one_smul_image_range hz₁
    obtain ⟨w, hw, hw_eq⟩ := Finset.mem_smul_finset.mp hz₂
    rw [one_smul] at hw_eq; subst hw_eq
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hw
    have ha₂_lt : a₂ < s := Finset.mem_range.mp ha₂
    exact ⟨a₁ + a₂, by rw [Nat.add_mul, Nat.one_mul]; omega, by push_cast; rfl⟩

/-- Equality witness for the Cauchy–Davenport threshold bound: when `2 ≤ S.card`, `E` is nonempty
and `E ≠ Finset.univ`, `S = {0, 1, ..., |S| - 1}`, and `E = {0, 1, ..., |E| - 1}` in `ZMod p`,
`Finset.sumsetThreshold S E` attains `(E.card - 1) / (S.card - 1) + 1`. -/
theorem sumsetThreshold_eq_of_image_range {p : ℕ} [Fact p.Prime]
    {S E : Finset (ZMod p)} (hS : 2 ≤ S.card) (hEne : E.Nonempty) (hE : E ≠ Finset.univ)
    (hS_eq : S = (Finset.range S.card).image (Nat.cast : ℕ → ZMod p))
    (hE_eq : E = (Finset.range E.card).image (Nat.cast : ℕ → ZMod p)) :
    Finset.sumsetThreshold S E = (E.card - 1) / (S.card - 1) + 1 := by
  refine le_antisymm (sumsetThreshold_ineq S hEne).1 ?_
  let q : ℕ := (E.card - 1) / (S.card - 1)
  change q + 1 ≤ Finset.sumsetThreshold S E
  by_contra hlt
  have hle : Finset.sumsetThreshold S E ≤ q := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
  refine Finset.sumsetThreshold_spec hS hE q hle (fun _ ↦ 1) (fun _ ↦ one_ne_zero) fun z hz ↦ ?_
  rw [hS_eq] at hz
  obtain ⟨a, ha_le, rfl⟩ := mem_sum_one_smul_image_range hz
  have hq_mul : q * (S.card - 1) ≤ E.card - 1 := Nat.div_mul_le_self (E.card - 1) (S.card - 1)
  have ha_lt : a < E.card := by have := hEne.card_pos; omega
  rw [hE_eq]; exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha_lt, rfl⟩

private lemma card_image_range_natCast {p m : ℕ} (hm : m ≤ p) :
    ((Finset.range m).image (Nat.cast : ℕ → ZMod p)).card = m := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha_lt : a < p := (Finset.mem_range.mp ha).trans_le hm
  have hb_lt : b < p := (Finset.mem_range.mp hb).trans_le hm
  have hval := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval

/-- Explicit initial-interval witness for `Finset.sumsetThreshold`: for `2 ≤ s ≤ p` and
`1 ≤ e < p`, the intervals `S = {0, ..., s - 1}` and `E = {0, ..., e - 1}` in `ZMod p` have
cardinalities `s` and `e` and satisfy `Finset.sumsetThreshold S E = (e - 1) / (s - 1) + 1`. -/
theorem sumsetThreshold_image_range {p s e : ℕ} [Fact p.Prime]
    (hs : 2 ≤ s) (hsp : s ≤ p) (he : 1 ≤ e) (hep : e < p) :
    let S : Finset (ZMod p) := (Finset.range s).image (Nat.cast : ℕ → ZMod p)
    let E : Finset (ZMod p) := (Finset.range e).image (Nat.cast : ℕ → ZMod p)
    S.card = s ∧ E.card = e ∧ Finset.sumsetThreshold S E = (e - 1) / (s - 1) + 1 := by
  intro S E
  have hS_card : S.card = s := card_image_range_natCast hsp
  have hE_card : E.card = e := card_image_range_natCast hep.le
  have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
  have hE_univ : E ≠ Finset.univ := fun heq ↦ by
    have hcard_univ : E.card = p := by rw [heq, Finset.card_univ, ZMod.card]
    omega
  have heq := sumsetThreshold_eq_of_image_range (S := S) (E := E)
    (by omega) hEne hE_univ (by simp [S, hS_card]) (by simp [E, hE_card])
  exact ⟨hS_card, hE_card, by rwa [hS_card, hE_card] at heq⟩

end SumsetThresholdIneq

/-! ### Optimality Constructions and Power Lower Bounds on `{0, 1} ^ n` -/

section BlockConstruction

private lemma mul_add_lt_of_lt {m a b t : ℕ} (hab : a < b) (ht : t < m) :
    a * m + t < b * m :=
  calc
    a * m + t < a * m + m := Nat.add_lt_add_left ht _
    _ = (a + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ b * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hab)

private def blockCoord {k m n : ℕ} (off : ℕ) (hbound : off + k * m ≤ n)
    (i : Fin k) (t : Fin m) : Fin n :=
  ⟨off + i.1 * m + t.1, by have := mul_add_lt_of_lt i.2 t.2; omega⟩

private lemma blockCoord_injective {k m n : ℕ} (off : ℕ) (hbound : off + k * m ≤ n)
    {i₁ i₂ : Fin k} {t₁ t₂ : Fin m}
    (h : blockCoord off hbound i₁ t₁ = blockCoord off hbound i₂ t₂) :
    i₁ = i₂ ∧ t₁ = t₂ := by
  have hval : off + i₁.1 * m + t₁.1 = off + i₂.1 * m + t₂.1 := congrArg Fin.val h
  have hi_eq : i₁.1 = i₂.1 := by
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
    · have := mul_add_lt_of_lt hlt t₁.2; omega
    · exact heq
    · have := mul_add_lt_of_lt hgt t₂.2; omega
  exact ⟨Fin.ext hi_eq, Fin.ext (by rw [hi_eq] at hval; omega)⟩

private def blockLinearForm {p k m n : ℕ} (off : ℕ) (hbound : off + k * m ≤ n)
    (c : Fin m → ZMod p) (i : Fin k) : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  ∑ t : Fin m, c t •
    LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n ↦ ZMod p) (blockCoord off hbound i t)

private lemma blockLinearForm_apply {p k m n : ℕ} (off : ℕ) (hbound : off + k * m ≤ n)
    (c : Fin m → ZMod p) (i : Fin k) (x : Fin n → ZMod p) :
    blockLinearForm off hbound c i x = ∑ t : Fin m, c t * x (blockCoord off hbound i t) := by
  simp [blockLinearForm, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

private lemma blockLinearForm_zmodSupport {p k m n : ℕ} [Fact p.Prime]
    (off : ℕ) (hbound : off + k * m ≤ n) {c : Fin m → ZMod p} (hc : ∀ t, c t ≠ 0) (i : Fin k) :
    (blockLinearForm off hbound c i).zmodSupport =
      Finset.univ.image (blockCoord off hbound i) := by
  ext z; rw [mem_zmodSupport_iff, blockLinearForm_apply, Finset.mem_image]
  refine ⟨fun hne ↦ ?_, ?_⟩
  · by_contra hnot; push Not at hnot
    exact hne (Finset.sum_eq_zero fun t _ ↦ by
      simp [Pi.single_eq_of_ne (hnot t (Finset.mem_univ t))])
  · rintro ⟨t₀, _, rfl⟩
    rw [Finset.sum_eq_single t₀]
    · simp [hc t₀]
    · intro t _ ht
      simp [Pi.single_eq_of_ne fun heq ↦ ht (blockCoord_injective off hbound heq).2]
    · exact fun ht₀ ↦ absurd (Finset.mem_univ t₀) ht₀

private lemma blockLinearForm_card_zmodSupport {p k m n : ℕ} [Fact p.Prime]
    (off : ℕ) (hbound : off + k * m ≤ n) {c : Fin m → ZMod p} (hc : ∀ t, c t ≠ 0) (i : Fin k) :
    (blockLinearForm off hbound c i).zmodSupport.card = m := by
  rw [blockLinearForm_zmodSupport off hbound hc i,
    Finset.card_image_of_injective _ fun t₁ t₂ h ↦ (blockCoord_injective off hbound h).2,
    Finset.card_univ, Fintype.card_fin]

private lemma blockLinearForm_pairwise_disjoint {p k m n : ℕ} [Fact p.Prime]
    (off : ℕ) (hbound : off + k * m ≤ n) {c : Fin m → ZMod p} (hc : ∀ t, c t ≠ 0) :
    Pairwise (Disjoint on fun i ↦ (blockLinearForm off hbound c i).zmodSupport) := by
  intro i₁ i₂ hne
  rw [Function.onFun, blockLinearForm_zmodSupport off hbound hc i₁,
    blockLinearForm_zmodSupport off hbound hc i₂, Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hz₁
  obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp hz₂
  exact hne (blockCoord_injective off hbound heq.symm).1

private lemma sum_mul_mem_sum_smul {p : ℕ} {S : Finset (ZMod p)} :
    ∀ {m : ℕ} (c : Fin m → ZMod p) (u : Fin m → ZMod p),
      (∀ t, u t ∈ S) → ∑ t : Fin m, c t * u t ∈ ∑ t : Fin m, c t • S
  | 0, _, _, _ => by simp
  | m + 1, c, u, hu => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact Finset.add_mem_add
      (sum_mul_mem_sum_smul (fun t ↦ c (Fin.castSucc t)) (fun t ↦ u (Fin.castSucc t))
        fun t ↦ hu (Fin.castSucc t))
      (Finset.mem_smul_finset.mpr ⟨u (Fin.last m), hu (Fin.last m), smul_eq_mul _ _⟩)

private lemma cubeDensity_coord_eq {α : Type*} {n : ℕ} {S : Finset α}
    (i₀ : Fin n) {s₀ : α} (hs₀ : s₀ ∈ S) :
    Finset.cubeDensity S (fun x : Fin n → α ↦ x i₀ = s₀) = (S.card : ℝ)⁻¹ := by
  classical
  let F : Fin n → Finset α := fun i ↦ if i = i₀ then {s₀} else S
  have hfilter : ((Fintype.piFinset fun _ : Fin n ↦ S).filter fun x ↦ x i₀ = s₀) =
      Fintype.piFinset F := by
    ext x; simp only [Finset.mem_filter, Fintype.mem_piFinset, F]
    refine ⟨fun ⟨hxS, hx0⟩ i ↦ ?_, fun hxF ↦ ⟨fun i ↦ ?_, by simpa using hxF i₀⟩⟩
    · split_ifs with hi <;> [simp [hi, hx0]; exact hxS i]
    · specialize hxF i; split_ifs at hxF with hi
      · exact Finset.mem_singleton.mp hxF ▸ hs₀
      · exact hxF
  have hcard : (Fintype.piFinset F).card = S.card ^ (n - 1) := by
    rw [Fintype.card_piFinset,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ (F i).card) (Finset.mem_univ i₀)]
    have htail : ∏ i ∈ Finset.univ.erase i₀, (F i).card = S.card ^ (n - 1) := by
      calc
        ∏ i ∈ Finset.univ.erase i₀, (F i).card
            = ∏ _i ∈ Finset.univ.erase i₀, S.card :=
              Finset.prod_congr rfl fun i hi ↦ by simp [F, (Finset.mem_erase.mp hi).1]
        _ = S.card ^ (n - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                Finset.card_univ, Fintype.card_fin]
    have hhead : (F i₀).card = 1 := by simp [F]
    rw [hhead, htail, one_mul]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s₀, hs₀⟩)
  have hpow_ne : (S.card : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hS_pos.ne'
  have hn1 : 1 ≤ n := by have := i₀.2; omega
  rw [Finset.cubeDensity_def, hfilter, hcard, Nat.cast_pow,
    show (S.card : ℝ) ^ n = (S.card : ℝ) * (S.card : ℝ) ^ (n - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hn1],
    div_mul_eq_div_div, div_right_comm, div_self hpow_ne, one_div]

end BlockConstruction

section Optimality

/-- Optimality of the pairwise support distance bound for `L := Finset.sumsetThreshold S E` when
`2 ≤ S.card`, `E ≠ Finset.univ`, `1 ≤ L`, and `k * (L - 1) ≤ n`: there exist `k` linear forms with
pairwise disjoint supports of size `L - 1` (hence pairwise support distance `2 * L - 2`) that map
every point of `S ^ n` into `E` (achieving cube density `1`). -/
theorem exists_disjoint_support_sub_of_sumsetThreshold {p n k : ℕ} [Fact p.Prime]
    {S E : Finset (ZMod p)} (hS : 2 ≤ S.card) (hE : E ≠ Finset.univ)
    (hL : 1 ≤ Finset.sumsetThreshold S E)
    (hn : k * (Finset.sumsetThreshold S E - 1) ≤ n) :
    ∃ φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
      Pairwise (Disjoint on fun i ↦ (φ i).zmodSupport) ∧
        (∀ i, (φ i).zmodSupport.card = Finset.sumsetThreshold S E - 1) ∧
        (∀ i j, i ≠ j →
          supportDist (φ j) (φ i) = 2 * Finset.sumsetThreshold S E - 2) ∧
        (∀ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), ∀ i, φ i x ∈ E) ∧
        Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E) = 1 := by
  let L : ℕ := Finset.sumsetThreshold S E
  obtain ⟨m, hm_ge, c, hc, hsub⟩ := Finset.sumsetThreshold_min (S := S) (E := E)
    (m := L - 1) (by dsimp [L]; omega)
  have hm_lt : m < L := by
    by_contra hge
    exact Finset.sumsetThreshold_spec hS hE m (Nat.le_of_not_lt hge) c hc hsub
  have hm_eq : m = L - 1 := by omega
  subst hm_eq
  have hbound : 0 + k * (L - 1) ≤ n := by simpa [L] using hn
  let φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := blockLinearForm 0 hbound c
  have hdisj : Pairwise (Disjoint on fun i ↦ (φ i).zmodSupport) :=
    blockLinearForm_pairwise_disjoint 0 hbound hc
  have hcard : ∀ i, (φ i).zmodSupport.card = L - 1 :=
    blockLinearForm_card_zmodSupport 0 hbound hc
  have hmem : ∀ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), ∀ i, φ i x ∈ E := fun x hx i ↦ by
    rw [Fintype.mem_piFinset] at hx; dsimp [φ]; rw [blockLinearForm_apply]
    exact hsub (sum_mul_mem_sum_smul c _ fun t ↦ hx _)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨φ, hdisj, hcard, fun i j hij ↦ ?_, hmem,
    (Finset.cubeDensity_eq_one_iff hSne _).mpr hmem⟩
  rw [supportDist_of_disjoint (hdisj hij.symm), hcard j, hcard i]
  dsimp [L] at hL ⊢; omega

/-- Translation-invariant optimality of the pairwise support distance bound for
`L* := Finset.transSumsetThreshold S E` when `2 ≤ S.card`, `E ≠ Finset.univ`, `E` is nonempty,
and `1 + k * (L* - 1) ≤ n`: there exist `k` linear forms at pairwise support distance `2 * L* - 2`
whose conjunction `∀ i, φ i x ∈ E` holds on `S ^ n` with cube density at least `(S.card : ℝ)⁻¹`. -/
theorem exists_separated_sub_of_transSumsetThreshold {p n k : ℕ} [Fact p.Prime]
    {S E : Finset (ZMod p)} (hS : 2 ≤ S.card) (hE : E ≠ Finset.univ)
    (hEne : E.Nonempty) (hn : 1 + k * (Finset.transSumsetThreshold S E - 1) ≤ n) :
    ∃ φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
      (∀ i j, i ≠ j →
        supportDist (φ j) (φ i) = 2 * Finset.transSumsetThreshold S E - 2) ∧
        (S.card : ℝ)⁻¹ ≤ Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E) := by
  let Lstar : ℕ := Finset.transSumsetThreshold S E
  have hLstar_ge : 1 ≤ Lstar := Finset.one_le_transSumsetThreshold hS hE hEne
  obtain ⟨y₀, _, hy₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (ZMod p))
    ⟨0, Finset.mem_univ 0⟩ (fun y ↦ Finset.sumsetThreshold S (E.image (· - y)))
  have hL_y₀ : Finset.sumsetThreshold S (E.image (· - y₀)) = Lstar := by
    rw [← hy₀_eq, ← Finset.transSumsetThreshold_def]
  have hE_y₀ : E.image (· - y₀) ≠ Finset.univ := fun heq ↦ by
    have hlt : E.card < (Finset.univ : Finset (ZMod p)).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hE)
    have hle : (Finset.univ : Finset (ZMod p)).card ≤ E.card :=
      (by rw [heq] : (Finset.univ : Finset (ZMod p)).card = (E.image (· - y₀)).card).trans_le
        Finset.card_image_le
    omega
  obtain ⟨m, hm_ge, c, hc, hsub⟩ := Finset.sumsetThreshold_min (S := S)
    (E := E.image (· - y₀)) (m := Lstar - 1) (by omega)
  have hm_lt : m < Lstar := by
    by_contra hge
    exact Finset.sumsetThreshold_spec hS hE_y₀ m
      (hL_y₀.symm ▸ Nat.le_of_not_lt hge) c hc hsub
  have hm_eq : m = Lstar - 1 := by omega
  subst hm_eq
  obtain ⟨s₀, hs₀_erase⟩ : (S.erase 0).Nonempty :=
    Finset.card_pos.mp (by have := Finset.pred_card_le_card_erase (s := S) (a := 0); omega)
  have hs₀_ne : s₀ ≠ 0 := (Finset.mem_erase.mp hs₀_erase).1
  have hs₀_mem : s₀ ∈ S := (Finset.mem_erase.mp hs₀_erase).2
  let i₀ : Fin n := ⟨0, by omega⟩
  let φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    (y₀ * s₀⁻¹) • LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n ↦ ZMod p) i₀
  let ψ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := blockLinearForm 1 hn c
  let φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := fun i ↦ φ₀ + ψ i
  have hdisj : Pairwise (Disjoint on fun i ↦ (ψ i).zmodSupport) :=
    blockLinearForm_pairwise_disjoint 1 hn hc
  have hcard : ∀ i, (ψ i).zmodSupport.card = Lstar - 1 :=
    blockLinearForm_card_zmodSupport 1 hn hc
  refine ⟨φ, fun i j hij ↦ ?_, ?_⟩
  · dsimp [φ]
    rw [supportDist_add_left, supportDist_of_disjoint (hdisj hij.symm), hcard j, hcard i]
    dsimp [Lstar] at hLstar_ge ⊢; omega
  · rw [← cubeDensity_coord_eq i₀ hs₀_mem]
    refine Finset.cubeDensity_mono fun x hx hx0 i ↦ ?_
    rw [Fintype.mem_piFinset] at hx
    have hφ₀x : φ₀ x = y₀ := by
      simp [φ₀, LinearMap.smul_apply, smul_eq_mul, hx0, mul_assoc, inv_mul_cancel₀ hs₀_ne]
    have hψx : ψ i x ∈ E.image (· - y₀) := by
      dsimp [ψ]; rw [blockLinearForm_apply]
      exact hsub (sum_mul_mem_sum_smul c _ fun t ↦ hx _)
    obtain ⟨e, heE, he_eq⟩ := Finset.mem_image.mp hψx
    have hφx : φ i x = e := by dsimp [φ]; rw [hφ₀x, ← he_eq, add_sub_cancel]
    rwa [hφx]

end Optimality

section PowerLowerBound

/-- If `ψ : Fin t → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p` have pairwise disjoint supports each of
cardinality at least `r`, then any two distinct linear combinations `∑ j, a j • ψ j` and
`∑ j, b j • ψ j` (`a ≠ b`) have support distance at least `r`. -/
theorem supportDist_sum_smul_ge_of_disjoint {p n r t : ℕ} [Fact p.Prime]
    {ψ : Fin t → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hdisj : Pairwise (Disjoint on fun j ↦ (ψ j).zmodSupport))
    (hsupp : ∀ j, r ≤ (ψ j).zmodSupport.card)
    {a b : Fin t → ZMod p} (hab : a ≠ b) :
    r ≤ supportDist (∑ j, b j • ψ j) (∑ j, a j • ψ j) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin t, a j₀ ≠ b j₀ := by
    by_contra h_eq; push Not at h_eq; exact hab (funext h_eq)
  have hsub_ne : b j₀ - a j₀ ≠ 0 := sub_ne_zero.mpr hj₀.symm
  have hsub_supp : (ψ j₀).zmodSupport ⊆
      ((∑ j, b j • ψ j) - ∑ j, a j • ψ j).zmodSupport := fun z hz ↦ by
    rw [mem_zmodSupport_iff, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.sum_apply,
      ← Finset.sum_sub_distrib]
    have hsum_eq :
        ∑ j : Fin t, ((b j • ψ j) (Pi.single z 1) - (a j • ψ j) (Pi.single z 1)) =
          (b j₀ - a j₀) * ψ j₀ (Pi.single z 1) := by
      rw [Finset.sum_eq_single j₀]
      · simp [LinearMap.smul_apply, smul_eq_mul, sub_mul]
      · intro j _ hj
        have hz_not : z ∉ (ψ j).zmodSupport := Finset.disjoint_left.mp (hdisj hj.symm) hz
        have hψj0 : ψ j (Pi.single z 1) = 0 :=
          not_ne_iff.mp ((mem_zmodSupport_iff _ z).not.mp hz_not)
        simp [LinearMap.smul_apply, smul_eq_mul, hψj0]
      · exact fun hj₀_mem ↦ absurd (Finset.mem_univ j₀) hj₀_mem
    rw [hsum_eq]
    exact mul_ne_zero hsub_ne ((mem_zmodSupport_iff (ψ j₀) z).mp hz)
  exact (hsupp j₀).trans ((Finset.card_le_card hsub_supp).trans_eq (supportDist_def _ _).symm)

/-- A point `x : Fin n → ZMod p` annihilates every linear combination `∑ j, a j • ψ j`
(`a : Fin t → ZMod p`) if and only if it annihilates each generator `ψ j`. -/
theorem forall_sum_smul_eq_zero_iff {p n t : ℕ}
    (ψ : Fin t → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (x : Fin n → ZMod p) :
    (∀ a : Fin t → ZMod p, (∑ j, a j • ψ j) x = 0) ↔ ∀ j, ψ j x = 0 := by
  classical
  refine ⟨fun h j ↦ ?_, fun h a ↦ by simp [LinearMap.sum_apply, LinearMap.smul_apply, h]⟩
  simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Pi.single_apply] using
    h (Pi.single j 1)

/-- If `ψ : Fin t → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p` have pairwise disjoint supports and
`k = p ^ t`, then the joint zero locus on `{0, 1} ^ n` of all linear combinations
`φ a = ∑ j, a j • ψ j` has cube density at least `k ^ (-log(2 ^ (p - 1)) / log p)`. -/
theorem cubeDensity_bool_sum_smul_eq_zero_ge {p n t k : ℕ} [Fact p.Prime] (hk : k = p ^ t)
    {ψ : Fin t → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hdisj : Pairwise (Disjoint on fun j ↦ (ψ j).zmodSupport)) :
    (k : ℝ) ^ (-(Real.log (2 ^ (p - 1)) / Real.log p)) ≤
      Finset.cubeDensity ({0, 1} : Finset (ZMod p))
        (fun x ↦ ∀ a : Fin t → ZMod p, (∑ j, a j • ψ j) x = 0) := by
  let S : Finset (ZMod p) := {0, 1}
  have hS_card : 2 ≤ S.card := by rw [Finset.card_pair (zero_ne_one : (0 : ZMod p) ≠ 1)]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hcongr : Finset.cubeDensity S (fun x ↦ ∀ a : Fin t → ZMod p, (∑ j, a j • ψ j) x = 0) =
      Finset.cubeDensity S (fun x ↦ ∀ j, ψ j x = 0) :=
    Finset.cubeDensity_congr fun x _ ↦ forall_sum_smul_eq_zero_iff ψ x
  have hprod : Finset.cubeDensity S (fun x ↦ ∀ j, ψ j x = 0) =
      ∏ j : Fin t, Finset.cubeDensity S (fun x ↦ ψ j x = 0) :=
    Finset.cubeDensity_forall_eq_prod hSne (fun j ↦ (ψ j).zmodSupport) hdisj
      (fun j x ↦ ψ j x = 0) fun j x y hxy ↦ by
        rw [eq_of_eqOn_zmodSupport (ψ j) fun z hz ↦ hxy z (Finset.mem_coe.mp hz)]
  have hterm : ∀ j : Fin t, (2 : ℝ)⁻¹ ^ (p - 1) ≤ Finset.cubeDensity S (fun x ↦ ψ j x = 0) :=
    fun j ↦ by
      have h0_mem : (0 : Fin n → ZMod p) ∈ Fintype.piFinset (fun _ : Fin n ↦ S) :=
        Fintype.mem_piFinset.mpr fun _ ↦ by simp [S]
      have hnz : Finset.cubeDensity S (fun x ↦ ψ j x = 0) ≠ 0 := by
        rw [ne_eq, Finset.cubeDensity_eq_zero_iff]; push Not; exact ⟨0, h0_mem, map_zero (ψ j)⟩
      rw [← Finset.minNonzeroCubeProb_bool p]
      exact (prop_nonzero_prob_lower_bound hS_card (ψ j) 0).resolve_left hnz
  have hprod_ge : ((2 : ℝ)⁻¹ ^ (p - 1)) ^ t ≤
      ∏ j : Fin t, Finset.cubeDensity S (fun x ↦ ψ j x = 0) :=
    (by simp : ((2 : ℝ)⁻¹ ^ (p - 1)) ^ t = ∏ _j : Fin t, ((2 : ℝ)⁻¹ ^ (p - 1))).trans_le
      (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hterm j)
  have hrpow_eq : (k : ℝ) ^ (-(Real.log (2 ^ (p - 1)) / Real.log p)) =
      ((2 : ℝ)⁻¹ ^ (p - 1)) ^ t := by
    subst hk
    have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hlog_p_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp_gt_one).ne'
    have hpt_pos : (0 : ℝ) < ((p ^ t : ℕ) : ℝ) := by rw [Nat.cast_pow]; positivity
    have hrhs_pos : (0 : ℝ) < ((2 : ℝ)⁻¹ ^ (p - 1)) ^ t := by positivity
    rw [Real.rpow_def_of_pos hpt_pos, ← Real.exp_log hrhs_pos]
    congr 1; simp only [Nat.cast_pow, Real.log_pow, Real.log_inv]; field_simp [hlog_p_ne]
  rw [hcongr, hprod, hrpow_eq]; exact hprod_ge

/-- Conditional inverse-power density lower bound on `{0, 1} ^ n` for the `k = p ^ t` linear
combinations of `t` disjoint-support forms (`1 ≤ r`, `1 ≤ t`) of support cardinality `≥ r`. -/
theorem powerLowerBound_boolCube_of_disjoint {p n r t k : ℕ} [Fact p.Prime]
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hk : k = p ^ t)
    {ψ : Fin t → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hdisj : Pairwise (Disjoint on fun j ↦ (ψ j).zmodSupport))
    (hsupp : ∀ j, r ≤ (ψ j).zmodSupport.card) :
    let φ : (Fin t → ZMod p) → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := fun a ↦ ∑ j, a j • ψ j
    Function.Injective φ ∧ (∃ a b, φ a ≠ φ b) ∧
      (∀ a b, a ≠ b → r ≤ supportDist (φ b) (φ a)) ∧
      (∀ x, (∀ a, φ a x = 0) ↔ (∀ j, ψ j x = 0)) ∧
      (k : ℝ) ^ (-(Real.log (2 ^ (p - 1)) / Real.log p)) ≤
        Finset.cubeDensity ({0, 1} : Finset (ZMod p)) (fun x ↦ ∀ a, φ a x = 0) := by
  classical
  intro φ
  have hdist : ∀ a b, a ≠ b → r ≤ supportDist (φ b) (φ a) :=
    fun a b hab ↦ supportDist_sum_smul_ge_of_disjoint hdisj hsupp hab
  have hinj : Function.Injective φ := fun a b hab ↦ by
    by_contra hne
    have hpos : 1 ≤ supportDist (φ b) (φ a) := hr.trans (hdist a b hne)
    rw [hab, supportDist_self] at hpos; omega
  have hne_pair : ∃ a b, φ a ≠ φ b :=
    ⟨0, Pi.single ⟨0, ht⟩ 1, fun heq ↦ by simpa using congrFun (hinj heq) ⟨0, ht⟩⟩
  exact ⟨hinj, hne_pair, hdist, forall_sum_smul_eq_zero_iff ψ,
    cubeDensity_bool_sum_smul_eq_zero_ge hk hdisj⟩

/-- Existence of `t` disjoint-support forms of support size `r` (`1 ≤ r`, `1 ≤ t`, `r * t ≤ n`)
whose `p ^ t` linear combinations are pairwise `r`-distant and vanish jointly on `{0, 1} ^ n` with
cube density at least `(p ^ t : ℝ) ^ (-log(2 ^ (p - 1)) / log p)`. -/
theorem exists_powerLowerBound_boolCube {p n r t : ℕ} [Fact p.Prime]
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hn : r * t ≤ n) :
    ∃ ψ : Fin t → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
      let φ : (Fin t → ZMod p) → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := fun a ↦ ∑ j, a j • ψ j
      Pairwise (Disjoint on fun j ↦ (ψ j).zmodSupport) ∧ (∀ j, (ψ j).zmodSupport.card = r) ∧
        Function.Injective φ ∧ (∃ a b, φ a ≠ φ b) ∧
        (∀ a b, a ≠ b → r ≤ supportDist (φ b) (φ a)) ∧
        (∀ x, (∀ a, φ a x = 0) ↔ (∀ j, ψ j x = 0)) ∧
        ((p ^ t : ℕ) : ℝ) ^ (-(Real.log (2 ^ (p - 1)) / Real.log p)) ≤
          Finset.cubeDensity ({0, 1} : Finset (ZMod p)) (fun x ↦ ∀ a, φ a x = 0) := by
  have hbound : 0 + t * r ≤ n := by linarith [mul_comm r t]
  have hc : ∀ _s : Fin r, (1 : ZMod p) ≠ 0 := fun _ ↦ one_ne_zero
  let ψ : Fin t → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := blockLinearForm 0 hbound (fun _ ↦ 1)
  have hdisj : Pairwise (Disjoint on fun j ↦ (ψ j).zmodSupport) :=
    blockLinearForm_pairwise_disjoint 0 hbound hc
  have hcard : ∀ j, (ψ j).zmodSupport.card = r := blockLinearForm_card_zmodSupport 0 hbound hc
  obtain ⟨hinj, hne_pair, hdist, hzero, hdens⟩ :=
    powerLowerBound_boolCube_of_disjoint hr ht rfl hdisj (fun j ↦ (hcard j).ge)
  exact ⟨ψ, hdisj, hcard, hinj, hne_pair, hdist, hzero, hdens⟩

end PowerLowerBound

end Papers.arxiv_2405_04391
