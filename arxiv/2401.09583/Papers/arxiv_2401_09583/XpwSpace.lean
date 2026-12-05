module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Normed.Lp.Basis
public import TauCeti.Analysis.Normed.Module.Bases.Map
public import TauCeti.Analysis.Normed.Module.Bases.Unconditional

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# The Rosenthal `X_{p,w}` and `X_p` Spaces, Unit Vector Basis, and Block Subspaces

This module formalizes the Rosenthal weighted sequence spaces `X_{p,w}` and `X_p` (`2 < p < ∞`),
their Banach-space structure and reflexivity, their `1`-unconditional and shrinking unit vector
basis, and Rosenthal's `1`-complemented block-subspace lemma.

## Main declarations

* `IsRosenthalWeight`, `canonicalRosenthalWeight`, `isRosenthalWeight_canonicalRosenthalWeight`:
  Rosenthal's `(∗)` weight condition (`w_n > 0`, `w_n → 0`, `∑_n w_n^{2p/(p-2)} = ∞`) and the
  canonical witness `w_n = (n + 1)^{-(p-2)/(2p)}`.
* `RosenthalXpw`, `RosenthalXp`: the Banach space `X_{p,w} = ℓ_p ∩ ℓ_{2,w}` equipped with the norm
  `‖x‖ = max ‖x‖_p ‖x · w‖_2`, its completeness (`1 ≤ p`), reflexivity (`1 < p`), and the space
  `X_p = X_{p, canonicalRosenthalWeight p}`.
* `RosenthalXpw.unitVectorBasis`, `RosenthalXpw.norm_unitVectorBasis_proj_le`,
  `RosenthalXpw.nnnormProjBound_unitVectorBasis`, `RosenthalXpw.isShrinking_unitVectorBasis`:
  the `1`-unconditional, shrinking unit vector basis `(e_n)` of `X_{p,w}`.
* `RosenthalXpw.blockRaw`, `RosenthalXpw.blockWeight`, `RosenthalXpw.blockNormLp`,
  `RosenthalXpw.blockVec`, `RosenthalXpw.blockSubspace`, `RosenthalXpw.blockIso`,
  `RosenthalXpw.blockBasis`, `RosenthalXpw.blockProj`: isometric block-basis equivalence with
  `X_{p, (β_j)}` and norm-`1` projection onto the closed block span `Y`.

## Source correspondence

Formalizes Definition 2.1, Definition 2.3, and
Lemma 2.5 of arXiv:2401.09583. In Lemma 2.5 (following Rosenthal, *Israel J.
Math.* 8 (1970), Lemma 7), `(E_j)` are nonempty pairwise disjoint finite subsets of `ℕ` and
`‖f_j‖_2` and `⟨·, ·⟩` denote the `w`-weighted `ℓ_2` norm `‖f_j · w‖_2` and `w`-weighted `ℓ_2`
pairing `∑_n w_n^2 u_n v_n`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_09583

open Filter Finset Function Set Topology
open scoped BigOperators ENNReal NNReal lp

/-! ### Part 1: Rosenthal `(∗)` weight condition and canonical witness -/

/-- A sequence `w : ℕ → ℝ` satisfies Rosenthal's `(∗)` weight condition for exponent `p` if every
term is strictly positive, `w n → 0` as `n → ∞`, and `∑ n, (w n) ^ (2 * p / (p - 2))` diverges. -/
def IsRosenthalWeight (p : ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ n, 0 < w n) ∧ Tendsto w atTop (𝓝 0) ∧ ¬ Summable (fun n ↦ (w n) ^ (2 * p / (p - 2)))

/-- Definitional unfolding of `IsRosenthalWeight`. -/
theorem isRosenthalWeight_def (p : ℝ) (w : ℕ → ℝ) :
    IsRosenthalWeight p w =
      ((∀ n, 0 < w n) ∧ Tendsto w atTop (𝓝 0) ∧
        ¬ Summable (fun n ↦ (w n) ^ (2 * p / (p - 2)))) :=
  rfl

@[simp, grind =]
theorem isRosenthalWeight_iff (p : ℝ) (w : ℕ → ℝ) :
    IsRosenthalWeight p w ↔
      (∀ n, 0 < w n) ∧ Tendsto w atTop (𝓝 0) ∧
        ¬ Summable (fun n ↦ (w n) ^ (2 * p / (p - 2))) :=
  Iff.rfl

namespace IsRosenthalWeight

/-- Every term of a Rosenthal `(∗)` weight is strictly positive. -/
theorem pos {p : ℝ} {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) (n : ℕ) : 0 < w n := hw.1 n

/-- Every term of a Rosenthal `(∗)` weight is nonnegative. -/
theorem nonneg {p : ℝ} {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) (n : ℕ) : 0 ≤ w n :=
  (hw.pos n).le

/-- A Rosenthal `(∗)` weight converges to `0` at infinity. -/
theorem tendsto_zero {p : ℝ} {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) :
    Tendsto w atTop (𝓝 0) := hw.2.1

/-- For a Rosenthal `(∗)` weight, `∑ n, (w n) ^ (2 * p / (p - 2))` is not summable. -/
theorem not_summable {p : ℝ} {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) :
    ¬ Summable (fun n ↦ (w n) ^ (2 * p / (p - 2))) := hw.2.2

/-- Every Rosenthal `(∗)` weight is uniformly bounded above by a constant `M ≥ 1`. -/
theorem exists_forall_le {p : ℝ} {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n, w n ≤ M := by
  have hev : ∀ᶠ n in atTop, w n ≤ 1 := hw.tendsto_zero.eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let S : ℝ := ∑ k ∈ Finset.range N, w k
  refine ⟨max 1 S, le_max_left 1 S, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_max_left 1 S)
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (not_le.mp hn)
    exact (Finset.single_le_sum (fun k _ ↦ hw.nonneg k) hmem).trans (le_max_right 1 S)

end IsRosenthalWeight

/-- Canonical Rosenthal `(∗)` weight `w_n = (n + 1) ^ (-(p - 2) / (2 * p))`, for which
`w_n ^ (2p / (p - 2)) = (n + 1)⁻¹` is the divergent harmonic series. -/
def canonicalRosenthalWeight (p : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (-(p - 2) / (2 * p))

/-- Definitional unfolding of `canonicalRosenthalWeight`. -/
theorem canonicalRosenthalWeight_def (p : ℝ) :
    canonicalRosenthalWeight p = fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(p - 2) / (2 * p)) :=
  rfl

@[simp, grind =]
theorem canonicalRosenthalWeight_apply (p : ℝ) (n : ℕ) :
    canonicalRosenthalWeight p n = ((n : ℝ) + 1) ^ (-(p - 2) / (2 * p)) :=
  rfl

/-- Every term of `canonicalRosenthalWeight p` is strictly positive. -/
theorem canonicalRosenthalWeight_pos (p : ℝ) (n : ℕ) : 0 < canonicalRosenthalWeight p n :=
  Real.rpow_pos_of_pos (by positivity) _

/-- For every `2 < p`, `canonicalRosenthalWeight p` satisfies Rosenthal's `(∗)` weight condition. -/
theorem isRosenthalWeight_canonicalRosenthalWeight {p : ℝ} (hp : 2 < p) :
    IsRosenthalWeight p (canonicalRosenthalWeight p) := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have h2p : 0 < 2 * p := by positivity
  refine ⟨canonicalRosenthalWeight_pos p, ?_, ?_⟩
  · have hexp : -(p - 2) / (2 * p) = -((p - 2) / (2 * p)) := neg_div _ _
    have hpos : 0 < (p - 2) / (2 * p) := div_pos hp2 h2p
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hcomp := (tendsto_rpow_neg_atTop hpos).comp hnat
    exact hcomp.congr fun n ↦ by
      dsimp only [Function.comp_def, canonicalRosenthalWeight]
      rw [hexp]
  · intro hsum
    have heq : (fun n : ℕ ↦ (canonicalRosenthalWeight p n) ^ (2 * p / (p - 2))) =
        fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹ := by
      ext n
      rw [canonicalRosenthalWeight_apply, ← Real.rpow_mul (by positivity)]
      have hmul : (-(p - 2) / (2 * p)) * (2 * p / (p - 2)) = -1 := by
        have h1 : p - 2 ≠ 0 := hp2.ne'
        have h2 : 2 * p ≠ 0 := h2p.ne'
        field_simp
      rw [hmul, Real.rpow_neg_one, Nat.cast_add, Nat.cast_one]
    rw [heq] at hsum
    exact Real.not_summable_natCast_inv ((_root_.summable_nat_add_iff 1).mp hsum)

/-! ### Part 2: The Rosenthal `X_{p,w}` and `X_p` Banach spaces -/

/-- The **Rosenthal weighted sequence space `X_{p,w}`**: real sequences `x : ℕ → ℝ` such that
`x ∈ ℓ_p` and `n ↦ x n * w n ∈ ℓ_2`, equipped with the norm `max ‖x‖_p ‖x · w‖_2`. -/
structure RosenthalXpw (p : ℝ) (w : ℕ → ℝ) : Type where
  /-- Underlying real coordinate sequence. -/
  toFun : ℕ → ℝ
  /-- Membership of `toFun` in `ℓ_p(ℕ, ℝ)`. -/
  memℓp_p : Memℓp toFun (ENNReal.ofReal p)
  /-- Membership of `n ↦ toFun n * w n` in `ℓ_2(ℕ, ℝ)`. -/
  memℓp_weighted : Memℓp (fun n ↦ toFun n * w n) 2

/-- The **Rosenthal space `X_p`** (`2 < p < ∞`), realized concretely via `canonicalRosenthalWeight`.
By Rosenthal's isomorphism theorem, all `(∗)` weights give mutually isomorphic Banach spaces. -/
abbrev RosenthalXp (p : ℝ) : Type := RosenthalXpw p (canonicalRosenthalWeight p)

namespace RosenthalXpw

section Algebra

variable {p : ℝ} {w : ℕ → ℝ}

instance : CoeFun (RosenthalXpw p w) (fun _ ↦ ℕ → ℝ) := ⟨RosenthalXpw.toFun⟩

@[ext]
theorem ext {x y : RosenthalXpw p w} (h : ∀ n, x n = y n) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact funext h

theorem coe_injective : Injective ((⇑) : RosenthalXpw p w → ℕ → ℝ) :=
  fun _ _ h ↦ ext (congrFun h)

/-- Bundled projection from `RosenthalXpw p w` to `ℓ^p(ℕ, ℝ)`. -/
def toLp (x : RosenthalXpw p w) : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
  ⟨x.toFun, x.memℓp_p⟩

/-- Bundled weighted projection `x ↦ (x_n w_n)` from `RosenthalXpw p w` to `ℓ^2(ℕ, ℝ)`. -/
def toWeightedL2 (x : RosenthalXpw p w) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ x n * w n, x.memℓp_weighted⟩

@[simp, grind =]
theorem toLp_apply (x : RosenthalXpw p w) (n : ℕ) : (x.toLp : ℕ → ℝ) n = x n := rfl

@[simp, grind =]
theorem toWeightedL2_apply (x : RosenthalXpw p w) (n : ℕ) :
    (x.toWeightedL2 : ℕ → ℝ) n = x n * w n := rfl

instance : Zero (RosenthalXpw p w) :=
  ⟨⟨0, zero_memℓp, by
    have heq : (fun n : ℕ ↦ (0 : ℕ → ℝ) n * w n) = 0 := by ext n; simp
    rw [heq]; exact zero_memℓp⟩⟩

instance : Add (RosenthalXpw p w) :=
  ⟨fun x y ↦ ⟨x.toFun + y.toFun, x.memℓp_p.add y.memℓp_p, by
    have heq : (fun n ↦ (x.toFun + y.toFun) n * w n) =
        (fun n ↦ x n * w n) + (fun n ↦ y n * w n) := by
      ext n; exact add_mul (x n) (y n) (w n)
    rw [heq]; exact x.memℓp_weighted.add y.memℓp_weighted⟩⟩

instance : Neg (RosenthalXpw p w) :=
  ⟨fun x ↦ ⟨-x.toFun, x.memℓp_p.neg, by
    have heq : (fun n ↦ (-x.toFun) n * w n) = -(fun n ↦ x n * w n) := by
      ext n; exact neg_mul (x n) (w n)
    rw [heq]; exact x.memℓp_weighted.neg⟩⟩

instance : Sub (RosenthalXpw p w) :=
  ⟨fun x y ↦ ⟨x.toFun - y.toFun, x.memℓp_p.sub y.memℓp_p, by
    have heq : (fun n ↦ (x.toFun - y.toFun) n * w n) =
        (fun n ↦ x n * w n) - (fun n ↦ y n * w n) := by
      ext n; exact sub_mul (x n) (y n) (w n)
    rw [heq]; exact x.memℓp_weighted.sub y.memℓp_weighted⟩⟩

instance : SMul ℝ (RosenthalXpw p w) :=
  ⟨fun c x ↦ ⟨c • x.toFun, x.memℓp_p.const_smul c, by
    have heq : (fun n ↦ (c • x.toFun) n * w n) = c • (fun n ↦ x n * w n) := by
      ext n; exact mul_assoc c (x n) (w n)
    rw [heq]; exact x.memℓp_weighted.const_smul c⟩⟩

instance : SMul ℕ (RosenthalXpw p w) :=
  ⟨fun n x ↦ (n : ℝ) • x⟩

instance : SMul ℤ (RosenthalXpw p w) :=
  ⟨fun n x ↦ (n : ℝ) • x⟩

@[simp, grind =] theorem coe_zero : ⇑(0 : RosenthalXpw p w) = 0 := rfl
@[simp, grind =] theorem coe_add (x y : RosenthalXpw p w) : ⇑(x + y) = ⇑x + ⇑y := rfl
@[simp, grind =] theorem coe_neg (x : RosenthalXpw p w) : ⇑(-x) = -⇑x := rfl
@[simp, grind =] theorem coe_sub (x y : RosenthalXpw p w) : ⇑(x - y) = ⇑x - ⇑y := rfl
@[simp, grind =] theorem coe_smul (c : ℝ) (x : RosenthalXpw p w) : ⇑(c • x) = c • ⇑x := rfl

@[simp, grind =] theorem zero_apply (n : ℕ) : (0 : RosenthalXpw p w) n = 0 := rfl
@[simp, grind =] theorem add_apply (x y : RosenthalXpw p w) (n : ℕ) : (x + y) n = x n + y n := rfl
@[simp, grind =] theorem neg_apply (x : RosenthalXpw p w) (n : ℕ) : (-x) n = -x n := rfl
@[simp, grind =] theorem sub_apply (x y : RosenthalXpw p w) (n : ℕ) : (x - y) n = x n - y n := rfl
@[simp, grind =] theorem smul_apply (c : ℝ) (x : RosenthalXpw p w) (n : ℕ) :
    (c • x) n = c * x n := rfl

instance : AddCommGroup (RosenthalXpw p w) :=
  coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun x n ↦ funext fun k ↦ Nat.cast_smul_eq_nsmul ℝ n (x.toFun k))
    (fun x n ↦ funext fun k ↦ Int.cast_smul_eq_zsmul ℝ n (x.toFun k))

instance : Module ℝ (RosenthalXpw p w) :=
  coe_injective.module ℝ ⟨⟨(⇑), coe_zero⟩, coe_add⟩ coe_smul

@[simp, grind =]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → RosenthalXpw p w) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

@[simp, grind =] theorem toLp_zero : (0 : RosenthalXpw p w).toLp = 0 := by ext n; rfl
@[simp, grind =] theorem toLp_add (x y : RosenthalXpw p w) : (x + y).toLp = x.toLp + y.toLp := by
  ext n; rfl
@[simp, grind =] theorem toLp_neg (x : RosenthalXpw p w) : (-x).toLp = -x.toLp := by ext n; rfl
@[simp, grind =] theorem toLp_sub (x y : RosenthalXpw p w) : (x - y).toLp = x.toLp - y.toLp := by
  ext n; rfl
@[simp, grind =] theorem toLp_smul (c : ℝ) (x : RosenthalXpw p w) : (c • x).toLp = c • x.toLp := by
  ext n; rfl

@[simp, grind =] theorem toWeightedL2_zero : (0 : RosenthalXpw p w).toWeightedL2 = 0 := by
  ext n; exact zero_mul (w n)
@[simp, grind =] theorem toWeightedL2_add (x y : RosenthalXpw p w) :
    (x + y).toWeightedL2 = x.toWeightedL2 + y.toWeightedL2 := by
  ext n; exact add_mul (x n) (y n) (w n)
@[simp, grind =] theorem toWeightedL2_neg (x : RosenthalXpw p w) :
    (-x).toWeightedL2 = -x.toWeightedL2 := by
  ext n; exact neg_mul (x n) (w n)
@[simp, grind =] theorem toWeightedL2_sub (x y : RosenthalXpw p w) :
    (x - y).toWeightedL2 = x.toWeightedL2 - y.toWeightedL2 := by
  ext n; exact sub_mul (x n) (y n) (w n)
@[simp, grind =] theorem toWeightedL2_smul (c : ℝ) (x : RosenthalXpw p w) :
    (c • x).toWeightedL2 = c • x.toWeightedL2 := by
  ext n; exact mul_assoc c (x n) (w n)

/-- The norm on `RosenthalXpw p w`: `‖x‖ = max ‖x‖_p ‖x · w‖_2`. -/
instance : Norm (RosenthalXpw p w) :=
  ⟨fun x ↦ max ‖x.toLp‖ ‖x.toWeightedL2‖⟩

/-- Defining formula for the norm on `RosenthalXpw p w`. -/
theorem norm_def (x : RosenthalXpw p w) : ‖x‖ = max ‖x.toLp‖ ‖x.toWeightedL2‖ := rfl

/-- The `ℓ_p` norm of `x` is bounded by `‖x‖`. -/
theorem norm_toLp_le (x : RosenthalXpw p w) : ‖x.toLp‖ ≤ ‖x‖ := le_max_left _ _

/-- The weighted `ℓ_2` norm `‖x · w‖_2` is bounded by `‖x‖`. -/
theorem norm_toWeightedL2_le (x : RosenthalXpw p w) : ‖x.toWeightedL2‖ ≤ ‖x‖ := le_max_right _ _

/-- Upper bound criterion for the `RosenthalXpw` norm. -/
theorem norm_le_iff {x : RosenthalXpw p w} {C : ℝ} :
    ‖x‖ ≤ C ↔ ‖x.toLp‖ ≤ C ∧ ‖x.toWeightedL2‖ ≤ C :=
  max_le_iff

end Algebra

section BanachAndReflexive

/-- Typeclass bridge from `Fact (1 ≤ p)` on `ℝ` to `Fact (1 ≤ ENNReal.ofReal p)` on `ℝ≥0∞`. -/
scoped instance instFactOneLeOfReal (p : ℝ) [h : Fact (1 ≤ p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨ENNReal.one_le_ofReal.mpr h.out⟩

/-- Underlying linear map `x ↦ (x, x · w)` into `ℓ^p(ℕ, ℝ) × ℓ^2(ℕ, ℝ)`. -/
def embedProdLinear (p : ℝ) (w : ℕ → ℝ) :
    RosenthalXpw p w →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) × lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun x := (x.toLp, x.toWeightedL2)
  map_add' x y := Prod.ext (toLp_add x y) (toWeightedL2_add x y)
  map_smul' c x := Prod.ext (toLp_smul c x) (toWeightedL2_smul c x)

private theorem norm_eq_norm_embedProdLinear {p : ℝ} {w : ℕ → ℝ} (x : RosenthalXpw p w) :
    ‖x‖ = ‖embedProdLinear p w x‖ := rfl

section Instances

variable {p : ℝ} {w : ℕ → ℝ} [Fact (1 ≤ p)]

instance : NormedAddCommGroup (RosenthalXpw p w) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by rw [norm_eq_norm_embedProdLinear, map_zero, norm_zero]
      neg' x := by
        rw [norm_eq_norm_embedProdLinear, map_neg, norm_neg, ← norm_eq_norm_embedProdLinear]
      add_le' x y := by
        rw [norm_eq_norm_embedProdLinear, map_add]
        exact norm_add_le (embedProdLinear p w x) (embedProdLinear p w y)
      eq_zero_of_map_eq_zero' x hx := by
        rw [norm_eq_norm_embedProdLinear, norm_eq_zero] at hx
        have h1 : x.toLp = 0 := congrArg Prod.fst hx
        ext n; exact congrFun (congrArg Subtype.val h1) n }

instance : NormedSpace ℝ (RosenthalXpw p w) where
  norm_smul_le c x := by
    rw [norm_eq_norm_embedProdLinear, map_smul, norm_smul, ← norm_eq_norm_embedProdLinear]

end Instances

/-- Linear isometric embedding `x ↦ (x, x · w)` of `RosenthalXpw p w` into
`ℓ^p(ℕ, ℝ) × ℓ^2(ℕ, ℝ)` equipped with the product (`max`) norm. -/
def embedProd (p : ℝ) (w : ℕ → ℝ) [Fact (1 ≤ p)] :
    RosenthalXpw p w →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) × lp (fun _ : ℕ ↦ ℝ) 2 where
  toLinearMap := embedProdLinear p w
  norm_map' _ := rfl

@[simp, grind =]
theorem embedProd_fst {p : ℝ} {w : ℕ → ℝ} (x : RosenthalXpw p w) [Fact (1 ≤ p)] :
    (embedProd p w x).1 = x.toLp := rfl

@[simp, grind =]
theorem embedProd_snd {p : ℝ} {w : ℕ → ℝ} (x : RosenthalXpw p w) [Fact (1 ≤ p)] :
    (embedProd p w x).2 = x.toWeightedL2 := rfl

/-- Continuous linear inclusion of `RosenthalXpw p w` into `ℓ^p(ℕ, ℝ)`. -/
def toLpCLM (p : ℝ) (w : ℕ → ℝ) [Fact (1 ≤ p)] :
    RosenthalXpw p w →L[ℝ] lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (embedProd p w).toContinuousLinearMap

/-- Continuous linear weighted map `x ↦ x · w` from `RosenthalXpw p w` into `ℓ^2(ℕ, ℝ)`. -/
def toWeightedL2CLM (p : ℝ) (w : ℕ → ℝ) [Fact (1 ≤ p)] :
    RosenthalXpw p w →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (ContinuousLinearMap.snd ℝ _ _).comp (embedProd p w).toContinuousLinearMap

@[simp, grind =]
theorem toLpCLM_apply {p : ℝ} {w : ℕ → ℝ} (x : RosenthalXpw p w) [Fact (1 ≤ p)] :
    toLpCLM p w x = x.toLp := rfl

@[simp, grind =]
theorem toWeightedL2CLM_apply {p : ℝ} {w : ℕ → ℝ} (x : RosenthalXpw p w) [Fact (1 ≤ p)] :
    toWeightedL2CLM p w x = x.toWeightedL2 := rfl

/-- Closed graph submodule `{(u, v) ∈ ℓ^p × ℓ^2 : ∀ n, v_n = u_n w_n}` realizing `X_{p,w}`. -/
def graphSubmodule (p : ℝ) (w : ℕ → ℝ) :
    Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) × lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {uv | ∀ n, (uv.2 : ℕ → ℝ) n = (uv.1 : ℕ → ℝ) n * w n}
  zero_mem' n := by simp
  add_mem' {a b} ha hb n := by simp [ha n, hb n, add_mul]
  smul_mem' c {a} ha n := by simp [ha n, mul_assoc]

/-- `graphSubmodule p w` is a closed subspace of `ℓ^p(ℕ, ℝ) × ℓ^2(ℕ, ℝ)`. -/
theorem isClosed_graphSubmodule (p : ℝ) (w : ℕ → ℝ) [Fact (1 ≤ p)] :
    IsClosed (graphSubmodule p w :
      Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) × lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have heq : (graphSubmodule p w :
      Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) × lp (fun _ : ℕ ↦ ℝ) 2)) =
      ⋂ n : ℕ, {uv | (uv.2 : ℕ → ℝ) n = (uv.1 : ℕ → ℝ) n * w n} := by
    ext uv; change (∀ n, _) ↔ _; simp
  rw [heq]
  refine isClosed_iInter fun n ↦ isClosed_eq ?_ ?_
  · exact (lp.lipschitzWith_one_eval 2 n).continuous.comp continuous_snd
  · exact ((lp.lipschitzWith_one_eval (ENNReal.ofReal p) n).continuous.comp continuous_fst).mul
      continuous_const

/-- Linear isometric equivalence between `RosenthalXpw p w` and `graphSubmodule p w`. -/
def equivGraphSubmodule (p : ℝ) (w : ℕ → ℝ) [Fact (1 ≤ p)] :
    RosenthalXpw p w ≃ₗᵢ[ℝ] graphSubmodule p w where
  toFun x := ⟨(x.toLp, x.toWeightedL2), fun _ ↦ rfl⟩
  invFun uv := ⟨uv.1.1, uv.1.1.2, by
    have heq : (fun n ↦ (uv.1.1 : ℕ → ℝ) n * w n) = (uv.1.2 : ℕ → ℝ) :=
      funext fun n ↦ (uv.2 n).symm
    rw [heq]; exact uv.1.2.2⟩
  map_add' x y := Subtype.ext (Prod.ext (toLp_add x y) (toWeightedL2_add x y))
  map_smul' c x := Subtype.ext (Prod.ext (toLp_smul c x) (toWeightedL2_smul c x))
  left_inv x := by ext n; rfl
  right_inv uv := by
    apply Subtype.ext; apply Prod.ext
    · ext n; rfl
    · ext n; exact (uv.2 n).symm
  norm_map' _ := rfl

instance {p : ℝ} {w : ℕ → ℝ} [Fact (1 ≤ p)] : CompleteSpace (RosenthalXpw p w) := by
  have : CompleteSpace (graphSubmodule p w) := (isClosed_graphSubmodule p w).completeSpace_coe
  exact (equivGraphSubmodule p w).toIsometryEquiv.completeSpace

private theorem surjective_inclusionInDoubleDual_prod {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hF : Surjective (NormedSpace.inclusionInDoubleDual ℝ F)) :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (E × F)) := by
  intro Φ
  obtain ⟨x, hx⟩ := hE (Φ.comp (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.fst ℝ E F)))
  obtain ⟨y, hy⟩ := hF (Φ.comp (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.snd ℝ E F)))
  refine ⟨(x, y), ContinuousLinearMap.ext fun g ↦ ?_⟩
  have hg : g = (g.comp (ContinuousLinearMap.inl ℝ E F)).comp (ContinuousLinearMap.fst ℝ E F) +
      (g.comp (ContinuousLinearMap.inr ℝ E F)).comp (ContinuousLinearMap.snd ℝ E F) :=
    ContinuousLinearMap.ext fun p_uv ↦ by
      have huv : p_uv = ContinuousLinearMap.inl ℝ E F p_uv.1 +
          ContinuousLinearMap.inr ℝ E F p_uv.2 := Prod.ext (by simp) (by simp)
      conv_lhs => rw [huv, map_add]
      simp
  have hx' : g (x, 0) = Φ ((g.comp (ContinuousLinearMap.inl ℝ E F)).comp
      (ContinuousLinearMap.fst ℝ E F)) :=
    DFunLike.congr_fun hx (g.comp (ContinuousLinearMap.inl ℝ E F))
  have hy' : g (0, y) = Φ ((g.comp (ContinuousLinearMap.inr ℝ E F)).comp
      (ContinuousLinearMap.snd ℝ E F)) :=
    DFunLike.congr_fun hy (g.comp (ContinuousLinearMap.inr ℝ E F))
  change g (x, y) = Φ g
  conv_rhs => rw [hg, map_add]
  rw [← hx', ← hy', ← map_add]
  congr 1; ext <;> simp

/-- For every `1 < p < ∞` and any weight `w : ℕ → ℝ`, `RosenthalXpw p w` is reflexive. -/
theorem surjective_inclusionInDoubleDual {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)] (w : ℕ → ℝ) :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (RosenthalXpw p w)) := by
  have hp_enn : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)]
  have hprod : Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) × lp (fun _ : ℕ ↦ ℝ) 2)) :=
    surjective_inclusionInDoubleDual_prod
      (lp.surjective_inclusionInDoubleDual hp_enn ENNReal.ofReal_ne_top)
      (lp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num))
  have hsub : Surjective (NormedSpace.inclusionInDoubleDual ℝ (graphSubmodule p w)) :=
    (graphSubmodule p w).surjective_inclusionInDoubleDual (isClosed_graphSubmodule p w) hprod
  exact ((equivGraphSubmodule p w).toContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff).mpr
    hsub

end BanachAndReflexive

/-! ### Part 3: Unit vector basis of `RosenthalXpw p w` -/

section UnitVectorBasis

variable (p : ℝ) (w : ℕ → ℝ)

/-- Single-coordinate vector `c • e_n` in `RosenthalXpw p w`. -/
def single (n : ℕ) (c : ℝ) : RosenthalXpw p w where
  toFun := Pi.single n c
  memℓp_p := (lp.single (E := fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) n c).2
  memℓp_weighted := by
    have heq : (fun k ↦ (Pi.single n c : ℕ → ℝ) k * w k) = Pi.single n (c * w n) := by
      ext k; by_cases h : k = n <;> simp [h]
    rw [heq]; exact (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (c * w n)).2

@[simp, grind =]
theorem single_apply (n : ℕ) (c : ℝ) (k : ℕ) :
    single p w n c k = (Pi.single n c : ℕ → ℝ) k := rfl

@[simp, grind =]
theorem toLp_single (n : ℕ) (c : ℝ) :
    (single p w n c).toLp = lp.single (E := fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) n c := by
  ext k; rfl

@[simp, grind =]
theorem toWeightedL2_single (n : ℕ) (c : ℝ) :
    (single p w n c).toWeightedL2 = lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (c * w n) := by
  ext k; by_cases h : k = n <;> simp [h]

@[simp, grind =]
theorem single_smul (n : ℕ) (a c : ℝ) : a • single p w n c = single p w n (a * c) := by
  ext k; simp [Pi.single_apply, mul_ite, mul_zero]

variable [Fact (1 ≤ p)]

/-- Norm of a single-coordinate vector `c • e_n` in `RosenthalXpw p w`. -/
theorem norm_single (n : ℕ) (c : ℝ) :
    ‖single p w n c‖ = |c| * max 1 |w n| := by
  have hp0 : 0 < ENNReal.ofReal p := zero_lt_one.trans_le (Fact.out : 1 ≤ ENNReal.ofReal p)
  rw [norm_def, toLp_single, toWeightedL2_single, lp.norm_single hp0,
    lp.norm_single (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    mul_max_of_nonneg _ _ (abs_nonneg c), mul_one]

instance : Nontrivial (RosenthalXpw p w) :=
  ⟨⟨0, single p w 0 1, fun h ↦ by
    have h0 := congrArg (fun x : RosenthalXpw p w ↦ x 0) h
    simp at h0⟩⟩

/-- Coordinate evaluation `x ↦ x n` as a continuous linear functional on `RosenthalXpw p w`. -/
def evalCLM (n : ℕ) : StrongDual ℝ (RosenthalXpw p w) :=
  (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) n).comp (toLpCLM p w)

@[simp, grind =]
theorem evalCLM_apply (n : ℕ) (x : RosenthalXpw p w) : evalCLM p w n x = x n := rfl

/-- Every coordinate functional `evalCLM p w n` has operator norm at most `1`. -/
theorem norm_evalCLM_le (n : ℕ) : ‖evalCLM p w n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, evalCLM_apply]
  have hp0 : ENNReal.ofReal p ≠ 0 :=
    (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p)).ne'
  exact (lp.norm_apply_le_norm hp0 x.toLp n).trans x.norm_toLp_le

/-- The unit vector basis `(e_n)` of `RosenthalXpw p w` as an unconditional Schauder basis. -/
def unitVectorBasis : UnconditionalSchauderBasis ℕ ℝ (RosenthalXpw p w) where
  basis n := single p w n 1
  coord := evalCLM p w
  ortho i j := by simp [Pi.single_apply]
  expansion x := by
    rw [HasSum]
    rw [(embedProd p w).isometry.tendsto_nhds_iff]
    rw [Prod.tendsto_iff]
    constructor
    · have h1 := lp.hasSum_single ENNReal.ofReal_ne_top x.toLp
      rw [HasSum] at h1
      refine h1.congr fun s ↦ ?_
      change ∑ i ∈ s, lp.single (ENNReal.ofReal p) i (x i) =
        ((embedProd p w).toContinuousLinearMap (∑ i ∈ s, evalCLM p w i x • single p w i 1)).1
      rw [map_sum, Prod.fst_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change lp.single (ENNReal.ofReal p) i (x i) = (x i • single p w i 1).toLp
      rw [toLp_smul, toLp_single, ← lp.single_smul, smul_eq_mul, mul_one]
    · have h2 := lp.hasSum_single (p := 2) (by norm_num) x.toWeightedL2
      rw [HasSum] at h2
      refine h2.congr fun s ↦ ?_
      change ∑ i ∈ s, lp.single 2 i (x i * w i) =
        ((embedProd p w).toContinuousLinearMap (∑ i ∈ s, evalCLM p w i x • single p w i 1)).2
      rw [map_sum, Prod.snd_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change lp.single 2 i (x i * w i) = (x i • single p w i 1).toWeightedL2
      rw [toWeightedL2_smul, toWeightedL2_single, ← lp.single_smul, smul_eq_mul, one_mul]

@[simp, grind =]
theorem unitVectorBasis_apply (n : ℕ) : unitVectorBasis p w n = single p w n 1 := rfl

@[simp, grind =]
theorem unitVectorBasis_coord (n : ℕ) : (unitVectorBasis p w).coord n = evalCLM p w n := rfl

/-- A finite projection of `unitVectorBasis p w` retains precisely the coordinates in `A`. -/
theorem unitVectorBasis_proj_apply (A : Finset ℕ) (x : RosenthalXpw p w) (n : ℕ) :
    (unitVectorBasis p w).proj A x n = if n ∈ A then x n else 0 := by
  classical
  rw [GeneralSchauderBasis.proj_apply, sum_apply]
  simp [Pi.single_apply]

/-- Every finite coordinate projection of `unitVectorBasis p w` is a contraction (`‖P_A‖ ≤ 1`). -/
theorem norm_unitVectorBasis_proj_le (A : Finset ℕ) :
    ‖(unitVectorBasis p w).proj A‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, norm_le_iff]
  have hp0 : ENNReal.ofReal p ≠ 0 :=
    (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p)).ne'
  constructor
  · refine (lp.norm_mono (E := fun _ : ℕ ↦ ℝ) (F := fun _ : ℕ ↦ ℝ) hp0 fun n ↦ ?_).trans
      x.norm_toLp_le
    change ‖(unitVectorBasis p w).proj A x n‖ ≤ ‖x n‖
    rw [unitVectorBasis_proj_apply]
    split_ifs <;> simp
  · refine (lp.norm_mono (E := fun _ : ℕ ↦ ℝ) (F := fun _ : ℕ ↦ ℝ) (by norm_num) fun n ↦ ?_).trans
      x.norm_toWeightedL2_le
    change ‖(unitVectorBasis p w).proj A x n * w n‖ ≤ ‖x n * w n‖
    rw [unitVectorBasis_proj_apply]
    by_cases hn : n ∈ A
    · simp only [hn, ↓reduceIte, le_rfl]
    · simp only [hn, ↓reduceIte, zero_mul, norm_zero, norm_nonneg]

/-- The unconditional projection bound `nnnormProjBound` of `unitVectorBasis p w` is `1`. -/
@[simp, grind =]
theorem nnnormProjBound_unitVectorBasis :
    (unitVectorBasis p w).nnNormProjBound = 1 := by
  apply le_antisymm
  · exact ciSup_le fun A ↦ norm_unitVectorBasis_proj_le p w A
  · have hbdd : BddAbove (Set.range fun A : Finset ℕ ↦ ‖(unitVectorBasis p w).proj A‖₊) :=
      ⟨1, by rintro _ ⟨A, rfl⟩; exact norm_unitVectorBasis_proj_le p w A⟩
    refine le_trans ?_ (le_ciSup hbdd ({0} : Finset ℕ))
    rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm]
    have heval : (unitVectorBasis p w).proj ({0} : Finset ℕ) (single p w 0 1) = single p w 0 1 := by
      ext n; rw [unitVectorBasis_proj_apply]; by_cases h : n = 0 <;> simp [h]
    have hpos : 0 < ‖single p w 0 1‖ := by
      rw [norm_single, abs_one, one_mul]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hle := ((unitVectorBasis p w).proj ({0} : Finset ℕ)).le_opNorm (single p w 0 1)
    rw [heval] at hle
    nlinarith

end UnitVectorBasis

/-- For `1 < p < ∞`, the unit vector basis of `RosenthalXpw p w` is shrinking. -/
theorem isShrinking_unitVectorBasis {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)] (w : ℕ → ℝ) :
    (unitVectorBasis p w).toSchauderBasis.IsShrinking :=
  SchauderBasis.isShrinking_of_surjective_inclusionInDoubleDual _
    (surjective_inclusionInDoubleDual hp w)

/-- For `1 < p < ∞`, the unit vector basis of `RosenthalXpw p w` is boundedly complete. -/
theorem isBoundedlyComplete_unitVectorBasis {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)] (w : ℕ → ℝ) :
    (unitVectorBasis p w).toSchauderBasis.IsBoundedlyComplete :=
  SchauderBasis.isBoundedlyComplete_of_surjective_inclusionInDoubleDual _
    (surjective_inclusionInDoubleDual hp w)

/-! ### Part 4: Disjoint finite blocks and `1`-complemented block subspaces -/

section Blocks

/-- Raw block sum `S_j = ∑_{n ∈ E_j} w_n^{2p/(p-2)}`. -/
def blockSum (p : ℝ) (w : ℕ → ℝ) (E : ℕ → Finset ℕ) (j : ℕ) : ℝ :=
  ∑ n ∈ E j, (w n) ^ (2 * p / (p - 2))

/-- Unnormalized block vector `f_j = ∑_{n ∈ E_j} w_n^{2/(p-2)} e_n` in `RosenthalXpw p w`. -/
def blockRaw (p : ℝ) (w : ℕ → ℝ) (E : ℕ → Finset ℕ) (j : ℕ) :
    RosenthalXpw p w :=
  ∑ n ∈ E j, (w n) ^ (2 / (p - 2)) • single p w n 1

/-- Effective block weight `β_j = (∑_{n ∈ E_j} w_n^{2p/(p-2)})^{(p-2)/(2p)}`. -/
def blockWeight (p : ℝ) (w : ℕ → ℝ) (E : ℕ → Finset ℕ) (j : ℕ) : ℝ :=
  (blockSum p w E j) ^ ((p - 2) / (2 * p))

/-- `ℓ_p` norm `‖f_j‖_p` of the unnormalized block vector `f_j = blockRaw p w E j`. -/
def blockNormLp (p : ℝ) (w : ℕ → ℝ) (E : ℕ → Finset ℕ) (j : ℕ) : ℝ :=
  ‖(blockRaw p w E j).toLp‖

/-- `ℓ_p`-normalized block vector `f̃_j = ‖f_j‖_p⁻¹ • f_j` in `RosenthalXpw p w`. -/
def blockVec (p : ℝ) (w : ℕ → ℝ) (E : ℕ → Finset ℕ) (j : ℕ) :
    RosenthalXpw p w :=
  (blockNormLp p w E j)⁻¹ • blockRaw p w E j

/-- Closed linear span `Y = \overline{\mathrm{span}}\{f̃_j : j ∈ ℕ\}` in `RosenthalXpw p w`. -/
def blockSubspace (p : ℝ) (w : ℕ → ℝ) [Fact (1 ≤ p)] (E : ℕ → Finset ℕ) :
    Submodule ℝ (RosenthalXpw p w) :=
  (Submodule.span ℝ (Set.range (blockVec p w E))).topologicalClosure

/-- `blockSubspace p w E` is a closed subspace of `RosenthalXpw p w`. -/
theorem isClosed_blockSubspace (p : ℝ) (w : ℕ → ℝ) [Fact (1 ≤ p)] (E : ℕ → Finset ℕ) :
    IsClosed (blockSubspace p w E : Set (RosenthalXpw p w)) :=
  Submodule.isClosed_topologicalClosure _

instance (p : ℝ) (w : ℕ → ℝ) [Fact (1 ≤ p)] (E : ℕ → Finset ℕ) :
    CompleteSpace (blockSubspace p w E) :=
  (isClosed_blockSubspace p w E).completeSpace_coe

/-- Coordinate functional `⟨‖f_j‖_p ‖f_j‖_{2,w}^{-2} f_j, x⟩_{2,w}` for the block projection. -/
def blockCoeff (p : ℝ) (w : ℕ → ℝ) (E : ℕ → Finset ℕ)
    (x : RosenthalXpw p w) (j : ℕ) : ℝ :=
  blockNormLp p w E j * ‖(blockRaw p w E j).toWeightedL2‖⁻¹ ^ 2 *
    ∑ n ∈ E j, (w n) ^ 2 * (w n) ^ (2 / (p - 2)) * x n

section PureWeightLemmas

variable {p : ℝ} {w : ℕ → ℝ} {E : ℕ → Finset ℕ}

theorem blockSum_def (j : ℕ) :
    blockSum p w E j = ∑ n ∈ E j, (w n) ^ (2 * p / (p - 2)) := rfl

theorem blockWeight_def (j : ℕ) :
    blockWeight p w E j = (∑ n ∈ E j, (w n) ^ (2 * p / (p - 2))) ^ ((p - 2) / (2 * p)) := rfl

/-- Strict positivity of `blockSum` on a nonempty block of positive weights. -/
theorem blockSum_pos (hw : ∀ n, 0 < w n) {j : ℕ} (hne : (E j).Nonempty) :
    0 < blockSum p w E j :=
  Finset.sum_pos (fun n _ ↦ Real.rpow_pos_of_pos (hw n) _) hne

/-- Strict positivity of `blockWeight` on a nonempty block of positive weights. -/
theorem blockWeight_pos (hw : ∀ n, 0 < w n) {j : ℕ} (hne : (E j).Nonempty) :
    0 < blockWeight p w E j :=
  Real.rpow_pos_of_pos (blockSum_pos hw hne) _

end PureWeightLemmas

section BlockBasicLemmas

variable {p : ℝ} {w : ℕ → ℝ} {E : ℕ → Finset ℕ}

theorem blockRaw_apply (j n : ℕ) :
    blockRaw p w E j n = if n ∈ E j then (w n) ^ (2 / (p - 2)) else 0 := by
  classical
  simp [blockRaw, sum_apply, Pi.single_apply]

/-- Crucial identity `‖f_j · w‖_2^2 = ∑_{n ∈ E_j} w_n^{2p/(p-2)} = ‖f_j‖_p^p` for `2 < p`. -/
theorem norm_toWeightedL2_blockRaw_sq (hp : 2 < p) (hw : ∀ n, 0 < w n) (j : ℕ) :
    ‖(blockRaw p w E j).toWeightedL2‖ ^ 2 = blockSum p w E j := by
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  have htoL2 : (blockRaw p w E j).toWeightedL2 =
      ∑ n ∈ E j, lp.single (E := fun _ : ℕ ↦ ℝ) 2 n ((w n) ^ (2 / (p - 2)) * w n) := by
    ext k
    change blockRaw p w E j k * w k = (∑ n ∈ E j, lp.single 2 n ((w n) ^ (2 / (p - 2)) * w n)) k
    classical
    rw [blockRaw_apply, lp.coeFn_sum]
    simp [Pi.single_apply, ite_mul, zero_mul]
  have hpow := lp.norm_sum_single (p := 2) (E := fun _ : ℕ ↦ ℝ) (by norm_num)
    (fun n ↦ (w n) ^ (2 / (p - 2)) * w n) (E j)
  have h2r : (2 : ℝ≥0∞).toReal = 2 := rfl
  rw [h2r, Real.rpow_two] at hpow
  rw [htoL2, hpow, blockSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hpos : 0 < (w n) ^ (2 / (p - 2)) * w n := mul_pos (Real.rpow_pos_of_pos (hw n) _) (hw n)
  rw [Real.norm_eq_abs, abs_of_pos hpos, ← Real.rpow_add_one (hw n).ne',
    ← Real.rpow_mul (hw n).le]
  congr 1; field_simp; ring

theorem blockVec_apply (j n : ℕ) :
    blockVec p w E j n =
      if n ∈ E j then (blockNormLp p w E j)⁻¹ * (w n) ^ (2 / (p - 2)) else 0 := by
  rw [blockVec, smul_apply, blockRaw_apply, mul_ite, mul_zero]

/-- Explicit formula `‖f_j‖_p = (∑_{n ∈ E_j} w_n^{2p/(p-2)})^{1/p}` for `2 < p`. -/
theorem blockNormLp_eq (hp : 2 < p) (hw : ∀ n, 0 < w n) (j : ℕ) :
    blockNormLp p w E j = (blockSum p w E j) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p)⟩
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [hpr]; exact hp0
  have htoLp : (blockRaw p w E j).toLp =
      ∑ n ∈ E j, lp.single (E := fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) n ((w n) ^ (2 / (p - 2))) := by
    ext k
    change blockRaw p w E j k =
      (∑ n ∈ E j, lp.single (ENNReal.ofReal p) n ((w n) ^ (2 / (p - 2)))) k
    classical
    rw [blockRaw_apply, lp.coeFn_sum]
    simp [Pi.single_apply]
  have hpow : ‖(blockRaw p w E j).toLp‖ ^ p = blockSum p w E j := by
    have hnorm := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := ENNReal.ofReal p) hp_pos
      (fun n ↦ (w n) ^ (2 / (p - 2))) (E j)
    rw [hpr] at hnorm
    rw [htoLp, hnorm, blockSum_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hw n) _),
      ← Real.rpow_mul (hw n).le, div_mul_eq_mul_div]
  rw [blockNormLp, ← hpow, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne',
    Real.rpow_one]

/-- Strict positivity of `blockNormLp` on a nonempty block of positive weights. -/
theorem blockNormLp_pos (hp : 2 < p) (hw : ∀ n, 0 < w n) {j : ℕ} (hne : (E j).Nonempty) :
    0 < blockNormLp p w E j := by
  rw [blockNormLp_eq hp hw j]
  exact Real.rpow_pos_of_pos (blockSum_pos hw hne) _

/-- Every normalized block vector `f̃_j` has unit `ℓ_p` norm (`‖f̃_j‖_p = 1`). -/
theorem norm_toLp_blockVec (hp : 2 < p) [Fact (1 ≤ p)] (hw : ∀ n, 0 < w n) {j : ℕ}
    (hne : (E j).Nonempty) :
    ‖(blockVec p w E j).toLp‖ = 1 := by
  have hpos := blockNormLp_pos hp hw hne
  rw [blockVec, toLp_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
  exact inv_mul_cancel₀ hpos.ne'

/-- Every normalized block vector `f̃_j` has weighted `ℓ_2` norm `β_j = blockWeight p w E j`. -/
theorem norm_toWeightedL2_blockVec (hp : 2 < p) (hw : ∀ n, 0 < w n) {j : ℕ}
    (hne : (E j).Nonempty) :
    ‖(blockVec p w E j).toWeightedL2‖ = blockWeight p w E j := by
  have hp0 : 0 < p := by linarith
  have hS := blockSum_pos (p := p) hw hne
  have hL2 : ‖(blockRaw p w E j).toWeightedL2‖ = (blockSum p w E j) ^ (1 / 2 : ℝ) := by
    have hsq := norm_toWeightedL2_blockRaw_sq (E := E) hp hw j
    rw [← hsq, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [blockVec, toWeightedL2_smul, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos (blockNormLp_pos hp hw hne), blockNormLp_eq hp hw j, hL2,
    ← Real.rpow_neg hS.le, ← Real.rpow_add hS, blockWeight]
  congr 1; field_simp; ring

/-- Simplified algebraic formula for `blockCoeff` on nonempty blocks. -/
theorem blockCoeff_eq (hp : 2 < p) (hw : ∀ n, 0 < w n) {j : ℕ} (hne : (E j).Nonempty)
    (x : RosenthalXpw p w) :
    blockCoeff p w E x j =
      (blockSum p w E j) ^ (1 / p - 1) *
        ∑ n ∈ E j, (w n) ^ ((2 * p - 2) / (p - 2)) * x n := by
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  have hS := blockSum_pos (p := p) hw hne
  rw [blockCoeff, blockNormLp_eq hp hw j, inv_pow,
    norm_toWeightedL2_blockRaw_sq hp hw j, ← Real.rpow_neg_one (blockSum p w E j),
    ← Real.rpow_add hS, sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  rw [← Real.rpow_natCast (w n) 2, Nat.cast_ofNat, ← Real.rpow_add (hw n)]
  congr 1
  have hexp : (2 : ℝ) + 2 / (p - 2) = (2 * p - 2) / (p - 2) := by field_simp; ring
  exact hexp

end BlockBasicLemmas

section BlockIsometryAndProjection

/-- Coordinate formula for the block embedding `y ↦ ∑_j y_j f̃_j`. -/
def blockEmbedFun (p : ℝ) (w : ℕ → ℝ) (E : ℕ → Finset ℕ)
    (y : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : ∃ j, n ∈ E j then y h.choose * blockVec p w E h.choose n else 0

/-- Coordinate formula `y_j f̃_j(n)` on `n ∈ E_j`. -/
theorem blockEmbedFun_of_mem {p : ℝ} {w : ℕ → ℝ} {E : ℕ → Finset ℕ}
    (hdisj : Pairwise (Disjoint on E)) {y : ℕ → ℝ} {j n : ℕ} (hn : n ∈ E j) :
    blockEmbedFun p w E y n = y j * blockVec p w E j n := by
  classical
  have hex : ∃ k, n ∈ E k := ⟨j, hn⟩
  simp only [blockEmbedFun, hex, ↓reduceDIte]
  have hch : hex.choose = j := by
    by_contra hne_j
    exact Finset.disjoint_left.mp (hdisj hne_j) hex.choose_spec hn
  rw [hch]

/-- Vanishing of `blockEmbedFun` outside `⋃_j E_j`. -/
theorem blockEmbedFun_of_not_mem {p : ℝ} {w : ℕ → ℝ} {E : ℕ → Finset ℕ}
    {y : ℕ → ℝ} {n : ℕ} (hn : ¬ ∃ j, n ∈ E j) :
    blockEmbedFun p w E y n = 0 := by
  classical
  simp [blockEmbedFun, hn]

/-- Blockwise `ℓ_p` power sum identity for `blockEmbedFun`. -/
theorem sum_blockEmbedFun_rpow_eq {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)]
    {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) {E : ℕ → Finset ℕ}
    (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty) (y : ℕ → ℝ) (j : ℕ) :
    ∑ n ∈ E j, ‖blockEmbedFun p w E y n‖ ^ p = ‖y j‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hsum1 : ∑ n ∈ E j, ‖blockVec p w E j n‖ ^ p = 1 := by
    have h1 := lp.hasSum_norm (p := ENNReal.ofReal p) (by rw [hpr]; exact hp0)
      (blockVec p w E j).toLp
    rw [norm_toLp_blockVec hp hw (hne j), hpr, Real.one_rpow] at h1
    have h0 : ∀ n ∉ E j, ‖blockVec p w E j n‖ ^ p = 0 := fun n hn ↦ by
      simp [blockVec_apply, hn, Real.zero_rpow hp0.ne']
    exact (hasSum_sum_of_ne_finset_zero h0).unique h1
  calc ∑ n ∈ E j, ‖blockEmbedFun p w E y n‖ ^ p
      = ∑ n ∈ E j, ‖y j‖ ^ p * ‖blockVec p w E j n‖ ^ p :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [blockEmbedFun_of_mem hdisj hn, norm_mul,
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    _ = ‖y j‖ ^ p * ∑ n ∈ E j, ‖blockVec p w E j n‖ ^ p := (Finset.mul_sum ..).symm
    _ = ‖y j‖ ^ p := by rw [hsum1, mul_one]

/-- Blockwise weighted `ℓ_2` square sum identity for `blockEmbedFun`. -/
theorem sum_blockEmbedFun_weighted_sq_eq {p : ℝ} (hp : 2 < p)
    {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) {E : ℕ → Finset ℕ}
    (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty) (y : ℕ → ℝ) (j : ℕ) :
    ∑ n ∈ E j, ‖blockEmbedFun p w E y n * w n‖ ^ (2 : ℝ) =
      ‖y j * blockWeight p w E j‖ ^ (2 : ℝ) := by
  have hsum2 : ∑ n ∈ E j, ‖blockVec p w E j n * w n‖ ^ (2 : ℝ) =
      (blockWeight p w E j) ^ (2 : ℝ) := by
    have h1 := lp.hasSum_norm (p := 2) (by norm_num) (blockVec p w E j).toWeightedL2
    have h2r : (2 : ℝ≥0∞).toReal = 2 := rfl
    rw [h2r, norm_toWeightedL2_blockVec hp hw (hne j)] at h1
    have h0 : ∀ n ∉ E j, ‖blockVec p w E j n * w n‖ ^ (2 : ℝ) = 0 := fun n hn ↦ by
      simp [blockVec_apply, hn, Real.zero_rpow two_ne_zero]
    exact (hasSum_sum_of_ne_finset_zero h0).unique h1
  calc ∑ n ∈ E j, ‖blockEmbedFun p w E y n * w n‖ ^ (2 : ℝ)
      = ∑ n ∈ E j, ‖y j‖ ^ (2 : ℝ) * ‖blockVec p w E j n * w n‖ ^ (2 : ℝ) :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [blockEmbedFun_of_mem hdisj hn, mul_assoc, norm_mul,
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    _ = ‖y j‖ ^ (2 : ℝ) * ∑ n ∈ E j, ‖blockVec p w E j n * w n‖ ^ (2 : ℝ) :=
        (Finset.mul_sum ..).symm
    _ = ‖y j‖ ^ (2 : ℝ) * ‖blockWeight p w E j‖ ^ (2 : ℝ) := by
        rw [hsum2, Real.norm_eq_abs (blockWeight p w E j),
          abs_of_pos (blockWeight_pos (p := p) hw (hne j))]
    _ = ‖y j * blockWeight p w E j‖ ^ (2 : ℝ) := by
        rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_mul]

private theorem finset_sum_le_biUnion_blocks {E : ℕ → Finset ℕ}
    (hdisj : Pairwise (Disjoint on E)) {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n)
    (hg_out : ∀ n, (¬ ∃ j, n ∈ E j) → g n = 0) (s : Finset ℕ) :
    ∃ A : Finset ℕ, ∑ n ∈ s, g n ≤ ∑ j ∈ A, ∑ n ∈ E j, g n := by
  classical
  let A : Finset ℕ := (s.subtype fun n ↦ ∃ j, n ∈ E j).image fun x ↦ x.2.choose
  refine ⟨A, ?_⟩
  rw [← Finset.sum_biUnion (fun j _ k _ hjk ↦ hdisj hjk)]
  have h1 : ∑ n ∈ s, g n = ∑ n ∈ s ∩ A.biUnion E, g n := by
    refine (Finset.sum_subset Finset.inter_subset_left fun n hns hnot ↦ ?_).symm
    by_cases hex : ∃ j, n ∈ E j
    · exfalso; apply hnot
      refine Finset.mem_inter.mpr ⟨hns, Finset.mem_biUnion.mpr ⟨hex.choose, ?_, hex.choose_spec⟩⟩
      exact Finset.mem_image.mpr ⟨⟨n, hex⟩, Finset.mem_subtype.mpr hns, rfl⟩
    · exact hg_out n hex
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun n _ _ ↦ hg0 n

/-- Finite-sum `ℓ_p` upper bound for `blockEmbedFun`. -/
theorem sum_blockEmbedFun_le_toLp {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)] {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) {E : ℕ → Finset ℕ} (hdisj : Pairwise (Disjoint on E))
    (hne : ∀ j, (E j).Nonempty) (y : RosenthalXpw p (blockWeight p w E)) (s : Finset ℕ) :
    ∑ n ∈ s, ‖blockEmbedFun p w E y n‖ ^ (ENNReal.ofReal p).toReal ≤
      ‖y.toLp‖ ^ (ENNReal.ofReal p).toReal := by
  have hp0 : 0 < p := by linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [hpr]; exact hp0
  rw [hpr]
  obtain ⟨A, hA⟩ := finset_sum_le_biUnion_blocks hdisj
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (fun n hn ↦ by
      change ‖blockEmbedFun p w E y n‖ ^ p = 0
      rw [blockEmbedFun_of_not_mem hn, norm_zero, Real.zero_rpow hp0.ne']) s
  refine hA.trans ((Finset.sum_congr rfl fun j _ ↦
    sum_blockEmbedFun_rpow_eq hp hw hdisj hne y j).trans_le ?_)
  have hlp := lp.sum_rpow_le_norm_rpow hp_pos y.toLp A
  rwa [hpr] at hlp

/-- Finite-sum weighted `ℓ_2` upper bound for `blockEmbedFun`. -/
theorem sum_blockEmbedFun_le_toWeightedL2 {p : ℝ} (hp : 2 < p) {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) {E : ℕ → Finset ℕ} (hdisj : Pairwise (Disjoint on E))
    (hne : ∀ j, (E j).Nonempty) (y : RosenthalXpw p (blockWeight p w E)) (s : Finset ℕ) :
    ∑ n ∈ s, ‖blockEmbedFun p w E y n * w n‖ ^ (2 : ℝ≥0∞).toReal ≤
      ‖y.toWeightedL2‖ ^ (2 : ℝ≥0∞).toReal := by
  have h2r : (2 : ℝ≥0∞).toReal = 2 := rfl
  rw [h2r]
  obtain ⟨A, hA⟩ := finset_sum_le_biUnion_blocks hdisj
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (fun n hn ↦ by
      change ‖blockEmbedFun p w E y n * w n‖ ^ (2 : ℝ) = 0
      rw [blockEmbedFun_of_not_mem hn, zero_mul, norm_zero, Real.zero_rpow two_ne_zero]) s
  exact hA.trans ((Finset.sum_congr rfl fun j _ ↦
    sum_blockEmbedFun_weighted_sq_eq hp hw hdisj hne y j).trans_le
    (lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) y.toWeightedL2 A))

/-- Linear isometric embedding of `RosenthalXpw p (blockWeight p w E)` into `RosenthalXpw p w`
sending the `j`-th unit vector to `f̃_j = blockVec p w E j`. -/
def blockEmbed (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty) :
    RosenthalXpw p (blockWeight p w E) →ₗᵢ[ℝ] RosenthalXpw p w where
  toFun y := ⟨blockEmbedFun p w E y,
    memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (sum_blockEmbedFun_le_toLp hp hw hdisj hne y)),
    memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (sum_blockEmbedFun_le_toWeightedL2 hp hw hdisj hne y))⟩
  map_add' x y := by
    classical
    ext n; change blockEmbedFun p w E (x + y) n = blockEmbedFun p w E x n + blockEmbedFun p w E y n
    simp only [blockEmbedFun]; split_ifs with h <;> simp [add_mul]
  map_smul' c x := by
    classical
    ext n; change blockEmbedFun p w E (c • x) n = c * blockEmbedFun p w E x n
    simp only [blockEmbedFun]; split_ifs with h <;> simp [mul_assoc]
  norm_map' y := by
    have hp0 : 0 < p := by linarith
    have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
    have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [hpr]; exact hp0
    have h2r : (2 : ℝ≥0∞).toReal = 2 := rfl
    let z : RosenthalXpw p w := ⟨blockEmbedFun p w E y,
      memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (sum_blockEmbedFun_le_toLp hp hw hdisj hne y)),
      memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (sum_blockEmbedFun_le_toWeightedL2 hp hw hdisj hne y))⟩
    change ‖z‖ = ‖y‖
    have h1 : ‖z.toLp‖ = ‖y.toLp‖ := by
      apply le_antisymm
      · exact lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg _) fun s ↦
          sum_blockEmbedFun_le_toLp hp hw hdisj hne y s
      · refine lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg _) fun A ↦ ?_
        rw [hpr]
        have hbi : ∑ j ∈ A, ‖(y.toLp : ℕ → ℝ) j‖ ^ p =
            ∑ n ∈ A.biUnion E, ‖(z.toLp : ℕ → ℝ) n‖ ^ p := by
          rw [Finset.sum_biUnion (fun j _ k _ hjk ↦ hdisj hjk)]
          exact Finset.sum_congr rfl fun j _ ↦
            (sum_blockEmbedFun_rpow_eq hp hw hdisj hne y j).symm
        have hlp := lp.sum_rpow_le_norm_rpow hp_pos z.toLp (A.biUnion E)
        rw [hpr] at hlp
        exact hbi.le.trans hlp
    have h2 : ‖z.toWeightedL2‖ = ‖y.toWeightedL2‖ := by
      apply le_antisymm
      · exact lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (norm_nonneg _) fun s ↦
          sum_blockEmbedFun_le_toWeightedL2 hp hw hdisj hne y s
      · refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (norm_nonneg _) fun A ↦ ?_
        rw [h2r]
        have hbi : ∑ j ∈ A, ‖(y.toWeightedL2 : ℕ → ℝ) j‖ ^ (2 : ℝ) =
            ∑ n ∈ A.biUnion E, ‖(z.toWeightedL2 : ℕ → ℝ) n‖ ^ (2 : ℝ) := by
          rw [Finset.sum_biUnion (fun j _ k _ hjk ↦ hdisj hjk)]
          exact Finset.sum_congr rfl fun j _ ↦
            (sum_blockEmbedFun_weighted_sq_eq hp hw hdisj hne y j).symm
        exact hbi.le.trans (lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) z.toWeightedL2
          (A.biUnion E))
    rw [norm_def, norm_def, h1, h2]

theorem blockEmbed_apply_of_mem {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)] {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) {E : ℕ → Finset ℕ} (hdisj : Pairwise (Disjoint on E))
    (hne : ∀ j, (E j).Nonempty) (y : RosenthalXpw p (blockWeight p w E)) {j n : ℕ}
    (hn : n ∈ E j) :
    blockEmbed p hp w hw E hdisj hne y n = y j * blockVec p w E j n :=
  blockEmbedFun_of_mem hdisj hn

/-- `blockEmbed` maps the `j`-th unit basis vector to `f̃_j = blockVec p w E j`. -/
@[simp, grind =]
theorem blockEmbed_single_one (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E))
    (hne : ∀ j, (E j).Nonempty) (j : ℕ) :
    blockEmbed p hp w hw E hdisj hne (single p (blockWeight p w E) j 1) =
      blockVec p w E j := by
  ext n
  by_cases hex : ∃ k, n ∈ E k
  · obtain ⟨k, hk⟩ := hex
    rw [blockEmbed_apply_of_mem hp hw hdisj hne _ hk, single_apply, Pi.single_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hnot : n ∉ E j := Finset.disjoint_left.mp (hdisj hkj) hk
      simp [hkj, blockVec_apply, hnot]
  · change blockEmbedFun p w E _ n = _
    have hnot : n ∉ E j := fun h ↦ hex ⟨j, h⟩
    rw [blockEmbedFun_of_not_mem hex]
    simp [blockVec_apply, hnot]

/-- The range of `blockEmbed` coincides with the closed block subspace `Y = blockSubspace p w E`. -/
theorem range_blockEmbed_eq_blockSubspace (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E))
    (hne : ∀ j, (E j).Nonempty) :
    LinearMap.range (blockEmbed p hp w hw E hdisj hne).toLinearMap = blockSubspace p w E := by
  let Φ := blockEmbed p hp w hw E hdisj hne
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    change Φ.toContinuousLinearMap y ∈
      closure (Submodule.span ℝ (Set.range (blockVec p w E)) : Set (RosenthalXpw p w))
    have hmem_span : ∀ z ∈ Submodule.span ℝ (Set.range (unitVectorBasis p (blockWeight p w E))),
        Φ.toContinuousLinearMap z ∈ Submodule.span ℝ (Set.range (blockVec p w E)) := fun z hz ↦ by
      induction hz using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨j, rfl⟩
        change blockEmbed p hp w hw E hdisj hne (single p (blockWeight p w E) j 1) ∈ _
        rw [blockEmbed_single_one]
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
      | smul c _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1
    have hd := (unitVectorBasis p (blockWeight p w E)).dense_span y
    rw [Metric.mem_closure_iff] at hd ⊢
    intro ε hε
    obtain ⟨z, hz, hdist⟩ := hd ε hε
    refine ⟨Φ.toContinuousLinearMap z, hmem_span z hz, ?_⟩
    exact (Φ.isometry.dist_eq y z).trans_lt hdist
  · have hclosed : IsClosed (Set.range Φ) :=
      Φ.isometry.isUniformInducing.isComplete_range.isClosed
    refine Submodule.topologicalClosure_minimal _ ?_ hclosed
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨single p (blockWeight p w E) j 1, blockEmbed_single_one p hp w hw E hdisj hne j⟩

private theorem abs_sum_mul_le_Lp_Lq {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {r q : ℝ}
    (hrq : r.HolderConjugate q) :
    |∑ i ∈ s, f i * g i| ≤
      (∑ i ∈ s, |f i| ^ r) ^ (1 / r) * (∑ i ∈ s, |g i| ^ q) ^ (1 / q) := by
  calc |∑ i ∈ s, f i * g i|
      ≤ ∑ i ∈ s, |f i| * |g i| :=
        (abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ abs_mul (f i) (g i))
    _ ≤ (∑ i ∈ s, |(|f i|)| ^ r) ^ (1 / r) * (∑ i ∈ s, |(|g i|)| ^ q) ^ (1 / q) :=
        Real.inner_le_Lp_mul_Lq s (fun i ↦ |f i|) (fun i ↦ |g i|) hrq
    _ = (∑ i ∈ s, |f i| ^ r) ^ (1 / r) * (∑ i ∈ s, |g i| ^ q) ^ (1 / q) := by simp

private theorem blockCoeff_rpow_le {p : ℝ} (hp : 2 < p) {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) {E : ℕ → Finset ℕ} (hne : ∀ j, (E j).Nonempty)
    (x : RosenthalXpw p w) (j : ℕ) :
    |blockCoeff p w E x j| ^ p ≤ ∑ n ∈ E j, |x n| ^ p := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
  have hS := blockSum_pos (p := p) hw (hne j)
  let q : ℝ := p / (p - 1)
  have hpq : q.HolderConjugate p := (Real.HolderConjugate.conjExponent hp1).symm
  have h1q : 1 / q = 1 - 1 / p := by simp only [q]; field_simp
  have hhold := abs_sum_mul_le_Lp_Lq (E j) (fun n ↦ (w n) ^ ((2 * p - 2) / (p - 2))) x hpq
  have hgq : ∑ n ∈ E j, |(w n) ^ ((2 * p - 2) / (p - 2))| ^ q = blockSum p w E j := by
    rw [blockSum_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [abs_of_pos (Real.rpow_pos_of_pos (hw n) _), ← Real.rpow_mul (hw n).le]
    congr 1; simp only [q]; field_simp
  rw [hgq, h1q] at hhold
  have habs : |blockCoeff p w E x j| ≤ (∑ n ∈ E j, |x n| ^ p) ^ (1 / p) := by
    rw [blockCoeff_eq hp hw (hne j) x, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hS _)]
    calc (blockSum p w E j) ^ (1 / p - 1) * |∑ n ∈ E j, (w n) ^ ((2 * p - 2) / (p - 2)) * x n|
        ≤ (blockSum p w E j) ^ (1 / p - 1) *
            ((blockSum p w E j) ^ (1 - 1 / p) * (∑ n ∈ E j, |x n| ^ p) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hhold (Real.rpow_nonneg hS.le _)
      _ = ((blockSum p w E j) ^ (1 / p - 1) * (blockSum p w E j) ^ (1 - 1 / p)) *
            (∑ n ∈ E j, |x n| ^ p) ^ (1 / p) := (mul_assoc ..).symm
      _ = (∑ n ∈ E j, |x n| ^ p) ^ (1 / p) := by
          rw [← Real.rpow_add hS, show (1 / p - 1) + (1 - 1 / p) = 0 by ring,
            Real.rpow_zero, one_mul]
  calc |blockCoeff p w E x j| ^ p
      ≤ ((∑ n ∈ E j, |x n| ^ p) ^ (1 / p)) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) habs hp0.le
    _ = ∑ n ∈ E j, |x n| ^ p := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hp0.ne', Real.rpow_one]

private theorem blockCoeff_weighted_sq_le {p : ℝ} (hp : 2 < p) {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) {E : ℕ → Finset ℕ} (hne : ∀ j, (E j).Nonempty)
    (x : RosenthalXpw p w) (j : ℕ) :
    |blockCoeff p w E x j * blockWeight p w E j| ^ (2 : ℝ) ≤
      ∑ n ∈ E j, |x n * w n| ^ (2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  have hS := blockSum_pos (p := p) hw (hne j)
  have h22 : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have hsplit : ∑ n ∈ E j, (w n) ^ ((2 * p - 2) / (p - 2)) * x n =
      ∑ n ∈ E j, (w n) ^ (p / (p - 2)) * (x n * w n) :=
    Finset.sum_congr rfl fun n _ ↦ by
      have hw1 : (w n) ^ ((2 * p - 2) / (p - 2)) = (w n) ^ (p / (p - 2)) * w n := by
        rw [← Real.rpow_add_one (hw n).ne']; congr 1; field_simp; ring
      rw [hw1]; ring
  have hhold := abs_sum_mul_le_Lp_Lq (E j) (fun n ↦ (w n) ^ (p / (p - 2)))
    (fun n ↦ x n * w n) h22
  have hg2 : ∑ n ∈ E j, |(w n) ^ (p / (p - 2))| ^ (2 : ℝ) = blockSum p w E j := by
    rw [blockSum_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [abs_of_pos (Real.rpow_pos_of_pos (hw n) _), ← Real.rpow_mul (hw n).le]
    congr 1; ring
  rw [hg2] at hhold
  have habs : |blockCoeff p w E x j * blockWeight p w E j| ≤
      (∑ n ∈ E j, |x n * w n| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [blockCoeff_eq hp hw (hne j) x, blockWeight, mul_right_comm, ← Real.rpow_add hS,
      hsplit, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hS _)]
    have hexp : 1 / p - 1 + (p - 2) / (2 * p) = -(1 / 2 : ℝ) := by field_simp; ring
    rw [hexp]
    calc (blockSum p w E j) ^ (-(1 / 2 : ℝ)) *
          |∑ n ∈ E j, (w n) ^ (p / (p - 2)) * (x n * w n)|
        ≤ (blockSum p w E j) ^ (-(1 / 2 : ℝ)) *
            ((blockSum p w E j) ^ (1 / 2 : ℝ) *
              (∑ n ∈ E j, |x n * w n| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hhold (Real.rpow_nonneg hS.le _)
      _ = ((blockSum p w E j) ^ (-(1 / 2 : ℝ)) * (blockSum p w E j) ^ (1 / 2 : ℝ)) *
            (∑ n ∈ E j, |x n * w n| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := (mul_assoc ..).symm
      _ = (∑ n ∈ E j, |x n * w n| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hS, neg_add_cancel, Real.rpow_zero, one_mul]
  calc |blockCoeff p w E x j * blockWeight p w E j| ^ (2 : ℝ)
      ≤ ((∑ n ∈ E j, |x n * w n| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) habs zero_le_two
    _ = ∑ n ∈ E j, |x n * w n| ^ (2 : ℝ) := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        norm_num

/-- Finite-sum `ℓ_p` bound for `blockCoeff`. -/
theorem sum_blockCoeff_rpow_le {p : ℝ} (hp : 2 < p) {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) {E : ℕ → Finset ℕ} (hdisj : Pairwise (Disjoint on E))
    (hne : ∀ j, (E j).Nonempty) (x : RosenthalXpw p w) (A : Finset ℕ) :
    ∑ j ∈ A, ‖blockCoeff p w E x j‖ ^ (ENNReal.ofReal p).toReal ≤
      ‖x.toLp‖ ^ (ENNReal.ofReal p).toReal := by
  have hp0 : 0 < p := by linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [hpr]; exact hp0
  rw [hpr]
  calc ∑ j ∈ A, ‖blockCoeff p w E x j‖ ^ p
      ≤ ∑ j ∈ A, ∑ n ∈ E j, |x n| ^ p :=
        Finset.sum_le_sum fun j _ ↦ by
          simpa only [Real.norm_eq_abs] using blockCoeff_rpow_le hp hw hne x j
    _ = ∑ n ∈ A.biUnion E, ‖(x.toLp : ℕ → ℝ) n‖ ^ p := by
        rw [Finset.sum_biUnion (fun j _ k _ hjk ↦ hdisj hjk)]
        simp only [toLp_apply, Real.norm_eq_abs]
    _ ≤ ‖x.toLp‖ ^ p := by
        have hlp := lp.sum_rpow_le_norm_rpow hp_pos x.toLp (A.biUnion E)
        rwa [hpr] at hlp

/-- Finite-sum weighted `ℓ_2` bound for `blockCoeff`. -/
theorem sum_blockCoeff_weighted_sq_le {p : ℝ} (hp : 2 < p) {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) {E : ℕ → Finset ℕ} (hdisj : Pairwise (Disjoint on E))
    (hne : ∀ j, (E j).Nonempty) (x : RosenthalXpw p w) (A : Finset ℕ) :
    ∑ j ∈ A, ‖blockCoeff p w E x j * blockWeight p w E j‖ ^ (2 : ℝ≥0∞).toReal ≤
      ‖x.toWeightedL2‖ ^ (2 : ℝ≥0∞).toReal := by
  have h2r : (2 : ℝ≥0∞).toReal = 2 := rfl
  rw [h2r]
  calc ∑ j ∈ A, ‖blockCoeff p w E x j * blockWeight p w E j‖ ^ (2 : ℝ)
      ≤ ∑ j ∈ A, ∑ n ∈ E j, |x n * w n| ^ (2 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ by
          simpa only [Real.norm_eq_abs] using blockCoeff_weighted_sq_le hp hw hne x j
    _ = ∑ n ∈ A.biUnion E, ‖(x.toWeightedL2 : ℕ → ℝ) n‖ ^ (2 : ℝ) := by
        rw [Finset.sum_biUnion (fun j _ k _ hjk ↦ hdisj hjk)]
        simp only [toWeightedL2_apply, Real.norm_eq_abs]
    _ ≤ ‖x.toWeightedL2‖ ^ (2 : ℝ) :=
        lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x.toWeightedL2 (A.biUnion E)

/-- Contractive continuous linear map `x ↦ (blockCoeff p w E x j)_j` from `RosenthalXpw p w` onto
`RosenthalXpw p (blockWeight p w E)`. -/
def blockCoeffCLM (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty) :
    RosenthalXpw p w →L[ℝ] RosenthalXpw p (blockWeight p w E) :=
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith)]; linarith
  LinearMap.mkContinuous
    { toFun x := ⟨blockCoeff p w E x,
        memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (sum_blockCoeff_rpow_le hp hw hdisj hne x)),
        memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (sum_blockCoeff_weighted_sq_le hp hw hdisj hne x))⟩
      map_add' x y := by
        ext j
        change blockCoeff p w E (x + y) j = blockCoeff p w E x j + blockCoeff p w E y j
        simp only [blockCoeff, add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' c x := by
        ext j
        change blockCoeff p w E (c • x) j = c * blockCoeff p w E x j
        simp only [blockCoeff, smul_apply]
        have hmul : ∑ n ∈ E j, (w n) ^ 2 * (w n) ^ (2 / (p - 2)) * (c * x n) =
            c * ∑ n ∈ E j, (w n) ^ 2 * (w n) ^ (2 / (p - 2)) * x n := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
        rw [hmul]; ring }
    1
    (fun x ↦ by
      rw [one_mul, norm_le_iff]
      exact ⟨(lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg _)
        (sum_blockCoeff_rpow_le hp hw hdisj hne x)).trans x.norm_toLp_le,
        (lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (norm_nonneg _)
          (sum_blockCoeff_weighted_sq_le hp hw hdisj hne x)).trans x.norm_toWeightedL2_le⟩)

@[simp, grind =]
theorem blockCoeffCLM_apply (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty)
    (x : RosenthalXpw p w) (j : ℕ) :
    blockCoeffCLM p hp w hw E hdisj hne x j = blockCoeff p w E x j := rfl

/-- `blockCoeffCLM` has operator norm at most `1`. -/
theorem norm_blockCoeffCLM_le (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E))
    (hne : ∀ j, (E j).Nonempty) :
    ‖blockCoeffCLM p hp w hw E hdisj hne‖ ≤ 1 := by
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith)]; linarith
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, norm_le_iff]
  exact ⟨(lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg _)
    (fun A ↦ sum_blockCoeff_rpow_le hp hw hdisj hne x A)).trans x.norm_toLp_le,
    (lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (norm_nonneg _)
      (fun A ↦ sum_blockCoeff_weighted_sq_le hp hw hdisj hne x A)).trans
      x.norm_toWeightedL2_le⟩

/-- `blockCoeffCLM` is a left inverse to `blockEmbed`. -/
@[simp, grind =]
theorem blockCoeffCLM_blockEmbed (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E))
    (hne : ∀ j, (E j).Nonempty) (y : RosenthalXpw p (blockWeight p w E)) :
    blockCoeffCLM p hp w hw E hdisj hne (blockEmbed p hp w hw E hdisj hne y) = y := by
  have hp0 : 0 < p := by linarith
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  ext j
  have hS := blockSum_pos (p := p) hw (hne j)
  rw [blockCoeffCLM_apply, blockCoeff_eq hp hw (hne j)]
  have hsum : ∑ n ∈ E j, (w n) ^ ((2 * p - 2) / (p - 2)) *
      blockEmbed p hp w hw E hdisj hne y n =
      y j * (blockSum p w E j) ^ (1 - 1 / p) := by
    calc ∑ n ∈ E j, (w n) ^ ((2 * p - 2) / (p - 2)) * blockEmbed p hp w hw E hdisj hne y n
        = ∑ n ∈ E j, y j * (blockNormLp p w E j)⁻¹ * (w n) ^ (2 * p / (p - 2)) :=
          Finset.sum_congr rfl fun n hn ↦ by
            rw [blockEmbed_apply_of_mem hp hw hdisj hne y hn, blockVec_apply]
            simp only [hn, ↓reduceIte]
            have hw_exp : (w n) ^ ((2 * p - 2) / (p - 2)) * (w n) ^ (2 / (p - 2)) =
                (w n) ^ (2 * p / (p - 2)) := by
              rw [← Real.rpow_add (hw n)]; congr 1; field_simp; ring
            calc (w n) ^ ((2 * p - 2) / (p - 2)) *
                  (y j * ((blockNormLp p w E j)⁻¹ * (w n) ^ (2 / (p - 2))))
                = y j * (blockNormLp p w E j)⁻¹ *
                    ((w n) ^ ((2 * p - 2) / (p - 2)) * (w n) ^ (2 / (p - 2))) := by ring
              _ = y j * (blockNormLp p w E j)⁻¹ * (w n) ^ (2 * p / (p - 2)) := by rw [hw_exp]
      _ = y j * (blockNormLp p w E j)⁻¹ * blockSum p w E j := by
          rw [← Finset.mul_sum]; rfl
      _ = y j * (blockSum p w E j) ^ (1 - 1 / p) := by
          rw [blockNormLp_eq hp hw j, ← Real.rpow_neg hS.le, mul_assoc,
            ← Real.rpow_add_one hS.ne']
          congr 2; ring
  rw [hsum, ← mul_assoc, mul_comm _ (y j), mul_assoc, ← Real.rpow_add hS,
    show (1 / p - 1) + (1 - 1 / p) = 0 by ring, Real.rpow_zero, mul_one]

/-- Linear isometric equivalence between `X_{p, (β_j)}` and the closed block subspace `Y` sending
the unit vector basis to `(f̃_j)`. -/
def blockIso (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty) :
    RosenthalXpw p (blockWeight p w E) ≃ₗᵢ[ℝ] blockSubspace p w E where
  toFun y := ⟨blockEmbed p hp w hw E hdisj hne y, by
    rw [← range_blockEmbed_eq_blockSubspace p hp w hw E hdisj hne]
    exact ⟨y, rfl⟩⟩
  invFun z := blockCoeffCLM p hp w hw E hdisj hne z.1
  map_add' x y := Subtype.ext (map_add (blockEmbed p hp w hw E hdisj hne) x y)
  map_smul' c x := Subtype.ext (map_smul (blockEmbed p hp w hw E hdisj hne) c x)
  left_inv y := blockCoeffCLM_blockEmbed p hp w hw E hdisj hne y
  right_inv z := by
    apply Subtype.ext
    have hz : z.1 ∈ LinearMap.range (blockEmbed p hp w hw E hdisj hne).toLinearMap := by
      rw [range_blockEmbed_eq_blockSubspace p hp w hw E hdisj hne]; exact z.2
    obtain ⟨y, hy⟩ := hz
    have hy' : blockEmbed p hp w hw E hdisj hne y = z.1 := hy
    change blockEmbed p hp w hw E hdisj hne (blockCoeffCLM p hp w hw E hdisj hne z.1) = z.1
    rw [← hy', blockCoeffCLM_blockEmbed]
  norm_map' y := (blockEmbed p hp w hw E hdisj hne).norm_map y

@[simp, grind =]
theorem coe_blockIso_apply (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty)
    (y : RosenthalXpw p (blockWeight p w E)) :
    (blockIso p hp w hw E hdisj hne y : RosenthalXpw p w) =
      blockEmbed p hp w hw E hdisj hne y := rfl

theorem coe_blockIso_unitVectorBasis (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E))
    (hne : ∀ j, (E j).Nonempty) (j : ℕ) :
    (blockIso p hp w hw E hdisj hne (unitVectorBasis p (blockWeight p w E) j) :
      RosenthalXpw p w) = blockVec p w E j :=
  blockEmbed_single_one p hp w hw E hdisj hne j

/-- Unconditional Schauder basis `(f̃_j)` of `Y = blockSubspace p w E`, transported from the unit
vector basis of `X_{p, (β_j)}` via `blockIso`. -/
def blockBasis (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty) :
    UnconditionalSchauderBasis ℕ ℝ (blockSubspace p w E) :=
  (unitVectorBasis p (blockWeight p w E)).map
    (blockIso p hp w hw E hdisj hne).toContinuousLinearEquiv

@[simp, grind =]
theorem coe_blockBasis_apply (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty) (j : ℕ) :
    (blockBasis p hp w hw E hdisj hne j : RosenthalXpw p w) = blockVec p w E j := by
  rw [blockBasis, GeneralSchauderBasis.map_apply]
  exact coe_blockIso_unitVectorBasis p hp w hw E hdisj hne j

/-- Norm-`1` continuous linear projection `P : X_{p,w} →L[ℝ] X_{p,w}` onto `blockSubspace p w E`. -/
def blockProj (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty) :
    RosenthalXpw p w →L[ℝ] RosenthalXpw p w :=
  (blockEmbed p hp w hw E hdisj hne).toContinuousLinearMap.comp
    (blockCoeffCLM p hp w hw E hdisj hne)

/-- `blockProj` is a contraction (`‖P‖ ≤ 1`). -/
theorem norm_blockProj_le (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty) :
    ‖blockProj p hp w hw E hdisj hne‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖(blockEmbed p hp w hw E hdisj hne).toContinuousLinearMap‖ *
        ‖blockCoeffCLM p hp w hw E hdisj hne‖
      ≤ 1 * 1 := mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
        (norm_blockCoeffCLM_le p hp w hw E hdisj hne) (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- `blockProj` is idempotent (`P ∘ P = P`). -/
@[simp, grind =]
theorem blockProj_comp_self (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty) :
    (blockProj p hp w hw E hdisj hne).comp (blockProj p hp w hw E hdisj hne) =
      blockProj p hp w hw E hdisj hne := by
  ext x n
  change blockEmbed p hp w hw E hdisj hne
    (blockCoeffCLM p hp w hw E hdisj hne
      (blockEmbed p hp w hw E hdisj hne (blockCoeffCLM p hp w hw E hdisj hne x))) n = _
  rw [blockCoeffCLM_blockEmbed]
  rfl

/-- `blockProj` fixes every element of `blockSubspace p w E`. -/
theorem blockProj_eq_self_of_mem {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)] {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) {E : ℕ → Finset ℕ} (hdisj : Pairwise (Disjoint on E))
    (hne : ∀ j, (E j).Nonempty) {y : RosenthalXpw p w} (hy : y ∈ blockSubspace p w E) :
    blockProj p hp w hw E hdisj hne y = y := by
  rw [← range_blockEmbed_eq_blockSubspace p hp w hw E hdisj hne] at hy
  obtain ⟨z, rfl⟩ := hy
  change blockEmbed p hp w hw E hdisj hne
    (blockCoeffCLM p hp w hw E hdisj hne (blockEmbed p hp w hw E hdisj hne z)) =
      blockEmbed p hp w hw E hdisj hne z
  rw [blockCoeffCLM_blockEmbed]

/-- The range of `blockProj` is precisely the closed block subspace `Y = blockSubspace p w E`. -/
theorem range_blockProj_eq_blockSubspace (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E))
    (hne : ∀ j, (E j).Nonempty) :
    LinearMap.range (blockProj p hp w hw E hdisj hne).toLinearMap = blockSubspace p w E := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [← range_blockEmbed_eq_blockSubspace p hp w hw E hdisj hne]
    exact ⟨blockCoeffCLM p hp w hw E hdisj hne x, rfl⟩
  · intro y hy
    exact ⟨y, blockProj_eq_self_of_mem hp hw hdisj hne hy⟩

/-- `blockProj` has exact operator norm `1`. -/
theorem norm_blockProj (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty) :
    ‖blockProj p hp w hw E hdisj hne‖ = 1 := by
  apply le_antisymm (norm_blockProj_le p hp w hw E hdisj hne)
  let v := blockVec p w E 0
  have hv_mem : v ∈ blockSubspace p w E :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, rfl⟩)
  have hv_pos : 0 < ‖v‖ := by
    have h1 : ‖v.toLp‖ = 1 := norm_toLp_blockVec hp hw (hne 0)
    exact lt_of_lt_of_le (by linarith) v.norm_toLp_le
  have hle := (blockProj p hp w hw E hdisj hne).le_opNorm v
  rw [blockProj_eq_self_of_mem hp hw hdisj hne hv_mem] at hle
  nlinarith

/-- Unconditional series expansion of `blockProj`:
`P(x) = ∑_j ⟨‖f_j‖_p ‖f_j‖_{2,w}^{-2} f_j, x⟩_{2,w} f̃_j`. -/
theorem hasSum_blockProj (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty)
    (x : RosenthalXpw p w) :
    HasSum (fun j ↦ blockCoeff p w E x j • blockVec p w E j)
      (blockProj p hp w hw E hdisj hne x) (SummationFilter.unconditional ℕ) := by
  let y := blockCoeffCLM p hp w hw E hdisj hne x
  have hy := (unitVectorBasis p (blockWeight p w E)).expansion y
  have hmap := hy.map (blockEmbed p hp w hw E hdisj hne).toContinuousLinearMap
    (blockEmbed p hp w hw E hdisj hne).continuous
  refine hmap.congr_fun fun j ↦ ?_
  dsimp only [Function.comp_def]
  symm
  change blockEmbed p hp w hw E hdisj hne (y j • single p (blockWeight p w E) j 1) = _
  rw [map_smul, blockEmbed_single_one]
  rfl

/-- `tsum` formula for `blockProj` matching `P(x) = ∑'_j blockCoeff x j • f̃_j`. -/
theorem blockProj_eq_tsum (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (E : ℕ → Finset ℕ) (hdisj : Pairwise (Disjoint on E)) (hne : ∀ j, (E j).Nonempty)
    (x : RosenthalXpw p w) :
    blockProj p hp w hw E hdisj hne x = ∑' j, blockCoeff p w E x j • blockVec p w E j :=
  (hasSum_blockProj p hp w hw E hdisj hne x).tsum_eq.symm

end BlockIsometryAndProjection

end Blocks

end RosenthalXpw

end Papers.arxiv_2401_09583
