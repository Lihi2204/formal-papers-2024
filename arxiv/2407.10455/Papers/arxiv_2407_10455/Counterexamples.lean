module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "On collectively L-weakly
   compact sets of operators", arXiv:2407.10455, https://arxiv.org/abs/2407.10455v2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import PaperLib.Analysis.WalshFourier.Basis
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2407_10455.Defs
public import Papers.arxiv_2407_10455.Examples
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.MeasureTheory.Function.Lp.Order

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Case-2 Refutations of Four Claimed Results in Section 2

Formalization of `0`-`sorry`, standard-Lean-axiom refutations of the four irreparably false key
claims from `arXiv:2407.10455v2` (Eduard Emelyanov, *On collectively L-weakly compact sets of
operators*):

1. `Corollary \ref{CLW-MW-are-CWC}` (collectively Mwc part, `main.tex:390-395`):
   `{rankOneL1Seq n}` on `ℓ¹(ℕ, ℝ)` is collectively M-weakly compact
   (`isCollectivelyMwc_range_rankOneL1Seq`) yet not collectively weakly compact, refuting the
   universal claim (`not_forall_isCollectivelyWeaklyCompact_of_isCollectivelyMwc`).
2. `Proposition \ref{|sigma|-totally bounded}` (`main.tex:467-476`):
   with `E = ℝ` and `F = L²(DyadicGroup, haarMeasure)`, `S_k(t) = t • v_k` is dominated by
   `T(t) = t • 1` where `v_k = (1 + r_k) / 2`, `T[0, x]` is `|σ|(F, F')`-totally bounded for all
   `x ≥ 0`, yet `⋃ k, S_k[0, 1]` is not `|σ|(F, F')`-totally bounded
   (`not_forall_isAbsWeakTotallyBounded_of_dominated_singleton`).
3. `Theorem \ref{DF-Domi}` (`main.tex:515-521`):
   on the same `(E, F, 𝒮, T)`, both `OrderedDual ℝ` and `L²(haarMeasure)` have order-continuous
   norms and `T` is compact, yet `𝒮` is not collectively compact
   (`not_forall_isCollectivelyCompact_of_dominated_compact_orderContinuous`).
4. `Theorem \ref{AB-S3}` (`main.tex:503-509`):
   on `E = L²(DyadicGroup, haarMeasure)`, `S_k(g) = (∫ g) • v_k` is dominated by the rank-one
   compact positive operator `T(g) = (∫ g) • 1`, yet `{(S_k)^3}` fails to be collectively compact
   since `(S_k)^3(1) = (1 / 4) • v_k`
   (`not_forall_isCollectivelyCompact_cube_of_dominated_compact`).

All declarations live inside `namespace Papers.arxiv_2407_10455` under standard Lean axioms.

## Source correspondence

- `main.tex`:
  - `\label{CLW-MW-are-CWC}` (`main.tex:390-395`, Mwc part):
    `isCollectivelyMwc_range_rankOneL1Seq`,
    `not_forall_isCollectivelyWeaklyCompact_of_isCollectivelyMwc`,
    `nonvacuous_banachLattice_lp_one`.
  - `\label{|sigma|-totally bounded}` (`main.tex:467-476`):
    `domCounterexampleDomOp`, `domCounterexampleFamilyOp`, `isDominatedBy_domCounterexample`,
    `isAbsWeakTotallyBounded_domCounterexampleDomOp_Icc`,
    `not_isAbsWeakTotallyBounded_domCounterexample_Icc_one`,
    `not_forall_isAbsWeakTotallyBounded_of_dominated_singleton`.
  - `\label{DF-Domi}` (`main.tex:515-521`):
    `hasOrderContinuousNorm_orderedDual_real`, `not_isCollectivelyCompact_domCounterexample`,
    `not_forall_isCollectivelyCompact_of_dominated_compact_orderContinuous`.
  - `\label{AB-S3}` (`main.tex:503-509`):
    `cubeCounterexampleDomOp`, `cubeCounterexampleFamilyOp`, `isDominatedBy_cubeCounterexample`,
    `cubeCounterexampleFamilyOp_pow_three_haarOneLp`,
    `not_isCollectivelyCompact_cube_cubeCounterexample`,
    `not_forall_isCollectivelyCompact_cube_of_dominated_compact`.

## Formalization Notes

- `Corollary \ref{CLW-MW-are-CWC}` (collectively Mwc half),
  `Proposition \ref{|sigma|-totally bounded}`, `Theorem \ref{DF-Domi}`, and
  `Theorem \ref{AB-S3}` are irreparably false under all standing hypotheses and are refuted here
  under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_10455

open Bornology Filter LatticeOrderedAddCommGroup MeasureTheory MeasureTheory.WalshFourier
open Metric Set Topology
open scoped ENNReal

/-! ### Private Helpers -/

section Helpers

private lemma not_totallyBounded_of_const_le_dist {X : Type*} [MetricSpace X] {f : ℕ → X}
    {c : ℝ} (hc : 0 < c) (hdist : ∀ m n, m ≠ n → c ≤ dist (f m) (f n)) :
    ¬ TotallyBounded (Set.range f) := by
  intro htb
  obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp htb (c / 2) (half_pos hc)
  choose g hgt hgball using fun k ↦ mem_iUnion₂.mp (htcov (mem_range_self k))
  have := htfin.to_subtype
  obtain ⟨m, n, hne, hgn⟩ := Finite.exists_ne_map_eq_of_infinite fun k ↦ (⟨g k, hgt k⟩ : t)
  have hgn' : g m = g n := congrArg Subtype.val hgn
  linarith [hdist m n hne, dist_triangle_right (f m) (f n) (g n),
    hgn' ▸ Metric.mem_ball.mp (hgball m), Metric.mem_ball.mp (hgball n)]

private lemma isCompactOperator_smulRight {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E →L[ℝ] ℝ) (y : F) :
    IsCompactOperator (φ.smulRight y) := by
  have hle : LinearMap.range ((φ.smulRight y : E →L[ℝ] F) : E →ₗ[ℝ] F) ≤
      Submodule.span ℝ ({y} : Set F) := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ (φ x) (Submodule.subset_span (mem_singleton y))
  have : Module.Finite ℝ (Submodule.span ℝ ({y} : Set F)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_singleton y)
  have hfin :
      Module.Finite ℝ (LinearMap.range ((φ.smulRight y : E →L[ℝ] F) : E →ₗ[ℝ] F)) :=
    Module.Finite.of_injective _ (Submodule.inclusion_injective hle)
  exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin)

end Helpers

/-! ### Part 1: Refutation of `Corollary \ref{CLW-MW-are-CWC}` (Mwc Part) -/

section RefuteMwcCwc

/-- The rank-one operator sequence `rankOneL1Seq n x = x 0 • e_n` on `ℓ¹(ℕ, ℝ)` is collectively
M-weakly compact: any disjoint sequence `(x_k)` in `ℓ¹` has `x_k 0 = 0` for all but at most
one `k`. -/
theorem isCollectivelyMwc_range_rankOneL1Seq :
    IsCollectivelyMwc (Set.range rankOneL1Seq) := by
  rw [isCollectivelyMwc_iff]
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩, fun x _ hdisj ε hε ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (norm_rankOneL1Seq n).le
  · have hAtMostOne {m n : ℕ} (hmn : m ≠ n) : x m 0 = 0 ∨ x n 0 = 0 := by
      have h0 : (|x m| ⊓ |x n|) 0 = 0 := by
        have hdm := hdisj m n hmn
        rw [VectorLattice.disjoint_iff] at hdm
        rw [hdm]
        rfl
      rw [lp.inf_apply, lp.abs_apply, lp.abs_apply] at h0
      rcases le_total |x m 0| |x n 0| with hle | hle
      · left; rwa [min_eq_left hle, abs_eq_zero] at h0
      · right; rwa [min_eq_right hle, abs_eq_zero] at h0
    rcases em (∃ k₀ : ℕ, x k₀ 0 ≠ 0) with ⟨k₀, hk₀⟩ | hex
    · refine ⟨k₀ + 1, fun k hk T hT ↦ ?_⟩
      obtain ⟨n, rfl⟩ := hT
      have hkx0 : x k 0 = 0 := (hAtMostOne (by omega)).resolve_left hk₀
      rwa [rankOneL1Seq_apply, hkx0, zero_smul, norm_zero]
    · push Not at hex
      refine ⟨0, fun k _ T hT ↦ ?_⟩
      obtain ⟨n, rfl⟩ := hT
      rwa [rankOneL1Seq_apply, hex k, zero_smul, norm_zero]

/-- **Refutation of collective Mwc → collective weak compactness**:
not every collectively M-weakly compact set of bounded linear operators from a real Banach lattice
`E` into a real Banach space `Y` is collectively weakly compact, witnessed by `E = Y = ℓ¹(ℕ, ℝ)`
and `𝒯 = Set.range rankOneL1Seq`. -/
theorem not_forall_isCollectivelyWeaklyCompact_of_isCollectivelyMwc :
    ¬ (∀ (E Y : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (𝒯 : Set (E →L[ℝ] Y)),
      IsCollectivelyMwc 𝒯 → IsCollectivelyWeaklyCompact 𝒯) := by
  intro h
  exact not_isCollectivelyWeaklyCompact_range_rankOneL1Seq
    (h (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 1) (Set.range rankOneL1Seq)
      isCollectivelyMwc_range_rankOneL1Seq)

/-- Non-vacuity witness for `ℓ¹(ℕ, ℝ)`: satisfies every standing Banach-lattice and Banach-space
typeclass hypothesis, is infinite-dimensional, and supports the nonempty collectively M-weakly
compact family `Set.range rankOneL1Seq`. -/
theorem nonvacuous_banachLattice_lp_one :
    CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 1) ∧
      IsOrderedAddMonoid (lp (fun _ : ℕ ↦ ℝ) 1) ∧
      PosSMulMono ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ∧
      HasSolidNorm (lp (fun _ : ℕ ↦ ℝ) 1) ∧
      ¬ Module.Finite ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ∧
      (Set.range rankOneL1Seq).Nonempty ∧
      IsCollectivelyMwc (Set.range rankOneL1Seq) := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_,
    ⟨rankOneL1Seq 0, 0, rfl⟩, isCollectivelyMwc_range_rankOneL1Seq⟩
  intro hfin
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun n ↦ lp.single 1 n (1 : ℝ)
  have hlin : LinearIndependent ℝ e := linearIndependent_iff'.mpr fun s g hg i his ↦ by
    have hcoord := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 1 ↦ x i) hg
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply, e] at hcoord
    rwa [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [lp.single_apply_ne 1 j 1 hji.symm, mul_zero])
      (fun hi ↦ absurd his hi), lp.single_apply_self, mul_one] at hcoord
  let N : ℕ := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 1) + 1
  have hle : N ≤ Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
    simpa [N] using (hlin.comp (Fin.val : Fin N → ℕ) Fin.val_injective).fintype_card_le_finrank
  omega

end RefuteMwcCwc

/-! ### Part 2: Rademacher–Walsh `L²(DyadicGroup, haarMeasure)` Carrier Setup -/

section RademacherL2Setup

/-- The constant function `1` in `L²(DyadicGroup, haarMeasure)`. -/
noncomputable def haarOneLp : Lp ℝ 2 haarMeasure :=
  Lp.const 2 haarMeasure (1 : ℝ)

lemma haarOneLp_def :
    haarOneLp = Lp.const 2 haarMeasure (1 : ℝ) :=
  haarOneLp.eq_1

/-- Pointwise a.e. characterization of `haarOneLp`. -/
theorem haarOneLp_coeFn_ae :
    (haarOneLp : DyadicGroup → ℝ) =ᵐ[haarMeasure] fun _ ↦ (1 : ℝ) := by
  rw [haarOneLp_def]
  exact Lp.coeFn_const 2 haarMeasure (1 : ℝ)

/-- Nonnegativity of the constant function `1` in `L²(DyadicGroup, haarMeasure)`. -/
theorem haarOneLp_nonneg :
    (0 : Lp ℝ 2 haarMeasure) ≤ haarOneLp := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [haarOneLp_coeFn_ae] with x hx
  rw [hx]
  exact zero_le_one

/-- `haarOneLp` has `L²`-norm equal to `1`. -/
theorem norm_haarOneLp : ‖haarOneLp‖ = 1 := by
  rw [haarOneLp_def, Lp.norm_const 2 haarMeasure (1 : ℝ) two_ne_zero, norm_one,
    measureReal_def, haarMeasure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one]

private lemma rademacherHalf_nonneg (k : ℕ) (x : DyadicGroup) :
    0 ≤ (1 + rademacher k x) / 2 := by
  have h1 : -1 ≤ rademacher k x := (abs_le.mp (abs_rademacher k x).le).1
  linarith

private lemma rademacherHalf_le_one (k : ℕ) (x : DyadicGroup) :
    (1 + rademacher k x) / 2 ≤ 1 := by
  have h1 : rademacher k x ≤ 1 := (abs_le.mp (abs_rademacher k x).le).2
  linarith

/-- Each shifted Rademacher indicator `(1 + r_k) / 2` belongs to `L²(DyadicGroup, haarMeasure)`. -/
theorem memLp_rademacherHalf (k : ℕ) :
    MemLp (fun x ↦ (1 + rademacher k x) / 2) 2 haarMeasure := by
  refine MemLp.of_bound
    ((measurable_const.add (measurable_rademacher k)).div_const 2).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (rademacherHalf_nonneg k x)]
  exact rademacherHalf_le_one k x

/-- The `{0, 1}`-valued Rademacher indicator `(1 + r_k) / 2` in `L²(DyadicGroup, haarMeasure)`. -/
noncomputable def rademacherHalfLp (k : ℕ) : Lp ℝ 2 haarMeasure :=
  (memLp_rademacherHalf k).toLp (fun x ↦ (1 + rademacher k x) / 2)

lemma rademacherHalfLp_def (k : ℕ) :
    rademacherHalfLp k = (memLp_rademacherHalf k).toLp (fun x ↦ (1 + rademacher k x) / 2) :=
  rademacherHalfLp.eq_1 k

/-- Pointwise a.e. characterization of `rademacherHalfLp k`. -/
theorem rademacherHalfLp_coeFn_ae (k : ℕ) :
    (rademacherHalfLp k : DyadicGroup → ℝ) =ᵐ[haarMeasure] fun x ↦ (1 + rademacher k x) / 2 := by
  rw [rademacherHalfLp_def]
  exact (memLp_rademacherHalf k).coeFn_toLp

/-- Nonnegativity of `rademacherHalfLp k` in `L²(DyadicGroup, haarMeasure)`. -/
theorem rademacherHalfLp_nonneg (k : ℕ) :
    (0 : Lp ℝ 2 haarMeasure) ≤ rademacherHalfLp k := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [rademacherHalfLp_coeFn_ae k] with x hx
  rw [hx]
  exact rademacherHalf_nonneg k x

/-- Pointwise bound `rademacherHalfLp k ≤ haarOneLp` in `L²(DyadicGroup, haarMeasure)`. -/
theorem rademacherHalfLp_le_haarOneLp (k : ℕ) :
    rademacherHalfLp k ≤ haarOneLp := by
  rw [← Lp.coeFn_le]
  filter_upwards [rademacherHalfLp_coeFn_ae k, haarOneLp_coeFn_ae] with x hxk hx1
  rw [hxk, hx1]
  exact rademacherHalf_le_one k x

private lemma integrable_rademacher (k : ℕ) :
    Integrable (rademacher k) haarMeasure :=
  (integrable_walsh (2 ^ k)).congr (Filter.Eventually.of_forall fun x ↦ walsh_two_pow k x)

/-- The Haar integral of `rademacherHalfLp k` equals `1 / 2`. -/
theorem integral_rademacherHalfLp (k : ℕ) :
    ∫ x, (rademacherHalfLp k : DyadicGroup → ℝ) x ∂haarMeasure = 1 / 2 := by
  rw [integral_congr_ae (rademacherHalfLp_coeFn_ae k)]
  have heq : (fun x : DyadicGroup ↦ (1 + rademacher k x) / 2) =
      fun x ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * rademacher k x := by
    ext x
    ring
  rw [heq, integral_add (integrable_const _) ((integrable_rademacher k).const_mul _),
    integral_const_mul, integral_rademacher k, mul_zero, add_zero, integral_const,
    measureReal_def, haarMeasure_univ, ENNReal.toReal_one, one_smul]

private lemma abs_rademacherHalf_sub_eq (m n : ℕ) (x : DyadicGroup) :
    |(1 + rademacher m x) / 2 - (1 + rademacher n x) / 2| =
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * (walsh (2 ^ m) x * walsh (2 ^ n) x) := by
  rw [walsh_two_pow, walsh_two_pow, rademacher_def m x, rademacher_def n x]
  split_ifs <;> norm_num

private lemma sq_rademacherHalf_sub_eq (m n : ℕ) (x : DyadicGroup) :
    ((1 + rademacher m x) / 2 - (1 + rademacher n x) / 2) ^ 2 =
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * (walsh (2 ^ m) x * walsh (2 ^ n) x) := by
  rw [walsh_two_pow, walsh_two_pow, rademacher_def m x, rademacher_def n x]
  split_ifs <;> norm_num

private lemma integral_half_sub_half_walsh_mul {m n : ℕ} (hmn : m ≠ n) :
    ∫ x, ((1 / 2 : ℝ) - (1 / 2 : ℝ) * (walsh (2 ^ m) x * walsh (2 ^ n) x)) ∂haarMeasure =
      1 / 2 := by
  have hint_prod : Integrable (fun x : DyadicGroup ↦ walsh (2 ^ m) x * walsh (2 ^ n) x)
      haarMeasure := by
    simpa only [← walsh_xor] using integrable_walsh (2 ^ m ^^^ 2 ^ n)
  rw [integral_sub (integrable_const _) (hint_prod.const_mul _), integral_const_mul,
    integral_walsh_mul_walsh (2 ^ m) (2 ^ n),
    ite_eq_right ((Nat.pow_right_injective le_rfl).ne hmn), mul_zero, sub_zero,
    integral_const, measureReal_def, haarMeasure_univ, ENNReal.toReal_one, one_smul]

/-- For distinct `m ≠ n`, the `L¹`-distance between `rademacherHalfLp m` and `rademacherHalfLp n`
is `1 / 2`. -/
theorem integral_abs_rademacherHalfLp_sub {m n : ℕ} (hmn : m ≠ n) :
    ∫ x, |((rademacherHalfLp m - rademacherHalfLp n : Lp ℝ 2 haarMeasure) :
      DyadicGroup → ℝ) x| ∂haarMeasure = 1 / 2 := by
  have hcongr : (fun x : DyadicGroup ↦
      |((rademacherHalfLp m - rademacherHalfLp n : Lp ℝ 2 haarMeasure) :
        DyadicGroup → ℝ) x|) =ᵐ[haarMeasure]
      fun x ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * (walsh (2 ^ m) x * walsh (2 ^ n) x) := by
    filter_upwards [Lp.coeFn_sub (rademacherHalfLp m) (rademacherHalfLp n),
      rademacherHalfLp_coeFn_ae m, rademacherHalfLp_coeFn_ae n] with x hxsub hxm hxn
    rw [hxsub, Pi.sub_apply, hxm, hxn, abs_rademacherHalf_sub_eq]
  rw [integral_congr_ae hcongr, integral_half_sub_half_walsh_mul hmn]

/-- For distinct `m ≠ n`, `‖rademacherHalfLp m - rademacherHalfLp n‖ ^ 2 = 1 / 2`. -/
theorem norm_sq_rademacherHalfLp_sub {m n : ℕ} (hmn : m ≠ n) :
    ‖rademacherHalfLp m - rademacherHalfLp n‖ ^ 2 = 1 / 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : (fun x : DyadicGroup ↦
      inner ℝ ((rademacherHalfLp m - rademacherHalfLp n : Lp ℝ 2 haarMeasure) x)
        ((rademacherHalfLp m - rademacherHalfLp n : Lp ℝ 2 haarMeasure) x)) =ᵐ[haarMeasure]
      fun x ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * (walsh (2 ^ m) x * walsh (2 ^ n) x) := by
    filter_upwards [Lp.coeFn_sub (rademacherHalfLp m) (rademacherHalfLp n),
      rademacherHalfLp_coeFn_ae m, rademacherHalfLp_coeFn_ae n] with x hxsub hxm hxn
    rw [Real.inner_apply, ← sq, hxsub, Pi.sub_apply, hxm, hxn, sq_rademacherHalf_sub_eq]
  rw [integral_congr_ae hcongr, integral_half_sub_half_walsh_mul hmn]

/-- For distinct `m ≠ n`, `‖rademacherHalfLp m - rademacherHalfLp n‖ = √(1 / 2)`. -/
theorem norm_rademacherHalfLp_sub {m n : ℕ} (hmn : m ≠ n) :
    ‖rademacherHalfLp m - rademacherHalfLp n‖ = Real.sqrt (1 / 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_rademacherHalfLp_sub hmn]

/-- The Haar integral continuous linear functional `g ↦ ∫ g dμ` on
`L²(DyadicGroup, haarMeasure)`. -/
noncomputable def haarIntegralCLM : Lp ℝ 2 haarMeasure →L[ℝ] ℝ :=
  innerSL ℝ haarOneLp

lemma haarIntegralCLM_def :
    haarIntegralCLM = innerSL ℝ haarOneLp :=
  haarIntegralCLM.eq_1

/-- Evaluation of `haarIntegralCLM` as a Lebesgue integral. -/
theorem haarIntegralCLM_apply (g : Lp ℝ 2 haarMeasure) :
    haarIntegralCLM g = ∫ x, (g : DyadicGroup → ℝ) x ∂haarMeasure := by
  rw [haarIntegralCLM_def, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [haarOneLp_coeFn_ae] with x hx
  rw [hx, Real.inner_apply, one_mul]

/-- `haarIntegralCLM` has operator norm at most `1`. -/
theorem norm_haarIntegralCLM_le : ‖haarIntegralCLM‖ ≤ 1 := by
  rw [haarIntegralCLM_def, innerSL_apply_norm]
  exact norm_haarOneLp.le

/-- `haarIntegralCLM` is nonnegative on `L²_+`. -/
theorem haarIntegralCLM_nonneg {g : Lp ℝ 2 haarMeasure} (hg : 0 ≤ g) :
    0 ≤ haarIntegralCLM g := by
  rw [haarIntegralCLM_apply]
  exact integral_nonneg_of_ae ((Lp.coeFn_nonneg g).mpr hg)

/-- `OrderedDual.toOrderedDual haarIntegralCLM` lies in the positive dual cone. -/
theorem toOrderedDual_haarIntegralCLM_nonneg :
    (0 : OrderedDual (Lp ℝ 2 haarMeasure)) ≤ OrderedDual.toOrderedDual haarIntegralCLM :=
  OrderedDual.nonneg_iff.mpr fun g hg ↦ by simpa using haarIntegralCLM_nonneg hg

/-- `haarIntegralCLM haarOneLp = 1`. -/
theorem haarIntegralCLM_haarOneLp :
    haarIntegralCLM haarOneLp = 1 := by
  rw [haarIntegralCLM_apply, integral_congr_ae haarOneLp_coeFn_ae, integral_const,
    measureReal_def, haarMeasure_univ, ENNReal.toReal_one, one_smul]

/-- `haarIntegralCLM (rademacherHalfLp k) = 1 / 2`. -/
theorem haarIntegralCLM_rademacherHalfLp (k : ℕ) :
    haarIntegralCLM (rademacherHalfLp k) = 1 / 2 := by
  rw [haarIntegralCLM_apply, integral_rademacherHalfLp]

/-- `haarIntegralCLM |rademacherHalfLp m - rademacherHalfLp n| = 1 / 2` for `m ≠ n`. -/
theorem haarIntegralCLM_abs_rademacherHalfLp_sub {m n : ℕ} (hmn : m ≠ n) :
    haarIntegralCLM |rademacherHalfLp m - rademacherHalfLp n| = 1 / 2 := by
  rw [haarIntegralCLM_apply,
    integral_congr_ae (Lp.coeFn_abs (rademacherHalfLp m - rademacherHalfLp n))]
  exact integral_abs_rademacherHalfLp_sub hmn

end RademacherL2Setup

/-! ### Part 3: Refutation of `Proposition \ref{|sigma|-totally bounded}` -/

section RefuteSigmaTotallyBounded

/-- Dominating rank-one operator `T(t) = t • 1` from `ℝ` into `L²(DyadicGroup, haarMeasure)`. -/
noncomputable def domCounterexampleDomOp : ℝ →L[ℝ] Lp ℝ 2 haarMeasure :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight haarOneLp

lemma domCounterexampleDomOp_def :
    domCounterexampleDomOp = (ContinuousLinearMap.id ℝ ℝ).smulRight haarOneLp :=
  domCounterexampleDomOp.eq_1

/-- Evaluation formula for `domCounterexampleDomOp`. -/
@[simp]
theorem domCounterexampleDomOp_apply (t : ℝ) :
    domCounterexampleDomOp t = t • haarOneLp := by
  rw [domCounterexampleDomOp_def]
  rfl

/-- Dominated family `S_k(t) = t • v_k` from `ℝ` into `L²(DyadicGroup, haarMeasure)`. -/
noncomputable def domCounterexampleFamilyOp (k : ℕ) : ℝ →L[ℝ] Lp ℝ 2 haarMeasure :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (rademacherHalfLp k)

lemma domCounterexampleFamilyOp_def (k : ℕ) :
    domCounterexampleFamilyOp k = (ContinuousLinearMap.id ℝ ℝ).smulRight (rademacherHalfLp k) :=
  domCounterexampleFamilyOp.eq_1 k

/-- Evaluation formula for `domCounterexampleFamilyOp`. -/
@[simp]
theorem domCounterexampleFamilyOp_apply (k : ℕ) (t : ℝ) :
    domCounterexampleFamilyOp k t = t • rademacherHalfLp k := by
  rw [domCounterexampleFamilyOp_def]
  rfl

/-- `domCounterexampleDomOp` is a positive operator. -/
theorem isPositiveLinearMap_domCounterexampleDomOp :
    IsPositiveLinearMap domCounterexampleDomOp :=
  (isPositiveLinearMap_iff domCounterexampleDomOp).mpr fun t ht ↦ by
    rw [domCounterexampleDomOp_apply]
    exact smul_nonneg ht haarOneLp_nonneg

/-- Each `domCounterexampleFamilyOp k` is a positive operator. -/
theorem isPositiveLinearMap_domCounterexampleFamilyOp (k : ℕ) :
    IsPositiveLinearMap (domCounterexampleFamilyOp k) :=
  (isPositiveLinearMap_iff (domCounterexampleFamilyOp k)).mpr fun t ht ↦ by
    rw [domCounterexampleFamilyOp_apply]
    exact smul_nonneg ht (rademacherHalfLp_nonneg k)

/-- Each `domCounterexampleFamilyOp k` is pointwise dominated by `domCounterexampleDomOp`. -/
theorem isOpLe_domCounterexampleFamilyOp (k : ℕ) :
    IsOpLe (domCounterexampleFamilyOp k) domCounterexampleDomOp :=
  isOpLe_iff.mpr fun t ht ↦ by
    rw [domCounterexampleFamilyOp_apply, domCounterexampleDomOp_apply]
    exact smul_le_smul_of_nonneg_left (rademacherHalfLp_le_haarOneLp k) ht

/-- `Set.range domCounterexampleFamilyOp` is dominated by `{domCounterexampleDomOp}`. -/
theorem isDominatedBy_domCounterexample :
    IsDominatedBy (Set.range domCounterexampleFamilyOp) {domCounterexampleDomOp} := by
  rw [isDominatedBy_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact isPositiveLinearMap_domCounterexampleFamilyOp k
  · rintro _ rfl
    exact isPositiveLinearMap_domCounterexampleDomOp
  · rintro _ ⟨k, rfl⟩
    exact ⟨domCounterexampleDomOp, rfl, isOpLe_domCounterexampleFamilyOp k⟩

/-- `domCounterexampleDomOp` is a compact operator. -/
theorem isCompactOperator_domCounterexampleDomOp :
    IsCompactOperator domCounterexampleDomOp := by
  rw [domCounterexampleDomOp_def]
  exact isCompactOperator_smulRight _ _

/-- For every `x ≥ 0`, `domCounterexampleDomOp '' [0, x]` is `|σ|`-totally bounded. -/
theorem isAbsWeakTotallyBounded_domCounterexampleDomOp_Icc (x : ℝ) (_hx : 0 ≤ x) :
    IsAbsWeakTotallyBounded
      ((domCounterexampleDomOp : ℝ → Lp ℝ 2 haarMeasure) '' Set.Icc 0 x) := by
  refine isAbsWeakTotallyBounded_of_totallyBounded ?_
  exact (isCompact_Icc.image domCounterexampleDomOp.continuous).totallyBounded

/-- The union `⋃ S ∈ range domCounterexampleFamilyOp, S '' [0, 1]` fails `|σ|`-total boundedness.
-/
theorem not_isAbsWeakTotallyBounded_domCounterexample_Icc_one :
    ¬ IsAbsWeakTotallyBounded
      (⋃ S ∈ Set.range domCounterexampleFamilyOp,
        (S : ℝ → Lp ℝ 2 haarMeasure) '' Set.Icc 0 1) := by
  intro htot
  rw [isAbsWeakTotallyBounded_iff] at htot
  obtain ⟨t, ht⟩ := htot (OrderedDual.toOrderedDual haarIntegralCLM)
    toOrderedDual_haarIntegralCLM_nonneg (1 / 4) (by norm_num)
  have hv_mem (k : ℕ) : rademacherHalfLp k ∈
      ⋃ S ∈ Set.range domCounterexampleFamilyOp, (S : ℝ → Lp ℝ 2 haarMeasure) '' Set.Icc 0 1 :=
    mem_biUnion (mem_range_self k)
      ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [domCounterexampleFamilyOp_apply, one_smul]⟩
  choose z hzt hzlt using fun k : ℕ ↦ ht (rademacherHalfLp k) (hv_mem k)
  obtain ⟨m, n, hne, hzeq⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun k : ℕ ↦ (⟨z k, hzt k⟩ : t)
  have hzmn : z m = z n := congrArg Subtype.val hzeq
  have htri : |rademacherHalfLp m - rademacherHalfLp n| ≤
      |rademacherHalfLp m - z m| + |rademacherHalfLp n - z n| := by
    have hsub : rademacherHalfLp m - rademacherHalfLp n =
        (rademacherHalfLp m - z m) - (rademacherHalfLp n - z n) := by
      rw [hzmn]
      abel
    rw [hsub, sub_eq_add_neg]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have hmono : haarIntegralCLM |rademacherHalfLp m - rademacherHalfLp n| ≤
      haarIntegralCLM |rademacherHalfLp m - z m| +
        haarIntegralCLM |rademacherHalfLp n - z n| := by
    have h0 : (0 : Lp ℝ 2 haarMeasure) ≤
        (|rademacherHalfLp m - z m| + |rademacherHalfLp n - z n|) -
          |rademacherHalfLp m - rademacherHalfLp n| :=
      sub_nonneg.mpr htri
    have hpos := haarIntegralCLM_nonneg h0
    rw [map_sub, map_add] at hpos
    linarith
  have hlt1 : haarIntegralCLM |rademacherHalfLp m - z m| < 1 / 4 := by
    simpa only [OrderedDual.ofOrderedDual_toOrderedDual] using hzlt m
  have hlt2 : haarIntegralCLM |rademacherHalfLp n - z n| < 1 / 4 := by
    simpa only [OrderedDual.ofOrderedDual_toOrderedDual] using hzlt n
  rw [haarIntegralCLM_abs_rademacherHalfLp_sub hne] at hmono
  linarith

/-- **Refutation of the `|σ|(F, F')`-total boundedness domination proposition**:
domination of `𝒮 ⊆ L_+(E, F)` by a single positive operator `T : E →L[ℝ] F` such that `T[0, x]`
is `|σ|(F, F')`-totally bounded for every `x ≥ 0` does not imply that `⋃ S ∈ 𝒮, S[0, x]` is
`|σ|(F, F')`-totally bounded, witnessed by `E = ℝ`, `F = L²(DyadicGroup, haarMeasure)`. -/
theorem not_forall_isAbsWeakTotallyBounded_of_dominated_singleton :
    ¬ (∀ (E F : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
      (𝒮 : Set (E →L[ℝ] F)) (T : E →L[ℝ] F),
      IsDominatedBy 𝒮 {T} →
      (∀ x : E, 0 ≤ x → IsAbsWeakTotallyBounded ((T : E → F) '' Set.Icc 0 x)) →
      ∀ x : E, 0 ≤ x →
        IsAbsWeakTotallyBounded (⋃ S ∈ 𝒮, (S : E → F) '' Set.Icc 0 x)) := by
  intro h
  exact not_isAbsWeakTotallyBounded_domCounterexample_Icc_one
    (h ℝ (Lp ℝ 2 haarMeasure) (Set.range domCounterexampleFamilyOp) domCounterexampleDomOp
      isDominatedBy_domCounterexample isAbsWeakTotallyBounded_domCounterexampleDomOp_Icc 1
      zero_le_one)

end RefuteSigmaTotallyBounded

/-! ### Part 4: Refutation of `Theorem \ref{DF-Domi}` -/

section RefuteDoddsFremlinDomi

/-- The ordered dual `OrderedDual ℝ` (isometrically isomorphic to `ℝ`) has order-continuous norm.
-/
theorem hasOrderContinuousNorm_orderedDual_real :
    HasOrderContinuousNorm (OrderedDual ℝ) := by
  refine hasOrderContinuousNorm_of_forall_monotone_bddAbove fun φ hφ_mono _ hφ_bdd ↦ ?_
  let a : ℕ → ℝ := fun n ↦ OrderedDual.ofOrderedDual (φ n) 1
  have ha_mono : Monotone a := fun m n hmn ↦ hφ_mono hmn 1 zero_le_one
  have ha_bdd : BddAbove (Set.range a) := by
    obtain ⟨b, hb⟩ := hφ_bdd
    exact ⟨OrderedDual.ofOrderedDual b 1, by
      rintro _ ⟨n, rfl⟩
      exact hb ⟨n, rfl⟩ 1 zero_le_one⟩
  let c : ℝ := ⨆ n : ℕ, a n
  have ha_lim : Tendsto a atTop (𝓝 c) := tendsto_atTop_ciSup ha_mono ha_bdd
  let ψ : OrderedDual ℝ := OrderedDual.toOrderedDual (c • ContinuousLinearMap.id ℝ ℝ)
  have hnorm_eq (n : ℕ) : ‖φ n - ψ‖ = |a n - c| := by
    rw [← OrderedDual.norm_ofOrderedDual]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_) ?_
    · have hval : OrderedDual.ofOrderedDual (φ n - ψ) x = x * (a n - c) := by
        rw [map_sub, sub_apply, OrderedDual.ofOrderedDual_toOrderedDual,
          smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        have hlin : OrderedDual.ofOrderedDual (φ n) x = x * a n := by
          simpa [smul_eq_mul] using (OrderedDual.ofOrderedDual (φ n)).map_smul x (1 : ℝ)
        rw [hlin]
        ring
      rw [hval, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    · have hle := (OrderedDual.ofOrderedDual (φ n - ψ)).le_opNorm 1
      have hval : OrderedDual.ofOrderedDual (φ n - ψ) 1 = a n - c := by
        rw [map_sub, sub_apply, OrderedDual.ofOrderedDual_toOrderedDual,
          smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      rw [hval, Real.norm_eq_abs, norm_one, mul_one] at hle
      exact hle
  refine ⟨ψ, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp ha_lim) ε hε] with n hn
  rwa [dist_eq_norm, hnorm_eq n, ← Real.dist_eq]

/-- `Set.range domCounterexampleFamilyOp` is not collectively compact. -/
theorem not_isCollectivelyCompact_domCounterexample :
    ¬ ContinuousLinearMap.IsCollectivelyCompact (Set.range domCounterexampleFamilyOp) := by
  rw [isCollectivelyCompact_iff_pooledUnitBallImage]
  have hsub : Set.range rademacherHalfLp ⊆
      pooledUnitBallImage (Set.range domCounterexampleFamilyOp) := by
    rintro _ ⟨k, rfl⟩
    refine mem_pooledUnitBallImage_iff.mpr
      ⟨domCounterexampleFamilyOp k, mem_range_self k, 1, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_one]
    · rw [domCounterexampleFamilyOp_apply, one_smul]
  have hntb : ¬ TotallyBounded (Set.range rademacherHalfLp) := by
    refine not_totallyBounded_of_const_le_dist (by positivity : (0 : ℝ) < Real.sqrt (1 / 2))
      fun m n hmn ↦ ?_
    rw [dist_eq_norm, norm_rademacherHalfLp_sub hmn]
  exact fun htb ↦ hntb (htb.subset hsub)

/-- **Refutation of collective Dodds–Fremlin domination**:
even when `OrderedDual E` and `F` both have order-continuous norms, domination of `𝒮 ⊆ L_+(E, F)`
by a single positive compact operator `T : E →L[ℝ] F` does not imply that `𝒮` is collectively
compact, witnessed by `E = ℝ`, `F = L²(DyadicGroup, haarMeasure)`. -/
theorem not_forall_isCollectivelyCompact_of_dominated_compact_orderContinuous :
    ¬ (∀ (E F : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
      [HasOrderContinuousNorm (OrderedDual E)] [HasOrderContinuousNorm F]
      (𝒮 : Set (E →L[ℝ] F)) (T : E →L[ℝ] F),
      IsDominatedBy 𝒮 {T} → IsCompactOperator T →
      ContinuousLinearMap.IsCollectivelyCompact 𝒮) := by
  intro h
  have : HasOrderContinuousNorm (OrderedDual ℝ) := hasOrderContinuousNorm_orderedDual_real
  have : HasOrderContinuousNorm (Lp ℝ 2 haarMeasure) :=
    MeasureTheory.Lp.hasOrderContinuousNorm ENNReal.ofNat_ne_top
  exact not_isCollectivelyCompact_domCounterexample
    (h ℝ (Lp ℝ 2 haarMeasure) (Set.range domCounterexampleFamilyOp) domCounterexampleDomOp
      isDominatedBy_domCounterexample isCompactOperator_domCounterexampleDomOp)

end RefuteDoddsFremlinDomi

/-! ### Part 5: Refutation of `Theorem \ref{AB-S3}` -/

section RefuteAliprantisBurkinshawCube

/-- Dominating rank-one positive compact endomorphism `T(g) = (∫ g) • 1` on
`L²(DyadicGroup, haarMeasure)`. -/
noncomputable def cubeCounterexampleDomOp : Lp ℝ 2 haarMeasure →L[ℝ] Lp ℝ 2 haarMeasure :=
  haarIntegralCLM.smulRight haarOneLp

lemma cubeCounterexampleDomOp_def :
    cubeCounterexampleDomOp = haarIntegralCLM.smulRight haarOneLp :=
  cubeCounterexampleDomOp.eq_1

/-- Evaluation formula for `cubeCounterexampleDomOp`. -/
@[simp]
theorem cubeCounterexampleDomOp_apply (g : Lp ℝ 2 haarMeasure) :
    cubeCounterexampleDomOp g = haarIntegralCLM g • haarOneLp := by
  rw [cubeCounterexampleDomOp_def]
  rfl

/-- Dominated rank-one endomorphisms `S_k(g) = (∫ g) • v_k` on `L²(DyadicGroup, haarMeasure)`. -/
noncomputable def cubeCounterexampleFamilyOp (k : ℕ) :
    Lp ℝ 2 haarMeasure →L[ℝ] Lp ℝ 2 haarMeasure :=
  haarIntegralCLM.smulRight (rademacherHalfLp k)

lemma cubeCounterexampleFamilyOp_def (k : ℕ) :
    cubeCounterexampleFamilyOp k = haarIntegralCLM.smulRight (rademacherHalfLp k) :=
  cubeCounterexampleFamilyOp.eq_1 k

/-- Evaluation formula for `cubeCounterexampleFamilyOp`. -/
@[simp]
theorem cubeCounterexampleFamilyOp_apply (k : ℕ) (g : Lp ℝ 2 haarMeasure) :
    cubeCounterexampleFamilyOp k g = haarIntegralCLM g • rademacherHalfLp k := by
  rw [cubeCounterexampleFamilyOp_def]
  rfl

/-- `cubeCounterexampleDomOp` is a positive operator. -/
theorem isPositiveLinearMap_cubeCounterexampleDomOp :
    IsPositiveLinearMap cubeCounterexampleDomOp :=
  (isPositiveLinearMap_iff cubeCounterexampleDomOp).mpr fun g hg ↦ by
    rw [cubeCounterexampleDomOp_apply]
    exact smul_nonneg (haarIntegralCLM_nonneg hg) haarOneLp_nonneg

/-- Each `cubeCounterexampleFamilyOp k` is a positive operator. -/
theorem isPositiveLinearMap_cubeCounterexampleFamilyOp (k : ℕ) :
    IsPositiveLinearMap (cubeCounterexampleFamilyOp k) :=
  (isPositiveLinearMap_iff (cubeCounterexampleFamilyOp k)).mpr fun g hg ↦ by
    rw [cubeCounterexampleFamilyOp_apply]
    exact smul_nonneg (haarIntegralCLM_nonneg hg) (rademacherHalfLp_nonneg k)

/-- Each `cubeCounterexampleFamilyOp k` is pointwise dominated by `cubeCounterexampleDomOp`. -/
theorem isOpLe_cubeCounterexampleFamilyOp (k : ℕ) :
    IsOpLe (cubeCounterexampleFamilyOp k) cubeCounterexampleDomOp :=
  isOpLe_iff.mpr fun g hg ↦ by
    rw [cubeCounterexampleFamilyOp_apply, cubeCounterexampleDomOp_apply]
    exact smul_le_smul_of_nonneg_left (rademacherHalfLp_le_haarOneLp k) (haarIntegralCLM_nonneg hg)

/-- `Set.range cubeCounterexampleFamilyOp` is dominated by `{cubeCounterexampleDomOp}`. -/
theorem isDominatedBy_cubeCounterexample :
    IsDominatedBy (Set.range cubeCounterexampleFamilyOp) {cubeCounterexampleDomOp} := by
  rw [isDominatedBy_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact isPositiveLinearMap_cubeCounterexampleFamilyOp k
  · rintro _ rfl
    exact isPositiveLinearMap_cubeCounterexampleDomOp
  · rintro _ ⟨k, rfl⟩
    exact ⟨cubeCounterexampleDomOp, rfl, isOpLe_cubeCounterexampleFamilyOp k⟩

/-- `cubeCounterexampleDomOp` is a compact operator. -/
theorem isCompactOperator_cubeCounterexampleDomOp :
    IsCompactOperator cubeCounterexampleDomOp := by
  rw [cubeCounterexampleDomOp_def]
  exact isCompactOperator_smulRight _ _

/-- On `haarOneLp`, `(cubeCounterexampleFamilyOp k)^3` equals `(1 / 4) • rademacherHalfLp k`. -/
theorem cubeCounterexampleFamilyOp_pow_three_haarOneLp (k : ℕ) :
    (cubeCounterexampleFamilyOp k ^ 3) haarOneLp = (1 / 4 : ℝ) • rademacherHalfLp k := by
  have h1 : cubeCounterexampleFamilyOp k haarOneLp = rademacherHalfLp k := by
    rw [cubeCounterexampleFamilyOp_apply, haarIntegralCLM_haarOneLp, one_smul]
  have h2 : cubeCounterexampleFamilyOp k (rademacherHalfLp k) =
      (1 / 2 : ℝ) • rademacherHalfLp k := by
    rw [cubeCounterexampleFamilyOp_apply, haarIntegralCLM_rademacherHalfLp]
  have h3 : cubeCounterexampleFamilyOp k ((1 / 2 : ℝ) • rademacherHalfLp k) =
      (1 / 4 : ℝ) • rademacherHalfLp k := by
    rw [map_smul, h2, smul_smul]
    norm_num
  rw [pow_succ, pow_succ, pow_one, mul_apply_eq_comp, mul_apply_eq_comp, h1, h2, h3]

/-- The set of cubes `{S^3 | S ∈ range cubeCounterexampleFamilyOp}` is not collectively compact.
-/
theorem not_isCollectivelyCompact_cube_cubeCounterexample :
    ¬ ContinuousLinearMap.IsCollectivelyCompact
      ((fun S : Lp ℝ 2 haarMeasure →L[ℝ] Lp ℝ 2 haarMeasure ↦ S ^ 3) ''
        Set.range cubeCounterexampleFamilyOp) := by
  rw [isCollectivelyCompact_iff_pooledUnitBallImage]
  let seq : ℕ → Lp ℝ 2 haarMeasure := fun k ↦ (1 / 4 : ℝ) • rademacherHalfLp k
  have hsub : Set.range seq ⊆
      pooledUnitBallImage
        ((fun S : Lp ℝ 2 haarMeasure →L[ℝ] Lp ℝ 2 haarMeasure ↦ S ^ 3) ''
          Set.range cubeCounterexampleFamilyOp) := by
    rintro _ ⟨k, rfl⟩
    refine mem_pooledUnitBallImage_iff.mpr
      ⟨(cubeCounterexampleFamilyOp k) ^ 3,
        ⟨cubeCounterexampleFamilyOp k, mem_range_self k, rfl⟩,
        haarOneLp, ?_, cubeCounterexampleFamilyOp_pow_three_haarOneLp k⟩
    rw [mem_closedBall_zero_iff, norm_haarOneLp]
  have hntb : ¬ TotallyBounded (Set.range seq) := by
    refine not_totallyBounded_of_const_le_dist
      (by positivity : (0 : ℝ) < (1 / 4 : ℝ) * Real.sqrt (1 / 2)) fun m n hmn ↦ ?_
    dsimp [seq]
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_rademacherHalfLp_sub hmn]
  exact fun htb ↦ hntb (htb.subset hsub)

/-- **Refutation of collective Aliprantis–Burkinshaw cube domination**:
domination of `𝒮 ⊆ L_+(E)` by a single positive compact endomorphism `T : E →L[ℝ] E` does not
imply that `{S ^ 3 | S ∈ 𝒮}` is collectively compact, witnessed by
`E = L²(DyadicGroup, haarMeasure)`. -/
theorem not_forall_isCollectivelyCompact_cube_of_dominated_compact :
    ¬ (∀ (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
      (𝒮 : Set (E →L[ℝ] E)) (T : E →L[ℝ] E),
      IsDominatedBy 𝒮 {T} → IsCompactOperator T →
      ContinuousLinearMap.IsCollectivelyCompact ((fun S : E →L[ℝ] E ↦ S ^ 3) '' 𝒮)) := by
  intro h
  exact not_isCollectivelyCompact_cube_cubeCounterexample
    (h (Lp ℝ 2 haarMeasure) (Set.range cubeCounterexampleFamilyOp) cubeCounterexampleDomOp
      isDominatedBy_cubeCounterexample isCompactOperator_cubeCounterexampleDomOp)

end RefuteAliprantisBurkinshawCube

/-! ### Part 6: Non-Vacuity Witness for Domination Refutations on `ℝ` and `L²(haarMeasure)` -/

section DominationNonVacuity

private lemma memLp_walsh (n : ℕ) : MemLp (walsh n) 2 haarMeasure := by
  refine MemLp.of_bound (stronglyMeasurable_walsh n).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs]

/-- Joint non-vacuity witness showing `ℝ` and `MeasureTheory.Lp ℝ 2 haarMeasure` satisfy all
standing Banach-lattice, completeness, and order-continuity hypotheses as well as the domination,
compactness, and `|σ|`-total-boundedness assumptions of the domination counterexamples. -/
theorem nonvacuous_real_and_l2_haar_standing_hypotheses :
    CompleteSpace ℝ ∧ IsOrderedAddMonoid ℝ ∧ PosSMulMono ℝ ℝ ∧ HasSolidNorm ℝ ∧
      HasOrderContinuousNorm (OrderedDual ℝ) ∧
      CompleteSpace (Lp ℝ 2 haarMeasure) ∧
      IsOrderedAddMonoid (Lp ℝ 2 haarMeasure) ∧
      PosSMulMono ℝ (Lp ℝ 2 haarMeasure) ∧
      HasSolidNorm (Lp ℝ 2 haarMeasure) ∧
      HasOrderContinuousNorm (Lp ℝ 2 haarMeasure) ∧
      ¬ Module.Finite ℝ (Lp ℝ 2 haarMeasure) ∧
      IsDominatedBy (Set.range domCounterexampleFamilyOp) {domCounterexampleDomOp} ∧
      IsCompactOperator domCounterexampleDomOp ∧
      (∀ x : ℝ, 0 ≤ x →
        IsAbsWeakTotallyBounded
          ((domCounterexampleDomOp : ℝ → Lp ℝ 2 haarMeasure) '' Set.Icc 0 x)) ∧
      IsDominatedBy (Set.range cubeCounterexampleFamilyOp) {cubeCounterexampleDomOp} ∧
      IsCompactOperator cubeCounterexampleDomOp := by
  have hOC_real : HasOrderContinuousNorm (OrderedDual ℝ) :=
    hasOrderContinuousNorm_orderedDual_real
  have hOC_L2 : HasOrderContinuousNorm (Lp ℝ 2 haarMeasure) :=
    MeasureTheory.Lp.hasOrderContinuousNorm ENNReal.ofNat_ne_top
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, hOC_real,
    inferInstance, inferInstance, inferInstance, inferInstance, hOC_L2, ?_,
    isDominatedBy_domCounterexample, isCompactOperator_domCounterexampleDomOp,
    isAbsWeakTotallyBounded_domCounterexampleDomOp_Icc,
    isDominatedBy_cubeCounterexample, isCompactOperator_cubeCounterexampleDomOp⟩
  intro hfin
  let w : ℕ → Lp ℝ 2 haarMeasure := fun n ↦ (memLp_walsh n).toLp (walsh n)
  have hw_ortho : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro m n
    rw [L2.inner_def]
    have hcongr :
        (fun x : DyadicGroup ↦ inner ℝ ((w m : DyadicGroup → ℝ) x) ((w n : DyadicGroup → ℝ) x))
          =ᵐ[haarMeasure] fun x ↦ walsh m x * walsh n x := by
      filter_upwards [(memLp_walsh m).coeFn_toLp, (memLp_walsh n).coeFn_toLp] with x hm hn
      rw [hm, hn, Real.inner_apply]
    exact (integral_congr_ae hcongr).trans (integral_walsh_mul_walsh m n)
  let N : ℕ := Module.finrank ℝ (Lp ℝ 2 haarMeasure) + 1
  have hle : N ≤ Module.finrank ℝ (Lp ℝ 2 haarMeasure) := by
    simpa [N] using
      (hw_ortho.linearIndependent.comp (Fin.val : Fin N → ℕ)
        Fin.val_injective).fintype_card_le_finrank
  omega

end DominationNonVacuity

end Papers.arxiv_2407_10455

end
