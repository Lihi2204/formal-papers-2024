module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2411_09430.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Köthe Dual Spaces and Fatou Properties

Construction of the Köthe dual `E^×` (`KotheDual Γ E`) of a Banach sequence space `E` over an
index set `Γ`, together with the Hölder--Rogers inequality, completeness and Banach sequence space
structure on `E^×`, and the equivalence between pointwise sequential closedness of the unit ball,
the Fatou property, and weak Fatou plus sequential monotone completeness.

## Main declarations

- `Papers.«arxiv-2411.09430».KotheDual`, `KotheDual.bddAbove_normSet`, `KotheDual.norm_def`,
  `tsum_abs_mul_le_norm_kotheDual`, `KotheDual.instCompleteSpace`,
  `KotheDual.instIsBanachSequenceSpace`
- `Papers.«arxiv-2411.09430».IsUnitBallPointwiseSeqClosed`, `HasWeakFatou`,
  `IsSeqMonotoneComplete`, `HasFatouProperty`, `isUnitBallPointwiseSeqClosed_iff`,
  `isUnitBallPointwiseSeqClosed_iff_hasFatouProperty`

## Source correspondence

- `main.tex` §2.b (lines 522--538) and §3.b Remark 3.b.7
  (lines 1414--1423, 1529--1544).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_09430

open Filter Metric Set Topology

/-! ### 1. Köthe dual of a Banach sequence space -/

section KotheDualSection

/-- The *Köthe dual* `E^×` of a Banach sequence space `E` over `Γ`, consisting of all scalar
sequences `x : Γ → ℝ` such that `∑' γ, |x γ * y γ|` converges for every `y : E`. -/
@[ext] structure KotheDual (Γ E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E] where
  /-- Underlying scalar sequence `Γ → ℝ`. -/
  toFun : Γ → ℝ
  /-- Absolute summability of the coordinatewise product against every element of `E`. -/
  summable_abs_mul' : ∀ y : E, Summable (fun γ ↦ |toFun γ * y γ|)

variable {Γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]

/-- Function coercion from `KotheDual Γ E` to `Γ → ℝ`. -/
instance KotheDual.instCoeFun : CoeFun (KotheDual Γ E) (fun _ ↦ Γ → ℝ) := ⟨KotheDual.toFun⟩

@[simp] theorem KotheDual.mk_apply (f : Γ → ℝ)
    (hf : ∀ y : E, Summable (fun γ ↦ |f γ * y γ|)) (γ : Γ) :
    (⟨f, hf⟩ : KotheDual Γ E) γ = f γ := by rfl

/-- Coordinatewise absolute summability of `x * y` for `x : KotheDual Γ E` and `y : E`. -/
theorem KotheDual.summable_abs_mul (x : KotheDual Γ E) (y : E) : Summable (fun γ ↦ |x γ * y γ|) :=
  x.summable_abs_mul' y

/-- Completeness of `E` forces the unit-ball pairing sums of `x : KotheDual Γ E` to be bounded. -/
theorem KotheDual.bddAbove_normSet (x : KotheDual Γ E) :
    BddAbove { r : ℝ | ∃ y : E, ‖y‖ ≤ 1 ∧ r = ∑' γ, |x γ * y γ| } := by
  by_contra hunb; rw [not_bddAbove_iff] at hunb
  have hy_ex : ∀ n : ℕ, ∃ y : E, ‖y‖ ≤ 1 ∧ (4 : ℝ) ^ n < ∑' γ, |x γ * y γ| := fun n ↦ by
    obtain ⟨_, ⟨y, hy, rfl⟩, hr⟩ := hunb ((4 : ℝ) ^ n); exact ⟨y, hy, hr⟩
  choose y hy_norm hy_gt using hy_ex
  let w : ℕ → E := fun n ↦ ((1 / 2 : ℝ) ^ n) • seqAbs Γ E (y n)
  have hw_sum : Summable w := Summable.of_norm_bounded
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) n), norm_seqAbs]
      exact mul_le_of_le_one_right (pow_nonneg (by norm_num) n) (hy_norm n)
  let z : E := ∑' n, w n
  have hz_c : ∀ γ, HasSum (fun n ↦ w n γ) (z γ) := fun γ ↦ by
    simpa using (seqEvalCLM Γ E γ).hasSum hw_sum.hasSum
  have hw_nn : ∀ n γ, 0 ≤ w n γ := fun n γ ↦ by
    rw [coe_smul, seqAbs_apply]; exact mul_nonneg (pow_nonneg (by norm_num) n) (abs_nonneg _)
  have hbound : ∀ n : ℕ, (2 : ℝ) ^ n < ∑' γ, |x γ * z γ| := fun n ↦ by
    have hle : ∀ γ, (1 / 2 : ℝ) ^ n * |x γ * y n γ| ≤ |x γ * z γ| := fun γ ↦ by
      have h1 := (hz_c γ).tsum_eq ▸ Summable.le_tsum (hz_c γ).summable n fun j _ ↦ hw_nn j γ
      rw [abs_mul, abs_mul, abs_of_nonneg ((hw_nn n γ).trans h1)]; rw [coe_smul, seqAbs_apply] at h1
      exact (by ring : (1 / 2 : ℝ) ^ n * (|x γ| * |y n γ|) = |x γ| * ((1 / 2 : ℝ) ^ n * |y n γ|)) ▸
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    calc (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      _ < (1 / 2 : ℝ) ^ n * ∑' γ, |x γ * y n γ| :=
          mul_lt_mul_of_pos_left (hy_gt n) (pow_pos (by norm_num) n)
      _ = ∑' γ, (1 / 2 : ℝ) ^ n * |x γ * y n γ| := tsum_mul_left.symm
      _ ≤ ∑' γ, |x γ * z γ| := Summable.tsum_le_tsum hle
          ((x.summable_abs_mul (y n)).mul_left _) (x.summable_abs_mul z)
  obtain ⟨N, hN⟩ := exists_nat_gt (∑' γ, |x γ * z γ|)
  exact (hN.trans_le (mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := N)))).not_gt (hbound N)

/-- Norm on `KotheDual Γ E` given by the supremum over `closedBall (0 : E) 1`. -/
noncomputable instance KotheDual.instNorm : Norm (KotheDual Γ E) :=
  ⟨fun x ↦ sSup { r : ℝ | ∃ y : E, ‖y‖ ≤ 1 ∧ r = ∑' γ, |x γ * y γ| }⟩
theorem KotheDual.norm_def (x : KotheDual Γ E) :
    ‖x‖ = sSup { r : ℝ | ∃ y : E, ‖y‖ ≤ 1 ∧ r = ∑' γ, |x γ * y γ| } := by rfl

private lemma kotheDual_normSet_nonempty (x : KotheDual Γ E) :
    ({ r : ℝ | ∃ y : E, ‖y‖ ≤ 1 ∧ r = ∑' γ, |x γ * y γ| }).Nonempty :=
  ⟨0, 0, by simp, by simp [coe_zero (Γ := Γ) (E := E)]⟩
private lemma tsum_le_norm_kotheDual_of_le_one (x : KotheDual Γ E) {y : E} (hy : ‖y‖ ≤ 1) :
    ∑' γ, |x γ * y γ| ≤ ‖x‖ := le_csSup x.bddAbove_normSet ⟨y, hy, rfl⟩

/-- Additive commutative group structure on `KotheDual Γ E`. -/
instance KotheDual.instAddCommGroup : AddCommGroup (KotheDual Γ E) where
  zero := ⟨0, fun _ ↦ by simp⟩
  add x₁ x₂ := ⟨x₁.toFun + x₂.toFun, fun y ↦ Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun γ ↦ by dsimp; rw [add_mul]; exact abs_add_le _ _)
    ((x₁.summable_abs_mul y).add (x₂.summable_abs_mul y))⟩
  neg x := ⟨-x.toFun, fun y ↦ by simpa [neg_mul] using x.summable_abs_mul y⟩
  sub x₁ x₂ := ⟨x₁.toFun - x₂.toFun, fun y ↦ Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun γ ↦ by dsimp; rw [sub_mul]; exact abs_sub _ _)
    ((x₁.summable_abs_mul y).add (x₂.summable_abs_mul y))⟩
  nsmul n x := ⟨n • x.toFun, fun y ↦ by
    simpa [Pi.smul_apply, nsmul_eq_mul, mul_assoc, abs_mul] using
      (x.summable_abs_mul y).mul_left |(n : ℝ)|⟩
  zsmul n x := ⟨n • x.toFun, fun y ↦ by
    simpa [Pi.smul_apply, zsmul_eq_mul, mul_assoc, abs_mul] using
      (x.summable_abs_mul y).mul_left |(n : ℝ)|⟩
  add_assoc _ _ _ := KotheDual.ext (add_assoc _ _ _); zero_add _ := KotheDual.ext (zero_add _)
  add_zero _ := KotheDual.ext (add_zero _); neg_add_cancel _ := KotheDual.ext (neg_add_cancel _)
  add_comm _ _ := KotheDual.ext (add_comm _ _)
  sub_eq_add_neg _ _ := KotheDual.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := KotheDual.ext (zero_nsmul _); nsmul_succ _ _ := KotheDual.ext (succ_nsmul _ _)
  zsmul_zero' _ := KotheDual.ext (zero_zsmul _)
  zsmul_succ' _ _ := KotheDual.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := KotheDual.ext (SubNegMonoid.zsmul_neg' _ _)

/-- Real vector space structure on `KotheDual Γ E`. -/
instance KotheDual.instModule : Module ℝ (KotheDual Γ E) where
  smul c x := ⟨c • x.toFun, fun y ↦ by
    simpa [Pi.smul_apply, mul_assoc, abs_mul] using (x.summable_abs_mul y).mul_left |c|⟩
  one_smul _ := KotheDual.ext (one_smul ℝ _); mul_smul _ _ _ := KotheDual.ext (mul_smul _ _ _)
  smul_zero _ := KotheDual.ext (smul_zero _); zero_smul _ := KotheDual.ext (zero_smul ℝ _)
  smul_add _ _ _ := KotheDual.ext (smul_add _ _ _); add_smul _ _ _ := KotheDual.ext (add_smul _ _ _)

private lemma kotheDual_norm_zero : ‖(0 : KotheDual Γ E)‖ = 0 :=
  le_antisymm (csSup_le (kotheDual_normSet_nonempty 0) <| by
    rintro r ⟨_, _, rfl⟩; simp [show ∀ γ, (0 : KotheDual Γ E) γ = 0 from fun _ ↦ rfl])
    (le_csSup (0 : KotheDual Γ E).bddAbove_normSet
      ⟨0, by simp, by simp [coe_zero (Γ := Γ) (E := E)]⟩)

/-- `NormedSpace.Core` witnessing the norm axioms on `KotheDual Γ E`. -/
theorem KotheDual.normedSpaceCore : NormedSpace.Core ℝ (KotheDual Γ E) where
  norm_nonneg x := by
    simpa [coe_zero (Γ := Γ) (E := E)] using tsum_le_norm_kotheDual_of_le_one x (y := 0) (by simp)
  norm_smul c x := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp [kotheDual_norm_zero]
    · rw [KotheDual.norm_def, KotheDual.norm_def, Real.norm_eq_abs]
      have h1 : ∀ y : E, ∑' γ, |(c • x) γ * y γ| = |c| * ∑' γ, |x γ * y γ| := fun y ↦ by
        rw [← tsum_mul_left]; congr 1; ext γ; change |c * x γ * y γ| = _; rw [mul_assoc, abs_mul]
      refine le_antisymm (csSup_le (kotheDual_normSet_nonempty (c • x)) ?_) ?_
      · rintro r ⟨y, hy, rfl⟩; rw [h1]
        exact mul_le_mul_of_nonneg_left (tsum_le_norm_kotheDual_of_le_one x hy) (abs_nonneg c)
      · rw [← le_div_iff₀' (abs_pos.mpr hc)]; refine csSup_le (kotheDual_normSet_nonempty x) ?_
        rintro r ⟨y, hy, rfl⟩; rw [le_div_iff₀' (abs_pos.mpr hc), ← h1]
        exact tsum_le_norm_kotheDual_of_le_one (c • x) hy
  norm_triangle x₁ x₂ := csSup_le (kotheDual_normSet_nonempty (x₁ + x₂)) <| by
    rintro r ⟨y, hy, rfl⟩
    refine (?_ : ∑' γ, |(x₁ + x₂) γ * y γ| ≤ ∑' γ, |x₁ γ * y γ| + ∑' γ, |x₂ γ * y γ|).trans
      (add_le_add (tsum_le_norm_kotheDual_of_le_one x₁ hy) (tsum_le_norm_kotheDual_of_le_one x₂ hy))
    rw [← Summable.tsum_add (x₁.summable_abs_mul y) (x₂.summable_abs_mul y)]
    exact Summable.tsum_le_tsum
      (fun γ ↦ by change |(x₁ γ + x₂ γ) * y γ| ≤ _; rw [add_mul]; exact abs_add_le _ _)
      ((x₁ + x₂).summable_abs_mul y) ((x₁.summable_abs_mul y).add (x₂.summable_abs_mul y))
  norm_eq_zero_iff x := ⟨fun hx ↦ KotheDual.ext (funext fun γ ↦ by
    have hpos := norm_seqSingle_pos (Γ := Γ) (E := E) γ
    let e : E := ‖seqSingle Γ E γ‖⁻¹ • seqSingle Γ E γ
    have he : ‖e‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have h0 := (Summable.le_tsum (x.summable_abs_mul e) γ fun _ _ ↦ abs_nonneg _).trans
      ((tsum_le_norm_kotheDual_of_le_one x he).trans_eq hx)
    have heγ : e γ = ‖seqSingle Γ E γ‖⁻¹ := by simp [e, coe_smul]
    rw [heγ, abs_mul, abs_of_pos (inv_pos.mpr hpos)] at h0
    exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left h0 (inv_pos.mpr hpos))
      (abs_nonneg _))), fun h ↦ h ▸ kotheDual_norm_zero⟩

/-- Normed group structure on `KotheDual Γ E`. -/
noncomputable instance KotheDual.instNormedAddCommGroup : NormedAddCommGroup (KotheDual Γ E) :=
  NormedAddCommGroup.ofCore KotheDual.normedSpaceCore
/-- Normed `ℝ`-space structure on `KotheDual Γ E`. -/
noncomputable instance KotheDual.instNormedSpace : NormedSpace ℝ (KotheDual Γ E) :=
  NormedSpace.ofCore KotheDual.normedSpaceCore

/-- Hölder--Rogers inequality between a Banach sequence space `E` and `KotheDual Γ E`. -/
theorem tsum_abs_mul_le_norm_kotheDual (x : KotheDual Γ E) (y : E) :
    ∑' γ, |x γ * y γ| ≤ ‖x‖ * ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [coe_zero (Γ := Γ) (E := E)]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hle := tsum_le_norm_kotheDual_of_le_one x (y := ‖y‖⁻¹ • y) <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
    have htsum : ∑' γ, |x γ * (‖y‖⁻¹ • y) γ| = ‖y‖⁻¹ * ∑' γ, |x γ * y γ| := by
      rw [← tsum_mul_left]; congr 1; ext γ; rw [coe_smul]
      rw [show x γ * (‖y‖⁻¹ * y γ) = ‖y‖⁻¹ * (x γ * y γ) by ring, abs_mul,
        abs_of_pos (inv_pos.mpr hy_pos)]
    rwa [htsum, inv_mul_le_iff₀ hy_pos, mul_comm] at hle

/-- Completeness of the Köthe dual `KotheDual Γ E`. -/
instance KotheDual.instCompleteSpace : CompleteSpace (KotheDual Γ E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy : ∀ γ, CauchySeq (fun n ↦ u n γ) := fun γ ↦ Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    have hpos := norm_seqSingle_pos (Γ := Γ) (E := E) γ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / ‖seqSingle Γ E γ‖) (div_pos hε hpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq]
    have h1 := Summable.le_tsum ((u m - u n).summable_abs_mul (seqSingle Γ E γ)) γ
      fun _ _ ↦ abs_nonneg _
    have hdist : ‖u m - u n‖ < ε / ‖seqSingle Γ E γ‖ := by rw [← dist_eq_norm]; exact hN m hm n hn
    have h2 := (tsum_abs_mul_le_norm_kotheDual (u m - u n) (seqSingle Γ E γ)).trans_lt
      (mul_lt_mul_of_pos_right hdist hpos)
    rw [div_mul_cancel₀ _ hpos.ne'] at h2
    simpa [show (u m - u n) γ = u m γ - u n γ from rfl] using h1.trans_lt h2
  choose xlim hxlim using fun γ ↦ cauchySeq_tendsto_of_complete (hcauchy γ)
  have hfin : ∀ {ε : ℝ}, 0 < ε → ∃ N, ∀ n ≥ N, ∀ (y : E) (F : Finset Γ),
      ∑ γ ∈ F, |(xlim γ - u n γ) * y γ| ≤ ε * ‖y‖ := fun {ε} hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn y F ↦ le_of_tendsto
      (tendsto_sum_finset F fun γ _ ↦ (((hxlim γ).sub_const (u n γ)).mul_const (y γ)).abs)
      (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)⟩
    have hmn : ‖u m - u n‖ ≤ ε := by rw [← dist_eq_norm]; exact (hN m hm n hn).le
    exact (((u m - u n).summable_abs_mul y).sum_le_tsum F fun _ _ ↦ abs_nonneg _).trans
      ((tsum_abs_mul_le_norm_kotheDual (u m - u n) y).trans
        (mul_le_mul_of_nonneg_right hmn (norm_nonneg y)))
  obtain ⟨N₁, hN₁⟩ := hfin one_pos
  let x : KotheDual Γ E := ⟨xlim, fun y ↦ Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun γ ↦ (by ring : xlim γ * y γ = (xlim γ - u N₁ γ) * y γ + u N₁ γ * y γ) ▸ abs_add_le _ _)
    ((summable_of_sum_le (fun _ ↦ abs_nonneg _) (hN₁ N₁ le_rfl y)).add
      ((u N₁).summable_abs_mul y))⟩
  refine ⟨x, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hfin (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_comm, dist_eq_norm]
  refine (csSup_le (kotheDual_normSet_nonempty (x - u n)) ?_).trans_lt (half_lt_self hε)
  rintro r ⟨y, hy, rfl⟩
  exact (((x - u n).summable_abs_mul y).tsum_le_of_sum_le (hN n hn y)).trans
    (mul_le_of_le_one_right (half_pos hε).le hy)

/-- The Köthe dual `KotheDual Γ E` of any Banach sequence space is a Banach sequence space. -/
instance KotheDual.instIsBanachSequenceSpace : IsBanachSequenceSpace Γ (KotheDual Γ E) where
  ext _ _ h := KotheDual.ext (funext h); coe_add _ _ _ := rfl; coe_smul _ _ _ := rfl
  mem_finsetIndicator F := ⟨⟨(F : Set Γ).indicator 1, fun _ ↦ summable_of_ne_finset_zero (s := F)
    fun γ hγ ↦ by rw [Set.indicator_of_notMem (by simpa using hγ), zero_mul, abs_zero]⟩,
    fun _ ↦ rfl⟩
  solid x z hz := by
    let z' : KotheDual Γ E := ⟨z, fun y ↦ Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun γ ↦ by rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (hz γ) (abs_nonneg _))
      (x.summable_abs_mul y)⟩
    refine ⟨z', fun _ ↦ rfl, csSup_le (kotheDual_normSet_nonempty z') ?_⟩
    rintro r ⟨y, hy, rfl⟩
    exact (Summable.tsum_le_tsum
      (fun γ ↦ by rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (hz γ) (abs_nonneg _))
      (z'.summable_abs_mul y) (x.summable_abs_mul y)).trans
      (tsum_le_norm_kotheDual_of_le_one x hy)

end KotheDualSection

/-! ### 2. Fatou properties and pointwise sequential closedness of the unit ball -/

section FatouProperties

/-- Pointwise sequential closedness of `closedBall (0 : E) 1`. -/
def IsUnitBallPointwiseSeqClosed (Γ E : Type*) [NormedAddCommGroup E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] : Prop :=
  ∀ (u : ℕ → E) (x : Γ → ℝ), (∀ n, ‖u n‖ ≤ 1) →
    (∀ γ, Tendsto (fun n ↦ u n γ) atTop (𝓝 (x γ))) → ∃ z : E, (∀ γ, z γ = x γ) ∧ ‖z‖ ≤ 1
@[simp, grind =] theorem isUnitBallPointwiseSeqClosed_iff_def {Γ E : Type*} [NormedAddCommGroup E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] :
    IsUnitBallPointwiseSeqClosed Γ E ↔ ∀ (u : ℕ → E) (x : Γ → ℝ), (∀ n, ‖u n‖ ≤ 1) →
      (∀ γ, Tendsto (fun n ↦ u n γ) atTop (𝓝 (x γ))) → ∃ z : E, (∀ γ, z γ = x γ) ∧ ‖z‖ ≤ 1 := by rfl

/-- Weak Fatou property: pointwise sequential lower semi-continuity of `‖·‖` on `E` (in `EReal`). -/
def HasWeakFatou (Γ E : Type*) [NormedAddCommGroup E] [CoeFun E (fun _ ↦ Γ → ℝ)] : Prop :=
  ∀ (u : ℕ → E) (x : E), (∀ γ, Tendsto (fun n ↦ u n γ) atTop (𝓝 (x γ))) →
    (‖x‖ : EReal) ≤ Filter.liminf (fun n ↦ (‖u n‖ : EReal)) atTop
@[simp, grind =] theorem hasWeakFatou_iff {Γ E : Type*} [NormedAddCommGroup E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] :
    HasWeakFatou Γ E ↔ ∀ (u : ℕ → E) (x : E), (∀ γ, Tendsto (fun n ↦ u n γ) atTop (𝓝 (x γ))) →
      (‖x‖ : EReal) ≤ Filter.liminf (fun n ↦ (‖u n‖ : EReal)) atTop := by rfl

/-- Sequential monotone completeness of `E` on `closedBall (0 : E) 1`. -/
def IsSeqMonotoneComplete (Γ E : Type*) [NormedAddCommGroup E] [CoeFun E (fun _ ↦ Γ → ℝ)] : Prop :=
  ∀ u : ℕ → E, (∀ n, IsSeqNonneg Γ (u n)) → (∀ m n, m ≤ n → SeqLe Γ (u m) (u n)) →
     (∀ n, ‖u n‖ ≤ 1) → ∃ x : E, ∀ γ, Tendsto (fun n ↦ u n γ) atTop (𝓝 (x γ))
@[simp, grind =] theorem isSeqMonotoneComplete_iff {Γ E : Type*} [NormedAddCommGroup E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] :
    IsSeqMonotoneComplete Γ E ↔ ∀ u : ℕ → E, (∀ n, IsSeqNonneg Γ (u n)) →
      (∀ m n, m ≤ n → SeqLe Γ (u m) (u n)) → (∀ n, ‖u n‖ ≤ 1) →
        ∃ x : E, ∀ γ, Tendsto (fun n ↦ u n γ) atTop (𝓝 (x γ)) := by rfl

/-- The Fatou property on `E`: norm-bounded increasing nonnegative sequences have pointwise limits
in `E` of norm `⨆ n, ‖u n‖`. -/
def HasFatouProperty (Γ E : Type*) [NormedAddCommGroup E] [CoeFun E (fun _ ↦ Γ → ℝ)] : Prop :=
  ∀ (u : ℕ → E) (x : Γ → ℝ), (∀ n, IsSeqNonneg Γ (u n)) →
    (∀ m n, m ≤ n → SeqLe Γ (u m) (u n)) → (∀ γ, Tendsto (fun n ↦ u n γ) atTop (𝓝 (x γ))) →
    BddAbove (Set.range fun n ↦ ‖u n‖) → ∃ z : E, (∀ γ, z γ = x γ) ∧ ‖z‖ = ⨆ n, ‖u n‖
@[simp, grind =] theorem hasFatouProperty_iff_def {Γ E : Type*} [NormedAddCommGroup E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] :
    HasFatouProperty Γ E ↔ ∀ (u : ℕ → E) (x : Γ → ℝ), (∀ n, IsSeqNonneg Γ (u n)) →
      (∀ m n, m ≤ n → SeqLe Γ (u m) (u n)) → (∀ γ, Tendsto (fun n ↦ u n γ) atTop (𝓝 (x γ))) →
      BddAbove (Set.range fun n ↦ ‖u n‖) → ∃ z : E, (∀ γ, z γ = x γ) ∧ ‖z‖ = ⨆ n, ‖u n‖ := by rfl

/-- Sublevel characterization of the weak Fatou property. -/
theorem hasWeakFatou_iff_forall_norm_le {Γ E : Type*} [NormedAddCommGroup E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] : HasWeakFatou Γ E ↔ ∀ (u : ℕ → E) (x : E) (C : ℝ),
      (∀ γ, Tendsto (fun n ↦ u n γ) atTop (𝓝 (x γ))) → (∀ n, ‖u n‖ ≤ C) → ‖x‖ ≤ C := by
  refine ⟨fun hWF u x C hpt hle ↦ EReal.coe_le_coe_iff.mp <| (hWF u x hpt).trans <|
    Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦
      EReal.coe_le_coe_iff.mpr (hle n)), fun hsub u x hpt ↦ ?_⟩
  by_contra! hlt; obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  induction b with
  | bot => exact not_lt_bot hb1
  | top => exact not_top_lt hb2
  | coe c =>
    have hfreq : ∃ᶠ n in atTop, ‖u n‖ ≤ c := by
      by_contra hnot; rw [Filter.not_frequently] at hnot
      exact hb1.not_ge <| Filter.le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩
        (hnot.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr (not_le.mp hn).le)
    obtain ⟨φ, hφ, hφ_le⟩ := Filter.extraction_of_frequently_atTop hfreq
    exact (EReal.coe_lt_coe_iff.mp hb2).not_ge
      (hsub (u ∘ φ) x c (fun γ ↦ (hpt γ).comp hφ.tendsto_atTop) hφ_le)

variable {Γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]

private lemma hasFatouProperty_of_weakFatou_and_monotoneComplete
    (hWF : HasWeakFatou Γ E) (hMC : IsSeqMonotoneComplete Γ E) : HasFatouProperty Γ E := by
  intro u x hnn hmono hpt hbdd
  let M : ℝ := ⨆ n, ‖u n‖
  have hM_ge : ∀ n, ‖u n‖ ≤ M := le_ciSup hbdd
  rcases eq_or_lt_of_le ((norm_nonneg (u 0)).trans (hM_ge 0)) with hM0 | hM_pos
  · have hu0 : ∀ n, u n = 0 := fun n ↦ norm_le_zero_iff.mp ((hM_ge n).trans hM0.symm.le)
    exact ⟨0, fun γ ↦ (coe_zero (Γ := Γ) (E := E) γ).trans
      (tendsto_nhds_unique (hpt γ) (by simp [hu0, coe_zero (Γ := Γ) (E := E)])).symm,
      by rw [norm_zero]; exact hM0⟩
  · obtain ⟨w, hw⟩ := hMC (fun n ↦ M⁻¹ • u n)
      (fun n ↦ isSeqNonneg_iff.mpr fun γ ↦ by
        rw [coe_smul]
        exact mul_nonneg (inv_nonneg.mpr hM_pos.le) (isSeqNonneg_iff.mp (hnn n) γ))
      (fun m n hmn ↦ seqLe_iff.mpr fun γ ↦ by
        rw [coe_smul, coe_smul]
        exact mul_le_mul_of_nonneg_left (seqLe_iff.mp (hmono m n hmn) γ)
          (inv_nonneg.mpr hM_pos.le))
      (fun n ↦ by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
        exact inv_mul_le_one_of_le₀ (hM_ge n) hM_pos.le)
    let z : E := M • w
    have hzx : ∀ γ, z γ = x γ := fun γ ↦ by
      have h1 := (hw γ).const_mul M; rw [← coe_smul M w γ] at h1
      exact tendsto_nhds_unique (h1.congr fun n ↦ by
        rw [coe_smul, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]) (hpt γ)
    refine ⟨z, hzx, le_antisymm
      (hasWeakFatou_iff_forall_norm_le.mp hWF u z M (fun γ ↦ hzx γ ▸ hpt γ) hM_ge)
      (ciSup_le fun n ↦ norm_le_of_seqNonneg_of_seqLe (hnn n) (seqLe_iff.mpr fun γ ↦ ?_))⟩
    rw [hzx γ]
    exact ge_of_tendsto (hpt γ)
      (eventually_atTop.mpr ⟨n, fun m hnm ↦ seqLe_iff.mp (hmono n m hnm) γ⟩)

private lemma isUnitBallPointwiseSeqClosed_of_hasFatouProperty (hF : HasFatouProperty Γ E) :
    IsUnitBallPointwiseSeqClosed Γ E := by
  intro u x hle hpt
  choose w hw_c hw_n using fun n : ℕ ↦
    IsBanachSequenceSpace.solid (u n) (fun γ ↦ ⨅ k : ℕ, |u (n + k) γ|) fun γ ↦ by
      rw [abs_of_nonneg (Real.iInf_nonneg fun _ ↦ abs_nonneg _)]
      exact (ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact abs_nonneg _⟩ 0).trans_eq (by simp)
  have hw_nn : ∀ n, IsSeqNonneg Γ (w n) := fun n ↦ isSeqNonneg_iff.mpr fun γ ↦
    (hw_c n γ).symm ▸ Real.iInf_nonneg fun _ ↦ abs_nonneg _
  have hw_mono : ∀ m n, m ≤ n → SeqLe Γ (w m) (w n) := fun m n hmn ↦ seqLe_iff.mpr fun γ ↦ by
    rw [hw_c m γ, hw_c n γ]; refine le_ciInf fun k ↦ ?_
    rw [show n + k = m + ((n - m) + k) by omega]
    exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact abs_nonneg _⟩ ((n - m) + k)
  have hw_pt : ∀ γ, Tendsto (fun n ↦ w n γ) atTop (𝓝 |x γ|) := fun γ ↦
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpt γ).abs (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩; rw [hw_c n γ, Real.dist_eq, abs_lt]
      have hlow : |x γ| - ε / 2 ≤ ⨅ k : ℕ, |u (n + k) γ| := le_ciInf fun k ↦ by
        have hd := hN (n + k) (by omega); rw [Real.dist_eq, abs_lt] at hd; linarith
      have h0 : (⨅ k : ℕ, |u (n + k) γ|) ≤ |u n γ| :=
        (ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact abs_nonneg _⟩ 0).trans_eq (by simp)
      have hd := hN n hn; rw [Real.dist_eq, abs_lt] at hd; constructor <;> linarith
  obtain ⟨zabs, hzabs, hznorm⟩ := hF w (fun γ ↦ |x γ|) hw_nn hw_mono hw_pt
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (hw_n n).trans (hle n)⟩
  obtain ⟨z, hz, hzn⟩ := IsBanachSequenceSpace.solid zabs x fun γ ↦ by rw [hzabs γ, abs_abs]
  exact ⟨z, hz, hzn.trans (hznorm.trans_le (ciSup_le fun n ↦ (hw_n n).trans (hle n)))⟩

/-- Equivalence between pointwise sequential closedness of `closedBall (0 : E) 1` and weak Fatou
plus sequential monotone completeness (Kantorovich--Akilov, Lemma 5, p. 99). -/
theorem isUnitBallPointwiseSeqClosed_iff :
    IsUnitBallPointwiseSeqClosed Γ E ↔ HasWeakFatou Γ E ∧ IsSeqMonotoneComplete Γ E := by
  refine ⟨fun hBall ↦ ⟨hasWeakFatou_iff_forall_norm_le.mpr fun u x C hpt hle ↦ ?_,
    fun u hnn hmono hle ↦ ?_⟩, fun ⟨hWF, hMC⟩ ↦
      isUnitBallPointwiseSeqClosed_of_hasFatouProperty
        (hasFatouProperty_of_weakFatou_and_monotoneComplete hWF hMC)⟩
  · rcases eq_or_lt_of_le ((norm_nonneg (u 0)).trans (hle 0)) with rfl | hC
    · have hu0 : ∀ n, u n = 0 := fun n ↦ norm_le_zero_iff.mp (hle n)
      have hx0 : x = 0 := IsBanachSequenceSpace.ext (Γ := Γ) x 0 fun γ ↦
        (coe_zero (Γ := Γ) (E := E) γ).symm ▸
          tendsto_nhds_unique (hpt γ) (by simp [hu0, coe_zero (Γ := Γ) (E := E)])
      simp [hx0]
    · obtain ⟨z, hz, hzn⟩ := hBall (fun n ↦ C⁻¹ • u n) (fun γ ↦ C⁻¹ * x γ)
        (fun n ↦ by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]
          exact inv_mul_le_one_of_le₀ (hle n) hC.le)
        (fun γ ↦ by simpa [coe_smul] using (hpt γ).const_mul C⁻¹)
      have hzeq : z = C⁻¹ • x :=
        IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by rw [hz γ, coe_smul]
      rwa [hzeq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hC.le), inv_mul_le_iff₀ hC,
        mul_one] at hzn
  · have hlim : ∀ γ, Tendsto (fun n ↦ u n γ) atTop (𝓝 (⨆ n, u n γ)) := fun γ ↦
      tendsto_atTop_ciSup (fun m n hmn ↦ seqLe_iff.mp (hmono m n hmn) γ) ⟨‖seqSingle Γ E γ‖⁻¹, by
        rintro _ ⟨n, rfl⟩
        have h1 := (abs_apply_mul_norm_seqSingle_le (u n) γ).trans (hle n)
        rwa [abs_of_nonneg (isSeqNonneg_iff.mp (hnn n) γ),
          ← le_div_iff₀ (norm_seqSingle_pos (Γ := Γ) (E := E) γ), one_div] at h1⟩
    obtain ⟨z, hz, _⟩ := hBall u (fun γ ↦ ⨆ n, u n γ) hle hlim
    exact ⟨z, fun γ ↦ hz γ ▸ hlim γ⟩

/-- Pointwise sequential closedness of `closedBall (0 : E) 1` is equivalent to `HasFatouProperty`
(Bennett--Sharpley, Lemma 1.5, p. 4). -/
theorem isUnitBallPointwiseSeqClosed_iff_hasFatouProperty :
    IsUnitBallPointwiseSeqClosed Γ E ↔ HasFatouProperty Γ E :=
  ⟨fun h ↦ let ⟨hWF, hMC⟩ := isUnitBallPointwiseSeqClosed_iff.mp h
    hasFatouProperty_of_weakFatou_and_monotoneComplete hWF hMC,
    isUnitBallPointwiseSeqClosed_of_hasFatouProperty⟩
end FatouProperties

end Papers.arxiv_2411_09430
