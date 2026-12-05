module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Stability via resampling: statistical problems beyond the real line",
   arXiv:2405.09511v2, https://arxiv.org/abs/2405.09511v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09511.Defs
public import Papers.arxiv_2405_09511.BanachStability
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Logic.Equiv.Finset
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Banach Counterexample on `ℓ¹(ℕ)` and Tail Stability Corollary (Appendices B.2–B.3)

This module formalizes Appendix B.2 and the tail-stability corollary of Appendix B.3 of Soloff,
Barber, and Willett (`arXiv:2405.09511`):

1. **Counterexample without finite-dimensional linear approximation
   (`prop:banach_counterexample`)**:
   On `ℓ¹(ℕ)` equipped with the total variation norm `‖x‖ = (1 / 2) * ‖x‖₁` and output set
   `Δ_∞ = {x ∈ ℓ¹(ℕ) : x_j ≥ 0, ∑' j, x_j = 1}`, there exists a deterministic algorithm
   mapping finite subsets of `ℕ` via an injection `ψ : Finset ℕ → ℕ` to canonical basis
   vectors `e_{ψ(S(𝒟))}` whose derandomized bagged estimator satisfies
   `n⁻¹ ∑_i ‖ŵ - ŵ^{\setminus i}‖² = p_{𝒬_n}²`, hence fails mean-square stability for every
   `0 ≤ β < p_{𝒬_n}`.
2. **Tail stability corollary (`cor:banach_finite_B` at `src/appendix.tex:218`)**:
   Tail stability `(ε, δ)` of derandomized bagging in a separable Banach space.

## Main declarations

* `Papers.«arxiv-2405.09511».TVSeq`
* `Papers.«arxiv-2405.09511».deltaInfTV`
* `Papers.«arxiv-2405.09511».prop_banach_counterexample`
* `Papers.«arxiv-2405.09511».cor_banach_tail`

## Source correspondence

* `src/appendix.tex`:
  * `\label{prop:banach_counterexample}` (`src/appendix.tex:174-208`):
    `TVSeq`, `deltaInfTV`, `prop_banach_counterexample`.
  * `\label{cor:banach_finite_B}` (`src/appendix.tex:218-224`): `cor_banach_tail`.
-/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_09511

/-! ### 1. Infinite-Dimensional Total-Variation Counterexample (`prop:banach_counterexample`) -/

section BanachCounterexample

/-- Sequence space `ℓ¹(ℕ)` equipped with the total variation norm `‖x‖ = (1 / 2) * ‖x.toLp‖`. -/
@[ext]
structure TVSeq where
  /-- Underlying element of `lp (fun _ : ℕ ↦ ℝ) 1`. -/
  toLp : lp (fun _ : ℕ ↦ ℝ) 1

noncomputable instance instZeroTVSeq : Zero TVSeq := ⟨⟨0⟩⟩
noncomputable instance instAddTVSeq : Add TVSeq := ⟨fun x y ↦ ⟨x.toLp + y.toLp⟩⟩
noncomputable instance instNegTVSeq : Neg TVSeq := ⟨fun x ↦ ⟨-x.toLp⟩⟩
noncomputable instance instSubTVSeq : Sub TVSeq := ⟨fun x y ↦ ⟨x.toLp - y.toLp⟩⟩
noncomputable instance instSMulTVSeq : SMul ℝ TVSeq := ⟨fun c x ↦ ⟨c • x.toLp⟩⟩

@[simp] lemma tvSeq_zero_toLp : (0 : TVSeq).toLp = 0 := rfl
@[simp] lemma tvSeq_add_toLp (x y : TVSeq) : (x + y).toLp = x.toLp + y.toLp := rfl
@[simp] lemma tvSeq_neg_toLp (x : TVSeq) : (-x).toLp = -x.toLp := rfl
@[simp] lemma tvSeq_sub_toLp (x y : TVSeq) : (x - y).toLp = x.toLp - y.toLp := rfl
@[simp] lemma tvSeq_smul_toLp (c : ℝ) (x : TVSeq) : (c • x).toLp = c • x.toLp := rfl

noncomputable instance instAddCommGroupTVSeq : AddCommGroup TVSeq where
  add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  nsmul n x := ⟨n • x.toLp⟩
  nsmul_zero _ := by ext1; exact zero_nsmul _
  nsmul_succ _ _ := by ext1; exact succ_nsmul _ _
  zsmul z x := ⟨z • x.toLp⟩
  zsmul_zero' _ := by ext1; exact zero_zsmul _
  zsmul_succ' n x := by
    ext1; change ((n : ℤ) + 1) • x.toLp = (n : ℤ) • x.toLp + x.toLp
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    ext1; change Int.negSucc n • x.toLp = -(((n + 1 : ℕ) : ℤ) • x.toLp)
    rw [Int.negSucc_eq, neg_zsmul]; norm_cast
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  add_comm _ _ := by ext1; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _

noncomputable instance instNormTVSeq : Norm TVSeq := ⟨fun x ↦ (1 / 2 : ℝ) * ‖x.toLp‖⟩

lemma tvSeq_norm_def (x : TVSeq) : ‖x‖ = (1 / 2 : ℝ) * ‖x.toLp‖ := rfl

noncomputable instance instNormedAddCommGroupTVSeq : NormedAddCommGroup TVSeq where
  dist_self x := by simp [tvSeq_norm_def]
  dist_comm x y := by
    simp only [tvSeq_norm_def, tvSeq_add_toLp, tvSeq_neg_toLp]
    congr 1
    rw [← norm_neg (-x.toLp + y.toLp)]
    congr 1; abel
  dist_triangle x y z := by
    simp only [tvSeq_norm_def, tvSeq_add_toLp, tvSeq_neg_toLp, ← mul_add]
    gcongr
    calc ‖-x.toLp + z.toLp‖ = ‖(-x.toLp + y.toLp) + (-y.toLp + z.toLp)‖ := by congr 1; abel
      _ ≤ ‖-x.toLp + y.toLp‖ + ‖-y.toLp + z.toLp‖ := norm_add_le _ _
  eq_of_dist_eq_zero {x y} h := by
    simp only [tvSeq_norm_def, tvSeq_add_toLp, tvSeq_neg_toLp] at h
    have h0 : ‖-x.toLp + y.toLp‖ = 0 := by linarith
    ext1; exact neg_add_eq_zero.mp (norm_eq_zero.mp h0)

noncomputable instance instNormedSpaceTVSeq : NormedSpace ℝ TVSeq where
  one_smul x := by ext1; simp
  mul_smul c d x := by ext1; simp [mul_smul]
  smul_zero c := by ext1; simp
  smul_add c x y := by ext1; simp [smul_add]
  add_smul c d x := by ext1; simp [add_smul]
  zero_smul x := by ext1; simp
  norm_smul_le c x := by
    simp only [tvSeq_norm_def, tvSeq_smul_toLp, norm_smul]; linarith

private lemma isUniformInducing_tvSeq : IsUniformInducing (fun x : TVSeq ↦ x.toLp) := by
  rw [Metric.isUniformInducing_iff]
  refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε / 2, half_pos hε, fun {x y} h ↦ ?_⟩,
    fun δ hδ ↦ ⟨2 * δ, by positivity, fun {x y} h ↦ ?_⟩⟩
  · rw [dist_eq_norm, tvSeq_norm_def, tvSeq_sub_toLp] at h
    rw [dist_eq_norm]; linarith
  · rw [dist_eq_norm, tvSeq_norm_def, tvSeq_sub_toLp]
    rw [dist_eq_norm] at h; linarith

noncomputable instance instCompleteSpaceTVSeq : CompleteSpace TVSeq := by
  have hrange : Set.range (fun x : TVSeq ↦ x.toLp) = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ ⟨⟨u⟩, rfl⟩
  have hclosed : IsClosed (Set.range (fun x : TVSeq ↦ x.toLp)) := hrange ▸ isClosed_univ
  exact (completeSpace_iff_isComplete_range isUniformInducing_tvSeq).mpr hclosed.isComplete

/-- Infinite-dimensional probability simplex `Δ_∞ = {x ∈ ℓ¹(ℕ) : x_j ≥ 0, ∑' j, x_j = 1}`. -/
def deltaInfTV : Set TVSeq :=
  {x : TVSeq | (∀ j : ℕ, 0 ≤ x.toLp j) ∧ ∑' j : ℕ, x.toLp j = 1}

/-- Canonical basis vector `e_j ∈ TVSeq` with `1` in coordinate `j` and `0` elsewhere. -/
noncomputable def tvSeqSingle (j : ℕ) : TVSeq :=
  ⟨lp.single 1 j (1 : ℝ)⟩

private noncomputable def ratSeqApprox : (Σ N : ℕ, Fin N → ℚ) → TVSeq :=
  fun ⟨N, q⟩ ↦ ∑ j : Fin N, (q j : ℝ) • tvSeqSingle j

private lemma ratSeqApprox_apply {N : ℕ} (q : Fin N → ℚ) (k : ℕ) :
    (ratSeqApprox ⟨N, q⟩).toLp k = if hk : k < N then (q ⟨k, hk⟩ : ℝ) else 0 := by
  have hsum : ∀ s : Finset (Fin N),
      ((∑ j ∈ s, (q j : ℝ) • tvSeqSingle j).toLp) k =
        ∑ j ∈ s, if j.val = k then (q j : ℝ) else 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, tvSeq_add_toLp, tvSeq_smul_toLp,
        lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
      simp only [tvSeqSingle, lp.single_apply, Pi.single_apply]
      split_ifs with h1 h2 h2
      · ring
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · ring
  dsimp [ratSeqApprox]
  rw [hsum Finset.univ]
  by_cases hk : k < N
  · rw [dite_eq_left hk]
    have hterm : ∀ j : Fin N,
        (if j.val = k then (q j : ℝ) else 0) = if j = ⟨k, hk⟩ then (q ⟨k, hk⟩ : ℝ) else 0 :=
      fun j ↦ by
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; simp
        · have hv : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
          simp [hjk, hv]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hv : j.val ≠ k := fun h ↦ hk (h ▸ j.isLt)
    simp [hv]

private lemma separableSpace_tvSeq : TopologicalSpace.SeparableSpace TVSeq := by
  refine ⟨⟨Set.range ratSeqApprox, Set.countable_range ratSeqApprox, Metric.dense_iff.mpr ?_⟩⟩
  intro x r hr
  have hsum : Summable (fun j : ℕ ↦ |x.toLp j|) := by
    have hs := (lp.memℓp x.toLp).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hs
  have htend := (hsum.hasSum).tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (r / 2) (half_pos hr)
  have htail : (∑' j : ℕ, |x.toLp j|) - ∑ j ∈ Finset.range N, |x.toLp j| < r / 2 := by
    have hle : ∑ j ∈ Finset.range N, |x.toLp j| ≤ ∑' j : ℕ, |x.toLp j| :=
      hsum.sum_le_tsum (Finset.range N) (fun _ _ ↦ abs_nonneg _)
    have hd := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hd
    exact hd
  have hex_q : ∀ j : Fin N, ∃ qj : ℚ, |x.toLp j - (qj : ℝ)| < r / ((N : ℝ) + 1) := by
    intro j
    have hδ : 0 < r / ((N : ℝ) + 1) := by positivity
    obtain ⟨qj, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (x.toLp j) hδ)
    refine ⟨qj, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> linarith
  choose q hq using hex_q
  refine ⟨ratSeqApprox ⟨N, q⟩, ?_, ⟨⟨N, q⟩, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, tvSeq_norm_def, tvSeq_sub_toLp,
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, Real.norm_eq_abs]
  have hdiff_sum : Summable (fun j : ℕ ↦ |(x.toLp - (ratSeqApprox ⟨N, q⟩).toLp) j|) := by
    have hs := (lp.memℓp (x.toLp - (ratSeqApprox ⟨N, q⟩).toLp)).summable
      (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hs
  have htsum_le :
      ∑' j : ℕ, |(x.toLp - (ratSeqApprox ⟨N, q⟩).toLp) j| ≤ r + r / 2 := by
    refine hdiff_sum.tsum_le_of_sum_range_le fun M ↦ ?_
    have hsub_rng : Finset.range M ⊆ Finset.range (max M N) :=
      Finset.range_mono (le_max_left M N)
    have h1 :
        ∑ j ∈ Finset.range M, |(x.toLp - (ratSeqApprox ⟨N, q⟩).toLp) j| ≤
          ∑ j ∈ Finset.range (max M N), |(x.toLp - (ratSeqApprox ⟨N, q⟩).toLp) j| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ ↦ abs_nonneg _
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_right M N)] at h1
    have hhead :
        ∑ j ∈ Finset.range N, |(x.toLp - (ratSeqApprox ⟨N, q⟩).toLp) j| ≤ r := by
      have hfin :
          ∑ j ∈ Finset.range N, |(x.toLp - (ratSeqApprox ⟨N, q⟩).toLp) j| =
            ∑ j : Fin N, |x.toLp j - (q j : ℝ)| := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [ratSeqApprox_apply, j.isLt]
      rw [hfin]
      calc ∑ j : Fin N, |x.toLp j - (q j : ℝ)|
          ≤ ∑ _ : Fin N, (r / ((N : ℝ) + 1)) := Finset.sum_le_sum fun j _ ↦ (hq j).le
        _ = (N : ℝ) * (r / ((N : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ r := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    have htail_M :
        ∑ j ∈ Finset.Ico N (max M N), |(x.toLp - (ratSeqApprox ⟨N, q⟩).toLp) j| ≤
          (∑' j : ℕ, |x.toLp j|) - ∑ j ∈ Finset.range N, |x.toLp j| := by
      have heq_ico :
          ∑ j ∈ Finset.Ico N (max M N), |(x.toLp - (ratSeqApprox ⟨N, q⟩).toLp) j| =
            ∑ j ∈ Finset.Ico N (max M N), |x.toLp j| := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hge : ¬ j < N := not_lt.mpr (Finset.mem_Ico.mp hj).1
        simp [ratSeqApprox_apply, hge]
      rw [heq_ico]
      have htot := hsum.sum_le_tsum (Finset.range (max M N)) (fun _ _ ↦ abs_nonneg _)
      rw [← Finset.sum_range_add_sum_Ico _ (le_max_right M N)] at htot
      linarith
    linarith
  simp only [lp.coeFn_sub, Pi.sub_apply, abs_sub_comm] at htsum_le ⊢
  linarith

noncomputable instance instSecondCountableTVSeq : SecondCountableTopology TVSeq := by
  have : TopologicalSpace.SeparableSpace TVSeq := separableSpace_tvSeq
  exact UniformSpace.secondCountable_of_separable TVSeq

noncomputable instance instMeasurableSpaceTVSeq : MeasurableSpace TVSeq := borel TVSeq

instance instBorelSpaceTVSeq : BorelSpace TVSeq := ⟨rfl⟩

lemma tvSeqSingle_mem_deltaInfTV (j : ℕ) : tvSeqSingle j ∈ deltaInfTV := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · dsimp [tvSeqSingle]
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  · have hfn : (fun k : ℕ ↦ (tvSeqSingle j).toLp k) = Pi.single j (1 : ℝ) := by
      ext k
      simp only [tvSeqSingle, lp.single_apply]
    rw [hfn]
    exact tsum_pi_single j (1 : ℝ)

/-- Coordinate evaluation `x ↦ x.toLp j` as a continuous linear functional on `TVSeq`. -/
noncomputable def tvSeqCoordCLM (j : ℕ) : TVSeq →L[ℝ] ℝ where
  toFun x := x.toLp j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / 2, half_pos hε, fun y hxy ↦ by
    rw [dist_eq_norm, tvSeq_norm_def, tvSeq_sub_toLp] at hxy
    rw [Real.dist_eq]
    have hle : |y.toLp j - x.toLp j| ≤ ‖y.toLp - x.toLp‖ := by
      simpa [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) (y.toLp - x.toLp) j
    linarith⟩

@[simp]
lemma tvSeqCoordCLM_apply (j : ℕ) (x : TVSeq) : tvSeqCoordCLM j x = x.toLp j := rfl

/-- Finite set of distinct values appearing in a dataset `D : Fin m → ℕ`. -/
noncomputable def datasetSupport {m : ℕ} (D : Fin m → ℕ) : Finset ℕ :=
  Finset.univ.image D

/-- Counterexample deterministic algorithm `𝒜(𝒟; ξ) = e_{ψ(S(𝒟))}` mapping a dataset `𝒟` to
the canonical basis vector indexed by `ψ(S(𝒟))`, where `ψ : Finset ℕ → ℕ` is injective. -/
noncomputable def supportBasisAlg : ∀ m : ℕ, (Fin m → ℕ) → TVSeq :=
  fun _ D ↦ tvSeqSingle (Encodable.encode (datasetSupport D))

lemma supportBasisAlg_mem_deltaInfTV (m : ℕ) (D : Fin m → ℕ) (ξ : ℝ) :
    (DeterministicAlgorithm.toRandomized supportBasisAlg).run m D ξ ∈ deltaInfTV :=
  tvSeqSingle_mem_deltaInfTV _

private lemma norm_tvSeq_ge_half_sum {x : TVSeq} (J : Finset ℕ) :
    (1 / 2 : ℝ) * ∑ j ∈ J, |x.toLp j| ≤ ‖x‖ := by
  rw [tvSeq_norm_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, Real.norm_eq_abs]
  have hsum : Summable (fun j : ℕ ↦ |x.toLp j|) := by
    have hs := (lp.memℓp x.toLp).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hs
  exact hsum.sum_le_tsum J (fun _ _ ↦ abs_nonneg _)

/-- **Proposition `prop:banach_counterexample`** (`src/appendix.tex:174-208`):
On `CB = ℓ¹(ℕ)` equipped with the total variation norm `‖x‖ = (1 / 2) * ∑_{i ≥ 0} |x_i|` and
output set `CW = Δ_∞`, there exists a deterministic algorithm `𝒜 : ⋃_{m ≥ 0} ℕ^m × [0,1] → Δ_∞`
such that for all sample sizes `n + 2 ≥ 2`, for every valid resampling pair `(𝒬_{n+2}, 𝒬_{n+1})`
satisfying Assumption `asm:cq_n`, derandomized bagging fails mean-square stability with respect
to `d_TV` for every `0 ≤ β < p_{𝒬_{n+2}}`. -/
theorem prop_banach_counterexample :
    ∃ A : ∀ m : ℕ, (Fin m → ℕ) → TVSeq,
      (∀ (m : ℕ) (D : Fin m → ℕ) (ξ : ℝ),
        (DeterministicAlgorithm.toRandomized A).run m D ξ ∈ deltaInfTV) ∧
      ∀ (Q : ∀ k : ℕ, Measure (Bag (k + 1))) (n : ℕ),
        IsValidResamplingPair (Q (n + 1)) (Q n) →
        ∀ β : ℝ,
          0 ≤ β →
          β < inclusionProb (Q (n + 1)) →
          ¬ HasMeanSquareStability
              (derandomizedBaggedAlgorithm (DeterministicAlgorithm.toRandomized A) Q)
              (n + 1) (β ^ 2) := by
  refine ⟨supportBasisAlg, supportBasisAlg_mem_deltaInfTV, fun Q n hQ β hβ0 hβ_lt hms ↦ ?_⟩
  classical
  let A : RandomizedAlgorithm ℕ TVSeq := DeterministicAlgorithm.toRandomized supportBasisAlg
  let ψ : Finset ℕ → ℕ := Encodable.encode
  have hψ_inj : Function.Injective ψ := Encodable.encode_injective
  let D : Fin (n + 2) → ℕ := fun m ↦ (m : ℕ)
  have hprob_full : IsProbabilityMeasure (Q (n + 1)) := hQ.isProb_full
  have hprob_loo : IsProbabilityMeasure (Q n) := hQ.isProb_loo
  set p : ℝ := inclusionProb (Q (n + 1))
  have hp_nonneg : 0 ≤ p := hQ.inclusionProb_nonneg
  have hp_lt_one : p < 1 := hQ.inclusionProb_lt_one
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  let wHat : TVSeq := derandomizedBaggedEstimate A (Q (n + 1)) D
  let wLoo : Fin (n + 2) → TVSeq :=
    fun i ↦ derandomizedBaggedEstimate A (Q n) (leaveOneOut D i)
  have h_bag_mean_full : ∀ r : Bag (n + 2),
      bagConditionalMean A D r = tvSeqSingle (ψ (datasetSupport (subsampleDataset D r))) := by
    intro r
    rw [bagConditionalMean_def]
    dsimp [A, supportBasisAlg, ψ]
    simp only [integral_const, probReal_univ, one_smul]
  have h_bag_mean_loo : ∀ (i : Fin (n + 2)) (r₀ : Bag (n + 1)),
      bagConditionalMean A (leaveOneOut D i) r₀ =
        tvSeqSingle (ψ (datasetSupport (subsampleDataset (leaveOneOut D i) r₀))) := by
    intro i r₀
    rw [bagConditionalMean_def]
    dsimp [A, supportBasisAlg, ψ]
    simp only [integral_const, probReal_univ, one_smul]
  have h_int_full : Integrable (bagConditionalMean A D) (Q (n + 1)) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun r ↦ ?_)
    · exact Measurable.aestronglyMeasurable fun s _ ↦ trivial
    · rw [h_bag_mean_full, tvSeq_norm_def]
      dsimp [tvSeqSingle]
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1)]
      norm_num
  have h_int_loo :
      ∀ i : Fin (n + 2), Integrable (bagConditionalMean A (leaveOneOut D i)) (Q n) := by
    intro i
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun r₀ ↦ ?_)
    · exact Measurable.aestronglyMeasurable fun s _ ↦ trivial
    · rw [h_bag_mean_loo, tvSeq_norm_def]
      dsimp [tvSeqSingle]
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1)]
      norm_num
  have h_wHat_coord : ∀ j : ℕ,
      wHat.toLp j =
        (Q (n + 1)).real {r : Bag (n + 2) | ψ (datasetSupport (subsampleDataset D r)) = j} := by
    intro j
    have hcomm := (tvSeqCoordCLM j).integral_comp_comm h_int_full
    change ∫ x : Bag (n + 1 + 1), (tvSeqCoordCLM j) (bagConditionalMean A D x) ∂Q (n + 1) =
      (tvSeqCoordCLM j) (∫ x : Bag (n + 1 + 1), bagConditionalMean A D x ∂Q (n + 1)) at hcomm
    change (tvSeqCoordCLM j) wHat = _
    rw [show wHat = ∫ r : Bag (n + 1 + 1), bagConditionalMean A D r ∂Q (n + 1) from rfl, ← hcomm]
    have hfn :
        (fun r : Bag (n + 2) ↦ tvSeqCoordCLM j (bagConditionalMean A D r)) =
          {r : Bag (n + 2) | ψ (datasetSupport (subsampleDataset D r)) = j}.indicator
            (fun _ ↦ (1 : ℝ)) := by
      ext r
      rw [h_bag_mean_full]
      simp only [tvSeqCoordCLM_apply, tvSeqSingle, lp.single_apply, Set.indicator,
        Set.mem_ofPred_eq, Pi.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    rw [hfn, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one]
  have h_wLoo_coord : ∀ (i : Fin (n + 2)) (j : ℕ),
      (wLoo i).toLp j =
        (Q n).real {r₀ : Bag (n + 1) |
          ψ (datasetSupport (subsampleDataset (leaveOneOut D i) r₀)) = j} := by
    intro i j
    have hcomm := (tvSeqCoordCLM j).integral_comp_comm (h_int_loo i)
    change ∫ x : Bag (n + 1), (tvSeqCoordCLM j) (bagConditionalMean A (leaveOneOut D i) x) ∂Q n =
      (tvSeqCoordCLM j) (∫ x : Bag (n + 1), bagConditionalMean A (leaveOneOut D i) x ∂Q n) at hcomm
    change (tvSeqCoordCLM j) (wLoo i) = _
    rw [show wLoo i = ∫ r₀ : Bag (n + 1), bagConditionalMean A (leaveOneOut D i) r₀ ∂Q n from rfl,
      ← hcomm]
    have hfn :
        (fun r₀ : Bag (n + 1) ↦ tvSeqCoordCLM j (bagConditionalMean A (leaveOneOut D i) r₀)) =
          {r₀ : Bag (n + 1) |
            ψ (datasetSupport (subsampleDataset (leaveOneOut D i) r₀)) = j}.indicator
              (fun _ ↦ (1 : ℝ)) := by
      ext r₀
      rw [h_bag_mean_loo]
      simp only [tvSeqCoordCLM_apply, tvSeqSingle, lp.single_apply, Set.indicator,
        Set.mem_ofPred_eq, Pi.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    rw [hfn, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one]
  let J : Finset ℕ :=
    Finset.univ.powerset.image fun s : Finset (Fin (n + 2)) ↦
      ψ (s.image fun m : Fin (n + 2) ↦ (m : ℕ))
  have h_mem_J : ∀ r : Bag (n + 2), ψ (datasetSupport (subsampleDataset D r)) ∈ J := by
    intro r
    rw [Finset.mem_image]
    refine ⟨Finset.univ.filter fun m : Fin (n + 2) ↦ m ∈ r, Finset.mem_powerset.mpr
      (Finset.subset_univ _), ?_⟩
    congr 1
    ext x
    simp only [datasetSupport, subsampleDataset_def, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, D]
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp hm
      exact ⟨⟨k, hk⟩, congrArg Fin.val hkr⟩
    · rintro ⟨idx, hidx⟩
      refine ⟨r.entries[idx.val]'idx.isLt, List.getElem_mem idx.isLt, hidx⟩
  have h_supp_mem_iff : ∀ (r : Bag (n + 2)) (i : Fin (n + 2)),
      (i : ℕ) ∈ datasetSupport (subsampleDataset D r) ↔ i ∈ r := by
    intro r i
    simp only [datasetSupport, subsampleDataset_def, Finset.mem_image, Finset.mem_univ, true_and, D,
      Fin.val_inj]
    constructor
    · rintro ⟨idx, rfl⟩
      exact List.getElem_mem _
    · intro hi
      obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp hi
      exact ⟨⟨k, hk⟩, hkr⟩
  have h_loo_not_mem : ∀ (i : Fin (n + 2)) (r₀ : Bag (n + 1)),
      (i : ℕ) ∉ datasetSupport (subsampleDataset (leaveOneOut D i) r₀) := by
    intro i r₀ hmem
    simp only [datasetSupport, subsampleDataset_def, leaveOneOut_def, Finset.mem_image,
      Finset.mem_univ, true_and, D, Fin.val_inj] at hmem
    obtain ⟨idx, hidx⟩ := hmem
    exact Fin.succAbove_ne i _ hidx
  have h_supp_map : ∀ (i : Fin (n + 2)) (r₀ : Bag (n + 1)),
      datasetSupport (subsampleDataset D (r₀.map (Fin.succAbove i))) =
        datasetSupport (subsampleDataset (leaveOneOut D i) r₀) := by
    intro i r₀
    ext x
    simp only [datasetSupport, subsampleDataset_def, leaveOneOut_def, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨idx, rfl⟩
      have hk : idx.val < r₀.length := by
        simpa [Bag.length_def, Bag.map_def] using idx.isLt
      refine ⟨⟨idx.val, hk⟩, ?_⟩
      simp [Bag.map_def, List.getElem_map]
    · rintro ⟨idx, rfl⟩
      have hk : idx.val < (r₀.map (Fin.succAbove i)).length := by
        simpa [Bag.length_def, Bag.map_def] using idx.isLt
      refine ⟨⟨idx.val, hk⟩, ?_⟩
      simp [Bag.map_def, List.getElem_map]
  let hasIdx (i : Fin (n + 2)) (j : ℕ) : Prop := ∃ s : Finset ℕ, ψ s = j ∧ (i : ℕ) ∈ s
  have h_norm_ge : ∀ i : Fin (n + 2), p ≤ ‖wHat - wLoo i‖ := by
    intro i
    refine le_trans ?_ (norm_tvSeq_ge_half_sum (x := wHat - wLoo i) J)
    simp_rw [tvSeq_sub_toLp, lp.coeFn_sub, Pi.sub_apply]
    have h_term : ∀ j ∈ J,
        |wHat.toLp j - (wLoo i).toLp j| =
          wHat.toLp j * (if hasIdx i j then 1 else p / (1 - p)) := by
      intro j _
      by_cases hi_in : hasIdx i j
      · rcases hi_in with ⟨s, hsψ, his⟩
        have hloo0 : (wLoo i).toLp j = 0 := by
          rw [h_wLoo_coord]
          have hemp :
              {r₀ : Bag (n + 1) |
                ψ (datasetSupport (subsampleDataset (leaveOneOut D i) r₀)) = j} = ∅ := by
            ext r₀
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hψ
            have hsupp : datasetSupport (subsampleDataset (leaveOneOut D i) r₀) = s :=
              hψ_inj (hψ.trans hsψ.symm)
            exact h_loo_not_mem i r₀ (hsupp ▸ his)
          simp [hemp]
        have hnonneg : 0 ≤ wHat.toLp j := by
          rw [h_wHat_coord]; exact measureReal_nonneg
        have h_ex : hasIdx i j := ⟨s, hsψ, his⟩
        rw [hloo0, sub_zero, abs_of_nonneg hnonneg, ite_eq_left h_ex, mul_one]
      · rw [ite_eq_right hi_in]
        have hrel : wHat.toLp j = (1 - p) * (wLoo i).toLp j := by
          rw [h_wHat_coord, h_wLoo_coord]
          let S₀ : Set (Bag (n + 1)) :=
            {r₀ : Bag (n + 1) |
              ψ (datasetSupport (subsampleDataset (leaveOneOut D i) r₀)) = j}
          have hset_eq :
              {r : Bag (n + 2) | ψ (datasetSupport (subsampleDataset D r)) = j} =
                (Bag.map (Fin.succAbove i) '' S₀) ∩ {r : Bag (n + 2) | i ∉ r} := by
            ext r
            simp only [S₀, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image]
            constructor
            · intro hψ
              have hnot_i : i ∉ r := fun hir ↦
                hi_in ⟨datasetSupport (subsampleDataset D r), hψ, (h_supp_mem_iff r i).mpr hir⟩
              have hex : ∀ x ∈ r.entries, ∃ k : Fin (n + 1), Fin.succAbove i k = x := by
                intro x hx
                exact Fin.exists_succAbove_eq fun hxi ↦ hnot_i (hxi ▸ hx)
              choose g hg using hex
              let r₀ : Bag (n + 1) := ⟨r.entries.attach.map fun q ↦ g q.1 q.2⟩
              have hr₀_map : r₀.map (Fin.succAbove i) = r := by
                ext : 1
                simp [r₀, Bag.map_def, Function.comp_def, hg]
              refine ⟨⟨r₀, ?_, hr₀_map⟩, hnot_i⟩
              rw [← h_supp_map i r₀, hr₀_map]
              exact hψ
            · rintro ⟨⟨r₀, hr₀, rfl⟩, _⟩
              rw [h_supp_map i r₀]
              exact hr₀
          rw [hset_eq, hQ.loo_compat_succAbove i S₀]
        have hwLoo_nonneg : 0 ≤ (wLoo i).toLp j := by
          rw [h_wLoo_coord]; exact measureReal_nonneg
        rw [hrel]
        have hdiff_eq :
            (1 - p) * (wLoo i).toLp j - (wLoo i).toLp j = -(p * (wLoo i).toLp j) := by ring
        rw [hdiff_eq, abs_neg, abs_of_nonneg (mul_nonneg hp_nonneg hwLoo_nonneg)]
        have h1mp_ne : 1 - p ≠ 0 := h1mp_pos.ne'
        field_simp [h1mp_ne]
    rw [Finset.sum_congr rfl h_term]
    let J_in : Finset ℕ := J.filter fun j ↦ hasIdx i j
    let J_out : Finset ℕ := J.filter fun j ↦ ¬ hasIdx i j
    have hsplit_J :
        ∑ j ∈ J, wHat.toLp j * (if hasIdx i j then 1 else p / (1 - p)) =
          ∑ j ∈ J_in, wHat.toLp j + (p / (1 - p)) * ∑ j ∈ J_out, wHat.toLp j := by
      rw [← Finset.sum_filter_add_sum_filter_not J (fun j ↦ hasIdx i j)]
      have h1 :
          ∑ j ∈ J_in, wHat.toLp j * (if hasIdx i j then (1 : ℝ) else p / (1 - p)) =
            ∑ j ∈ J_in, wHat.toLp j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hmem : hasIdx i j := (Finset.mem_filter.mp hj).2
        simp [hmem]
      have h2 :
          ∑ j ∈ J_out, wHat.toLp j * (if hasIdx i j then (1 : ℝ) else p / (1 - p)) =
            (p / (1 - p)) * ∑ j ∈ J_out, wHat.toLp j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hnmem : ¬ hasIdx i j := (Finset.mem_filter.mp hj).2
        simp [hnmem, mul_comm]
      rw [h1, h2]
    let fib : ℕ → Set (Bag (n + 2)) :=
      fun j ↦ {r : Bag (n + 2) | ψ (datasetSupport (subsampleDataset D r)) = j}
    have hfib_disj : ∀ (F : Finset ℕ), (F : Set ℕ).PairwiseDisjoint fib :=
      fun _ _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hJin_union : (⋃ j ∈ J_in, fib j) = {r : Bag (n + 2) | i ∈ r} := by
      ext r
      simp only [Set.mem_iUnion, J_in, Finset.mem_filter, fib, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, ⟨_, ⟨s, hsψ, his⟩⟩, hrψ⟩
        have hsupp : datasetSupport (subsampleDataset D r) = s :=
          hψ_inj (hrψ.trans hsψ.symm)
        exact (h_supp_mem_iff r i).mp (hsupp ▸ his)
      · intro hir
        refine ⟨ψ (datasetSupport (subsampleDataset D r)),
          ⟨h_mem_J r, ⟨_, rfl, (h_supp_mem_iff r i).mpr hir⟩⟩, rfl⟩
    have hJout_union : (⋃ j ∈ J_out, fib j) = {r : Bag (n + 2) | i ∉ r} := by
      ext r
      simp only [Set.mem_iUnion, J_out, Finset.mem_filter, fib, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, ⟨_, hnot⟩, hrψ⟩ hir
        exact hnot ⟨datasetSupport (subsampleDataset D r), hrψ, (h_supp_mem_iff r i).mpr hir⟩
      · intro hnir
        refine ⟨ψ (datasetSupport (subsampleDataset D r)), ⟨h_mem_J r, ?_⟩, rfl⟩
        rintro ⟨s, hsψ, his⟩
        have hsupp : datasetSupport (subsampleDataset D r) = s := hψ_inj hsψ.symm
        exact hnir ((h_supp_mem_iff r i).mp (hsupp ▸ his))
    have hsum_in : ∑ j ∈ J_in, wHat.toLp j = p := by
      simp_rw [h_wHat_coord]
      rw [← measureReal_biUnion_finset (hfib_disj J_in) (fun _ _ ↦ MeasurableSet.of_discrete),
        hJin_union, hQ.measureReal_mem_eq_inclusionProb i]
    have hsum_out : ∑ j ∈ J_out, wHat.toLp j = 1 - p := by
      simp_rw [h_wHat_coord]
      rw [← measureReal_biUnion_finset (hfib_disj J_out) (fun _ _ ↦ MeasurableSet.of_discrete),
        hJout_union, hQ.measureReal_notMem_eq_one_sub_inclusionProb i]
    rw [hsplit_J, hsum_in, hsum_out]
    have h1mp_ne : 1 - p ≠ 0 := h1mp_pos.ne'
    field_simp [h1mp_ne]
    linarith
  have hms_D := hms (D : Fin (n + 1 + 1) → ℕ)
  have h_avg_ge :
      p ^ 2 ≤
        ((n + 2 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 2),
            ∫ ξ,
              dist ((derandomizedBaggedAlgorithm A Q).run (n + 2) D ξ)
                ((derandomizedBaggedAlgorithm A Q).run (n + 1) (leaveOneOut D i) ξ) ^ 2 ∂
                seedMeasure := by
    have hterm_sq : ∀ i : Fin (n + 2),
        p ^ 2 ≤
          ∫ ξ,
            dist ((derandomizedBaggedAlgorithm A Q).run (n + 2) D ξ)
              ((derandomizedBaggedAlgorithm A Q).run (n + 1) (leaveOneOut D i) ξ) ^ 2 ∂
              seedMeasure := by
      intro i
      have hrun : ∀ ξ : ℝ,
          dist ((derandomizedBaggedAlgorithm A Q).run (n + 2) D ξ)
            ((derandomizedBaggedAlgorithm A Q).run (n + 1) (leaveOneOut D i) ξ) ^ 2 =
          ‖wHat - wLoo i‖ ^ 2 := fun _ ↦ by
        rw [dist_eq_norm]
        rfl
      simp_rw [hrun, integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact pow_le_pow_left₀ hp_nonneg (h_norm_ge i) 2
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hn2_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := hn2_pos.ne'
    calc p ^ 2 = ((n + 2 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin (n + 2), p ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn2_ne]
      _ ≤ ((n + 2 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (n + 2),
              ∫ ξ,
                dist ((derandomizedBaggedAlgorithm A Q).run (n + 2) D ξ)
                  ((derandomizedBaggedAlgorithm A Q).run (n + 1) (leaveOneOut D i) ξ) ^ 2 ∂
                  seedMeasure := by
          gcongr with i _
          exact hterm_sq i
  have hβ_sq_lt : β ^ 2 < p ^ 2 := by
    nlinarith [sq_nonneg (p - β)]
  change ((n + 2 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n + 2),
        ∫ ξ,
          dist ((derandomizedBaggedAlgorithm A Q).run (n + 2) D ξ)
            ((derandomizedBaggedAlgorithm A Q).run (n + 1) (leaveOneOut D i) ξ) ^ 2 ∂
            seedMeasure ≤
      β ^ 2 at hms_D
  linarith

end BanachCounterexample

/-! ### 2. Banach Tail Stability Corollary (`cor:banach_finite_B` at `src/appendix.tex:218`) -/

section BanachTailCorollary

/-- **Corollary `cor:banach_finite_B`** (`src/appendix.tex:218-224`): under the assumptions of
Theorem `thm:banach`, derandomized bagging has tail stability `(ε, δ)` with respect to `‖·‖` for
any `ε > 0` and `δ ≥ 0` satisfying `δ * ε² ≥ β_Banach²`. -/
theorem cor_banach_tail (hBarber : BarberExchangeableBernsteinBound)
    {𝒵 B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (A : RandomizedAlgorithm 𝒵 B) {W : Set B}
    (hW_ne : W.Nonempty) (hW_closed : IsClosed W) (hW_conv : Convex ℝ W)
    (hAW : ∀ (m : ℕ) (D : Fin m → 𝒵) (ξ : ℝ), A.run m D ξ ∈ W)
    {K : ℕ} (hK : 1 ≤ K) {R ρ : ℝ} (happrox : HasFiniteLinearApprox W K R ρ)
    {Q : ∀ k : ℕ, Measure (Bag (k + 1))} (n : ℕ)
    (hQ : IsValidResamplingPair (Q (n + 1)) (Q n))
    {ε δ : ℝ} (hε : 0 < ε)
    (hδε :
      let p : ℝ := inclusionProb (Q (n + 1))
      (1.6 : ℝ) *
        (R * Real.sqrt
            ((2 * (1 + etaParam (n + 2)) * Real.log (2 * K) / ((n + 2 : ℕ) : ℝ)) *
              (p / (1 - p) + 4 * etaParam (n + 2) / (1 - p) ^ 2)) +
          R * Real.sqrt ((1 / ((n + 2 : ℕ) : ℝ)) * (p / (1 - p))) +
          2 * ρ * p) ^ 2 ≤ δ * ε ^ 2) :
    HasTailStability (derandomizedBaggedAlgorithm A Q) (n + 1) ε δ :=
  (thm_banach hBarber A hW_ne hW_closed hW_conv hAW hK happrox n hQ).hasTailStability hε hδε
    fun _ _ ↦ by
      simp only [derandomizedBaggedAlgorithm_run_succ]
      exact integrable_const _

end BanachTailCorollary

end Papers.arxiv_2405_09511
