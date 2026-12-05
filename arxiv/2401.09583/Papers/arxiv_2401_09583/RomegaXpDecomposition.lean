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

public import Papers.arxiv_2401_09583.XpComplemented
public import Papers.arxiv_2401_09583.RomegaSpace

import PaperLib.Probability.Moments.Rosenthal
import PaperLib.Probability.Moments.RosenthalSymmetric
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2401_09583.BrsOrdinalComplemented

/-!
# Rosenthal `X_p` Decomposition into `R_ω^{p,0} × ℓ_2` (`2 < p < ∞`)

This module constructs the block-averaging decomposition of `X_p` (`2 < p < ∞`) used in the proof
of Proposition 4.8 (`\label{isomorphic romegap rosenthal}`, `R_omega_p.tex:713-718`) of
`arXiv:2401.09583` under standard Lean axioms, yielding `rosenthalXpEquivRomegaZeroProdL2`:
`X_p ≃L[ℝ] R_ω^{p,0} × ℓ_2`, together with the `Lp` inclusion operator `lpInclusionCLM`
preserving `R_ω^{p,0}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_09583

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace lp RosenthalXpw

/-! ### Part 1: Dyadic-block Rosenthal weight and block-averaging decomposition (`2 < p < ∞`) -/

section DyadicBlockWeight

private def blockStart (n : ℕ) : ℕ := 2 ^ (n + 1) - 2

private lemma blockStart_succ (n : ℕ) : blockStart (n + 1) = blockStart n + 2 ^ (n + 1) := by
  have h1 : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) 2
  simp only [blockStart, pow_succ]; omega

private lemma blockStart_strictMono : StrictMono blockStart :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [blockStart_succ]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos (n + 1))

private def blockIdx (j : ℕ) : ℕ := Nat.log 2 (j + 2) - 1

private lemma blockIdx_eq_iff {j n : ℕ} :
    blockIdx j = n ↔ blockStart n ≤ j ∧ j < blockStart (n + 1) := by
  have h1 : 1 ≤ Nat.log 2 (j + 2) := by
    rw [Nat.le_log_iff_pow_le one_lt_two (by omega)]; omega
  have hpow := Nat.pow_log_le_self 2 (show j + 2 ≠ 0 by omega)
  have hlt := Nat.lt_pow_succ_log_self one_lt_two (j + 2)
  constructor
  · rintro rfl; simp only [blockStart, blockIdx, Nat.sub_add_cancel h1]; omega
  · rintro ⟨hlo, hhi⟩
    have h2 : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) 2
    simp only [blockStart] at hlo hhi
    have hlog : Nat.log 2 (j + 2) = n + 1 := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
    simp only [blockIdx, hlog, Nat.add_sub_cancel]

private def blockFinset (n : ℕ) : Finset ℕ := Finset.Ico (blockStart n) (blockStart (n + 1))

private lemma mem_blockFinset {n j : ℕ} : j ∈ blockFinset n ↔ blockIdx j = n := by
  rw [blockFinset, Finset.mem_Ico, blockIdx_eq_iff]

private lemma blockFinset_card (n : ℕ) : (blockFinset n).card = 2 ^ (n + 1) := by
  rw [blockFinset, Nat.card_Ico, blockStart_succ, Nat.add_sub_cancel_left]

private lemma blockFinset_nonempty (n : ℕ) : (blockFinset n).Nonempty :=
  Finset.card_pos.mp (by rw [blockFinset_card]; exact Nat.two_pow_pos (n + 1))

private lemma blockFinset_pairwise_disjoint : Pairwise (Disjoint on blockFinset) := fun _ _ hmn ↦ by
  change Disjoint _ _; rw [Finset.disjoint_left]; intro j hm hn
  exact hmn ((mem_blockFinset.mp hm).symm.trans (mem_blockFinset.mp hn))

private lemma sum_dyadicLevel_add_pos (n : ℕ) (f : ℕ → ℝ) :
    ∑ I ∈ BRS.dyadicLevel (n + 1), f (blockStart n + I.pos) = ∑ j ∈ blockFinset n, f j := by
  refine Finset.sum_bij (fun I _ ↦ blockStart n + I.pos) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro I hI; rw [mem_blockFinset, blockIdx_eq_iff, blockStart_succ]
    have hlt := I.pos_lt; rw [BRS.mem_dyadicLevel.mp hI] at hlt
    exact ⟨Nat.le_add_right _ _, by omega⟩
  · intro I₁ hI₁ I₂ hI₂ h
    exact BRS.DyadicIdx.ext
      ((BRS.mem_dyadicLevel.mp hI₁).trans (BRS.mem_dyadicLevel.mp hI₂).symm) (by omega)
  · intro j hj; rw [mem_blockFinset, blockIdx_eq_iff, blockStart_succ] at hj
    exact ⟨⟨n + 1, j - blockStart n, Nat.sub_lt_left_of_lt_add hj.1 hj.2⟩,
      BRS.mem_dyadicLevel.mpr rfl, Nat.add_sub_cancel' hj.1⟩

private lemma sum_range_blockFinset (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.range N, ∑ j ∈ blockFinset n, f j = ∑ j ∈ Finset.range (blockStart N), f j := by
  have hbi : (Finset.range N).biUnion blockFinset = Finset.range (blockStart N) := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_range, mem_blockFinset, blockIdx_eq_iff]
    refine ⟨fun ⟨n, hn, _, hhi⟩ ↦
      hhi.trans_le (blockStart_strictMono.monotone (Nat.succ_le_of_lt hn)), fun hj ↦ ?_⟩
    refine ⟨blockIdx j, ?_, blockIdx_eq_iff.mp rfl⟩
    by_contra hge; push Not at hge
    have := blockStart_strictMono.monotone hge
    have := (blockIdx_eq_iff.mp (rfl : blockIdx j = _)).1; omega
  rw [← Finset.sum_biUnion (fun m _ n _ hmn ↦ blockFinset_pairwise_disjoint hmn), hbi]

private def dyadicBlockWeight (p : ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((blockIdx j + 1 : ℕ) : ℝ) * (p - 2) / (2 * p))

private lemma dyadicBlockWeight_pos (p : ℝ) (j : ℕ) : 0 < dyadicBlockWeight p j :=
  Real.rpow_pos_of_pos two_pos _

private lemma blockSum_dyadicBlockWeight {p : ℝ} (hp : 2 < p) (n : ℕ) :
    RosenthalXpw.blockSum p (dyadicBlockWeight p) blockFinset n = 1 := by
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'; have h2p : 2 * p ≠ 0 := by positivity
  rw [RosenthalXpw.blockSum_def]
  have hc : ∑ j ∈ blockFinset n, (dyadicBlockWeight p j) ^ (2 * p / (p - 2)) =
      ∑ _j ∈ blockFinset n, ((2 : ℝ) ^ (n + 1))⁻¹ := Finset.sum_congr rfl fun j hj ↦ by
    rw [dyadicBlockWeight, mem_blockFinset.mp hj, ← Real.rpow_mul two_pos.le,
      show (-((n + 1 : ℕ) : ℝ) * (p - 2) / (2 * p)) * (2 * p / (p - 2)) = -((n + 1 : ℕ) : ℝ) by
        field_simp,
      Real.rpow_neg two_pos.le, Real.rpow_natCast]
  rw [hc, Finset.sum_const, blockFinset_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_inv_cancel₀ (by positivity)]

private lemma isRosenthalWeight_dyadicBlockWeight {p : ℝ} (hp : 2 < p) :
    IsRosenthalWeight p (dyadicBlockWeight p) := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp; have h2p : 0 < 2 * p := by linarith
  refine ⟨dyadicBlockWeight_pos p, ?_, fun hsum ↦ ?_⟩
  · have hlog : Tendsto (fun j : ℕ ↦ ((blockIdx j + 1 : ℕ) : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b; obtain ⟨N, hN⟩ := exists_nat_ge b
      refine ⟨blockStart N, fun j hj ↦ hN.trans (Nat.cast_le.mpr ?_)⟩
      by_contra hlt; push Not at hlt
      have h1 := (blockIdx_eq_iff.mp (rfl : blockIdx j = _)).2
      have h2 := blockStart_strictMono.monotone (show blockIdx j + 1 ≤ N by omega); omega
    have hexp : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ (-t * (p - 2) / (2 * p))) atTop (𝓝 0) := by
      rw [show (fun t : ℝ ↦ (2 : ℝ) ^ (-t * (p - 2) / (2 * p))) =
          fun t ↦ Real.exp ((-(Real.log 2 * ((p - 2) / (2 * p)))) * t) from
        funext fun t ↦ by rw [Real.rpow_def_of_pos two_pos]; congr 1; ring]
      exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (neg_neg_of_pos (mul_pos (Real.log_pos one_lt_two) (div_pos hp2 h2p))) tendsto_id)
    exact (hexp.comp hlog).congr fun j ↦ rfl
  · obtain ⟨N, hN⟩ := exists_nat_gt (∑' n, (dyadicBlockWeight p n) ^ (2 * p / (p - 2)))
    have hle := hsum.sum_le_tsum (Finset.range (blockStart N))
      (fun j _ ↦ Real.rpow_nonneg (dyadicBlockWeight_pos p j).le _)
    rw [← sum_range_blockFinset] at hle
    have hb : ∀ n, ∑ j ∈ blockFinset n, (dyadicBlockWeight p j) ^ (2 * p / (p - 2)) = 1 :=
      fun n ↦ by simpa only [RosenthalXpw.blockSum_def] using blockSum_dyadicBlockWeight hp n
    simp only [hb, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hle; linarith

private lemma lp_le_l2_of_two_le {p : ℝ} (hp : 2 ≤ p) (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (y : ℕ → ℝ) (ENNReal.ofReal p) ∧
      ‖(⟨y, (lp.memℓp y).of_exponent_ge (by simpa using ENNReal.ofReal_le_ofReal hp)⟩ :
        lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))‖ ≤ ‖y‖ := by
  have hp0 : 0 < p := by linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  refine ⟨(lp.memℓp y).of_exponent_ge (by simpa using ENNReal.ofReal_le_ofReal hp),
    lp.norm_le_of_forall_sum_le (by rw [hpr]; exact hp0) (norm_nonneg y) fun s ↦ ?_⟩
  rw [hpr]; rcases (norm_nonneg y).eq_or_lt with hy0 | hy_pos
  · have hyz : y = 0 := norm_eq_zero.mp hy0.symm; subst hyz; simp [Real.zero_rpow hp0.ne']
  · have hsum : ∑ n ∈ s, |y n| ^ p / ‖y‖ ^ p ≤ ∑ n ∈ s, |y n| ^ (2 : ℝ) / ‖y‖ ^ (2 : ℝ) :=
      Finset.sum_le_sum fun n _ ↦ by
        rw [← Real.div_rpow (abs_nonneg _) hy_pos.le, ← Real.div_rpow (abs_nonneg _) hy_pos.le]
        exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hy_pos.le)
          ((div_le_one hy_pos).mpr (by
            simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) y n))
          (by norm_num) hp
    rw [← Finset.sum_div, ← Finset.sum_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hy_pos p)
      (Real.rpow_pos_of_pos hy_pos 2)] at hsum
    have h2 : ∑ n ∈ s, |y n| ^ (2 : ℝ) ≤ ‖y‖ ^ (2 : ℝ) := by
      simpa only [show (2 : ℝ≥0∞).toReal = 2 by rfl, Real.norm_eq_abs] using
        lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) y s
    exact le_of_mul_le_mul_right (hsum.trans ((mul_le_mul_of_nonneg_right h2
      (Real.rpow_nonneg hy_pos.le p)).trans_eq (mul_comm _ _))) (Real.rpow_pos_of_pos hy_pos 2)

private abbrev dyadicBlockProj {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) :=
  RosenthalXpw.blockProj p hp (dyadicBlockWeight p) (dyadicBlockWeight_pos p)
    blockFinset blockFinset_pairwise_disjoint blockFinset_nonempty

private def blockRangeEquivL2 {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) :
    LinearMap.range (dyadicBlockProj hp).toLinearMap ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := by
  have hw := dyadicBlockWeight_pos p
  have hbw : ∀ n, RosenthalXpw.blockWeight p (dyadicBlockWeight p) blockFinset n = 1 := fun n ↦ by
    rw [RosenthalXpw.blockWeight_def, ← RosenthalXpw.blockSum_def,
      blockSum_dyadicBlockWeight hp n, Real.one_rpow]
  have eRange : LinearMap.range (dyadicBlockProj hp).toLinearMap ≃L[ℝ] RosenthalXpw p (fun _ ↦ 1) :=
    ((LinearIsometryEquiv.ofEq _ _
      (RosenthalXpw.range_blockProj_eq_blockSubspace p hp (dyadicBlockWeight p) hw blockFinset
        blockFinset_pairwise_disjoint blockFinset_nonempty)).toContinuousLinearEquiv.trans
      (RosenthalXpw.blockIso p hp (dyadicBlockWeight p) hw blockFinset
        blockFinset_pairwise_disjoint blockFinset_nonempty).symm.toContinuousLinearEquiv).trans
      (RosenthalXpw.equivOfWeightBounds p zero_lt_one zero_le_one
        (fun n ↦ by rw [one_mul, hbw n, abs_one]) (fun n ↦ by rw [one_mul, hbw n, abs_one]))
  let toL2 : RosenthalXpw p (fun _ ↦ 1) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := LinearMap.mkContinuous
    { toFun := fun y ↦ y.toWeightedL2
      map_add' := fun x y ↦ RosenthalXpw.toWeightedL2_add x y
      map_smul' := fun c x ↦ RosenthalXpw.toWeightedL2_smul c x }
    1 fun x ↦ by rw [one_mul]; exact x.norm_toWeightedL2_le
  have hw2 : ∀ y : lp (fun _ : ℕ ↦ ℝ) 2, Memℓp (fun n ↦ (y : ℕ → ℝ) n * 1) 2 := fun y ↦ by
    simpa only [mul_one] using lp.memℓp y
  let ofL2 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] RosenthalXpw p (fun _ ↦ 1) := LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨y, (lp_le_l2_of_two_le hp.le y).1, hw2 y⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 fun y ↦ by
      rw [one_mul]
      refine max_le (lp_le_l2_of_two_le hp.le y).2 ?_
      have heq : (⟨y, (lp_le_l2_of_two_le hp.le y).1, hw2 y⟩ :
          RosenthalXpw p (fun _ ↦ 1)).toWeightedL2 = y := by
        ext n; simp [RosenthalXpw.toWeightedL2_apply]
      change ‖(⟨y, (lp_le_l2_of_two_le hp.le y).1, hw2 y⟩ :
          RosenthalXpw p (fun _ ↦ 1)).toWeightedL2‖ ≤ ‖y‖
      rw [heq]
  exact eRange.trans (ContinuousLinearEquiv.equivOfInverse toL2 ofL2
    (fun x ↦ by ext n; exact mul_one (x n)) (fun y ↦ by ext n; exact mul_one (y n)))

/-- Decomposition of a normed space `X` into `range P × ker P` for an idempotent bounded linear
projection `P : X →L[ℝ] X`. -/
def equivRangeProdKer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : X →L[ℝ] X) (hP : P.comp P = P) :
    X ≃L[ℝ] LinearMap.range P.toLinearMap × LinearMap.ker P.toLinearMap :=
  let R := LinearMap.range P.toLinearMap; let K := LinearMap.ker P.toLinearMap
  ContinuousLinearEquiv.equivOfInverse
    ((P.codRestrict R fun x ↦ ⟨x, rfl⟩).prod ((ContinuousLinearMap.id ℝ X - P).codRestrict K
      fun x ↦ by change P (x - P x) = 0; rw [map_sub, ← ContinuousLinearMap.comp_apply, hP,
        sub_self]))
    (R.subtypeL.comp (ContinuousLinearMap.fst ℝ R K) +
      K.subtypeL.comp (ContinuousLinearMap.snd ℝ R K))
    (fun x ↦ by change P x + (x - P x) = x; abel)
    (fun rk ↦ by
      apply Prod.ext <;> apply Subtype.ext <;> obtain ⟨x, hx⟩ := rk.1.2 <;>
        have hPr : P rk.1.1 = rk.1.1 := by rw [← hx]; exact DFunLike.congr_fun hP x
      · have hker : P rk.2.1 = 0 := rk.2.2
        change P (rk.1.1 + rk.2.1) = rk.1.1; rw [map_add, hPr, hker, add_zero]
      · have hker : P rk.2.1 = 0 := rk.2.2
        change (rk.1.1 + rk.2.1) - P (rk.1.1 + rk.2.1) = rk.2.1
        rw [map_add, hPr, hker, add_zero, add_sub_cancel_left])

private lemma mem_ker_blockProj_iff {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p)
    (x : RosenthalXpw p (dyadicBlockWeight p)) :
    x ∈ LinearMap.ker (dyadicBlockProj hp).toLinearMap ↔ ∀ n : ℕ, ∑ j ∈ blockFinset n, x j = 0 := by
  let w := dyadicBlockWeight p; have hw := dyadicBlockWeight_pos p
  have hcoeff_eq : ∀ n, RosenthalXpw.blockCoeff p w blockFinset x n =
      (w (blockStart n)) ^ ((2 * p - 2) / (p - 2)) * ∑ j ∈ blockFinset n, x j := fun n ↦ by
    rw [RosenthalXpw.blockCoeff_eq hp hw (blockFinset_nonempty n) x,
      blockSum_dyadicBlockWeight hp n,
      Real.one_rpow, one_mul, Finset.sum_congr rfl fun j hj ↦ ?_, ← Finset.mul_sum]
    have h0 : blockStart n ∈ blockFinset n := mem_blockFinset.mpr
      (blockIdx_eq_iff.mpr ⟨le_rfl, blockStart_strictMono (Nat.lt_succ_self n)⟩)
    simp only [w, dyadicBlockWeight, mem_blockFinset.mp hj, mem_blockFinset.mp h0]
  have hker_iff : dyadicBlockProj hp x = 0 ↔
      ∀ n : ℕ, RosenthalXpw.blockCoeff p w blockFinset x n = 0 := by
    let emb := RosenthalXpw.blockEmbed p hp w hw blockFinset blockFinset_pairwise_disjoint
      blockFinset_nonempty
    let coeff := RosenthalXpw.blockCoeffCLM p hp w hw blockFinset blockFinset_pairwise_disjoint
      blockFinset_nonempty
    change emb (coeff x) = 0 ↔ ∀ n, coeff x n = 0
    rw [← emb.coe_toLinearMap, emb.toLinearMap.map_eq_zero_iff emb.injective, RosenthalXpw.ext_iff]
    simp only [RosenthalXpw.zero_apply]
  change dyadicBlockProj hp x = 0 ↔ _; rw [hker_iff]
  exact forall_congr' fun n ↦ by
    rw [hcoeff_eq n, mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos (hw _) _).ne']

end DyadicBlockWeight

/-! ### Part 2: Symmetrization, dyadic-level step functions, and `ker P ≃L[ℝ] R_ω^{p,0}` -/

section Symmetrization

private lemma iIndepFun_prod_sub {X : ℕ → unitInterval → ℝ}
    (hX : iIndepFun X (volume : Measure unitInterval)) (hm : ∀ n, Measurable (X n)) :
    iIndepFun (fun n (z : unitInterval × unitInterval) ↦ X n z.1 - X n z.2)
      ((volume : Measure unitInterval).prod (volume : Measure unitInterval)) := by
  let ν : Measure (unitInterval × unitInterval) := (volume : Measure unitInterval).prod volume
  let π : ℕ → Set (Set (unitInterval × unitInterval)) := fun n ↦
    {S | ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧
      S = (fun z : unitInterval × unitInterval ↦ (X n z.1, X n z.2)) ⁻¹' (A ×ˢ B)}
  have hpi : ∀ n, IsPiSystem (π n) := by
    rintro n _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto⟩
  have hle : ∀ n, MeasurableSpace.generateFrom (π n) ≤
      (inferInstance : MeasurableSpace (unitInterval × unitInterval)) := fun n ↦
    MeasurableSpace.generateFrom_le fun _ ⟨A, B, hA, hB, hS⟩ ↦
      hS ▸ (((hm n).comp measurable_fst) hA).inter (((hm n).comp measurable_snd) hB)
  have hind_sets : iIndepSets π ν := by
    rw [iIndepSets_iff]; intro s f hf
    choose A B hA hB hf_eq using fun (n : s) ↦ hf n.1 n.2
    let A' : ℕ → Set ℝ := fun n ↦ if h : n ∈ s then A ⟨n, h⟩ else Set.univ
    let B' : ℕ → Set ℝ := fun n ↦ if h : n ∈ s then B ⟨n, h⟩ else Set.univ
    have hf' : ∀ n ∈ s, f n = (X n ⁻¹' A' n) ×ˢ (X n ⁻¹' B' n) := fun n hn ↦ by
      rw [hf_eq ⟨n, hn⟩]; ext ⟨t₁, t₂⟩; simp [A', B', hn]
    have hinter' : (⋂ n ∈ s, f n) = (⋂ n ∈ s, X n ⁻¹' A' n) ×ˢ (⋂ n ∈ s, X n ⁻¹' B' n) := by
      ext ⟨t₁, t₂⟩; simp only [Set.mem_iInter, Set.mem_prod]; constructor
      · refine fun h ↦ ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩ <;>
          have h' := h n hn <;> rw [hf' n hn] at h' <;> [exact h'.1; exact h'.2]
      · rintro ⟨h1, h2⟩ n hn; rw [hf' n hn]; exact ⟨h1 n hn, h2 n hn⟩
    rw [hinter', Measure.prod_prod,
      hX.meas_biInter (fun n hn ↦ ⟨A' n, by simp [A', hn, hA ⟨n, hn⟩], rfl⟩),
      hX.meas_biInter (fun n hn ↦ ⟨B' n, by simp [B', hn, hB ⟨n, hn⟩], rfl⟩),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n hn ↦ by rw [hf' n hn, Measure.prod_prod]
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le (hind_sets.iIndep hle π hpi (fun _ ↦ rfl)) fun n ↦ ?_
  have h1 : Measurable[MeasurableSpace.generateFrom (π n)]
      (fun z : unitInterval × unitInterval ↦ X n z.1) := fun U hU ↦
    MeasurableSpace.measurableSet_generateFrom ⟨U, Set.univ, hU, MeasurableSet.univ, by ext; simp⟩
  have h2 : Measurable[MeasurableSpace.generateFrom (π n)]
      (fun z : unitInterval × unitInterval ↦ X n z.2) := fun U hU ↦
    MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, U, MeasurableSet.univ, hU, by ext; simp⟩
  exact (h1.sub h2).comap_le

private lemma identDistrib_prod_sub_neg {X : unitInterval → ℝ} (hm : Measurable X) :
    IdentDistrib (fun z : unitInterval × unitInterval ↦ X z.1 - X z.2)
      (-(fun z : unitInterval × unitInterval ↦ X z.1 - X z.2))
      ((volume : Measure unitInterval).prod volume)
      ((volume : Measure unitInterval).prod volume) := by
  let g : unitInterval × unitInterval → ℝ := fun z ↦ X z.1 - X z.2
  have hg_m : Measurable g := (hm.comp measurable_fst).sub (hm.comp measurable_snd)
  refine ⟨hg_m.aemeasurable, hg_m.neg.aemeasurable, ?_⟩
  have hcomp : g ∘ Prod.swap = -g := funext fun z ↦ by
    simp only [Function.comp_apply, Pi.neg_apply, g, Prod.fst_swap, Prod.snd_swap]; ring
  rw [← hcomp, ← Measure.map_map hg_m measurable_swap, Measure.measurePreserving_swap.map_eq]

private lemma eLpNorm_le_eLpNorm_prod_sub {X : unitInterval → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hm : Measurable X) (hmean : ∫ t, X t = 0) (hLp : MemLp X (ENNReal.ofReal p) volume) :
    eLpNorm X (ENNReal.ofReal p) volume ≤
      eLpNorm (fun z : unitInterval × unitInterval ↦ X z.1 - X z.2) (ENNReal.ofReal p)
        ((volume : Measure unitInterval).prod volume) := by
  have hp0 : 0 < p := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hX_int : Integrable X volume := hLp.integrable h1p
  have hpt_rpow : ∀ t : unitInterval,
      ‖X t‖ₑ ^ p ≤ ∫⁻ s : unitInterval, ‖X t - X s‖ₑ ^ p ∂volume := fun t ↦ by
    have hint_sub : ∫ s : unitInterval, (X t - X s) = X t := by
      rw [integral_sub (integrable_const _) hX_int, integral_const]; simp [hmean]
    have hm_sub : AEStronglyMeasurable (fun s ↦ X t - X s) volume :=
      (hm.const_sub (X t)).aestronglyMeasurable
    have h1 : ENNReal.ofReal (∫ s : unitInterval, |X t - X s|) =
        eLpNorm (fun s : unitInterval ↦ X t - X s) 1 volume := by
      have hint_abs : Integrable (fun s ↦ |X t - X s|) volume :=
        ((integrable_const (X t)).sub hX_int).abs
      rw [ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ fun _ ↦ abs_nonneg _),
        eLpNorm_one_eq_lintegral_eNorm hm_sub]
      exact lintegral_congr fun s ↦ (Real.eNorm_eq_ofReal_abs _).symm
    have hle : ‖X t‖ₑ ≤ eLpNorm (fun s : unitInterval ↦ X t - X s) (ENNReal.ofReal p) volume :=
      calc
        ‖X t‖ₑ = ENNReal.ofReal |∫ s : unitInterval, (X t - X s)| := by
          rw [hint_sub, Real.eNorm_eq_ofReal_abs]
        _ ≤ ENNReal.ofReal (∫ s : unitInterval, |X t - X s|) :=
          ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
        _ = eLpNorm (fun s : unitInterval ↦ X t - X s) 1 volume := h1
        _ ≤ eLpNorm (fun s : unitInterval ↦ X t - X s) (ENNReal.ofReal p) volume :=
          eLpNorm_le_eLpNorm_of_exponent_le h1p
    have heq : (eLpNorm (fun s : unitInterval ↦ X t - X s) (ENNReal.ofReal p) volume) ^ p =
        ∫⁻ s : unitInterval, ‖X t - X s‖ₑ ^ p ∂volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hm_sub,
        ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one]
    exact (ENNReal.rpow_le_rpow hle hp0.le).trans_eq heq
  let g : unitInterval × unitInterval → ℝ := fun z ↦ X z.1 - X z.2
  have hg_m : Measurable g := (hm.comp measurable_fst).sub (hm.comp measurable_snd)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hg_m.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  exact ENNReal.rpow_le_rpow ((lintegral_mono hpt_rpow).trans_eq
    (lintegral_prod _ (hg_m.eNorm.pow_const p).aemeasurable).symm) (by positivity)

end Symmetrization

section DyadicLevelStep

private def dyadicLevelStepFun (n : ℕ) (c : BRS.DyadicIdx → ℝ) (t : unitInterval) : ℝ :=
  ∑ I ∈ BRS.dyadicLevel (n + 1), I.toSet.indicator (fun _ ↦ c I) t

private lemma measurable_dyadicLevelStepFun_filtration (n : ℕ) (c : BRS.DyadicIdx → ℝ) :
    Measurable[TauCeti.unitInterval.dyadicFiltration (2 ^ (n + 1))]
      (dyadicLevelStepFun n c) := by
  refine Finset.measurable_sum _ fun I hI ↦ ?_
  have h1 := I.toBreadthFirst_lt_two_pow_succ
  rw [BRS.mem_dyadicLevel.mp hI, pow_succ, mul_comm] at h1
  exact measurable_const.indicator
    (TauCeti.unitInterval.measurableSet_dyadicFiltration_dyadicCell h1)

private lemma measurable_dyadicLevelStepFun (n : ℕ) (c : BRS.DyadicIdx → ℝ) :
    Measurable (dyadicLevelStepFun n c) :=
  (measurable_dyadicLevelStepFun_filtration n c).mono (TauCeti.unitInterval.dyadicFiltration.le _)
    le_rfl

private lemma memLp_dyadicLevelStepFun (r : ℝ≥0∞) (n : ℕ) (c : BRS.DyadicIdx → ℝ) :
    MemLp (dyadicLevelStepFun n c) r (volume : Measure unitInterval) := by
  refine MemLp.of_bound (measurable_dyadicLevelStepFun n c).aestronglyMeasurable
    (∑ I ∈ BRS.dyadicLevel (n + 1), |c I|) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ ↦ by
    by_cases ht : t ∈ I.toSet <;> simp [ht])

private def dyadicLevelStepLM (r : ℝ≥0∞) (n : ℕ) :
    (BRS.DyadicIdx → ℝ) →ₗ[ℝ] Lp ℝ r (volume : Measure unitInterval) where
  toFun c := (memLp_dyadicLevelStepFun r n c).toLp (dyadicLevelStepFun n c)
  map_add' c₁ c₂ := Lp.ext (by
    filter_upwards [(memLp_dyadicLevelStepFun r n (c₁ + c₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_dyadicLevelStepFun r n c₁).toLp _)
        ((memLp_dyadicLevelStepFun r n c₂).toLp _),
      (memLp_dyadicLevelStepFun r n c₁).coeFn_toLp,
      (memLp_dyadicLevelStepFun r n c₂).coeFn_toLp] with t h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    simp only [dyadicLevelStepFun, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun I _ ↦ by by_cases ht : t ∈ I.toSet <;> simp [ht])
  map_smul' a c := Lp.ext (by
    simp only [RingHom.id_apply]
    filter_upwards [(memLp_dyadicLevelStepFun r n (a • c)).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_dyadicLevelStepFun r n c).toLp _),
      (memLp_dyadicLevelStepFun r n c).coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
    simp only [dyadicLevelStepFun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ ↦ by by_cases ht : t ∈ I.toSet <;> simp [ht])

private lemma coeFn_dyadicLevelStepLM (r : ℝ≥0∞) (n : ℕ) (c : BRS.DyadicIdx → ℝ) :
    (dyadicLevelStepLM r n c : unitInterval → ℝ) =ᵐ[volume] dyadicLevelStepFun n c :=
  (memLp_dyadicLevelStepFun r n c).coeFn_toLp

private lemma dyadicLevelStepLM_mem_lpFin {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (n : ℕ) (c : BRS.DyadicIdx → ℝ) :
    dyadicLevelStepLM r n c ∈ BRS.lpFin r (n + 1) := by
  rw [BRS.lpFin_eq_range_dyadicProj r hr (n + 1)]
  refine ⟨dyadicLevelStepLM r n c, Lp.ext ?_⟩
  have h1 := TauCeti.unitInterval.dyadicProj_ae_eq_of_ae_eq (Nat.two_pow_pos (n + 1)).ne'
    (coeFn_dyadicLevelStepLM r n c)
  have h2 := condExp_of_aestronglyMeasurable' (μ := (volume : Measure unitInterval))
    (TauCeti.unitInterval.dyadicFiltration.le _)
    (measurable_dyadicLevelStepFun_filtration n c).stronglyMeasurable.aestronglyMeasurable
    ((memLp_dyadicLevelStepFun 1 n c).integrable le_rfl)
  exact (h1.trans h2).trans (coeFn_dyadicLevelStepLM r n c).symm

private lemma integral_dyadicLevelStepFun (n : ℕ) (c : BRS.DyadicIdx → ℝ) :
    ∫ t : unitInterval, dyadicLevelStepFun n c t =
      ((2 : ℝ) ^ (n + 1))⁻¹ * ∑ I ∈ BRS.dyadicLevel (n + 1), c I := by
  rw [show dyadicLevelStepFun n c =
      fun t ↦ ∑ I ∈ BRS.dyadicLevel (n + 1), I.toSet.indicator (fun _ ↦ c I) t from rfl,
    MeasureTheory.integral_finsetSum _ fun I _ ↦
      (integrable_const (c I)).indicator I.measurableSet_toSet, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I hI ↦ by
    rw [integral_indicator I.measurableSet_toSet, setIntegral_const, smul_eq_mul,
      BRS.DyadicIdx.measureReal_toSet, BRS.DyadicIdx.measure_eq_inv_pow,
      BRS.mem_dyadicLevel.mp hI]

private lemma eLpNorm_dyadicLevelStepFun_rpow {r : ℝ} (hr : 0 < r) (n : ℕ)
    (c : BRS.DyadicIdx → ℝ) :
    (eLpNorm (dyadicLevelStepFun n c) (ENNReal.ofReal r) volume) ^ r =
      ENNReal.ofReal (((2 : ℝ) ^ (n + 1))⁻¹ * ∑ I ∈ BRS.dyadicLevel (n + 1), |c I| ^ r) := by
  have hr_ne : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne ENNReal.ofReal_ne_top
    (measurable_dyadicLevelStepFun n c).aestronglyMeasurable, ENNReal.toReal_ofReal hr.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
  have hpt : ∀ t : unitInterval, ‖dyadicLevelStepFun n c t‖ₑ ^ r =
      ∑ I ∈ BRS.dyadicLevel (n + 1),
        I.toSet.indicator (fun _ ↦ ENNReal.ofReal (|c I| ^ r)) t := fun t ↦ by
    by_cases hex : ∃ I ∈ BRS.dyadicLevel (n + 1), t ∈ I.toSet
    · obtain ⟨I₀, hI₀, ht₀⟩ := hex
      have huniq : ∀ J ∈ BRS.dyadicLevel (n + 1), J ≠ I₀ → t ∉ J.toSet := fun J hJ hne htJ ↦
        Set.disjoint_left.mp (BRS.DyadicIdx.disjoint_toSet_of_level_eq
          ((BRS.mem_dyadicLevel.mp hI₀).trans (BRS.mem_dyadicLevel.mp hJ).symm) hne.symm) ht₀ htJ
      rw [dyadicLevelStepFun,
        Finset.sum_eq_single I₀ (fun J hJ hne ↦ by simp [huniq J hJ hne]) (fun h ↦ absurd hI₀ h),
        Finset.sum_eq_single I₀ (fun J hJ hne ↦ by simp [huniq J hJ hne]) (fun h ↦ absurd hI₀ h)]
      simp [ht₀, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
    · push Not at hex
      rw [dyadicLevelStepFun, Finset.sum_eq_zero fun I hI ↦ by simp [hex I hI],
        Finset.sum_eq_zero fun I hI ↦ by simp [hex I hI], eNorm_zero, ENNReal.zero_rpow_of_pos hr]
  simp_rw [hpt]
  rw [MeasureTheory.lintegral_finsetSum _ fun I _ ↦
    measurable_const.indicator I.measurableSet_toSet]
  have hterm : ∀ I ∈ BRS.dyadicLevel (n + 1),
      (∫⁻ t : unitInterval, I.toSet.indicator (fun _ ↦ ENNReal.ofReal (|c I| ^ r)) t) =
        ENNReal.ofReal (((2 : ℝ) ^ (n + 1))⁻¹ * |c I| ^ r) := fun I hI ↦ by
    rw [lintegral_indicator I.measurableSet_toSet, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, I.volume_toSet,
      BRS.DyadicIdx.measure_eq_inv_pow, BRS.mem_dyadicLevel.mp hI,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), mul_comm]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _), ← Finset.mul_sum]

private lemma lpFin_eq_range_dyadicLevelStepLM {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (n : ℕ) (f : Lp ℝ r (volume : Measure unitInterval)) (hf : f ∈ BRS.lpFin r (n + 1)) :
    ∃ c : BRS.DyadicIdx → ℝ, f = dyadicLevelStepLM r n c := by
  rw [BRS.lpFin_eq_range_dyadicProj r hr (n + 1)] at hf; obtain ⟨g, rfl⟩ := hf
  have hproj := TauCeti.unitInterval.dyadicProj_eq_sum (Nat.two_pow_pos (n + 1)) g (p := r)
  let c : BRS.DyadicIdx → ℝ := fun I ↦ ⨍ y in I.toSet, (g : unitInterval → ℝ) y
  refine ⟨c, Lp.ext ?_⟩
  let S := Finset.Ico (2 ^ (n + 1)) (2 * 2 ^ (n + 1))
  let term : ℕ → Lp ℝ r volume := fun k ↦
    (⨍ y in TauCeti.unitInterval.dyadicCell k, (g : unitInterval → ℝ) y) •
      indicatorConstLp r (TauCeti.unitInterval.measurableSet_dyadicCell k)
        (measure_ne_top (volume : Measure unitInterval) _) (1 : ℝ)
  have hterms : ∀ k ∈ S, (term k : unitInterval → ℝ) =ᵐ[volume] fun t ↦
      (TauCeti.unitInterval.dyadicCell k).indicator
        (fun _ ↦ ⨍ y in TauCeti.unitInterval.dyadicCell k, (g : unitInterval → ℝ) y) t :=
    fun k _ ↦ by
      filter_upwards [Lp.coeFn_smul
          (⨍ y in TauCeti.unitInterval.dyadicCell k, (g : unitInterval → ℝ) y)
          (indicatorConstLp r (TauCeti.unitInterval.measurableSet_dyadicCell k)
            (measure_ne_top (volume : Measure unitInterval) _) (1 : ℝ)),
        indicatorConstLp_coeFn (p := r)
          (hs := TauCeti.unitInterval.measurableSet_dyadicCell k)
          (hμs := measure_ne_top (volume : Measure unitInterval) _) (c := (1 : ℝ))] with t h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      by_cases ht : t ∈ TauCeti.unitInterval.dyadicCell k <;> simp [ht]
  have hsum_ae : ((∑ k ∈ S, term k : Lp ℝ r volume) : unitInterval → ℝ) =ᵐ[volume]
      dyadicLevelStepFun n c := by
    filter_upwards [Lp.coeFn_fun_finsetSum S term,
      (Finset.eventually_all S).mpr hterms] with t hs ht
    rw [hs, dyadicLevelStepFun, Finset.sum_congr rfl fun k hk ↦ ht k hk]
    symm; refine Finset.sum_bij (fun I _ ↦ I.toBreadthFirst) ?_ ?_ ?_ (fun I _ ↦ ?_)
    · intro I hI; have hlev := BRS.mem_dyadicLevel.mp hI
      rw [Finset.mem_Ico]; exact ⟨hlev ▸ Nat.le_add_right _ _,
        by have := I.toBreadthFirst_lt_two_pow_succ; rw [hlev, pow_succ,
          mul_comm] at this; exact this⟩
    · intro _ _ _ _ h; exact BRS.DyadicIdx.toBreadthFirst_injective h
    · intro k hk; rw [Finset.mem_Ico] at hk
      refine ⟨BRS.DyadicIdx.ofBreadthFirst k (le_trans Nat.one_le_two_pow hk.1), ?_,
        BRS.DyadicIdx.toBreadthFirst_ofBreadthFirst k _⟩
      rw [BRS.mem_dyadicLevel, BRS.DyadicIdx.ofBreadthFirst_level]
      exact Nat.log_eq_of_pow_le_of_lt_pow hk.1 (by rw [pow_succ, mul_comm]; exact hk.2)
    · dsimp only [c]; rw [BRS.DyadicIdx.toSet_def]
  rw [ContinuousLinearMap.coe_coe, hproj]
  exact hsum_ae.trans (coeFn_dyadicLevelStepLM r n c).symm

end DyadicLevelStep

section KerToRomegaZero

private def blockStepCoeffsLM (p : ℝ) (n : ℕ) :
    RosenthalXpw p (dyadicBlockWeight p) →ₗ[ℝ] (BRS.DyadicIdx → ℝ) where
  toFun x I := (2 : ℝ) ^ ((n + 1 : ℝ) / p) * x (blockStart n + I.pos)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

private lemma sum_blockStepCoeffs_eq (p : ℝ)
    (x : RosenthalXpw p (dyadicBlockWeight p)) (n : ℕ) :
    ∑ I ∈ BRS.dyadicLevel (n + 1), blockStepCoeffsLM p n x I =
      (2 : ℝ) ^ ((n + 1 : ℝ) / p) * ∑ j ∈ blockFinset n, x j := by
  simp_rw [blockStepCoeffsLM, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.mul_sum]
  congr 1; exact sum_dyadicLevel_add_pos n (x ·)

private lemma sum_abs_blockStepCoeffs_rpow {p : ℝ} (hp : 2 < p)
    (x : RosenthalXpw p (dyadicBlockWeight p)) (n : ℕ) :
    ((2 : ℝ) ^ (n + 1))⁻¹ *
        ∑ I ∈ BRS.dyadicLevel (n + 1), |blockStepCoeffsLM p n x I| ^ p =
      ∑ j ∈ blockFinset n, |x j| ^ p := by
  have hp0 : 0 < p := by linarith
  have hterm : ∀ I ∈ BRS.dyadicLevel (n + 1),
      |blockStepCoeffsLM p n x I| ^ p = (2 : ℝ) ^ (n + 1) * |x (blockStart n + I.pos)| ^ p :=
    fun I _ ↦ by
      rw [blockStepCoeffsLM, LinearMap.coe_mk, AddHom.coe_mk, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos two_pos _),
        Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (abs_nonneg _), ← Real.rpow_mul two_pos.le,
        show ((n + 1 : ℝ) / p) * p = ((n + 1 : ℕ) : ℝ) by push_cast; field_simp, Real.rpow_natCast]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]
  exact sum_dyadicLevel_add_pos n (fun j ↦ |x j| ^ p)

private lemma sum_abs_blockStepCoeffs_sq {p : ℝ} (hp : 2 < p)
    (x : RosenthalXpw p (dyadicBlockWeight p)) (n : ℕ) :
    ((2 : ℝ) ^ (n + 1))⁻¹ *
        ∑ I ∈ BRS.dyadicLevel (n + 1), |blockStepCoeffsLM p n x I| ^ (2 : ℝ) =
      ∑ j ∈ blockFinset n, |x j * dyadicBlockWeight p j| ^ (2 : ℝ) := by
  have hp0 : p ≠ 0 := (by linarith : 0 < p).ne'
  have hterm : ∀ I ∈ BRS.dyadicLevel (n + 1),
      ((2 : ℝ) ^ (n + 1))⁻¹ * |blockStepCoeffsLM p n x I| ^ (2 : ℝ) =
        |x (blockStart n + I.pos) * dyadicBlockWeight p (blockStart n + I.pos)| ^ (2 : ℝ) := by
    intro I hI
    have hmem : blockStart n + I.pos ∈ blockFinset n := by
      rw [mem_blockFinset, blockIdx_eq_iff, blockStart_succ]
      have hlt := I.pos_lt; rw [BRS.mem_dyadicLevel.mp hI] at hlt
      exact ⟨Nat.le_add_right _ _, by omega⟩
    rw [blockStepCoeffsLM, LinearMap.coe_mk, AddHom.coe_mk, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos two_pos _),
      Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (abs_nonneg _),
      dyadicBlockWeight, mem_blockFinset.mp hmem, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos two_pos _),
      Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg two_pos.le _),
      ← Real.rpow_natCast (2 : ℝ) (n + 1), ← Real.rpow_neg two_pos.le, ← mul_assoc,
      ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_mul two_pos.le,
      mul_comm (|x (blockStart n + I.pos)| ^ (2 : ℝ)) _]
    congr 2; push_cast; field_simp; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
  exact sum_dyadicLevel_add_pos n (fun j ↦ |x j * dyadicBlockWeight p j| ^ (2 : ℝ))

private lemma romegaHaarLp_eq_comp {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) (I : BRS.DyadicIdx) :
    Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (fun t : unitInterval ↦ BRS.romegaSeqMap t n)
      (BRS.measurePreserving_romegaCoord n) (I.haarLp p) = BRS.romegaHaarLp p n I := by
  refine Lp.ext ?_
  have hmp := BRS.measurePreserving_romegaCoord n
  filter_upwards [Lp.coeFn_compMeasurePreserving (I.haarLp p) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp (I.coeFn_haarLp p),
    BRS.coeFn_romegaHaarLp p n I] with t h1 h2 h3
  change ((Lp.compMeasurePreserving (fun t ↦ BRS.romegaSeqMap t n) hmp)
    (I.haarLp p) : unitInterval → ℝ) t = _
  rw [h1, h2, h3, Function.comp_apply, BRS.romegaHaarFun_apply]

private def kerBlockLiftTermLM {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (n : ℕ) :
    LinearMap.ker (dyadicBlockProj hp).toLinearMap →ₗ[ℝ]
      BRS.romegaZeroSubspace (ENNReal.ofReal p) :=
  let U := Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ
    (fun t : unitInterval ↦ BRS.romegaSeqMap t (n + 1))
    (BRS.measurePreserving_romegaCoord (n + 1)) (p := ENNReal.ofReal p)
  let raw : LinearMap.ker (dyadicBlockProj hp).toLinearMap →ₗ[ℝ]
      Lp ℝ (ENNReal.ofReal p) volume :=
    U.toLinearMap.comp ((dyadicLevelStepLM (ENNReal.ofReal p) n).comp
      ((blockStepCoeffsLM p n).comp (LinearMap.ker (dyadicBlockProj hp).toLinearMap).subtype))
  raw.codRestrict (BRS.romegaZeroSubspace (ENNReal.ofReal p)) fun x ↦ by
    let f := dyadicLevelStepLM (ENNReal.ofReal p) n (blockStepCoeffsLM p n x.1)
    have hf_fin0 : f ∈ BRS.lpFinZero (ENNReal.ofReal p) (n + 1) := by
      rw [BRS.lpFinZero_eq_lpFin_inf_lpZero _ ENNReal.ofReal_ne_top (n + 1)]
      refine ⟨dyadicLevelStepLM_mem_lpFin ENNReal.ofReal_ne_top n _, ?_⟩
      change f ∈ BRS.lpZero (ENNReal.ofReal p)
      rw [BRS.mem_lpZero, integral_congr_ae (coeFn_dyadicLevelStepLM _ n _),
        integral_dyadicLevelStepFun, sum_blockStepCoeffs_eq p x.1 n,
        (mem_ker_blockProj_iff hp x.1).mp x.2 n, mul_zero, mul_zero]
    refine BRS.romegaLevelZeroSubspace_le_romegaZeroSubspace _ (Nat.succ_pos n) ?_
    rw [BRS.romegaLevelZeroSubspace_def]
    have hle : BRS.lpFinZero (ENNReal.ofReal p) (n + 1) ≤
        (Submodule.span ℝ (Set.range fun I : BRS.dyadicUpTo n ↦
          BRS.romegaHaarLp (ENNReal.ofReal p) (n + 1) I.1)).topologicalClosure.comap
          U.toLinearMap := by
      rw [BRS.lpFinZero_of_ne_zero _ (Nat.succ_ne_zero n), Submodule.span_le]
      rintro _ ⟨I, hI, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨I, Finset.mem_coe.mp hI⟩,
        (romegaHaarLp_eq_comp (p := ENNReal.ofReal p) (n + 1) I).symm⟩)
    exact hle hf_fin0

private lemma norm_sum_kerBlockLiftTerm_bounds {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p)
    (x : LinearMap.ker (dyadicBlockProj hp).toLinearMap) (s : Finset ℕ) :
    let LpPart : ℝ := (∑ n ∈ s, ∑ j ∈ blockFinset n, |x.1 j| ^ p) ^ (1 / p)
    let L2Part : ℝ := (∑ n ∈ s, ∑ j ∈ blockFinset n,
      |x.1 j * dyadicBlockWeight p j| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    max L2Part ((1 / 2 : ℝ) * LpPart) ≤ ‖∑ n ∈ s, kerBlockLiftTermLM hp n x‖ ∧
      ‖∑ n ∈ s, kerBlockLiftTermLM hp n x‖ ≤
        (rosenthalExplicitConst * rosenthalOrderScale p) * max L2Part LpPart := by
  intro LpPart L2Part
  have hp0 : 0 < p := by linarith
  have hp2 : 2 ≤ p := hp.le
  let X : ℕ → unitInterval → ℝ := fun n t ↦
    dyadicLevelStepFun n (blockStepCoeffsLM p n x.1) (BRS.romegaSeqMap t (n + 1))
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦
    (measurable_dyadicLevelStepFun n _).comp
      ((measurable_pi_apply (n + 1)).comp BRS.measurable_romegaSeqMap)
  have hX_indep : iIndepFun X volume :=
    (BRS.iIndepFun_romegaCoord.precomp Nat.succ_injective).comp
      (fun n u ↦ dyadicLevelStepFun n (blockStepCoeffsLM p n x.1) u)
      (fun n ↦ measurable_dyadicLevelStepFun n _)
  have hX_mean : ∀ n, ∫ t : unitInterval, X n t = 0 := fun n ↦ by
    have hmp := BRS.measurePreserving_romegaCoord (n + 1)
    have h1 := integral_map (μ := volume) hmp.measurable.aemeasurable
      (f := dyadicLevelStepFun n (blockStepCoeffsLM p n x.1))
      (by rw [hmp.map_eq]; exact (measurable_dyadicLevelStepFun n _).aestronglyMeasurable)
    rw [hmp.map_eq] at h1
    change ∫ t, dyadicLevelStepFun n (blockStepCoeffsLM p n x.1) (BRS.romegaSeqMap t (n + 1)) = 0
    rw [← h1, integral_dyadicLevelStepFun, sum_blockStepCoeffs_eq p x.1 n,
      (mem_ker_blockProj_iff hp x.1).mp x.2 n, mul_zero, mul_zero]
  have hX_Lp : ∀ n, MemLp (X n) (ENNReal.ofReal p) volume := fun n ↦
    (memLp_dyadicLevelStepFun (ENNReal.ofReal p) n _).comp_measurePreserving
      (BRS.measurePreserving_romegaCoord (n + 1))
  have hX_L2 : ∀ n, MemLp (X n) 2 volume := fun n ↦
    (memLp_dyadicLevelStepFun 2 n _).comp_measurePreserving
      (BRS.measurePreserving_romegaCoord (n + 1))
  have hsum_ae : (((∑ n ∈ s, kerBlockLiftTermLM hp n x :
      BRS.romegaZeroSubspace (ENNReal.ofReal p)) : Lp ℝ (ENNReal.ofReal p) volume) :
      unitInterval → ℝ) =ᵐ[volume] fun t ↦ ∑ n ∈ s, X n t := by
    have hterms : ∀ n ∈ s, (((kerBlockLiftTermLM hp n x :
          BRS.romegaZeroSubspace (ENNReal.ofReal p)) : Lp ℝ (ENNReal.ofReal p) volume) :
          unitInterval → ℝ) =ᵐ[volume] X n := fun n _ ↦ by
      have hmp := BRS.measurePreserving_romegaCoord (n + 1)
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (dyadicLevelStepLM (ENNReal.ofReal p) n (blockStepCoeffsLM p n x.1)) hmp,
        hmp.quasiMeasurePreserving.ae_eq_comp
          (coeFn_dyadicLevelStepLM (ENNReal.ofReal p) n (blockStepCoeffsLM p n x.1))] with t h1 h2
      change ((Lp.compMeasurePreserving (fun t ↦ BRS.romegaSeqMap t (n + 1)) hmp)
        (dyadicLevelStepLM (ENNReal.ofReal p) n (blockStepCoeffsLM p n x.1)) :
        unitInterval → ℝ) t = _
      rw [h1, h2]; rfl
    rw [Submodule.coe_sum]
    filter_upwards [Lp.coeFn_fun_finsetSum s (fun n ↦ (kerBlockLiftTermLM hp n x).1),
      (Finset.eventually_all s).mpr hterms] with t h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun n hn ↦ h2 n hn
  have hnorm_eq : ENNReal.ofReal ‖∑ n ∈ s, kerBlockLiftTermLM hp n x‖ =
      eLpNorm (fun t ↦ ∑ n ∈ s, X n t) (ENNReal.ofReal p) volume := by
    rw [← Submodule.norm_coe, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_congr_ae hsum_ae]
  have h2_eq : eLpNorm (fun t ↦ ∑ n ∈ s, X n t) 2 volume = ENNReal.ofReal L2Part := by
    rw [hX_indep.eLpNorm_sum_two_eq (fun n _ ↦ hX_mean n) (fun n _ ↦ hX_L2 n)]
    have hX_norm_2 : ∀ n, (eLpNorm (X n) 2 volume) ^ (2 : ℝ) =
        ENNReal.ofReal (∑ j ∈ blockFinset n, |x.1 j * dyadicBlockWeight p j| ^ (2 : ℝ)) :=
      fun n ↦ by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          show X n = dyadicLevelStepFun n (blockStepCoeffsLM p n x.1) ∘
            (fun t ↦ BRS.romegaSeqMap t (n + 1)) from rfl,
          eLpNorm_comp_measurePreserving (measurable_dyadicLevelStepFun n _).aestronglyMeasurable
            (BRS.measurePreserving_romegaCoord (n + 1)),
          eLpNorm_dyadicLevelStepFun_rpow zero_lt_two n, sum_abs_blockStepCoeffs_sq hp x.1 n]
    simp_rw [hX_norm_2]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by norm_num)]
  have hp_sum_eq : (∑ n ∈ s, (eLpNorm (X n) (ENNReal.ofReal p) volume) ^ p) ^ (1 / p) =
      ENNReal.ofReal LpPart := by
    have hX_norm_p : ∀ n, (eLpNorm (X n) (ENNReal.ofReal p) volume) ^ p =
        ENNReal.ofReal (∑ j ∈ blockFinset n, |x.1 j| ^ p) := fun n ↦ by
      rw [show X n = dyadicLevelStepFun n (blockStepCoeffsLM p n x.1) ∘
          (fun t ↦ BRS.romegaSeqMap t (n + 1)) from rfl,
        eLpNorm_comp_measurePreserving (measurable_dyadicLevelStepFun n _).aestronglyMeasurable
          (BRS.measurePreserving_romegaCoord (n + 1)),
        eLpNorm_dyadicLevelStepFun_rpow hp0 n, sum_abs_blockStepCoeffs_rpow hp x.1 n]
    simp_rw [hX_norm_p]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
  have hupp : ‖∑ n ∈ s, kerBlockLiftTermLM hp n x‖ ≤
      (rosenthalExplicitConst * rosenthalOrderScale p) * max L2Part LpPart := by
    have hros := eLpNorm_sum_le_explicit_rosenthal hp2 hX_indep (fun n _ ↦ hX_mean n)
      (fun n _ ↦ hX_Lp n) (s := s)
    rw [h2_eq, hp_sum_eq, ← hnorm_eq, ← ENNReal.ofReal_max,
      ← ENNReal.ofReal_mul (mul_nonneg rosenthalExplicitConst_pos.le
        (rosenthalOrderScale_pos hp2).le)] at hros
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (mul_nonneg rosenthalExplicitConst_pos.le (rosenthalOrderScale_pos hp2).le)
      (le_max_of_le_left (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)))).mp hros
  have hlow2 : L2Part ≤ ‖∑ n ∈ s, kerBlockLiftTermLM hp n x‖ := by
    have hle := eLpNorm_le_eLpNorm_of_exponent_le (μ := (volume : Measure unitInterval))
      (f := fun t ↦ ∑ n ∈ s, X n t)
      (show (2 : ℝ≥0∞) ≤ ENNReal.ofReal p by simpa using ENNReal.ofReal_le_ofReal hp2)
    rw [h2_eq, ← hnorm_eq] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hle
  have hlowp : (1 / 2 : ℝ) * LpPart ≤ ‖∑ n ∈ s, kerBlockLiftTermLM hp n x‖ := by
    let ν : Measure (unitInterval × unitInterval) := volume.prod volume
    let g : ℕ → unitInterval × unitInterval → ℝ := fun n z ↦ X n z.1 - X n z.2
    have hsym_low := lp_sum_le_eLpNorm_sum_symmetric hp2 (iIndepFun_prod_sub hX_indep hX_meas)
      (fun n _ ↦ identDistrib_prod_sub_neg (hX_meas n))
      (fun n _ ↦ ((hX_Lp n).comp_measurePreserving MeasureTheory.measurePreserving_fst).sub
        ((hX_Lp n).comp_measurePreserving MeasureTheory.measurePreserving_snd)) (s := s)
    have hstep_jensen : ENNReal.ofReal LpPart ≤
        (∑ n ∈ s, (eLpNorm (g n) (ENNReal.ofReal p) ν) ^ p) ^ (1 / p) := by
      rw [← hp_sum_eq]
      exact ENNReal.rpow_le_rpow (Finset.sum_le_sum fun n _ ↦
        ENNReal.rpow_le_rpow (eLpNorm_le_eLpNorm_prod_sub (by linarith) (hX_meas n)
          (hX_mean n) (hX_Lp n)) hp0.le) (by positivity)
    have hsum_g_le : eLpNorm (fun z ↦ ∑ n ∈ s, g n z) (ENNReal.ofReal p) ν ≤
        2 * ENNReal.ofReal ‖∑ n ∈ s, kerBlockLiftTermLM hp n x‖ := by
      have hrew : (fun z : unitInterval × unitInterval ↦ ∑ n ∈ s, g n z) =
          (fun z ↦ ∑ n ∈ s, X n z.1) - (fun z ↦ ∑ n ∈ s, X n z.2) := by
        ext z; simp only [g, Pi.sub_apply, Finset.sum_sub_distrib]
      have h1 := memLp_finsetSum s fun n _ ↦ hX_Lp n
      rw [hrew]
      refine (eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr (by linarith))).trans ?_
      change eLpNorm ((fun t ↦ ∑ n ∈ s, X n t) ∘ Prod.fst) _ ν +
        eLpNorm ((fun t ↦ ∑ n ∈ s, X n t) ∘ Prod.snd) _ ν ≤ _
      rw [eLpNorm_comp_measurePreserving h1.aestronglyMeasurable
          MeasureTheory.measurePreserving_fst,
        eLpNorm_comp_measurePreserving h1.aestronglyMeasurable
          MeasureTheory.measurePreserving_snd, ← hnorm_eq, two_mul]
    have hcomb := (hstep_jensen.trans hsym_low).trans hsum_g_le
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two] at hcomb
    linarith [(ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (norm_nonneg _))).mp hcomb]
  exact ⟨max_le hlow2 hlowp, hupp⟩

private lemma kerBlockLiftTerm_sum_le_norm {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p)
    (x : LinearMap.ker (dyadicBlockProj hp).toLinearMap) (s : Finset ℕ) :
    (∑ n ∈ s, ∑ j ∈ blockFinset n, |x.1 j| ^ p) ^ (1 / p) ≤ ‖x‖ ∧
      (∑ n ∈ s, ∑ j ∈ blockFinset n, |x.1 j * dyadicBlockWeight p j| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ‖x‖ := by
  have hp0 : 0 < p := by linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  refine ⟨?_, ?_⟩
  · have hp_le : ∑ n ∈ s, ∑ j ∈ blockFinset n, |x.1 j| ^ p ≤ ‖x.1.toLp‖ ^ p := by
      rw [← Finset.sum_biUnion (fun m _ n _ hmn ↦ blockFinset_pairwise_disjoint hmn)]
      simpa only [hpr, RosenthalXpw.toLp_apply, Real.norm_eq_abs] using
        lp.sum_rpow_le_norm_rpow (p := ENNReal.ofReal p) (by rw [hpr]; exact hp0)
          x.1.toLp (s.biUnion blockFinset)
    have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hp_le (by positivity : 0 ≤
        1 / p)
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
    exact h1.trans x.1.norm_toLp_le
  · have h2 : ∑ n ∈ s, ∑ j ∈ blockFinset n,
        |x.1 j * dyadicBlockWeight p j| ^ (2 : ℝ) ≤ ‖x.1.toWeightedL2‖ ^ (2 : ℝ) := by
      rw [← Finset.sum_biUnion (fun m _ n _ hmn ↦ blockFinset_pairwise_disjoint hmn)]
      exact lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x.1.toWeightedL2 _
    have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) h2
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      Real.rpow_one] at h1
    exact h1.trans x.1.norm_toWeightedL2_le

private lemma hasSum_kerBlockLiftTerm {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p)
    (x : LinearMap.ker (dyadicBlockProj hp).toLinearMap) :
    Summable (fun n ↦ kerBlockLiftTermLM hp n x) := by
  rw [summable_iff_vanishing_norm]; intro ε hε
  let C : ℝ := rosenthalExplicitConst * rosenthalOrderScale p
  have hC : 0 < C := mul_pos rosenthalExplicitConst_pos (rosenthalOrderScale_pos hp.le)
  have hp0 : 0 < p := by linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hsum_p : Summable (fun j ↦ |x.1 j| ^ p) := by
    simpa only [hpr, RosenthalXpw.toLp_apply, Real.norm_eq_abs] using
      (lp.hasSum_norm (p := ENNReal.ofReal p) (by rw [hpr]; exact hp0) x.1.toLp).summable
  have hsum_2 : Summable (fun j ↦ |x.1 j * dyadicBlockWeight p j| ^ (2 : ℝ)) := by
    simpa only [show (2 : ℝ≥0∞).toReal = 2 by rfl, RosenthalXpw.toWeightedL2_apply,
      Real.norm_eq_abs] using (lp.hasSum_norm (p := 2) (by norm_num) x.1.toWeightedL2).summable
  let δ : ℝ := min ((ε / (2 * C)) ^ p) ((ε / (2 * C)) ^ (2 : ℝ))
  have hδ : 0 < δ := lt_min (Real.rpow_pos_of_pos (div_pos hε (by linarith)) p)
    (Real.rpow_pos_of_pos (div_pos hε (by linarith)) 2)
  obtain ⟨Fp, hFp⟩ := (summable_iff_vanishing_norm.mp hsum_p) δ hδ
  obtain ⟨F2, hF2⟩ := (summable_iff_vanishing_norm.mp hsum_2) δ hδ
  refine ⟨(Fp ∪ F2).image blockIdx, fun t ht ↦ ?_⟩
  have hdisj : ∀ (F : Finset ℕ), F ⊆ Fp ∪ F2 → Disjoint (t.biUnion blockFinset) F := fun F hF ↦
    Finset.disjoint_left.mpr fun j hj hjF ↦
      let ⟨n, hn, hjn⟩ := Finset.mem_biUnion.mp hj
      Finset.disjoint_left.mp ht hn (Finset.mem_image.mpr ⟨j, hF hjF, mem_blockFinset.mp hjn⟩)
  have hp_tail : ∑ n ∈ t, ∑ j ∈ blockFinset n, |x.1 j| ^ p < δ := by
    rw [← Finset.sum_biUnion (fun m _ n _ hmn ↦ blockFinset_pairwise_disjoint hmn)]
    have hv := hFp (t.biUnion blockFinset) (hdisj Fp Finset.subset_union_left)
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hv
  have h2_tail : ∑ n ∈ t, ∑ j ∈ blockFinset n, |x.1 j * dyadicBlockWeight p j| ^ (2 : ℝ) < δ := by
    rw [← Finset.sum_biUnion (fun m _ n _ hmn ↦ blockFinset_pairwise_disjoint hmn)]
    have hv := hF2 (t.biUnion blockFinset) (hdisj F2 Finset.subset_union_right)
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hv
  have hLp_lt : (∑ n ∈ t, ∑ j ∈ blockFinset n, |x.1 j| ^ p) ^ (1 / p) < ε / (2 * C) :=
    (Real.rpow_lt_rpow (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) hp_tail (by positivity)).trans_le
      ((Real.rpow_le_rpow hδ.le (min_le_left _ _) (div_nonneg zero_le_one hp0.le)).trans_eq (by
        rw [← Real.rpow_mul (div_pos hε (by linarith)).le, mul_one_div_cancel hp0.ne',
          Real.rpow_one]))
  have hL2_lt : (∑ n ∈ t, ∑ j ∈ blockFinset n,
      |x.1 j * dyadicBlockWeight p j| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) < ε / (2 * C) :=
    (Real.rpow_lt_rpow (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) h2_tail (by norm_num)).trans_le
      ((Real.rpow_le_rpow hδ.le (min_le_right _ _) (by norm_num)).trans_eq (by
        rw [← Real.rpow_mul (div_pos hε (by linarith)).le]; norm_num))
  have hlt := ((norm_sum_kerBlockLiftTerm_bounds hp x t).2).trans_lt
    (mul_lt_mul_of_pos_left (max_lt hL2_lt hLp_lt) hC)
  have hdiv : C * (ε / (2 * C)) = ε / 2 := by field_simp
  linarith

private def kerBlockLiftCLM {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) :
    LinearMap.ker (dyadicBlockProj hp).toLinearMap →L[ℝ]
      BRS.romegaZeroSubspace (ENNReal.ofReal p) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' n, kerBlockLiftTermLM hp n x
      map_add' := fun x y ↦ by
        rw [← ((hasSum_kerBlockLiftTerm hp x).hasSum.add
          (hasSum_kerBlockLiftTerm hp y).hasSum).tsum_eq]
        exact tsum_congr fun n ↦ map_add (kerBlockLiftTermLM hp n) x y
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← ((hasSum_kerBlockLiftTerm hp x).hasSum.const_smul c).tsum_eq]
        exact tsum_congr fun n ↦ map_smul (kerBlockLiftTermLM hp n) c x }
    (rosenthalExplicitConst * rosenthalOrderScale p)
    fun x ↦ le_of_tendsto (continuous_norm.continuousAt.tendsto.comp
      (hasSum_kerBlockLiftTerm hp x).hasSum)
      (Eventually.of_forall fun s ↦ (norm_sum_kerBlockLiftTerm_bounds hp x s).2.trans
        (mul_le_mul_of_nonneg_left (max_le (kerBlockLiftTerm_sum_le_norm hp x s).2
          (kerBlockLiftTerm_sum_le_norm hp x s).1)
          (mul_nonneg rosenthalExplicitConst_pos.le (rosenthalOrderScale_pos hp.le).le)))

private lemma kerBlockLiftCLM_low {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p)
    (x : LinearMap.ker (dyadicBlockProj hp).toLinearMap) :
    (1 / 2 : ℝ) * ‖x‖ ≤ ‖kerBlockLiftCLM hp x‖ := by
  have hp0 : 0 < p := by linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have htend_norm : Tendsto (fun N ↦ ‖∑ n ∈ Finset.range N, kerBlockLiftTermLM hp n x‖)
      atTop (𝓝 ‖kerBlockLiftCLM hp x‖) :=
    continuous_norm.continuousAt.tendsto.comp
      ((hasSum_kerBlockLiftTerm hp x).hasSum.comp tendsto_finset_range)
  have hlow_p : (1 / 2 : ℝ) * ‖x.1.toLp‖ ≤ ‖kerBlockLiftCLM hp x‖ := by
    have hhas : HasSum (fun j ↦ |x.1 j| ^ p) (‖x.1.toLp‖ ^ p) := by
      simpa only [hpr, RosenthalXpw.toLp_apply, Real.norm_eq_abs] using
        lp.hasSum_norm (p := ENNReal.ofReal p) (by rw [hpr]; exact hp0) x.1.toLp
    have hpart : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ∑ j ∈ blockFinset n, |x.1 j| ^ p)
        atTop (𝓝 (‖x.1.toLp‖ ^ p)) := by
      simp_rw [sum_range_blockFinset]
      exact hhas.tendsto_sum_nat.comp blockStart_strictMono.tendsto_atTop
    have htend_p :=
      ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).continuousAt.tendsto.comp
        hpart).const_mul (1 / 2 : ℝ)
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at htend_p
    exact le_of_tendsto_of_tendsto htend_p htend_norm (Eventually.of_forall fun N ↦
      (le_max_right _ _).trans (norm_sum_kerBlockLiftTerm_bounds hp x (Finset.range N)).1)
  have hlow_2 : ‖x.1.toWeightedL2‖ ≤ ‖kerBlockLiftCLM hp x‖ := by
    have hhas : HasSum (fun j ↦ |x.1 j * dyadicBlockWeight p j| ^ (2 : ℝ))
        (‖x.1.toWeightedL2‖ ^ (2 : ℝ)) := by
      simpa only [show (2 : ℝ≥0∞).toReal = 2 by rfl, RosenthalXpw.toWeightedL2_apply,
        Real.norm_eq_abs] using lp.hasSum_norm (p := 2) (by norm_num) x.1.toWeightedL2
    have hpart : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ∑ j ∈ blockFinset n,
        |x.1 j * dyadicBlockWeight p j| ^ (2 : ℝ)) atTop
        (𝓝 (‖x.1.toWeightedL2‖ ^ (2 : ℝ))) := by
      simp_rw [sum_range_blockFinset]
      exact hhas.tendsto_sum_nat.comp blockStart_strictMono.tendsto_atTop
    have htend_2 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hpart
    rw [← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      Real.rpow_one] at htend_2
    exact le_of_tendsto_of_tendsto htend_2 htend_norm (Eventually.of_forall fun N ↦
      (le_max_left _ _).trans (norm_sum_kerBlockLiftTerm_bounds hp x (Finset.range N)).1)
  change (1 / 2 : ℝ) * max ‖x.1.toLp‖ ‖x.1.toWeightedL2‖ ≤ ‖kerBlockLiftCLM hp x‖
  rw [mul_max_of_nonneg _ _ (by norm_num)]
  exact max_le hlow_p (le_trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)) hlow_2)

private lemma kerBlockLiftCLM_range_basis {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p)
    (y : BRS.DOmegaIdx) :
    BRS.romegaHaarZero (ENNReal.ofReal p) y ∈ Set.range (kerBlockLiftCLM hp) := by
  let n : ℕ := y.level - 1
  have hn1 : y.level = n + 1 := (Nat.sub_add_cancel y.level_pos).symm
  have hmem_fin : y.interval.haarLp (ENNReal.ofReal p) ∈ BRS.lpFin (ENNReal.ofReal p) (n + 1) := by
    rw [BRS.lpFin_of_ne_zero _ (Nat.succ_ne_zero n)]
    exact Submodule.subset_span (Or.inr ⟨y.interval, Finset.mem_coe.mpr
      (by simpa only [Nat.succ_sub_one, ← hn1] using y.interval_mem), rfl⟩)
  obtain ⟨c, hc⟩ := lpFin_eq_range_dyadicLevelStepLM ENNReal.ofReal_ne_top n _ hmem_fin
  let xFun : ℕ → ℝ := fun j ↦ if hj : blockIdx j = n then
    (2 : ℝ) ^ (-(n + 1 : ℝ) / p) * c ⟨n + 1, j - blockStart n, by
      have := mem_blockFinset.mpr hj; rw [blockFinset, Finset.mem_Ico,
        blockStart_succ] at this; omega⟩
    else 0
  have hx_supp : ∀ j ∉ blockFinset n, xFun j = 0 := fun j hj ↦ by
    rw [mem_blockFinset] at hj; simp [xFun, hj]
  have hp0 : 0 < p := by linarith
  let xRaw : RosenthalXpw p (dyadicBlockWeight p) :=
    ⟨xFun, memℓp_gen (summable_of_ne_finset_zero (s := blockFinset n) fun j hj ↦ by
      rw [hx_supp j hj, norm_zero, ENNReal.toReal_ofReal hp0.le, Real.zero_rpow hp0.ne']),
    memℓp_gen (summable_of_ne_finset_zero (s := blockFinset n) fun j hj ↦ by
      rw [hx_supp j hj, zero_mul, norm_zero, show (2 : ℝ≥0∞).toReal = 2 by rfl,
        Real.zero_rpow two_ne_zero])⟩
  have hstep_c : ∀ I ∈ BRS.dyadicLevel (n + 1), blockStepCoeffsLM p n xRaw I = c I :=
    fun I hI ↦ by
      have hlev := BRS.mem_dyadicLevel.mp hI
      have hmem_b : blockStart n + I.pos ∈ blockFinset n := by
        rw [mem_blockFinset, blockIdx_eq_iff, blockStart_succ]
        have hlt := I.pos_lt; rw [hlev] at hlt; exact ⟨Nat.le_add_right _ _, by omega⟩
      have hidx : blockIdx (blockStart n + I.pos) = n := mem_blockFinset.mp hmem_b
      change (2 : ℝ) ^ ((n + 1 : ℝ) / p) * xFun (blockStart n + I.pos) = c I
      simp only [xFun, hidx, ↓reduceDIte]
      have hIeq : (⟨n + 1, blockStart n + I.pos - blockStart n, by
          rw [blockFinset, Finset.mem_Ico, blockStart_succ] at hmem_b; omega⟩ : BRS.DyadicIdx) =
            I := by ext <;> simp [hlev]
      rw [hIeq, ← mul_assoc, ← Real.rpow_add two_pos,
        show (n + 1 : ℝ) / p + -(n + 1 : ℝ) / p = 0 by ring, Real.rpow_zero, one_mul]
  have hx_ker : xRaw ∈ LinearMap.ker (dyadicBlockProj hp).toLinearMap := by
    rw [mem_ker_blockProj_iff]; intro m; by_cases hm : m = n
    · subst hm
      have hint0 : ∫ t, dyadicLevelStepFun n c t = 0 := by
        have hae : dyadicLevelStepFun n c =ᵐ[volume] y.interval.haarFun :=
          (coeFn_dyadicLevelStepLM (ENNReal.ofReal p) n c).symm.trans
            (hc ▸ y.interval.coeFn_haarLp (ENNReal.ofReal p))
        rw [integral_congr_ae hae, y.interval.integral_haarFun_eq_zero]
      rw [integral_dyadicLevelStepFun, mul_eq_zero,
        or_iff_right (inv_ne_zero (by positivity))] at hint0
      have hsum_eq := sum_blockStepCoeffs_eq p xRaw n
      rw [Finset.sum_congr rfl hstep_c, hint0] at hsum_eq
      exact (mul_eq_zero.mp hsum_eq.symm).resolve_left (Real.rpow_pos_of_pos two_pos _).ne'
    · exact Finset.sum_eq_zero fun j hj ↦ hx_supp j fun hjn ↦
        hm ((mem_blockFinset.mp hj).symm.trans (mem_blockFinset.mp hjn))
  refine ⟨⟨xRaw, hx_ker⟩, ?_⟩
  have hterm_n : kerBlockLiftTermLM hp n ⟨xRaw, hx_ker⟩ =
      BRS.romegaHaarZero (ENNReal.ofReal p) y := by
    apply Subtype.ext
    have hstep_eq : dyadicLevelStepLM (ENNReal.ofReal p) n (blockStepCoeffsLM p n xRaw) =
        y.interval.haarLp (ENNReal.ofReal p) := by
      rw [hc]; refine Lp.ext ?_
      filter_upwards [coeFn_dyadicLevelStepLM (ENNReal.ofReal p) n (blockStepCoeffsLM p n xRaw),
        coeFn_dyadicLevelStepLM (ENNReal.ofReal p) n c] with t h1 h2
      rw [h1, h2]; exact Finset.sum_congr rfl fun I hI ↦ by
        by_cases ht : t ∈ I.toSet <;> simp [ht, hstep_c I hI]
    change Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ
        (fun t : unitInterval ↦ BRS.romegaSeqMap t (n + 1))
        (BRS.measurePreserving_romegaCoord (n + 1))
        (dyadicLevelStepLM (ENNReal.ofReal p) n (blockStepCoeffsLM p n xRaw)) =
      (BRS.romegaHaarZero (ENNReal.ofReal p) y : Lp ℝ (ENNReal.ofReal p) volume)
    rw [hstep_eq, BRS.coe_romegaHaarZero, hn1, romegaHaarLp_eq_comp]
  have hterm_ne : ∀ m ≠ n, kerBlockLiftTermLM hp m ⟨xRaw, hx_ker⟩ = 0 := fun m hm ↦ by
    apply Subtype.ext
    have h0 : dyadicLevelStepLM (ENNReal.ofReal p) m (blockStepCoeffsLM p m xRaw) = 0 := Lp.ext (by
      filter_upwards [coeFn_dyadicLevelStepLM (ENNReal.ofReal p) m (blockStepCoeffsLM p m xRaw),
        Lp.coeFn_zero ℝ (ENNReal.ofReal p) volume] with t h1 h2
      rw [h1, h2, dyadicLevelStepFun]
      refine Finset.sum_eq_zero fun I hI ↦ ?_
      have hnot : blockStart m + I.pos ∉ blockFinset n := fun hmem ↦ by
        have h1' : blockIdx (blockStart m + I.pos) = m :=
          blockIdx_eq_iff.mpr ⟨Nat.le_add_right _ _, by
            have hlt := I.pos_lt; rw [BRS.mem_dyadicLevel.mp hI] at hlt
            rw [blockStart_succ]; omega⟩
        exact hm (h1'.symm.trans (mem_blockFinset.mp hmem))
      simp [blockStepCoeffsLM, xRaw, hx_supp _ hnot])
    change Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ
        (fun t : unitInterval ↦ BRS.romegaSeqMap t (m + 1))
        (BRS.measurePreserving_romegaCoord (m + 1))
        (dyadicLevelStepLM (ENNReal.ofReal p) m (blockStepCoeffsLM p m xRaw)) = 0
    rw [h0, map_zero]
  change ∑' m, kerBlockLiftTermLM hp m ⟨xRaw, hx_ker⟩ = _
  rw [tsum_eq_single n hterm_ne, hterm_n]

private def equivOfLowDenseRange {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E →L[ℝ] F) {c : ℝ} (hc : 0 < c) (hlow : ∀ x, c * ‖x‖ ≤ ‖Φ x‖)
    (hdense : Dense (Set.range Φ)) : E ≃L[ℝ] F :=
  have hinj : Injective Φ := fun x y hxy ↦ by
    have h0 := hlow (x - y); rw [map_sub, hxy, sub_self, norm_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith))
  have hclosed : IsClosed (Set.range Φ) := by
    let K : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
    have hK : (K : ℝ) = c⁻¹ := rfl
    exact (Φ.isUniformEmbedding_of_bound (K := K) fun x ↦ by
      rw [hK, inv_mul_eq_div, le_div_iff₀' hc]; exact hlow x).isUniformInducing
      |>.isComplete_range.isClosed
  have hsurj : Surjective Φ := fun y ↦
    Set.mem_range.mp (by rw [← hclosed.closure_eq]; exact hdense y)
  let eLin := LinearEquiv.ofBijective Φ.toLinearMap ⟨hinj, hsurj⟩
  { toLinearEquiv := eLin
    continuous_toFun := Φ.continuous
    continuous_invFun := AddMonoidHomClass.continuous_of_bound eLin.symm c⁻¹ fun z ↦ by
      have h := hlow (eLin.symm z)
      change c * ‖eLin.symm z‖ ≤ ‖eLin (eLin.symm z)‖ at h
      rw [eLin.apply_symm_apply] at h
      rw [inv_mul_eq_div, le_div_iff₀' hc]; exact h }

private lemma dense_range_kerBlockLiftCLM {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) :
    Dense (Set.range (kerBlockLiftCLM hp)) := by
  have hrange : (LinearMap.range (kerBlockLiftCLM hp).toLinearMap :
      Set (BRS.romegaZeroSubspace (ENNReal.ofReal p))) = Set.range (kerBlockLiftCLM hp) := by
    ext z; rfl
  have hspan : (Submodule.span ℝ (Set.range fun y : BRS.DOmegaIdx ↦
      BRS.romegaHaarZero (ENNReal.ofReal p) y) :
      Set (BRS.romegaZeroSubspace (ENNReal.ofReal p))) ⊆
      Set.range (kerBlockLiftCLM hp) := by
    rw [← hrange, SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    exact kerBlockLiftCLM_range_basis hp y
  have hcl := (BRS.romegaBasis p (by linarith)).dense_span
  rw [show Set.range (BRS.romegaBasis p (by linarith)) =
      Set.range (fun y : BRS.DOmegaIdx ↦ BRS.romegaHaarZero (ENNReal.ofReal p) y) from
    congrArg Set.range (funext fun y ↦ BRS.romegaBasis_apply p (by linarith) y)] at hcl
  exact hcl.mono hspan

private def kerEquivRomegaZero {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) :
    LinearMap.ker (dyadicBlockProj hp).toLinearMap ≃L[ℝ]
      BRS.romegaZeroSubspace (ENNReal.ofReal p) :=
  have : CompleteSpace (LinearMap.ker (dyadicBlockProj hp).toLinearMap) :=
    (dyadicBlockProj hp).isClosed_ker.completeSpace_coe
  equivOfLowDenseRange (kerBlockLiftCLM hp) (by norm_num) (kerBlockLiftCLM_low hp)
    (dense_range_kerBlockLiftCLM hp)

/-- Isomorphism `X_p ≃L[ℝ] R_ω^{p,0} × ℓ_2` for `2 < p < ∞` via the dyadic-block projection. -/
def rosenthalXpEquivRomegaZeroProdL2 {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)] :
    RosenthalXp p ≃L[ℝ] BRS.romegaZeroSubspace (ENNReal.ofReal p) × lp (fun _ : ℕ ↦ ℝ) 2 :=
  ((RosenthalXpw.equivOfRosenthalWeight hp (isRosenthalWeight_canonicalRosenthalWeight hp)
      (isRosenthalWeight_dyadicBlockWeight hp)).trans
    (equivRangeProdKer (dyadicBlockProj hp) (RosenthalXpw.blockProj_comp_self p hp
      (dyadicBlockWeight p) (dyadicBlockWeight_pos p) blockFinset blockFinset_pairwise_disjoint
      blockFinset_nonempty))).trans
    ((ContinuousLinearEquiv.prodCongr (blockRangeEquivL2 hp) (kerEquivRomegaZero hp)).trans
      (ContinuousLinearEquiv.prodComm ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
        (BRS.romegaZeroSubspace (ENNReal.ofReal p))))

/-- Contractive inclusion `L^r([0,1]) →L[ℝ] L^s([0,1])` for `1 ≤ s ≤ r`. -/
@[expose] def lpInclusionCLM {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hrs : s ≤ r) :
    Lp ℝ r (volume : Measure unitInterval) →L[ℝ] Lp ℝ s (volume : Measure unitInterval) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent hrs).toLp f
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [((Lp.memLp (f + g)).mono_exponent hrs).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent hrs).toLp f)
            (((Lp.memLp g).mono_exponent hrs).toLp g),
          ((Lp.memLp f).mono_exponent hrs).coeFn_toLp,
          ((Lp.memLp g).mono_exponent hrs).coeFn_toLp] with t h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5])
      map_smul' := fun c f ↦ Lp.ext (by
        simp only [RingHom.id_apply]
        filter_upwards [((Lp.memLp (c • f)).mono_exponent hrs).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent hrs).toLp f),
          ((Lp.memLp f).mono_exponent hrs).coeFn_toLp] with t h1 h2 h3 h4
        rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4]) }
    1 fun f ↦ by
      change ‖((Lp.memLp f).mono_exponent hrs).toLp f‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae ((Lp.memLp f).mono_exponent hrs).coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le hrs)

/-- The `Lp` inclusion `lpInclusionCLM` maps `R_ω^{r,0}` into `R_ω^{s,0}` for `1 ≤ s ≤ r`. -/
lemma lpInclusionCLM_romegaZeroSubspace {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)]
    (hrs : s ≤ r) {f : Lp ℝ r (volume : Measure unitInterval)}
    (hf : f ∈ BRS.romegaZeroSubspace r) :
    lpInclusionCLM hrs f ∈ BRS.romegaZeroSubspace s := by
  have hle : BRS.romegaZeroSubspace r ≤
      (BRS.romegaZeroSubspace s).comap (lpInclusionCLM hrs).toLinearMap := by
    rw [BRS.romegaZeroSubspace_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((BRS.isClosed_romegaZeroSubspace s).preimage (lpInclusionCLM hrs).continuous)
    rintro _ ⟨x, rfl⟩
    change lpInclusionCLM hrs (BRS.romegaHaarLp r x.level x.interval) ∈ BRS.romegaZeroSubspace s
    have heq : lpInclusionCLM hrs (BRS.romegaHaarLp r x.level x.interval) =
        BRS.romegaHaarLp s x.level x.interval :=
      Lp.ext ((((Lp.memLp (BRS.romegaHaarLp r x.level x.interval)).mono_exponent
        hrs).coeFn_toLp).trans ((BRS.coeFn_romegaHaarLp r x.level x.interval).trans
        (BRS.coeFn_romegaHaarLp s x.level x.interval).symm))
    rw [heq]; exact BRS.romegaHaarLp_mem_romegaZeroSubspace s x
  exact hle hf

end KerToRomegaZero

end Papers.arxiv_2401_09583
