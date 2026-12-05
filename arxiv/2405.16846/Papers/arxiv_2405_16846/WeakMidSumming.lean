/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleena Philip, Deepika Baweja, "A
   generalised mid summability in Banach spaces", arXiv:2405.16846,
   https://arxiv.org/abs/2405.16846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.OperatorIdeal.Carrier
public import PaperLib.Analysis.SequenceSpace.Basic
public import PaperLib.Analysis.SequenceSpace.BKSpace
public import PaperLib.Analysis.SequenceSpace.KoetheDual
public import PaperLib.Analysis.SequenceSpace.VectorSequenceCore
public import PaperLib.Analysis.SequenceSpace.VectorSequence
public import Papers.arxiv_2405_16846.MidSeqSpace
public import Papers.arxiv_2405_16846.NormIteration
public import Papers.arxiv_2405_16846.LimitedAndDual

/-!
# Weakly Mid $\lambda$-Summing Operators and Right Extensions of Operator Ideals

Formalization of Proposition 2.2, Definition 4.5, Proposition 4.6, Remark 4.6(3), Proposition 4.7,
Theorem 4.8, and Proposition 4.9 of Aleena Philip and Deepika Baweja, *"A generalised mid
summability in Banach spaces"* (`arXiv:2405.16846v1`).

## Main declarations

* **Right extension of a Banach operator ideal (`Proposition 2.2`)**:
  `Papers.arxiv_2405_16846.rightExtensionGauge`,
  `Papers.arxiv_2405_16846.rightExtensionGauge_apply`,
  `Papers.arxiv_2405_16846.rightExtensionOperators`,
  `Papers.arxiv_2405_16846.RightExtension`,
  `Papers.arxiv_2405_16846.rightExtensionGauge_lt_top_iff`,
  `Papers.arxiv_2405_16846.norm_rightExtension_def`,
  `Papers.arxiv_2405_16846.norm_rightExtension_eq_sSup`,
  `Papers.arxiv_2405_16846.lowerSemicontinuous_rightExtensionGauge`,
  `Papers.arxiv_2405_16846.instCompleteSpaceRightExtension`,
  `Papers.arxiv_2405_16846.comp_left_mem_rightExtensionOperators`,
  `Papers.arxiv_2405_16846.comp_right_mem_rightExtensionOperators`,
  `Papers.arxiv_2405_16846.norm_id_base_field_rightExtension`,
  `Papers.arxiv_2405_16846.rightExtension_maximal`.
* **Weakly mid $\lambda$-summing operators $W_\lambda^{\mathrm{mid}}(X, Y)$ (`Definition 4.5`,
  `Proposition 4.6`, `Remark 4.6(3)`, `Proposition 4.7`)**:
  `Papers.arxiv_2405_16846.MapsWeakToMid`,
  `Papers.arxiv_2405_16846.weakMidSummingGauge`,
  `Papers.arxiv_2405_16846.weakMidSummingGauge_apply`,
  `Papers.arxiv_2405_16846.weakMidSummingOperators`,
  `Papers.arxiv_2405_16846.WeakMidSumming`,
  `Papers.arxiv_2405_16846.mem_weakMidSummingOperators_iff`,
  `Papers.arxiv_2405_16846.mem_weakMidSummingOperators_iff_comp_absSumming`,
  `Papers.arxiv_2405_16846.mem_weakMidSummingOperators_iff_dual_comp_absSumming`,
  `Papers.arxiv_2405_16846.instCompleteSpaceWeakMidSumming`,
  `Papers.arxiv_2405_16846.comp_left_mem_weakMidSummingOperators`,
  `Papers.arxiv_2405_16846.comp_right_mem_weakMidSummingOperators`,
  `Papers.arxiv_2405_16846.norm_id_base_field_weakMidSumming`,
  `Papers.arxiv_2405_16846.weakMidSumming_maximal`.
* **Finite-tuple characterization and dual criterion (`Theorem 4.8`, `Proposition 4.9`)**:
  `Papers.arxiv_2405_16846.norm_ofFin_mid_le_of_weakMidSumming`,
  `Papers.arxiv_2405_16846.mem_weakMidSummingOperators_of_fin_bound`,
  `Papers.arxiv_2405_16846.mem_weakMidSummingOperators_iff_fin`,
  `Papers.arxiv_2405_16846.mem_weakMidSummingOperators_of_dual_absSumming`.

## Source correspondence

* Section 2, Proposition 2.2: `rightExtensionGauge`, `rightExtensionOperators`,
  `RightExtension`, `rightExtensionGauge_lt_top_iff`, `norm_rightExtension_def`,
  `norm_rightExtension_eq_sSup`, `lowerSemicontinuous_rightExtensionGauge`,
  `instCompleteSpaceRightExtension`, `comp_left_mem_rightExtensionOperators`,
  `comp_right_mem_rightExtensionOperators`, `norm_id_base_field_rightExtension`,
  `rightExtension_maximal`.
* Section 4, Definition 4.5 & Proposition 4.6: `MapsWeakToMid`, `weakMidSummingGauge`,
  `weakMidSummingOperators`, `WeakMidSumming`, `mem_weakMidSummingOperators_iff`,
  `mem_weakMidSummingOperators_iff_comp_absSumming`.
* Section 4, Remark 4.6(3): `mem_weakMidSummingOperators_iff_dual_comp_absSumming`.
* Section 4, Proposition 4.7: `instCompleteSpaceWeakMidSumming`,
  `comp_left_mem_weakMidSummingOperators`, `comp_right_mem_weakMidSummingOperators`,
  `norm_id_base_field_weakMidSumming`, `weakMidSumming_maximal`.
* Section 4, Theorem 4.8: `norm_ofFin_mid_le_of_weakMidSumming`,
  `mem_weakMidSummingOperators_of_fin_bound`, `mem_weakMidSummingOperators_iff_fin`.
* Section 4, Proposition 4.9: `mem_weakMidSummingOperators_of_dual_absSumming`.

## Formalization Notes

* In Section 4 (`Remark 4.6(3)` and `Proposition 4.9`), the paper invokes `Theorem 3.7` to deduce
  the norm iteration property from reflexivity/perfectness of `λ`. Because `Theorem 3.7` fails in
  general for perfect BK-spaces (see `Papers.arxiv-2405.16846.NormIteration`), both results
  explicitly assume `HasNormIterationProp ι`.
* In `Theorem 4.8`, the converse implication from uniform finite-tuple bounds to membership in
  `W_λ^{mid}(X, Y)` requires the Fatou property (`HasFatouSeqProperty ι`, which holds when
  `(E, ι)` is perfect or reflexive), inherited from `Theorem 4.3` / `Proposition 2.4`.
-/

public section

open Filter Function SequenceSpace TauCeti Topology
open scoped ENNReal

namespace Papers.arxiv_2405_16846

/-! ### Section 1: Right Extension of a Banach Operator Ideal (Proposition 2.2) -/

section RightExtension

private noncomputable def rightExtensionRawGauge {𝕜 E X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (I_XE : TauCeti.OperatorGauge 𝕜 X E) (T : X →L[𝕜] Y) : ℝ≥0∞ :=
  ⨆ S : Metric.closedBall (0 : Y →L[𝕜] E) 1, I_XE (S.1.comp T)

private theorem rightExtensionRawGauge_add_le {𝕜 E X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (I_XE : TauCeti.OperatorGauge 𝕜 X E) (A B : X →L[𝕜] Y) :
    rightExtensionRawGauge I_XE (A + B) ≤
      rightExtensionRawGauge I_XE A + rightExtensionRawGauge I_XE B := by
  refine iSup_le fun S ↦ ?_
  have hcomp : S.1.comp (A + B) = S.1.comp A + S.1.comp B :=
    ContinuousLinearMap.ext fun _ ↦ map_add S.1 _ _
  rw [hcomp]
  exact (I_XE.map_add_le (S.1.comp A) (S.1.comp B)).trans (add_le_add
    (le_iSup (fun R : Metric.closedBall (0 : Y →L[𝕜] E) 1 ↦ I_XE (R.1.comp A)) S)
    (le_iSup (fun R : Metric.closedBall (0 : Y →L[𝕜] E) 1 ↦ I_XE (R.1.comp B)) S))

private theorem rightExtensionRawGauge_smul {𝕜 E X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (I_XE : TauCeti.OperatorGauge 𝕜 X E) (c : 𝕜) (A : X →L[𝕜] Y) :
    rightExtensionRawGauge I_XE (c • A) = ‖c‖ₑ * rightExtensionRawGauge I_XE A := by
  dsimp only [rightExtensionRawGauge]
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun S ↦ ?_
  have hcomp : S.1.comp (c • A) = c • S.1.comp A :=
    ContinuousLinearMap.ext fun _ ↦ map_smul S.1 c _
  rw [hcomp, I_XE.map_smul]

private theorem enorm_le_rightExtensionRawGauge {𝕜 E X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (HasFinSpanSeq ι)]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (I_XE : TauCeti.OperatorGauge 𝕜 X E) (T : X →L[𝕜] Y) :
    ‖T‖ₑ ≤ rightExtensionRawGauge I_XE T := by
  have hSpan : HasFinSpanSeq ι := Fact.out
  set e₀ := hSpan.unitVec 0
  have he₀ : 0 < ‖e₀‖ := hSpan.norm_unitVec_pos 0
  rw [← ofReal_norm]
  by_cases htop : rightExtensionRawGauge I_XE T = ∞
  · rw [htop]; exact le_top
  · have hlt : rightExtensionRawGauge I_XE T < ∞ := lt_top_iff_ne_top.2 htop
    rw [ENNReal.ofReal_le_iff_le_toReal hlt.ne]
    refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun x ↦ ?_
    rcases eq_or_ne (T x) 0 with h0 | hne
    · rw [h0, norm_zero]; exact mul_nonneg ENNReal.toReal_nonneg (norm_nonneg x)
    · obtain ⟨g, hg1, hgx⟩ := exists_dual_vector 𝕜 (T x) (norm_ne_zero_iff.2 hne)
      let S : Y →L[𝕜] E := ((‖e₀‖⁻¹ : ℝ) : 𝕜) • g.smulRight e₀
      have hS_norm : ‖S‖ ≤ 1 := by
        calc ‖S‖ = ‖((‖e₀‖⁻¹ : ℝ) : 𝕜)‖ * ‖g.smulRight e₀‖ := norm_smul _ _
          _ ≤ ‖e₀‖⁻¹ * (‖g‖ * ‖e₀‖) := by
            rw [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 he₀.le)]
            exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_smulRight_apply g e₀).le
              (inv_nonneg.2 he₀.le)
          _ ≤ ‖e₀‖⁻¹ * (1 * ‖e₀‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg1.le he₀.le)
              (inv_nonneg.2 he₀.le)
          _ = 1 := by rw [one_mul, inv_mul_cancel₀ he₀.ne']
      have hS_mem : S ∈ Metric.closedBall (0 : Y →L[𝕜] E) 1 := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have hST_x : ‖(S.comp T) x‖ = ‖T x‖ := by
        simp only [S, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, hgx, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.2 he₀.le), abs_of_nonneg (norm_nonneg _)]
        rw [mul_left_comm, inv_mul_cancel₀ he₀.ne', mul_one]
      have hST_le : ‖(S.comp T) x‖ₑ ≤ rightExtensionRawGauge I_XE T * ‖x‖ₑ := by
        calc ‖(S.comp T) x‖ₑ ≤ ‖S.comp T‖ₑ * ‖x‖ₑ := ContinuousLinearMap.le_opENorm _ _
          _ ≤ I_XE (S.comp T) * ‖x‖ₑ := by gcongr; exact I_XE.enorm_le _
          _ ≤ rightExtensionRawGauge I_XE T * ‖x‖ₑ := by
            gcongr
            exact le_iSup (fun R : Metric.closedBall (0 : Y →L[𝕜] E) 1 ↦ I_XE (R.1.comp T))
              ⟨S, hS_mem⟩
      rw [← ofReal_norm ((S.comp T) x), hST_x, ← ofReal_norm x, ← ENNReal.ofReal_toReal hlt.ne,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg x))] at hST_le
      exact hST_le

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (HasFinSpanSeq ι)]
  (X Y : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The right-extension operator gauge $\mathfrak{i}_\lambda(T) =
\sup_{S \in B_{\mathcal{L}(Y, \lambda)}} \mathfrak{i}(ST)$ on `X →L[𝕜] Y` (`Proposition 2.2`).
-/
noncomputable def rightExtensionGauge (I_XE : TauCeti.OperatorGauge 𝕜 X E) :
    TauCeti.OperatorGauge 𝕜 X Y where
  toFun := rightExtensionRawGauge I_XE
  map_add_le' := rightExtensionRawGauge_add_le I_XE
  map_smul' := rightExtensionRawGauge_smul I_XE
  enorm_le' := enorm_le_rightExtensionRawGauge ι I_XE

/-- Definitional supremum formula for `rightExtensionGauge`. -/
theorem rightExtensionGauge_apply (I_XE : TauCeti.OperatorGauge 𝕜 X E) (T : X →L[𝕜] Y) :
    rightExtensionGauge ι X Y I_XE T =
      ⨆ S : Metric.closedBall (0 : Y →L[𝕜] E) 1, I_XE (S.1.comp T) := by
  rfl

/-- The right-extension operator ideal component $\mathcal{I}_\lambda(X, Y)$ in `X →L[𝕜] Y`
(`Proposition 2.2`). -/
noncomputable def rightExtensionOperators (I_XE : TauCeti.OperatorGauge 𝕜 X E) :
    Submodule 𝕜 (X →L[𝕜] Y) :=
  (rightExtensionGauge ι X Y I_XE).finiteSubmodule

/-- The right-extension Banach space $(\mathcal{I}_\lambda(X, Y), \mathfrak{i}_\lambda)$
(`Proposition 2.2`). -/
noncomputable abbrev RightExtension (I_XE : TauCeti.OperatorGauge 𝕜 X E) :=
  (rightExtensionGauge ι X Y I_XE).Carrier

/-- Finiteness characterization of `rightExtensionGauge`: when `I_XE.Carrier`, `E`, `X`, and `Y`
are Banach spaces, `rightExtensionGauge ι X Y I_XE T < ∞` iff `I_XE (S.comp T) < ∞` for every
`S : Y →L[𝕜] E` (by the Closed Graph Theorem). -/
theorem rightExtensionGauge_lt_top_iff [CompleteSpace E]
    {I_XE : TauCeti.OperatorGauge 𝕜 X E} [CompleteSpace I_XE.Carrier] (T : X →L[𝕜] Y) :
    rightExtensionGauge ι X Y I_XE T < ∞ ↔ ∀ S : Y →L[𝕜] E, I_XE (S.comp T) < ∞ := by
  refine ⟨fun hlt S ↦ ?_, fun hS ↦ ?_⟩
  · rcases eq_or_ne S 0 with rfl | hS0
    · simp
    · have hSpos : 0 < ‖S‖ := norm_pos_iff.2 hS0
      let U : Y →L[𝕜] E := ((‖S‖⁻¹ : ℝ) : 𝕜) • S
      have hU_mem : U ∈ Metric.closedBall (0 : Y →L[𝕜] E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.2 hSpos.le), inv_mul_cancel₀ hSpos.ne']
      have hUT_lt : I_XE (U.comp T) < ∞ :=
        (le_iSup (fun R : Metric.closedBall (0 : Y →L[𝕜] E) 1 ↦ I_XE (R.1.comp T))
          ⟨U, hU_mem⟩).trans_lt hlt
      have hST_eq : S.comp T = (‖S‖ : 𝕜) • U.comp T :=
        ContinuousLinearMap.ext fun x ↦ by
          simp only [U, ContinuousLinearMap.comp_apply, smul_apply, smul_smul,
            ← map_mul, mul_inv_cancel₀ hSpos.ne', map_one, one_smul]
      rw [hST_eq, I_XE.map_smul]
      exact ENNReal.mul_lt_top eNorm_lt_top hUT_lt
  · let L : (Y →L[𝕜] E) →ₗ[𝕜] I_XE.Carrier :=
      { toFun S := ⟨S.comp T, OperatorGauge.mem_finiteSubmodule.2 (hS S)⟩
        map_add' S₁ S₂ := OperatorGauge.Carrier.ext (ContinuousLinearMap.ext fun x ↦ by
          change ((S₁ + S₂).comp T) x = (S₁.comp T + S₂.comp T) x; simp)
        map_smul' c S := OperatorGauge.Carrier.ext (ContinuousLinearMap.ext fun x ↦ by
          change ((c • S).comp T) x = (c • S.comp T) x; simp) }
    let Φ : (Y →L[𝕜] E) →L[𝕜] I_XE.Carrier :=
      ContinuousLinearMap.ofSeqClosedGraph (g := L) fun s S Z hsS hsZ ↦ by
        apply OperatorGauge.Carrier.ext
        have hZ_op : Tendsto (fun n ↦ (L (s n)).toContinuousLinearMap) atTop
            (𝓝 Z.toContinuousLinearMap) := by
          simpa only [Function.comp_def, OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
            ((OperatorGauge.Carrier.toContinuousLinearMapL I_XE).continuous.tendsto Z).comp hsZ
        have hS_op : Tendsto (fun n ↦ (L (s n)).toContinuousLinearMap) atTop (𝓝 (S.comp T)) := by
          have hfn : (fun n ↦ (L (s n)).toContinuousLinearMap) = fun n ↦ (s n).comp T := rfl
          rw [hfn]
          simpa only [Function.comp_def, ContinuousLinearMap.flip_apply,
            ContinuousLinearMap.compL_apply] using
            (((ContinuousLinearMap.compL 𝕜 X Y E).flip T).continuous.tendsto S).comp hsS
        exact tendsto_nhds_unique hZ_op hS_op
    have htop : ENNReal.ofReal ‖Φ‖ < ∞ := ENNReal.ofReal_lt_top
    rw [rightExtensionGauge_apply]
    refine (iSup_le fun S ↦ ?_).trans_lt htop
    have hS1 : ‖S.1‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using S.2
    have hnorm_le : ‖L S.1‖ ≤ ‖Φ‖ :=
      (Φ.le_opNorm S.1).trans ((mul_le_mul_of_nonneg_left hS1 (norm_nonneg Φ)).trans_eq (mul_one _))
    rw [OperatorGauge.Carrier.norm_def] at hnorm_le
    have hltS : I_XE (S.1.comp T) < ∞ := hS S.1
    rw [← ENNReal.ofReal_toReal hltS.ne]
    exact ENNReal.ofReal_le_ofReal hnorm_le

/-- Membership characterization for `rightExtensionOperators`. -/
theorem mem_rightExtensionOperators_iff [CompleteSpace E]
    {I_XE : TauCeti.OperatorGauge 𝕜 X E} [CompleteSpace I_XE.Carrier] {T : X →L[𝕜] Y} :
    T ∈ rightExtensionOperators ι X Y I_XE ↔ ∀ S : Y →L[𝕜] E, I_XE (S.comp T) < ∞ :=
  (OperatorGauge.mem_finiteSubmodule).trans (rightExtensionGauge_lt_top_iff ι X Y T)

/-- Definitional unfolding of the norm on `RightExtension ι X Y I_XE`. -/
theorem norm_rightExtension_def (I_XE : TauCeti.OperatorGauge 𝕜 X E)
    (T : RightExtension ι X Y I_XE) :
    ‖T‖ = (rightExtensionGauge ι X Y I_XE T.toContinuousLinearMap).toReal :=
  OperatorGauge.Carrier.norm_def T

/-- Supremum formula $\mathfrak{i}_\lambda(T) = \sup_{S \in B_{\mathcal{L}(Y, \lambda)}}
\mathfrak{i}(ST)$ (`Proposition 2.2`). -/
theorem norm_rightExtension_eq_sSup (I_XE : TauCeti.OperatorGauge 𝕜 X E)
    (T : RightExtension ι X Y I_XE) :
    ‖T‖ = sSup {(I_XE (S.comp T.toContinuousLinearMap)).toReal |
      S ∈ Metric.closedBall (0 : Y →L[𝕜] E) 1} := by
  let Sset : Set ℝ := {(I_XE (S.comp T.toContinuousLinearMap)).toReal |
    S ∈ Metric.closedBall (0 : Y →L[𝕜] E) 1}
  have hS_ne : Sset.Nonempty := ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by simp⟩
  have hS_ub : ∀ r ∈ Sset, r ≤ ‖T‖ := by
    rintro _ ⟨S, hS, rfl⟩
    have hle : I_XE (S.comp T.toContinuousLinearMap) ≤
        rightExtensionGauge ι X Y I_XE T.toContinuousLinearMap := by
      rw [rightExtensionGauge_apply]
      exact le_iSup (fun R : Metric.closedBall (0 : Y →L[𝕜] E) 1 ↦
        I_XE (R.1.comp T.toContinuousLinearMap)) ⟨S, hS⟩
    rw [norm_rightExtension_def]
    exact ENNReal.toReal_mono T.gauge_lt_top.ne hle
  refine le_antisymm ?_ (csSup_le hS_ne hS_ub)
  have hle_top : rightExtensionGauge ι X Y I_XE T.toContinuousLinearMap ≤
      ENNReal.ofReal (sSup Sset) := by
    rw [rightExtensionGauge_apply]
    refine iSup_le fun S ↦ ?_
    have hltS : I_XE (S.1.comp T.toContinuousLinearMap) < ∞ :=
      (le_iSup (fun R : Metric.closedBall (0 : Y →L[𝕜] E) 1 ↦
        I_XE (R.1.comp T.toContinuousLinearMap)) S).trans_lt T.gauge_lt_top
    rw [← ENNReal.ofReal_toReal hltS.ne]
    exact ENNReal.ofReal_le_ofReal (le_csSup ⟨‖T‖, hS_ub⟩ ⟨S.1, S.2, rfl⟩)
  rw [norm_rightExtension_def, ← ENNReal.toReal_ofReal (Real.sSup_nonneg <| by
    rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_top

/-- Lower semicontinuity of `rightExtensionGauge` when `I_XE` is lower semicontinuous
(`Proposition 2.2`). -/
theorem lowerSemicontinuous_rightExtensionGauge {I_XE : TauCeti.OperatorGauge 𝕜 X E}
    (hLSC : LowerSemicontinuous I_XE) :
    LowerSemicontinuous (rightExtensionGauge ι X Y I_XE) := by
  have heq : ⇑(rightExtensionGauge ι X Y I_XE) =
      fun T : X →L[𝕜] Y ↦ ⨆ S : Metric.closedBall (0 : Y →L[𝕜] E) 1, I_XE (S.1.comp T) :=
    rfl
  rw [heq]
  refine lowerSemicontinuous_iSup fun S ↦ hLSC.comp ?_
  exact (ContinuousLinearMap.compL 𝕜 X Y E S.1).continuous

private theorem enorm_comp_le_rightExtensionGauge (I_XE : TauCeti.OperatorGauge 𝕜 X E)
    (S : Y →L[𝕜] E) (T : X →L[𝕜] Y) :
    I_XE (S.comp T) ≤ ‖S‖ₑ * rightExtensionGauge ι X Y I_XE T := by
  rcases eq_or_ne S 0 with rfl | hS0
  · simp
  · have hSpos : 0 < ‖S‖ := norm_pos_iff.2 hS0
    let U : Y →L[𝕜] E := ((‖S‖⁻¹ : ℝ) : 𝕜) • S
    have hU_mem : U ∈ Metric.closedBall (0 : Y →L[𝕜] E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.2 hSpos.le), inv_mul_cancel₀ hSpos.ne']
    have hST_eq : S.comp T = (‖S‖ : 𝕜) • U.comp T :=
      ContinuousLinearMap.ext fun x ↦ by
        simp only [U, ContinuousLinearMap.comp_apply, smul_apply, smul_smul,
          ← map_mul, mul_inv_cancel₀ hSpos.ne', map_one, one_smul]
    rw [hST_eq, I_XE.map_smul, ← ofReal_norm ((‖S‖ : 𝕜)), RCLike.norm_ofReal,
      abs_of_nonneg hSpos.le, ofReal_norm]
    gcongr
    exact le_iSup (fun R : Metric.closedBall (0 : Y →L[𝕜] E) 1 ↦ I_XE (R.1.comp T)) ⟨U, hU_mem⟩

/-- `RightExtension ι X Y I_XE` is a Banach space under `rightExtensionGauge`
(`Proposition 2.2`). -/
noncomputable instance instCompleteSpaceRightExtension [CompleteSpace E]
    [CompleteSpace Y] {I_XE : TauCeti.OperatorGauge 𝕜 X E} [CompleteSpace I_XE.Carrier] :
    CompleteSpace (RightExtension ι X Y I_XE) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete
    ((OperatorGauge.Carrier.toContinuousLinearMapL
      (rightExtensionGauge ι X Y I_XE)).uniformContinuous.comp_cauchySeq hu)
  have hA' : Tendsto (fun n ↦ (u n).toContinuousLinearMap) atTop (𝓝 A) := by
    simpa only [Function.comp_def, OperatorGauge.Carrier.toContinuousLinearMapL_apply] using hA
  have hS_lt (S : Y →L[𝕜] E) (n : ℕ) : I_XE (S.comp (u n).toContinuousLinearMap) < ∞ :=
    (rightExtensionGauge_lt_top_iff ι X Y (u n).toContinuousLinearMap).1 (u n).gauge_lt_top S
  let w (S : Y →L[𝕜] E) (n : ℕ) : I_XE.Carrier :=
    ⟨S.comp (u n).toContinuousLinearMap, OperatorGauge.mem_finiteSubmodule.2 (hS_lt S n)⟩
  have hw_cauchy (S : Y →L[𝕜] E) : CauchySeq (w S) := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    rcases eq_or_ne S 0 with rfl | hS0
    · refine ⟨0, fun m _ n _ ↦ ?_⟩
      have hz : ∀ k, w 0 k = 0 := fun k ↦ OperatorGauge.Carrier.ext (ContinuousLinearMap.ext fun x ↦
        by change ((0 : Y →L[𝕜] E).comp (u k).toContinuousLinearMap) x = (0 : X →L[𝕜] E) x; simp)
      simpa only [hz, dist_self] using hε
    · have hSpos : 0 < ‖S‖ := norm_pos_iff.2 hS0
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / ‖S‖) (div_pos hε hSpos)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm, OperatorGauge.Carrier.norm_def]
      have hsub : (w S m - w S n).toContinuousLinearMap =
          S.comp (u m - u n).toContinuousLinearMap :=
        ContinuousLinearMap.ext fun x ↦ by
          change (S.comp (u m).toContinuousLinearMap - S.comp (u n).toContinuousLinearMap) x = _
          simp
      rw [hsub]
      have hle := enorm_comp_le_rightExtensionGauge ι X Y I_XE S (u m - u n).toContinuousLinearMap
      have hlt_mn : rightExtensionGauge ι X Y I_XE (u m - u n).toContinuousLinearMap <
          ENNReal.ofReal (ε / ‖S‖) := by
        have hd : ‖u m - u n‖ < ε / ‖S‖ := by simpa only [dist_eq_norm] using hN m hm n hn
        rw [norm_rightExtension_def] at hd
        rw [← ENNReal.ofReal_toReal (u m - u n).gauge_lt_top.ne]
        exact ENNReal.ofReal_lt_ofReal_iff (div_pos hε hSpos) |>.2 hd
      have hlt_prod : ‖S‖ₑ * rightExtensionGauge ι X Y I_XE (u m - u n).toContinuousLinearMap <
          ENNReal.ofReal ε := by
        calc ‖S‖ₑ * rightExtensionGauge ι X Y I_XE (u m - u n).toContinuousLinearMap
            < ‖S‖ₑ * ENNReal.ofReal (ε / ‖S‖) := by
              simpa only [mul_comm] using
                ENNReal.mul_lt_mul_left (eNorm_ne_zero.2 hS0) eNorm_ne_top hlt_mn
          _ = ENNReal.ofReal (‖S‖ * (ε / ‖S‖)) := by
              rw [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg S)]
          _ = ENNReal.ofReal ε := by rw [mul_div_cancel₀ ε hSpos.ne']
      have hlt_S : I_XE (S.comp (u m - u n).toContinuousLinearMap) < ENNReal.ofReal ε :=
        hle.trans_lt hlt_prod
      rw [← ENNReal.toReal_ofReal hε.le]
      exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt_S
  choose Z hZ using fun S ↦ cauchySeq_tendsto_of_complete (hw_cauchy S)
  have hZ_eq (S : Y →L[𝕜] E) : (Z S).toContinuousLinearMap = S.comp A := by
    have h1 : Tendsto (fun n ↦ (w S n).toContinuousLinearMap) atTop
        (𝓝 (Z S).toContinuousLinearMap) := by
      simpa only [Function.comp_def, OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
        ((OperatorGauge.Carrier.toContinuousLinearMapL I_XE).continuous.tendsto (Z S)).comp (hZ S)
    have h2 : Tendsto (fun n ↦ (w S n).toContinuousLinearMap) atTop (𝓝 (S.comp A)) := by
      simpa only [Function.comp_def, ContinuousLinearMap.compL_apply] using
        ((ContinuousLinearMap.compL 𝕜 X Y E S).continuous.tendsto A).comp hA'
    exact tendsto_nhds_unique h1 h2
  have hAmem : A ∈ rightExtensionOperators ι X Y I_XE :=
    (mem_rightExtensionOperators_iff ι X Y).2 fun S ↦ by
      rw [← hZ_eq S]; exact (Z S).gauge_lt_top
  let T : RightExtension ι X Y I_XE :=
    ⟨A, OperatorGauge.mem_finiteSubmodule.2
      ((OperatorGauge.mem_finiteSubmodule).1 hAmem)⟩
  refine ⟨T, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩; rw [dist_eq_norm, norm_rightExtension_def]
  have hle_half : rightExtensionGauge ι X Y I_XE (u m - T).toContinuousLinearMap ≤
      ENNReal.ofReal (ε / 2) := by
    rw [rightExtensionGauge_apply]; refine iSup_le fun S ↦ ?_
    have hS1 : ‖S.1‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using S.2
    have hsub_eq : S.1.comp (u m - T).toContinuousLinearMap =
        (w S.1 m - Z S.1).toContinuousLinearMap :=
      ContinuousLinearMap.ext fun x ↦ by
        change S.1 ((u m).toContinuousLinearMap x - A x) =
          S.1 ((u m).toContinuousLinearMap x) - (Z S.1).toContinuousLinearMap x
        rw [hZ_eq S.1, ContinuousLinearMap.comp_apply, map_sub]
    have hnorm_lim : Tendsto (fun n ↦ ‖w S.1 m - w S.1 n‖) atTop (𝓝 ‖w S.1 m - Z S.1‖) :=
      (tendsto_const_nhds.sub (hZ S.1)).norm
    have hle_eps : ‖w S.1 m - Z S.1‖ ≤ ε / 2 := by
      refine le_of_tendsto hnorm_lim (eventually_ge_atTop N |>.mono fun n hn ↦ ?_)
      have hsub_mn : (w S.1 m - w S.1 n).toContinuousLinearMap =
          S.1.comp (u m - u n).toContinuousLinearMap :=
        ContinuousLinearMap.ext fun x ↦ by
          change S.1 ((u m).toContinuousLinearMap x) - S.1 ((u n).toContinuousLinearMap x) = _
          simp
      rw [OperatorGauge.Carrier.norm_def, hsub_mn]
      have hmn := enorm_comp_le_rightExtensionGauge ι X Y I_XE S.1 (u m - u n).toContinuousLinearMap
      have hdist : rightExtensionGauge ι X Y I_XE (u m - u n).toContinuousLinearMap ≤
          ENNReal.ofReal (ε / 2) := by
        have hd : ‖u m - u n‖ < ε / 2 := by simpa only [dist_eq_norm] using hN m hm n hn
        rw [norm_rightExtension_def] at hd
        rw [← ENNReal.ofReal_toReal (u m - u n).gauge_lt_top.ne]
        exact ENNReal.ofReal_le_ofReal hd.le
      have hS_enorm : ‖S.1‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hS1
      have hlt_top : I_XE (S.1.comp (u m - u n).toContinuousLinearMap) ≤ ENNReal.ofReal (ε / 2) :=
        hmn.trans (by
          calc ‖S.1‖ₑ * rightExtensionGauge ι X Y I_XE (u m - u n).toContinuousLinearMap
              ≤ 1 * ENNReal.ofReal (ε / 2) := by gcongr
            _ = ENNReal.ofReal (ε / 2) := one_mul _)
      rw [← ENNReal.toReal_ofReal (half_pos hε).le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt_top
    rw [hsub_eq, ← ENNReal.ofReal_toReal (w S.1 m - Z S.1).gauge_lt_top.ne,
      ← OperatorGauge.Carrier.norm_def]
    exact ENNReal.ofReal_le_ofReal hle_eps
  have hreal_le :
      (rightExtensionGauge ι X Y I_XE (u m - T).toContinuousLinearMap).toReal ≤ ε / 2 := by
    rw [← ENNReal.toReal_ofReal (half_pos hε).le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_half
  exact hreal_le.trans_lt (half_lt_self hε)

/-- Left composition with a bounded operator preserves `rightExtensionGauge` up to operator norm. -/
theorem rightExtensionGauge_comp_left_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (I_XE : TauCeti.OperatorGauge 𝕜 X E) (U : Y →L[𝕜] Z) (T : X →L[𝕜] Y) :
    rightExtensionGauge ι X Z I_XE (U.comp T) ≤ rightExtensionGauge ι X Y I_XE T * ‖U‖ₑ := by
  rcases eq_or_ne U 0 with rfl | hU0
  · simp [rightExtensionGauge_apply]
  · have hUpos : 0 < ‖U‖ := norm_pos_iff.2 hU0
    rw [rightExtensionGauge_apply, rightExtensionGauge_apply, ENNReal.iSup_mul]
    refine iSup_le fun S ↦ ?_
    have hS1 : ‖S.1‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using S.2
    let R : Y →L[𝕜] E := ((‖U‖⁻¹ : ℝ) : 𝕜) • S.1.comp U
    have hR_mem : R ∈ Metric.closedBall (0 : Y →L[𝕜] E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.2 hUpos.le)]
      calc ‖U‖⁻¹ * ‖S.1.comp U‖ ≤ ‖U‖⁻¹ * (‖S.1‖ * ‖U‖) :=
            mul_le_mul_of_nonneg_left (S.1.opNorm_comp_le U) (inv_nonneg.2 hUpos.le)
        _ ≤ ‖U‖⁻¹ * (1 * ‖U‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS1 (norm_nonneg U))
              (inv_nonneg.2 hUpos.le)
        _ = 1 := by rw [one_mul, inv_mul_cancel₀ hUpos.ne']
    have hcomp : S.1.comp (U.comp T) = (‖U‖ : 𝕜) • R.comp T :=
      ContinuousLinearMap.ext fun x ↦ by
        simp only [R, ContinuousLinearMap.comp_apply, smul_apply, smul_smul,
          ← map_mul, mul_inv_cancel₀ hUpos.ne', map_one, one_smul]
    rw [hcomp, I_XE.map_smul, ← ofReal_norm ((‖U‖ : 𝕜)), RCLike.norm_ofReal,
      abs_of_nonneg hUpos.le, ofReal_norm, mul_comm]
    exact le_iSup (fun Q : Metric.closedBall (0 : Y →L[𝕜] E) 1 ↦ I_XE (Q.1.comp T) * ‖U‖ₑ)
      ⟨R, hR_mem⟩

/-- Left ideal property for `rightExtensionOperators` (`Proposition 2.2`). -/
theorem comp_left_mem_rightExtensionOperators
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {I_XE : TauCeti.OperatorGauge 𝕜 X E}
    (U : Y →L[𝕜] Z) {T : X →L[𝕜] Y} (hT : T ∈ rightExtensionOperators ι X Y I_XE) :
    U.comp T ∈ rightExtensionOperators ι X Z I_XE :=
  (OperatorGauge.mem_finiteSubmodule).2
    ((rightExtensionGauge_comp_left_le ι X Y I_XE U T).trans_lt
      (ENNReal.mul_lt_top ((OperatorGauge.mem_finiteSubmodule).1 hT) eNorm_lt_top))

/-- Right composition with a bounded operator preserves `rightExtensionGauge` whenever the base
ideal satisfies the right-composition bound (`Proposition 2.2`). -/
theorem rightExtensionGauge_comp_right_le {X₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    (I_XE : TauCeti.OperatorGauge 𝕜 X E) (I_X₀E : TauCeti.OperatorGauge 𝕜 X₀ E)
    (hright : ∀ (R : X →L[𝕜] E) (V : X₀ →L[𝕜] X), I_X₀E (R.comp V) ≤ I_XE R * ‖V‖ₑ)
    (T : X →L[𝕜] Y) (V : X₀ →L[𝕜] X) :
    rightExtensionGauge ι X₀ Y I_X₀E (T.comp V) ≤ rightExtensionGauge ι X Y I_XE T * ‖V‖ₑ := by
  rw [rightExtensionGauge_apply, rightExtensionGauge_apply, ENNReal.iSup_mul]
  refine iSup_le fun S ↦ ?_
  have hcomp : S.1.comp (T.comp V) = (S.1.comp T).comp V :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [hcomp]
  exact (hright (S.1.comp T) V).trans
    (le_iSup (fun R : Metric.closedBall (0 : Y →L[𝕜] E) 1 ↦ I_XE (R.1.comp T) * ‖V‖ₑ) S)

/-- Right ideal property for `rightExtensionOperators` (`Proposition 2.2`). -/
theorem comp_right_mem_rightExtensionOperators
    {X₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    {I_XE : TauCeti.OperatorGauge 𝕜 X E} {I_X₀E : TauCeti.OperatorGauge 𝕜 X₀ E}
    (hright : ∀ (R : X →L[𝕜] E) (V : X₀ →L[𝕜] X), I_X₀E (R.comp V) ≤ I_XE R * ‖V‖ₑ)
    {T : X →L[𝕜] Y} (hT : T ∈ rightExtensionOperators ι X Y I_XE) (V : X₀ →L[𝕜] X) :
    T.comp V ∈ rightExtensionOperators ι X₀ Y I_X₀E :=
  (OperatorGauge.mem_finiteSubmodule).2
    ((rightExtensionGauge_comp_right_le ι X Y I_XE I_X₀E hright T V).trans_lt
      (ENNReal.mul_lt_top ((OperatorGauge.mem_finiteSubmodule).1 hT) eNorm_lt_top))

/-- Identity calibration $\mathfrak{i}_\lambda(\mathrm{id}_{\mathbb{K}}) = 1$ when
$\mathfrak{i}(S) \le \|S\| \mathfrak{i}(\mathrm{id}_{\mathbb{K}})$ and
$\mathfrak{i}(\mathrm{id}_{\mathbb{K}}) = 1$ (`Proposition 2.2`). -/
theorem norm_id_base_field_rightExtension (I_𝕜E : TauCeti.OperatorGauge 𝕜 𝕜 E)
    (I_𝕜𝕜 : TauCeti.OperatorGauge 𝕜 𝕜 𝕜)
    (hleft : ∀ (U : 𝕜 →L[𝕜] E) (R : 𝕜 →L[𝕜] 𝕜), I_𝕜E (U.comp R) ≤ ‖U‖ₑ * I_𝕜𝕜 R)
    (hid : I_𝕜𝕜 (ContinuousLinearMap.id 𝕜 𝕜) = 1) :
    ContinuousLinearMap.id 𝕜 𝕜 ∈ rightExtensionOperators ι 𝕜 𝕜 I_𝕜E ∧
      rightExtensionGauge ι 𝕜 𝕜 I_𝕜E (ContinuousLinearMap.id 𝕜 𝕜) = 1 := by
  have hle : rightExtensionGauge ι 𝕜 𝕜 I_𝕜E (ContinuousLinearMap.id 𝕜 𝕜) ≤ 1 := by
    rw [rightExtensionGauge_apply]
    refine iSup_le fun S ↦ ?_
    have hS1 : ‖S.1‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using S.2
    have hSenorm : ‖S.1‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hS1
    calc I_𝕜E (S.1.comp (ContinuousLinearMap.id 𝕜 𝕜))
        ≤ ‖S.1‖ₑ * I_𝕜𝕜 (ContinuousLinearMap.id 𝕜 𝕜) := hleft S.1 (ContinuousLinearMap.id 𝕜 𝕜)
      _ ≤ 1 * 1 := by gcongr; exact hid.le
      _ = 1 := mul_one 1
  refine ⟨(OperatorGauge.mem_finiteSubmodule).2 (hle.trans_lt ENNReal.one_lt_top),
    le_antisymm hle ?_⟩
  have hge := (rightExtensionGauge ι 𝕜 𝕜 I_𝕜E).enorm_le (ContinuousLinearMap.id 𝕜 𝕜)
  rwa [← ofReal_norm, ContinuousLinearMap.norm_id, ENNReal.ofReal_one] at hge

end RightExtension

private lemma akPrefixProj_bound {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (hAK : IsAKSpace ι) (hMono : IsMonotoneSeqNorm ι) (N : ℕ) (e : E) :
    ‖∑ k ∈ Finset.range N, ι e k • hAK.unitVec k‖ ≤ 1 * ‖e‖ := by
  rw [one_mul]
  refine hMono.norm_le_of_forall_le fun j ↦ ?_
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hAK.apply_unitVec, smul_eq_mul]
  by_cases hj : j < N
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; rw [unitSeq_ne hkj.symm, mul_zero]
    · intro hm; exact (hm (Finset.mem_range.2 hj)).elim
  · rw [Finset.sum_eq_zero]
    · simp
    · intro k hk; have := Finset.mem_range.1 hk; rw [unitSeq_ne (by omega), mul_zero]

private noncomputable def akPrefixProjCLM {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (hAK : IsAKSpace ι) (hMono : IsMonotoneSeqNorm ι) (N : ℕ) :
    E →L[𝕜] E :=
  let L : E →ₗ[𝕜] E :=
    { toFun e := ∑ k ∈ Finset.range N, ι e k • hAK.unitVec k
      map_add' e₁ e₂ := by simp [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' c e := by simp [map_smul, smul_smul, Finset.smul_sum] }
  L.mkContinuous 1 (akPrefixProj_bound ι hAK hMono N)

private lemma akPrefixProjCLM_norm_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (hAK : IsAKSpace ι) (hMono : IsMonotoneSeqNorm ι) (N : ℕ) :
    ‖akPrefixProjCLM ι hAK hMono N‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (akPrefixProj_bound ι hAK hMono N)

private theorem tendsto_finset_sum_weak {ι₀ α : Type*} {l : Filter α} (s : Finset ι₀)
    (f : ι₀ → α → ℝ) (g : ι₀ → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section Maximal
universe uK uE uX uY

/-- Maximality transfer for right extensions (`Proposition 2.2`): when `(E, ι)` is a normal AK-BK
space with monotone norm and `(I, i)` is maximal (every operator whose finite-rank compositions are
uniformly bounded belongs to `I`), `(I_λ, i_λ)` is also maximal. -/
theorem rightExtension_maximal {𝕜 : Type uK} {E : Type uE} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (ι : E →ₗ[𝕜] (ℕ → 𝕜))
    [Fact (HasFinSpanSeq ι)]
    (hAK : IsAKSpace ι) (hMono : IsMonotoneSeqNorm ι)
    (I : ∀ (A : Type uX) (B : Type uE) [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B], TauCeti.OperatorGauge 𝕜 A B)
    (I_sub : ∀ (A B : Type uK) [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B], TauCeti.OperatorGauge 𝕜 A B)
    (I_ext : ∀ (A : Type uK) (B : Type uE) [NormedAddCommGroup A] [NormedSpace 𝕜 A]
      [CompleteSpace A] [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B],
      TauCeti.OperatorGauge 𝕜 A B)
    (hI_lsc : ∀ (A : Type uX) (B : Type uE) [NormedAddCommGroup A] [NormedSpace 𝕜 A]
      [CompleteSpace A] [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B],
      LowerSemicontinuous (I A B))
    (hI_sub_lsc : ∀ (A B : Type uK) [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B],
      LowerSemicontinuous (I_sub A B))
    (hI_left : ∀ {A : Type uK} {B : Type uE} {Z : Type uK}
      [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
      [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
      (U : B →L[𝕜] Z) (R : A →L[𝕜] B), I_sub A Z (U.comp R) ≤ ‖U‖ₑ * I_ext A B R)
    (hI_max : ∀ {A : Type uX} {B : Type uE} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
      [CompleteSpace A] [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
      (R : A →L[𝕜] B),
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ (A₀ B₀ : Type uK) [NormedAddCommGroup A₀] [NormedSpace 𝕜 A₀] [CompleteSpace A₀]
          [NormedAddCommGroup B₀] [NormedSpace 𝕜 B₀] [CompleteSpace B₀]
          (U : A₀ →L[𝕜] A) (V : B →L[𝕜] B₀),
          FiniteDimensional 𝕜 (LinearMap.range U.toLinearMap) →
          FiniteDimensional 𝕜 (LinearMap.range V.toLinearMap) →
          ‖U‖ ≤ 1 → ‖V‖ ≤ 1 →
          I_sub A₀ B₀ (V.comp (R.comp U)) ≤ ENNReal.ofReal C) →
      R ∈ (I A B).finiteSubmodule)
    {X : Type uX} {Y : Type uY} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y)
    (hmax : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (X₀ : Type uK) (Y₀ : Type uE) [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
        [CompleteSpace X₀] [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]
        (B : X₀ →L[𝕜] X) (A : Y →L[𝕜] Y₀),
        FiniteDimensional 𝕜 (LinearMap.range B.toLinearMap) →
        FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap) →
        ‖B‖ ≤ 1 → ‖A‖ ≤ 1 →
        rightExtensionGauge ι X₀ Y₀ (I_ext X₀ E) (A.comp (T.comp B)) ≤ ENNReal.ofReal C) :
    T ∈ rightExtensionOperators ι X Y (I X E) := by
  classical
  have : CompleteSpace (I X E).Carrier :=
    (I X E).completeSpace_carrier_of_lowerSemicontinuous (hI_lsc X E)
  obtain ⟨C, hC0, hfin_op⟩ := hmax
  rw [mem_rightExtensionOperators_iff ι X Y]
  intro S
  rw [← OperatorGauge.mem_finiteSubmodule]
  rcases eq_or_ne S 0 with rfl | hS0
  · simp
  · have hSpos : 0 < ‖S‖ := norm_pos_iff.2 hS0
    refine hI_max (S.comp T) ⟨C * ‖S‖, by positivity,
      fun X₀ Y₀ _ _ _ _ _ _ B A hB_fin hA_fin hB1 hA1 ↦ ?_⟩
    have hA_enorm : ‖A‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hA1
    have happrox_le (N : ℕ) :
        I_sub X₀ Y₀ (A.comp ((akPrefixProjCLM ι hAK hMono N).comp (S.comp (T.comp B)))) ≤
          ENNReal.ofReal (C * ‖S‖) := by
      let PN : E →L[𝕜] E := akPrefixProjCLM ι hAK hMono N
      have hPN1 : ‖PN‖ ≤ 1 := akPrefixProjCLM_norm_le ι hAK hMono N
      let AN : Y →L[𝕜] E := ((‖S‖⁻¹ : ℝ) : 𝕜) • PN.comp S
      have hAN_fin : FiniteDimensional 𝕜 (LinearMap.range AN.toLinearMap) := by
        have hle : LinearMap.range AN.toLinearMap ≤
            Submodule.span 𝕜 (Set.range fun k : Fin N ↦ hAK.unitVec k.1) := by
          rintro _ ⟨y, rfl⟩
          change ((‖S‖⁻¹ : ℝ) : 𝕜) • ∑ k ∈ Finset.range N, ι (S y) k • hAK.unitVec k ∈ _
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk ↦ ?_)
          exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨⟨k, Finset.mem_range.1 hk⟩, rfl⟩)
        have : FiniteDimensional 𝕜
            (Submodule.span 𝕜 (Set.range fun k : Fin N ↦ hAK.unitVec k.1)) :=
          FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
        exact Submodule.finiteDimensional_of_le hle
      have hAN1 : ‖AN‖ ≤ 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hSpos.le)]
        calc ‖S‖⁻¹ * ‖PN.comp S‖ ≤ ‖S‖⁻¹ * (‖PN‖ * ‖S‖) :=
              mul_le_mul_of_nonneg_left (PN.opNorm_comp_le S) (inv_nonneg.2 hSpos.le)
          _ ≤ ‖S‖⁻¹ * (1 * ‖S‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPN1 hSpos.le)
                (inv_nonneg.2 hSpos.le)
          _ = 1 := by rw [one_mul, inv_mul_cancel₀ hSpos.ne']
      have hgauge_N := hfin_op X₀ E B AN hB_fin hAN_fin hB1 hAN1
      have hid_mem : ContinuousLinearMap.id 𝕜 E ∈ Metric.closedBall (0 : E →L[𝕜] E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ContinuousLinearMap.norm_id_le
      have hIAN : I_ext X₀ E (AN.comp (T.comp B)) ≤ ENNReal.ofReal C := by
        rw [rightExtensionGauge_apply] at hgauge_N
        exact (le_iSup (fun Q : Metric.closedBall (0 : E →L[𝕜] E) 1 ↦
          I_ext X₀ E (Q.1.comp (AN.comp (T.comp B)))) ⟨ContinuousLinearMap.id 𝕜 E, hid_mem⟩).trans
          hgauge_N
      have hPN_eq : PN.comp (S.comp (T.comp B)) = (‖S‖ : 𝕜) • AN.comp (T.comp B) :=
        ContinuousLinearMap.ext fun x ↦ by
          simp only [AN, ContinuousLinearMap.comp_apply, smul_apply, smul_smul,
            ← map_mul, mul_inv_cancel₀ hSpos.ne', map_one, one_smul]
      have hIPN : I_ext X₀ E (PN.comp (S.comp (T.comp B))) ≤ ENNReal.ofReal (C * ‖S‖) := by
        rw [hPN_eq, (I_ext X₀ E).map_smul, ← ofReal_norm, RCLike.norm_ofReal,
          abs_of_nonneg hSpos.le, mul_comm, ENNReal.ofReal_mul hC0]
        gcongr
      calc I_sub X₀ Y₀ (A.comp (PN.comp (S.comp (T.comp B))))
          ≤ ‖A‖ₑ * I_ext X₀ E (PN.comp (S.comp (T.comp B))) := hI_left A _
        _ ≤ 1 * ENNReal.ofReal (C * ‖S‖) := by gcongr
        _ = ENNReal.ofReal (C * ‖S‖) := one_mul _
    have htendsto : Tendsto
        (fun N ↦ A.comp ((akPrefixProjCLM ι hAK hMono N).comp (S.comp (T.comp B))))
        atTop (𝓝 (A.comp ((S.comp T).comp B))) := by
      have hinner : Tendsto
          (fun N ↦ (akPrefixProjCLM ι hAK hMono N).comp (S.comp (T.comp B)))
          atTop (𝓝 (S.comp (T.comp B))) := by
        have : FiniteDimensional 𝕜 (LinearMap.range B.toLinearMap) := hB_fin
        let b := Module.finBasis 𝕜 (LinearMap.range B.toLinearMap)
        let m := Module.finrank 𝕜 (LinearMap.range B.toLinearMap)
        have hcoord_bdd : ∀ i : Fin m, ∃ Mi : ℝ, 0 ≤ Mi ∧
            ∀ x : X₀, ‖x‖ ≤ 1 → ‖b.coord i ⟨B x, ⟨x, rfl⟩⟩‖ ≤ Mi := fun i ↦ by
          let fi : LinearMap.range B.toLinearMap →L[𝕜] 𝕜 :=
            (b.coord i).toContinuousLinearMap
          refine ⟨‖fi‖ * ‖B‖, by positivity, fun x hx1 ↦ ?_⟩
          have hbx : ‖(⟨B x, ⟨x, rfl⟩⟩ : LinearMap.range B.toLinearMap)‖ ≤ ‖B‖ :=
            (B.le_opNorm x).trans ((mul_le_mul_of_nonneg_left hx1 (norm_nonneg B)).trans_eq
              (mul_one _))
          exact (fi.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbx (norm_nonneg fi))
        choose M hM0 hM using hcoord_bdd
        have hsum_tendsto : Tendsto
            (fun N ↦ ∑ i : Fin m, M i *
              ‖akPrefixProjCLM ι hAK hMono N (S (T (b i))) - S (T (b i))‖)
            atTop (𝓝 0) := by
          have hz : (0 : ℝ) = ∑ i : Fin m, M i * 0 := by simp
          rw [hz]
          refine tendsto_finset_sum_weak (Finset.univ : Finset (Fin m))
            (fun i N ↦ M i * ‖akPrefixProjCLM ι hAK hMono N (S (T (b i))) - S (T (b i))‖)
            (fun i ↦ M i * 0) fun i _ ↦ ?_
          refine Tendsto.const_mul (M i) ?_
          rw [← tendsto_iff_norm_sub_tendsto_zero]
          exact hAK.tendsto_sum_unitVec (S (T (b i)))
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hsum_tendsto
        refine ContinuousLinearMap.opNorm_le_bound _
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hM0 i) (norm_nonneg _)) fun x ↦ ?_
        rcases eq_or_ne x 0 with rfl | hx0
        · simp
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
          let u : X₀ := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
          have hu1 : ‖u‖ ≤ 1 := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hxpos.le),
              inv_mul_cancel₀ hxpos.ne']
          have hdecomp : (⟨B u, ⟨u, rfl⟩⟩ : LinearMap.range B.toLinearMap) =
              ∑ i : Fin m, b.coord i ⟨B u, ⟨u, rfl⟩⟩ • b i :=
            (b.sum_repr ⟨B u, ⟨u, rfl⟩⟩).symm
          have hBu_eq : B u = ∑ i : Fin m, b.coord i ⟨B u, ⟨u, rfl⟩⟩ • (b i : X) := by
            simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hdecomp
          have hdiff_u :
              ‖((akPrefixProjCLM ι hAK hMono N).comp (S.comp (T.comp B)) -
                S.comp (T.comp B)) u‖ ≤
              ∑ i : Fin m, M i *
                ‖akPrefixProjCLM ι hAK hMono N (S (T (b i))) - S (T (b i))‖ := by
            rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.comp_apply, hBu_eq]
            simp only [map_sum, map_smul, ← Finset.sum_sub_distrib]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [← smul_sub, norm_smul]
            exact mul_le_mul_of_nonneg_right (hM i u hu1) (norm_nonneg _)
          have hdiff_x :
              ‖((akPrefixProjCLM ι hAK hMono N).comp (S.comp (T.comp B)) -
                S.comp (T.comp B)) x‖ =
              ‖x‖ * ‖((akPrefixProjCLM ι hAK hMono N).comp (S.comp (T.comp B)) -
                S.comp (T.comp B)) u‖ := by
            have hx_eq : x = (‖x‖ : 𝕜) • u := by
              dsimp only [u]
              rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hxpos.ne', RCLike.ofReal_one,
                one_smul]
            conv_lhs => rw [hx_eq, map_smul, norm_smul, RCLike.norm_ofReal,
              abs_of_nonneg hxpos.le]
          rw [hdiff_x, mul_comm]
          exact mul_le_mul_of_nonneg_right hdiff_u hxpos.le
      have hcomp_eq : A.comp ((S.comp T).comp B) = A.comp (S.comp (T.comp B)) :=
        ContinuousLinearMap.ext fun _ ↦ rfl
      rw [hcomp_eq]
      exact (ContinuousLinearMap.compL 𝕜 X₀ E Y₀ A).continuous.tendsto _ |>.comp hinner
    exact ((hI_sub_lsc X₀ Y₀).isClosed_preimage (ENNReal.ofReal (C * ‖S‖))).mem_of_tendsto
      htendsto (Eventually.of_forall happrox_le)

end Maximal

/-! ### Section 2: Weakly Mid $\lambda$-Summing Operators $W_\lambda^{\mathrm{mid}}(X, Y)$ -/

section WeakMidSumming

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- Predicate expressing that `T : X →L[𝕜] Y` maps every `x : WeakSeqSpace ι X` into
$\lambda^{\mathrm{mid}}(Y)$ (`Definition 4.5`). -/
def MapsWeakToMid (T : X →L[𝕜] Y) : Prop :=
  ∀ (x : WeakSeqSpace ι X) (F : WeakStarSeqSpace ι Y),
    (fun n ↦ (‖F.evalCLM (T (x.toSeq n))‖ : 𝕜)) ∈ Set.range ι

/-- Equivalence between `MapsWeakToMid ι T` and `∀ S : Y →L[𝕜] E, S.comp T ∈ Π_λ(X, E)`
(`Proposition 4.6`). -/
theorem mapsWeakToMid_iff_forall_comp_absSumming (T : X →L[𝕜] Y) :
    MapsWeakToMid ι T ↔ ∀ S : Y →L[𝕜] E, S.comp T ∈ absSummingOperators ι X E := by
  refine ⟨fun hT S ↦ ?_, fun hS x F ↦ ?_⟩
  · rw [mem_absSummingOperators_iff]
    intro x
    let F : WeakStarSeqSpace ι Y := (weakStarSeqSpaceEquivCLM ι Y).symm S
    have hF_eval : F.evalCLM = S := by
      rw [← weakStarSeqSpaceEquivCLM_apply ι Y F]
      exact (weakStarSeqSpaceEquivCLM ι Y).apply_symm_apply S
    simpa only [ContinuousLinearMap.comp_apply, hF_eval] using hT x F
  · have hmem := (mem_absSummingOperators_iff ι X E).1 (hS F.evalCLM) x
    simpa only [ContinuousLinearMap.comp_apply] using hmem

variable (X Y) in
/-- The weakly mid $\lambda$-summing operator gauge $w_\lambda^{\mathrm{mid}}$ on `X →L[𝕜] Y`
(`Definition 4.5`, `Proposition 4.7`). -/
noncomputable def weakMidSummingGauge : TauCeti.OperatorGauge 𝕜 X Y :=
  rightExtensionGauge ι X Y (absSummingGauge ι X E)

variable (X Y) in
omit [CompleteSpace Y] in
/-- Definitional supremum formula for `weakMidSummingGauge`. -/
theorem weakMidSummingGauge_apply (T : X →L[𝕜] Y) :
    weakMidSummingGauge ι X Y T =
      ⨆ S : Metric.closedBall (0 : Y →L[𝕜] E) 1, absSummingGauge ι X E (S.1.comp T) := by
  rfl

variable (X Y) in
/-- The submodule $W_\lambda^{\mathrm{mid}}(X, Y)$ of weakly mid $\lambda$-summing operators in
`X →L[𝕜] Y` (`Definition 4.5`). -/
noncomputable def weakMidSummingOperators : Submodule 𝕜 (X →L[𝕜] Y) :=
  rightExtensionOperators ι X Y (absSummingGauge ι X E)

variable (X Y) in
/-- The Banach space $(W_\lambda^{\mathrm{mid}}(X, Y), w_\lambda^{\mathrm{mid}})$ of weakly mid
$\lambda$-summing operators (`Proposition 4.7`). -/
noncomputable abbrev WeakMidSumming :=
  RightExtension ι X Y (absSummingGauge ι X E)

omit [CompleteSpace Y] in
/-- Membership in `weakMidSummingOperators ι X Y` via composition with `S : Y →L[𝕜] E`
(`Proposition 4.6`). -/
theorem mem_weakMidSummingOperators_iff_comp_absSumming {T : X →L[𝕜] Y} :
    T ∈ weakMidSummingOperators ι X Y ↔
      ∀ S : Y →L[𝕜] E, S.comp T ∈ absSummingOperators ι X E := by
  rw [weakMidSummingOperators, mem_rightExtensionOperators_iff ι X Y]
  exact forall_congr' fun S ↦
    (absSummingGauge_lt_top_iff ι X E (S.comp T)).trans (mem_absSummingOperators_iff ι X E).symm

/-- Membership in `weakMidSummingOperators ι X Y` via `MapsWeakToMid` (`Definition 4.5` and
`Proposition 4.6`). -/
theorem mem_weakMidSummingOperators_iff {T : X →L[𝕜] Y} :
    T ∈ weakMidSummingOperators ι X Y ↔ MapsWeakToMid ι T :=
  (mem_weakMidSummingOperators_iff_comp_absSumming ι).trans
    (mapsWeakToMid_iff_forall_comp_absSumming ι T).symm

/-- `WeakMidSumming ι X Y` is a Banach space under `w_λ^{mid}` (`Proposition 4.7`). -/
noncomputable instance instCompleteSpaceWeakMidSumming :
    CompleteSpace (WeakMidSumming ι X Y) :=
  instCompleteSpaceRightExtension ι X Y

omit [CompleteSpace Y] in
/-- Left ideal property for `weakMidSummingOperators` (`Proposition 4.7`). -/
theorem comp_left_mem_weakMidSummingOperators {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (U : Y →L[𝕜] Z) {T : X →L[𝕜] Y}
    (hT : T ∈ weakMidSummingOperators ι X Y) :
    U.comp T ∈ weakMidSummingOperators ι X Z :=
  comp_left_mem_rightExtensionOperators ι X Y U hT

omit [CompleteSpace Y] in
/-- Right ideal property for `weakMidSummingOperators` (`Proposition 4.7`). -/
theorem comp_right_mem_weakMidSummingOperators {X₀ : Type*} [NormedAddCommGroup X₀]
    [NormedSpace 𝕜 X₀] [CompleteSpace X₀] {T : X →L[𝕜] Y}
    (hT : T ∈ weakMidSummingOperators ι X Y) (V : X₀ →L[𝕜] X) :
    T.comp V ∈ weakMidSummingOperators ι X₀ Y :=
  comp_right_mem_rightExtensionOperators ι X Y
    (absSummingGauge_comp_right_le ι X E) hT V

/-- Identity calibration $w_\lambda^{\mathrm{mid}}(\mathrm{id}_{\mathbb{K}}) = 1$
(`Proposition 4.7`). -/
theorem norm_id_base_field_weakMidSumming :
    ContinuousLinearMap.id 𝕜 𝕜 ∈ weakMidSummingOperators ι 𝕜 𝕜 ∧
      weakMidSummingGauge ι 𝕜 𝕜 (ContinuousLinearMap.id 𝕜 𝕜) = 1 := by
  have hid_abs : absSummingGauge ι 𝕜 𝕜 (ContinuousLinearMap.id 𝕜 𝕜) = 1 := by
    have h1 : (ContinuousLinearMap.id 𝕜 𝕜 : 𝕜 →L[𝕜] 𝕜) =
        (ContinuousLinearMap.id 𝕜 𝕜 : StrongDual 𝕜 𝕜).smulRight (1 : 𝕜) := by
      ext; simp
    have hle : absSummingGauge ι 𝕜 𝕜 (ContinuousLinearMap.id 𝕜 𝕜) ≤ 1 := by
      rw [h1]
      exact (absSummingGauge_smulRight_le ι 𝕜 𝕜
        (ContinuousLinearMap.id 𝕜 𝕜 : StrongDual 𝕜 𝕜) 1).trans_eq (by
          rw [← ofReal_norm, ← ofReal_norm, ContinuousLinearMap.norm_id, norm_one,
            ENNReal.ofReal_one, one_mul])
    refine le_antisymm hle ?_
    have hge := (absSummingGauge ι 𝕜 𝕜).enorm_le (ContinuousLinearMap.id 𝕜 𝕜)
    rwa [← ofReal_norm, ContinuousLinearMap.norm_id, ENNReal.ofReal_one] at hge
  exact norm_id_base_field_rightExtension ι
    (absSummingGauge ι 𝕜 E) (absSummingGauge ι 𝕜 𝕜)
    (absSummingGauge_comp_left_le ι 𝕜 𝕜) hid_abs

end WeakMidSumming

section MaximalWeakMid
universe uK uE uX uY

/-- Maximality of $(W_\lambda^{\mathrm{mid}}, w_\lambda^{\mathrm{mid}})$ (`Proposition 4.7`): if all
finite-rank contractions `B : X₀ →L[𝕜] X` and `A : Y →L[𝕜] Y₀` satisfy `w_λ^{mid}(A ∘ T ∘ B) ≤ C`,
then `T ∈ W_λ^{mid}(X, Y)`. -/
theorem weakMidSumming_maximal {𝕜 : Type uK} {E : Type uE} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (ι : E →ₗ[𝕜] (ℕ → 𝕜))
    [Fact (IsBKSpace ι)] [Fact (HasFinSpanSeq ι)]
    (hAK : IsAKSpace ι) (hPerf : IsKoethePerfect ι) [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)]
    {X : Type uX} {Y : Type uY} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y)
    (hmax : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (X₀ : Type uK) (Y₀ : Type uE) [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
        [CompleteSpace X₀] [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]
        (B : X₀ →L[𝕜] X) (A : Y →L[𝕜] Y₀),
        FiniteDimensional 𝕜 (LinearMap.range B.toLinearMap) →
        FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap) →
        ‖B‖ ≤ 1 → ‖A‖ ≤ 1 →
        weakMidSummingGauge ι X₀ Y₀ (A.comp (T.comp B)) ≤ ENNReal.ofReal C) :
    T ∈ weakMidSummingOperators ι X Y := by
  have hFatou : HasFatouSeqProperty ι :=
    hasFatouSeqProperty_of_bddAbove hAK.hasFinSpanSeq fun _ ⟨M, hM⟩ ↦
      hPerf.mem_range_of_bddAbove_partialSum hAK.isBKSpace hAK.hasFinSpanSeq
        fun N ↦ hM ⟨N, rfl⟩
  exact rightExtension_maximal ι hAK Fact.out
    (fun A B _ _ _ _ _ _ ↦ absSummingGauge ι A B)
    (fun A B _ _ _ _ _ _ ↦ absSummingGauge ι A B)
    (fun A B _ _ _ _ _ _ ↦ absSummingGauge ι A B)
    (fun A B _ _ _ _ _ _ ↦ lowerSemicontinuous_absSummingGauge ι A B hAK hFatou)
    (fun A B _ _ _ _ _ _ ↦ lowerSemicontinuous_absSummingGauge ι A B hAK hFatou)
    (fun U R ↦ absSummingGauge_comp_left_le ι _ _ U R)
    (fun R hR ↦ OperatorGauge.mem_finiteSubmodule.2 ((absSummingGauge_lt_top_iff ι _ _ R).2
      ((mem_absSummingOperators_iff ι _ _).1 (absSumming_maximal ι _ _ hAK hPerf R hR))))
    T hmax

end MaximalWeakMid

private theorem summable_mul_koetheDual {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (b : KoetheDualSpace ι) (x : E) : Summable fun n ↦ ι x n * b.toSeq n :=
  ((mem_koetheDual_iff.1 b.mem_koetheDual (ι x) ⟨x, rfl⟩).congr
    fun _ ↦ (norm_mul _ _).symm).of_norm

private noncomputable def signedPrefixKoetheDual {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (b : KoetheDualSpace ι) (a : ℕ → 𝕜) (N : ℕ) :
    KoetheDualSpace ι :=
  ∑ n ∈ Finset.range N, (if a n = 0 then 0 else (‖a n‖ : 𝕜) / a n * (‖b.toSeq n‖ : 𝕜)) •
    (hasFinSpanSeq_koetheDualSpace ι).unitVec n

private lemma signedPrefixKoetheDual_toSeq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (b : KoetheDualSpace ι) (a : ℕ → 𝕜) (N k : ℕ) :
    (signedPrefixKoetheDual ι b a N).toSeq k = if k < N then
      (if a k = 0 then 0 else (‖a k‖ : 𝕜) / a k * (‖b.toSeq k‖ : 𝕜)) else 0 := by
  rw [signedPrefixKoetheDual, ← koetheDualToSeqLM_apply]
  exact (hasFinSpanSeq_koetheDualSpace ι).apply_sum_unitVec _ N k

private lemma signedPrefixKoetheDual_norm_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] (b : KoetheDualSpace ι) (a : ℕ → 𝕜) (N : ℕ) :
    ‖signedPrefixKoetheDual ι b a N‖ ≤ ‖b‖ := by
  refine (isMonotoneSeqNorm_koetheDualSpace Fact.out).norm_le_of_forall_le fun k ↦ ?_
  rw [koetheDualToSeqLM_apply, koetheDualToSeqLM_apply, signedPrefixKoetheDual_toSeq]
  split_ifs with hk h0
  · simp
  · rw [norm_mul, norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 h0), one_mul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  · simp

section WeakMidSumming

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

omit [Fact (IsNormalSeqSpace ι)] in
private theorem isKoethePerfect_of_reflexive_ak
    (hAK : IsAKSpace ι)
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    IsKoethePerfect ι := by
  have : Fact (IsAKSpace ι) := ⟨hAK⟩
  rw [isKoethePerfect_def]
  refine Set.Subset.antisymm (fun β hβ ↦ ?_) (subset_koetheDual_koetheDual (Set.range ι))
  have hβ' : β ∈ koetheDual (Set.range (koetheDualToSeqLM ι)) := by
    rwa [range_koetheDualToSeqLM]
  let Θ := strongDualEquivKoetheDual ι
  let hSpanDual := hasFinSpanSeq_koetheDualSpace ι
  let L : KoetheDualSpace ι →ₗ[𝕜] 𝕜 :=
    { toFun b := ∑' n, b.toSeq n * β n
      map_add' b₁ b₂ := by
        simp_rw [KoetheDualSpace.toSeq_add, Pi.add_apply, add_mul]
        have h1 : Summable fun n ↦ b₁.toSeq n * β n := by
          simpa only [koetheDualToSeqLM_apply] using
            summable_mul_koetheDual (⟨β, hβ'⟩ : KoetheDualSpace (koetheDualToSeqLM ι)) b₁
        have h2 : Summable fun n ↦ b₂.toSeq n * β n := by
          simpa only [koetheDualToSeqLM_apply] using
            summable_mul_koetheDual (⟨β, hβ'⟩ : KoetheDualSpace (koetheDualToSeqLM ι)) b₂
        exact h1.tsum_add h2
      map_smul' c b := by
        simp_rw [KoetheDualSpace.toSeq_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        exact tsum_mul_left }
  let Φ : StrongDual 𝕜 (KoetheDualSpace ι) :=
    L.mkContinuous (koetheDualNorm (koetheDualToSeqLM ι) β) fun b ↦ by
      calc ‖∑' n, b.toSeq n * β n‖
          ≤ ∑' n, ‖b.toSeq n * β n‖ :=
            norm_tsum_le_tsum_norm
              (by simpa only [koetheDualToSeqLM_apply] using
                (summable_mul_koetheDual (⟨β, hβ'⟩ : KoetheDualSpace (koetheDualToSeqLM ι))
                  b).norm)
        _ = ∑' n, ‖koetheDualToSeqLM ι b n‖ * ‖β n‖ :=
            tsum_congr fun _ ↦ by rw [norm_mul, koetheDualToSeqLM_apply]
        _ ≤ ‖b‖ * koetheDualNorm (koetheDualToSeqLM ι) β :=
            sum_norm_mul_le_norm_mul_koetheDualNorm (isBKSpace_koetheDualSpace (ι := ι)) hβ' b
        _ = koetheDualNorm (koetheDualToSeqLM ι) β * ‖b‖ := mul_comm _ _
  obtain ⟨e, he⟩ := hRefl (Φ.comp Θ.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨e, funext fun k ↦ ?_⟩
  have h1 : Θ.symm (hSpanDual.unitVec k) e = ι e k := by
    rw [strongDualEquivKoetheDual_symm_apply]
    have hseq (n : ℕ) : (hSpanDual.unitVec k).toSeq n = unitSeq k n := by
      rw [← koetheDualToSeqLM_apply, hSpanDual.apply_unitVec]
    simp_rw [hseq]
    rw [tsum_eq_single k (fun n hnk ↦ by rw [unitSeq_ne hnk, mul_zero])]; simp
  have h2 : Θ.symm (hSpanDual.unitVec k) e = β k := by
    have h1' : Θ.symm (hSpanDual.unitVec k) e =
        (Φ.comp Θ.toContinuousLinearEquiv.toContinuousLinearMap)
          (Θ.symm (hSpanDual.unitVec k)) := by
      rw [← he, NormedSpace.dual_def]
    rw [h1']
    change Φ (Θ (Θ.symm (hSpanDual.unitVec k))) = β k
    rw [Θ.apply_symm_apply]
    change ∑' n, (hSpanDual.unitVec k).toSeq n * β n = β k
    have hseq (n : ℕ) : (hSpanDual.unitVec k).toSeq n = unitSeq k n := by
      rw [← koetheDualToSeqLM_apply, hSpanDual.apply_unitVec]
    simp_rw [hseq]
    rw [tsum_eq_single k (fun n hnk ↦ by rw [unitSeq_ne hnk, zero_mul])]; simp
  rw [← h1, h2]

/-- Dual-composition characterization (`Remark 4.6(3)`): for a reflexive AK-BK space `(E, ι)` with
the norm iteration property, `T ∈ W_λ^{mid}(X, Y)` iff
`ContinuousLinearMap.precomp 𝕜 (T.comp R) ∈ Π_λ(Y^*, (λ^×)^*)` for every
`R : KoetheDualSpace ι →L[𝕜] X`. -/
theorem mem_weakMidSummingOperators_iff_dual_comp_absSumming
    (hAK : IsAKSpace ι) (hNIP : HasNormIterationProp ι)
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    {T : X →L[𝕜] Y} :
    T ∈ weakMidSummingOperators ι X Y ↔
      ∀ R : KoetheDualSpace ι →L[𝕜] X,
        ContinuousLinearMap.precomp 𝕜 (T.comp R) ∈
          absSummingOperators ι (StrongDual 𝕜 Y) (StrongDual 𝕜 (KoetheDualSpace ι)) := by
  have : Fact (IsAKSpace ι) := ⟨hAK⟩
  have hPerf : IsKoethePerfect ι := isKoethePerfect_of_reflexive_ak ι hAK hRefl
  have hAK_dual : IsAKSpace (koetheDualToSeqLM ι) := koetheDual_isAKSpace_of_reflexive hRefl
  obtain ⟨c, hc_pos, hc_bidual⟩ :=
    exists_pos_mul_norm_le_koetheDualNorm_bidual (ι := ι) hPerf
  let hSpanDual := hasFinSpanSeq_koetheDualSpace ι
  have hdual_norm_eq (g : StrongDual 𝕜 Y) (R : KoetheDualSpace ι →L[𝕜] X) (e : E)
      (he : ι e = fun n ↦ g (T (R (hSpanDual.unitVec n)))) :
      ‖ContinuousLinearMap.precomp 𝕜 (T.comp R) g‖ =
        koetheDualNorm (koetheDualToSeqLM ι) (ι e) := by
    have hval (b : KoetheDualSpace ι) :
        ContinuousLinearMap.precomp 𝕜 (T.comp R) g b = ∑' n, b.toSeq n * ι e n := by
      have he_mem : ι e ∈ koetheDual (Set.range (koetheDualToSeqLM ι)) := by
        rw [range_koetheDualToSeqLM]
        exact subset_koetheDual_koetheDual (Set.range ι) ⟨e, rfl⟩
      have hlim1 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, b.toSeq n * ι e n)
          atTop (𝓝 (ContinuousLinearMap.precomp 𝕜 (T.comp R) g b)) := by
        have heq : (fun N ↦ ∑ n ∈ Finset.range N, b.toSeq n * ι e n) = fun N ↦
            ContinuousLinearMap.precomp 𝕜 (T.comp R) g
              (∑ n ∈ Finset.range N, b.toSeq n • hSpanDual.unitVec n) :=
          funext fun N ↦ by
            simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.precomp_apply,
              ContinuousLinearMap.comp_apply, congrFun he]
        rw [heq]
        exact ((ContinuousLinearMap.precomp 𝕜 (T.comp R) g).continuous.tendsto b).comp
          (by simpa only [koetheDualToSeqLM_apply] using
            hAK_dual.tendsto_section b hSpanDual.unitVec hSpanDual.apply_unitVec)
      have hlim2 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, b.toSeq n * ι e n)
          atTop (𝓝 (∑' n, b.toSeq n * ι e n)) := by
        simpa only [koetheDualToSeqLM_apply] using
          (summable_mul_koetheDual (⟨ι e, he_mem⟩ : KoetheDualSpace (koetheDualToSeqLM ι))
            b).hasSum.tendsto_sum_nat
      exact tendsto_nhds_unique hlim1 hlim2
    have he_mem : ι e ∈ koetheDual (Set.range (koetheDualToSeqLM ι)) := by
      rw [range_koetheDualToSeqLM]
      exact subset_koetheDual_koetheDual (Set.range ι) ⟨e, rfl⟩
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (koetheDualNorm_nonneg _ _) fun b ↦ ?_
      rw [hval b]
      calc ‖∑' n, b.toSeq n * ι e n‖
          ≤ ∑' n, ‖b.toSeq n * ι e n‖ :=
            norm_tsum_le_tsum_norm
              (by simpa only [koetheDualToSeqLM_apply] using
                (summable_mul_koetheDual (⟨ι e, he_mem⟩ : KoetheDualSpace (koetheDualToSeqLM ι))
                  b).norm)
        _ = ∑' n, ‖koetheDualToSeqLM ι b n‖ * ‖ι e n‖ :=
            tsum_congr fun _ ↦ by rw [norm_mul, koetheDualToSeqLM_apply]
        _ ≤ ‖b‖ * koetheDualNorm (koetheDualToSeqLM ι) (ι e) :=
            sum_norm_mul_le_norm_mul_koetheDualNorm (isBKSpace_koetheDualSpace (ι := ι)) he_mem b
        _ = koetheDualNorm (koetheDualToSeqLM ι) (ι e) * ‖b‖ := mul_comm _ _
    · refine koetheDualNorm_le_of_forall fun b hb ↦ ?_
      have hb1 : ‖b‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hb
      refine (summable_of_sum_range_le (c := ‖ContinuousLinearMap.precomp 𝕜 (T.comp R) g‖)
        (fun _ ↦ by positivity) fun N ↦ ?_).tsum_le_of_sum_range_le fun N ↦ ?_
      all_goals
        let bN := signedPrefixKoetheDual ι b (ι e) N
        have hbN_le : ‖bN‖ ≤ ‖b‖ := signedPrefixKoetheDual_norm_le ι b (ι e) N
        have hval_bN : ContinuousLinearMap.precomp 𝕜 (T.comp R) g bN =
            ((∑ n ∈ Finset.range N, ‖b.toSeq n‖ * ‖ι e n‖ : ℝ) : 𝕜) := by
          rw [hval bN, tsum_eq_sum (s := Finset.range N)]
          · simp only [RCLike.ofReal_sum, RCLike.ofReal_mul]
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [signedPrefixKoetheDual_toSeq, ite_eq_left (Finset.mem_range.1 hn)]
            by_cases h0 : ι e n = 0
            · simp [h0]
            · rw [ite_eq_right h0, mul_right_comm, div_mul_cancel₀ _ h0, mul_comm]
          · intro n hn
            have hnot : ¬ n < N := fun h ↦ hn (Finset.mem_range.2 h)
            rw [signedPrefixKoetheDual_toSeq, ite_eq_right hnot, zero_mul]
        have hnorm_bN : ∑ n ∈ Finset.range N, ‖koetheDualToSeqLM ι b n‖ * ‖ι e n‖ =
            ‖ContinuousLinearMap.precomp 𝕜 (T.comp R) g bN‖ := by
          rw [hval_bN, RCLike.norm_ofReal,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
          simp only [koetheDualToSeqLM_apply]
        rw [hnorm_bN]
        exact ((ContinuousLinearMap.precomp 𝕜 (T.comp R) g).le_opNorm bN).trans
          ((mul_le_mul_of_nonneg_left (hbN_le.trans hb1) (norm_nonneg _)).trans_eq (mul_one _))
  rw [mem_weakMidSummingOperators_iff ι]
  refine ⟨fun hT R ↦ ?_, fun hR x F ↦ ?_⟩
  · rw [mem_absSummingOperators_iff]
    intro G
    let xR : WeakSeqSpace ι X := (weakSeqSpaceEquivCLM ι X hRefl).symm R
    let F : WeakStarSeqSpace ι Y := weakSeqSpaceStrongDualEquivWeakStarSeqSpace ι Y hRefl G
    let α : StrongSeqSpace ι E := ⟨fun n ↦ F.evalCLM (T (xR.toSeq n)), hT xR F⟩
    obtain ⟨_, αT, hαT_eq, _⟩ := (hasNormIterationProp_def ι).1 hNIP α
    refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le ⟨αT.normElem, rfl⟩ fun j ↦ ?_
    have hG_eq : G.toSeq j = F.toSeq j :=
      (weakSeqSpaceStrongDualEquivWeakStarSeqSpace_apply ι Y hRefl G j).symm
    have hrow : ι (αT.toSeq j) = fun n ↦ G.toSeq j (T (R (hSpanDual.unitVec n))) :=
      funext fun n ↦ by
        rw [hαT_eq j n, WeakStarSeqSpace.ι_evalCLM, ← hG_eq,
          weakSeqSpaceEquivCLM_symm_apply_toSeq]
    rw [StrongSeqSpace.ι_normElem]; dsimp only
    rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _), hdual_norm_eq (G.toSeq j) R (αT.toSeq j) hrow]
    exact (hc_bidual (αT.toSeq j)).2
  · let R : KoetheDualSpace ι →L[𝕜] X := weakSeqSpaceEquivCLM ι X hRefl x
    let G : WeakSeqSpace ι (StrongDual 𝕜 Y) :=
      (weakSeqSpaceStrongDualEquivWeakStarSeqSpace ι Y hRefl).symm F
    have habs := (mem_absSummingOperators_iff ι _ _).1 (hR R) G
    have hrow_mem (j : ℕ) : (fun n ↦ F.toSeq j (T (x.toSeq n))) ∈ Set.range ι := by
      rw [isKoethePerfect_def] at hPerf
      rw [← hPerf, mem_koetheDual_iff]; intro β hβ
      obtain ⟨b, rfl⟩ := (range_koetheDualToSeqLM ι).symm.subset hβ
      have hG_eq : G.toSeq j = F.toSeq j :=
        weakSeqSpaceStrongDualEquivWeakStarSeqSpace_symm_apply ι Y hRefl F j
      refine summable_of_sum_range_le
        (c := ‖ContinuousLinearMap.precomp 𝕜 (T.comp R) (G.toSeq j)‖ * ‖b‖)
        (fun _ ↦ by positivity) fun N ↦ ?_
      let bN := signedPrefixKoetheDual ι b (fun n ↦ F.toSeq j (T (x.toSeq n))) N
      have hbN_le : ‖bN‖ ≤ ‖b‖ := signedPrefixKoetheDual_norm_le ι b _ N
      have hRbN : R bN = ∑ n ∈ Finset.range N, bN.toSeq n • x.toSeq n := by
        rw [weakSeqSpaceEquivCLM_apply, tsum_eq_sum (s := Finset.range N)]
        intro k hk
        have hnot : ¬ k < N := fun h ↦ hk (Finset.mem_range.2 h)
        rw [signedPrefixKoetheDual_toSeq, ite_eq_right hnot, zero_smul]
      have hval_bN : ContinuousLinearMap.precomp 𝕜 (T.comp R) (G.toSeq j) bN =
          ((∑ n ∈ Finset.range N, ‖b.toSeq n‖ * ‖F.toSeq j (T (x.toSeq n))‖ : ℝ) : 𝕜) := by
        rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, hRbN, map_sum, map_sum, hG_eq]
        simp only [map_smul, smul_eq_mul, RCLike.ofReal_sum, RCLike.ofReal_mul]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [signedPrefixKoetheDual_toSeq, ite_eq_left (Finset.mem_range.1 hn)]
        by_cases h0 : F.toSeq j (T (x.toSeq n)) = 0
        · simp [h0]
        · rw [ite_eq_right h0, mul_right_comm, div_mul_cancel₀ _ h0, mul_comm]
      have hnorm_bN : ∑ n ∈ Finset.range N,
          ‖koetheDualToSeqLM ι b n‖ * ‖F.toSeq j (T (x.toSeq n))‖ =
          ‖ContinuousLinearMap.precomp 𝕜 (T.comp R) (G.toSeq j) bN‖ := by
        rw [hval_bN, RCLike.norm_ofReal,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
        simp only [koetheDualToSeqLM_apply]
      rw [hnorm_bN]
      exact ((ContinuousLinearMap.precomp 𝕜 (T.comp R) (G.toSeq j)).le_opNorm bN).trans
        (mul_le_mul_of_nonneg_left hbN_le (norm_nonneg _))
    let y : ℕ → E := fun j ↦ (hrow_mem j).choose
    have hy_eq (j : ℕ) : ι (y j) = fun n ↦ F.toSeq j (T (x.toSeq n)) :=
      (hrow_mem j).choose_spec
    have hy_norm_mem : (fun j ↦ (‖y j‖ : 𝕜)) ∈ Set.range ι := by
      obtain ⟨e₀, he₀⟩ := habs
      refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le
        ⟨((c⁻¹ : ℝ) : 𝕜) • e₀, rfl⟩ fun j ↦ ?_
      have hrow_j : ι (y j) = fun n ↦ G.toSeq j (T (R (hSpanDual.unitVec n))) :=
        funext fun n ↦ by
          rw [congrFun (hy_eq j) n, weakSeqSpaceStrongDualEquivWeakStarSeqSpace_symm_apply]
          have hunit : R (hSpanDual.unitVec n) = x.toSeq n := by
            dsimp only [R]; rw [weakSeqSpaceEquivCLM_apply]
            have hseq (k : ℕ) : (hSpanDual.unitVec n).toSeq k = unitSeq n k := by
              rw [← koetheDualToSeqLM_apply, hSpanDual.apply_unitVec]
            simp_rw [hseq]
            rw [tsum_eq_single n (fun k hkn ↦ by rw [unitSeq_ne hkn, zero_smul])]
            simp
          rw [hunit]
      rw [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
        RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (inv_nonneg.2 hc_pos.le),
        inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm, congrFun he₀ j,
        RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        hdual_norm_eq (G.toSeq j) R (y j) hrow_j]
      exact (hc_bidual (y j)).1
    let ySeq : StrongSeqSpace ι E := ⟨y, hy_norm_mem⟩
    obtain ⟨_, yT, hyT_eq, _⟩ := (hasNormIterationProp_def ι).1 hNIP ySeq
    have hyT_F (n : ℕ) : yT.toSeq n = F.evalCLM (T (x.toSeq n)) :=
      (Fact.out : IsBKSpace ι).injective (funext fun j ↦ by
        rw [hyT_eq n j, WeakStarSeqSpace.ι_evalCLM, congrFun (hy_eq j) n])
    have heq_norm : (fun n ↦ (‖F.evalCLM (T (x.toSeq n))‖ : 𝕜)) = ι yT.normElem :=
      funext fun n ↦ by rw [StrongSeqSpace.ι_normElem]; dsimp only; rw [hyT_F n]
    rw [heq_norm]; exact ⟨yT.normElem, rfl⟩

end WeakMidSumming

/-! ### Section 3: Finite-Tuple Characterization (`Theorem 4.8`) and Dual Criterion
(`Proposition 4.9`) -/

section WeakMidFiniteAndDual

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- Forward finite-tuple inequality for `T : WeakMidSumming ι X Y` (`Theorem 4.8`):
`‖(T (v_j))_{j < n}‖_{λ^{mid}(Y)} ≤ w_λ^{mid}(T) * ‖(v_j)_{j < n}‖_{λ^w(X)}`. -/
theorem norm_ofFin_mid_le_of_weakMidSumming (T : WeakMidSumming ι X Y) {n : ℕ} (v : Fin n → X) :
    ‖MidSeqSpace.ofFin (ι := ι) (fun j ↦ T.toContinuousLinearMap (v j))‖ ≤
      ‖T‖ * ‖WeakSeqSpace.ofFin ι v‖ := by
  rw [MidSeqSpace.norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
  let S : Y →L[𝕜] E := F.evalCLM
  rcases eq_or_ne S 0 with hS0 | hSne
  · have hz : (MidSeqSpace.ofFin (ι := ι) (fun j ↦ T.toContinuousLinearMap (v j))).evalCLM F = 0 :=
      StrongSeqSpace.ext (funext fun k ↦ by
        simp only [MidSeqSpace.evalCLM_toSeq, MidSeqSpace.ofFin_toSeq, StrongSeqSpace.toSeq_zero,
          Pi.zero_apply]
        split_ifs with hk
        · exact congrFun (congrArg DFunLike.coe hS0) _
        · exact map_zero F.evalCLM)
    rw [hz, norm_zero]; positivity
  · have hSpos : 0 < ‖S‖ := norm_pos_iff.2 hSne
    let S' : Y →L[𝕜] E := ((‖S‖⁻¹ : ℝ) : 𝕜) • S
    have hS'1 : ‖S'‖ ≤ 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hSpos.le),
        inv_mul_cancel₀ hSpos.ne']
    have hS'_mem : S' ∈ Metric.closedBall (0 : Y →L[𝕜] E) 1 := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hgauge_le : absSummingGauge ι X E (S'.comp T.toContinuousLinearMap) ≤
        weakMidSummingGauge ι X Y T.toContinuousLinearMap :=
      le_iSup (fun R : Metric.closedBall (0 : Y →L[𝕜] E) 1 ↦
        absSummingGauge ι X E (R.1.comp T.toContinuousLinearMap)) ⟨S', hS'_mem⟩
    have hlt_S' : absSummingGauge ι X E (S'.comp T.toContinuousLinearMap) < ∞ :=
      hgauge_le.trans_lt T.gauge_lt_top
    let S'TAbs : AbsSumming ι X E :=
      ⟨S'.comp T.toContinuousLinearMap, OperatorGauge.mem_finiteSubmodule.2 hlt_S'⟩
    have hnorm_S'T : ‖S'TAbs‖ ≤ ‖T‖ := by
      rw [norm_absSumming_def, norm_rightExtension_def]
      exact ENNReal.toReal_mono T.gauge_lt_top.ne hgauge_le
    have hfin_S'T :
        ‖StrongSeqSpace.ofFin ι (fun j ↦ (S'.comp T.toContinuousLinearMap) (v j))‖ ≤
          ‖S'TAbs‖ * ‖WeakSeqSpace.ofFin ι v‖ := by
      have heq : StrongSeqSpace.ofFin ι (fun j ↦ (S'.comp T.toContinuousLinearMap) (v j)) =
          ⟨fun k ↦ S'TAbs.toContinuousLinearMap ((WeakSeqSpace.ofFin ι v).toSeq k),
            (absSummingGauge_lt_top_iff ι X E S'TAbs.toContinuousLinearMap).1
              S'TAbs.gauge_lt_top (WeakSeqSpace.ofFin ι v)⟩ := by
        ext k; simp only [StrongSeqSpace.ofFin_toSeq, WeakSeqSpace.ofFin_toSeq]
        split_ifs <;> simp [S'TAbs]
      rw [heq]
      exact norm_strongSeq_le_of_absSumming ι X E S'TAbs (WeakSeqSpace.ofFin ι v)
    have hscale_seq :
        (MidSeqSpace.ofFin (ι := ι) (fun j ↦ T.toContinuousLinearMap (v j))).evalCLM F =
          (‖S‖ : 𝕜) • StrongSeqSpace.ofFin ι (fun j ↦ (S'.comp T.toContinuousLinearMap) (v j)) :=
      StrongSeqSpace.ext (funext fun k ↦ by
        simp only [MidSeqSpace.evalCLM_toSeq, MidSeqSpace.ofFin_toSeq, StrongSeqSpace.toSeq_smul,
          Pi.smul_apply, StrongSeqSpace.ofFin_toSeq, S', ContinuousLinearMap.comp_apply,
          smul_apply, S]
        split_ifs with hk
        · rw [smul_smul, ← map_mul, mul_inv_cancel₀ hSpos.ne', map_one, one_smul]
        · rw [smul_zero, map_zero])
    rw [hscale_seq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hSpos.le,
      WeakStarSeqSpace.norm_def]
    calc ‖S‖ * ‖StrongSeqSpace.ofFin ι (fun j ↦ (S'.comp T.toContinuousLinearMap) (v j))‖
        ≤ ‖S‖ * (‖S'TAbs‖ * ‖WeakSeqSpace.ofFin ι v‖) :=
          mul_le_mul_of_nonneg_left hfin_S'T hSpos.le
      _ ≤ ‖S‖ * (‖T‖ * ‖WeakSeqSpace.ofFin ι v‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hnorm_S'T (norm_nonneg _)) hSpos.le
      _ = ‖T‖ * ‖WeakSeqSpace.ofFin ι v‖ * ‖S‖ := by ring

/-- Converse finite-tuple criterion for `weakMidSummingOperators ι X Y` when `(E, ι)` is an
AK-space with the Fatou property (`Theorem 4.8`). -/
theorem mem_weakMidSummingOperators_of_fin_bound
    (hAK : IsAKSpace ι) (hFatou : HasFatouSeqProperty ι)
    {T : X →L[𝕜] Y} {C : ℝ} (hC0 : 0 ≤ C)
    (hfin : ∀ (n : ℕ) (v : Fin n → X),
      ‖MidSeqSpace.ofFin (ι := ι) (fun j ↦ T (v j))‖ ≤ C * ‖WeakSeqSpace.ofFin ι v‖) :
    T ∈ weakMidSummingOperators ι X Y ∧
      weakMidSummingGauge ι X Y T ≤ ENNReal.ofReal C := by
  have : Fact (IsAKSpace ι) := ⟨hAK⟩
  have : Fact (HasFatouSeqProperty ι) := ⟨hFatou⟩
  have hS_le (S : Y →L[𝕜] E) (hS1 : ‖S‖ ≤ 1) :
      absSummingGauge ι X E (S.comp T) ≤ ENNReal.ofReal C := by
    let F : WeakStarSeqSpace ι Y := (weakStarSeqSpaceEquivCLM ι Y).symm S
    have hF_eval : F.evalCLM = S := by
      rw [← weakStarSeqSpaceEquivCLM_apply ι Y F]
      exact (weakStarSeqSpaceEquivCLM ι Y).apply_symm_apply S
    have hF_norm : ‖F‖ ≤ 1 := by
      rwa [WeakStarSeqSpace.norm_def, hF_eval]
    have hST_mem : S.comp T ∈ absSummingOperators ι X E := by
      rw [mem_absSummingOperators_iff_fin ι X E hFatou]
      refine ⟨C, hC0, fun n v ↦ ?_⟩
      have heq : StrongSeqSpace.ofFin ι (fun j ↦ (S.comp T) (v j)) =
          (MidSeqSpace.ofFin (ι := ι) (fun j ↦ T (v j))).evalCLM F :=
        StrongSeqSpace.ext (funext fun k ↦ by
          simp only [StrongSeqSpace.ofFin_toSeq, ContinuousLinearMap.comp_apply,
            MidSeqSpace.evalCLM_toSeq, MidSeqSpace.ofFin_toSeq, hF_eval]
          split_ifs with hk
          · rfl
          · exact (map_zero S).symm)
      rw [heq]
      calc ‖(MidSeqSpace.ofFin (ι := ι) (fun j ↦ T (v j))).evalCLM F‖
          ≤ ‖MidSeqSpace.ofFin (ι := ι) (fun j ↦ T (v j))‖ * ‖F‖ :=
            (MidSeqSpace.ofFin (ι := ι) (fun j ↦ T (v j))).norm_eval_le F
        _ ≤ (C * ‖WeakSeqSpace.ofFin ι v‖) * 1 :=
            mul_le_mul (hfin n v) hF_norm (norm_nonneg F) (by positivity)
        _ = C * ‖WeakSeqSpace.ofFin ι v‖ := mul_one _
    have hST_seq : ∀ x : WeakSeqSpace ι X,
        (fun n ↦ (‖(S.comp T) (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι :=
      (mem_absSummingOperators_iff ι X E).1 hST_mem
    refine absSummingGauge_le_of_forall ι X E hST_seq fun x hx ↦ ?_
    have hx1 : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    let sx : StrongSeqSpace ι E := ⟨fun n ↦ (S.comp T) (x.toSeq n), hST_seq x⟩
    change ‖sx‖ ≤ C
    refine le_of_tendsto (StrongSeqSpace.tendsto_prefix_norm hAK sx)
      (Eventually.of_forall fun N ↦ ?_)
    let v : Fin N → X := fun j ↦ x.toSeq j.1
    have hpref_s : sx.prefixSeq N =
        (MidSeqSpace.ofFin (ι := ι) (fun j ↦ T (v j))).evalCLM F :=
      StrongSeqSpace.ext (funext fun k ↦ by
        simp only [StrongSeqSpace.prefixSeq_toSeq, sx, ContinuousLinearMap.comp_apply,
          MidSeqSpace.evalCLM_toSeq, MidSeqSpace.ofFin_toSeq, hF_eval, v]
        split_ifs with hk
        · rfl
        · exact (map_zero S).symm)
    have hpref_w : WeakSeqSpace.ofFin ι v = x.prefixSeq N :=
      WeakSeqSpace.ext (funext fun k ↦ by
        simp only [WeakSeqSpace.ofFin_toSeq, WeakSeqSpace.prefixSeq_toSeq, v]; split_ifs <;> rfl)
    rw [hpref_s]
    calc ‖(MidSeqSpace.ofFin (ι := ι) (fun j ↦ T (v j))).evalCLM F‖
        ≤ ‖MidSeqSpace.ofFin (ι := ι) (fun j ↦ T (v j))‖ * ‖F‖ :=
          (MidSeqSpace.ofFin (ι := ι) (fun j ↦ T (v j))).norm_eval_le F
      _ ≤ (C * ‖WeakSeqSpace.ofFin ι v‖) * 1 :=
          mul_le_mul (hfin N v) hF_norm (norm_nonneg F) (by positivity)
      _ = C * ‖x.prefixSeq N‖ := by rw [mul_one, hpref_w]
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_left (x.prefix_norm_le N) hC0
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hx1 hC0
      _ = C := mul_one C
  have hgauge : weakMidSummingGauge ι X Y T ≤ ENNReal.ofReal C := by
    rw [weakMidSummingGauge, rightExtensionGauge_apply]
    exact iSup_le fun S ↦
      hS_le S.1 (by simpa only [Metric.mem_closedBall, dist_zero_right] using S.2)
  exact ⟨(OperatorGauge.mem_finiteSubmodule).2 (hgauge.trans_lt ENNReal.ofReal_lt_top), hgauge⟩

/-- Finite-tuple characterization of `weakMidSummingOperators ι X Y` (`Theorem 4.8`). -/
theorem mem_weakMidSummingOperators_iff_fin
    (hAK : IsAKSpace ι) (hFatou : HasFatouSeqProperty ι) (T : X →L[𝕜] Y) :
    T ∈ weakMidSummingOperators ι X Y ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (v : Fin n → X),
        ‖MidSeqSpace.ofFin (ι := ι) (fun j ↦ T (v j))‖ ≤ C * ‖WeakSeqSpace.ofFin ι v‖ := by
  have : Fact (IsAKSpace ι) := ⟨hAK⟩
  have : Fact (HasFatouSeqProperty ι) := ⟨hFatou⟩
  refine ⟨fun hT ↦ ?_, fun ⟨C, hC0, hfin⟩ ↦
    (mem_weakMidSummingOperators_of_fin_bound ι hAK hFatou hC0 hfin).1⟩
  let TW : WeakMidSumming ι X Y := ⟨T, hT⟩
  exact ⟨‖TW‖, norm_nonneg TW, fun n v ↦ norm_ofFin_mid_le_of_weakMidSumming ι TW v⟩

/-- Dual sufficient condition for weakly mid $\lambda$-summing operators (`Proposition 4.9`):
when `(E, ι)` is a reflexive AK-BK space with the norm iteration property,
`ContinuousLinearMap.precomp 𝕜 T ∈ Π_λ(Y^*, X^*)` implies `T ∈ W_λ^{mid}(X, Y)`. -/
theorem mem_weakMidSummingOperators_of_dual_absSumming
    (hAK : IsAKSpace ι) (hNIP : HasNormIterationProp ι)
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    {T : X →L[𝕜] Y}
    (hdual : ContinuousLinearMap.precomp 𝕜 T ∈
      absSummingOperators ι (StrongDual 𝕜 Y) (StrongDual 𝕜 X)) :
    T ∈ weakMidSummingOperators ι X Y := by
  have : Fact (IsAKSpace ι) := ⟨hAK⟩
  rw [mem_weakMidSummingOperators_iff ι]
  intro x F
  let G : WeakSeqSpace ι (StrongDual 𝕜 Y) :=
    (weakSeqSpaceStrongDualEquivWeakStarSeqSpace ι Y hRefl).symm F
  have hTG : (fun j ↦ (‖ContinuousLinearMap.precomp 𝕜 T (G.toSeq j)‖ : 𝕜)) ∈ Set.range ι :=
    (mem_absSummingOperators_iff ι _ _).1 hdual G
  obtain ⟨e₀, he₀⟩ := hTG
  have hcol_mem : (fun j ↦
      (‖x.evalCLM (ContinuousLinearMap.precomp 𝕜 T (G.toSeq j))‖ : 𝕜)) ∈ Set.range ι := by
    refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le ⟨(‖x‖ : 𝕜) • e₀, rfl⟩ fun j ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, congrFun he₀ j, norm_mul, RCLike.norm_ofReal,
      RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact x.norm_eval_le (ContinuousLinearMap.precomp 𝕜 T (G.toSeq j))
  let α : StrongSeqSpace ι E :=
    ⟨fun j ↦ x.evalCLM (ContinuousLinearMap.precomp 𝕜 T (G.toSeq j)), hcol_mem⟩
  obtain ⟨_, αT, hαT_eq, _⟩ := (hasNormIterationProp_def ι).1 hNIP α
  have hαT_F (n : ℕ) : αT.toSeq n = F.evalCLM (T (x.toSeq n)) :=
    (Fact.out : IsBKSpace ι).injective (funext fun j ↦ by
      rw [hαT_eq n j, WeakStarSeqSpace.ι_evalCLM, WeakSeqSpace.ι_evalCLM,
        ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
        weakSeqSpaceStrongDualEquivWeakStarSeqSpace_symm_apply])
  have heq : (fun n ↦ (‖F.evalCLM (T (x.toSeq n))‖ : 𝕜)) = ι αT.normElem :=
    funext fun n ↦ by rw [StrongSeqSpace.ι_normElem]; dsimp only; rw [hαT_F n]
  rw [heq]; exact ⟨αT.normElem, rfl⟩

end WeakMidFiniteAndDual

end Papers.arxiv_2405_16846
