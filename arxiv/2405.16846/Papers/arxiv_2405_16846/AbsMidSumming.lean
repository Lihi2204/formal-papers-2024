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

public import TauCeti.Analysis.Normed.Module.Quotient
public import TauCeti.Analysis.OperatorIdeal.Carrier
public import PaperLib.Analysis.SequenceSpace.Basic
public import PaperLib.Analysis.SequenceSpace.BKSpace
public import PaperLib.Analysis.SequenceSpace.KoetheDual
public import PaperLib.Analysis.SequenceSpace.VectorSequenceCore
public import PaperLib.Analysis.SequenceSpace.VectorSequence
public import Papers.arxiv_2405_16846.MidSeqSpace

/-!
# Absolutely Mid $\lambda$-Summing Operators

Formalization of Definition 4.1, Proposition 4.2, Theorem 4.3, and Theorem 4.4 of Aleena Philip
and Deepika Baweja, *"A generalised mid summability in Banach spaces"* (`arXiv:2405.16846v1`).

## Main declarations

* **Operator gauge and Banach carrier**: `Papers.arxiv_2405_16846.MapsMidToStrong`,
  `Papers.arxiv_2405_16846.absMidSummingInducedCLM`,
  `Papers.arxiv_2405_16846.absMidSummingGauge`,
  `Papers.arxiv_2405_16846.absMidSummingOperators`,
  `Papers.arxiv_2405_16846.AbsMidSumming`,
  `Papers.arxiv_2405_16846.mem_absMidSummingOperators_iff`,
  `Papers.arxiv_2405_16846.norm_absMidSumming_def`,
  `Papers.arxiv_2405_16846.norm_absMidSumming_eq_opNorm`,
  `Papers.arxiv_2405_16846.instCompleteSpaceAbsMidSumming`.
* **Finite-tuple characterization**:
  `Papers.arxiv_2405_16846.norm_ofFin_le_of_absMidSumming`,
  `Papers.arxiv_2405_16846.mem_absMidSummingOperators_of_fin_bound`,
  `Papers.arxiv_2405_16846.mem_absMidSummingOperators_iff_fin`.
* **Banach operator ideal and maximality**:
  `Papers.arxiv_2405_16846.smulRight_mem_absMidSummingOperators`,
  `Papers.arxiv_2405_16846.comp_left_mem_absMidSummingOperators`,
  `Papers.arxiv_2405_16846.comp_right_mem_absMidSummingOperators`,
  `Papers.arxiv_2405_16846.norm_id_base_field_absMidSumming`,
  `Papers.arxiv_2405_16846.absMidSumming_maximal`.

## Source correspondence

* Section 4, Definition 4.1: `MapsMidToStrong`, `absMidSummingGauge`,
  `absMidSummingOperators`, `AbsMidSumming`.
* Section 4, Proposition 4.2: `norm_absMidSumming_def`, `norm_absMidSumming_eq_opNorm`,
  `instCompleteSpaceAbsMidSumming`.
* Section 4, Theorem 4.3: `norm_ofFin_le_of_absMidSumming`,
  `mem_absMidSummingOperators_of_fin_bound`, `mem_absMidSummingOperators_iff_fin`.
* Section 4, Theorem 4.4: `smulRight_mem_absMidSummingOperators`,
  `comp_left_mem_absMidSummingOperators`, `comp_right_mem_absMidSummingOperators`,
  `norm_id_base_field_absMidSumming`, `absMidSumming_maximal`.

## Implementation notes

* In Theorem 4.3 and Theorem 4.4, passing from uniform finite-tuple bounds to membership in
  $\Pi_\lambda^{\mathrm{mid}}(X, Y)$ uses the Fatou sequence property (`HasFatouSeqProperty ι`,
  which holds automatically when `(E, ι)` is perfect or reflexive). See
  `Papers.arxiv_2405_16846.c0_lpInfty_absMidSumming_counterexample` in
  `IdealCounterexamples.lean` and `README.md` for details.
-/

public section

open Filter Function SequenceSpace TauCeti Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2405_16846

/-! ### Section 1: Operator Gauge and Banach Space $\Pi_\lambda^{\mathrm{mid}}(X, Y)$ -/

section AbsMidSummingDef

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- Predicate expressing that `T : X →L[𝕜] Y` maps every `x : MidSeqSpace ι X` into
`StrongSeqSpace ι Y`. -/
def MapsMidToStrong (T : X →L[𝕜] Y) : Prop :=
  ∀ x : MidSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι

omit [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
  [CompleteSpace Y] in
theorem mapsMidToStrong_iff (T : X →L[𝕜] Y) :
    MapsMidToStrong ι T ↔
      ∀ x : MidSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι :=
  Iff.rfl

omit [CompleteSpace E] [CompleteSpace Y] in
private lemma strongSeq_coord_norm_le (w : StrongSeqSpace ι Y) (n : ℕ) :
    ‖w.toSeq n‖ * ‖(Fact.out : HasFinSpanSeq ι).unitVec n‖ ≤ ‖w‖ := by
  have hSpan : HasFinSpanSeq ι := Fact.out
  have hc := (Fact.out : IsMonotoneSeqNorm ι).coord_mul_norm_unit_le
    (hSpan.apply_unitVec n) w.normElem
  rwa [StrongSeqSpace.ι_normElem, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    ← StrongSeqSpace.norm_def] at hc

private lemma midSeq_coord_norm_le (x : MidSeqSpace ι X) (n : ℕ) :
    ‖x.toSeq n‖ * ‖(Fact.out : HasFinSpanSeq ι).unitVec n‖ *
      ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ ≤
    ‖x‖ * ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ := by
  have hSpan : HasFinSpanSeq ι := Fact.out
  by_cases hxn : x.toSeq n = 0
  · rw [hxn, norm_zero, zero_mul, zero_mul]
    exact mul_nonneg (norm_nonneg x) (norm_nonneg _)
  · obtain ⟨f, hf_norm, hf_x⟩ := exists_dual_vector 𝕜 (x.toSeq n) (norm_ne_zero_iff.2 hxn)
    let F := WeakStarSeqSpace.singleFunctional ι f
    have hF_norm : ‖F‖ = ‖hSpan.unitVec 0‖ := by
      rw [WeakStarSeqSpace.norm_singleFunctional f, hf_norm, one_mul]
    have hFeval : F.evalCLM (x.toSeq n) = f (x.toSeq n) • hSpan.unitVec 0 := by
      refine (Fact.out : IsBKSpace ι).injective (funext fun k ↦ ?_)
      simp only [F, WeakStarSeqSpace.ι_evalCLM, WeakStarSeqSpace.singleFunctional_toSeq,
        map_smul, Pi.smul_apply, hSpan.apply_unitVec, smul_eq_mul, unitSeq_apply]
      split_ifs <;> simp
    have hc := strongSeq_coord_norm_le ι (x.evalCLM F) n
    rw [MidSeqSpace.evalCLM_toSeq, hFeval, norm_smul, hf_x, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at hc
    calc ‖x.toSeq n‖ * ‖hSpan.unitVec n‖ * ‖hSpan.unitVec 0‖
        = ‖x.toSeq n‖ * ‖hSpan.unitVec 0‖ * ‖hSpan.unitVec n‖ := by ring
      _ ≤ ‖x.evalCLM F‖ := hc
      _ ≤ ‖x‖ * ‖F‖ := x.norm_eval_le F
      _ = ‖x‖ * ‖hSpan.unitVec 0‖ := by rw [hF_norm]

/-- Induced bounded linear operator `MidSeqSpace ι X →L[𝕜] StrongSeqSpace ι Y` when
`MapsMidToStrong ι T` holds, constructed via the Closed Graph Theorem. -/
noncomputable def absMidSummingInducedCLM {T : X →L[𝕜] Y} (hT : MapsMidToStrong ι T) :
    MidSeqSpace ι X →L[𝕜] StrongSeqSpace ι Y :=
  let g : MidSeqSpace ι X →ₗ[𝕜] StrongSeqSpace ι Y :=
    { toFun x := ⟨fun n ↦ T (x.toSeq n), hT x⟩
      map_add' x y := StrongSeqSpace.ext (funext fun n ↦ by simp)
      map_smul' c x := StrongSeqSpace.ext (funext fun n ↦ by simp) }
  ContinuousLinearMap.ofSeqClosedGraph (g := g) fun s x z hsx hsz ↦
    StrongSeqSpace.ext (funext fun n ↦ by
      have hSpan : HasFinSpanSeq ι := Fact.out
      have hposn : 0 < ‖hSpan.unitVec n‖ := hSpan.norm_unitVec_pos n
      have hpos0 : 0 < ‖hSpan.unitVec 0‖ := hSpan.norm_unitVec_pos 0
      have hx_coord : Tendsto (fun m ↦ (s m).toSeq n) atTop (𝓝 (x.toSeq n)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (by simpa only [zero_div] using
            (tendsto_iff_norm_sub_tendsto_zero.1 hsx).div_const ‖hSpan.unitVec n‖)
        rw [le_div_iff₀ hposn]
        have hc := midSeq_coord_norm_le ι (s m - x) n
        simpa only [MidSeqSpace.toSeq_sub, Pi.sub_apply] using
          le_of_mul_le_mul_right hc hpos0
      have hz_coord : Tendsto (fun m ↦ (g (s m)).toSeq n) atTop (𝓝 (z.toSeq n)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (by simpa only [zero_div] using
            (tendsto_iff_norm_sub_tendsto_zero.1 hsz).div_const ‖hSpan.unitVec n‖)
        rw [le_div_iff₀ hposn]
        have hc : ‖(g (s m) - z).toSeq n‖ * ‖hSpan.unitVec n‖ ≤ ‖(g ∘ s) m - z‖ :=
          strongSeq_coord_norm_le ι (g (s m) - z) n
        simpa only [StrongSeqSpace.toSeq_sub, Pi.sub_apply] using hc
      exact tendsto_nhds_unique hz_coord ((T.continuous.tendsto (x.toSeq n)).comp hx_coord))

@[simp] theorem absMidSummingInducedCLM_toSeq {T : X →L[𝕜] Y} (hT : MapsMidToStrong ι T)
    (x : MidSeqSpace ι X) (n : ℕ) :
    (absMidSummingInducedCLM ι hT x).toSeq n = T (x.toSeq n) := by
  simp [absMidSummingInducedCLM]

private noncomputable def absMidRawGauge (T : X →L[𝕜] Y) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ h : MapsMidToStrong ι T, ‖absMidSummingInducedCLM ι h‖ₑ ≤ r }

private lemma absMidRawGauge_eq_opENorm {T : X →L[𝕜] Y} (hT : MapsMidToStrong ι T) :
    absMidRawGauge ι T = ‖absMidSummingInducedCLM ι hT‖ₑ :=
  le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨hT, le_rfl⟩) (le_sInf fun _ ⟨_, hr⟩ ↦ hr)

private lemma absMidRawGauge_lt_top_iff (T : X →L[𝕜] Y) :
    absMidRawGauge ι T < ∞ ↔ MapsMidToStrong ι T := by
  constructor
  · intro hlt
    by_contra hnot
    have hemp : { r : ℝ≥0∞ | ∃ h : MapsMidToStrong ι T, ‖absMidSummingInducedCLM ι h‖ₑ ≤ r } = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨h, _⟩ ↦ hnot h
    dsimp [absMidRawGauge] at hlt
    rw [hemp, sInf_empty] at hlt
    exact lt_irrefl ∞ hlt
  · intro hT
    rw [absMidRawGauge_eq_opENorm ι hT]
    exact eNorm_lt_top

variable (X Y) in
/-- The extended operator gauge $\pi_\lambda^{\mathrm{mid}} : (X \to_L[\mathbb{K}] Y) \to
[0, \infty]$ of absolutely mid $\lambda$-summing operators (Definition 4.1). -/
noncomputable def absMidSummingGauge : TauCeti.OperatorGauge 𝕜 X Y where
  toFun := absMidRawGauge ι
  map_add_le' S T := by
    by_cases hS : MapsMidToStrong ι S
    · by_cases hT : MapsMidToStrong ι T
      · have hST : MapsMidToStrong ι (S + T) := by
          intro x
          let s1 := absMidSummingInducedCLM ι hS x
          let s2 := absMidSummingInducedCLM ι hT x
          refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le (s1 + s2).mem_strongSeq fun n ↦ ?_
          rw [StrongSeqSpace.toSeq_add, Pi.add_apply, absMidSummingInducedCLM_toSeq,
            absMidSummingInducedCLM_toSeq]
          simp only [add_apply, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
          linarith [norm_add_le (S (x.toSeq n)) (T (x.toSeq n))]
        rw [absMidRawGauge_eq_opENorm ι hST, absMidRawGauge_eq_opENorm ι hS,
          absMidRawGauge_eq_opENorm ι hT]
        have hle : ‖absMidSummingInducedCLM ι hST‖ ≤
            ‖absMidSummingInducedCLM ι hS‖ + ‖absMidSummingInducedCLM ι hT‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
          have hseq : ‖absMidSummingInducedCLM ι hST x‖ ≤
              ‖absMidSummingInducedCLM ι hS x + absMidSummingInducedCLM ι hT x‖ := by
            rw [StrongSeqSpace.norm_def, StrongSeqSpace.norm_def]
            refine (Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le fun n ↦ ?_
            rw [StrongSeqSpace.ι_normElem, StrongSeqSpace.ι_normElem]
            dsimp only
            rw [StrongSeqSpace.toSeq_add, Pi.add_apply, absMidSummingInducedCLM_toSeq,
              absMidSummingInducedCLM_toSeq, absMidSummingInducedCLM_toSeq]
            simp only [add_apply, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
            linarith [norm_add_le (S (x.toSeq n)) (T (x.toSeq n))]
          calc ‖absMidSummingInducedCLM ι hST x‖
              ≤ ‖absMidSummingInducedCLM ι hS x‖ + ‖absMidSummingInducedCLM ι hT x‖ :=
                  hseq.trans (norm_add_le _ _)
            _ ≤ ‖absMidSummingInducedCLM ι hS‖ * ‖x‖ + ‖absMidSummingInducedCLM ι hT‖ * ‖x‖ :=
                  add_le_add ((absMidSummingInducedCLM ι hS).le_opNorm x)
                    ((absMidSummingInducedCLM ι hT).le_opNorm x)
            _ = (‖absMidSummingInducedCLM ι hS‖ + ‖absMidSummingInducedCLM ι hT‖) * ‖x‖ := by ring
        calc ‖absMidSummingInducedCLM ι hST‖ₑ
            ≤ ENNReal.ofReal (‖absMidSummingInducedCLM ι hS‖ + ‖absMidSummingInducedCLM ι hT‖) := by
                rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hle
          _ = ‖absMidSummingInducedCLM ι hS‖ₑ + ‖absMidSummingInducedCLM ι hT‖ₑ := by
                rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
      · have htop : absMidRawGauge ι T = ∞ :=
          eq_top_iff.2 (not_lt.1 fun hlt ↦ hT ((absMidRawGauge_lt_top_iff ι T).1 hlt))
        rw [htop, add_top]; exact le_top
    · have htop : absMidRawGauge ι S = ∞ :=
        eq_top_iff.2 (not_lt.1 fun hlt ↦ hS ((absMidRawGauge_lt_top_iff ι S).1 hlt))
      rw [htop, top_add]; exact le_top
  map_smul' c T := by
    rcases eq_or_ne c 0 with rfl | hc
    · have h0 : MapsMidToStrong ι (0 : X →L[𝕜] Y) := fun _ ↦ ⟨0, funext fun _ ↦ by simp⟩
      simp only [zero_smul, eNorm_zero, zero_mul]
      rw [absMidRawGauge_eq_opENorm ι h0]
      have heq0 : absMidSummingInducedCLM ι h0 = 0 :=
        ContinuousLinearMap.ext fun x ↦ StrongSeqSpace.ext (funext fun n ↦ by simp)
      rw [heq0, eNorm_zero]
    · by_cases hT : MapsMidToStrong ι T
      · have hcT : MapsMidToStrong ι (c • T) := by
          intro x
          let s := absMidSummingInducedCLM ι hT x
          have heq : (fun n ↦ (‖(c • T) (x.toSeq n)‖ : 𝕜)) =
              fun n ↦ (‖(c • s).toSeq n‖ : 𝕜) := by
            ext n; rw [StrongSeqSpace.toSeq_smul, Pi.smul_apply, absMidSummingInducedCLM_toSeq]
            simp only [smul_apply, norm_smul]
          rw [heq]; exact (c • s).mem_strongSeq
        rw [absMidRawGauge_eq_opENorm ι hcT, absMidRawGauge_eq_opENorm ι hT]
        have heq : absMidSummingInducedCLM ι hcT = c • absMidSummingInducedCLM ι hT :=
          ContinuousLinearMap.ext fun x ↦ StrongSeqSpace.ext (funext fun n ↦ by simp)
        rw [heq, eNorm_smul]
      · have hnot : ¬ MapsMidToStrong ι (c • T) := by
          intro hcT
          apply hT; intro x
          let s := absMidSummingInducedCLM ι hcT x
          have heq : (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) =
              fun n ↦ (‖(c⁻¹ • s).toSeq n‖ : 𝕜) := by
            ext n; rw [StrongSeqSpace.toSeq_smul, Pi.smul_apply, absMidSummingInducedCLM_toSeq]
            simp only [smul_apply, norm_smul, norm_inv,
              inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hc)]
          rw [heq]; exact (c⁻¹ • s).mem_strongSeq
        have htop1 : absMidRawGauge ι (c • T) = ∞ :=
          eq_top_iff.2 (not_lt.1 fun hlt ↦ hnot ((absMidRawGauge_lt_top_iff ι (c • T)).1 hlt))
        have htop2 : absMidRawGauge ι T = ∞ :=
          eq_top_iff.2 (not_lt.1 fun hlt ↦ hT ((absMidRawGauge_lt_top_iff ι T).1 hlt))
        rw [htop1, htop2, ENNReal.mul_top (eNorm_ne_zero.2 hc)]
  enorm_le' T := by
    by_cases hT : MapsMidToStrong ι T
    · rw [absMidRawGauge_eq_opENorm ι hT, ContinuousLinearMap.opENorm_le_iff]
      intro v
      have hSpan : HasFinSpanSeq ι := Fact.out
      have hpos0 : 0 < ‖hSpan.unitVec 0‖ := hSpan.norm_unitVec_pos 0
      let L := absMidSummingInducedCLM ι hT
      have hcoord : ‖T v‖ * ‖hSpan.unitVec 0‖ ≤ ‖L (MidSeqSpace.singleVec (ι := ι) v)‖ := by
        have hc := strongSeq_coord_norm_le ι (L (MidSeqSpace.singleVec (ι := ι) v)) 0
        simpa [L] using hc
      have hTv : ‖T v‖ ≤ ‖L‖ * ‖v‖ := by
        have h1 : ‖T v‖ * ‖hSpan.unitVec 0‖ ≤ (‖L‖ * ‖v‖) * ‖hSpan.unitVec 0‖ := by
          calc ‖T v‖ * ‖hSpan.unitVec 0‖
              ≤ ‖L (MidSeqSpace.singleVec (ι := ι) v)‖ := hcoord
            _ ≤ ‖L‖ * ‖MidSeqSpace.singleVec (ι := ι) v‖ := L.le_opNorm _
            _ = (‖L‖ * ‖v‖) * ‖hSpan.unitVec 0‖ := by rw [MidSeqSpace.norm_singleVec]; ring
        exact le_of_mul_le_mul_right h1 hpos0
      calc ‖T v‖ₑ ≤ ENNReal.ofReal (‖L‖ * ‖v‖) := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hTv
        _ = ‖L‖ₑ * ‖v‖ₑ := by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    · have htop : absMidRawGauge ι T = ∞ :=
        eq_top_iff.2 (not_lt.1 fun hlt ↦ hT ((absMidRawGauge_lt_top_iff ι T).1 hlt))
      rw [htop]; exact le_top

variable (X Y) in
/-- The `𝕜`-submodule $\Pi_\lambda^{\mathrm{mid}}(X, Y)$ of absolutely mid $\lambda$-summing
operators from `X` to `Y` (Definition 4.1). -/
noncomputable def absMidSummingOperators : Submodule 𝕜 (X →L[𝕜] Y) :=
  (absMidSummingGauge ι X Y).finiteSubmodule

variable (X Y) in
/-- The normed space $\Pi_\lambda^{\mathrm{mid}}(X, Y)$ of absolutely mid $\lambda$-summing
operators equipped with the norm $\pi_\lambda^{\mathrm{mid}}$ (Definition 4.1 & Proposition 4.2). -/
noncomputable abbrev AbsMidSumming : Type _ :=
  (absMidSummingGauge ι X Y).Carrier

theorem mem_absMidSummingOperators_iff {T : X →L[𝕜] Y} :
    T ∈ absMidSummingOperators ι X Y ↔ MapsMidToStrong ι T :=
  OperatorGauge.mem_finiteSubmodule.trans (absMidRawGauge_lt_top_iff ι T)

theorem mem_absMidSummingOperators_iff_gauge_lt_top {T : X →L[𝕜] Y} :
    T ∈ absMidSummingOperators ι X Y ↔ absMidSummingGauge ι X Y T < ∞ :=
  OperatorGauge.mem_finiteSubmodule

theorem absMidSummingGauge_eq_opENorm {T : X →L[𝕜] Y} (hT : MapsMidToStrong ι T) :
    absMidSummingGauge ι X Y T = ‖absMidSummingInducedCLM ι hT‖ₑ :=
  absMidRawGauge_eq_opENorm ι hT

theorem norm_absMidSumming_def (T : AbsMidSumming ι X Y) :
    ‖T‖ = (absMidSummingGauge ι X Y T.toContinuousLinearMap).toReal :=
  OperatorGauge.Carrier.norm_def T

/-- Every `T : AbsMidSumming ι X Y` maps `MidSeqSpace ι X` into `StrongSeqSpace ι Y`. -/
theorem carrier_mapsMidToStrong (T : AbsMidSumming ι X Y) :
    MapsMidToStrong ι T.toContinuousLinearMap :=
  (absMidRawGauge_lt_top_iff ι T.toContinuousLinearMap).1
    (OperatorGauge.mem_finiteSubmodule.1 T.mem_finiteSubmodule)

theorem norm_absMidSumming_eq_opNorm (T : AbsMidSumming ι X Y) :
    ‖T‖ = ‖absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι T)‖ := by
  rw [norm_absMidSumming_def, absMidSummingGauge_eq_opENorm ι (carrier_mapsMidToStrong ι T),
    toReal_eNorm]

theorem norm_strongSeq_le_of_absMidSumming (T : AbsMidSumming ι X Y) (x : MidSeqSpace ι X) :
    ‖absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι T) x‖ ≤ ‖T‖ * ‖x‖ := by
  rw [norm_absMidSumming_eq_opNorm]
  exact (absMidSummingInducedCLM ι _).le_opNorm x

/-- Completeness of $\Pi_\lambda^{\mathrm{mid}}(X, Y)$ (Proposition 4.2). -/
instance instCompleteSpaceAbsMidSumming : CompleteSpace (AbsMidSumming ι X Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete
    ((OperatorGauge.Carrier.toContinuousLinearMapL
      (absMidSummingGauge ι X Y)).uniformContinuous.comp_cauchySeq hu)
  have hL_cauchy (x : MidSeqSpace ι X) :
      CauchySeq fun k ↦ absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι (u k)) x := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · refine ⟨0, fun m _ n _ ↦ ?_⟩; simpa using hε
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / ‖x‖) (div_pos hε hxpos)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      have hdiff : absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι (u m)) x -
          absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι (u n)) x =
          absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι (u m - u n)) x :=
        StrongSeqSpace.ext (funext fun k ↦ by simp)
      rw [hdiff]
      exact (norm_strongSeq_le_of_absMidSumming ι (u m - u n) x).trans_lt
        ((mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hN m hm n hn) hxpos).trans_eq
          (div_mul_cancel₀ ε hxpos.ne'))
  choose y hy_lim using fun x ↦ cauchySeq_tendsto_of_complete (hL_cauchy x)
  have hy_eq (x : MidSeqSpace ι X) (k : ℕ) : (y x).toSeq k = A (x.toSeq k) := by
    have hSpan : HasFinSpanSeq ι := Fact.out
    have hposk : 0 < ‖hSpan.unitVec k‖ := hSpan.norm_unitVec_pos k
    have h1 : Tendsto (fun m ↦ (absMidSummingInducedCLM ι
        (carrier_mapsMidToStrong ι (u m)) x).toSeq k)
        atTop (𝓝 ((y x).toSeq k)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (by simpa only [zero_div] using
          (tendsto_iff_norm_sub_tendsto_zero.1 (hy_lim x)).div_const ‖hSpan.unitVec k‖)
      rw [le_div_iff₀ hposk]
      have hc : ‖(absMidSummingInducedCLM ι
          (carrier_mapsMidToStrong ι (u m)) x - y x).toSeq k‖ *
            ‖hSpan.unitVec k‖ ≤
          ‖absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι (u m)) x - y x‖ :=
        strongSeq_coord_norm_le ι _ k
      simpa only [StrongSeqSpace.toSeq_sub, Pi.sub_apply] using hc
    have hA' : Tendsto (fun m ↦ (u m).toContinuousLinearMap) atTop (𝓝 A) := by
      simpa only [Function.comp_def, OperatorGauge.Carrier.toContinuousLinearMapL_apply] using hA
    have h2 : Tendsto (fun m ↦ (u m).toContinuousLinearMap (x.toSeq k))
        atTop (𝓝 (A (x.toSeq k))) :=
      ((ContinuousLinearMap.apply 𝕜 Y (x.toSeq k)).continuous.tendsto A).comp hA'
    exact tendsto_nhds_unique h1 h2
  have hAmem : A ∈ absMidSummingOperators ι X Y :=
    (mem_absMidSummingOperators_iff ι).2 fun x ↦ by
      simpa only [← hy_eq x] using (y x).mem_strongSeq
  let T : AbsMidSumming ι X Y := ⟨A, hAmem⟩
  refine ⟨T, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩; rw [dist_eq_norm, norm_absMidSumming_eq_opNorm]
  have hle_half : ‖absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι (u m - T))‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_
    have hlim_norm : Tendsto (fun n ↦ ‖absMidSummingInducedCLM ι
        (carrier_mapsMidToStrong ι (u m - u n)) x‖)
        atTop (𝓝 ‖absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι (u m - T)) x‖) := by
      have heq_seq : (fun n ↦ absMidSummingInducedCLM ι
          (carrier_mapsMidToStrong ι (u m - u n)) x) =
          fun n ↦ absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι (u m)) x -
            absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι (u n)) x :=
        funext fun n ↦ StrongSeqSpace.ext (funext fun k ↦ by simp)
      have hlim_sub : Tendsto (fun n ↦ absMidSummingInducedCLM ι
          (carrier_mapsMidToStrong ι (u m - u n)) x)
          atTop (𝓝 (absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι (u m - T)) x)) := by
        rw [heq_seq]
        have hyT : y x = absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι T) x :=
          StrongSeqSpace.ext (funext fun k ↦ hy_eq x k)
        have hdiffT : absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι (u m)) x -
            absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι T) x =
            absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι (u m - T)) x :=
          StrongSeqSpace.ext (funext fun k ↦ by simp)
        rw [← hdiffT, ← hyT]
        exact tendsto_const_nhds.sub (hy_lim x)
      exact hlim_sub.norm
    refine le_of_tendsto hlim_norm (eventually_ge_atTop N |>.mono fun n hn ↦ ?_)
    exact (norm_strongSeq_le_of_absMidSumming ι (u m - u n) x).trans
      (mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hN m hm n hn).le) (norm_nonneg x))
  exact hle_half.trans_lt (half_lt_self hε)

end AbsMidSummingDef

/-! ### Section 2: Finite-Tuple Characterization (Theorem 4.3) -/

section FiniteTupleCharacterization

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- Every `T : AbsMidSumming ι X Y` satisfies the finite-tuple inequality
`‖StrongSeqSpace.ofFin ι (fun i ↦ T (x i))‖ ≤ ‖T‖ * ‖MidSeqSpace.ofFin (ι := ι) x‖`. -/
theorem norm_ofFin_le_of_absMidSumming (T : AbsMidSumming ι X Y) {n : ℕ} (x : Fin n → X) :
    ‖StrongSeqSpace.ofFin ι (fun i ↦ T.toContinuousLinearMap (x i))‖ ≤
      ‖T‖ * ‖MidSeqSpace.ofFin (ι := ι) x‖ := by
  have heq : StrongSeqSpace.ofFin ι (fun i ↦ T.toContinuousLinearMap (x i)) =
      absMidSummingInducedCLM ι (carrier_mapsMidToStrong ι T) (MidSeqSpace.ofFin (ι := ι) x) := by
    ext k; simp only [StrongSeqSpace.ofFin_toSeq, absMidSummingInducedCLM_toSeq,
      MidSeqSpace.ofFin_toSeq]
    split_ifs <;> simp
  rw [heq]
  exact norm_strongSeq_le_of_absMidSumming ι T (MidSeqSpace.ofFin (ι := ι) x)

/-- Under the Fatou property (`HasFatouSeqProperty ι`) and `IsAKSpace ι`, uniform finite-tuple
bounds imply membership in `absMidSummingOperators ι X Y` with `‖T‖ ≤ C` (Theorem 4.3). -/
theorem mem_absMidSummingOperators_of_fin_bound [Fact (IsAKSpace ι)]
    [Fact (HasFatouSeqProperty ι)] {T : X →L[𝕜] Y} {C : ℝ} (hC : 0 ≤ C)
    (hfin : ∀ (n : ℕ) (x : Fin n → X),
      ‖StrongSeqSpace.ofFin ι (fun i ↦ T (x i))‖ ≤ C * ‖MidSeqSpace.ofFin (ι := ι) x‖) :
    T ∈ absMidSummingOperators ι X Y ∧
      absMidSummingGauge ι X Y T ≤ ENNReal.ofReal C := by
  have hSpan : HasFinSpanSeq ι := Fact.out
  have hFatou : HasFatouSeqProperty ι := Fact.out
  have hMaps : MapsMidToStrong ι T := by
    intro x
    refine hFatou.mem_range_of_bddAbove hSpan ⟨C * ‖x‖, ?_⟩
    rintro _ ⟨N, rfl⟩
    let sN : StrongSeqSpace ι Y := StrongSeqSpace.ofFin ι (fun i : Fin N ↦ T (x.toSeq i))
    have hsN_elem : sN.normElem =
        ∑ k ∈ Finset.range N, (‖T (x.toSeq k)‖ : 𝕜) • hSpan.unitVec k := by
      refine (Fact.out : IsBKSpace ι).injective (funext fun k ↦ ?_)
      rw [StrongSeqSpace.ι_normElem, hSpan.apply_sum_unitVec]; dsimp [sN]
      rw [StrongSeqSpace.ofFin_toSeq]; split_ifs <;> simp
    have hnorm_sN : ‖sN‖ = ‖∑ k ∈ Finset.range N, (‖T (x.toSeq k)‖ : 𝕜) • hSpan.unitVec k‖ := by
      rw [StrongSeqSpace.norm_def, hsN_elem]
    dsimp only
    rw [← hnorm_sN]
    have hxN : MidSeqSpace.ofFin (ι := ι) (fun i : Fin N ↦ x.toSeq i) = x.prefixSeq N := by
      ext k; simp [MidSeqSpace.ofFin_toSeq, MidSeqSpace.prefixSeq_toSeq]
    exact (hfin N (fun i : Fin N ↦ x.toSeq i)).trans
      (mul_le_mul_of_nonneg_left (hxN ▸ x.prefix_norm_le N) hC)
  refine ⟨(mem_absMidSummingOperators_iff ι).2 hMaps, ?_⟩
  rw [absMidSummingGauge_eq_opENorm ι hMaps]
  refine ContinuousLinearMap.opENorm_le_iff.2 fun x ↦ ?_
  let sx := absMidSummingInducedCLM ι hMaps x
  have hbound_N (N : ℕ) : ‖sx.prefixSeq N‖ ≤ C * ‖x‖ := by
    have hsN : sx.prefixSeq N = StrongSeqSpace.ofFin ι (fun i : Fin N ↦ T (x.toSeq i)) := by
      ext k; simp [sx, StrongSeqSpace.prefixSeq_toSeq, StrongSeqSpace.ofFin_toSeq]
    have hxN : MidSeqSpace.ofFin (ι := ι) (fun i : Fin N ↦ x.toSeq i) = x.prefixSeq N := by
      ext k; simp [MidSeqSpace.ofFin_toSeq, MidSeqSpace.prefixSeq_toSeq]
    rw [hsN]
    exact (hfin N (fun i : Fin N ↦ x.toSeq i)).trans
      (mul_le_mul_of_nonneg_left (hxN ▸ x.prefix_norm_le N) hC)
  have hsx_le : ‖sx‖ ≤ C * ‖x‖ :=
    le_of_tendsto (sx.tendsto_prefix_norm Fact.out) (Eventually.of_forall hbound_N)
  calc ‖sx‖ₑ ≤ ENNReal.ofReal (C * ‖x‖) := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hsx_le
    _ = ENNReal.ofReal C * ‖x‖ₑ := by rw [ENNReal.ofReal_mul hC, ofReal_norm]

/-- Finite-tuple characterization of absolutely mid $\lambda$-summing operators (Theorem 4.3). -/
theorem mem_absMidSummingOperators_iff_fin [Fact (IsAKSpace ι)]
    [Fact (HasFatouSeqProperty ι)] (T : X →L[𝕜] Y) :
    T ∈ absMidSummingOperators ι X Y ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → X),
        ‖StrongSeqSpace.ofFin ι (fun i ↦ T (x i))‖ ≤ C * ‖MidSeqSpace.ofFin (ι := ι) x‖ := by
  refine ⟨fun hT ↦ ⟨‖(⟨T, hT⟩ : AbsMidSumming ι X Y)‖, norm_nonneg _,
    fun n x ↦ norm_ofFin_le_of_absMidSumming ι ⟨T, hT⟩ x⟩, ?_⟩
  rintro ⟨C, hC, hfin⟩
  exact (mem_absMidSummingOperators_of_fin_bound ι hC hfin).1

end FiniteTupleCharacterization

/-! ### Section 3: Banach Operator Ideal and Maximality (Theorem 4.4) -/

section BanachOperatorIdeal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
  {X Y X₀ Y₀ : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [CompleteSpace X₀]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]

/-- Every rank-one operator `f.smulRight y` is absolutely mid $\lambda$-summing with norm
at most `‖f‖ * ‖y‖` (Theorem 4.4). -/
theorem smulRight_mem_absMidSummingOperators (f : StrongDual 𝕜 X) (y : Y) :
    f.smulRight y ∈ absMidSummingOperators ι X Y ∧
      absMidSummingGauge ι X Y (f.smulRight y) ≤ ENNReal.ofReal (‖f‖ * ‖y‖) := by
  have hMaps : MapsMidToStrong ι (f.smulRight y) := by
    intro x
    let wx : WeakSeqSpace ι X := midToWeak x
    refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le
      ⟨(‖y‖ : 𝕜) • (wx.evalCLM f), rfl⟩ fun n ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, WeakSeqSpace.ι_evalCLM, midToWeak_toSeq,
      ContinuousLinearMap.smulRight_apply, norm_smul, norm_mul,
      RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
  refine ⟨(mem_absMidSummingOperators_iff ι).2 hMaps, ?_⟩
  rw [absMidSummingGauge_eq_opENorm ι hMaps]
  refine ContinuousLinearMap.opENorm_le_iff.2 fun x ↦ ?_
  let sx := absMidSummingInducedCLM ι hMaps x
  let wx : WeakSeqSpace ι X := midToWeak x
  have hnorm_sx : ‖sx‖ ≤ ‖y‖ * ‖wx.evalCLM f‖ := by
    rw [StrongSeqSpace.norm_def]
    refine ((Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le
      (y := (‖y‖ : 𝕜) • (wx.evalCLM f)) fun n ↦ ?_).trans_eq ?_
    · rw [StrongSeqSpace.ι_normElem, map_smul, Pi.smul_apply, smul_eq_mul,
        WeakSeqSpace.ι_evalCLM]
      dsimp only [sx]
      rw [absMidSummingInducedCLM_toSeq, midToWeak_toSeq,
        ContinuousLinearMap.smulRight_apply, norm_smul, norm_mul,
        RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y)]
  have hle : ‖sx‖ ≤ (‖f‖ * ‖y‖) * ‖x‖ := by
    calc ‖sx‖ ≤ ‖y‖ * ‖wx.evalCLM f‖ := hnorm_sx
      _ ≤ ‖y‖ * (‖wx‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left (wx.norm_eval_le f) (norm_nonneg y)
      _ ≤ ‖y‖ * ((1 * ‖x‖) * ‖f‖) := by
          have hwx : ‖wx‖ ≤ 1 * ‖x‖ :=
            (midToWeak (ι := ι) (X := X)).le_opNorm x |>.trans
              (mul_le_mul_of_nonneg_right norm_midToWeak_le_one (norm_nonneg x))
          gcongr
      _ = (‖f‖ * ‖y‖) * ‖x‖ := by ring
  calc ‖sx‖ₑ ≤ ENNReal.ofReal ((‖f‖ * ‖y‖) * ‖x‖) := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal (‖f‖ * ‖y‖) * ‖x‖ₑ := by
        rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg f) (norm_nonneg y)), ofReal_norm]

/-- Left composition with `R : Y →L[𝕜] Y₀` preserves `absMidSummingOperators` and scales the
gauge by at most `‖R‖ₑ` (Theorem 4.4). -/
theorem comp_left_mem_absMidSummingOperators (R : Y →L[𝕜] Y₀) {T : X →L[𝕜] Y}
    (hT : T ∈ absMidSummingOperators ι X Y) :
    R ∘L T ∈ absMidSummingOperators ι X Y₀ ∧
      absMidSummingGauge ι X Y₀ (R ∘L T) ≤ ‖R‖ₑ * absMidSummingGauge ι X Y T := by
  have hT' := (mem_absMidSummingOperators_iff ι).1 hT
  have hMaps : MapsMidToStrong ι (R ∘L T) := by
    intro x
    let sx := absMidSummingInducedCLM ι hT' x
    refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le
      ⟨(‖R‖ : 𝕜) • sx.normElem, rfl⟩ fun n ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, StrongSeqSpace.ι_normElem]
    dsimp only [sx]
    rw [absMidSummingInducedCLM_toSeq]
    simp only [ContinuousLinearMap.comp_apply, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
    exact R.le_opNorm (T (x.toSeq n))
  refine ⟨(mem_absMidSummingOperators_iff ι).2 hMaps, ?_⟩
  rw [absMidSummingGauge_eq_opENorm ι hMaps, absMidSummingGauge_eq_opENorm ι hT']
  have hle : ‖absMidSummingInducedCLM ι hMaps‖ ≤ ‖R‖ * ‖absMidSummingInducedCLM ι hT'‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    let sRT := absMidSummingInducedCLM ι hMaps x
    let sT := absMidSummingInducedCLM ι hT' x
    have hseq : ‖sRT‖ ≤ ‖R‖ * ‖sT‖ := by
      rw [StrongSeqSpace.norm_def]
      refine ((Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le
        (y := (‖R‖ : 𝕜) • sT.normElem) fun n ↦ ?_).trans_eq ?_
      · rw [StrongSeqSpace.ι_normElem, map_smul, Pi.smul_apply, smul_eq_mul,
          StrongSeqSpace.ι_normElem]
        dsimp only [sRT, sT]
        rw [absMidSummingInducedCLM_toSeq, absMidSummingInducedCLM_toSeq]
        simp only [ContinuousLinearMap.comp_apply, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _)]
        exact R.le_opNorm (T (x.toSeq n))
      · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg R),
          ← StrongSeqSpace.norm_def]
    calc ‖sRT‖ ≤ ‖R‖ * ‖sT‖ := hseq
      _ ≤ ‖R‖ * (‖absMidSummingInducedCLM ι hT'‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((absMidSummingInducedCLM ι hT').le_opNorm x) (norm_nonneg R)
      _ = (‖R‖ * ‖absMidSummingInducedCLM ι hT'‖) * ‖x‖ := by ring
  calc ‖absMidSummingInducedCLM ι hMaps‖ₑ
      ≤ ENNReal.ofReal (‖R‖ * ‖absMidSummingInducedCLM ι hT'‖) := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hle
    _ = ‖R‖ₑ * ‖absMidSummingInducedCLM ι hT'‖ₑ := by
        rw [ENNReal.ofReal_mul (norm_nonneg R), ofReal_norm, ofReal_norm]

/-- Right composition with `S : X₀ →L[𝕜] X` preserves `absMidSummingOperators` and scales the
gauge by at most `‖S‖ₑ` (Theorem 4.4). -/
theorem comp_right_mem_absMidSummingOperators {T : X →L[𝕜] Y}
    (hT : T ∈ absMidSummingOperators ι X Y) (S : X₀ →L[𝕜] X) :
    T ∘L S ∈ absMidSummingOperators ι X₀ Y ∧
      absMidSummingGauge ι X₀ Y (T ∘L S) ≤ absMidSummingGauge ι X Y T * ‖S‖ₑ := by
  have hT' := (mem_absMidSummingOperators_iff ι).1 hT
  have hS_mid (x : MidSeqSpace ι X₀) :
      ∀ F : WeakStarSeqSpace ι X, (fun n ↦ (‖F.evalCLM (S (x.toSeq n))‖ : 𝕜)) ∈ Set.range ι := by
    intro F
    let FS : WeakStarSeqSpace ι X₀ :=
      ⟨fun n ↦ (F.toSeq n).comp S, fun u ↦ F.mem_weakStarSeq (S u)⟩
    have hFS_eq : ∀ u, FS.evalCLM u = F.evalCLM (S u) := fun u ↦
      (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp [WeakStarSeqSpace.ι_evalCLM, FS])
    simpa only [hFS_eq] using x.mem_midSeq FS
  let midComp (x : MidSeqSpace ι X₀) : MidSeqSpace ι X := ⟨fun n ↦ S (x.toSeq n), hS_mid x⟩
  have hmidComp_norm (x : MidSeqSpace ι X₀) : ‖midComp x‖ ≤ ‖S‖ * ‖x‖ := by
    rw [MidSeqSpace.norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
    let FS : WeakStarSeqSpace ι X₀ :=
      ⟨fun n ↦ (F.toSeq n).comp S, fun u ↦ F.mem_weakStarSeq (S u)⟩
    have hFS_eval : FS.evalCLM = F.evalCLM.comp S :=
      ContinuousLinearMap.ext fun u ↦
        (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp [WeakStarSeqSpace.ι_evalCLM, FS])
    have hFS_norm : ‖FS‖ ≤ ‖F‖ * ‖S‖ := by
      rw [WeakStarSeqSpace.norm_def, hFS_eval]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    have heq : (midComp x).evalCLM F = x.evalCLM FS :=
      StrongSeqSpace.ext (funext fun n ↦ by
        simp only [MidSeqSpace.evalCLM_toSeq, midComp]
        exact (DFunLike.congr_fun hFS_eval (x.toSeq n)).symm)
    rw [heq]
    calc ‖x.evalCLM FS‖ ≤ ‖x‖ * ‖FS‖ := x.norm_eval_le FS
      _ ≤ ‖x‖ * (‖F‖ * ‖S‖) := mul_le_mul_of_nonneg_left hFS_norm (norm_nonneg x)
      _ = ‖S‖ * ‖x‖ * ‖F‖ := by ring
  have hMaps : MapsMidToStrong ι (T ∘L S) := fun x ↦ hT' (midComp x)
  refine ⟨(mem_absMidSummingOperators_iff ι).2 hMaps, ?_⟩
  rw [absMidSummingGauge_eq_opENorm ι hMaps, absMidSummingGauge_eq_opENorm ι hT']
  have hle : ‖absMidSummingInducedCLM ι hMaps‖ ≤ ‖absMidSummingInducedCLM ι hT'‖ * ‖S‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have heq : absMidSummingInducedCLM ι hMaps x = absMidSummingInducedCLM ι hT' (midComp x) :=
      StrongSeqSpace.ext (funext fun n ↦ rfl)
    rw [heq]
    calc ‖absMidSummingInducedCLM ι hT' (midComp x)‖
        ≤ ‖absMidSummingInducedCLM ι hT'‖ * ‖midComp x‖ :=
          (absMidSummingInducedCLM ι hT').le_opNorm (midComp x)
      _ ≤ ‖absMidSummingInducedCLM ι hT'‖ * (‖S‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hmidComp_norm x) (norm_nonneg _)
      _ = (‖absMidSummingInducedCLM ι hT'‖ * ‖S‖) * ‖x‖ := by ring
  calc ‖absMidSummingInducedCLM ι hMaps‖ₑ
      ≤ ENNReal.ofReal (‖absMidSummingInducedCLM ι hT'‖ * ‖S‖) := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hle
    _ = ‖absMidSummingInducedCLM ι hT'‖ₑ * ‖S‖ₑ := by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]

/-- The identity operator on the scalar field `𝕜` has
$\pi_\lambda^{\mathrm{mid}}(\mathrm{id}_{\mathbb{K}}) = 1$ (Theorem 4.4). -/
theorem norm_id_base_field_absMidSumming :
    ContinuousLinearMap.id 𝕜 𝕜 ∈ absMidSummingOperators ι 𝕜 𝕜 ∧
      absMidSummingGauge ι 𝕜 𝕜 (ContinuousLinearMap.id 𝕜 𝕜) = 1 := by
  have h1 : (ContinuousLinearMap.id 𝕜 𝕜 : 𝕜 →L[𝕜] 𝕜) =
      (ContinuousLinearMap.id 𝕜 𝕜 : StrongDual 𝕜 𝕜).smulRight (1 : 𝕜) := by
    ext; simp
  obtain ⟨hmem, hle⟩ := smulRight_mem_absMidSummingOperators ι
    (ContinuousLinearMap.id 𝕜 𝕜 : StrongDual 𝕜 𝕜) (1 : 𝕜)
  rw [← h1] at hmem hle
  simp only [ContinuousLinearMap.norm_id, norm_one, mul_one, ENNReal.ofReal_one] at hle
  refine ⟨hmem, le_antisymm hle ?_⟩
  have hge := (absMidSummingGauge ι 𝕜 𝕜).enorm_le (ContinuousLinearMap.id 𝕜 𝕜)
  rwa [← ofReal_norm, ContinuousLinearMap.norm_id, ENNReal.ofReal_one] at hge

/-- Maximality of $(\Pi_\lambda^{\mathrm{mid}}, \pi_\lambda^{\mathrm{mid}})$ (Theorem 4.4):
if `T : X →L[𝕜] Y` satisfies uniform finite-tuple bounds on every finite-dimensional subspace
`M = span(range x)` and finite-codimensional closed quotient `Y ⧸ L`, then `T` is absolutely mid
$\lambda$-summing with norm at most `C`. -/
theorem absMidSumming_maximal [Fact (IsAKSpace ι)] [Fact (HasFatouSeqProperty ι)]
    {T : X →L[𝕜] Y} {C : ℝ} (hC : 0 ≤ C)
    (hmax : ∀ (n : ℕ) (x : Fin n → X) (f : Fin n → StrongDual 𝕜 Y),
      (∀ i, ‖f i‖ ≤ 1) →
      let M : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range x)
      let L : Submodule 𝕜 Y := ⨅ i : Fin n, LinearMap.ker (f i : Y →ₗ[𝕜] 𝕜)
      have : IsClosed (L : Set Y) := by
        rw [Submodule.coe_iInf]
        exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (f i).cont
      let xM : Fin n → M := fun i ↦ ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
      ‖StrongSeqSpace.ofFin ι (fun i ↦ L.mkQL (T (xM i)))‖ ≤ C * ‖MidSeqSpace.ofFin (ι := ι) x‖) :
    T ∈ absMidSummingOperators ι X Y ∧
      absMidSummingGauge ι X Y T ≤ ENNReal.ofReal C := by
  classical
  refine mem_absMidSummingOperators_of_fin_bound ι hC fun n x ↦ ?_
  have hex (i : Fin n) : ∃ g : StrongDual 𝕜 Y, ‖g‖ ≤ 1 ∧ g (T (x i)) = (‖T (x i)‖ : 𝕜) := by
    rcases eq_or_ne (T (x i)) 0 with h0 | hne
    · exact ⟨0, by simp, by simp [h0]⟩
    · obtain ⟨g, hg1, hgx⟩ := exists_dual_vector 𝕜 (T (x i)) (norm_ne_zero_iff.2 hne)
      exact ⟨g, hg1.le, hgx⟩
  choose f hf_norm hf_eq using hex
  let M : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range x)
  let L : Submodule 𝕜 Y := ⨅ i : Fin n, LinearMap.ker (f i : Y →ₗ[𝕜] 𝕜)
  have : IsClosed (L : Set Y) := by
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (f i).cont
  let xM : Fin n → M := fun i ↦ ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hcoord (i : Fin n) : ‖T (x i)‖ ≤ ‖L.mkQL (T (xM i))‖ := by
    have hker : L ≤ LinearMap.ker (f i : Y →ₗ[𝕜] 𝕜) :=
      iInf_le (fun j : Fin n ↦ LinearMap.ker (f j : Y →ₗ[𝕜] 𝕜)) i
    let fBar : StrongDual 𝕜 (Y ⧸ L) := L.liftQL (f i) hker
    have hfBar_norm : ‖fBar‖ ≤ 1 :=
      (Submodule.norm_liftQL_le L (f i) hker).trans (hf_norm i)
    have heq_val : fBar (L.mkQL (T (xM i))) = (‖T (x i)‖ : 𝕜) := by
      change f i (T (x i)) = (‖T (x i)‖ : 𝕜); exact hf_eq i
    have hnorm_val : ‖T (x i)‖ = ‖fBar (L.mkQL (T (xM i)))‖ := by
      rw [heq_val, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    rw [hnorm_val]
    exact (fBar.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hfBar_norm (norm_nonneg _)).trans_eq (one_mul _))
  have hmono : ‖StrongSeqSpace.ofFin ι (fun i ↦ T (x i))‖ ≤
      ‖StrongSeqSpace.ofFin ι (fun i ↦ L.mkQL (T (xM i)))‖ := by
    rw [StrongSeqSpace.norm_def, StrongSeqSpace.norm_def]
    refine (Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le fun k ↦ ?_
    rw [StrongSeqSpace.ι_normElem, StrongSeqSpace.ι_normElem]
    dsimp only
    rw [StrongSeqSpace.ofFin_toSeq, StrongSeqSpace.ofFin_toSeq]
    split_ifs with hk
    · simp only [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      exact hcoord ⟨k, hk⟩
    · simp
  exact hmono.trans (hmax n x f hf_norm)

end BanachOperatorIdeal

end Papers.arxiv_2405_16846
