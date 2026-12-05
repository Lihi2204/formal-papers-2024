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

public import PaperLib.Analysis.SequenceSpace.BKSpace
public import PaperLib.Analysis.SequenceSpace.Basic
public import PaperLib.Analysis.SequenceSpace.KoetheDual
public import PaperLib.Analysis.SequenceSpace.VectorSequence
public import PaperLib.Analysis.SequenceSpace.VectorSequenceCore
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The Vector-Valued Mid Sequence Space $\lambda^{\mathrm{mid}}(X)$

Formalization of the first half of Section 3 of Aleena Philip and Deepika Baweja,
*"A generalised mid summability in Banach spaces"* (`arXiv:2405.16846v1`).

## Main declarations

* **Mid sequence space $\lambda^{\mathrm{mid}}(X)$**: `Papers.arxiv_2405_16846.MidSeqSpace`,
  `Papers.arxiv_2405_16846.MidSeqSpace.seqInStrongSeq`,
  `Papers.arxiv_2405_16846.MidSeqSpace.evalCLM`,
  `Papers.arxiv_2405_16846.MidSeqSpace.instNormedAddCommGroup`,
  `Papers.arxiv_2405_16846.MidSeqSpace.instNormedSpace`,
  `Papers.arxiv_2405_16846.MidSeqSpace.instCompleteSpace`,
  `Papers.arxiv_2405_16846.MidSeqSpace.norm_eq_sSup_weakStar`,
  `Papers.arxiv_2405_16846.MidSeqSpace.ofFin`,
  `Papers.arxiv_2405_16846.MidSeqSpace.prefixSeq`,
  `Papers.arxiv_2405_16846.MidSeqSpace.singleVec`,
  `Papers.arxiv_2405_16846.MidSeqSpace.norm_singleVec`.
* **Contractive chain $\lambda^s(X) \overset{1}{\hookrightarrow} \lambda^{\mathrm{mid}}(X)$
  and $\lambda^{\mathrm{mid}}(X) \overset{1}{\hookrightarrow} \lambda^w(X)$**:
  `Papers.arxiv_2405_16846.strongToMid`, `Papers.arxiv_2405_16846.midToWeak`,
  `Papers.arxiv_2405_16846.midSeqSpace_chain`.
* **Operator characterization**: `Papers.arxiv_2405_16846.mem_midSeq_iff_forall_clm`,
  `Papers.arxiv_2405_16846.MidSeqSpace.evalCLMOp`,
  `Papers.arxiv_2405_16846.norm_midSeqSpace_eq_sSup_clm`.

## Source correspondence

* Section 3, Definition 3.1: `MidSeqSpace`.
* Section 3, Proposition 3.1: `strongToMid`, `strongToMid_injective`, `norm_strongToMid_le_one`.
* Section 3, Proposition 3.2: `midToWeak`, `midToWeak_injective`, `norm_midToWeak_le_one`.
* Section 3, Proposition 3.3: `MidSeqSpace.evalCLM`, `MidSeqSpace.instNormedAddCommGroup`,
  `MidSeqSpace.instNormedSpace`, `MidSeqSpace.instCompleteSpace`,
  `MidSeqSpace.norm_eq_sSup_weakStar`.
* Section 3, Proposition 3.4: `midSeqSpace_chain`.
* Section 3, Proposition 3.5: `mem_midSeq_iff_forall_clm`, `MidSeqSpace.evalCLMOp`,
  `norm_midSeqSpace_eq_sSup_clm`.

## Formalization Notes

None in the results formalized in this file.
-/

public section

open Filter Function SequenceSpace Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2405_16846

/-! ### Section 1: The Vector-Valued Mid Sequence Space `MidSeqSpace` -/

/-- The vector-valued mid sequence space $\lambda^{\mathrm{mid}}(X)$ associated to `(E, ι)` and
`X`: sequences `(x_n)` in `X` such that `(F.evalCLM (x_n))` lies in `StrongSeqSpace ι E` for
every `F : WeakStarSeqSpace ι X`. -/
structure MidSeqSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] where
  /-- The underlying `X`-valued sequence. -/
  toSeq : ℕ → X
  /-- Proof that `(F.evalCLM (toSeq n))` has coordinate norms in `Set.range ι` for every
  `F : WeakStarSeqSpace ι X`. -/
  mem_midSeq : ∀ F : WeakStarSeqSpace ι X,
    (fun n ↦ (‖F.evalCLM (toSeq n)‖ : 𝕜)) ∈ Set.range ι

namespace MidSeqSpace

section BasicAndAlgebra

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

@[ext] theorem ext {x y : MidSeqSpace ι X} (h : x.toSeq = y.toSeq) : x = y := by
  cases x; cases y; simp_all

/-- View `(F.evalCLM (x.toSeq n))` as an element of `StrongSeqSpace ι E`. -/
noncomputable def seqInStrongSeq (x : MidSeqSpace ι X) (F : WeakStarSeqSpace ι X) :
    StrongSeqSpace ι E where
  toSeq n := F.evalCLM (x.toSeq n)
  mem_strongSeq := x.mem_midSeq F

@[simp] theorem seqInStrongSeq_toSeq (x : MidSeqSpace ι X) (F : WeakStarSeqSpace ι X) (n : ℕ) :
    (x.seqInStrongSeq F).toSeq n = F.evalCLM (x.toSeq n) := (rfl)

theorem add_mem_midSeq [Fact (IsNormalSeqSpace ι)] (u v : ℕ → X)
    (hu : ∀ F : WeakStarSeqSpace ι X, (fun n ↦ (‖F.evalCLM (u n)‖ : 𝕜)) ∈ Set.range ι)
    (hv : ∀ F : WeakStarSeqSpace ι X, (fun n ↦ (‖F.evalCLM (v n)‖ : 𝕜)) ∈ Set.range ι)
    (F : WeakStarSeqSpace ι X) :
    (fun n ↦ (‖F.evalCLM ((u + v) n)‖ : 𝕜)) ∈ Set.range ι := by
  let su : StrongSeqSpace ι E := ⟨fun n ↦ F.evalCLM (u n), hu F⟩
  let sv : StrongSeqSpace ι E := ⟨fun n ↦ F.evalCLM (v n), hv F⟩
  refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le (su + sv).mem_strongSeq fun n ↦ ?_
  rw [Pi.add_apply, map_add]
  have h1 : ‖(‖F.evalCLM (u n) + F.evalCLM (v n)‖ : 𝕜)‖ =
      ‖F.evalCLM (u n) + F.evalCLM (v n)‖ := by simp
  have h2 : ‖(‖(su + sv).toSeq n‖ : 𝕜)‖ = ‖F.evalCLM (u n) + F.evalCLM (v n)‖ := by
    rw [StrongSeqSpace.toSeq_add]; dsimp [su, sv]; simp
  rw [h1, h2]

theorem smul_mem_midSeq [Fact (IsNormalSeqSpace ι)] (c : 𝕜) (u : ℕ → X)
    (hu : ∀ F : WeakStarSeqSpace ι X, (fun n ↦ (‖F.evalCLM (u n)‖ : 𝕜)) ∈ Set.range ι)
    (F : WeakStarSeqSpace ι X) :
    (fun n ↦ (‖F.evalCLM ((c • u) n)‖ : 𝕜)) ∈ Set.range ι := by
  let su : StrongSeqSpace ι E := ⟨fun n ↦ F.evalCLM (u n), hu F⟩
  refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le (c • su).mem_strongSeq fun n ↦ ?_
  rw [Pi.smul_apply, map_smul]
  have h1 : ‖(‖c • F.evalCLM (u n)‖ : 𝕜)‖ = ‖c • F.evalCLM (u n)‖ := by simp
  have h2 : ‖(‖(c • su).toSeq n‖ : 𝕜)‖ = ‖c • F.evalCLM (u n)‖ := by
    rw [StrongSeqSpace.toSeq_smul]; dsimp [su]; simp
  rw [h1, h2]

instance instAddCommGroup [Fact (IsNormalSeqSpace ι)] : AddCommGroup (MidSeqSpace ι X) where
  zero := ⟨fun _ ↦ 0, fun _ ↦ ⟨0, funext fun _ ↦ by simp⟩⟩
  add x y := ⟨x.toSeq + y.toSeq, add_mem_midSeq x.toSeq y.toSeq x.2 y.2⟩
  neg x := ⟨fun n ↦ -x.toSeq n, fun F ↦ by simpa only [map_neg, norm_neg] using x.mem_midSeq F⟩
  sub x y := ⟨x.toSeq - y.toSeq, by
    rw [sub_eq_add_neg]; exact add_mem_midSeq x.toSeq (-y.toSeq) x.2
      (fun F ↦ by simpa only [Pi.neg_apply, map_neg, norm_neg] using y.mem_midSeq F)⟩
  nsmul n x := ⟨n • x.toSeq, by
    simpa only [← Nat.cast_smul_eq_nsmul 𝕜 n x.toSeq] using smul_mem_midSeq (n : 𝕜) x.toSeq x.2⟩
  zsmul n x := ⟨n • x.toSeq, by
    simpa only [← Int.cast_smul_eq_zsmul 𝕜 n x.toSeq] using smul_mem_midSeq (n : 𝕜) x.toSeq x.2⟩
  zero_add x := ext (funext fun n ↦ zero_add (x.toSeq n))
  add_zero x := ext (funext fun n ↦ add_zero (x.toSeq n))
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ n x := ext (succ_nsmul x.toSeq n)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change (((n + 1 : ℕ) : ℤ) • x.toSeq) = (n : ℤ) • x.toSeq + x.toSeq
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (by
    change (Int.negSucc n • x.toSeq) = -((n.succ : ℤ) • x.toSeq)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := ext (funext fun n ↦ neg_add_cancel (x.toSeq n))
  add_comm _ _ := ext (add_comm _ _); add_assoc _ _ _ := ext (add_assoc _ _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

instance instModule [Fact (IsNormalSeqSpace ι)] : Module 𝕜 (MidSeqSpace ι X) where
  smul c x := ⟨c • x.toSeq, smul_mem_midSeq c x.toSeq x.2⟩
  one_smul _ := ext (one_smul _ _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (funext fun _ ↦ smul_zero _); smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _); zero_smul x := ext (zero_smul 𝕜 x.toSeq)

@[simp] theorem toSeq_zero [Fact (IsNormalSeqSpace ι)] (n : ℕ) :
    (0 : MidSeqSpace ι X).toSeq n = 0 := rfl
@[simp] theorem toSeq_add [Fact (IsNormalSeqSpace ι)] (x y : MidSeqSpace ι X) :
    (x + y).toSeq = x.toSeq + y.toSeq := rfl
@[simp] theorem toSeq_neg [Fact (IsNormalSeqSpace ι)] (x : MidSeqSpace ι X) (n : ℕ) :
    (-x).toSeq n = -x.toSeq n := rfl
@[simp] theorem toSeq_sub [Fact (IsNormalSeqSpace ι)] (x y : MidSeqSpace ι X) :
    (x - y).toSeq = x.toSeq - y.toSeq := rfl
@[simp] theorem toSeq_smul [Fact (IsNormalSeqSpace ι)] (c : 𝕜) (x : MidSeqSpace ι X) :
    (c • x).toSeq = c • x.toSeq := rfl

end BasicAndAlgebra

section EvalCLMAndNorm

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [CompleteSpace E] in
private theorem norm_coord_strongSeq_le (z : StrongSeqSpace ι E) (n : ℕ) :
    ‖z.toSeq n‖ * ‖(Fact.out : HasFinSpanSeq ι).unitVec n‖ ≤ ‖z‖ := by
  have hSpan : HasFinSpanSeq ι := Fact.out
  have hc := (Fact.out : IsMonotoneSeqNorm ι).coord_mul_norm_unit_le
    (hSpan.apply_unitVec n) z.normElem
  rwa [StrongSeqSpace.ι_normElem, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    ← StrongSeqSpace.norm_def] at hc

omit [CompleteSpace E] in
private theorem tendsto_coord_strongSeq {u : ℕ → StrongSeqSpace ι E} {y : StrongSeqSpace ι E}
    (hu : Tendsto u atTop (𝓝 y)) (n : ℕ) :
    Tendsto (fun m ↦ (u m).toSeq n) atTop (𝓝 (y.toSeq n)) := by
  have hSpan : HasFinSpanSeq ι := Fact.out
  have hpos : 0 < ‖hSpan.unitVec n‖ := hSpan.norm_unitVec_pos n
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (by simpa only [zero_div] using
      (tendsto_iff_norm_sub_tendsto_zero.1 hu).div_const ‖hSpan.unitVec n‖)
  rw [le_div_iff₀ hpos]
  simpa only [StrongSeqSpace.toSeq_sub, Pi.sub_apply] using norm_coord_strongSeq_le (u m - y) n

private noncomputable def evalLM (x : MidSeqSpace ι X) :
    WeakStarSeqSpace ι X →ₗ[𝕜] StrongSeqSpace ι E where
  toFun := x.seqInStrongSeq
  map_add' F G := StrongSeqSpace.ext (funext fun n ↦ by simp [WeakStarSeqSpace.evalCLM_add])
  map_smul' c F := StrongSeqSpace.ext (funext fun n ↦ by simp [WeakStarSeqSpace.evalCLM_smul])

/-- The continuous linear evaluation operator `WeakStarSeqSpace ι X →L[𝕜] StrongSeqSpace ι E`
associated to `x : MidSeqSpace ι X` via the Closed Graph Theorem. -/
noncomputable def evalCLM (x : MidSeqSpace ι X) :
    WeakStarSeqSpace ι X →L[𝕜] StrongSeqSpace ι E :=
  ContinuousLinearMap.ofSeqClosedGraph (g := evalLM x) fun s F y hsF hsy ↦
    StrongSeqSpace.ext (funext fun n ↦ by
      have h1 : Tendsto (fun m ↦ ((evalLM x) (s m)).toSeq n) atTop
          (𝓝 (((evalLM x) F).toSeq n)) := by
        have heval : Tendsto (fun m ↦ (s m).evalCLM) atTop (𝓝 F.evalCLM) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          simpa only [← WeakStarSeqSpace.evalCLM_sub, ← WeakStarSeqSpace.norm_def] using
            tendsto_iff_norm_sub_tendsto_zero.1 hsF
        change Tendsto (fun m ↦ ContinuousLinearMap.apply 𝕜 E (x.toSeq n) (s m).evalCLM) atTop
          (𝓝 (ContinuousLinearMap.apply 𝕜 E (x.toSeq n) F.evalCLM))
        exact (ContinuousLinearMap.apply 𝕜 E (x.toSeq n)).continuous.tendsto F.evalCLM |>.comp heval
      exact tendsto_nhds_unique (tendsto_coord_strongSeq hsy n) h1)

@[simp] theorem evalCLM_apply (x : MidSeqSpace ι X) (F : WeakStarSeqSpace ι X) :
    x.evalCLM F = x.seqInStrongSeq F := (rfl)
theorem evalCLM_toSeq (x : MidSeqSpace ι X) (F : WeakStarSeqSpace ι X) (n : ℕ) :
    (x.evalCLM F).toSeq n = F.evalCLM (x.toSeq n) := (rfl)

theorem evalCLM_zero : (0 : MidSeqSpace ι X).evalCLM = 0 := by ext F n; simp
theorem evalCLM_add (x y : MidSeqSpace ι X) : (x + y).evalCLM = x.evalCLM + y.evalCLM := by
  ext F n; simp
theorem evalCLM_neg (x : MidSeqSpace ι X) : (-x).evalCLM = -x.evalCLM := by ext F n; simp
theorem evalCLM_sub (x y : MidSeqSpace ι X) : (x - y).evalCLM = x.evalCLM - y.evalCLM := by
  ext F n; simp
theorem evalCLM_smul (c : 𝕜) (x : MidSeqSpace ι X) : (c • x).evalCLM = c • x.evalCLM := by
  ext F n; simp

omit [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)] in
private theorem singleFunctional_evalCLM (f : StrongDual 𝕜 X) (v : X) :
    (WeakStarSeqSpace.singleFunctional ι f).evalCLM v =
      f v • (Fact.out : HasFinSpanSeq ι).unitVec 0 := by
  have hBK : IsBKSpace ι := Fact.out; have hSpan : HasFinSpanSeq ι := Fact.out
  refine hBK.injective (funext fun k ↦ ?_)
  simp only [WeakStarSeqSpace.ι_evalCLM, WeakStarSeqSpace.singleFunctional_toSeq,
    map_smul, Pi.smul_apply, hSpan.apply_unitVec, smul_eq_mul, unitSeq_apply]
  split_ifs <;> simp

private theorem evalCLM_injective : Function.Injective (evalCLM (ι := ι) (X := X)) := by
  intro x y hxy; ext n; by_contra h0
  obtain ⟨f, _, hf⟩ := exists_dual_vector 𝕜 (x.toSeq n - y.toSeq n)
    (norm_ne_zero_iff.2 (sub_ne_zero.2 h0))
  let F := WeakStarSeqSpace.singleFunctional ι f
  have hFx : F.evalCLM (x.toSeq n) = F.evalCLM (y.toSeq n) := by
    rw [← evalCLM_toSeq x F n, ← evalCLM_toSeq y F n, hxy]
  have h1 : f (x.toSeq n) = f (y.toSeq n) := by
    have h0' := congrArg (fun e ↦ ι e 0) hFx
    simpa only [F, WeakStarSeqSpace.ι_evalCLM, WeakStarSeqSpace.singleFunctional_toSeq,
      ↓reduceIte] using h0'
  rw [map_sub, h1, sub_self] at hf
  exact sub_ne_zero.2 h0 (norm_eq_zero.1 (RCLike.ofReal_eq_zero.1 hf.symm))

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (MidSeqSpace ι X) where
  norm x := ‖x.evalCLM‖
  dist x y := ‖(x - y).evalCLM‖
  dist_self x := by rw [sub_self, evalCLM_zero, norm_zero]
  dist_comm x y := by rw [← neg_sub, evalCLM_neg, norm_neg]
  dist_triangle x y z := by
    have h : x - z = (x - y) + (y - z) := by abel
    rw [h, evalCLM_add]; exact norm_add_le _ _
  eq_of_dist_eq_zero {x y} h := by
    change ‖(x - y).evalCLM‖ = 0 at h; rw [norm_eq_zero] at h
    exact sub_eq_zero.1 (evalCLM_injective (by rw [h, evalCLM_zero]))
  dist_eq x y := by rw [neg_add_eq_sub, ← neg_sub x y, evalCLM_neg, norm_neg]

theorem norm_def (x : MidSeqSpace ι X) : ‖x‖ = ‖x.evalCLM‖ := rfl

theorem norm_eval_le (x : MidSeqSpace ι X) (F : WeakStarSeqSpace ι X) :
    ‖x.evalCLM F‖ ≤ ‖x‖ * ‖F‖ := x.evalCLM.le_opNorm F

/-- Supremum formula for `‖x‖` over the closed unit ball of `WeakStarSeqSpace ι X`. -/
theorem norm_eq_sSup_weakStar (x : MidSeqSpace ι X) :
    ‖x‖ = sSup {‖x.seqInStrongSeq F‖ | F ∈ Metric.closedBall (0 : WeakStarSeqSpace ι X) 1} := by
  let S : Set ℝ := {‖x.seqInStrongSeq F‖ | F ∈ Metric.closedBall (0 : WeakStarSeqSpace ι X) 1}
  have hS_ne : S.Nonempty := ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by
    rw [← evalCLM_apply, map_zero, norm_zero]⟩
  have hS_ub : ∀ r ∈ S, r ≤ ‖x‖ := by
    rintro _ ⟨F, hF, rfl⟩
    have hF1 : ‖F‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hF
    rw [← evalCLM_apply]
    exact (x.norm_eval_le F).trans ((mul_le_mul_of_nonneg_left hF1 (norm_nonneg x)).trans_eq
      (mul_one _))
  have hS_bdd : BddAbove S := ⟨‖x‖, hS_ub⟩
  refine le_antisymm ?_ (csSup_le hS_ne hS_ub)
  rw [norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sSup_nonneg <| by
    rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _) fun F ↦ ?_
  rcases eq_or_ne F 0 with rfl | hF0
  · simp [← evalCLM_apply]
  · have hFpos : 0 < ‖F‖ := norm_pos_iff.2 hF0
    let G : WeakStarSeqSpace ι X := ((‖F‖⁻¹ : ℝ) : 𝕜) • F
    have hG_mem : G ∈ Metric.closedBall (0 : WeakStarSeqSpace ι X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.2 hFpos.le), inv_mul_cancel₀ hFpos.ne']
    have hG_le : ‖x.seqInStrongSeq G‖ ≤ sSup S := le_csSup hS_bdd ⟨G, hG_mem, rfl⟩
    have hscale : ‖x.evalCLM F‖ = ‖F‖ * ‖x.seqInStrongSeq G‖ := by
      rw [← evalCLM_apply x G, map_smul, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.2 hFpos.le), ← mul_assoc, mul_inv_cancel₀ hFpos.ne', one_mul]
    rw [hscale, mul_comm]; exact mul_le_mul_of_nonneg_right hG_le (norm_nonneg F)

noncomputable instance instNormedSpace : NormedSpace 𝕜 (MidSeqSpace ι X) where
  norm_smul_le c x := by rw [norm_def, norm_def, evalCLM_smul, norm_smul]

noncomputable instance instCompleteSpace : CompleteSpace (MidSeqSpace ι X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hSpan : HasFinSpanSeq ι := Fact.out
  have hcoord_cauchy (k : ℕ) : CauchySeq fun n ↦ (u n).toSeq k := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    have hpos : 0 < ‖hSpan.unitVec k‖ := hSpan.norm_unitVec_pos k
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε * ‖hSpan.unitVec k‖) (mul_pos hε hpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hdist : ‖u m - u n‖ < ε * ‖hSpan.unitVec k‖ := by
      simpa only [dist_eq_norm] using hN m hm n hn
    have hle : ‖(u m).toSeq k - (u n).toSeq k‖ ≤ ‖u m - u n‖ / ‖hSpan.unitVec k‖ := by
      refine NormedSpace.norm_le_dual_bound 𝕜 _ (div_nonneg (norm_nonneg _) hpos.le) fun f ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      let F := WeakStarSeqSpace.singleFunctional ι f
      have hF_norm : ‖F‖ = ‖f‖ * ‖hSpan.unitVec 0‖ := WeakStarSeqSpace.norm_singleFunctional f
      have h0pos : 0 < ‖hSpan.unitVec 0‖ := hSpan.norm_unitVec_pos 0
      have hc := norm_coord_strongSeq_le ((u m - u n).evalCLM F) k
      rw [evalCLM_toSeq, toSeq_sub, Pi.sub_apply, singleFunctional_evalCLM, norm_smul] at hc
      have hle2 : (‖f ((u m).toSeq k - (u n).toSeq k)‖ * ‖hSpan.unitVec k‖) * ‖hSpan.unitVec 0‖ ≤
          (‖u m - u n‖ * ‖f‖) * ‖hSpan.unitVec 0‖ := by
        calc (‖f ((u m).toSeq k - (u n).toSeq k)‖ * ‖hSpan.unitVec k‖) * ‖hSpan.unitVec 0‖
            = (‖f ((u m).toSeq k - (u n).toSeq k)‖ * ‖hSpan.unitVec 0‖) * ‖hSpan.unitVec k‖ := by
                ring
          _ ≤ ‖(u m - u n).evalCLM F‖ := hc
          _ ≤ ‖u m - u n‖ * ‖F‖ := (u m - u n).norm_eval_le F
          _ = (‖u m - u n‖ * ‖f‖) * ‖hSpan.unitVec 0‖ := by rw [hF_norm]; ring
      exact le_of_mul_le_mul_right hle2 h0pos
    exact hle.trans_lt ((div_lt_iff₀ hpos).2 hdist)
  choose x hx_lim using fun k ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy k)
  have hop_cauchy : CauchySeq fun n ↦ (u n).evalCLM := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simpa only [dist_eq_norm, ← evalCLM_sub, ← norm_def] using hN m hm n hn
  obtain ⟨T, hT_lim⟩ := cauchySeq_tendsto_of_complete hop_cauchy
  have hT_eq (F : WeakStarSeqSpace ι X) (k : ℕ) : (T F).toSeq k = F.evalCLM (x k) := by
    have h1 : Tendsto (fun n ↦ ((u n).evalCLM F).toSeq k) atTop (𝓝 ((T F).toSeq k)) :=
      tendsto_coord_strongSeq ((ContinuousLinearMap.apply 𝕜 (StrongSeqSpace ι E)
        F).continuous.tendsto T |>.comp hT_lim) k
    have h2 : Tendsto (fun n ↦ ((u n).evalCLM F).toSeq k) atTop (𝓝 (F.evalCLM (x k))) := by
      have hfn : (fun n ↦ ((u n).evalCLM F).toSeq k) = fun n ↦ F.evalCLM ((u n).toSeq k) :=
        funext fun n ↦ evalCLM_toSeq (u n) F k
      rw [hfn]; exact (F.evalCLM.continuous.tendsto (x k)).comp (hx_lim k)
    exact tendsto_nhds_unique h1 h2
  let xSeq : MidSeqSpace ι X := ⟨x, fun F ↦ by simpa only [← hT_eq F] using (T F).mem_strongSeq⟩
  refine ⟨xSeq, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hT_lim ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hxSeq_eval : xSeq.evalCLM = T :=
    ContinuousLinearMap.ext fun F ↦ StrongSeqSpace.ext (funext fun k ↦ by
      rw [evalCLM_toSeq, hT_eq F k])
  simpa only [dist_eq_norm, norm_def, evalCLM_sub, hxSeq_eval] using hN n hn

section PrefixOfFinAndSingle

/-- Embed a finite tuple `v : Fin n → X` into `MidSeqSpace ι X` by padding with zeros. -/
def ofFin {n : ℕ} (v : Fin n → X) : MidSeqSpace ι X where
  toSeq k := if hk : k < n then v ⟨k, hk⟩ else 0
  mem_midSeq F := by
    have heq : (fun k ↦ (‖F.evalCLM (if hk : k < n then v ⟨k, hk⟩ else 0)‖ : 𝕜)) =
        fun k ↦ (‖(StrongSeqSpace.ofFin ι (fun j ↦ F.evalCLM (v j))).toSeq k‖ : 𝕜) := by
      ext k; simp only [StrongSeqSpace.ofFin_toSeq]; split_ifs <;> simp
    rw [heq]; exact (StrongSeqSpace.ofFin ι (fun j ↦ F.evalCLM (v j))).mem_strongSeq

omit [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)] in
@[simp] theorem ofFin_toSeq {n : ℕ} (v : Fin n → X) (k : ℕ) :
    (ofFin (ι := ι) v).toSeq k = if hk : k < n then v ⟨k, hk⟩ else 0 := (rfl)

/-- Truncate `x : MidSeqSpace ι X` to coordinates `k < N`, zeroing `k ≥ N`. -/
def prefixSeq (x : MidSeqSpace ι X) (N : ℕ) : MidSeqSpace ι X where
  toSeq k := if k < N then x.toSeq k else 0
  mem_midSeq F := by
    have heq : (fun k ↦ (‖F.evalCLM (if k < N then x.toSeq k else 0)‖ : 𝕜)) =
        fun k ↦ (‖((x.seqInStrongSeq F).prefixSeq N).toSeq k‖ : 𝕜) := by
      ext k; simp only [StrongSeqSpace.prefixSeq_toSeq, seqInStrongSeq_toSeq]
      split_ifs <;> simp
    rw [heq]; exact ((x.seqInStrongSeq F).prefixSeq N).mem_strongSeq

omit [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)] in
@[simp] theorem prefixSeq_toSeq (x : MidSeqSpace ι X) (N k : ℕ) :
    (x.prefixSeq N).toSeq k = if k < N then x.toSeq k else 0 := (rfl)

/-- Truncating an element of `MidSeqSpace ι X` does not increase its norm. -/
theorem prefix_norm_le (x : MidSeqSpace ι X) (N : ℕ) : ‖x.prefixSeq N‖ ≤ ‖x‖ := by
  rw [norm_def, norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F ↦ ?_
  have heq : (x.prefixSeq N).evalCLM F = (x.seqInStrongSeq F).prefixSeq N := by
    ext k; simp only [evalCLM_toSeq, prefixSeq_toSeq, StrongSeqSpace.prefixSeq_toSeq,
      seqInStrongSeq_toSeq]; split_ifs <;> simp
  rw [heq, ← evalCLM_apply]; exact ((x.seqInStrongSeq F).prefix_norm_le N).trans (x.norm_eval_le F)

/-- Place `x : X` at coordinate `0` and `0` elsewhere in `MidSeqSpace ι X`. -/
def singleVec (x : X) : MidSeqSpace ι X where
  toSeq n := if n = 0 then x else 0
  mem_midSeq F := by
    have hSpan : HasFinSpanSeq ι := Fact.out
    refine ⟨(‖F.evalCLM x‖ : 𝕜) • hSpan.unitVec 0, funext fun n ↦ ?_⟩
    simp only [map_smul, Pi.smul_apply, hSpan.apply_unitVec, smul_eq_mul, unitSeq_apply]
    split_ifs <;> simp

omit [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)] in
@[simp] theorem singleVec_toSeq (x : X) (n : ℕ) :
    (singleVec (ι := ι) x).toSeq n = if n = 0 then x else 0 := (rfl)

/-- Exact norm of `MidSeqSpace.singleVec`: `‖x‖ * ‖unitVec 0‖`. -/
theorem norm_singleVec (x : X) :
    ‖singleVec (ι := ι) x‖ = ‖x‖ * ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ := by
  have hBK : IsBKSpace ι := Fact.out; have hSpan : HasFinSpanSeq ι := Fact.out
  have hnorm_F (F : WeakStarSeqSpace ι X) :
      ‖(singleVec (ι := ι) x).evalCLM F‖ = ‖F.evalCLM x‖ * ‖hSpan.unitVec 0‖ := by
    have hElem : ((singleVec (ι := ι) x).evalCLM F).normElem =
        (‖F.evalCLM x‖ : 𝕜) • hSpan.unitVec 0 := hBK.injective (funext fun n ↦ by
      simp only [StrongSeqSpace.ι_normElem, evalCLM_toSeq, singleVec_toSeq, map_smul,
        Pi.smul_apply, hSpan.apply_unitVec, smul_eq_mul, unitSeq_apply]
      split_ifs <;> simp)
    rw [StrongSeqSpace.norm_def, hElem, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
  rw [norm_def]; refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
    rw [hnorm_F F]
    exact (mul_le_mul_of_nonneg_right (F.norm_eval_le x) (norm_nonneg _)).trans_eq (by ring)
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · obtain ⟨f, hf_norm, hf_x⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.2 hx)
      let F := WeakStarSeqSpace.singleFunctional ι f
      have hF_norm : ‖F‖ = ‖hSpan.unitVec 0‖ := by
        rw [WeakStarSeqSpace.norm_singleFunctional f, hf_norm, one_mul]
      have hFeval : ‖F.evalCLM x‖ = ‖x‖ * ‖hSpan.unitVec 0‖ := by
        rw [singleFunctional_evalCLM, hf_x, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _)]
      have hle : ‖(singleVec (ι := ι) x).evalCLM F‖ ≤ ‖(singleVec (ι := ι) x).evalCLM‖ * ‖F‖ :=
        (singleVec (ι := ι) x).evalCLM.le_opNorm F
      rw [hnorm_F F, hFeval, hF_norm] at hle
      exact le_of_mul_le_mul_right hle (hSpan.norm_unitVec_pos 0)

end PrefixOfFinAndSingle

end EvalCLMAndNorm

end MidSeqSpace

/-! ### Section 2: Contractive Chain `StrongSeqSpace → MidSeqSpace → WeakSeqSpace` -/

section ChainEmbeddings

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)] in
theorem norm_seqInStrongSeq_le (x : StrongSeqSpace ι X) (F : WeakStarSeqSpace ι X) :
    (fun n ↦ (‖F.evalCLM (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι := by
  refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le ⟨(‖F‖ : 𝕜) • x.normElem, rfl⟩ fun n ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, StrongSeqSpace.ι_normElem, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  exact F.norm_eval_le (x.toSeq n)

/-- Canonical continuous linear embedding $\lambda^s(X) \hookrightarrow \lambda^{\mathrm{mid}}(X)$
of norm at most `1`. -/
noncomputable def strongToMid : StrongSeqSpace ι X →L[𝕜] MidSeqSpace ι X :=
  LinearMap.mkContinuous
    { toFun x := ⟨x.toSeq, norm_seqInStrongSeq_le x⟩
      map_add' _ _ := MidSeqSpace.ext rfl
      map_smul' _ _ := MidSeqSpace.ext rfl }
    1
    fun x ↦ by
      rw [one_mul, MidSeqSpace.norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F ↦ ?_
      let y : MidSeqSpace ι X := ⟨x.toSeq, norm_seqInStrongSeq_le x⟩
      change ‖y.evalCLM F‖ ≤ ‖x‖ * ‖F‖
      rw [StrongSeqSpace.norm_def, StrongSeqSpace.norm_def]
      have hle : ∀ n, ‖ι (y.evalCLM F).normElem n‖ ≤ ‖ι ((‖F‖ : 𝕜) • x.normElem) n‖ := fun n ↦ by
        rw [StrongSeqSpace.ι_normElem]; dsimp only
        rw [MidSeqSpace.evalCLM_toSeq, map_smul, Pi.smul_apply, smul_eq_mul,
          StrongSeqSpace.ι_normElem, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), norm_mul,
          RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (norm_nonneg _), mul_comm ‖F‖ ‖x.toSeq n‖]
        exact (F.norm_eval_le (x.toSeq n)).trans_eq (mul_comm ‖F‖ ‖x.toSeq n‖)
      refine ((Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le hle).trans_eq ?_
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg F), mul_comm]

@[simp] theorem strongToMid_toSeq (x : StrongSeqSpace ι X) :
    (strongToMid x : MidSeqSpace ι X).toSeq = x.toSeq := (rfl)

theorem strongToMid_injective : Function.Injective (strongToMid (ι := ι) (X := X)) :=
  fun _ _ h ↦ StrongSeqSpace.ext (congrArg MidSeqSpace.toSeq h)

theorem norm_strongToMid_le_one : ‖strongToMid (ι := ι) (X := X)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

omit [Fact (IsMonotoneSeqNorm ι)] in
theorem mem_weakSeq_of_midSeq (x : MidSeqSpace ι X) (f : StrongDual 𝕜 X) :
    (fun n ↦ f (x.toSeq n)) ∈ Set.range ι := by
  have hBK : IsBKSpace ι := Fact.out; have hSpan : HasFinSpanSeq ι := Fact.out
  let F := WeakStarSeqSpace.singleFunctional ι f
  have hpos : 0 < ‖hSpan.unitVec 0‖ := hSpan.norm_unitVec_pos 0
  have hFeval (v : X) : F.evalCLM v = f v • hSpan.unitVec 0 := by
    refine hBK.injective (funext fun k ↦ ?_)
    simp only [F, WeakStarSeqSpace.ι_evalCLM, WeakStarSeqSpace.singleFunctional_toSeq,
      map_smul, Pi.smul_apply, hSpan.apply_unitVec, smul_eq_mul, unitSeq_apply]
    split_ifs <;> simp
  refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le
    ⟨((‖hSpan.unitVec 0‖⁻¹ : ℝ) : 𝕜) • (x.seqInStrongSeq F).normElem, rfl⟩ fun n ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, StrongSeqSpace.ι_normElem]; dsimp only
  rw [MidSeqSpace.seqInStrongSeq_toSeq, hFeval, norm_smul, norm_mul, RCLike.norm_ofReal,
    RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hpos.le),
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]

/-- Canonical continuous linear embedding $\lambda^{\mathrm{mid}}(X) \hookrightarrow \lambda^w(X)$
of norm at most `1`. -/
noncomputable def midToWeak : MidSeqSpace ι X →L[𝕜] WeakSeqSpace ι X :=
  LinearMap.mkContinuous
    { toFun x := ⟨x.toSeq, mem_weakSeq_of_midSeq x⟩
      map_add' _ _ := WeakSeqSpace.ext rfl
      map_smul' _ _ := WeakSeqSpace.ext rfl }
    1
    fun x ↦ by
      rw [one_mul, WeakSeqSpace.norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
      have hBK : IsBKSpace ι := Fact.out; have hSpan : HasFinSpanSeq ι := Fact.out
      let F := WeakStarSeqSpace.singleFunctional ι f
      have hpos : 0 < ‖hSpan.unitVec 0‖ := hSpan.norm_unitVec_pos 0
      have hFeval (v : X) : F.evalCLM v = f v • hSpan.unitVec 0 := by
        refine hBK.injective (funext fun k ↦ ?_)
        simp only [F, WeakStarSeqSpace.ι_evalCLM, WeakStarSeqSpace.singleFunctional_toSeq,
          map_smul, Pi.smul_apply, hSpan.apply_unitVec, smul_eq_mul, unitSeq_apply]
        split_ifs <;> simp
      let y : WeakSeqSpace ι X := ⟨x.toSeq, mem_weakSeq_of_midSeq x⟩
      change ‖y.evalCLM f‖ ≤ ‖x‖ * ‖f‖
      have hle' : ∀ n, ‖ι (y.evalCLM f) n‖ ≤
          ‖ι (((‖hSpan.unitVec 0‖⁻¹ : ℝ) : 𝕜) • (x.seqInStrongSeq F).normElem) n‖ := fun n ↦ by
        rw [WeakSeqSpace.ι_evalCLM, map_smul, Pi.smul_apply, smul_eq_mul,
          StrongSeqSpace.ι_normElem]; dsimp only
        rw [MidSeqSpace.seqInStrongSeq_toSeq, hFeval, norm_smul, norm_mul, RCLike.norm_ofReal,
          RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hpos.le),
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]
      calc ‖y.evalCLM f‖
          ≤ ‖((‖hSpan.unitVec 0‖⁻¹ : ℝ) : 𝕜) • (x.seqInStrongSeq F).normElem‖ :=
              (Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le hle'
        _ = ‖hSpan.unitVec 0‖⁻¹ * ‖x.evalCLM F‖ := by
              rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hpos.le),
                ← StrongSeqSpace.norm_def, MidSeqSpace.evalCLM_apply]
        _ ≤ ‖hSpan.unitVec 0‖⁻¹ * (‖x‖ * ‖F‖) :=
              mul_le_mul_of_nonneg_left (x.norm_eval_le F) (inv_nonneg.2 hpos.le)
        _ = ‖x‖ * ‖f‖ := by
              rw [WeakStarSeqSpace.norm_singleFunctional f]; field_simp [hpos.ne']

@[simp] theorem midToWeak_toSeq (x : MidSeqSpace ι X) :
    (midToWeak x : WeakSeqSpace ι X).toSeq = x.toSeq := (rfl)

theorem midToWeak_injective : Function.Injective (midToWeak (ι := ι) (X := X)) :=
  fun _ _ h ↦ MidSeqSpace.ext (congrArg WeakSeqSpace.toSeq h)

theorem norm_midToWeak_le_one : ‖midToWeak (ι := ι) (X := X)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Combined contractive chain $\lambda^s(X) \overset{1}{\hookrightarrow} \lambda^{\mathrm{mid}}(X)
\overset{1}{\hookrightarrow} \lambda^w(X)$. -/
theorem midSeqSpace_chain :
    Function.Injective (strongToMid (ι := ι) (X := X)) ∧
      ‖strongToMid (ι := ι) (X := X)‖ ≤ 1 ∧
      Function.Injective (midToWeak (ι := ι) (X := X)) ∧
      ‖midToWeak (ι := ι) (X := X)‖ ≤ 1 :=
  ⟨strongToMid_injective, norm_strongToMid_le_one, midToWeak_injective, norm_midToWeak_le_one⟩

end ChainEmbeddings

/-! ### Section 3: Operator Characterization of `MidSeqSpace` -/

section OperatorCharacterization

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

private theorem symm_weakStarEquiv_evalCLM (T : X →L[𝕜] E) :
    ((weakStarSeqSpaceEquivCLM ι X).symm T).evalCLM = T := by
  rw [← weakStarSeqSpaceEquivCLM_apply ι X]
  exact (weakStarSeqSpaceEquivCLM ι X).apply_symm_apply T

/-- A sequence `(x_n)` in `X` belongs to $\lambda^{\mathrm{mid}}(X)$ if and only if `(T (x_n))`
lies in $\lambda^s(\lambda)$ for every continuous linear operator `T : X →L[𝕜] E`. -/
theorem mem_midSeq_iff_forall_clm (x : ℕ → X) :
    (∀ F : WeakStarSeqSpace ι X, (fun n ↦ (‖F.evalCLM (x n)‖ : 𝕜)) ∈ Set.range ι) ↔
      ∀ T : X →L[𝕜] E, (fun n ↦ (‖T (x n)‖ : 𝕜)) ∈ Set.range ι := by
  refine ⟨fun h T ↦ ?_, fun h F ↦ h F.evalCLM⟩
  simpa only [symm_weakStarEquiv_evalCLM T] using h ((weakStarSeqSpaceEquivCLM ι X).symm T)

/-- Operator evaluation map `(X →L[𝕜] E) →L[𝕜] StrongSeqSpace ι E` associated to
`x : MidSeqSpace ι X`. -/
noncomputable def MidSeqSpace.evalCLMOp [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    [Fact (HasFinSpanSeq ι)] (x : MidSeqSpace ι X) :
    (X →L[𝕜] E) →L[𝕜] StrongSeqSpace ι E :=
  x.evalCLM.comp
    (weakStarSeqSpaceEquivCLM ι X).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem MidSeqSpace.evalCLMOp_toSeq [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
    (x : MidSeqSpace ι X) (T : X →L[𝕜] E) (n : ℕ) :
    (x.evalCLMOp T).toSeq n = T (x.toSeq n) := by
  change (x.evalCLM ((weakStarSeqSpaceEquivCLM ι X).symm T)).toSeq n = T (x.toSeq n)
  rw [MidSeqSpace.evalCLM_toSeq, symm_weakStarEquiv_evalCLM T]

/-- Operator norm equality `‖x.evalCLMOp‖ = ‖x‖`. -/
theorem MidSeqSpace.norm_evalCLMOp [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    [Fact (HasFinSpanSeq ι)] (x : MidSeqSpace ι X) :
    ‖x.evalCLMOp‖ = ‖x‖ := by
  rw [MidSeqSpace.norm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦ ?_
    change ‖x.evalCLM ((weakStarSeqSpaceEquivCLM ι X).symm T)‖ ≤ ‖x.evalCLM‖ * ‖T‖
    calc ‖x.evalCLM ((weakStarSeqSpaceEquivCLM ι X).symm T)‖
        ≤ ‖x.evalCLM‖ * ‖(weakStarSeqSpaceEquivCLM ι X).symm T‖ := x.evalCLM.le_opNorm _
      _ = ‖x.evalCLM‖ * ‖T‖ := by rw [(weakStarSeqSpaceEquivCLM ι X).symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F ↦ ?_
    have hF : x.evalCLM F = x.evalCLMOp (weakStarSeqSpaceEquivCLM ι X F) := by ext n; simp
    rw [hF]
    calc ‖x.evalCLMOp (weakStarSeqSpaceEquivCLM ι X F)‖
        ≤ ‖x.evalCLMOp‖ * ‖weakStarSeqSpaceEquivCLM ι X F‖ := x.evalCLMOp.le_opNorm _
      _ = ‖x.evalCLMOp‖ * ‖F‖ := by rw [(weakStarSeqSpaceEquivCLM ι X).norm_map]

/-- Supremum formula for `‖x‖` over the closed unit ball of `X →L[𝕜] E`. -/
theorem norm_midSeqSpace_eq_sSup_clm [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    [Fact (HasFinSpanSeq ι)] (x : MidSeqSpace ι X) :
    ‖x‖ = sSup {‖x.evalCLMOp T‖ | T ∈ Metric.closedBall (0 : X →L[𝕜] E) 1} := by
  rw [x.norm_eq_sSup_weakStar]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨weakStarSeqSpaceEquivCLM ι X F, ?_, ?_⟩
    · rwa [(weakStarSeqSpaceEquivCLM ι X).norm_map]
    · congr 1; ext n; simp
  · rintro ⟨T, hT, rfl⟩
    refine ⟨(weakStarSeqSpaceEquivCLM ι X).symm T, ?_, ?_⟩
    · rwa [(weakStarSeqSpaceEquivCLM ι X).symm.norm_map]
    · congr 1

end OperatorCharacterization

end Papers.arxiv_2405_16846
