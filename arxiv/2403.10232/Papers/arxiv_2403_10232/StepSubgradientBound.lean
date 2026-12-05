module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sajad Faramarzi, Farzan Haddadi,
Sajjad Amini, Masoud Ahookhosh, and Symeon Chatzinotas, "Over-fitting Control in Deep
Nonlinear Matrix Completion via Gradual Nonsmooth Regularization" (compiled TeX title:
"Matrix Completion via Nonsmooth Regularization of Fully Connected Neural Networks"),
arXiv:2403.10232 (v1), https://arxiv.org/abs/2403.10232. Original paper copyright (c)
2026 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See Papers/arxiv_2403_10232/README.md.
-/

public import Papers.arxiv_2403_10232.LyapunovDescent

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Step-$k$ Limiting Subgradient Bound for DNN-NSR (Appendix D)

This module formalizes the uniform hidden-layer Lipschitz estimate on parameter boxes and the
step-$k$ limiting subgradient relative-error bound from Appendix D of Faramarzi, Haddadi, Amini,
Ahookhosh, and Chatzinotas (`arXiv:2403.10232v1`) under standard Lean axioms:

1. **Uniform Lipschitz continuity of `hiddenOutput` on parameter boxes**: bounds
   `‖hiddenOutput ... θ₁ (colVec X q) i - hiddenOutput ... θ₂ (colVec X q) i‖` uniformly in
   `q, i` on `{θ | paramsLinfNorm θ ≤ M}` under `C^1` activations.
2. **Step-$k$ limiting subgradient relative-error bound (`\label{eq93}`–`\label{eq99}`)**:
   constructs an explicit limiting subgradient
   `w ∈ VariationalAnalysis.limitingSubdiff (totalObjectiveEReal ...) (ξ (k + 1))` via
   `TauCeti.toDual_prox_mem_limitingSubdiff` and separable subdifferential calculus, bounded by
   `b * (‖ξ (k + 1) - ξ k‖ + R.ω (k + 1) * ‖(ξ k).snd.snd - thetaPrev ξ k‖)`.

## Source correspondence

Read against `main.tex` (Appendix D, lines 1507–1577):
- Step-$k$ subgradient error estimates (`\label{eq93}`–`\label{eq99}`):
  `exists_limitingSubdiff_totalObjectiveEReal_step`,
  `exists_limitingSubdiff_totalObjectiveEReal_step_of_bounds`.
-/

public section

namespace Papers.arxiv_2403_10232

open Set Filter Matrix Optimization
open scoped Topology NNReal ENNReal Matrix InnerProductSpace RealInnerProductSpace

/-! ### 1. Uniform Lipschitz Bound for `hiddenOutput` on the Box `{θ | ‖θ‖_∞ ≤ M}` -/

section HiddenLipschitz

private lemma exists_hiddenOutput_lipschitz_on_ball {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} (hact : ∀ j, ContDiff ℝ 1 (act j))
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) {M : ℝ} (_hM : 0 ≤ M) :
    ∃ C_h ≥ (0 : ℝ), ∀ (q : Fin n) (i : Fin l) {θ₁ θ₂ : FCNNParams l d},
      paramsLinfNorm θ₁ ≤ M → paramsLinfNorm θ₂ ≤ M →
      ‖hiddenOutput l d act θ₁ (colVec X q) i - hiddenOutput l d act θ₂ (colVec X q) i‖ ≤
        C_h * ‖θ₁ - θ₂‖ := by
  have hbound_qi : ∀ (q : Fin n) (i : Fin l), ∃ B ≥ (0 : ℝ),
      ∀ {θ₁ θ₂ : FCNNParams l d}, paramsLinfNorm θ₁ ≤ M → paramsLinfNorm θ₂ ≤ M →
      ‖hiddenOutput l d act θ₁ (colVec X q) i - hiddenOutput l d act θ₂ (colVec X q) i‖ ≤
        B * ‖θ₁ - θ₂‖ := by
    intro q i
    let f : FCNNParams l d → EuclideanSpace ℝ (Fin (d i.castSucc.succ)) :=
      fun θ ↦ hiddenOutput l d act θ (colVec X q) i
    have hf1 : ContDiff ℝ 1 f := contDiff_hiddenOutput hact
    have hf_diff : Differentiable ℝ f := hf1.differentiable one_ne_zero
    have hf_cont : Continuous (fderiv ℝ f) := hf1.continuous_fderiv one_ne_zero
    obtain ⟨B₀, hB₀⟩ :=
      (isCompact_paramsLinfBall M).exists_bound_of_continuousOn hf_cont.continuousOn
    refine ⟨max B₀ 0, le_max_right B₀ 0, fun hθ₁ hθ₂ ↦ ?_⟩
    rw [norm_sub_rev (f _) (f _), norm_sub_rev _ _]
    exact (convex_paramsLinfBall M).norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf_diff z)
      (fun z hz ↦ (hB₀ z hz).trans (le_max_left B₀ 0)) hθ₂ hθ₁
  choose B hB_nn hB_lip using hbound_qi
  refine ⟨∑ q : Fin n, ∑ i : Fin l, B q i,
    Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun i _ ↦ hB_nn q i,
    fun q i θ₁ θ₂ hθ₁ hθ₂ ↦ ?_⟩
  have hle : B q i ≤ ∑ q' : Fin n, ∑ i' : Fin l, B q' i' :=
    (Finset.single_le_sum (fun i' _ ↦ hB_nn q i') (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun q' _ ↦ Finset.sum_nonneg fun i' _ ↦ hB_nn q' i')
        (Finset.mem_univ q))
  exact (hB_lip q i hθ₁ hθ₂).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

end HiddenLipschitz

/-! ### 2. Separable Decomposition & Step-$k$ Limiting Subgradient Error Bound -/

section StepSubgradientBound

private abbrev HFlat (l n : ℕ) (d : Fin (l + 2) → ℕ) : Type :=
  (p : Fin n × Fin l) → EuclideanSpace ℝ (Fin (d p.2.castSucc.succ))

private abbrev VFlat (l : ℕ) (d : Fin (l + 2) → ℕ) : Type :=
  (j : Fin (l + 1)) → LayerWeightSpace l d j

private abbrev StateFlat (l n : ℕ) (d : Fin (l + 2) → ℕ) : Type :=
  HFlat l n d × (VFlat l d × FCNNParams l d)

private noncomputable def dnnnsrBlockLinearEquiv (l n : ℕ) (d : Fin (l + 2) → ℕ) :
    DNNNSRState l n d ≃ₗ[ℝ] StateFlat l n d where
  toFun ξ := (fun p ↦ ξ.fst p.1 p.2, (fun j ↦ ξ.snd.fst j, ξ.snd.snd))
  invFun z := WithLp.toLp 2
    (WithLp.toLp 2 (fun q ↦ WithLp.toLp 2 (fun i ↦ z.1 (q, i))),
     WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ z.2.1 j), z.2.2))
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl rfl)
  map_smul' _ _ := Prod.ext rfl (Prod.ext rfl rfl)
  left_inv ξ := WithLp.ofLp_injective 2 (Prod.ext (by ext q i r; rfl)
    (WithLp.ofLp_injective 2 (Prod.ext (by ext j r c; rfl) rfl)))
  right_inv _ := Prod.ext rfl (Prod.ext rfl rfl)

private noncomputable def dnnnsrBlockEquiv (l n : ℕ) (d : Fin (l + 2) → ℕ) :
    DNNNSRState l n d ≃L[ℝ] StateFlat l n d :=
  (dnnnsrBlockLinearEquiv l n d).toContinuousLinearEquiv

private lemma dnnnsrBlockEquiv_apply_fst {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (ξ : DNNNSRState l n d) (p : Fin n × Fin l) :
    (dnnnsrBlockEquiv l n d ξ).1 p = ξ.fst p.1 p.2 := rfl

private lemma dnnnsrBlockEquiv_apply_snd_fst {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (ξ : DNNNSRState l n d) (j : Fin (l + 1)) :
    (dnnnsrBlockEquiv l n d ξ).2.1 j = ξ.snd.fst j := rfl

private lemma dnnnsrBlockEquiv_apply_snd_snd {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (ξ : DNNNSRState l n d) :
    (dnnnsrBlockEquiv l n d ξ).2.2 = ξ.snd.snd := rfl

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, EReal.coe_add]

private noncomputable def injH (l n : ℕ) (d : Fin (l + 2) → ℕ) (q : Fin n) (i : Fin l) :
    EuclideanSpace ℝ (Fin (d i.castSucc.succ)) →L[ℝ] DNNNSRState l n d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 (updateHiddenEntry 0 q i y, 0)
      map_add' := fun y₁ y₂ ↦ WithLp.ofLp_injective 2 (Prod.ext (by
        ext q' i' r
        by_cases hq : q' = q <;> by_cases hi : i' = i
        · subst hq hi; simp
        · subst hq; simp [updateHiddenEntry_apply_ne_layer _ _ hi]
        · simp [updateHiddenEntry_apply_ne_col _ hq]
        · simp [updateHiddenEntry_apply_ne_col _ hq]) (by simp))
      map_smul' := fun a y ↦ WithLp.ofLp_injective 2 (Prod.ext (by
        ext q' i' r
        by_cases hq : q' = q <;> by_cases hi : i' = i
        · subst hq hi; simp
        · subst hq; simp [updateHiddenEntry_apply_ne_layer _ _ hi]
        · simp [updateHiddenEntry_apply_ne_col _ hq]
        · simp [updateHiddenEntry_apply_ne_col _ hq]) (by simp)) }

private lemma injH_apply {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (q : Fin n) (i : Fin l) (y : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) :
    injH l n d q i y = WithLp.toLp 2 (updateHiddenEntry 0 q i y, 0) := rfl

private lemma injH_apply_fst_self {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (q : Fin n) (i : Fin l) (y : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) :
    (injH l n d q i y).fst q i = y := by
  change updateHiddenEntry 0 q i y q i = y
  rw [updateHiddenEntry_apply_self]

private lemma injH_apply_fst_ne {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {q q' : Fin n} {i i' : Fin l} (hne : (q', i') ≠ (q, i))
    (y : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) :
    (injH l n d q i y).fst q' i' = 0 := by
  change updateHiddenEntry 0 q i y q' i' = 0
  by_cases hq : q' = q
  · subst hq
    have hi : i' ≠ i := fun h ↦ hne (congrArg (q', ·) h)
    rw [updateHiddenEntry_apply_ne_layer _ _ hi]; rfl
  · rw [updateHiddenEntry_apply_ne_col _ hq]; rfl

private lemma injH_apply_snd {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (q : Fin n) (i : Fin l) (y : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) :
    (injH l n d q i y).snd = 0 := rfl

private lemma add_injH_eq {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (ξ : DNNNSRState l n d) (q : Fin n) (i : Fin l)
    (y : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) :
    ξ + injH l n d q i y =
      WithLp.toLp 2 (updateHiddenEntry ξ.fst q i (ξ.fst q i + y), ξ.snd) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · ext q' i' r
    change (ξ.fst q' i' + (injH l n d q i y).fst q' i') r = _
    by_cases hq' : q' = q
    · subst hq'
      by_cases hi' : i' = i
      · subst hi'; simp [injH_apply_fst_self]
      · have hne : (q', i') ≠ (q', i) := fun h ↦ hi' (Prod.ext_iff.mp h).2
        rw [injH_apply_fst_ne hne, add_zero, updateHiddenEntry_apply_ne_layer _ _ hi']
    · have hne : (q', i') ≠ (q, i) := fun h ↦ hq' (Prod.ext_iff.mp h).1
      rw [injH_apply_fst_ne hne, add_zero, updateHiddenEntry_apply_ne_col _ hq']
  · change ξ.snd + (injH l n d q i y).snd = ξ.snd
    rw [injH_apply_snd, add_zero]

private noncomputable def injV (l n : ℕ) (d : Fin (l + 2) → ℕ) (j : Fin (l + 1)) :
    LayerWeightSpace l d j →L[ℝ] DNNNSRState l n d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ WithLp.toLp 2 (0, WithLp.toLp 2 (updateWeightEntry 0 j Y, 0))
      map_add' := fun Y₁ Y₂ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp)
        (WithLp.ofLp_injective 2 (Prod.ext (by
          ext j' r c
          by_cases hj : j' = j
          · subst hj; simp
          · simp [updateWeightEntry_apply_ne _ hj]) (by simp))))
      map_smul' := fun a Y ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp)
        (WithLp.ofLp_injective 2 (Prod.ext (by
          ext j' r c
          by_cases hj : j' = j
          · subst hj; simp
          · simp [updateWeightEntry_apply_ne _ hj]) (by simp)))) }

private lemma injV_apply {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (j : Fin (l + 1)) (Y : LayerWeightSpace l d j) :
    injV l n d j Y = WithLp.toLp 2 (0, WithLp.toLp 2 (updateWeightEntry 0 j Y, 0)) := rfl

private lemma injV_apply_fst {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (j : Fin (l + 1)) (Y : LayerWeightSpace l d j) : (injV l n d j Y).fst = 0 := rfl

private lemma injV_apply_snd_fst_self {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (j : Fin (l + 1)) (Y : LayerWeightSpace l d j) : (injV l n d j Y).snd.fst j = Y := by
  change updateWeightEntry 0 j Y j = Y
  rw [updateWeightEntry_apply_self]

private lemma injV_apply_snd_fst_ne {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {j j' : Fin (l + 1)} (hne : j' ≠ j) (Y : LayerWeightSpace l d j) :
    (injV l n d j Y).snd.fst j' = 0 := by
  change updateWeightEntry 0 j Y j' = 0
  rw [updateWeightEntry_apply_ne _ hne]; rfl

private lemma injV_apply_snd_snd {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (j : Fin (l + 1)) (Y : LayerWeightSpace l d j) : (injV l n d j Y).snd.snd = 0 := rfl

private lemma add_injV_eq {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (ξ : DNNNSRState l n d) (j : Fin (l + 1)) (Y : LayerWeightSpace l d j) :
    ξ + injV l n d j Y =
      WithLp.toLp 2 (ξ.fst, WithLp.toLp 2 (updateWeightEntry ξ.snd.fst j (ξ.snd.fst j + Y),
        ξ.snd.snd)) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)))
  · change ξ.fst + (injV l n d j Y).fst = ξ.fst
    rw [injV_apply_fst, add_zero]
  · ext j' r c
    change (ξ.snd.fst j' + (injV l n d j Y).snd.fst j') r c = _
    by_cases hj' : j' = j
    · subst hj'; simp [injV_apply_snd_fst_self]
    · rw [injV_apply_snd_fst_ne hj', add_zero, updateWeightEntry_apply_ne _ hj']
  · change ξ.snd.snd + (injV l n d j Y).snd.snd = ξ.snd.snd
    rw [injV_apply_snd_snd, add_zero]

private noncomputable def injθ (l n : ℕ) (d : Fin (l + 2) → ℕ) :
    FCNNParams l d →L[ℝ] DNNNSRState l n d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dθ ↦ WithLp.toLp 2 (0, WithLp.toLp 2 (0, dθ))
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp)
        (WithLp.ofLp_injective 2 (Prod.ext (by simp) rfl)))
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp)
        (WithLp.ofLp_injective 2 (Prod.ext (by simp) rfl))) }

private lemma injθ_apply_fst {l n : ℕ} {d : Fin (l + 2) → ℕ} (dθ : FCNNParams l d) :
    (injθ l n d dθ).fst = 0 := rfl

private lemma injθ_apply_snd_fst {l n : ℕ} {d : Fin (l + 2) → ℕ} (dθ : FCNNParams l d) :
    (injθ l n d dθ).snd.fst = 0 := rfl

private lemma injθ_apply_snd_snd {l n : ℕ} {d : Fin (l + 2) → ℕ} (dθ : FCNNParams l d) :
    (injθ l n d dθ).snd.snd = dθ := rfl

private lemma add_injθ_eq {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (ξ : DNNNSRState l n d) (dθ : FCNNParams l d) :
    ξ + injθ l n d dθ =
      WithLp.toLp 2 (ξ.fst, WithLp.toLp 2 (ξ.snd.fst, ξ.snd.snd + dθ)) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)))
  · change ξ.fst + (injθ l n d dθ).fst = ξ.fst; rw [injθ_apply_fst, add_zero]
  · change ξ.snd.fst + (injθ l n d dθ).snd.fst = ξ.snd.fst; rw [injθ_apply_snd_fst, add_zero]
  · exact rfl

private def evalH (l n : ℕ) (d : Fin (l + 2) → ℕ) (q : Fin n) (i : Fin l) :
    DNNNSRState l n d →+ EuclideanSpace ℝ (Fin (d i.castSucc.succ)) where
  toFun v := v.fst q i
  map_zero' := rfl
  map_add' _ _ := rfl

private def evalV (l n : ℕ) (d : Fin (l + 2) → ℕ) (j : Fin (l + 1)) :
    DNNNSRState l n d →+ LayerWeightSpace l d j where
  toFun v := v.snd.fst j
  map_zero' := rfl
  map_add' _ _ := rfl

private def evalTheta (l n : ℕ) (d : Fin (l + 2) → ℕ) :
    DNNNSRState l n d →+ FCNNParams l d where
  toFun v := v.snd.snd
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma state_decomp {l n : ℕ} {d : Fin (l + 2) → ℕ} (v : DNNNSRState l n d) :
    v = (∑ q : Fin n, ∑ i : Fin l, injH l n d q i (v.fst q i)) +
      (∑ j : Fin (l + 1), injV l n d j (v.snd.fst j)) + injθ l n d v.snd.snd := by
  let rhs : DNNNSRState l n d :=
    (∑ q : Fin n, ∑ i : Fin l, injH l n d q i (v.fst q i)) +
      (∑ j : Fin (l + 1), injV l n d j (v.snd.fst j)) + injθ l n d v.snd.snd
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)))
  · ext q' i' r
    have hH : evalH l n d q' i' rhs = v.fst q' i' := by
      dsimp only [rhs]
      simp only [map_add, map_sum]
      change (∑ q : Fin n, ∑ i : Fin l, (injH l n d q i (v.fst q i)).fst q' i') +
        (∑ j : Fin (l + 1), (injV l n d j (v.snd.fst j)).fst q' i') +
        (injθ l n d v.snd.snd).fst q' i' = v.fst q' i'
      have hv0 : (∑ j : Fin (l + 1), (injV l n d j (v.snd.fst j)).fst q' i') = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [injV_apply_fst]; rfl
      have hθ0 : (injθ l n d v.snd.snd).fst q' i' = 0 := rfl
      have hh : (∑ q : Fin n, ∑ i : Fin l, (injH l n d q i (v.fst q i)).fst q' i') =
          v.fst q' i' := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q'),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i'), injH_apply_fst_self]
        have hi0 : (∑ i ∈ Finset.univ.erase i',
            (injH l n d q' i (v.fst q' i)).fst q' i') = 0 :=
          Finset.sum_eq_zero fun i hi ↦ injH_apply_fst_ne
            (fun h ↦ (Finset.ne_of_mem_erase hi).symm (Prod.ext_iff.mp h).2) _
        have hq0 : (∑ q ∈ Finset.univ.erase q', ∑ i : Fin l,
            (injH l n d q i (v.fst q i)).fst q' i') = 0 :=
          Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun i _ ↦ injH_apply_fst_ne
            (fun h ↦ (Finset.ne_of_mem_erase hq).symm (Prod.ext_iff.mp h).1) _
        rw [hi0, hq0, add_zero, add_zero]
      rw [hv0, hθ0, hh, add_zero, add_zero]
    exact congrArg (· r) hH.symm
  · ext j' r c
    have hV : evalV l n d j' rhs = v.snd.fst j' := by
      dsimp only [rhs]
      simp only [map_add, map_sum]
      change (∑ q : Fin n, ∑ i : Fin l, (injH l n d q i (v.fst q i)).snd.fst j') +
        (∑ j : Fin (l + 1), (injV l n d j (v.snd.fst j)).snd.fst j') +
        (injθ l n d v.snd.snd).snd.fst j' = v.snd.fst j'
      have hh0 : (∑ q : Fin n, ∑ i : Fin l, (injH l n d q i (v.fst q i)).snd.fst j') = 0 :=
        Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun i _ ↦ by
          have hs : (injH l n d q i (v.fst q i)).snd = 0 := injH_apply_snd _ _ _
          change (injH l n d q i (v.fst q i)).snd.fst j' = 0
          rw [hs]; rfl
      have hθ0 : (injθ l n d v.snd.snd).snd.fst j' = 0 := rfl
      have hv : (∑ j : Fin (l + 1), (injV l n d j (v.snd.fst j)).snd.fst j') =
          v.snd.fst j' := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j'), injV_apply_snd_fst_self]
        have he0 : (∑ j ∈ Finset.univ.erase j',
            (injV l n d j (v.snd.fst j)).snd.fst j') = 0 :=
          Finset.sum_eq_zero fun j hj ↦
            injV_apply_snd_fst_ne (Finset.ne_of_mem_erase hj).symm _
        rw [he0, add_zero]
      rw [hh0, hθ0, hv, zero_add, add_zero]
    exact congrArg (fun M ↦ M r c) hV.symm
  · have hθ : evalTheta l n d rhs = v.snd.snd := by
      dsimp only [rhs]
      simp only [map_add, map_sum]
      change (∑ q : Fin n, ∑ i : Fin l, (injH l n d q i (v.fst q i)).snd.snd) +
        (∑ j : Fin (l + 1), (injV l n d j (v.snd.fst j)).snd.snd) +
        (injθ l n d v.snd.snd).snd.snd = v.snd.snd
      have hh0 : (∑ q : Fin n, ∑ i : Fin l, (injH l n d q i (v.fst q i)).snd.snd) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun i _ ↦ by
          have hs : (injH l n d q i (v.fst q i)).snd = 0 := injH_apply_snd _ _ _
          change (injH l n d q i (v.fst q i)).snd.snd = 0
          rw [hs]; rfl
      have hv0 : (∑ j : Fin (l + 1), (injV l n d j (v.snd.fst j)).snd.snd) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ injV_apply_snd_snd _ _
      rw [hh0, hv0, add_zero, zero_add, injθ_apply_snd_snd]
    exact hθ.symm

private lemma fderiv_smoothCoupling_comp_injH {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} (hact : ∀ j, ContDiff ℝ 1 (act j))
    {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ}
    (ξ : DNNNSRState l n d) (q : Fin n) (i : Fin l) :
    let gState : DNNNSRState l n d → ℝ := fun ζ ↦
      smoothCoupling l d act Ω X hdim lam μ_h μ_v ζ.fst ζ.snd.fst ζ.snd.snd
    (fderiv ℝ gState ξ).comp (injH l n d q i) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d i.castSucc.succ)))
        ((1 / μ_h i) • (ξ.fst q i - hiddenOutput l d act ξ.snd.snd (colVec X q) i)) := by
  intro gState
  have hg_diff : Differentiable ℝ gState :=
    (contDiff_smoothCoupling hact).differentiable one_ne_zero
  have hcomp : HasFDerivAt (fun y ↦ gState (ξ + injH l n d q i y))
      ((fderiv ℝ gState ξ).comp (injH l n d q i)) 0 := by
    have hshift : HasFDerivAt (fun y ↦ ξ + injH l n d q i y) (injH l n d q i) 0 :=
      (injH l n d q i).hasFDerivAt.const_add ξ
    have hξ : ξ + injH l n d q i 0 = ξ := by rw [map_zero, add_zero]
    have hcomp0 := ((hg_diff (ξ + injH l n d q i 0)).hasFDerivAt).comp 0 hshift
    rw [hξ] at hcomp0
    exact hcomp0
  have hdir : HasFDerivAt (fun y ↦ gState (ξ + injH l n d q i y))
      (InnerProductSpace.toDual ℝ _
        ((1 / μ_h i) • (ξ.fst q i - hiddenOutput l d act ξ.snd.snd (colVec X q) i))) 0 := by
    have heq : (fun y ↦ gState (ξ + injH l n d q i y)) = fun y ↦
        smoothCoupling l d act Ω X hdim lam μ_h μ_v
          (updateHiddenEntry ξ.fst q i (ξ.fst q i + y)) ξ.snd.fst ξ.snd.snd := by
      ext y; dsimp only [gState]; rw [add_injH_eq]; rfl
    rw [heq]
    have hslice := hasFDerivAt_smoothCoupling_h (act := act) Ω X hdim lam μ_h μ_v
      ξ.fst ξ.snd.fst ξ.snd.snd q i (ξ.fst q i + 0)
    have hadd := (hasFDerivAt_id (𝕜 := ℝ)
      (0 : EuclideanSpace ℝ (Fin (d i.castSucc.succ)))).const_add (ξ.fst q i)
    simpa [Function.comp_def, add_zero] using hslice.comp 0 hadd
  exact hcomp.unique hdir

private lemma fderiv_smoothCoupling_comp_injV {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} (hact : ∀ j, ContDiff ℝ 1 (act j))
    {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ}
    (ξ : DNNNSRState l n d) (j : Fin (l + 1)) :
    let gState : DNNNSRState l n d → ℝ := fun ζ ↦
      smoothCoupling l d act Ω X hdim lam μ_h μ_v ζ.fst ζ.snd.fst ζ.snd.snd
    (fderiv ℝ gState ξ).comp (injV l n d j) =
      InnerProductSpace.toDual ℝ (LayerWeightSpace l d j)
        ((1 / μ_v j) • (ξ.snd.fst j - (ξ.snd.snd j).fst)) := by
  intro gState
  have hg_diff : Differentiable ℝ gState :=
    (contDiff_smoothCoupling hact).differentiable one_ne_zero
  have hcomp : HasFDerivAt (fun Y ↦ gState (ξ + injV l n d j Y))
      ((fderiv ℝ gState ξ).comp (injV l n d j)) 0 := by
    have hshift : HasFDerivAt (fun Y ↦ ξ + injV l n d j Y) (injV l n d j) 0 :=
      (injV l n d j).hasFDerivAt.const_add ξ
    have hξ : ξ + injV l n d j 0 = ξ := by rw [map_zero, add_zero]
    have hcomp0 := ((hg_diff (ξ + injV l n d j 0)).hasFDerivAt).comp 0 hshift
    rw [hξ] at hcomp0
    exact hcomp0
  have hdir : HasFDerivAt (fun Y ↦ gState (ξ + injV l n d j Y))
      (InnerProductSpace.toDual ℝ _ ((1 / μ_v j) • (ξ.snd.fst j - (ξ.snd.snd j).fst))) 0 := by
    have heq : (fun Y ↦ gState (ξ + injV l n d j Y)) = fun Y ↦
        smoothCoupling l d act Ω X hdim lam μ_h μ_v
          ξ.fst (updateWeightEntry ξ.snd.fst j (ξ.snd.fst j + Y)) ξ.snd.snd := by
      ext Y; dsimp only [gState]; rw [add_injV_eq]; rfl
    rw [heq]
    have hslice := hasFDerivAt_smoothCoupling_V (act := act) Ω X hdim lam μ_h μ_v
      ξ.fst ξ.snd.fst ξ.snd.snd j (ξ.snd.fst j + 0)
    have hadd := (hasFDerivAt_id (𝕜 := ℝ) (0 : LayerWeightSpace l d j)).const_add (ξ.snd.fst j)
    simpa [Function.comp_def, add_zero] using hslice.comp 0 hadd
  exact hcomp.unique hdir

private lemma fderiv_smoothCoupling_comp_injθ {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} (hact : ∀ j, ContDiff ℝ 1 (act j))
    {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} (ξ : DNNNSRState l n d) :
    let gState : DNNNSRState l n d → ℝ := fun ζ ↦
      smoothCoupling l d act Ω X hdim lam μ_h μ_v ζ.fst ζ.snd.fst ζ.snd.snd
    (fderiv ℝ gState ξ).comp (injθ l n d) =
      InnerProductSpace.toDual ℝ (FCNNParams l d)
        (gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v ξ.fst ξ.snd.fst) ξ.snd.snd) := by
  intro gState
  have hg_diff : Differentiable ℝ gState :=
    (contDiff_smoothCoupling hact).differentiable one_ne_zero
  have hθ_diff : Differentiable ℝ
      (smoothCoupling l d act Ω X hdim lam μ_h μ_v ξ.fst ξ.snd.fst) :=
    (contDiff_smoothCoupling_theta hact).differentiable one_ne_zero
  have hcomp : HasFDerivAt (fun dθ ↦ gState (ξ + injθ l n d dθ))
      ((fderiv ℝ gState ξ).comp (injθ l n d)) 0 := by
    have hshift : HasFDerivAt (fun dθ ↦ ξ + injθ l n d dθ) (injθ l n d) 0 :=
      (injθ l n d).hasFDerivAt.const_add ξ
    have hξ : ξ + injθ l n d 0 = ξ := by rw [map_zero, add_zero]
    have hcomp0 := ((hg_diff (ξ + injθ l n d 0)).hasFDerivAt).comp
      (f := fun dθ ↦ ξ + injθ l n d dθ) 0 hshift
    rw [hξ] at hcomp0
    exact hcomp0
  have hdir : HasFDerivAt (fun dθ ↦ gState (ξ + injθ l n d dθ))
      (InnerProductSpace.toDual ℝ _
        (gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v ξ.fst ξ.snd.fst) ξ.snd.snd))
      0 := by
    have heq : (fun dθ ↦ gState (ξ + injθ l n d dθ)) = fun dθ ↦
        smoothCoupling l d act Ω X hdim lam μ_h μ_v ξ.fst ξ.snd.fst (ξ.snd.snd + dθ) := by
      ext dθ; dsimp only [gState]; rw [add_injθ_eq]; rfl
    rw [heq]
    have hslice := hasGradientAt_iff_hasFDerivAt.mp
      (hθ_diff (ξ.snd.snd + 0)).hasFDerivAt.hasGradientAt
    have hadd := (hasFDerivAt_id (𝕜 := ℝ) (0 : FCNNParams l d)).const_add ξ.snd.snd
    simpa [Function.comp_def, add_zero] using hslice.comp 0 hadd
  exact hcomp.unique hdir

private lemma vector_err_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    {γ μ : ℝ} (x x' z z' : E) :
    ((γ / μ) • (x - x') - (1 / μ) • (x - z)) + (1 / μ) • (x' - z') =
      ((γ - 1) / μ) • (x - x') + (1 / μ) • (z - z') := by
  rw [sub_div]
  simp only [smul_sub, sub_smul]
  abel

private lemma vector_sub_add_comm {E : Type*} [AddCommGroup E] (x y z : E) :
    (x - y) + z = x + (z - y) := by
  abel

private lemma isProxOperatorPoint_updateWeightBlock_layer {l : ℕ} {d : Fin (l + 2) → ℕ}
    {β μ_v : Fin (l + 1) → ℝ} {γ_v : ℝ} (V : WeightSlackSpace l d) (θ : FCNNParams l d)
    {j : Fin (l + 1)} (hμ : 0 < μ_v j) (hγ : 0 < γ_v) (hβ : 0 ≤ β j) :
    IsProxOperatorPoint (μ_v j / γ_v)
      (fun Y : LayerWeightSpace l d j ↦ ((rV β j (Matrix.of fun r c ↦ Y r c) : ℝ) : EReal))
      (V j - (1 / γ_v) • (V j - (θ j).fst)) (updateWeightBlock l d β μ_v γ_v V θ j) := by
  open scoped Matrix.Norms.Frobenius in
  have hmat := isProxOperatorPoint_updateWeightBlock_slackMatrix V θ hμ hγ hβ
  rw [isProxOperatorPoint_coe_iff, isMinOn_univ_iff] at hmat
  rw [isProxOperatorPoint_coe_iff, isMinOn_univ_iff]
  intro Y
  let Y_mat : Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ := Matrix.of fun r c ↦ Y r c
  have hle := hmat Y_mat
  have hnorm : ∀ U W : LayerWeightSpace l d j,
      ‖U - W‖ ^ 2 = ‖(Matrix.of fun r c ↦ U r c) - (Matrix.of fun r c ↦ W r c)‖ ^ 2 := by
    intro U W
    rw [PiLp.norm_sq_eq_of_L2, ← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [Real.norm_eq_abs, sq]
  have hP_eq : (Matrix.of fun r c ↦ updateWeightBlock l d β μ_v γ_v V θ j r c) =
      slackMatrix (updateWeightBlock l d β μ_v γ_v V θ) j := by
    ext r c; rw [Matrix.of_apply, slackMatrix_apply]
  have hX_eq : (Matrix.of fun r c ↦ (V j - (1 / γ_v) • (V j - (θ j).fst)) r c) =
      slackMatrix V j - (1 / γ_v) • (slackMatrix V j - paramWeight θ j) := by
    ext r c; simp [slackMatrix_apply, paramWeight_apply]
  simp only [realProxObjective_apply] at hle ⊢
  rw [hnorm (updateWeightBlock l d β μ_v γ_v V θ j) _, hnorm Y _, hP_eq, hX_eq]
  exact hle

private lemma norm_withLp_prod_fst_le {A B : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] (x : WithLp 2 (A × B)) : ‖x.fst‖ ≤ ‖x‖ := by
  have h1 : ‖x.fst‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖x.snd‖]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (norm_nonneg _)))

private lemma norm_withLp_prod_snd_le {A B : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] (x : WithLp 2 (A × B)) : ‖x.snd‖ ≤ ‖x‖ := by
  have h1 : ‖x.snd‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖x.fst‖]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (norm_nonneg _)))

private lemma norm_fst_qi_le {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (v : DNNNSRState l n d) (q : Fin n) (i : Fin l) : ‖v.fst q i‖ ≤ ‖v‖ :=
  (PiLp.norm_apply_le (v.fst q) i).trans
    ((PiLp.norm_apply_le v.fst q).trans (norm_withLp_prod_fst_le v))

private lemma norm_snd_fst_j_le {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (v : DNNNSRState l n d) (j : Fin (l + 1)) : ‖v.snd.fst j‖ ≤ ‖v‖ :=
  (PiLp.norm_apply_le v.snd.fst j).trans
    ((norm_withLp_prod_fst_le v.snd).trans (norm_withLp_prod_snd_le v))

private lemma norm_snd_snd_le {l n : ℕ} {d : Fin (l + 2) → ℕ} (v : DNNNSRState l n d) :
    ‖v.snd.snd‖ ≤ ‖v‖ :=
  (norm_withLp_prod_snd_le v.snd).trans (norm_withLp_prod_snd_le v)

private lemma stepDualSum_apply {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (uH : ∀ p : Fin n × Fin l, EuclideanSpace ℝ (Fin (d p.2.castSucc.succ)) →L[ℝ] ℝ)
    (uV : ∀ j : Fin (l + 1), LayerWeightSpace l d j →L[ℝ] ℝ)
    (uθ : FCNNParams l d →L[ℝ] ℝ) (gGrad : DNNNSRState l n d →L[ℝ] ℝ)
    (errH : ∀ (_q : Fin n) (i : Fin l), EuclideanSpace ℝ (Fin (d i.castSucc.succ)))
    (errV : ∀ j : Fin (l + 1), LayerWeightSpace l d j) (errθ : FCNNParams l d)
    (hH_eq : ∀ (q : Fin n) (i : Fin l) (y : EuclideanSpace ℝ (Fin (d i.castSucc.succ))),
      uH (q, i) y + (gGrad.comp (injH l n d q i)) y = ⟪errH q i, y⟫_ℝ)
    (hV_eq : ∀ (j : Fin (l + 1)) (Y : LayerWeightSpace l d j),
      uV j Y + (gGrad.comp (injV l n d j)) Y = ⟪errV j, Y⟫_ℝ)
    (hθ_eq : ∀ dθ : FCNNParams l d, uθ dθ + (gGrad.comp (injθ l n d)) dθ = ⟪errθ, dθ⟫_ℝ)
    (v : DNNNSRState l n d) :
    let wH_flat : HFlat l n d →L[ℝ] ℝ :=
      ∑ p : Fin n × Fin l, (uH p).comp (ContinuousLinearMap.proj p)
    let wV_flat : VFlat l d →L[ℝ] ℝ :=
      ∑ j : Fin (l + 1), (uV j).comp (ContinuousLinearMap.proj j)
    let w_ns_flat : StateFlat l n d →L[ℝ] ℝ :=
      wH_flat.comp (.fst ℝ (HFlat l n d) (VFlat l d × FCNNParams l d)) +
        (wV_flat.comp (.fst ℝ (VFlat l d) (FCNNParams l d)) +
          uθ.comp (.snd ℝ (VFlat l d) (FCNNParams l d))).comp
          (.snd ℝ (HFlat l n d) (VFlat l d × FCNNParams l d))
    ((w_ns_flat.comp (dnnnsrBlockEquiv l n d : DNNNSRState l n d →L[ℝ] StateFlat l n d) +
        gGrad) v) =
      (∑ q : Fin n, ∑ i : Fin l, ⟪errH q i, v.fst q i⟫_ℝ) +
      (∑ j : Fin (l + 1), ⟪errV j, v.snd.fst j⟫_ℝ) + ⟪errθ, v.snd.snd⟫_ℝ := by
  intro wH_flat wV_flat w_ns_flat
  have hns_eval :
      (w_ns_flat.comp (dnnnsrBlockEquiv l n d : DNNNSRState l n d →L[ℝ] StateFlat l n d)) v =
      (∑ q : Fin n, ∑ i : Fin l, uH (q, i) (v.fst q i)) +
      (∑ j : Fin (l + 1), uV j (v.snd.fst j)) + uθ v.snd.snd := by
    dsimp only [w_ns_flat, wH_flat, wV_flat]
    simp only [ContinuousLinearMap.comp_apply, add_apply, sum_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
      dnnnsrBlockEquiv_apply_fst, dnnnsrBlockEquiv_apply_snd_fst,
      dnnnsrBlockEquiv_apply_snd_snd, Fintype.sum_prod_type, add_assoc]
  have hg_eval : gGrad v =
      (∑ q : Fin n, ∑ i : Fin l, (gGrad.comp (injH l n d q i)) (v.fst q i)) +
      (∑ j : Fin (l + 1), (gGrad.comp (injV l n d j)) (v.snd.fst j)) +
      (gGrad.comp (injθ l n d)) v.snd.snd := by
    conv_lhs => rw [state_decomp v]
    simp only [map_add, map_sum, ContinuousLinearMap.comp_apply]
  have hH_comb : (∑ q : Fin n, ∑ i : Fin l, uH (q, i) (v.fst q i)) +
        (∑ q : Fin n, ∑ i : Fin l, (gGrad.comp (injH l n d q i)) (v.fst q i)) =
      ∑ q : Fin n, ∑ i : Fin l, ⟪errH q i, v.fst q i⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hH_eq q i (v.fst q i)
  have hV_comb : (∑ j : Fin (l + 1), uV j (v.snd.fst j)) +
        (∑ j : Fin (l + 1), (gGrad.comp (injV l n d j)) (v.snd.fst j)) =
      ∑ j : Fin (l + 1), ⟪errV j, v.snd.fst j⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hV_eq j (v.snd.fst j)
  rw [add_apply, hns_eval, hg_eval]
  calc ((∑ q : Fin n, ∑ i : Fin l, uH (q, i) (v.fst q i)) +
        (∑ j : Fin (l + 1), uV j (v.snd.fst j)) + uθ v.snd.snd) +
      ((∑ q : Fin n, ∑ i : Fin l, (gGrad.comp (injH l n d q i)) (v.fst q i)) +
        (∑ j : Fin (l + 1), (gGrad.comp (injV l n d j)) (v.snd.fst j)) +
        (gGrad.comp (injθ l n d)) v.snd.snd)
      = ((∑ q : Fin n, ∑ i : Fin l, uH (q, i) (v.fst q i)) +
          (∑ q : Fin n, ∑ i : Fin l, (gGrad.comp (injH l n d q i)) (v.fst q i))) +
        ((∑ j : Fin (l + 1), uV j (v.snd.fst j)) +
          (∑ j : Fin (l + 1), (gGrad.comp (injV l n d j)) (v.snd.fst j))) +
        (uθ v.snd.snd + (gGrad.comp (injθ l n d)) v.snd.snd) := by ring
    _ = (∑ q : Fin n, ∑ i : Fin l, ⟪errH q i, v.fst q i⟫_ℝ) +
        (∑ j : Fin (l + 1), ⟪errV j, v.snd.fst j⟫_ℝ) + ⟪errθ, v.snd.snd⟫_ℝ :=
      congrArg₂ (· + ·) (congrArg₂ (· + ·) hH_comb hV_comb) (hθ_eq v.snd.snd)

private lemma step_totalObjectiveEReal_eq {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (act : Fin (l + 1) → ℝ → ℝ) (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ)
    (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ) (M : ℝ) :
    let gState : DNNNSRState l n d → ℝ := fun ζ ↦
      smoothCoupling l d act Ω X hdim lam μ_h μ_v ζ.fst ζ.snd.fst ζ.snd.snd
    let nsH : HFlat l n d → EReal := fun h_fn ↦ ∑ p : Fin n × Fin l, (rH α p.2 (h_fn p) : EReal)
    let nsV : VFlat l d → EReal :=
      fun V_fn ↦ ∑ j : Fin (l + 1), (rV β j (Matrix.of fun r c ↦ V_fn j r c) : EReal)
    let nsFlat : StateFlat l n d → EReal := fun z ↦ nsH z.1 + (nsV z.2.1 + rTheta M z.2.2)
    let nsState : DNNNSRState l n d → EReal := nsFlat ∘ dnnnsrBlockEquiv l n d
    totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M =
      fun ζ ↦ nsState ζ + (gState ζ : EReal) := by
  intro gState nsH nsV nsFlat nsState
  ext ζ
  rw [totalObjectiveEReal_def, totalObjectiveReal_def]
  have hh_sum : nsH (dnnnsrBlockEquiv l n d ζ).1 =
      ((∑ q : Fin n, ∑ i : Fin l, rH α i (ζ.fst q i) : ℝ) : EReal) := by
    calc nsH (dnnnsrBlockEquiv l n d ζ).1
        = ∑ p : Fin n × Fin l, (rH α p.2 (ζ.fst p.1 p.2) : EReal) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [dnnnsrBlockEquiv_apply_fst]
      _ = ∑ q : Fin n, ∑ i : Fin l, (rH α i (ζ.fst q i) : EReal) := Fintype.sum_prod_type _
      _ = ∑ q : Fin n, ((∑ i : Fin l, rH α i (ζ.fst q i) : ℝ) : EReal) :=
            Finset.sum_congr rfl fun q _ ↦ ereal_coe_finset_sum _ _
      _ = ((∑ q : Fin n, ∑ i : Fin l, rH α i (ζ.fst q i) : ℝ) : EReal) :=
            ereal_coe_finset_sum _ _
  have hv_sum : nsV (dnnnsrBlockEquiv l n d ζ).2.1 =
      ((∑ j : Fin (l + 1), rV β j (slackMatrix ζ.snd.fst j) : ℝ) : EReal) := by
    calc nsV (dnnnsrBlockEquiv l n d ζ).2.1
        = ∑ j : Fin (l + 1), (rV β j (slackMatrix ζ.snd.fst j) : EReal) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [dnnnsrBlockEquiv_apply_snd_fst, ← slackMatrix_def]
      _ = ((∑ j : Fin (l + 1), rV β j (slackMatrix ζ.snd.fst j) : ℝ) : EReal) :=
            ereal_coe_finset_sum _ _
  have hns_eq : nsState ζ =
      ((∑ q : Fin n, ∑ i : Fin l, rH α i (ζ.fst q i) : ℝ) : EReal) +
        (((∑ j : Fin (l + 1), rV β j (slackMatrix ζ.snd.fst j) : ℝ) : EReal) +
          rTheta M ζ.snd.snd) := by
    dsimp only [Function.comp_apply, nsState, nsFlat]
    rw [hh_sum, hv_sum, dnnnsrBlockEquiv_apply_snd_snd]
  change _ = nsState ζ + (gState ζ : EReal)
  rw [hns_eq]
  dsimp only [gState]
  by_cases hbox : paramsLinfNorm ζ.snd.snd ≤ M
  · rw [rTheta_of_le hbox, add_zero, add_zero, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]
    ring
  · rw [rTheta_of_gt (lt_of_not_ge hbox), EReal.coe_add_top, EReal.coe_add_top,
      EReal.coe_add_top, EReal.top_add_coe]

private lemma huH_mem_aux {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hα : ∀ i, 0 ≤ α i) (hμ_h : ∀ i, 0 < μ_h i) (k : ℕ) (p : Fin n × Fin l) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d p.2.castSucc.succ)))
        ((R.γ_h / μ_h p.2) • ((ξ k).fst p.1 p.2 - (ξ (k + 1)).fst p.1 p.2) -
          (1 / μ_h p.2) •
            ((ξ k).fst p.1 p.2 - hiddenOutput l d act (ξ k).snd.snd (colVec X p.1) p.2)) ∈
      VariationalAnalysis.limitingSubdiff
        (fun y ↦ (rH α p.2 y : EReal)) ((ξ (k + 1)).fst p.1 p.2) := by
  have hα_pos : 0 < μ_h p.2 / R.γ_h :=
    div_pos (hμ_h p.2) (lt_of_lt_of_le zero_lt_one R.hγ_h_ge_one)
  have hprox := isProxOperatorPoint_updateHiddenBlock_apply (act := act) X (ξ k).fst (ξ k).snd.snd
    p.1 (hμ_h p.2) (lt_of_lt_of_le zero_lt_one R.hγ_h_ge_one) (hα p.2)
  rw [← R.hHidden k] at hprox
  rw [isProxOperatorPoint_iff_mem_moreauYosidaResolvent hα_pos] at hprox
  have harg : (ξ k).fst p.1 p.2 -
        (1 / R.γ_h) •
          ((ξ k).fst p.1 p.2 - hiddenOutput l d act (ξ k).snd.snd (colVec X p.1) p.2) =
      (ξ k).fst p.1 p.2 - (μ_h p.2 / R.γ_h) • ((1 / μ_h p.2) •
        ((ξ k).fst p.1 p.2 - hiddenOutput l d act (ξ k).snd.snd (colVec X p.1) p.2)) := by
    rw [smul_smul, show (μ_h p.2 / R.γ_h) * (1 / μ_h p.2) = 1 / R.γ_h by
      field_simp [(hμ_h p.2).ne']]
  rw [harg] at hprox
  have hsub := TauCeti.toDual_prox_mem_limitingSubdiff hα_pos (fun _ ↦ EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) hprox
  have hinv : 1 / (μ_h p.2 / R.γ_h) = R.γ_h / μ_h p.2 := by rw [one_div_div]
  rwa [hinv] at hsub

private lemma huV_mem_aux {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hβ : ∀ j, 0 ≤ β j) (hμ_v : ∀ j, 0 < μ_v j) (k : ℕ) (j : Fin (l + 1)) :
    InnerProductSpace.toDual ℝ (LayerWeightSpace l d j)
        ((R.γ_v / μ_v j) • ((ξ k).snd.fst j - (ξ (k + 1)).snd.fst j) -
          (1 / μ_v j) • ((ξ k).snd.fst j - ((ξ k).snd.snd j).fst)) ∈
      VariationalAnalysis.limitingSubdiff
        (fun Y : LayerWeightSpace l d j ↦ (rV β j (Matrix.of fun r c ↦ Y r c) : EReal))
        ((ξ (k + 1)).snd.fst j) := by
  have hα_pos : 0 < μ_v j / R.γ_v :=
    div_pos (hμ_v j) (lt_of_lt_of_le zero_lt_one R.hγ_v_ge_one)
  have hprox := isProxOperatorPoint_updateWeightBlock_layer (ξ k).snd.fst (ξ k).snd.snd
    (hμ_v j) (lt_of_lt_of_le zero_lt_one R.hγ_v_ge_one) (hβ j)
  rw [← R.hWeight k] at hprox
  rw [isProxOperatorPoint_iff_mem_moreauYosidaResolvent hα_pos] at hprox
  have harg : (ξ k).snd.fst j - (1 / R.γ_v) • ((ξ k).snd.fst j - ((ξ k).snd.snd j).fst) =
      (ξ k).snd.fst j - (μ_v j / R.γ_v) •
        ((1 / μ_v j) • ((ξ k).snd.fst j - ((ξ k).snd.snd j).fst)) := by
    rw [smul_smul, show (μ_v j / R.γ_v) * (1 / μ_v j) = 1 / R.γ_v by
      field_simp [(hμ_v j).ne']]
  rw [harg] at hprox
  have hsub := TauCeti.toDual_prox_mem_limitingSubdiff hα_pos (fun _ ↦ EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) hprox
  have hinv : 1 / (μ_v j / R.γ_v) = R.γ_v / μ_v j := by rw [one_div_div]
  rwa [hinv] at hsub

private lemma huθ_mem_aux {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ) (hM : 0 ≤ M) (k : ℕ) :
    let θ_hat := extrapolateTheta (R.ω (k + 1)) (ξ k).snd.snd (thetaPrev ξ k)
    let μ_θ := 1 / (R.γ * R.L_θ (k + 1))
    let grad_θ_hat := gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
      (ξ (k + 1)).fst (ξ (k + 1)).snd.fst) θ_hat
    InnerProductSpace.toDual ℝ (FCNNParams l d)
        ((1 / μ_θ) • (θ_hat - (ξ (k + 1)).snd.snd) - grad_θ_hat) ∈
      VariationalAnalysis.limitingSubdiff (rTheta M) (ξ (k + 1)).snd.snd := by
  intro θ_hat μ_θ grad_θ_hat
  have hμθ_pos : 0 < μ_θ :=
    one_div_pos.mpr (mul_pos (by linarith [R.hγ_gt_one]) (R.hL_pos (k + 1)))
  have hmin : IsMinOn (thetaProxMajorizer M μ_θ l d act Ω X hdim lam μ_h μ_v
      (ξ (k + 1)).fst (ξ (k + 1)).snd.fst θ_hat) Set.univ (ξ (k + 1)).snd.snd :=
    (isMinOn_thetaProxMajorizer_iff_eq_updateThetaExtrapolated hμθ_pos hM Ω X hdim lam μ_h μ_v
      (ξ (k + 1)).fst (ξ (k + 1)).snd.fst θ_hat (ξ (k + 1)).snd.snd).mpr (R.hTheta k)
  have hprox := (isMinOn_thetaProxMajorizer_iff_isProxOperatorPoint hμθ_pos Ω X hdim lam μ_h μ_v
    (ξ (k + 1)).fst (ξ (k + 1)).snd.fst θ_hat (ξ (k + 1)).snd.snd).mp hmin
  rw [isProxOperatorPoint_iff_mem_moreauYosidaResolvent hμθ_pos] at hprox
  have htop : rTheta M (ξ (k + 1)).snd.snd ≠ ⊤ := by
    rw [rTheta_of_le (R.paramsLinfNorm_le hM (k + 1))]; exact EReal.coe_ne_top 0
  exact TauCeti.toDual_prox_mem_limitingSubdiff hμθ_pos (rTheta_ne_bot M) htop hprox

private lemma herrθ_norm_aux {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    {L_max : ℝ} (hL_ub : ∀ k, R.L_θ (k + 1) ≤ L_max) (k : ℕ) :
    let θ_hat := extrapolateTheta (R.ω (k + 1)) (ξ k).snd.snd (thetaPrev ξ k)
    let grad_θ_hat := gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
      (ξ (k + 1)).fst (ξ (k + 1)).snd.fst) θ_hat
    let errθ : FCNNParams l d :=
      (R.γ * R.L_θ (k + 1)) • (θ_hat - (ξ (k + 1)).snd.snd) +
        (gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
            (ξ (k + 1)).fst (ξ (k + 1)).snd.fst) (ξ (k + 1)).snd.snd - grad_θ_hat)
    ‖errθ‖ ≤ ((R.γ + 1) * L_max) *
      (‖ξ (k + 1) - ξ k‖ + R.ω (k + 1) * ‖(ξ k).snd.snd - thetaPrev ξ k‖) := by
  intro θ_hat grad_θ_hat errθ
  have hdiff_θ : ‖(ξ k).snd.snd - (ξ (k + 1)).snd.snd‖ ≤ ‖ξ (k + 1) - ξ k‖ := by
    rw [norm_sub_rev]; exact norm_snd_snd_le (ξ (k + 1) - ξ k)
  have hhat_diff : ‖θ_hat - (ξ (k + 1)).snd.snd‖ ≤
      ‖ξ (k + 1) - ξ k‖ + R.ω (k + 1) * ‖(ξ k).snd.snd - thetaPrev ξ k‖ := by
    have hdeq : θ_hat - (ξ (k + 1)).snd.snd =
        ((ξ k).snd.snd - (ξ (k + 1)).snd.snd) + (θ_hat - (ξ k).snd.snd) := by abel
    rw [hdeq]
    refine (norm_add_le _ _).trans (add_le_add hdiff_θ ?_)
    rw [show θ_hat - (ξ k).snd.snd = R.ω (k + 1) • ((ξ k).snd.snd - thetaPrev ξ k) from
      extrapolateTheta_sub_self _ _ _, norm_smul, Real.norm_of_nonneg (R.hω_nonneg (k + 1))]
  have hnext_mem :
      (ξ (k + 1)).snd.snd ∈ convexHull ℝ {(ξ k).snd.snd, (ξ (k + 1)).snd.snd, θ_hat} :=
    subset_convexHull ℝ _ (by simp)
  have hhat_mem : θ_hat ∈ convexHull ℝ {(ξ k).snd.snd, (ξ (k + 1)).snd.snd, θ_hat} :=
    subset_convexHull ℝ _ (by simp)
  have hgrad_le : ‖gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
        (ξ (k + 1)).fst (ξ (k + 1)).snd.fst) (ξ (k + 1)).snd.snd - grad_θ_hat‖ ≤
      R.L_θ (k + 1) * ‖θ_hat - (ξ (k + 1)).snd.snd‖ := by
    have hsm2 := (R.hSmooth_step k).lipschitz hnext_mem hhat_mem
    rwa [norm_sub_rev (ξ (k + 1)).snd.snd θ_hat] at hsm2
  have h1 : ‖(R.γ * R.L_θ (k + 1)) • (θ_hat - (ξ (k + 1)).snd.snd)‖ ≤
      (R.γ * R.L_θ (k + 1)) * ‖θ_hat - (ξ (k + 1)).snd.snd‖ := by
    have hpos : 0 ≤ R.γ * R.L_θ (k + 1) :=
      mul_nonneg (by linarith [R.hγ_gt_one]) (R.hL_pos (k + 1)).le
    rw [norm_smul, Real.norm_of_nonneg hpos]
  have hcomb : ‖errθ‖ ≤ ((R.γ + 1) * R.L_θ (k + 1)) * ‖θ_hat - (ξ (k + 1)).snd.snd‖ :=
    (norm_add_le _ _).trans ((add_le_add h1 hgrad_le).trans_eq (by ring))
  have hL_le : (R.γ + 1) * R.L_θ (k + 1) ≤ (R.γ + 1) * L_max :=
    mul_le_mul_of_nonneg_left (hL_ub k) (by linarith [R.hγ_gt_one])
  have hpos_L : 0 ≤ (R.γ + 1) * L_max :=
    mul_nonneg (by linarith [R.hγ_gt_one]) ((R.hL_pos (k + 1)).le.trans (hL_ub k))
  exact hcomb.trans ((mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hhat_diff hpos_L))

private lemma stepDualNorm_le {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (errH : ∀ (_q : Fin n) (i : Fin l), EuclideanSpace ℝ (Fin (d i.castSucc.succ)))
    (errV : ∀ j : Fin (l + 1), LayerWeightSpace l d j) (errθ : FCNNParams l d)
    (cH_qi : Fin n → Fin l → ℝ) (cV_j : Fin (l + 1) → ℝ) (cθ d_step d_ext b : ℝ)
    (herrH : ∀ q i, ‖errH q i‖ ≤ cH_qi q i * d_step)
    (herrV : ∀ j, ‖errV j‖ ≤ cV_j j * d_step)
    (herrθ : ‖errθ‖ ≤ cθ * (d_step + d_ext))
    (hsum : (∑ q : Fin n, ∑ i : Fin l, cH_qi q i) * d_step +
      (∑ j : Fin (l + 1), cV_j j) * d_step + cθ * (d_step + d_ext) ≤ b * (d_step + d_ext))
    (v : DNNNSRState l n d) :
    |(∑ q : Fin n, ∑ i : Fin l, ⟪errH q i, v.fst q i⟫_ℝ) +
      (∑ j : Fin (l + 1), ⟪errV j, v.snd.fst j⟫_ℝ) + ⟪errθ, v.snd.snd⟫_ℝ| ≤
      b * (d_step + d_ext) * ‖v‖ := by
  have h1 : |∑ q : Fin n, ∑ i : Fin l, ⟪errH q i, v.fst q i⟫_ℝ| ≤
      (∑ q : Fin n, ∑ i : Fin l, cH_qi q i) * d_step * ‖v‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (abs_real_inner_le_norm (errH q i) (v.fst q i)).trans
      (mul_le_mul (herrH q i) (norm_fst_qi_le v q i) (norm_nonneg _)
        ((norm_nonneg _).trans (herrH q i)))
  have h2 : |∑ j : Fin (l + 1), ⟪errV j, v.snd.fst j⟫_ℝ| ≤
      (∑ j : Fin (l + 1), cV_j j) * d_step * ‖v‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (abs_real_inner_le_norm (errV j) (v.snd.fst j)).trans
      (mul_le_mul (herrV j) (norm_snd_fst_j_le v j) (norm_nonneg _)
        ((norm_nonneg _).trans (herrV j)))
  have h3 : |⟪errθ, v.snd.snd⟫_ℝ| ≤ cθ * (d_step + d_ext) * ‖v‖ :=
    (abs_real_inner_le_norm errθ v.snd.snd).trans
      (mul_le_mul herrθ (norm_snd_snd_le v) (norm_nonneg _) ((norm_nonneg _).trans herrθ))
  have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  refine htri.trans ?_
  calc (∑ q : Fin n, ∑ i : Fin l, cH_qi q i) * d_step * ‖v‖ +
        (∑ j : Fin (l + 1), cV_j j) * d_step * ‖v‖ + cθ * (d_step + d_ext) * ‖v‖
      = ((∑ q : Fin n, ∑ i : Fin l, cH_qi q i) * d_step +
          (∑ j : Fin (l + 1), cV_j j) * d_step + cθ * (d_step + d_ext)) * ‖v‖ := by ring
    _ ≤ b * (d_step + d_ext) * ‖v‖ := mul_le_mul_of_nonneg_right hsum (norm_nonneg v)

private noncomputable def stepSubdiffCovectorNS {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ) (k : ℕ) :
    DNNNSRState l n d →L[ℝ] ℝ :=
  let uH : ∀ p : Fin n × Fin l,
      EuclideanSpace ℝ (Fin (d p.2.castSucc.succ)) →L[ℝ] ℝ := fun p ↦
    InnerProductSpace.toDual ℝ _
      ((R.γ_h / μ_h p.2) • ((ξ k).fst p.1 p.2 - (ξ (k + 1)).fst p.1 p.2) -
        (1 / μ_h p.2) •
          ((ξ k).fst p.1 p.2 - hiddenOutput l d act (ξ k).snd.snd (colVec X p.1) p.2))
  let uV : ∀ j : Fin (l + 1), LayerWeightSpace l d j →L[ℝ] ℝ := fun j ↦
    InnerProductSpace.toDual ℝ _
      ((R.γ_v / μ_v j) • ((ξ k).snd.fst j - (ξ (k + 1)).snd.fst j) -
        (1 / μ_v j) • ((ξ k).snd.fst j - ((ξ k).snd.snd j).fst))
  let θ_hat := extrapolateTheta (R.ω (k + 1)) (ξ k).snd.snd (thetaPrev ξ k)
  let μ_θ := 1 / (R.γ * R.L_θ (k + 1))
  let grad_θ_hat := gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
    (ξ (k + 1)).fst (ξ (k + 1)).snd.fst) θ_hat
  let uθ : FCNNParams l d →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ _ ((1 / μ_θ) • (θ_hat - (ξ (k + 1)).snd.snd) - grad_θ_hat)
  let wH_flat : HFlat l n d →L[ℝ] ℝ :=
    ∑ p : Fin n × Fin l, (uH p).comp (ContinuousLinearMap.proj p)
  let wV_flat : VFlat l d →L[ℝ] ℝ :=
    ∑ j : Fin (l + 1), (uV j).comp (ContinuousLinearMap.proj j)
  let w_ns_flat : StateFlat l n d →L[ℝ] ℝ :=
    wH_flat.comp (.fst ℝ (HFlat l n d) (VFlat l d × FCNNParams l d)) +
      (wV_flat.comp (.fst ℝ (VFlat l d) (FCNNParams l d)) +
        uθ.comp (.snd ℝ (VFlat l d) (FCNNParams l d))).comp
        (.snd ℝ (HFlat l n d) (VFlat l d × FCNNParams l d))
  w_ns_flat.comp (dnnnsrBlockEquiv l n d : DNNNSRState l n d →L[ℝ] StateFlat l n d)

private noncomputable def stepSubdiffCovector {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ) (k : ℕ) :
    DNNNSRState l n d →L[ℝ] ℝ :=
  let gState : DNNNSRState l n d → ℝ := fun ζ ↦
    smoothCoupling l d act Ω X hdim lam μ_h μ_v ζ.fst ζ.snd.fst ζ.snd.snd
  stepSubdiffCovectorNS R k + fderiv ℝ gState (ξ (k + 1))

private lemma stepSubdiffCovector_mem {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    (hact : ∀ j, ContDiff ℝ 1 (act j)) (k : ℕ) :
    stepSubdiffCovector R k ∈ VariationalAnalysis.limitingSubdiff
      (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) (ξ (k + 1)) := by
  let gState : DNNNSRState l n d → ℝ := fun ζ ↦
    smoothCoupling l d act Ω X hdim lam μ_h μ_v ζ.fst ζ.snd.fst ζ.snd.snd
  let nsH : HFlat l n d → EReal := fun h_fn ↦ ∑ p : Fin n × Fin l, (rH α p.2 (h_fn p) : EReal)
  let nsV : VFlat l d → EReal :=
    fun V_fn ↦ ∑ j : Fin (l + 1), (rV β j (Matrix.of fun r c ↦ V_fn j r c) : EReal)
  let nsFlat : StateFlat l n d → EReal := fun z ↦ nsH z.1 + (nsV z.2.1 + rTheta M z.2.2)
  let nsState : DNNNSRState l n d → EReal := nsFlat ∘ dnnnsrBlockEquiv l n d
  have hQ_eq : totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M =
      fun ζ ↦ nsState ζ + (gState ζ : EReal) :=
    step_totalObjectiveEReal_eq act Ω X hdim lam α β μ_h μ_v M
  have hwH_mem := VariationalAnalysis.mem_limitingSubdiff_sum_pi
    (F := fun p : Fin n × Fin l ↦ EuclideanSpace ℝ (Fin (d p.2.castSucc.succ)))
    (φ := fun p y ↦ (rH α p.2 y : EReal))
    (fun p ↦ huH_mem_aux R hα hμ_h k p)
  have hwV_mem := VariationalAnalysis.mem_limitingSubdiff_sum_pi
    (F := fun j : Fin (l + 1) ↦ LayerWeightSpace l d j)
    (φ := fun j Y ↦ (rV β j (Matrix.of fun r c ↦ Y r c) : EReal))
    (fun j ↦ huV_mem_aux R hβ hμ_v k j)
  have huθ_mem := huθ_mem_aux R hM k
  have hw_ns_flat_mem := VariationalAnalysis.mem_limitingSubdiff_add_prod hwH_mem
    (VariationalAnalysis.mem_limitingSubdiff_add_prod hwV_mem huθ_mem)
  have hw_ns_mem : stepSubdiffCovectorNS R k ∈
      VariationalAnalysis.limitingSubdiff nsState (ξ (k + 1)) :=
    (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv
      (dnnnsrBlockEquiv l n d)).mpr hw_ns_flat_mem
  rw [hQ_eq, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
    (contDiff_smoothCoupling hact).contDiffAt]
  have hw_sub : stepSubdiffCovector R k - fderiv ℝ gState (ξ (k + 1)) =
      stepSubdiffCovectorNS R k :=
    add_sub_cancel_right (stepSubdiffCovectorNS R k) (fderiv ℝ gState (ξ (k + 1)))
  rw [hw_sub]
  exact hw_ns_mem

private lemma stepSubdiffCovector_apply {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hact : ∀ j, ContDiff ℝ 1 (act j)) (k : ℕ) (v : DNNNSRState l n d) :
    let θ_hat := extrapolateTheta (R.ω (k + 1)) (ξ k).snd.snd (thetaPrev ξ k)
    let grad_θ_hat := gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
      (ξ (k + 1)).fst (ξ (k + 1)).snd.fst) θ_hat
    let errH : ∀ (_q : Fin n) (i : Fin l), EuclideanSpace ℝ (Fin (d i.castSucc.succ)) :=
      fun q i ↦ ((R.γ_h - 1) / μ_h i) • ((ξ k).fst q i - (ξ (k + 1)).fst q i) +
        (1 / μ_h i) • (hiddenOutput l d act (ξ k).snd.snd (colVec X q) i -
          hiddenOutput l d act (ξ (k + 1)).snd.snd (colVec X q) i)
    let errV : ∀ j : Fin (l + 1), LayerWeightSpace l d j := fun j ↦
      ((R.γ_v - 1) / μ_v j) • ((ξ k).snd.fst j - (ξ (k + 1)).snd.fst j) +
        (1 / μ_v j) • (((ξ k).snd.snd j).fst - ((ξ (k + 1)).snd.snd j).fst)
    let errθ : FCNNParams l d := (R.γ * R.L_θ (k + 1)) • (θ_hat - (ξ (k + 1)).snd.snd) +
      (gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
          (ξ (k + 1)).fst (ξ (k + 1)).snd.fst) (ξ (k + 1)).snd.snd - grad_θ_hat)
    stepSubdiffCovector R k v =
      (∑ q : Fin n, ∑ i : Fin l, ⟪errH q i, v.fst q i⟫_ℝ) +
      (∑ j : Fin (l + 1), ⟪errV j, v.snd.fst j⟫_ℝ) + ⟪errθ, v.snd.snd⟫_ℝ := by
  intro θ_hat grad_θ_hat errH errV errθ
  dsimp only [stepSubdiffCovector, stepSubdiffCovectorNS]
  refine stepDualSum_apply _ _ _ _ errH errV errθ ?_ ?_ ?_ v
  · intro q i y
    rw [fderiv_smoothCoupling_comp_injH hact (ξ (k + 1)) q i]
    simp only [InnerProductSpace.toDual_apply_apply, ← inner_add_left]
    exact congrArg (⟪·, y⟫_ℝ) (vector_err_comb _ _ _ _)
  · intro j Y
    rw [fderiv_smoothCoupling_comp_injV hact (ξ (k + 1)) j]
    simp only [InnerProductSpace.toDual_apply_apply, ← inner_add_left]
    exact congrArg (⟪·, Y⟫_ℝ) (vector_err_comb _ _ _ _)
  · intro dθ
    rw [fderiv_smoothCoupling_comp_injθ hact (ξ (k + 1))]
    simp only [InnerProductSpace.toDual_apply_apply, ← inner_add_left, one_div_one_div]
    exact congrArg (⟪·, dθ⟫_ℝ) (vector_sub_add_comm _ _ _)

private lemma herrH_norm_aux {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hμ_h : ∀ i, 0 < μ_h i) {C_h : ℝ} (hCh_nn : 0 ≤ C_h)
    (hCh_lip : ∀ (q : Fin n) (i : Fin l) {θ₁ θ₂ : FCNNParams l d},
      paramsLinfNorm θ₁ ≤ M → paramsLinfNorm θ₂ ≤ M →
      ‖hiddenOutput l d act θ₁ (colVec X q) i - hiddenOutput l d act θ₂ (colVec X q) i‖ ≤
        C_h * ‖θ₁ - θ₂‖)
    (k : ℕ) (q : Fin n) (i : Fin l) :
    ‖((R.γ_h - 1) / μ_h i) • ((ξ k).fst q i - (ξ (k + 1)).fst q i) +
        (1 / μ_h i) • (hiddenOutput l d act (ξ k).snd.snd (colVec X q) i -
          hiddenOutput l d act (ξ (k + 1)).snd.snd (colVec X q) i)‖ ≤
      ((R.γ_h - 1) / μ_h i + C_h / μ_h i) * ‖ξ (k + 1) - ξ k‖ := by
  have hdiff_h : ‖(ξ k).fst q i - (ξ (k + 1)).fst q i‖ ≤ ‖ξ (k + 1) - ξ k‖ := by
    rw [norm_sub_rev]; exact norm_fst_qi_le (ξ (k + 1) - ξ k) q i
  have hdiff_θ : ‖(ξ k).snd.snd - (ξ (k + 1)).snd.snd‖ ≤ ‖ξ (k + 1) - ξ k‖ := by
    rw [norm_sub_rev]; exact norm_snd_snd_le (ξ (k + 1) - ξ k)
  have h1 : ‖((R.γ_h - 1) / μ_h i) • ((ξ k).fst q i - (ξ (k + 1)).fst q i)‖ ≤
      ((R.γ_h - 1) / μ_h i) * ‖ξ (k + 1) - ξ k‖ := by
    have hcoef : 0 ≤ (R.γ_h - 1) / μ_h i :=
      div_nonneg (sub_nonneg.mpr R.hγ_h_ge_one) (hμ_h i).le
    rw [norm_smul, Real.norm_of_nonneg hcoef]
    exact mul_le_mul_of_nonneg_left hdiff_h hcoef
  have h2 : ‖(1 / μ_h i) • (hiddenOutput l d act (ξ k).snd.snd (colVec X q) i -
        hiddenOutput l d act (ξ (k + 1)).snd.snd (colVec X q) i)‖ ≤
      (C_h / μ_h i) * ‖ξ (k + 1) - ξ k‖ := by
    have hμ_nn : 0 ≤ 1 / μ_h i := one_div_nonneg.mpr (hμ_h i).le
    rw [norm_smul, Real.norm_of_nonneg hμ_nn]
    have hlip := (hCh_lip q i (R.paramsLinfNorm_le hM k) (R.paramsLinfNorm_le hM (k + 1))).trans
      (mul_le_mul_of_nonneg_left hdiff_θ hCh_nn)
    calc (1 / μ_h i) * ‖hiddenOutput l d act (ξ k).snd.snd (colVec X q) i -
          hiddenOutput l d act (ξ (k + 1)).snd.snd (colVec X q) i‖
        ≤ (1 / μ_h i) * (C_h * ‖ξ (k + 1) - ξ k‖) := mul_le_mul_of_nonneg_left hlip hμ_nn
      _ = (C_h / μ_h i) * ‖ξ (k + 1) - ξ k‖ := by ring
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma herrV_norm_aux {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hμ_v : ∀ j, 0 < μ_v j) (k : ℕ) (j : Fin (l + 1)) :
    ‖((R.γ_v - 1) / μ_v j) • ((ξ k).snd.fst j - (ξ (k + 1)).snd.fst j) +
        (1 / μ_v j) • (((ξ k).snd.snd j).fst - ((ξ (k + 1)).snd.snd j).fst)‖ ≤
      ((R.γ_v - 1) / μ_v j + 1 / μ_v j) * ‖ξ (k + 1) - ξ k‖ := by
  have hdiff_V : ‖(ξ k).snd.fst j - (ξ (k + 1)).snd.fst j‖ ≤ ‖ξ (k + 1) - ξ k‖ := by
    rw [norm_sub_rev]; exact norm_snd_fst_j_le (ξ (k + 1) - ξ k) j
  have hdiff_θ : ‖(ξ k).snd.snd - (ξ (k + 1)).snd.snd‖ ≤ ‖ξ (k + 1) - ξ k‖ := by
    rw [norm_sub_rev]; exact norm_snd_snd_le (ξ (k + 1) - ξ k)
  have h1 : ‖((R.γ_v - 1) / μ_v j) • ((ξ k).snd.fst j - (ξ (k + 1)).snd.fst j)‖ ≤
      ((R.γ_v - 1) / μ_v j) * ‖ξ (k + 1) - ξ k‖ := by
    have hcoef : 0 ≤ (R.γ_v - 1) / μ_v j :=
      div_nonneg (sub_nonneg.mpr R.hγ_v_ge_one) (hμ_v j).le
    rw [norm_smul, Real.norm_of_nonneg hcoef]
    exact mul_le_mul_of_nonneg_left hdiff_V hcoef
  have h2 : ‖(1 / μ_v j) • (((ξ k).snd.snd j).fst - ((ξ (k + 1)).snd.snd j).fst)‖ ≤
      (1 / μ_v j) * ‖ξ (k + 1) - ξ k‖ := by
    have hμ_nn : 0 ≤ 1 / μ_v j := one_div_nonneg.mpr (hμ_v j).le
    rw [norm_smul, Real.norm_of_nonneg hμ_nn]
    have hsub_eq : ((ξ k).snd.snd j).fst - ((ξ (k + 1)).snd.snd j).fst =
        (((ξ k).snd.snd - (ξ (k + 1)).snd.snd) j).fst := rfl
    have ha : ‖(((ξ k).snd.snd - (ξ (k + 1)).snd.snd) j).fst‖ ≤
        ‖((ξ k).snd.snd - (ξ (k + 1)).snd.snd) j‖ :=
      norm_withLp_prod_fst_le (((ξ k).snd.snd - (ξ (k + 1)).snd.snd) j)
    have hj_le : ‖((ξ k).snd.snd j).fst - ((ξ (k + 1)).snd.snd j).fst‖ ≤ ‖ξ (k + 1) - ξ k‖ := by
      rw [hsub_eq]
      exact ha.trans ((PiLp.norm_apply_le ((ξ k).snd.snd - (ξ (k + 1)).snd.snd) j).trans hdiff_θ)
    exact mul_le_mul_of_nonneg_left hj_le hμ_nn
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Step-$k$ limiting subgradient error bound** (Appendix D): at every iteration `k` of a
`DNNNSRRun` with `R.L_θ (k + 1) ≤ L_max`, there exists a limiting subgradient
`w ∈ VariationalAnalysis.limitingSubdiff (totalObjectiveEReal ...) (ξ (k + 1))` whose dual norm
is bounded by `b * (‖ξ (k + 1) - ξ k‖ + R.ω (k + 1) * ‖(ξ k).snd.snd - thetaPrev ξ k‖)`, where
`b > 0` depends only on the fixed problem dimensions, box radius `M`, and `L_max`. -/
theorem exists_limitingSubdiff_totalObjectiveEReal_step {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    (hact : ∀ j, ContDiff ℝ 1 (act j)) {L_max : ℝ} (hL_ub : ∀ k, R.L_θ (k + 1) ≤ L_max) :
    ∃ b > (0 : ℝ), ∀ k : ℕ,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff
          (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) (ξ (k + 1)),
        ‖w‖ ≤ b * (‖ξ (k + 1) - ξ k‖ + R.ω (k + 1) * ‖(ξ k).snd.snd - thetaPrev ξ k‖) := by
  obtain ⟨C_h, hCh_nn, hCh_lip⟩ := exists_hiddenOutput_lipschitz_on_ball hact X hM
  let cH : ℝ := ∑ _q : Fin n, ∑ i : Fin l, ((R.γ_h - 1) / μ_h i + C_h / μ_h i)
  let cV : ℝ := ∑ j : Fin (l + 1), ((R.γ_v - 1) / μ_v j + 1 / μ_v j)
  let b : ℝ := cH + cV + (R.γ + 1) * L_max + 1
  have hcH_nn : 0 ≤ cH := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ by
    have h1 : 0 ≤ R.γ_h - 1 := sub_nonneg.mpr R.hγ_h_ge_one
    have hμ := hμ_h i
    positivity
  have hcV_nn : 0 ≤ cV := Finset.sum_nonneg fun j _ ↦ by
    have h1 : 0 ≤ R.γ_v - 1 := sub_nonneg.mpr R.hγ_v_ge_one
    have hμ := hμ_v j
    positivity
  have hb_pos : 0 < b := by
    have hL0 := (R.hL_pos 1).le.trans (hL_ub 0)
    have hγ := R.hγ_gt_one
    dsimp only [b]
    positivity
  refine ⟨b, hb_pos, fun k ↦ ⟨stepSubdiffCovector R k,
    stepSubdiffCovector_mem R hM hα hβ hμ_h hμ_v hact k, ?_⟩⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hb_pos.le (add_nonneg
    (norm_nonneg _) (mul_nonneg (R.hω_nonneg (k + 1)) (norm_nonneg _)))) fun v ↦ ?_
  rw [stepSubdiffCovector_apply R hact k v, Real.norm_eq_abs]
  have hsum_step : cH * ‖ξ (k + 1) - ξ k‖ + cV * ‖ξ (k + 1) - ξ k‖ +
      ((R.γ + 1) * L_max) *
        (‖ξ (k + 1) - ξ k‖ + R.ω (k + 1) * ‖(ξ k).snd.snd - thetaPrev ξ k‖) ≤
      b * (‖ξ (k + 1) - ξ k‖ + R.ω (k + 1) * ‖(ξ k).snd.snd - thetaPrev ξ k‖) := by
    have hd_ext_nn : 0 ≤ R.ω (k + 1) * ‖(ξ k).snd.snd - thetaPrev ξ k‖ :=
      mul_nonneg (R.hω_nonneg (k + 1)) (norm_nonneg _)
    nlinarith [norm_nonneg (ξ (k + 1) - ξ k), hcH_nn, hcV_nn]
  exact stepDualNorm_le _ _ _
    (fun _q i ↦ (R.γ_h - 1) / μ_h i + C_h / μ_h i)
    (fun j ↦ (R.γ_v - 1) / μ_v j + 1 / μ_v j)
    ((R.γ + 1) * L_max) ‖ξ (k + 1) - ξ k‖
    (R.ω (k + 1) * ‖(ξ k).snd.snd - thetaPrev ξ k‖) b
    (herrH_norm_aux R hM hμ_h hCh_nn hCh_lip k)
    (herrV_norm_aux R hμ_v k)
    (herrθ_norm_aux R hL_ub k)
    hsum_step v

/-- Uniform step-$k$ limiting subgradient bound
`‖w‖ ≤ b * (‖ξ (k + 1) - ξ k‖ + ‖(ξ k).snd.snd - thetaPrev ξ k‖)` when `L_θ` satisfies
`0 < L_min ≤ R.L_θ k ≤ L_max`. -/
theorem exists_limitingSubdiff_totalObjectiveEReal_step_of_bounds {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    (hact : ∀ j, ContDiff ℝ 1 (act j))
    {L_min L_max : ℝ} (hL_min : 0 < L_min) (hL_lb : ∀ k, L_min ≤ R.L_θ k)
    (hL_ub : ∀ k, R.L_θ k ≤ L_max) :
    ∃ b > (0 : ℝ), ∀ k : ℕ,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff
          (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) (ξ (k + 1)),
        ‖w‖ ≤ b * (‖ξ (k + 1) - ξ k‖ + ‖(ξ k).snd.snd - thetaPrev ξ k‖) := by
  obtain ⟨b₀, hb₀, hstep⟩ := exists_limitingSubdiff_totalObjectiveEReal_step R hM hα hβ hμ_h hμ_v
    hact (fun k ↦ hL_ub (k + 1))
  let W_max : ℝ := ((R.γ - 1) / (2 * (R.γ + 1))) * Real.sqrt (L_max / L_min)
  have hW_nn : 0 ≤ W_max := by
    have hγ := R.hγ_gt_one
    have hL_max_pos : 0 < L_max := hL_min.trans_le ((hL_lb 0).trans (hL_ub 0))
    positivity
  let b : ℝ := b₀ * (1 + W_max)
  have hb_pos : 0 < b := mul_pos hb₀ (by linarith)
  refine ⟨b, hb_pos, fun k ↦ ?_⟩
  obtain ⟨w, hw_mem, hw_norm⟩ := hstep k
  have hω_le : R.ω (k + 1) ≤ W_max := by
    have h1 := R.hω_bound (k + 1) (Nat.succ_pos k)
    rw [Nat.add_sub_cancel] at h1
    have hratio : R.δ (k + 1) * (R.L_θ k / R.L_θ (k + 1)) ≤ L_max / L_min := by
      have hdiv : R.L_θ k / R.L_θ (k + 1) ≤ L_max / L_min :=
        div_le_div₀ ((hL_min.le.trans (hL_lb k)).trans (hL_ub k)) (hL_ub k) hL_min (hL_lb (k + 1))
      have hratio_nn : 0 ≤ R.L_θ k / R.L_θ (k + 1) :=
        div_nonneg (R.hL_pos k).le (R.hL_pos (k + 1)).le
      exact (mul_le_of_le_one_left hratio_nn (R.hδ_lt_one (k + 1)).le).trans hdiv
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio)
      (div_nonneg (by linarith [R.hγ_gt_one]) (by linarith [R.hγ_gt_one])))
  refine ⟨w, hw_mem, hw_norm.trans ?_⟩
  have hsum_le : ‖ξ (k + 1) - ξ k‖ + R.ω (k + 1) * ‖(ξ k).snd.snd - thetaPrev ξ k‖ ≤
      (1 + W_max) * (‖ξ (k + 1) - ξ k‖ + ‖(ξ k).snd.snd - thetaPrev ξ k‖) := by
    have hω_mul := mul_le_mul_of_nonneg_right hω_le (norm_nonneg ((ξ k).snd.snd - thetaPrev ξ k))
    have h0 := norm_nonneg (ξ (k + 1) - ξ k)
    have h1 := norm_nonneg ((ξ k).snd.snd - thetaPrev ξ k)
    nlinarith [hW_nn, h0, h1]
  exact (mul_le_mul_of_nonneg_left hsum_le hb₀.le).trans_eq (by ring)

end StepSubgradientBound


end Papers.arxiv_2403_10232
