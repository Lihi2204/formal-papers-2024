module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, "On the Stability of
   Generalized Hyperbolic Operators", arXiv:2404.10410, https://arxiv.org/abs/2404.10410.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10410.MainTheorem

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Uniqueness Dichotomy, Lipschitz Dependence, Uniform Conjugacies, and Absolute Stability

This module formalizes the remaining assertions of Theorem `Main2` and the three concluding
remarks in Section 3 (`\label{Section3}`, lines 325–336 and 764–941) of Nilson C. Bernardes Jr.,
*"On the Stability of Generalized Hyperbolic Operators"* (`arXiv:2404.10410`):

1. **Uniqueness dichotomy (`Manuscript.tex:325, 764-855`)**:
   - When `T` is hyperbolic (`IsHyperbolic T`) and `1 ≤ p`, the bounded-from-identity conjugating
     homeomorphism (and uniform homeomorphism) in Parts `(A)` and `(B)` of Theorem `Main2` is
     unique (`IsHyperbolic.eq_ghConjugacyEquiv`, `IsHyperbolic.theorem_main2_partA_unique`,
     `IsHyperbolic.theorem_main2_partB_unique`).
   - When `T` is generalized hyperbolic but not hyperbolic (`¬ IsHyperbolic T`), translations
     along a nonzero fixed point `z` of `T` produce an injective `𝕜`-indexed family of distinct
     conjugacies (`not_unique_conjugacy_of_not_isHyperbolic`), establishing the equivalence
     `theorem_main2_uniqueness_iff_isHyperbolic`.
2. **Lipschitz and uniform continuity of `ℒ ↦ h_ℒ` (`Manuscript.tex:326-335, 857-908`)**:
   - `supNorm_ghConjugacyEquiv_sub_le` proves the `p`-independent Lipschitz bound
     `‖h_ℒ - h_{ℒ'}‖_∞ ≤ (2 a b (1 + t) / ((1 - δ)(1 - t))) * max_{j < p} ‖L_j - L'_j‖_∞`
     (`\label{LipConstant}`, line 905), yielding `theorem_main2_lipschitz_choice_partA` and
     `theorem_main2_lipschitz_choice_partB`.
3. **Uniform-homeomorphism (`UniformEquiv`) version (`Manuscript.tex:910-923`)**:
   - `theorem_main2_uniform_partA`, `theorem_main2_uniform_partB`, and `theorem_uniform_main`
     establish Theorem `Main2` and Theorem `Main` for `UniformEquiv`.
4. **Absolute structural stability (`Manuscript.tex:925-941`)**:
   - `IsAbsolutelyStructurallyStable`, `supNorm_ghConjugacyEquiv_sub_id_le_perturbation`, and
     `IsGeneralizedHyperbolic.isAbsolutelyStructurallyStable`.

## Main declarations

* `Papers.arxiv_2404_10410.IsHyperbolic.eq_ghConjugacyEquiv`
* `Papers.arxiv_2404_10410.IsHyperbolic.theorem_main2_partA_unique`
* `Papers.arxiv_2404_10410.IsHyperbolic.theorem_main2_partB_unique`
* `Papers.arxiv_2404_10410.not_unique_conjugacy_of_not_isHyperbolic`
* `Papers.arxiv_2404_10410.theorem_main2_uniqueness_iff_isHyperbolic`
* `Papers.arxiv_2404_10410.supNorm_ghConjugacyEquiv_sub_le`
* `Papers.arxiv_2404_10410.theorem_main2_lipschitz_choice_partA`
* `Papers.arxiv_2404_10410.theorem_main2_lipschitz_choice_partB`
* `Papers.arxiv_2404_10410.theorem_main2_uniform_partA`
* `Papers.arxiv_2404_10410.theorem_main2_uniform_partB`
* `Papers.arxiv_2404_10410.theorem_uniform_main`
* `Papers.arxiv_2404_10410.IsAbsolutelyStructurallyStable`
* `Papers.arxiv_2404_10410.IsGeneralizedHyperbolic.isAbsolutelyStructurallyStable`

## Source correspondence

* `Manuscript.tex`:
  - Line 325, lines 764–831: `IsHyperbolic.eq_ghConjugacyEquiv`,
    `IsHyperbolic.theorem_main2_partA_unique`, `IsHyperbolic.theorem_main2_partB_unique`.
  - Line 325, lines 832–855: `shiftConjugacyHomeomorph`, `not_unique_conjugacy_of_not_isHyperbolic`,
    `theorem_main2_uniqueness_iff_isHyperbolic`.
  - Lines 326–335, 857–908: `supNorm_ghConjugacyEquiv_sub_le`,
    `theorem_main2_lipschitz_choice_partA`, `theorem_main2_lipschitz_choice_partB`.
  - Lines 910–923: `theorem_main2_uniform_partA`, `theorem_main2_uniform_partB`,
    `theorem_uniform_main`, `IsHyperbolic.uniformEquiv_eq_ghConjugacyEquiv`,
    `not_unique_uniformConjugacy_of_not_isHyperbolic`.
  - Lines 925–941: `IsAbsolutelyStructurallyStable`,
    `supNorm_ghConjugacyEquiv_sub_id_le_perturbation`,
    `IsGeneralizedHyperbolic.isAbsolutelyStructurallyStable`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2404_10410

/-! ### Uniqueness of conjugacy for hyperbolic operators -/

section HyperbolicUniqueness

private noncomputable def uniquenessSeq {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) {p : ℕ} (L : Fin p → X → X) (g : X → X) :
    ℕ → X → X
  | 0, x => g x - x
  | k + 1, x =>
      if hk : k < p then
        let i : Fin p := (⟨k, hk⟩ : Fin p).rev
        (T (T.symm x + uniquenessSeq T L g k (T.symm x)) +
          L i (T.symm x + uniquenessSeq T L g k (T.symm x))) - x
      else
        0

private lemma continuous_uniquenessSeq {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) {p : ℕ} {L : Fin p → X → X}
    (hLLip : ∀ j, Metric.IsLipschitz (L j)) {g : X → X} (hg : Continuous g) (k : ℕ) :
    Continuous (uniquenessSeq T L g k) := by
  induction k with
  | zero => exact hg.sub continuous_id
  | succ m ih =>
    dsimp only [uniquenessSeq]
    split_ifs with hm
    · have hinner : Continuous (fun x : X ↦ T.symm x + uniquenessSeq T L g m (T.symm x)) :=
        (T.symm : X →L[𝕜] X).continuous.add (ih.comp (T.symm : X →L[𝕜] X).continuous)
      exact (((T : X →L[𝕜] X).continuous.comp hinner).add
        ((hLLip _).continuous.comp hinner)).sub continuous_id
    · exact continuous_zero

private lemma isBoundedMap_uniquenessSeq {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) {p : ℕ} {L : Fin p → X → X}
    (hLb : ∀ j, IsBoundedMap (L j)) {g : X → X} (hgb : IsBoundedMap (fun x : X ↦ g x - x))
    (k : ℕ) :
    IsBoundedMap (uniquenessSeq T L g k) := by
  induction k with
  | zero => exact hgb
  | succ m ih =>
    dsimp only [uniquenessSeq]
    split_ifs with hm
    · let i : Fin p := (⟨m, hm⟩ : Fin p).rev
      have h1 : IsBoundedMap (fun x : X ↦ (T : X →L[𝕜] X) (uniquenessSeq T L g m (T.symm x))) := by
        obtain ⟨C, hC⟩ := isBoundedMap_iff.mp ih
        refine isBoundedMap_iff.mpr ⟨‖(T : X →L[𝕜] X)‖ * C, fun x ↦ ?_⟩
        exact ((T : X →L[𝕜] X).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hC (T.symm x)) (norm_nonneg _))
      have h2 : IsBoundedMap
          (fun x : X ↦ L i (T.symm x + uniquenessSeq T L g m (T.symm x))) := by
        obtain ⟨C, hC⟩ := isBoundedMap_iff.mp (hLb i)
        exact isBoundedMap_iff.mpr ⟨C, fun x ↦ hC _⟩
      exact (isBoundedMap_congr fun x ↦ by
        dsimp only [Pi.add_apply, i]
        rw [map_add, T.apply_symm_apply, add_assoc]
        exact (add_sub_cancel_left x _).symm).mp (h1.add h2)
    · exact isBoundedMap_zero

private lemma id_add_uniquenessSeq_eq {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) {p : ℕ} (L : Fin p → X → X) (g : X → X)
    {m : ℕ} (hm : m ≤ p) (x : X) :
    x + uniquenessSeq T L g m x =
      compPerturbedRev T (fun i : Fin m ↦ L (⟨i.val, lt_of_lt_of_le i.isLt hm⟩ : Fin p).rev)
        (g ((T.symm ^ m : X ≃L[𝕜] X) x)) := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero]
    change x + (g x - x) = g x
    abel
  | succ k ih =>
    have hk : k < p := Nat.lt_of_succ_le hm
    have hstep : x + uniquenessSeq T L g (k + 1) x =
        T (T.symm x + uniquenessSeq T L g k (T.symm x)) +
          L (⟨k, hk⟩ : Fin p).rev (T.symm x + uniquenessSeq T L g k (T.symm x)) := by
      dsimp only [uniquenessSeq]
      split_ifs
      abel
    rw [hstep, ih hk.le (T.symm x), compPerturbedRev_succ]
    have hpow : ((T.symm ^ k : X ≃L[𝕜] X) (T.symm x)) = ((T.symm ^ (k + 1) : X ≃L[𝕜] X) x) := by
      rw [pow_succ]
      rfl
    rw [hpow]
    rfl

private lemma compPerturbedRev_eq_of_eq_succ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) {p m : ℕ} (hp : p = m + 1) (L : Fin p → X → X)
    (w : X) :
    T (compPerturbedRev T (fun i : Fin m ↦ L (⟨i.val, by omega⟩ : Fin p).rev) w) +
      L (⟨m, by omega⟩ : Fin p).rev
        (compPerturbedRev T (fun i : Fin m ↦ L (⟨i.val, by omega⟩ : Fin p).rev) w) =
    compPerturbedRev T (fun i : Fin p ↦ L i.rev) w := by
  subst hp
  rw [compPerturbedRev_succ]
  rfl

private lemma pow_comp_symm_pow_eq_of_eq_succ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) {p m : ℕ} (hp : p = m + 1) (x : X) :
    ((T ^ p : X ≃L[𝕜] X) ((T.symm ^ m : X ≃L[𝕜] X) x)) = T x := by
  subst hp
  rw [pow_succ']
  change T (((T ^ m : X ≃L[𝕜] X) ((T.symm ^ m : X ≃L[𝕜] X) x))) = T x
  congr 1
  induction m generalizing x with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ r ihr =>
    rw [pow_succ', pow_succ]
    exact (congrArg T (ihr (T.symm x))).trans (T.apply_symm_apply x)

private noncomputable def uniquenessSpaceF {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X) (hY : Y = ⊤) {p : ℕ}
    {L : Fin p → X → X} (hLb : ∀ j, IsBoundedMap (L j)) (hLLip : ∀ j, Metric.IsLipschitz (L j))
    {g : X → X} (hg : Continuous g) (hgb : IsBoundedMap (fun x : X ↦ g x - x)) :
    SpaceF 𝕜 X Y p :=
  fun j ↦
    let f : X →ᵇ X := BoundedContinuousFunction.mkOfBound
      ⟨uniquenessSeq T L g j.val, continuous_uniquenessSeq T hLLip hg j.val⟩
      (2 * max 0 (supNorm (uniquenessSeq T L g j.val)))
      (fun x₁ x₂ ↦ by
        have hb := isBoundedMap_uniquenessSeq T hLb hgb j.val
        have h1 : ‖uniquenessSeq T L g j.val x₁‖ ≤ max 0 (supNorm (uniquenessSeq T L g j.val)) :=
          (norm_apply_le_supNorm hb x₁).trans (le_max_right _ _)
        have h2 : ‖uniquenessSeq T L g j.val x₂‖ ≤ max 0 (supNorm (uniquenessSeq T L g j.val)) :=
          (norm_apply_le_supNorm hb x₂).trans (le_max_right _ _)
        calc
          dist (uniquenessSeq T L g j.val x₁) (uniquenessSeq T L g j.val x₂)
            ≤ ‖uniquenessSeq T L g j.val x₁‖ + ‖uniquenessSeq T L g j.val x₂‖ :=
              dist_le_norm_add_norm _ _
          _ ≤ max 0 (supNorm (uniquenessSeq T L g j.val)) +
                max 0 (supNorm (uniquenessSeq T L g j.val)) :=
              add_le_add h1 h2
          _ = 2 * max 0 (supNorm (uniquenessSeq T L g j.val)) := by ring)
    f.codRestrict (Y : Set X) fun _ ↦ hY ▸ Submodule.mem_top

private lemma uniquenessSpaceF_apply {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X) (hY : Y = ⊤) {p : ℕ}
    {L : Fin p → X → X} (hLb : ∀ j, IsBoundedMap (L j)) (hLLip : ∀ j, Metric.IsLipschitz (L j))
    {g : X → X} (hg : Continuous g) (hgb : IsBoundedMap (fun x : X ↦ g x - x))
    (j : ZMod p) (x : X) :
    (uniquenessSpaceF T Y hY hLb hLLip hg hgb j x : X) = uniquenessSeq T L g j.val x :=
  rfl

private lemma cohomDiffCLM_uniquenessSpaceF {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X) (hY : Y = ⊤) {p : ℕ}
    [NeZero p] {L : Fin p → X → X} (hLb : ∀ j, IsBoundedMap (L j))
    (hLLip : ∀ j, Metric.IsLipschitz (L j)) (R_unpert : ZMod p → (X ≃ᵤ X))
    (hR : ∀ (j : ZMod p) (x : X), R_unpert j x = T x) (L_zmod : SpaceG X p)
    (hL_eq : ∀ (j : ZMod p) (x : X), L_zmod j x = L (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev x)
    {g : X → X} (hg : Continuous g) (hgb : IsBoundedMap (fun x : X ↦ g x - x))
    (hconj : ∀ x : X, compPerturbed T L (g x) = g ((T ^ p : X ≃L[𝕜] X) x)) :
    cohomDiffCLM T Y p R_unpert (uniquenessSpaceF T Y hY hLb hLLip hg hgb) =
      nonlinearPhi1 L_zmod (uniquenessSpaceF T Y hY hLb hLLip hg hgb) := by
  ext j x
  simp only [cohomDiffCLM_apply, nonlinearPhi1_apply, uniquenessSpaceF_apply, hR, hL_eq]
  have hj : j.val < p := ZMod.val_lt j
  by_cases hj1 : j.val + 1 < p
  · have h1lt : 1 < p := by omega
    have hval1 : (1 : ZMod p).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt h1lt]
    have hval : (j + 1).val = j.val + 1 := by
      rw [ZMod.val_add, hval1, Nat.mod_eq_of_lt hj1]
    rw [hval]
    dsimp only [uniquenessSeq]
    split_ifs
    rw [T.symm_apply_apply, map_add]
    abel
  · have hjeq : j.val + 1 = p := Nat.le_antisymm hj (Nat.not_lt.mp hj1)
    have hval0 : (j + 1).val = 0 := by
      have hcast : ((j.val + 1 : ℕ) : ZMod p) = j + 1 := by push_cast; simp
      rw [← hcast, hjeq, ZMod.natCast_self, ZMod.val_zero]
    rw [hval0]
    have h0 : uniquenessSeq T L g 0 (T x) = g (T x) - T x := rfl
    rw [h0]
    have hrec := id_add_uniquenessSeq_eq T L g (Nat.le_of_lt hj) x
    have hfull : T (x + uniquenessSeq T L g j.val x) +
        L (⟨j.val, hj⟩ : Fin p).rev (x + uniquenessSeq T L g j.val x) =
        compPerturbedRev T (fun i : Fin p ↦ L i.rev)
          (g ((T.symm ^ j.val : X ≃L[𝕜] X) x)) := by
      rw [hrec]
      exact compPerturbedRev_eq_of_eq_succ T hjeq.symm L _
    conv_rhs at hfull => rw [compPerturbedRev_eq_compPerturbed]
    have hrev2 : (fun i : Fin p ↦ L i.rev.rev) = L := by ext i y; simp
    rw [hrev2, hconj, pow_comp_symm_pow_eq_of_eq_succ T hjeq.symm x] at hfull
    rw [← hfull, map_add]
    abel

/-- Uniqueness of the conjugating homeomorphism in Theorem `Main2`
(`Manuscript.tex:325, 764-831`): when `T` is hyperbolic (`IsHyperbolic T`) and `1 ≤ p`, any
homeomorphism `g : X ≃ₜ X` conjugating `compPerturbed T L` to `T ^ p` with `g - I_X` bounded
coincides with `(ghConjugacyEquiv ...).toHomeomorph`. -/
theorem IsHyperbolic.eq_ghConjugacyEquiv {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X) (hT : IsHyperbolic T)
    {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    (hMspec : complexSpectrum (restrictInvariant (T : X →L[𝕜] X) M hM) ⊆ Metric.ball (0 : ℂ) 1)
    (hNspec : complexSpectrum (restrictInvariant (T.symm : X →L[𝕜] X) N hN) ⊆ Metric.ball (0 : ℂ) 1)
    {a t b δ : ℝ} (ha : 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1) (hb : 1 ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    {p : ℕ} (hp : 1 ≤ p) (L : Fin p → X → X)
    (hLb : ∀ j, IsBoundedMap (L j)) (hLLip : ∀ j, Metric.IsLipschitz (L j))
    (hLLip_lt : ∀ j, Metric.lipschitzSeminorm (L j) < ghEpsilon T a t b δ)
    {g : X ≃ₜ X} (hconj : compPerturbed T L = ⇑g ∘ ⇑(T ^ p) ∘ ⇑g.symm)
    (hgb : IsBoundedMap (fun x : X ↦ g x - x)) :
    g = (ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
      hbM hbN p L hLb hLLip hLLip_lt).toHomeomorph := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hY_top : ghSubspaceY T M N = ⊤ :=
    hT.ghSubspaceY_eq_top hcompl hM hN hMspec hNspec
  have hY_projN : ∀ w ∈ ghSubspaceY T M N, T (N.projectionL M hcompl.symm w) ∈ N :=
    fun w hw ↦ (mem_ghSubspaceY_iff_proj hcompl hN w).mp hw
  obtain ⟨R_unpert, L_zmod, U, hR_eq, hL_eq, _, _, hU_fp, hU_apply⟩ :=
    ghConjugacyEquiv_fiber_fixedPoint T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
      hbM hbN p L hLb hLLip hLLip_lt
  have hsemiconj : ∀ x : X, compPerturbed T L (g x) = g ((T ^ p : X ≃L[𝕜] X) x) := by
    intro x
    have h1 := congrFun hconj (g x)
    simp only [Function.comp_apply, g.symm_apply_apply] at h1
    exact h1
  let B : SpaceF 𝕜 X (ghSubspaceY T M N) p :=
    uniquenessSpaceF T (ghSubspaceY T M N) hY_top hLb hLLip g.continuous hgb
  have hΨB : cohomDiffCLM T (ghSubspaceY T M N) p R_unpert B = nonlinearPhi1 L_zmod B :=
    cohomDiffCLM_uniquenessSpaceF T (ghSubspaceY T M N) hY_top hLb hLLip R_unpert hR_eq
      L_zmod hL_eq g.continuous hgb hsemiconj
  have hB_fp : cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1 hM_decay hN_decay
      hbM hbN p R_unpert (nonlinearPhi1 L_zmod B) = B := by
    rw [← hΨB]
    exact cohomInvCLM_cohomDiffCLM T hcompl hM hN le_sup_left le_sup_right hY_projN ha ht0 ht1
      hM_decay hN_decay hbM hbN p R_unpert B
  have hBU : B = U := by
    refine injective_cohomDiffCLM T hcompl hM hN le_sup_left hY_projN ha ht0 ht1 hM_decay hN_decay
      hbM hbN p R_unpert ?_
    change cohomDiffCLM T (ghSubspaceY T M N) p R_unpert B =
      cohomDiffCLM T (ghSubspaceY T M N) p R_unpert U
    have hΨU : cohomDiffCLM T (ghSubspaceY T M N) p R_unpert U = nonlinearPhi1 L_zmod U := by
      have h := cohomDiffCLM_cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
        hM_decay hN_decay hbM hbN p R_unpert (nonlinearPhi1 L_zmod U)
      rwa [← hU_fp] at h
    have : CompleteSpace (ghSubspaceY T M N) := (isClosed_ghSubspaceY hcompl hN).completeSpace_coe
    let Ψ₁_inv : SpaceG X p →L[𝕜] SpaceF 𝕜 X (ghSubspaceY T M N) p :=
      cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1 hM_decay hN_decay
        hbM hbN p R_unpert
    have hcontract : ContractingWith
        ⟨(a * b * (1 + t) / (1 - t)) * ghEpsilon T a t b δ,
          mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr ht1.le))
            (ghEpsilon_pos T ha ht0 ht1 hb hδ0).le⟩
        (fun F : SpaceF 𝕜 X (ghSubspaceY T M N) p ↦ Ψ₁_inv (nonlinearPhi1 L_zmod F)) := by
      have heps := ghEpsilon_pos T ha ht0 ht1 hb hδ0
      have hLLip_zmod : ∀ j : ZMod p, Metric.IsLipschitz (⇑(L_zmod j)) := fun j ↦ by
        have hfn : (⇑(L_zmod j)) = L (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev := funext (hL_eq j)
        exact hfn ▸ hLLip _
      have hLLip_zmod_le : ∀ j : ZMod p,
          Metric.lipschitzSeminorm (⇑(L_zmod j)) ≤ ghEpsilon T a t b δ := fun j ↦ by
        have hfn : (⇑(L_zmod j)) = L (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev := funext (hL_eq j)
        exact hfn ▸ (hLLip_lt _).le
      refine ⟨lt_of_le_of_lt (b := δ) (ghContraction_mul_ghEpsilon_le T ha ht0 ht1 hb hδ0.le) hδ1,
        ?_⟩
      refine LipschitzWith.of_dist_le_mul fun F₁ F₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      have h1 : ‖Ψ₁_inv (nonlinearPhi1 L_zmod F₁ - nonlinearPhi1 L_zmod F₂)‖ ≤
          ‖Ψ₁_inv‖ * ‖nonlinearPhi1 L_zmod F₁ - nonlinearPhi1 L_zmod F₂‖ := Ψ₁_inv.le_opNorm _
      have h2 : ‖Ψ₁_inv‖ ≤ a * b * (1 + t) / (1 - t) :=
        norm_cohomInvCLM_le T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
          hM_decay hN_decay hbM hbN p R_unpert
      have h3 : ‖nonlinearPhi1 L_zmod F₁ - nonlinearPhi1 L_zmod F₂‖ ≤
          ghEpsilon T a t b δ * ‖F₁ - F₂‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        exact (lipschitzWith_nonlinearPhi1 (ghSubspaceY T M N) L_zmod heps.le
          hLLip_zmod hLLip_zmod_le).dist_le_mul F₁ F₂
      calc
        ‖Ψ₁_inv (nonlinearPhi1 L_zmod F₁ - nonlinearPhi1 L_zmod F₂)‖
          ≤ ‖Ψ₁_inv‖ * ‖nonlinearPhi1 L_zmod F₁ - nonlinearPhi1 L_zmod F₂‖ := h1
        _ ≤ (a * b * (1 + t) / (1 - t)) * (ghEpsilon T a t b δ * ‖F₁ - F₂‖) :=
            mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
        _ = ((a * b * (1 + t) / (1 - t)) * ghEpsilon T a t b δ) * ‖F₁ - F₂‖ := by ring
    have hB_isFp : Function.IsFixedPt (fun F ↦ Ψ₁_inv (nonlinearPhi1 L_zmod F)) B := hB_fp
    have hU_isFp : Function.IsFixedPt (fun F ↦ Ψ₁_inv (nonlinearPhi1 L_zmod F)) U := hU_fp.symm
    have hfix_eq : B = U :=
      (hcontract.fixedPoint_unique hB_isFp).trans (hcontract.fixedPoint_unique hU_isFp).symm
    rw [hΨB, hΨU, hfix_eq]
  ext x
  have hB0 : (B 0 x : X) = g x - x := by
    change uniquenessSeq T L g (0 : ZMod p).val x = g x - x
    rw [ZMod.val_zero]
    rfl
  have hU0 : (B 0 x : X) = (U 0 x : X) := congrArg (fun F : SpaceF 𝕜 X _ p ↦ (F 0 x : X)) hBU
  rw [UniformEquiv.toHomeomorph_apply, hU_apply x, ← hU0, hB0, add_sub_cancel]

/-- Uniform-homeomorphism (`UniformEquiv`) uniqueness when `IsHyperbolic T`
(`Manuscript.tex:910-923`). -/
theorem IsHyperbolic.uniformEquiv_eq_ghConjugacyEquiv {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X)
    (hT : IsHyperbolic T) {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    (hMspec : complexSpectrum (restrictInvariant (T : X →L[𝕜] X) M hM) ⊆ Metric.ball (0 : ℂ) 1)
    (hNspec : complexSpectrum (restrictInvariant (T.symm : X →L[𝕜] X) N hN) ⊆ Metric.ball (0 : ℂ) 1)
    {a t b δ : ℝ} (ha : 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1) (hb : 1 ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    {p : ℕ} (hp : 1 ≤ p) (L : Fin p → X → X)
    (hLb : ∀ j, IsBoundedMap (L j)) (hLLip : ∀ j, Metric.IsLipschitz (L j))
    (hLLip_lt : ∀ j, Metric.lipschitzSeminorm (L j) < ghEpsilon T a t b δ)
    {g : X ≃ᵤ X} (hconj : IsUniformConjugacy g (⇑(T ^ p)) (compPerturbed T L))
    (hgb : IsBoundedMap (fun x : X ↦ g x - x)) :
    g = ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
      hbM hbN p L hLb hLLip hLLip_lt := by
  have hhomeo : g.toHomeomorph = (ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay
      hN_decay hbM hbN p L hLb hLLip hLLip_lt).toHomeomorph :=
    hT.eq_ghConjugacyEquiv T hcompl hM hN hMspec hNspec ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
      hbM hbN hp L hLb hLLip hLLip_lt (isUniformConjugacy_iff_comp_symm.mp hconj) hgb
  ext x
  exact DFunLike.congr_fun hhomeo x

/-- Unique-existence refinement of Theorem `Main2` Part `(A)` for `1 ≤ p` when `T` is hyperbolic
(`Manuscript.tex:307-314, 325`). -/
theorem IsHyperbolic.theorem_main2_partA_unique {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {T : X ≃L[𝕜] X} (hT : IsHyperbolic T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℕ), 1 ≤ p → ∀ (L : Fin p → X → X),
      (∀ j : Fin p, IsBoundedMap (L j) ∧ Metric.IsLipschitz (L j) ∧
        Metric.lipschitzSeminorm (L j) < ε) →
      ∃! h : X ≃ₜ X,
        compPerturbed T L = ⇑h ∘ ⇑(T ^ p) ∘ ⇑h.symm ∧
        IsBoundedMap (fun x : X ↦ h x - x) := by
  obtain ⟨M, N, hcompl, hM, hN, a, t, b, ha, ht0, ht1, hb, hM_dec, hN_dec, hbM, hbN,
    hMspec, hNspec⟩ := exists_gh_stability_params hT.isGeneralizedHyperbolic
  refine ⟨ghEpsilon T a t b (1 / 2), ghEpsilon_pos T ha ht0 ht1 hb (by norm_num),
    fun p hp L hL ↦ ?_⟩
  let heq := ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb (by norm_num) (by norm_num)
    hM_dec hN_dec hbM hbN p L
    (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.1) (fun j ↦ (hL j).2.2)
  refine ⟨heq.toHomeomorph, ⟨?_, ?_⟩, ?_⟩
  · exact isUniformConjugacy_iff_comp_symm.mp
      (ghConjugacyEquiv_semiconj T hcompl hM hN ha ht0 ht1 hb (by norm_num) (by norm_num)
        hM_dec hN_dec hbM hbN p L
        (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.1) (fun j ↦ (hL j).2.2))
  · exact isBoundedMap_ghConjugacyEquiv_sub_id T hcompl hM hN ha ht0 ht1 hb
      (by norm_num) (by norm_num) hM_dec hN_dec hbM hbN p L
      (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.1) (fun j ↦ (hL j).2.2)
  · intro g ⟨hconj, hgb⟩
    exact hT.eq_ghConjugacyEquiv T hcompl hM hN hMspec hNspec ha ht0 ht1 hb
      (by norm_num) (by norm_num) hM_dec hN_dec hbM hbN hp L
      (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.1) (fun j ↦ (hL j).2.2) hconj hgb

/-- Unique-existence refinement of Theorem `Main2` Part `(B)` for `1 ≤ p` when `T` is hyperbolic
(`Manuscript.tex:315-325`). -/
theorem IsHyperbolic.theorem_main2_partB_unique {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {T : X ≃L[𝕜] X} (hT : IsHyperbolic T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℕ), 1 ≤ p → ∀ (L : Fin p → X → X),
      (∀ j : Fin p, IsBoundedMap (L j) ∧ supNorm (L j) < ε ∧
        Metric.IsLipschitz (L j) ∧ Metric.lipschitzSeminorm (L j) < ε) →
      ∃! h : X ≃ₜ X,
        compPerturbed T L = ⇑h ∘ ⇑(T ^ p) ∘ ⇑h.symm ∧
        IsBoundedMap (fun x : X ↦ h x - x) ∧
        supNorm (fun x : X ↦ h x - x) < δ := by
  obtain ⟨M, N, hcompl, hM, hN, a, t, b, ha, ht0, ht1, hb, hM_dec, hN_dec, hbM, hbN,
    hMspec, hNspec⟩ := exists_gh_stability_params hT.isGeneralizedHyperbolic
  have hnum : 0 < 1 - t := sub_pos.mpr ht1
  let C : ℝ := a * b * (1 + t) / (1 - t)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC_gt_one : 1 < C := by
    dsimp [C]
    rw [one_lt_div hnum]
    have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
    nlinarith
  let δ' : ℝ := min (1 / 2) (δ / (2 * C))
  have hδ'0 : 0 < δ' := lt_min (by norm_num) (by positivity)
  have hδ'1 : δ' < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨ghEpsilon T a t b δ', ghEpsilon_pos T ha ht0 ht1 hb hδ'0, fun p hp L hL ↦ ?_⟩
  let heq := ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ'0 hδ'1
    hM_dec hN_dec hbM hbN p L
    (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.2.1) (fun j ↦ (hL j).2.2.2)
  refine ⟨heq.toHomeomorph, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact isUniformConjugacy_iff_comp_symm.mp
      (ghConjugacyEquiv_semiconj T hcompl hM hN ha ht0 ht1 hb hδ'0 hδ'1
        hM_dec hN_dec hbM hbN p L
        (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.2.1) (fun j ↦ (hL j).2.2.2))
  · exact isBoundedMap_ghConjugacyEquiv_sub_id T hcompl hM hN ha ht0 ht1 hb hδ'0 hδ'1
      hM_dec hN_dec hbM hbN p L
      (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.2.1) (fun j ↦ (hL j).2.2.2)
  · have hsup := supNorm_ghConjugacyEquiv_sub_id_le T hcompl hM hN ha ht0 ht1 hb hδ'0 hδ'1
      hM_dec hN_dec hbM hbN p L
      (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.2.1) (fun j ↦ (hL j).2.2.2)
    have hif_le : (if hp0 : 0 < p then ⨆ j : Fin p, supNorm (L j) else 0) ≤
        ghEpsilon T a t b δ' := by
      split_ifs with hp0
      · have : Nonempty (Fin p) := ⟨⟨0, hp0⟩⟩
        exact ciSup_le fun j ↦ (hL j).2.1.le
      · exact (ghEpsilon_pos T ha ht0 ht1 hb hδ'0).le
    have hδ'_lt : δ' < δ :=
      (min_le_right _ _).trans_lt (div_lt_self hδ (by linarith [hC_gt_one]))
    calc
      supNorm (fun x : X ↦ heq.toHomeomorph x - x)
        ≤ C * (if hp0 : 0 < p then ⨆ j : Fin p, supNorm (L j) else 0) := hsup
      _ ≤ C * ghEpsilon T a t b δ' := mul_le_mul_of_nonneg_left hif_le hC.le
      _ ≤ δ' := ghContraction_mul_ghEpsilon_le T ha ht0 ht1 hb hδ'0.le
      _ < δ := hδ'_lt
  · intro g ⟨hconj, hgb, _⟩
    exact hT.eq_ghConjugacyEquiv T hcompl hM hN hMspec hNspec ha ht0 ht1 hb hδ'0 hδ'1
      hM_dec hN_dec hbM hbN hp L
      (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.2.1) (fun j ↦ (hL j).2.2.2) hconj hgb

end HyperbolicUniqueness

/-! ### Non-uniqueness for non-hyperbolic operators and equivalence -/

section NonHyperbolicNonUniqueness

/-- Translation-precomposed homeomorphism `h_v(x) = h(x + v)` with inverse `h_v⁻¹(x) = h⁻¹(x) - v`
(`Manuscript.tex:837-844`). -/
@[expose] def shiftConjugacyHomeomorph {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] (h : X ≃ₜ X) (v : X) : X ≃ₜ X :=
  (Homeomorph.addRight v).trans h

@[simp]
theorem shiftConjugacyHomeomorph_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] (h : X ≃ₜ X) (v x : X) :
    shiftConjugacyHomeomorph h v x = h (x + v) :=
  rfl

@[simp]
theorem shiftConjugacyHomeomorph_symm_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] (h : X ≃ₜ X) (v x : X) :
    (shiftConjugacyHomeomorph h v).symm x = h.symm x - v :=
  (sub_eq_add_neg _ _).symm

/-- Translation-precomposed uniform homeomorphism `h_v(x) = h(x + v)`
(`Manuscript.tex:910-923`). -/
@[expose] def shiftConjugacyUniformEquiv {X : Type*} [AddCommGroup X] [UniformSpace X]
    [IsUniformAddGroup X] (h : X ≃ᵤ X) (v : X) : X ≃ᵤ X where
  toFun := fun x ↦ h (x + v)
  invFun := fun x ↦ h.symm x - v
  left_inv := fun x ↦ by simp
  right_inv := fun x ↦ by simp
  uniformContinuous_toFun :=
    h.uniformContinuous.comp (uniformContinuous_id.add uniformContinuous_const)
  uniformContinuous_invFun := h.symm.uniformContinuous.sub uniformContinuous_const

@[simp]
theorem shiftConjugacyUniformEquiv_apply {X : Type*} [AddCommGroup X] [UniformSpace X]
    [IsUniformAddGroup X] (h : X ≃ᵤ X) (v x : X) :
    shiftConjugacyUniformEquiv h v x = h (x + v) :=
  rfl

@[simp]
theorem shiftConjugacyUniformEquiv_symm_apply {X : Type*} [AddCommGroup X] [UniformSpace X]
    [IsUniformAddGroup X] (h : X ≃ᵤ X) (v x : X) :
    (shiftConjugacyUniformEquiv h v).symm x = h.symm x - v :=
  rfl

/-- Non-uniqueness of conjugacies when `T` is generalized hyperbolic but not hyperbolic
(`Manuscript.tex:325, 832-855`): there exists a nonzero fixed point `z` of `T` such that for any
`p : ℕ`, any `L`, and any conjugating homeomorphism `h` with `h - I_X` bounded, the map
`c ↦ shiftConjugacyHomeomorph h (c • z)` is injective on `𝕜` and produces a family of conjugating
homeomorphisms with bounded displacement from the identity (and `supNorm < δ` for small `‖c‖`). -/
theorem not_unique_conjugacy_of_not_isHyperbolic {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {T : X ≃L[𝕜] X}
    (hgh : IsGeneralizedHyperbolic T) (hnot : ¬ IsHyperbolic T) :
    ∃ z : X, z ≠ 0 ∧ T z = z ∧
      ∀ (p : ℕ) (L : Fin p → X → X) (h : X ≃ₜ X),
        compPerturbed T L = ⇑h ∘ ⇑(T ^ p) ∘ ⇑h.symm →
        IsBoundedMap (fun x : X ↦ h x - x) →
        Function.Injective (fun c : 𝕜 ↦ shiftConjugacyHomeomorph h (c • z)) ∧
        (∀ c : 𝕜,
          compPerturbed T L =
            ⇑(shiftConjugacyHomeomorph h (c • z)) ∘ ⇑(T ^ p) ∘
              ⇑(shiftConjugacyHomeomorph h (c • z)).symm ∧
          IsBoundedMap (fun x : X ↦ shiftConjugacyHomeomorph h (c • z) x - x)) ∧
        (∀ {δ : ℝ}, supNorm (fun x : X ↦ h x - x) < δ →
          ∃ r : ℝ, 0 < r ∧ ∀ c : 𝕜, ‖c‖ < r →
            supNorm (fun x : X ↦ shiftConjugacyHomeomorph h (c • z) x - x) < δ) := by
  obtain ⟨z, hz, hTz⟩ := exists_ne_zero_fixedPoint_of_not_isHyperbolic hgh hnot
  have hTpz : ∀ p : ℕ, ((T ^ p : X ≃L[𝕜] X) z) = z := by
    intro p
    induction p with
    | zero => rw [pow_zero]; rfl
    | succ k ih => rw [pow_succ']; exact (congrArg T ih).trans hTz
  refine ⟨z, hz, hTz, fun p L h hconj hb ↦ ⟨?_, ?_, ?_⟩⟩
  · intro c₁ c₂ hceq
    have h0 := congrArg (fun e : X ≃ₜ X ↦ e 0) hceq
    simp only [shiftConjugacyHomeomorph_apply, zero_add] at h0
    have hsmul : c₁ • z = c₂ • z := h.injective h0
    have hsub : (c₁ - c₂) • z = 0 := by rw [sub_smul, hsmul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hz)
  · intro c
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Function.comp_apply, shiftConjugacyHomeomorph_apply,
        shiftConjugacyHomeomorph_symm_apply, map_sub, map_smul, hTpz p, sub_add_cancel]
      exact congrFun hconj x
    · obtain ⟨C, hC⟩ := isBoundedMap_iff.mp hb
      refine isBoundedMap_iff.mpr ⟨C + ‖c • z‖, fun x ↦ ?_⟩
      have hdecomp : shiftConjugacyHomeomorph h (c • z) x - x =
          (h (x + c • z) - (x + c • z)) + c • z := by
        simp only [shiftConjugacyHomeomorph_apply]; abel
      rw [hdecomp]
      exact (norm_add_le _ _).trans (add_le_add (hC (x + c • z)) le_rfl)
  · intro δ hδ
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let s : ℝ := supNorm (fun x : X ↦ h x - x)
    have hs_lt : s < δ := hδ
    refine ⟨(δ - s) / (2 * ‖z‖), by positivity, fun c hc ↦ ?_⟩
    have hbound : supNorm (fun x : X ↦ shiftConjugacyHomeomorph h (c • z) x - x) ≤
        s + ‖c‖ * ‖z‖ := by
      refine supNorm_le_of_forall fun x ↦ ?_
      have hdecomp : shiftConjugacyHomeomorph h (c • z) x - x =
          (h (x + c • z) - (x + c • z)) + c • z := by
        simp only [shiftConjugacyHomeomorph_apply]; abel
      rw [hdecomp]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_apply_le_supNorm hb (x + c • z)) (norm_smul c z).le)
    have hcz : ‖c‖ * ‖z‖ < (δ - s) / 2 := by
      have h1 := (mul_lt_mul_iff_left₀ hz_pos).mpr hc
      have h2 : ((δ - s) / (2 * ‖z‖)) * ‖z‖ = (δ - s) / 2 := by
        field_simp [hz_pos.ne']
      linarith
    linarith

/-- Uniform-homeomorphism (`UniformEquiv`) non-uniqueness when `¬ IsHyperbolic T`
(`Manuscript.tex:910-923`). -/
theorem not_unique_uniformConjugacy_of_not_isHyperbolic {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {T : X ≃L[𝕜] X}
    (hgh : IsGeneralizedHyperbolic T) (hnot : ¬ IsHyperbolic T) :
    ∃ z : X, z ≠ 0 ∧ T z = z ∧
      ∀ (p : ℕ) (L : Fin p → X → X) (h : X ≃ᵤ X),
        IsUniformConjugacy h (⇑(T ^ p)) (compPerturbed T L) →
        IsBoundedMap (fun x : X ↦ h x - x) →
        Function.Injective (fun c : 𝕜 ↦ shiftConjugacyUniformEquiv h (c • z)) ∧
        (∀ c : 𝕜,
          IsUniformConjugacy (shiftConjugacyUniformEquiv h (c • z))
            (⇑(T ^ p)) (compPerturbed T L) ∧
          IsBoundedMap (fun x : X ↦ shiftConjugacyUniformEquiv h (c • z) x - x)) := by
  obtain ⟨z, hz, hTz, hrest⟩ := not_unique_conjugacy_of_not_isHyperbolic hgh hnot
  refine ⟨z, hz, hTz, fun p L h hconj hb ↦ ?_⟩
  obtain ⟨hinj, hfam, _⟩ :=
    hrest p L h.toHomeomorph (isUniformConjugacy_iff_comp_symm.mp hconj) hb
  refine ⟨fun c₁ c₂ hceq ↦ hinj ?_, fun c ↦ ?_⟩
  · ext x
    exact congrArg (fun e : X ≃ᵤ X ↦ e x) hceq
  · obtain ⟨hc1, hc2⟩ := hfam c
    refine ⟨fun x ↦ ?_, hc2⟩
    have h1 := congrFun hc1 (shiftConjugacyUniformEquiv h (c • z) x)
    simp only [Function.comp_apply, shiftConjugacyUniformEquiv_apply,
      shiftConjugacyHomeomorph_apply, shiftConjugacyHomeomorph_symm_apply,
      UniformEquiv.toHomeomorph_apply, UniformEquiv.toHomeomorph_symm_apply,
      add_sub_cancel_right, h.symm_apply_apply] at h1
    exact h1.symm

/-- Biconditional uniqueness characterization in Theorem `Main2` (`Manuscript.tex:325`): for an
invertible generalized hyperbolic operator `T` on a Banach space `X`, the bounded-from-identity
conjugating homeomorphism in `(A)` (and `(B)`) is unique for all `1 ≤ p` if and only if
`IsHyperbolic T`. -/
theorem theorem_main2_uniqueness_iff_isHyperbolic {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {T : X ≃L[𝕜] X}
    (hgh : IsGeneralizedHyperbolic T) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℕ), 1 ≤ p → ∀ (L : Fin p → X → X),
      (∀ j : Fin p, IsBoundedMap (L j) ∧ Metric.IsLipschitz (L j) ∧
        Metric.lipschitzSeminorm (L j) < ε) →
      ∃! h : X ≃ₜ X,
        compPerturbed T L = ⇑h ∘ ⇑(T ^ p) ∘ ⇑h.symm ∧
        IsBoundedMap (fun x : X ↦ h x - x)) ↔
    IsHyperbolic T := by
  refine ⟨fun ⟨ε, hε, huniq⟩ ↦ ?_, fun hhyp ↦ hhyp.theorem_main2_partA_unique⟩
  by_contra hnot
  obtain ⟨z, _, _, hfam⟩ := not_unique_conjugacy_of_not_isHyperbolic hgh hnot
  obtain ⟨h, ⟨hconj, hb⟩, huniq1⟩ := huniq 1 le_rfl (fun _ _ ↦ 0) fun _ ↦
    ⟨isBoundedMap_zero, Metric.isLipschitz_const 0, by simp [hε]⟩
  obtain ⟨hinj, hshift, _⟩ := hfam 1 (fun _ _ ↦ 0) h hconj hb
  obtain ⟨hconj1, hb1⟩ := hshift (1 : 𝕜)
  have heq : shiftConjugacyHomeomorph h ((1 : 𝕜) • z) = h :=
    (huniq1 _ ⟨hconj1, hb1⟩).trans (huniq1 _ ⟨hconj, hb⟩).symm
  have h0 :
      shiftConjugacyHomeomorph h ((1 : 𝕜) • z) = shiftConjugacyHomeomorph h ((0 : 𝕜) • z) := by
    rw [heq, zero_smul]
    ext x
    simp
  exact one_ne_zero (hinj h0)

end NonHyperbolicNonUniqueness

/-! ### Lipschitz and uniform continuity of `ℒ ↦ h_ℒ` -/

section LipschitzDependence

/-- Quantitative Lipschitz estimate `‖h_ℒ - h_{ℒ'}‖_∞ ≤ (2 a b (1 + t) / ((1 - δ)(1 - t))) D(ℒ, ℒ')`
(`Manuscript.tex:857-908`). Note that the Lipschitz constant is independent
of `p`. -/
theorem supNorm_ghConjugacyEquiv_sub_le {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X)
    {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    {a t b δ : ℝ} (ha : 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1) (hb : 1 ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) (L L' : Fin p → X → X)
    (hLb : ∀ j, IsBoundedMap (L j)) (hLLip : ∀ j, Metric.IsLipschitz (L j))
    (hLLip_lt : ∀ j, Metric.lipschitzSeminorm (L j) < ghEpsilon T a t b δ)
    (hL'b : ∀ j, IsBoundedMap (L' j)) (hL'Lip : ∀ j, Metric.IsLipschitz (L' j))
    (hL'Lip_lt : ∀ j, Metric.lipschitzSeminorm (L' j) < ghEpsilon T a t b δ) :
    supNorm (fun x : X ↦
      ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
        hbM hbN p L hLb hLLip hLLip_lt x -
      ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
        hbM hbN p L' hL'b hL'Lip hL'Lip_lt x) ≤
      (2 * a * b * (1 + t) / ((1 - δ) * (1 - t))) *
        (if _ : 0 < p then ⨆ j : Fin p, supNorm (fun x : X ↦ L j x - L' j x) else 0) := by
  rcases p with _ | k
  · simp only [ghConjugacyEquiv_zero, UniformEquiv.refl_apply, sub_self, lt_self_iff_false,
      ↓reduceDIte, mul_zero]
    exact (supNorm_zero (X := X) (Y := X)).le
  · have hp : 0 < k + 1 := Nat.succ_pos k
    split_ifs
    have : NeZero (k + 1) := ⟨Nat.ne_of_gt hp⟩
    obtain ⟨R₁, L_zmod, U, hR₁, hL_eq, hLLip_zmod, hLLip_zmod_le, hU_fp, hU_apply⟩ :=
      ghConjugacyEquiv_fiber_fixedPoint T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1
        hM_decay hN_decay hbM hbN (k + 1) L hLb hLLip hLLip_lt
    obtain ⟨R₂, L'_zmod, U', hR₂, hL'_eq, _, _, hU'_fp, hU'_apply⟩ :=
      ghConjugacyEquiv_fiber_fixedPoint T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1
        hM_decay hN_decay hbM hbN (k + 1) L' hL'b hL'Lip hL'Lip_lt
    have hR_eq : R₁ = R₂ := by
      funext j
      ext x
      exact (hR₁ j x).trans (hR₂ j x).symm
    subst hR_eq
    let Ψ₁_inv : SpaceG X (k + 1) →L[𝕜] SpaceF 𝕜 X (ghSubspaceY T M N) (k + 1) :=
      cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
        hM_decay hN_decay hbM hbN (k + 1) R₁
    have hnum : 0 < 1 - t := sub_pos.mpr ht1
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    have heps : 0 < ghEpsilon T a t b δ := ghEpsilon_pos T ha ht0 ht1 hb hδ0
    have hΨ_norm : ‖Ψ₁_inv‖ ≤ a * b * (1 + t) / (1 - t) :=
      norm_cohomInvCLM_le T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
        hM_decay hN_decay hbM hbN (k + 1) R₁
    have hcontr : ‖Ψ₁_inv (nonlinearPhi1 L_zmod U') - Ψ₁_inv (nonlinearPhi1 L_zmod U)‖ ≤
        δ * ‖U' - U‖ := by
      rw [← map_sub]
      have h1 : ‖Ψ₁_inv (nonlinearPhi1 L_zmod U' - nonlinearPhi1 L_zmod U)‖ ≤
          ‖Ψ₁_inv‖ * ‖nonlinearPhi1 L_zmod U' - nonlinearPhi1 L_zmod U‖ :=
        Ψ₁_inv.le_opNorm _
      have h2 : ‖nonlinearPhi1 L_zmod U' - nonlinearPhi1 L_zmod U‖ ≤
          ghEpsilon T a t b δ * ‖U' - U‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        exact (lipschitzWith_nonlinearPhi1 (ghSubspaceY T M N) L_zmod heps.le
          hLLip_zmod hLLip_zmod_le).dist_le_mul U' U
      calc
        ‖Ψ₁_inv (nonlinearPhi1 L_zmod U' - nonlinearPhi1 L_zmod U)‖
          ≤ ‖Ψ₁_inv‖ * ‖nonlinearPhi1 L_zmod U' - nonlinearPhi1 L_zmod U‖ := h1
        _ ≤ (a * b * (1 + t) / (1 - t)) * (ghEpsilon T a t b δ * ‖U' - U‖) :=
            mul_le_mul hΨ_norm h2 (norm_nonneg _) (by positivity)
        _ = ((a * b * (1 + t) / (1 - t)) * ghEpsilon T a t b δ) * ‖U' - U‖ := by ring
        _ ≤ δ * ‖U' - U‖ :=
            mul_le_mul_of_nonneg_right
              (ghContraction_mul_ghEpsilon_le T ha ht0 ht1 hb hδ0.le) (norm_nonneg _)
    have hparam : ‖U' - U‖ ≤
        (2 / (1 - δ)) * ‖Ψ₁_inv (nonlinearPhi1 L'_zmod U') - Ψ₁_inv (nonlinearPhi1 L_zmod U')‖ := by
      have htri : ‖U' - U‖ ≤
          ‖Ψ₁_inv (nonlinearPhi1 L'_zmod U') - Ψ₁_inv (nonlinearPhi1 L_zmod U')‖ +
            δ * ‖U' - U‖ := by
        calc
          ‖U' - U‖ = ‖Ψ₁_inv (nonlinearPhi1 L'_zmod U') - Ψ₁_inv (nonlinearPhi1 L_zmod U)‖ := by
              conv_lhs => rw [hU'_fp, hU_fp]
              rfl
          _ ≤ ‖Ψ₁_inv (nonlinearPhi1 L'_zmod U') - Ψ₁_inv (nonlinearPhi1 L_zmod U')‖ +
                ‖Ψ₁_inv (nonlinearPhi1 L_zmod U') - Ψ₁_inv (nonlinearPhi1 L_zmod U)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖Ψ₁_inv (nonlinearPhi1 L'_zmod U') - Ψ₁_inv (nonlinearPhi1 L_zmod U')‖ +
                δ * ‖U' - U‖ := add_le_add le_rfl hcontr
      have h1 : (1 - δ) * ‖U' - U‖ ≤
          ‖Ψ₁_inv (nonlinearPhi1 L'_zmod U') - Ψ₁_inv (nonlinearPhi1 L_zmod U')‖ := by
        linarith
      have h2 : ‖U' - U‖ ≤
          (1 / (1 - δ)) *
            ‖Ψ₁_inv (nonlinearPhi1 L'_zmod U') - Ψ₁_inv (nonlinearPhi1 L_zmod U')‖ := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ h1δ, mul_comm]
        exact h1
      exact h2.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) h1δ.le) (norm_nonneg _))
    have hLdiff_norm : ‖L'_zmod - L_zmod‖ ≤
        ⨆ j : Fin (k + 1), supNorm (fun x : X ↦ L j x - L' j x) := by
      have hnonneg : 0 ≤ ⨆ j : Fin (k + 1), supNorm (fun x : X ↦ L j x - L' j x) := by
        have h0 : Fin (k + 1) := ⟨0, hp⟩
        exact (supNorm_nonneg (fun x : X ↦ L h0 x - L' h0 x)).trans
          (le_ciSup (f := fun i : Fin (k + 1) ↦ supNorm (fun x : X ↦ L i x - L' i x))
            (Finite.bddAbove_range _) h0)
      refine spaceG_norm_le_of_forall hnonneg fun j x ↦ ?_
      change ‖L'_zmod j x - L_zmod j x‖ ≤ _
      rw [hL'_eq j x, hL_eq j x, norm_sub_rev]
      let i : Fin (k + 1) := (⟨j.val, ZMod.val_lt j⟩ : Fin (k + 1)).rev
      have hbi : IsBoundedMap (fun y : X ↦ L i y - L' i y) := (hLb i).sub (hL'b i)
      exact (norm_apply_le_supNorm hbi x).trans
        (le_ciSup (f := fun m : Fin (k + 1) ↦ supNorm (fun y : X ↦ L m y - L' m y))
          (Finite.bddAbove_range _) i)
    have hf_diff : ‖Ψ₁_inv (nonlinearPhi1 L'_zmod U') - Ψ₁_inv (nonlinearPhi1 L_zmod U')‖ ≤
        (a * b * (1 + t) / (1 - t)) *
          (⨆ j : Fin (k + 1), supNorm (fun x : X ↦ L j x - L' j x)) := by
      rw [← map_sub]
      have hphi := norm_nonlinearPhi1_sub_le L'_zmod L_zmod U' U' heps.le
        (fun j ↦ by
          have hfn : (⇑(L'_zmod j)) = L' (⟨j.val, ZMod.val_lt j⟩ : Fin (k + 1)).rev :=
            funext (hL'_eq j)
          exact hfn ▸ hL'Lip _)
        (fun j ↦ by
          have hfn : (⇑(L'_zmod j)) = L' (⟨j.val, ZMod.val_lt j⟩ : Fin (k + 1)).rev :=
            funext (hL'_eq j)
          exact hfn ▸ (hL'Lip_lt _).le)
      rw [sub_self, norm_zero, mul_zero, zero_add] at hphi
      calc
        ‖Ψ₁_inv (nonlinearPhi1 L'_zmod U' - nonlinearPhi1 L_zmod U')‖
          ≤ ‖Ψ₁_inv‖ * ‖nonlinearPhi1 L'_zmod U' - nonlinearPhi1 L_zmod U'‖ := Ψ₁_inv.le_opNorm _
        _ ≤ (a * b * (1 + t) / (1 - t)) * ‖L'_zmod - L_zmod‖ :=
            mul_le_mul hΨ_norm hphi (norm_nonneg _) (by positivity)
        _ ≤ (a * b * (1 + t) / (1 - t)) *
              (⨆ j : Fin (k + 1), supNorm (fun x : X ↦ L j x - L' j x)) :=
            mul_le_mul_of_nonneg_left hLdiff_norm (by positivity)
    have hU_dist : ‖U - U'‖ ≤
        (2 * a * b * (1 + t) / ((1 - δ) * (1 - t))) *
          (⨆ j : Fin (k + 1), supNorm (fun x : X ↦ L j x - L' j x)) := by
      rw [norm_sub_rev]
      calc
        ‖U' - U‖ ≤ (2 / (1 - δ)) *
            ‖Ψ₁_inv (nonlinearPhi1 L'_zmod U') - Ψ₁_inv (nonlinearPhi1 L_zmod U')‖ := hparam
        _ ≤ (2 / (1 - δ)) *
              ((a * b * (1 + t) / (1 - t)) *
                (⨆ j : Fin (k + 1), supNorm (fun x : X ↦ L j x - L' j x))) :=
            mul_le_mul_of_nonneg_left hf_diff (by positivity)
        _ = (2 * a * b * (1 + t) / ((1 - δ) * (1 - t))) *
              (⨆ j : Fin (k + 1), supNorm (fun x : X ↦ L j x - L' j x)) := by
            field_simp [h1δ.ne', hnum.ne']
    refine supNorm_le_of_forall fun x ↦ ?_
    rw [hU_apply x, hU'_apply x]
    have hsub : (x + (U 0 x : X)) - (x + (U' 0 x : X)) = ((U - U') 0 x : X) := by
      change (x + (U 0 x : X)) - (x + (U' 0 x : X)) = (U 0 x : X) - (U' 0 x : X)
      abel
    rw [hsub]
    exact (norm_eval_le_norm_spaceF (U - U') 0 x).trans hU_dist

/-- Lipschitz and uniform continuity of the choice `ℒ ↦ h_ℒ` in Part `(A)` of Theorem `Main2`
(`Manuscript.tex:326-335, 894-908`), with Lipschitz constant independent of `p`. -/
theorem theorem_main2_lipschitz_choice_partA {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {T : X ≃L[𝕜] X} (hT : IsGeneralizedHyperbolic T) :
    ∃ (ε C_Lip : ℝ), 0 < ε ∧ 0 < C_Lip ∧
      ∃ h : ∀ (p : ℕ) (L : Fin p → X → X),
        (∀ j : Fin p, IsBoundedMap (L j) ∧ Metric.IsLipschitz (L j) ∧
          Metric.lipschitzSeminorm (L j) < ε) → X ≃ᵤ X,
        (∀ p L hL,
          IsUniformConjugacy (h p L hL) (⇑(T ^ p)) (compPerturbed T L) ∧
          IsBoundedMap (fun x : X ↦ h p L hL x - x)) ∧
        (∀ p L hL L' hL',
          supNorm (fun x : X ↦ h p L hL x - h p L' hL' x) ≤
            C_Lip * (if _ : 0 < p then ⨆ j : Fin p, supNorm (fun x : X ↦ L j x - L' j x) else 0)) ∧
        (∀ {γ : ℝ}, 0 < γ → ∃ η : ℝ, 0 < η ∧ ∀ p L hL L' hL',
          (∀ j : Fin p, supNorm (fun x : X ↦ L j x - L' j x) < η) →
          supNorm (fun x : X ↦ h p L hL x - h p L' hL' x) < γ) := by
  obtain ⟨M, N, hcompl, hM, hN, a, t, b, ha, ht0, ht1, hb, hM_dec, hN_dec, hbM, hbN, _, _⟩ :=
    exists_gh_stability_params hT
  have hnum : 0 < 1 - t := sub_pos.mpr ht1
  let δ : ℝ := 1 / 2
  have hδ0 : 0 < δ := by norm_num
  have hδ1 : δ < 1 := by norm_num
  let C_Lip : ℝ := 2 * a * b * (1 + t) / ((1 - δ) * (1 - t))
  have hCLip_pos : 0 < C_Lip := by
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    dsimp [C_Lip]; positivity
  let hSel : ∀ (p : ℕ) (L : Fin p → X → X),
      (∀ j : Fin p, IsBoundedMap (L j) ∧ Metric.IsLipschitz (L j) ∧
        Metric.lipschitzSeminorm (L j) < ghEpsilon T a t b δ) → X ≃ᵤ X :=
    fun p L hL ↦ ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_dec hN_dec
      hbM hbN p L (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.1) (fun j ↦ (hL j).2.2)
  refine ⟨ghEpsilon T a t b δ, C_Lip, ghEpsilon_pos T ha ht0 ht1 hb hδ0, hCLip_pos, hSel,
    ?_, ?_, ?_⟩
  · intro p L hL
    exact ⟨ghConjugacyEquiv_semiconj T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_dec hN_dec
        hbM hbN p L (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.1) (fun j ↦ (hL j).2.2),
      isBoundedMap_ghConjugacyEquiv_sub_id T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_dec hN_dec
        hbM hbN p L (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.1) (fun j ↦ (hL j).2.2)⟩
  · intro p L hL L' hL'
    exact supNorm_ghConjugacyEquiv_sub_le T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_dec hN_dec
      hbM hbN p L L' (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.1) (fun j ↦ (hL j).2.2)
      (fun j ↦ (hL' j).1) (fun j ↦ (hL' j).2.1) (fun j ↦ (hL' j).2.2)
  · intro γ hγ
    refine ⟨γ / (2 * C_Lip), by positivity, fun p L hL L' hL' hdist ↦ ?_⟩
    have hlip := supNorm_ghConjugacyEquiv_sub_le T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1
      hM_dec hN_dec hbM hbN p L L' (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.1) (fun j ↦ (hL j).2.2)
      (fun j ↦ (hL' j).1) (fun j ↦ (hL' j).2.1) (fun j ↦ (hL' j).2.2)
    have hif_le : (if hp : 0 < p then ⨆ j : Fin p, supNorm (fun x : X ↦ L j x - L' j x) else 0) ≤
        γ / (2 * C_Lip) := by
      split_ifs with hp
      · have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
        exact ciSup_le fun j ↦ (hdist j).le
      · positivity
    have hbound : C_Lip * (γ / (2 * C_Lip)) < γ := by
      have h1 : C_Lip * (γ / (2 * C_Lip)) = γ / 2 := by field_simp [hCLip_pos.ne']
      linarith
    exact hlip.trans_lt ((mul_le_mul_of_nonneg_left hif_le hCLip_pos.le).trans_lt hbound)

/-- Lipschitz and uniform continuity of the choice `ℒ ↦ h_ℒ` in Part `(B)` of Theorem `Main2`
(`Manuscript.tex:326-335, 894-908`), with Lipschitz constant independent of `p`. -/
theorem theorem_main2_lipschitz_choice_partB {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {T : X ≃L[𝕜] X} (hT : IsGeneralizedHyperbolic T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε C_Lip : ℝ), 0 < ε ∧ 0 < C_Lip ∧
      ∃ h : ∀ (p : ℕ) (L : Fin p → X → X),
        (∀ j : Fin p, IsBoundedMap (L j) ∧ supNorm (L j) < ε ∧
          Metric.IsLipschitz (L j) ∧ Metric.lipschitzSeminorm (L j) < ε) → X ≃ᵤ X,
        (∀ p L hL,
          IsUniformConjugacy (h p L hL) (⇑(T ^ p)) (compPerturbed T L) ∧
          IsBoundedMap (fun x : X ↦ h p L hL x - x) ∧
          supNorm (fun x : X ↦ h p L hL x - x) < δ) ∧
        (∀ p L hL L' hL',
          supNorm (fun x : X ↦ h p L hL x - h p L' hL' x) ≤
            C_Lip * (if _ : 0 < p then ⨆ j : Fin p, supNorm (fun x : X ↦ L j x - L' j x) else 0)) ∧
        (∀ {γ : ℝ}, 0 < γ → ∃ η : ℝ, 0 < η ∧ ∀ p L hL L' hL',
          (∀ j : Fin p, supNorm (fun x : X ↦ L j x - L' j x) < η) →
          supNorm (fun x : X ↦ h p L hL x - h p L' hL' x) < γ) := by
  obtain ⟨M, N, hcompl, hM, hN, a, t, b, ha, ht0, ht1, hb, hM_dec, hN_dec, hbM, hbN, _, _⟩ :=
    exists_gh_stability_params hT
  have hnum : 0 < 1 - t := sub_pos.mpr ht1
  let C : ℝ := a * b * (1 + t) / (1 - t)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC_gt_one : 1 < C := by
    dsimp [C]
    rw [one_lt_div hnum]
    have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
    nlinarith
  let δ' : ℝ := min (1 / 2) (δ / (2 * C))
  have hδ'0 : 0 < δ' := lt_min (by norm_num) (by positivity)
  have hδ'1 : δ' < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let C_Lip : ℝ := 2 * a * b * (1 + t) / ((1 - δ') * (1 - t))
  have hCLip_pos : 0 < C_Lip := by
    have h1δ : 0 < 1 - δ' := sub_pos.mpr hδ'1
    dsimp [C_Lip]; positivity
  let hSel : ∀ (p : ℕ) (L : Fin p → X → X),
      (∀ j : Fin p, IsBoundedMap (L j) ∧ supNorm (L j) < ghEpsilon T a t b δ' ∧
        Metric.IsLipschitz (L j) ∧ Metric.lipschitzSeminorm (L j) < ghEpsilon T a t b δ') →
      X ≃ᵤ X :=
    fun p L hL ↦ ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ'0 hδ'1 hM_dec hN_dec
      hbM hbN p L (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.2.1) (fun j ↦ (hL j).2.2.2)
  refine ⟨ghEpsilon T a t b δ', C_Lip, ghEpsilon_pos T ha ht0 ht1 hb hδ'0, hCLip_pos, hSel,
    ?_, ?_, ?_⟩
  · intro p L hL
    refine ⟨ghConjugacyEquiv_semiconj T hcompl hM hN ha ht0 ht1 hb hδ'0 hδ'1 hM_dec hN_dec
        hbM hbN p L (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.2.1) (fun j ↦ (hL j).2.2.2),
      isBoundedMap_ghConjugacyEquiv_sub_id T hcompl hM hN ha ht0 ht1 hb hδ'0 hδ'1 hM_dec hN_dec
        hbM hbN p L (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.2.1) (fun j ↦ (hL j).2.2.2),
      ?_⟩
    have hsup := supNorm_ghConjugacyEquiv_sub_id_le T hcompl hM hN ha ht0 ht1 hb hδ'0 hδ'1
      hM_dec hN_dec hbM hbN p L (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.2.1) (fun j ↦ (hL j).2.2.2)
    have hif_le : (if hp : 0 < p then ⨆ j : Fin p, supNorm (L j) else 0) ≤
        ghEpsilon T a t b δ' := by
      split_ifs with hp
      · have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
        exact ciSup_le fun j ↦ (hL j).2.1.le
      · exact (ghEpsilon_pos T ha ht0 ht1 hb hδ'0).le
    have hδ'_lt : δ' < δ :=
      (min_le_right _ _).trans_lt (div_lt_self hδ (by linarith [hC_gt_one]))
    calc
      supNorm (fun x : X ↦ hSel p L hL x - x)
        ≤ C * (if hp : 0 < p then ⨆ j : Fin p, supNorm (L j) else 0) := hsup
      _ ≤ C * ghEpsilon T a t b δ' := mul_le_mul_of_nonneg_left hif_le hC.le
      _ ≤ δ' := ghContraction_mul_ghEpsilon_le T ha ht0 ht1 hb hδ'0.le
      _ < δ := hδ'_lt
  · intro p L hL L' hL'
    exact supNorm_ghConjugacyEquiv_sub_le T hcompl hM hN ha ht0 ht1 hb hδ'0 hδ'1 hM_dec hN_dec
      hbM hbN p L L' (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.2.1) (fun j ↦ (hL j).2.2.2)
      (fun j ↦ (hL' j).1) (fun j ↦ (hL' j).2.2.1) (fun j ↦ (hL' j).2.2.2)
  · intro γ hγ
    refine ⟨γ / (2 * C_Lip), by positivity, fun p L hL L' hL' hdist ↦ ?_⟩
    have hlip := supNorm_ghConjugacyEquiv_sub_le T hcompl hM hN ha ht0 ht1 hb hδ'0 hδ'1
      hM_dec hN_dec hbM hbN p L L' (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.2.1)
      (fun j ↦ (hL j).2.2.2) (fun j ↦ (hL' j).1) (fun j ↦ (hL' j).2.2.1) (fun j ↦ (hL' j).2.2.2)
    have hif_le : (if hp : 0 < p then ⨆ j : Fin p, supNorm (fun x : X ↦ L j x - L' j x) else 0) ≤
        γ / (2 * C_Lip) := by
      split_ifs with hp
      · have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
        exact ciSup_le fun j ↦ (hdist j).le
      · positivity
    have hbound : C_Lip * (γ / (2 * C_Lip)) < γ := by
      have h1 : C_Lip * (γ / (2 * C_Lip)) = γ / 2 := by field_simp [hCLip_pos.ne']
      linarith
    exact hlip.trans_lt ((mul_le_mul_of_nonneg_left hif_le hCLip_pos.le).trans_lt hbound)

end LipschitzDependence

/-! ### Uniform-homeomorphism version of Theorem `Main2` and Theorem `Main` -/

section UniformMainTheorem

/-- Uniform-homeomorphism (`UniformEquiv`) version of Theorem `Main2` Part `(A)`
(`Manuscript.tex:910-923`). -/
theorem theorem_main2_uniform_partA {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {T : X ≃L[𝕜] X} (hT : IsGeneralizedHyperbolic T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℕ) (L : Fin p → X → X),
      (∀ j : Fin p, IsBoundedMap (L j) ∧ Metric.IsLipschitz (L j) ∧
        Metric.lipschitzSeminorm (L j) < ε) →
      ∃ h : X ≃ᵤ X,
        IsUniformConjugacy h (⇑(T ^ p)) (compPerturbed T L) ∧
        IsBoundedMap (fun x : X ↦ h x - x) := by
  obtain ⟨ε, _, hε, _, h, hA, _, _⟩ := theorem_main2_lipschitz_choice_partA hT
  exact ⟨ε, hε, fun p L hL ↦ ⟨h p L hL, hA p L hL⟩⟩

/-- Uniform-homeomorphism (`UniformEquiv`) version of Theorem `Main2` Part `(B)`
(`Manuscript.tex:910-923`). -/
theorem theorem_main2_uniform_partB {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {T : X ≃L[𝕜] X} (hT : IsGeneralizedHyperbolic T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℕ) (L : Fin p → X → X),
      (∀ j : Fin p, IsBoundedMap (L j) ∧ supNorm (L j) < ε ∧
        Metric.IsLipschitz (L j) ∧ Metric.lipschitzSeminorm (L j) < ε) →
      ∃ h : X ≃ᵤ X,
        IsUniformConjugacy h (⇑(T ^ p)) (compPerturbed T L) ∧
        IsBoundedMap (fun x : X ↦ h x - x) ∧
        supNorm (fun x : X ↦ h x - x) < δ := by
  obtain ⟨ε, _, hε, _, h, hB, _, _⟩ := theorem_main2_lipschitz_choice_partB hT hδ
  exact ⟨ε, hε, fun p L hL ↦ ⟨h p L hL, hB p L hL⟩⟩

/-- Uniform-homeomorphism (`UniformEquiv`) version of Theorem `Main`
(`Manuscript.tex:205-207, 910-923`): every invertible generalized hyperbolic operator on a Banach
space is uniformly time-dependent stable. -/
theorem theorem_uniform_main {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {T : X ≃L[𝕜] X} (hT : IsGeneralizedHyperbolic T) :
    IsUniformTimeDependentStable T := by
  obtain ⟨ε, hε, hpartA⟩ := theorem_main2_uniform_partA hT
  refine ⟨ε, hε, fun p _ L hL ↦ ?_⟩
  obtain ⟨h, hconj, _⟩ := hpartA p L fun j ↦ ⟨(hL j).1, (hL j).2.2.1, (hL j).2.2.2⟩
  refine ⟨h.symm, fun x ↦ h.injective ?_⟩
  rw [h.apply_symm_apply]
  have h1 := (hconj (h.symm x)).symm
  rwa [h.apply_symm_apply] at h1

end UniformMainTheorem

/-! ### Absolute structural stability (`Manuscript.tex:925-941`) -/

section AbsoluteStructuralStability

/-- An invertible operator `T : X ≃L[𝕜] X` on a Banach space `X` is *absolutely structurally stable*
(`Manuscript.tex:926-931`) if there exist `ε > 0` and `C > 0` such that every bounded Lipschitz
perturbation `L` with `supNorm L < ε` and `Metric.lipschitzSeminorm L < ε` has `T + L`
topologically conjugate to `T` via a homeomorphism `h` satisfying
`supNorm (fun x ↦ h x - x) ≤ C * supNorm L`. -/
@[expose] def IsAbsolutelyStructurallyStable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) : Prop :=
  ∃ (ε C : ℝ), 0 < ε ∧ 0 < C ∧ ∀ L : X → X,
    IsBoundedMap L → supNorm L < ε → Metric.IsLipschitz L → Metric.lipschitzSeminorm L < ε →
      ∃ h : X ≃ₜ X,
        (fun x : X ↦ T x + L x) = ⇑h ∘ ⇑T ∘ ⇑h.symm ∧
        IsBoundedMap (fun x : X ↦ h x - x) ∧
        supNorm (fun x : X ↦ h x - x) ≤ C * supNorm L

/-- Unfolding lemma for `IsAbsolutelyStructurallyStable`. -/
theorem isAbsolutelyStructurallyStable_def {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) :
    IsAbsolutelyStructurallyStable T =
      (∃ (ε C : ℝ), 0 < ε ∧ 0 < C ∧ ∀ L : X → X,
        IsBoundedMap L → supNorm L < ε → Metric.IsLipschitz L → Metric.lipschitzSeminorm L < ε →
          ∃ h : X ≃ₜ X,
            (fun x : X ↦ T x + L x) = ⇑h ∘ ⇑T ∘ ⇑h.symm ∧
            IsBoundedMap (fun x : X ↦ h x - x) ∧
            supNorm (fun x : X ↦ h x - x) ≤ C * supNorm L) :=
  rfl

/-- Characterization of `IsAbsolutelyStructurallyStable`. -/
@[simp, grind =]
theorem isAbsolutelyStructurallyStable_iff {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {T : X ≃L[𝕜] X} :
    IsAbsolutelyStructurallyStable T ↔
      ∃ (ε C : ℝ), 0 < ε ∧ 0 < C ∧ ∀ L : X → X,
        IsBoundedMap L → supNorm L < ε → Metric.IsLipschitz L → Metric.lipschitzSeminorm L < ε →
          ∃ h : X ≃ₜ X,
            (fun x : X ↦ T x + L x) = ⇑h ∘ ⇑T ∘ ⇑h.symm ∧
            IsBoundedMap (fun x : X ↦ h x - x) ∧
            supNorm (fun x : X ↦ h x - x) ≤ C * supNorm L :=
  Iff.rfl

/-- Quantitative multi-step bound
`‖h_ℒ - I_X‖_∞ ≤ (a * b * (1 + t) / (1 - t)) * max_{j < p} ‖(T + L_j) - T‖_∞`
(`Manuscript.tex:932-940`). -/
theorem supNorm_ghConjugacyEquiv_sub_id_le_perturbation {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X)
    {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    {a t b δ : ℝ} (ha : 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1) (hb : 1 ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) (L : Fin p → X → X)
    (hLb : ∀ j, IsBoundedMap (L j)) (hLLip : ∀ j, Metric.IsLipschitz (L j))
    (hLLip_lt : ∀ j, Metric.lipschitzSeminorm (L j) < ghEpsilon T a t b δ) :
    supNorm (fun x : X ↦
      ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
        hbM hbN p L hLb hLLip hLLip_lt x - x) ≤
      (a * b * (1 + t) / (1 - t)) *
        (if _ : 0 < p then ⨆ j : Fin p, supNorm (fun x : X ↦ (T x + L j x) - T x) else 0) := by
  have hcongr : ∀ j : Fin p, supNorm (fun x : X ↦ (T x + L j x) - T x) = supNorm (L j) :=
    fun j ↦ supNorm_congr fun x ↦ add_sub_cancel_left (T x) (L j x)
  simp_rw [hcongr]
  exact supNorm_ghConjugacyEquiv_sub_id_le T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
    hbM hbN p L hLb hLLip hLLip_lt

/-- Every invertible generalized hyperbolic operator on a Banach space is absolutely structurally
stable (`Manuscript.tex:925-941`). -/
theorem IsGeneralizedHyperbolic.isAbsolutelyStructurallyStable {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {T : X ≃L[𝕜] X}
    (hT : IsGeneralizedHyperbolic T) :
    IsAbsolutelyStructurallyStable T := by
  obtain ⟨M, N, hcompl, hM, hN, a, t, b, ha, ht0, ht1, hb, hM_dec, hN_dec, hbM, hbN, _, _⟩ :=
    exists_gh_stability_params hT
  have hnum : 0 < 1 - t := sub_pos.mpr ht1
  let C : ℝ := a * b * (1 + t) / (1 - t)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ghEpsilon T a t b (1 / 2), C, ghEpsilon_pos T ha ht0 ht1 hb (by norm_num), hC,
    fun L hLb _ hLLip hLLip_lt ↦ ?_⟩
  let L₁ : Fin 1 → X → X := fun _ ↦ L
  let heq := ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb (by norm_num) (by norm_num)
    hM_dec hN_dec hbM hbN 1 L₁ (fun _ ↦ hLb) (fun _ ↦ hLLip) (fun _ ↦ hLLip_lt)
  refine ⟨heq.toHomeomorph, ?_, ?_, ?_⟩
  · have hconj := isUniformConjugacy_iff_comp_symm.mp
      (ghConjugacyEquiv_semiconj T hcompl hM hN ha ht0 ht1 hb (by norm_num) (by norm_num)
        hM_dec hN_dec hbM hbN 1 L₁ (fun _ ↦ hLb) (fun _ ↦ hLLip) (fun _ ↦ hLLip_lt))
    have hcomp : compPerturbed T L₁ = fun x ↦ T x + L x := by
      ext x; simp [compPerturbed_succ, L₁]
    have hpow : (⇑(T ^ 1) : X → X) = ⇑T := by rw [pow_one]
    rwa [hcomp, hpow] at hconj
  · exact isBoundedMap_ghConjugacyEquiv_sub_id T hcompl hM hN ha ht0 ht1 hb
      (by norm_num) (by norm_num) hM_dec hN_dec hbM hbN 1 L₁
      (fun _ ↦ hLb) (fun _ ↦ hLLip) (fun _ ↦ hLLip_lt)
  · have hsup := supNorm_ghConjugacyEquiv_sub_id_le T hcompl hM hN ha ht0 ht1 hb
      (by norm_num) (by norm_num) hM_dec hN_dec hbM hbN 1 L₁
      (fun _ ↦ hLb) (fun _ ↦ hLLip) (fun _ ↦ hLLip_lt)
    have hif_eq : (if _ : 0 < (1 : ℕ) then ⨆ j : Fin 1, supNorm (L₁ j) else 0) = supNorm L := by
      split_ifs
      · dsimp [L₁]
        have : Nonempty (Fin 1) := ⟨0⟩
        exact ciSup_const
      · omega
    rwa [hif_eq] at hsup

end AbsoluteStructuralStability

end Papers.arxiv_2404_10410
