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

public import Papers.arxiv_2404_10410.Defs
public import Papers.arxiv_2404_10410.SpectralSplitting
public import Papers.arxiv_2404_10410.ConjugacySpaces

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Time-Dependent Stability of Generalized Hyperbolic Operators

This module formalizes the Banach fixed-point conjugacy construction and proves Theorem `Main2`
(Parts `(A)` and `(B)`) and Theorem `Main` from Sections 1 and 3 (`\label{Section3}`, lines
205–207 and 304–763) of Nilson C. Bernardes Jr., *"On the Stability of Generalized Hyperbolic
Operators"* (`arXiv:2404.10410`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_10410.exists_gh_stability_params`: extracts the invariant splitting
  `X = M ⊕ N`, simultaneous exponential decay constants `a ≥ 1`, `t ∈ (0, 1)`, and projection
  norm bound `b ≥ 1` (`Manuscript.tex:347-363`).
* `Papers.arxiv_2404_10410.ghEpsilon`: explicit perturbation threshold
  `ε = min ((1 - t) / (a * b * (1 + t))) (1 / max 1 ‖T⁻¹‖) * δ` (`Manuscript.tex:365-367`).
* `Papers.arxiv_2404_10410.ghConjugacyEquiv`: canonical conjugating uniform equivalence
  `h : X ≃ᵤ X` constructed via Banach's fixed-point theorem on `SpaceF` (`Manuscript.tex:603-762`),
  with `ghConjugacyEquiv_semiconj`, `isBoundedMap_ghConjugacyEquiv_sub_id`,
  `supNorm_ghConjugacyEquiv_sub_id_le`, and `ghConjugacyEquiv_fiber_fixedPoint`.
* `Papers.arxiv_2404_10410.theorem_main2_partA`,
  `Papers.arxiv_2404_10410.theorem_main2_partB`: Parts `(A)` and `(B)` of Theorem `Main2`
  (`Manuscript.tex:304-324`).
* `Papers.arxiv_2404_10410.theorem_main`: every invertible generalized hyperbolic operator on a
  Banach space is time-dependent stable (`Manuscript.tex:205-207`).

## Source correspondence

* `Manuscript.tex`:
  - Lines 205–207: `theorem_main` (Theorem `Main`).
  - Lines 304–324: `theorem_main2_partA`, `theorem_main2_partB` (Theorem `Main2` (A)–(B)).
  - Lines 347–367: `exists_gh_stability_params`, `ghEpsilon`.
  - Lines 603–762: `ghConjugacyEquiv`, `ghConjugacyEquiv_semiconj`,
    `isBoundedMap_ghConjugacyEquiv_sub_id`, `supNorm_ghConjugacyEquiv_sub_id_le`,
    `ghConjugacyEquiv_fiber_fixedPoint`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2404_10410

/-! ### Generalized hyperbolic decay and projection constants -/

section StabilityConstants

/-- Extract a generalized hyperbolic splitting `X = M ⊕ N` together with simultaneous exponential
decay constants `a ≥ 1`, `t ∈ (0, 1)` and projection bound `b ≥ 1` (`Manuscript.tex:347-363`). -/
theorem exists_gh_stability_params {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {T : X ≃L[𝕜] X} (hT : IsGeneralizedHyperbolic T) :
    ∃ (M N : Submodule 𝕜 X) (hcompl : Submodule.IsTopCompl M N)
      (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N) (a t b : ℝ),
      1 ≤ a ∧ 0 < t ∧ t < 1 ∧ 1 ≤ b ∧
      (∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖) ∧
      (∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖) ∧
      ‖M.projectionL N hcompl‖ ≤ b ∧
      ‖N.projectionL M hcompl.symm‖ ≤ b ∧
      complexSpectrum (restrictInvariant (T : X →L[𝕜] X) M hM) ⊆ Metric.ball (0 : ℂ) 1 ∧
      complexSpectrum (restrictInvariant (T.symm : X →L[𝕜] X) N hN) ⊆ Metric.ball (0 : ℂ) 1 := by
  obtain ⟨M, N, hcompl, hM, hN, hMspec, hNspec⟩ := isGeneralizedHyperbolic_iff.mp hT
  obtain ⟨a, t, ha, ht0, ht1, hM_dec, hN_dec⟩ :=
    exists_gh_decay_constants hcompl.isClosed hcompl.symm.isClosed hM hN hMspec hNspec
  let b : ℝ := max 1 (max ‖M.projectionL N hcompl‖ ‖N.projectionL M hcompl.symm‖)
  exact ⟨M, N, hcompl, hM, hN, a, t, b, ha, ht0, ht1, le_max_left 1 _,
    hM_dec, hN_dec,
    (le_max_left _ _).trans (le_max_right 1 _),
    (le_max_right _ _).trans (le_max_right 1 _),
    hMspec, hNspec⟩

/-- Explicit perturbation threshold
`ε = min ((1 - t) / (a * b * (1 + t))) (1 / max 1 ‖T⁻¹‖) * δ` (`Manuscript.tex:365-367`). -/
@[expose] def ghEpsilon {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X ≃L[𝕜] X) (a t b δ : ℝ) : ℝ :=
  min ((1 - t) / (a * b * (1 + t))) (1 / max 1 ‖(T.symm : X →L[𝕜] X)‖) * δ

/-- Unfolding lemma for `ghEpsilon`. -/
theorem ghEpsilon_def {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X ≃L[𝕜] X) (a t b δ : ℝ) :
    ghEpsilon T a t b δ =
      min ((1 - t) / (a * b * (1 + t))) (1 / max 1 ‖(T.symm : X →L[𝕜] X)‖) * δ :=
  rfl

/-- Positivity of `ghEpsilon T a t b δ` when `1 ≤ a`, `0 < t < 1`, `1 ≤ b`, and `0 < δ`. -/
theorem ghEpsilon_pos {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X ≃L[𝕜] X) {a t b δ : ℝ} (ha : 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1)
    (hb : 1 ≤ b) (hδ : 0 < δ) :
    0 < ghEpsilon T a t b δ := by
  have h1 : 0 < (1 - t) / (a * b * (1 + t)) := by
    have hnum : 0 < 1 - t := sub_pos.mpr ht1
    positivity
  have h2 : 0 < 1 / max 1 ‖(T.symm : X →L[𝕜] X)‖ := by positivity
  exact mul_pos (lt_min h1 h2) hδ

/-- Invertibility condition `ghEpsilon T a t b δ * ‖T⁻¹‖ < 1` for `0 < δ < 1`
(`Manuscript.tex:373`). -/
theorem ghEpsilon_mul_norm_symm_lt_one {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) {a t b δ : ℝ} (ha : 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1)
    (hb : 1 ≤ b) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ghEpsilon T a t b δ * ‖(T.symm : X →L[𝕜] X)‖ < 1 := by
  let m : ℝ := max 1 ‖(T.symm : X →L[𝕜] X)‖
  have hm_pos : 0 < m := by positivity
  have hinv_pos : 0 < 1 / m := by positivity
  have heps_lt : ghEpsilon T a t b δ < 1 / m := by
    calc
      ghEpsilon T a t b δ
        ≤ (1 / m) * δ := mul_le_mul_of_nonneg_right (min_le_right _ _) hδ0.le
      _ < (1 / m) * 1 := mul_lt_mul_of_pos_left hδ1 hinv_pos
      _ = 1 / m := mul_one _
  calc
    ghEpsilon T a t b δ * ‖(T.symm : X →L[𝕜] X)‖
      ≤ ghEpsilon T a t b δ * m :=
        mul_le_mul_of_nonneg_left (le_max_right 1 _)
          (ghEpsilon_pos T ha ht0 ht1 hb hδ0).le
    _ < (1 / m) * m := mul_lt_mul_of_pos_right heps_lt hm_pos
    _ = 1 := one_div_mul_cancel hm_pos.ne'

/-- Contraction factor bound `(a * b * (1 + t) / (1 - t)) * ghEpsilon T a t b δ ≤ δ`
(`Manuscript.tex:605`). -/
theorem ghContraction_mul_ghEpsilon_le {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) {a t b δ : ℝ} (ha : 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1)
    (hb : 1 ≤ b) (hδ : 0 ≤ δ) :
    (a * b * (1 + t) / (1 - t)) * ghEpsilon T a t b δ ≤ δ := by
  have hnum : 0 < 1 - t := sub_pos.mpr ht1
  have hC : 0 < a * b * (1 + t) / (1 - t) := by positivity
  have h1 : a * b * (1 + t) ≠ 0 := by positivity
  have h2 : 1 - t ≠ 0 := hnum.ne'
  calc
    (a * b * (1 + t) / (1 - t)) * ghEpsilon T a t b δ
      ≤ (a * b * (1 + t) / (1 - t)) * (((1 - t) / (a * b * (1 + t))) * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ) hC.le
    _ = δ := by
        field_simp [h1, h2]

end StabilityConstants

/-! ### Fixed-point conjugacy construction on periodic Banach spaces -/

section FixedPointConjugacy

private def linearFiberFamily {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X ≃L[𝕜] X) (p : ℕ) : ZMod p → (X ≃ᵤ X) :=
  fun _ ↦
    { toEquiv := T.toLinearEquiv.toEquiv
      uniformContinuous_toFun := (T : X →L[𝕜] X).uniformContinuous
      uniformContinuous_invFun := (T.symm : X →L[𝕜] X).uniformContinuous }

private lemma linearFiberFamily_apply {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) (p : ℕ) (j : ZMod p) (x : X) :
    linearFiberFamily T p j x = T x :=
  rfl

private def revTupleToSpaceG {X : Type*} [NormedAddCommGroup X] {p : ℕ} [NeZero p]
    (L : Fin p → X → X) (hLb : ∀ j, IsBoundedMap (L j))
    (hLLip : ∀ j, Metric.IsLipschitz (L j)) : SpaceG X p :=
  fun j ↦ BoundedContinuousFunction.mkOfBound
    ⟨L (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev, (hLLip _).continuous⟩
    (2 * max 0 (supNorm (L (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev)))
    (fun x₁ x₂ ↦ by
      let i : Fin p := (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev
      have h1 : ‖L i x₁‖ ≤ max 0 (supNorm (L i)) :=
        (norm_apply_le_supNorm (hLb i) x₁).trans (le_max_right _ _)
      have h2 : ‖L i x₂‖ ≤ max 0 (supNorm (L i)) :=
        (norm_apply_le_supNorm (hLb i) x₂).trans (le_max_right _ _)
      calc
        dist (L i x₁) (L i x₂) ≤ ‖L i x₁‖ + ‖L i x₂‖ := dist_le_norm_add_norm _ _
        _ ≤ max 0 (supNorm (L i)) + max 0 (supNorm (L i)) := add_le_add h1 h2
        _ = 2 * max 0 (supNorm (L i)) := by ring)

private lemma revTupleToSpaceG_apply {X : Type*} [NormedAddCommGroup X] {p : ℕ} [NeZero p]
    (L : Fin p → X → X) (hLb : ∀ j, IsBoundedMap (L j))
    (hLLip : ∀ j, Metric.IsLipschitz (L j)) (j : ZMod p) (x : X) :
    revTupleToSpaceG L hLb hLLip j x = L (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev x :=
  rfl

private lemma norm_revTupleToSpaceG_le {X : Type*} [NormedAddCommGroup X] {p : ℕ} [NeZero p]
    (L : Fin p → X → X) (hLb : ∀ j, IsBoundedMap (L j))
    (hLLip : ∀ j, Metric.IsLipschitz (L j)) :
    ‖revTupleToSpaceG L hLb hLLip‖ ≤ ⨆ i : Fin p, supNorm (L i) := by
  have hnonneg : 0 ≤ ⨆ i : Fin p, supNorm (L i) := by
    have h0 : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
    exact (supNorm_nonneg (L h0)).trans
      (le_ciSup (f := fun i : Fin p ↦ supNorm (L i)) (Finite.bddAbove_range _) h0)
  rw [pi_norm_le_iff_of_nonneg hnonneg]
  intro j
  rw [← BoundedContinuousFunction.supNorm_coe]
  let i : Fin p := (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev
  change supNorm (L i) ≤ _
  exact le_ciSup (f := fun k : Fin p ↦ supNorm (L k)) (Finite.bddAbove_range _) i

private lemma contractingWith_cohomInv_phi1 {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X)
    {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    {a t b δ : ℝ} (ha : 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1) (hb : 1 ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X)) (L_zmod : SpaceG X p)
    (hLLip : ∀ j : ZMod p, Metric.IsLipschitz (⇑(L_zmod j)))
    (hLLip_le : ∀ j : ZMod p, Metric.lipschitzSeminorm (⇑(L_zmod j)) ≤ ghEpsilon T a t b δ) :
    have hK_nn : 0 ≤ (a * b * (1 + t) / (1 - t)) * ghEpsilon T a t b δ :=
      mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr ht1.le))
        (ghEpsilon_pos T ha ht0 ht1 hb hδ0).le
    ContractingWith
      ⟨(a * b * (1 + t) / (1 - t)) * ghEpsilon T a t b δ, hK_nn⟩
      (fun F : SpaceF 𝕜 X (ghSubspaceY T M N) p ↦
        cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
          hM_decay hN_decay hbM hbN p R₀ (nonlinearPhi1 L_zmod F)) := by
  intro hK_nn
  let Ψ_inv : SpaceG X p →L[𝕜] SpaceF 𝕜 X (ghSubspaceY T M N) p :=
    cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
      hM_decay hN_decay hbM hbN p R₀
  have hnum : 0 < 1 - t := sub_pos.mpr ht1
  have heps : 0 < ghEpsilon T a t b δ := ghEpsilon_pos T ha ht0 ht1 hb hδ0
  refine ⟨lt_of_le_of_lt (b := δ) (ghContraction_mul_ghEpsilon_le T ha ht0 ht1 hb hδ0.le) hδ1, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun F₁ F₂ ↦ ?_
  change dist (Ψ_inv (nonlinearPhi1 L_zmod F₁)) (Ψ_inv (nonlinearPhi1 L_zmod F₂)) ≤ _
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  have h1 : ‖Ψ_inv (nonlinearPhi1 L_zmod F₁ - nonlinearPhi1 L_zmod F₂)‖ ≤
      ‖Ψ_inv‖ * ‖nonlinearPhi1 L_zmod F₁ - nonlinearPhi1 L_zmod F₂‖ :=
    Ψ_inv.le_opNorm _
  have h2 : ‖Ψ_inv‖ ≤ a * b * (1 + t) / (1 - t) :=
    norm_cohomInvCLM_le T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
      hM_decay hN_decay hbM hbN p R₀
  have h3 : ‖nonlinearPhi1 L_zmod F₁ - nonlinearPhi1 L_zmod F₂‖ ≤
      ghEpsilon T a t b δ * ‖F₁ - F₂‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact
      (lipschitzWith_nonlinearPhi1 (ghSubspaceY T M N) L_zmod heps.le hLLip hLLip_le).dist_le_mul
        F₁ F₂
  calc
    ‖Ψ_inv (nonlinearPhi1 L_zmod F₁ - nonlinearPhi1 L_zmod F₂)‖
      ≤ ‖Ψ_inv‖ * ‖nonlinearPhi1 L_zmod F₁ - nonlinearPhi1 L_zmod F₂‖ := h1
    _ ≤ (a * b * (1 + t) / (1 - t)) * (ghEpsilon T a t b δ * ‖F₁ - F₂‖) :=
        mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
    _ = ((a * b * (1 + t) / (1 - t)) * ghEpsilon T a t b δ) * ‖F₁ - F₂‖ := by ring

private lemma contractingWith_cohomInv_phi2 {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X)
    {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    {a t b δ : ℝ} (ha : 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1) (hb : 1 ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X)) (L_zmod : SpaceG X p)
    (hLLip : ∀ j : ZMod p, Metric.IsLipschitz (⇑(L_zmod j)))
    (hLLip_le : ∀ j : ZMod p, Metric.lipschitzSeminorm (⇑(L_zmod j)) ≤ ghEpsilon T a t b δ) :
    have hK_nn : 0 ≤ (a * b * (1 + t) / (1 - t)) * ghEpsilon T a t b δ :=
      mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr ht1.le))
        (ghEpsilon_pos T ha ht0 ht1 hb hδ0).le
    ContractingWith
      ⟨(a * b * (1 + t) / (1 - t)) * ghEpsilon T a t b δ, hK_nn⟩
      (fun F : SpaceF 𝕜 X (ghSubspaceY T M N) p ↦
        cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
          hM_decay hN_decay hbM hbN p R₀ (nonlinearPhi2 L_zmod F)) := by
  intro hK_nn
  let Ψ_inv : SpaceG X p →L[𝕜] SpaceF 𝕜 X (ghSubspaceY T M N) p :=
    cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
      hM_decay hN_decay hbM hbN p R₀
  have hnum : 0 < 1 - t := sub_pos.mpr ht1
  have heps : 0 < ghEpsilon T a t b δ := ghEpsilon_pos T ha ht0 ht1 hb hδ0
  refine ⟨lt_of_le_of_lt (b := δ) (ghContraction_mul_ghEpsilon_le T ha ht0 ht1 hb hδ0.le) hδ1, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun F₁ F₂ ↦ ?_
  change dist (Ψ_inv (nonlinearPhi2 L_zmod F₁)) (Ψ_inv (nonlinearPhi2 L_zmod F₂)) ≤ _
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  have h1 : ‖Ψ_inv (nonlinearPhi2 L_zmod F₁ - nonlinearPhi2 L_zmod F₂)‖ ≤
      ‖Ψ_inv‖ * ‖nonlinearPhi2 L_zmod F₁ - nonlinearPhi2 L_zmod F₂‖ :=
    Ψ_inv.le_opNorm _
  have h2 : ‖Ψ_inv‖ ≤ a * b * (1 + t) / (1 - t) :=
    norm_cohomInvCLM_le T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
      hM_decay hN_decay hbM hbN p R₀
  have h3 : ‖nonlinearPhi2 L_zmod F₁ - nonlinearPhi2 L_zmod F₂‖ ≤
      ghEpsilon T a t b δ * ‖F₁ - F₂‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact
      (lipschitzWith_nonlinearPhi2 (ghSubspaceY T M N) L_zmod heps.le hLLip hLLip_le).dist_le_mul
        F₁ F₂
  calc
    ‖Ψ_inv (nonlinearPhi2 L_zmod F₁ - nonlinearPhi2 L_zmod F₂)‖
      ≤ ‖Ψ_inv‖ * ‖nonlinearPhi2 L_zmod F₁ - nonlinearPhi2 L_zmod F₂‖ := h1
    _ ≤ (a * b * (1 + t) / (1 - t)) * (ghEpsilon T a t b δ * ‖F₁ - F₂‖) :=
        mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
    _ = ((a * b * (1 + t) / (1 - t)) * ghEpsilon T a t b δ) * ‖F₁ - F₂‖ := by ring

private lemma fixedPoint_mem_spaceFu {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Y : Submodule 𝕜 X} [CompleteSpace Y]
    {p : ℕ} [NeZero p] {K : ℝ≥0} {Φ : SpaceF 𝕜 X Y p → SpaceF 𝕜 X Y p}
    (hcontract : ContractingWith K Φ)
    (hinv : ∀ F ∈ spaceFu 𝕜 X Y p, Φ F ∈ spaceFu 𝕜 X Y p) :
    hcontract.fixedPoint Φ ∈ spaceFu 𝕜 X Y p := by
  have hiter : ∀ n : ℕ, (Φ ^[n]) (0 : SpaceF 𝕜 X Y p) ∈ spaceFu 𝕜 X Y p := by
    intro n
    induction n with
    | zero => exact (spaceFu 𝕜 X Y p).zero_mem
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hinv _ ih
  exact (spaceFu 𝕜 X Y p).isClosed.mem_of_tendsto
    (hcontract.tendsto_iterate_fixedPoint (0 : SpaceF 𝕜 X Y p))
    (Filter.Eventually.of_forall hiter)

private def bcfComp {X Z : Type*} [TopologicalSpace X] [SeminormedAddCommGroup Z]
    (f : X →ᵇ Z) {g : X → X} (hg : Continuous g) : X →ᵇ Z :=
  BoundedContinuousFunction.mkOfBound ⟨fun x ↦ f (g x), f.continuous.comp hg⟩
    (2 * ‖f‖) fun _ _ ↦
      (dist_le_norm_add_norm _ _).trans
        ((add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)).trans_eq (two_mul _).symm)

private lemma fiberIter_linear_nat_apply {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X ≃L[𝕜] X) (p : ℕ) [NeZero p] (k : ℕ) (x : X) :
    fiberIter (linearFiberFamily T p) (k : ℤ) 0 x = ((T ^ k : X ≃L[𝕜] X) x) := by
  induction k with
  | zero => simp; rfl
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, fiberIter_add_one, UniformEquiv.trans_apply, ih,
      linearFiberFamily_apply, pow_succ']
    rfl

private lemma fiberIter_perturbed_nat_apply {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X) {p : ℕ} [NeZero p]
    {L_zmod : SpaceG X p} (hLLip : ∀ j, Metric.IsLipschitz (⇑(L_zmod j)))
    (hLT : ∀ j, Metric.lipschitzSeminorm (⇑(L_zmod j)) * ‖(T.symm : X →L[𝕜] X)‖ < 1)
    (k : ℕ) (x : X) :
    fiberIter (fun j ↦ perturbedStepUniformEquiv T (hLLip j) (hLT j)) (k : ℤ) 0 x =
      compPerturbedRev T (fun i : Fin k ↦ ⇑(L_zmod (i.val : ZMod p))) x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, fiberIter_add_one, UniformEquiv.trans_apply, ih,
      perturbedStepUniformEquiv_apply, compPerturbedRev_succ]
    simp

private noncomputable def buildGHConjugacyTriple {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X)
    {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    {a t b δ : ℝ} (ha : 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1) (hb : 1 ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) [NeZero p] (L : Fin p → X → X)
    (hLb : ∀ j, IsBoundedMap (L j)) (hLLip : ∀ j, Metric.IsLipschitz (L j))
    (hLLip_lt : ∀ j, Metric.lipschitzSeminorm (L j) < ghEpsilon T a t b δ) :
    SpaceG X p × SpaceF 𝕜 X (ghSubspaceY T M N) p × SpaceF 𝕜 X (ghSubspaceY T M N) p :=
  have : CompleteSpace (ghSubspaceY T M N) :=
    (isClosed_ghSubspaceY hcompl hN).completeSpace_coe
  let L_zmod : SpaceG X p := revTupleToSpaceG L hLb hLLip
  let hLLip_zmod : ∀ j : ZMod p, Metric.IsLipschitz (⇑(L_zmod j)) := fun j ↦
    hLLip (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev
  let hLLip_zmod_le : ∀ j : ZMod p,
      Metric.lipschitzSeminorm (⇑(L_zmod j)) ≤ ghEpsilon T a t b δ := fun j ↦
    (hLLip_lt (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev).le
  let hLT_zmod : ∀ j : ZMod p,
      Metric.lipschitzSeminorm (⇑(L_zmod j)) * ‖(T.symm : X →L[𝕜] X)‖ < 1 := fun j ↦
    (mul_le_mul_of_nonneg_right (hLLip_zmod_le j) (norm_nonneg _)).trans_lt
      (ghEpsilon_mul_norm_symm_lt_one T ha ht0 ht1 hb hδ0 hδ1)
  let R_unpert := linearFiberFamily T p
  let R_pert : ZMod p → (X ≃ᵤ X) := fun j ↦
    perturbedStepUniformEquiv T (hLLip_zmod j) (hLT_zmod j)
  let Ψ₂_inv : SpaceG X p →L[𝕜] SpaceF 𝕜 X (ghSubspaceY T M N) p :=
    cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
      hM_decay hN_decay hbM hbN p R_pert
  let hc1 := contractingWith_cohomInv_phi1 T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1
    hM_decay hN_decay hbM hbN p R_unpert L_zmod hLLip_zmod hLLip_zmod_le
  (L_zmod, hc1.fixedPoint _, -Ψ₂_inv L_zmod)

private lemma buildGHConjugacyTriple_spec {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X)
    {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    {a t b δ : ℝ} (ha : 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1) (hb : 1 ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) [NeZero p] (L : Fin p → X → X)
    (hLb : ∀ j, IsBoundedMap (L j)) (hLLip : ∀ j, Metric.IsLipschitz (L j))
    (hLLip_lt : ∀ j, Metric.lipschitzSeminorm (L j) < ghEpsilon T a t b δ) :
    let d := buildGHConjugacyTriple T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
      hbM hbN p L hLb hLLip hLLip_lt
    (∀ (j : ZMod p) (x : X), d.1 j x = L (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev x) ∧
    d.2.1 = cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
      hM_decay hN_decay hbM hbN p (linearFiberFamily T p) (nonlinearPhi1 d.1 d.2.1) ∧
    d.2.1 ∈ spaceFu 𝕜 X (ghSubspaceY T M N) p ∧
    d.2.2 ∈ spaceFu 𝕜 X (ghSubspaceY T M N) p ∧
    (∀ (j : ZMod p) (x : X), (x + (d.2.1 j x : X)) + (d.2.2 j (x + (d.2.1 j x : X)) : X) = x) ∧
    (∀ (j : ZMod p) (x : X), (x + (d.2.2 j x : X)) + (d.2.1 j (x + (d.2.2 j x : X)) : X) = x) ∧
    (∀ (j : ZMod p) (x : X),
      T (x + (d.2.1 j x : X)) + d.1 j (x + (d.2.1 j x : X)) = T x + (d.2.1 (j + 1) (T x) : X)) := by
  have : CompleteSpace (ghSubspaceY T M N) :=
    (isClosed_ghSubspaceY hcompl hN).completeSpace_coe
  have hY_projN : ∀ w ∈ ghSubspaceY T M N, T (N.projectionL M hcompl.symm w) ∈ N :=
    fun w hw ↦ (mem_ghSubspaceY_iff_proj hcompl hN w).mp hw
  let L_zmod : SpaceG X p := revTupleToSpaceG L hLb hLLip
  have hLLip_zmod : ∀ j : ZMod p, Metric.IsLipschitz (⇑(L_zmod j)) := fun j ↦
    hLLip (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev
  have hLLip_zmod_le : ∀ j : ZMod p,
      Metric.lipschitzSeminorm (⇑(L_zmod j)) ≤ ghEpsilon T a t b δ := fun j ↦
    (hLLip_lt (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev).le
  have hLT_zmod : ∀ j : ZMod p,
      Metric.lipschitzSeminorm (⇑(L_zmod j)) * ‖(T.symm : X →L[𝕜] X)‖ < 1 := fun j ↦
    (mul_le_mul_of_nonneg_right (hLLip_zmod_le j) (norm_nonneg _)).trans_lt
      (ghEpsilon_mul_norm_symm_lt_one T ha ht0 ht1 hb hδ0 hδ1)
  have hL_mem_Gu : L_zmod ∈ spaceGu 𝕜 X p := (mem_spaceGu L_zmod).mpr fun j ↦
    (hLLip_zmod j).lipschitzWith_lipschitzSeminorm.uniformContinuous
  let R_unpert := linearFiberFamily T p
  let R_pert : ZMod p → (X ≃ᵤ X) := fun j ↦
    perturbedStepUniformEquiv T (hLLip_zmod j) (hLT_zmod j)
  let Ψ₁ := cohomDiffCLM T (ghSubspaceY T M N) p R_unpert
  let Ψ₁_inv : SpaceG X p →L[𝕜] SpaceF 𝕜 X (ghSubspaceY T M N) p :=
    cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
      hM_decay hN_decay hbM hbN p R_unpert
  let Ψ₂ := cohomDiffCLM T (ghSubspaceY T M N) p R_pert
  let Ψ₂_inv : SpaceG X p →L[𝕜] SpaceF 𝕜 X (ghSubspaceY T M N) p :=
    cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
      hM_decay hN_decay hbM hbN p R_pert
  have hc1 := contractingWith_cohomInv_phi1 T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1
    hM_decay hN_decay hbM hbN p R_unpert L_zmod hLLip_zmod hLLip_zmod_le
  have hc2 := contractingWith_cohomInv_phi2 T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1
    hM_decay hN_decay hbM hbN p R_pert L_zmod hLLip_zmod hLLip_zmod_le
  let U : SpaceF 𝕜 X (ghSubspaceY T M N) p := hc1.fixedPoint _
  let V : SpaceF 𝕜 X (ghSubspaceY T M N) p := -Ψ₂_inv L_zmod
  have hU_fix : Ψ₁_inv (nonlinearPhi1 L_zmod U) = U := hc1.fixedPoint_isFixedPt
  have hU_uc : U ∈ spaceFu 𝕜 X (ghSubspaceY T M N) p := fixedPoint_mem_spaceFu hc1 fun F hF ↦
    cohomInvCLM_mem_spaceFu T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
      hM_decay hN_decay hbM hbN p R_unpert (nonlinearPhi1_mem_spaceGu hL_mem_Gu hF)
  have hV_uc : V ∈ spaceFu 𝕜 X (ghSubspaceY T M N) p := (spaceFu 𝕜 X (ghSubspaceY T M N) p).neg_mem
    (cohomInvCLM_mem_spaceFu T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
      hM_decay hN_decay hbM hbN p R_pert hL_mem_Gu)
  have hΨ₁U : Ψ₁ U = nonlinearPhi1 L_zmod U := by
    have h := cohomDiffCLM_cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
      hM_decay hN_decay hbM hbN p R_unpert (nonlinearPhi1 L_zmod U)
    change Ψ₁ (Ψ₁_inv (nonlinearPhi1 L_zmod U)) = nonlinearPhi1 L_zmod U at h
    rwa [hU_fix] at h
  have hU_step : ∀ (j : ZMod p) (x : X),
      (U (j + 1) (T x) : X) = T (U j x) + L_zmod j (x + (U j x : X)) := fun j x ↦ by
    have h0 := congrArg (fun G : SpaceG X p ↦ G j x) hΨ₁U
    simp only [Ψ₁, cohomDiffCLM_apply, nonlinearPhi1_apply, sub_eq_iff_eq_add] at h0
    exact h0.trans (add_comm _ _)
  have hΨ₂V : Ψ₂ V = -L_zmod := by
    have h := cohomDiffCLM_cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
      hM_decay hN_decay hbM hbN p R_pert L_zmod
    change Ψ₂ (Ψ₂_inv L_zmod) = L_zmod at h
    dsimp [V]
    rw [map_neg, h]
  have hV_step : ∀ (j : ZMod p) (x : X),
      L_zmod j x + (V (j + 1) (T x + L_zmod j x) : X) = T (V j x) := fun j x ↦ by
    have h0 := congrArg (fun G : SpaceG X p ↦ G j x) hΨ₂V
    simp only [Ψ₂, R_pert, cohomDiffCLM_apply, perturbedStepUniformEquiv_apply,
      Pi.neg_apply, neg_apply] at h0
    calc
      L_zmod j x + (V (j + 1) (T x + L_zmod j x) : X)
        = (V (j + 1) (T x + L_zmod j x) : X) - T (V j x) + L_zmod j x + T (V j x) := by abel
      _ = -L_zmod j x + L_zmod j x + T (V j x) := by rw [h0]
      _ = T (V j x) := by abel
  let u_fib : ZMod p → X → X := fun j x ↦ x + (U j x : X)
  let v_fib : ZMod p → X → X := fun j x ↦ x + (V j x : X)
  have h_eq11 : ∀ (j : ZMod p) (x : X),
      T (u_fib j x) + L_zmod j (u_fib j x) = u_fib (j + 1) (T x) := fun j x ↦ by
    dsimp [u_fib]
    rw [map_add, add_assoc, ← hU_step j x]
  have h_eq12 : ∀ (j : ZMod p) (x : X),
      v_fib (j + 1) (T x + L_zmod j x) = T (v_fib j x) := fun j x ↦ by
    dsimp [v_fib]
    rw [add_assoc, hV_step j x, ← map_add]
  let W : SpaceF 𝕜 X (ghSubspaceY T M N) p := fun j ↦ U j + bcfComp (V j)
    (continuous_id.add (continuous_subtype_val.comp (U j).continuous))
  have hΨ₁W : Ψ₁ W = 0 := by
    ext j x
    simp only [Ψ₁, cohomDiffCLM_apply, Pi.zero_apply, FunLike.coe_zero]
    change (W (j + 1) (T x) : X) - T (W j x) = 0
    have hW1 : (W (j + 1) (T x) : X) = v_fib (j + 1) (u_fib (j + 1) (T x)) - T x := by
      change (U (j + 1) (T x) : X) + (V (j + 1) (u_fib (j + 1) (T x)) : X) =
        (u_fib (j + 1) (T x) + (V (j + 1) (u_fib (j + 1) (T x)) : X)) - T x
      dsimp [u_fib]; abel
    have hW0 : T (W j x) = T (v_fib j (u_fib j x)) - T x := by
      change T ((U j x : X) + (V j (u_fib j x) : X)) = T (v_fib j (u_fib j x)) - T x
      calc
        T ((U j x : X) + (V j (u_fib j x) : X))
          = T (U j x) + T (V j (u_fib j x)) := T.map_add _ _
        _ = (T x + T (U j x) + T (V j (u_fib j x))) - T x := by abel
        _ = (T (x + (U j x : X)) + T (V j (u_fib j x))) - T x := by rw [T.map_add]
        _ = T (v_fib j (u_fib j x)) - T x := by rw [← T.map_add]
    rw [hW1, hW0, ← h_eq11 j x, h_eq12 j (u_fib j x)]
    exact sub_self _
  have hW_zero : W = 0 := injective_cohomDiffCLM T hcompl hM hN le_sup_left hY_projN
    ha ht0 ht1 hM_decay hN_decay hbM hbN p R_unpert (hΨ₁W.trans (map_zero Ψ₁).symm)
  have h_left : ∀ (j : ZMod p) (x : X), v_fib j (u_fib j x) = x := fun j x ↦ by
    have h0 : (W j x : X) = 0 := congrArg (fun F : SpaceF 𝕜 X (ghSubspaceY T M N) p ↦ (F j x : X))
      hW_zero
    dsimp [W] at h0
    have h0' : (U j x : X) + (V j (u_fib j x) : X) = 0 := h0
    dsimp [v_fib, u_fib]
    calc
      x + (U j x : X) + (V j (x + (U j x : X)) : X)
        = x + ((U j x : X) + (V j (u_fib j x) : X)) := by dsimp [u_fib]; abel
      _ = x := by rw [h0', add_zero]
  let Z : SpaceF 𝕜 X (ghSubspaceY T M N) p := fun j ↦ V j + bcfComp (U j)
    (continuous_id.add (continuous_subtype_val.comp (V j).continuous))
  have hΨ₂Z : Ψ₂ Z = nonlinearPhi2 L_zmod Z := by
    ext j x
    simp only [Ψ₂, R_pert, cohomDiffCLM_apply, perturbedStepUniformEquiv_apply,
      nonlinearPhi2_apply]
    have hZ1 : (Z (j + 1) (T x + L_zmod j x) : X) =
        u_fib (j + 1) (v_fib (j + 1) (T x + L_zmod j x)) - (T x + L_zmod j x) := by
      change (V (j + 1) (T x + L_zmod j x) : X) +
        (U (j + 1) (v_fib (j + 1) (T x + L_zmod j x)) : X) =
        (v_fib (j + 1) (T x + L_zmod j x) +
          (U (j + 1) (v_fib (j + 1) (T x + L_zmod j x)) : X)) - (T x + L_zmod j x)
      dsimp [v_fib]; abel
    have hZ0 : T (Z j x) = T (v_fib j x) - T x + T (U j (v_fib j x)) := by
      change T ((V j x : X) + (U j (v_fib j x) : X)) =
        T (x + (V j x : X)) - T x + T (U j (v_fib j x))
      dsimp [v_fib]; rw [T.map_add, T.map_add]; abel
    rw [hZ1, h_eq12 j x, hZ0]
    have hstep := hU_step j (v_fib j x)
    have harg : v_fib j x + (U j (v_fib j x) : X) = x + (Z j x : X) := by
      change (x + (V j x : X)) + (U j (v_fib j x) : X) =
        x + ((V j x : X) + (U j (v_fib j x) : X))
      abel
    rw [harg] at hstep
    dsimp [u_fib]
    calc
      T (v_fib j x) + (U (j + 1) (T (v_fib j x)) : X) - (T x + L_zmod j x) -
          (T (v_fib j x) - T x + T (U j (v_fib j x)))
        = (U (j + 1) (T (v_fib j x)) : X) - T (U j (v_fib j x)) - L_zmod j x := by abel
      _ = L_zmod j (x + (Z j x : X)) - L_zmod j x := by rw [hstep]; abel
  have hZ_fix : Ψ₂_inv (nonlinearPhi2 L_zmod Z) = Z := by
    rw [← hΨ₂Z]
    exact cohomInvCLM_cohomDiffCLM T hcompl hM hN le_sup_left le_sup_right hY_projN ha ht0 ht1
      hM_decay hN_decay hbM hbN p R_pert Z
  have h0_fix : Ψ₂_inv (nonlinearPhi2 L_zmod (0 : SpaceF 𝕜 X (ghSubspaceY T M N) p)) = 0 := by
    rw [nonlinearPhi2_zero, map_zero]
  have hZ_zero : Z = 0 :=
    (hc2.fixedPoint_unique hZ_fix).trans (hc2.fixedPoint_unique h0_fix).symm
  have h_right : ∀ (j : ZMod p) (x : X), u_fib j (v_fib j x) = x := fun j x ↦ by
    have h0 : (Z j x : X) = 0 := congrArg (fun F : SpaceF 𝕜 X (ghSubspaceY T M N) p ↦ (F j x : X))
      hZ_zero
    dsimp [Z] at h0
    have h0' : (V j x : X) + (U j (v_fib j x) : X) = 0 := h0
    dsimp [u_fib, v_fib]
    calc
      x + (V j x : X) + (U j (x + (V j x : X)) : X)
        = x + ((V j x : X) + (U j (v_fib j x) : X)) := by dsimp [v_fib]; abel
      _ = x := by rw [h0', add_zero]
  exact ⟨fun _ _ ↦ rfl, hU_fix.symm, hU_uc, hV_uc, h_left, h_right, h_eq11⟩

private noncomputable def ghConjugacyEquivPos {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X)
    {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    {a t b δ : ℝ} (ha : 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1) (hb : 1 ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) [NeZero p] (L : Fin p → X → X)
    (hLb : ∀ j, IsBoundedMap (L j)) (hLLip : ∀ j, Metric.IsLipschitz (L j))
    (hLLip_lt : ∀ j, Metric.lipschitzSeminorm (L j) < ghEpsilon T a t b δ) :
    X ≃ᵤ X :=
  let d := buildGHConjugacyTriple T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
    hbM hbN p L hLb hLLip hLLip_lt
  have hspec := buildGHConjugacyTriple_spec T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay
    hN_decay hbM hbN p L hLb hLLip hLLip_lt
  { toFun := fun x ↦ x + (d.2.1 0 x : X)
    invFun := fun x ↦ x + (d.2.2 0 x : X)
    left_inv := hspec.2.2.2.2.1 0
    right_inv := hspec.2.2.2.2.2.1 0
    uniformContinuous_toFun :=
      uniformContinuous_id.add
        (uniformContinuous_subtype_val.comp ((mem_spaceFu d.2.1).mp hspec.2.2.1 0))
    uniformContinuous_invFun :=
      uniformContinuous_id.add
        (uniformContinuous_subtype_val.comp ((mem_spaceFu d.2.2).mp hspec.2.2.2.1 0)) }

/-- Canonical conjugating uniform equivalence `h : X ≃ᵤ X` for a generalized hyperbolic operator
`T` under a `p`-tuple of bounded Lipschitz perturbations `L` with Lipschitz constants `< ε`
(`Manuscript.tex:608-738`). Returns `UniformEquiv.refl X` when `p = 0`. -/
noncomputable def ghConjugacyEquiv {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X)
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
    X ≃ᵤ X :=
  if hp : 0 < p then
    have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    ghConjugacyEquivPos T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay hbM hbN p L
      hLb hLLip hLLip_lt
  else
    UniformEquiv.refl X

/-- At `p = 0`, `ghConjugacyEquiv` reduces to `UniformEquiv.refl X`. -/
@[simp]
theorem ghConjugacyEquiv_zero {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X)
    {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    {a t b δ : ℝ} (ha : 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1) (hb : 1 ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (L : Fin 0 → X → X)
    (hLb : ∀ j, IsBoundedMap (L j)) (hLLip : ∀ j, Metric.IsLipschitz (L j))
    (hLLip_lt : ∀ j, Metric.lipschitzSeminorm (L j) < ghEpsilon T a t b δ) :
    ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay hbM hbN 0 L
      hLb hLLip hLLip_lt = UniformEquiv.refl X := by
  dsimp only [ghConjugacyEquiv]
  exact dite_eq_right (Nat.not_lt_zero 0)

/-- Fixed-point characterization of `ghConjugacyEquiv` on fiber `0` when `[NeZero p]`
(`Manuscript.tex:607, 733`), exposing `U = Ψ₁⁻¹(Φ₁(U))` and `h x = x + U 0 x`. -/
theorem ghConjugacyEquiv_fiber_fixedPoint {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X)
    {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    {a t b δ : ℝ} (ha : 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1) (hb : 1 ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) [NeZero p] (L : Fin p → X → X)
    (hLb : ∀ j, IsBoundedMap (L j)) (hLLip : ∀ j, Metric.IsLipschitz (L j))
    (hLLip_lt : ∀ j, Metric.lipschitzSeminorm (L j) < ghEpsilon T a t b δ) :
    ∃ (R_unpert : ZMod p → (X ≃ᵤ X)) (L_zmod : SpaceG X p)
      (U : SpaceF 𝕜 X (ghSubspaceY T M N) p),
      (∀ (j : ZMod p) (x : X), R_unpert j x = T x) ∧
      (∀ (j : ZMod p) (x : X), L_zmod j x = L (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev x) ∧
      (∀ j : ZMod p, Metric.IsLipschitz (⇑(L_zmod j))) ∧
      (∀ j : ZMod p, Metric.lipschitzSeminorm (⇑(L_zmod j)) ≤ ghEpsilon T a t b δ) ∧
      U = cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1 hM_decay hN_decay
        hbM hbN p R_unpert (nonlinearPhi1 L_zmod U) ∧
      (∀ x : X, ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
        hbM hbN p L hLb hLLip hLLip_lt x = x + (U 0 x : X)) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let d := buildGHConjugacyTriple T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
    hbM hbN p L hLb hLLip hLLip_lt
  obtain ⟨hL_eq, hU_fp, _, _, _, _, _⟩ :=
    buildGHConjugacyTriple_spec T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
      hbM hbN p L hLb hLLip hLLip_lt
  have hL_fn : ∀ j : ZMod p, (⇑(d.1 j)) = L (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev :=
    fun j ↦ funext (hL_eq j)
  refine ⟨linearFiberFamily T p, d.1, d.2.1, fun _ _ ↦ rfl, hL_eq,
    fun j ↦ hL_fn j ▸ hLLip (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev,
    fun j ↦ hL_fn j ▸ (hLLip_lt (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev).le,
    hU_fp, fun x ↦ ?_⟩
  dsimp only [ghConjugacyEquiv]
  split_ifs
  rfl

/-- Semiconjugacy `Semiconj h (⇑(T ^ p)) (compPerturbed T L)`, equivalently
`compPerturbed T L = ⇑h ∘ ⇑(T ^ p) ∘ ⇑h.symm` (`Manuscript.tex:739-746`). -/
theorem ghConjugacyEquiv_semiconj {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X)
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
    Semiconj
      (ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay hbM hbN
        p L hLb hLLip hLLip_lt)
      (⇑(T ^ p)) (compPerturbed T L) := by
  by_cases hp : 0 < p
  · have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    let d := buildGHConjugacyTriple T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
      hbM hbN p L hLb hLLip hLLip_lt
    obtain ⟨hL_eq, _, _, _, _, _, h_semiconj_step⟩ :=
      buildGHConjugacyTriple_spec T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
        hbM hbN p L hLb hLLip hLLip_lt
    have hL_fn : ∀ j : ZMod p, (⇑(d.1 j)) = L (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev :=
      fun j ↦ funext (hL_eq j)
    have hLLip_zmod : ∀ j : ZMod p, Metric.IsLipschitz (⇑(d.1 j)) := fun j ↦
      hL_fn j ▸ hLLip (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev
    have hLT_zmod : ∀ j : ZMod p,
        Metric.lipschitzSeminorm (⇑(d.1 j)) * ‖(T.symm : X →L[𝕜] X)‖ < 1 := fun j ↦
      (mul_le_mul_of_nonneg_right
        (hL_fn j ▸ (hLLip_lt (⟨j.val, ZMod.val_lt j⟩ : Fin p).rev).le) (norm_nonneg _)).trans_lt
        (ghEpsilon_mul_norm_symm_lt_one T ha ht0 ht1 hb hδ0 hδ1)
    let R_pert : ZMod p → (X ≃ᵤ X) := fun j ↦
      perturbedStepUniformEquiv T (hLLip_zmod j) (hLT_zmod j)
    have hiter_intertwine : ∀ (k : ℕ) (x : X),
        fiberIter R_pert (k : ℤ) 0 (x + (d.2.1 0 x : X)) =
          fiberIter (linearFiberFamily T p) (k : ℤ) 0 x +
            (d.2.1 (k : ZMod p) (fiberIter (linearFiberFamily T p) (k : ℤ) 0 x) : X) := by
      intro k x
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_add, Nat.cast_one, fiberIter_add_one, UniformEquiv.trans_apply, ih]
        rw [fiberIter_add_one, UniformEquiv.trans_apply, linearFiberFamily_apply]
        dsimp [R_pert]
        rw [perturbedStepUniformEquiv_apply]
        let y := fiberIter (linearFiberFamily T p) (m : ℤ) 0 x
        have hstep := h_semiconj_step (m : ZMod p) y
        have hidx : ((m + 1 : ℕ) : ZMod p) = (m : ZMod p) + 1 := by push_cast; ring
        rw [hidx, zero_add, Int.cast_natCast]
        rw [map_add] at hstep ⊢
        exact hstep
    intro x
    have h1 := hiter_intertwine p x
    rw [ZMod.natCast_self, fiberIter_linear_nat_apply,
      fiberIter_perturbed_nat_apply T hLLip_zmod hLT_zmod] at h1
    have hrev_eq : (fun i : Fin p ↦ ⇑(d.1 (i.val : ZMod p))) = fun i : Fin p ↦ L i.rev := by
      ext i y
      rw [hL_eq]
      congr 2
      ext
      exact ZMod.val_natCast_of_lt i.isLt
    rw [hrev_eq, compPerturbedRev_eq_compPerturbed] at h1
    have hrev2 : (fun i : Fin p ↦ L i.rev.rev) = L := by
      ext i y; simp
    rw [hrev2] at h1
    change compPerturbed T L (x + (d.2.1 0 x : X)) =
      ((T ^ p : X ≃L[𝕜] X) x) + (d.2.1 0 ((T ^ p : X ≃L[𝕜] X) x) : X) at h1
    have hcoe : ∀ y : X,
        ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
          hbM hbN p L hLb hLLip hLLip_lt y = y + (d.2.1 0 y : X) := fun y ↦ by
      dsimp only [ghConjugacyEquiv]
      split_ifs
      rfl
    rw [hcoe (((T ^ p : X ≃L[𝕜] X) x)), hcoe x]
    exact h1.symm
  · have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
    subst hp0
    intro x
    dsimp only [ghConjugacyEquiv]
    split_ifs
    rw [pow_zero, compPerturbed_zero]
    rfl

/-- Boundedness of `x ↦ ghConjugacyEquiv ... x - x` (`Manuscript.tex:749`). -/
theorem isBoundedMap_ghConjugacyEquiv_sub_id {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X)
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
    IsBoundedMap (fun x : X ↦
      ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
        hbM hbN p L hLb hLLip hLLip_lt x - x) := by
  by_cases hp : 0 < p
  · have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    obtain ⟨_, _, U, _, _, _, _, _, hU_apply⟩ :=
      ghConjugacyEquiv_fiber_fixedPoint T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1
        hM_decay hN_decay hbM hbN p L hLb hLLip hLLip_lt
    have heq : (fun x : X ↦
        ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
          hbM hbN p L hLb hLLip hLLip_lt x - x) = fun x : X ↦ (U 0 x : X) := by
      ext x
      rw [hU_apply x, add_sub_cancel_left]
    rw [heq]
    exact isBoundedMap_iff.mpr ⟨‖U‖, fun x ↦ norm_eval_le_norm_spaceF U 0 x⟩
  · have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
    subst hp0
    have heq : (fun x : X ↦
        ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
          hbM hbN 0 L hLb hLLip hLLip_lt x - x) = 0 := by
      ext x
      simp [ghConjugacyEquiv]
    rw [heq]
    exact isBoundedMap_zero

/-- Uniform norm estimate
`‖h - I_X‖_∞ ≤ (a * b * (1 + t) / (1 - t)) * max_{0 ≤ j < p} ‖L_j‖_∞`
(`Manuscript.tex:749`, equation `(extra)`). -/
theorem supNorm_ghConjugacyEquiv_sub_id_le {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (T : X ≃L[𝕜] X)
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
      (a * b * (1 + t) / (1 - t)) * (if _ : 0 < p then ⨆ j : Fin p, supNorm (L j) else 0) := by
  by_cases hp : 0 < p
  · split_ifs
    have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    obtain ⟨R_unpert, L_zmod, U, _, hL_eq, _, _, hU_fp, hU_apply⟩ :=
      ghConjugacyEquiv_fiber_fixedPoint T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1
        hM_decay hN_decay hbM hbN p L hLb hLLip hLLip_lt
    have hL_zmod_eq : L_zmod = revTupleToSpaceG L hLb hLLip := by
      ext j x
      exact hL_eq j x
    have hU_norm : ‖U‖ ≤ (a * b * (1 + t) / (1 - t)) * (⨆ j : Fin p, supNorm (L j)) := by
      have hnum : 0 < 1 - t := sub_pos.mpr ht1
      calc
        ‖U‖ = ‖cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
              hM_decay hN_decay hbM hbN p R_unpert (nonlinearPhi1 L_zmod U)‖ :=
            congrArg norm hU_fp
        _ ≤ ‖cohomInvCLM T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
              hM_decay hN_decay hbM hbN p R_unpert‖ * ‖nonlinearPhi1 L_zmod U‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ (a * b * (1 + t) / (1 - t)) * ‖L_zmod‖ :=
              mul_le_mul
                (norm_cohomInvCLM_le T hcompl hM hN le_sup_left le_sup_right ha ht0 ht1
                  hM_decay hN_decay hbM hbN p R_unpert)
                (norm_nonlinearPhi1_le L_zmod U)
                (norm_nonneg _) (by positivity)
        _ ≤ (a * b * (1 + t) / (1 - t)) * (⨆ j : Fin p, supNorm (L j)) := by
              rw [hL_zmod_eq]
              exact mul_le_mul_of_nonneg_left (norm_revTupleToSpaceG_le L hLb hLLip)
                (by positivity)
    refine supNorm_le_of_forall fun x ↦ ?_
    rw [hU_apply x, add_sub_cancel_left]
    exact (norm_eval_le_norm_spaceF U 0 x).trans hU_norm
  · split_ifs
    rw [mul_zero]
    have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
    subst hp0
    have heq : (fun x : X ↦
        ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ0 hδ1 hM_decay hN_decay
          hbM hbN 0 L hLb hLLip hLLip_lt x - x) = 0 := by
      ext x
      simp [ghConjugacyEquiv]
    rw [heq, supNorm_zero]

end FixedPointConjugacy

/-! ### Main Theorems: Theorem `Main2` (Parts A and B) and Theorem `Main` -/

section MainTheorems

/-- Part `(A)` of Theorem `Main2` (`Manuscript.tex:307-314`): for every invertible generalized
hyperbolic operator `T` on a Banach space `X`, there exists `ε > 0` (independent of `p`) such
that for every `p ∈ ℕ` and every `p`-tuple `L_0, ..., L_{p-1}` of bounded Lipschitz maps with
`Metric.lipschitzSeminorm (L j) < ε`, `(T + L_0) ∘ ⋯ ∘ (T + L_{p-1})` is topologically
conjugate to `T ^ p` via a homeomorphism `h` with `h - I_X` bounded. -/
theorem theorem_main2_partA {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {T : X ≃L[𝕜] X} (hT : IsGeneralizedHyperbolic T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℕ) (L : Fin p → X → X),
      (∀ j : Fin p, IsBoundedMap (L j) ∧ Metric.IsLipschitz (L j) ∧
        Metric.lipschitzSeminorm (L j) < ε) →
      ∃ h : X ≃ₜ X,
        compPerturbed T L = ⇑h ∘ ⇑(T ^ p) ∘ ⇑h.symm ∧
        IsBoundedMap (fun x : X ↦ h x - x) := by
  obtain ⟨M, N, hcompl, hM, hN, a, t, b, ha, ht0, ht1, hb, hM_dec, hN_dec, hbM, hbN, _, _⟩ :=
    exists_gh_stability_params hT
  refine ⟨ghEpsilon T a t b (1 / 2), ghEpsilon_pos T ha ht0 ht1 hb (by norm_num),
    fun p L hL ↦ ?_⟩
  let heq := ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb (by norm_num) (by norm_num)
    hM_dec hN_dec hbM hbN p L
    (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.1) (fun j ↦ (hL j).2.2)
  refine ⟨heq.toHomeomorph, ?_, ?_⟩
  · exact isUniformConjugacy_iff_comp_symm.mp
      (ghConjugacyEquiv_semiconj T hcompl hM hN ha ht0 ht1 hb (by norm_num) (by norm_num)
        hM_dec hN_dec hbM hbN p L
        (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.1) (fun j ↦ (hL j).2.2))
  · exact isBoundedMap_ghConjugacyEquiv_sub_id T hcompl hM hN ha ht0 ht1 hb
      (by norm_num) (by norm_num) hM_dec hN_dec hbM hbN p L
      (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.1) (fun j ↦ (hL j).2.2)

/-- Part `(B)` of Theorem `Main2` (`Manuscript.tex:315-323`): given `δ > 0`, there exists `ε > 0`
(independent of `p`) such that whenever `supNorm (L j) < ε` and
`Metric.lipschitzSeminorm (L j) < ε` for all `j`, the conjugating homeomorphism `h` satisfies
`supNorm (fun x ↦ h x - x) < δ`. -/
theorem theorem_main2_partB {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {T : X ≃L[𝕜] X} (hT : IsGeneralizedHyperbolic T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℕ) (L : Fin p → X → X),
      (∀ j : Fin p, IsBoundedMap (L j) ∧ supNorm (L j) < ε ∧
        Metric.IsLipschitz (L j) ∧ Metric.lipschitzSeminorm (L j) < ε) →
      ∃ h : X ≃ₜ X,
        compPerturbed T L = ⇑h ∘ ⇑(T ^ p) ∘ ⇑h.symm ∧
        IsBoundedMap (fun x : X ↦ h x - x) ∧
        supNorm (fun x : X ↦ h x - x) < δ := by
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
  refine ⟨ghEpsilon T a t b δ', ghEpsilon_pos T ha ht0 ht1 hb hδ'0, fun p L hL ↦ ?_⟩
  let heq := ghConjugacyEquiv T hcompl hM hN ha ht0 ht1 hb hδ'0 hδ'1
    hM_dec hN_dec hbM hbN p L
    (fun j ↦ (hL j).1) (fun j ↦ (hL j).2.2.1) (fun j ↦ (hL j).2.2.2)
  refine ⟨heq.toHomeomorph, ?_, ?_, ?_⟩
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
    have hif_le : (if hp : 0 < p then ⨆ j : Fin p, supNorm (L j) else 0) ≤
        ghEpsilon T a t b δ' := by
      split_ifs with hp
      · have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
        exact ciSup_le fun j ↦ (hL j).2.1.le
      · exact (ghEpsilon_pos T ha ht0 ht1 hb hδ'0).le
    have hδ'_lt : δ' < δ :=
      (min_le_right _ _).trans_lt (div_lt_self hδ (by linarith))
    calc
      supNorm (fun x : X ↦ heq.toHomeomorph x - x)
        ≤ C * (if hp : 0 < p then ⨆ j : Fin p, supNorm (L j) else 0) := hsup
      _ ≤ C * ghEpsilon T a t b δ' := mul_le_mul_of_nonneg_left hif_le hC.le
      _ ≤ δ' := ghContraction_mul_ghEpsilon_le T ha ht0 ht1 hb hδ'0.le
      _ < δ := hδ'_lt

/-- Theorem `Main` (`Manuscript.tex:205-207`): every invertible generalized hyperbolic operator on a
Banach space is time-dependent stable. -/
theorem theorem_main {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {T : X ≃L[𝕜] X} (hT : IsGeneralizedHyperbolic T) :
    IsTimeDependentStable T := by
  obtain ⟨ε, hε, hpartA⟩ := theorem_main2_partA hT
  refine ⟨ε, hε, fun p _ L hL ↦ ?_⟩
  obtain ⟨h, hconj, _⟩ := hpartA p L fun j ↦ ⟨(hL j).1, (hL j).2.2.1, (hL j).2.2.2⟩
  refine ⟨h.symm, fun x ↦ h.injective ?_⟩
  rw [h.apply_symm_apply]
  exact congrFun hconj x

end MainTheorems

end Papers.arxiv_2404_10410
