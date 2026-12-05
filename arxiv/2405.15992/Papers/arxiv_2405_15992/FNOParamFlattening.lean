module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v1),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SoftplusNetwork.Covering
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2405_15992.FNOLayers

/-!
# Realified Hermitian FNO Parameter Flattening and Covering Helpers (`arXiv:2405.15992v1`)

This module embeds the Hermitian-symmetric complex FNO parameter space `FNOParams arch`
linearly and homeomorphically into `Fin (paramDim arch) → ℝ` and derives the covering and
compactness bounds for closed parameter balls (`paper.tex`, Appendix E.1–E.3, `lem:lip-covering`
and `eq:cube-covering`).

## Main declarations

* `Papers.«arxiv-2405.15992».fnoParamsFinEquiv`,
  `Papers.«arxiv-2405.15992».fnoParamsCLE`
* `Papers.«arxiv-2405.15992».norm_fnoParamsFinEquiv_le`,
  `Papers.«arxiv-2405.15992».norm_fnoParams_le_sqrt_two_fnoParamsFinEquiv`
* `Papers.«arxiv-2405.15992».isCompact_closedBall_fnoParams`
* `Papers.«arxiv-2405.15992».lem_lip_covering_external`,
  `Papers.«arxiv-2405.15992».lem_lip_covering`,
  `Papers.«arxiv-2405.15992».externalCoveringNumber_closedBall_fnoParams_le`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v1`):
  - Section 3.0.1 (lines 480–537): real parameter dimension of Hermitian-symmetric Fourier
    multipliers $\hat{P}_{-k} = \overline{\hat{P}_k}$ and biases
    $\hat{b}_{-k} = \overline{\hat{b}_k}$.
  - Appendix E.1–E.3 (lines 1716–1722, 2178–2193): `lem:lip-covering` (Lemma E.5) and
    `eq:cube-covering`.

## Formalization notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped ENNReal NNReal ContDiff Topology BigOperators

/-! ### 1. Realified Flattening of Hermitian Parameter Spaces to `Fin (paramDim arch) → ℝ` -/

section ParamFlattening

private def hermitianIdx (d κ : ℕ) : Type :=
  {k : FourierModeIdx d κ // k.val = 0} ⊕
    ({p : {k : FourierModeIdx d κ // k.val ≠ 0} //
        ∃ i : Fin d, 0 < p.1.val i ∧ ∀ j : Fin d, j < i → p.1.val j = 0} × Bool)

private instance instDecidablePredPosMode (d κ : ℕ) :
    DecidablePred (fun p : {k : FourierModeIdx d κ // k.val ≠ 0} ↦
      ∃ i : Fin d, 0 < p.1.val i ∧ ∀ j : Fin d, j < i → p.1.val j = 0) := by
  intro _; infer_instance

private instance instFintypeHermitianIdx (d κ : ℕ) : Fintype (hermitianIdx d κ) := by
  unfold hermitianIdx; infer_instance

private lemma exists_first_nonzero {d : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0) :
    ∃ i : Fin d, v i ≠ 0 ∧ ∀ j : Fin d, j < i → v j = 0 := by
  have hS : (Finset.univ.filter fun j : Fin d ↦ v j ≠ 0).Nonempty := by
    by_contra hemp
    apply hv; ext j
    by_contra hnz
    exact hemp ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩⟩
  refine ⟨(Finset.univ.filter fun j : Fin d ↦ v j ≠ 0).min' hS, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  · intro j hj
    by_contra hnz
    have hj_mem : j ∈ Finset.univ.filter fun k : Fin d ↦ v k ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩
    exact (Finset.min'_le _ j hj_mem).not_gt hj

private def isPosMode {d κ : ℕ} (k : FourierModeIdx d κ) : Prop :=
  ∃ i : Fin d, 0 < k.val i ∧ ∀ j : Fin d, j < i → k.val j = 0

private instance instDecidablePredIsPosMode (d κ : ℕ) :
    DecidablePred (isPosMode (d := d) (κ := κ)) := by
  intro _; unfold isPosMode; infer_instance

private lemma isPosMode_neg_iff {d κ : ℕ} {k : FourierModeIdx d κ} (hk : k.val ≠ 0) :
    isPosMode (-k) ↔ ¬ isPosMode k := by
  obtain ⟨i₀, hi₀_ne, hi₀_min⟩ := exists_first_nonzero hk
  have hk_neg : (-k).val ≠ 0 := by simp [hk]
  constructor
  · rintro ⟨i, hi_pos, hi_min⟩ ⟨j, hj_pos, hj_min⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := hj_min i hij
      rw [val_neg_fourierModeIdx, Pi.neg_apply] at hi_pos
      omega
    · rw [val_neg_fourierModeIdx, Pi.neg_apply] at hi_pos
      omega
    · have := hi_min j hji
      rw [val_neg_fourierModeIdx, Pi.neg_apply] at this
      omega
  · intro hnot
    by_cases hpos : 0 < k.val i₀
    · exact False.elim (hnot ⟨i₀, hpos, hi₀_min⟩)
    · refine ⟨i₀, ?_, fun j hj ↦ ?_⟩
      · rw [val_neg_fourierModeIdx, Pi.neg_apply]; omega
      · rw [val_neg_fourierModeIdx, Pi.neg_apply, hi₀_min j hj, neg_zero]

private def hermitianIdxToMode {d κ : ℕ} : hermitianIdx d κ → FourierModeIdx d κ
  | Sum.inl k => k.1
  | Sum.inr (p, false) => p.1.1
  | Sum.inr (p, true) => -p.1.1

private def modeToHermitianIdx {d κ : ℕ} (k : FourierModeIdx d κ) : hermitianIdx d κ :=
  if h0 : k.val = 0 then Sum.inl ⟨k, h0⟩
  else if hp : isPosMode k then Sum.inr (⟨⟨k, h0⟩, hp⟩, false)
  else Sum.inr (⟨⟨-k, by simpa using h0⟩, (isPosMode_neg_iff h0).mpr hp⟩, true)

private def modeToHermitianIdx_equiv {d κ : ℕ} :
    Equiv (FourierModeIdx d κ) (hermitianIdx d κ) where
  toFun := modeToHermitianIdx
  invFun := hermitianIdxToMode
  left_inv k := by
    dsimp [modeToHermitianIdx]
    by_cases h0 : k.val = 0
    · simp [h0, hermitianIdxToMode]
    · by_cases hp : isPosMode k
      · simp [h0, hp, hermitianIdxToMode]
      · simp [h0, hp, hermitianIdxToMode]
  right_inv x := by
    rcases x with ⟨k, hk⟩ | ⟨⟨⟨k, hk0⟩, hkp⟩, b⟩
    · simp only [hermitianIdxToMode, modeToHermitianIdx, hk, ↓reduceDIte]
      rfl
    · cases b
      · have hp : isPosMode k := hkp
        simp only [hermitianIdxToMode, modeToHermitianIdx, hk0, ↓reduceDIte, hp]
        rfl
      · have hneg0 : (-k).val ≠ 0 := by simpa using hk0
        have hnp : ¬ isPosMode (-k) := fun h ↦
          ((isPosMode_neg_iff hk0).mp h) hkp
        simp only [hermitianIdxToMode, modeToHermitianIdx, hneg0, ↓reduceDIte, hnp]
        congr 1; apply Prod.ext
        · apply Subtype.ext; apply Subtype.ext; simp
        · rfl

private lemma card_hermitianIdx (d κ : ℕ) :
    Fintype.card (hermitianIdx d κ) = Fintype.card (FourierModeIdx d κ) :=
  (Fintype.card_congr (@modeToHermitianIdx_equiv d κ)).symm

private def hermitianCoeffEquiv (d κ : ℕ) :
    {c : FourierModeIdx d κ → ℂ // ∀ k, c (-k) = star (c k)} ≃ (hermitianIdx d κ → ℝ) where
  toFun c := fun
    | Sum.inl k => (c.1 k.1).re
    | Sum.inr (p, false) => (c.1 p.1.1).re
    | Sum.inr (p, true) => (c.1 p.1.1).im
  invFun f :=
    ⟨fun k ↦
      if h0 : k.val = 0 then ((f (Sum.inl ⟨k, h0⟩) : ℝ) : ℂ)
      else if hp : isPosMode k then
        ⟨f (Sum.inr (⟨⟨k, h0⟩, hp⟩, false)), f (Sum.inr (⟨⟨k, h0⟩, hp⟩, true))⟩
      else
        ⟨f (Sum.inr (⟨⟨-k, by simpa using h0⟩, (isPosMode_neg_iff h0).mpr hp⟩, false)),
         -f (Sum.inr (⟨⟨-k, by simpa using h0⟩, (isPosMode_neg_iff h0).mpr hp⟩, true))⟩,
     fun k ↦ by
      by_cases h0 : k.val = 0
      · have hnegk : -k = k := (neg_eq_self_fourierModeIdx_iff k).mpr h0
        simp [h0, hnegk]
      · have hneg0 : (-k).val ≠ 0 := by simpa using h0
        by_cases hp : isPosMode k
        · have hnp : ¬ isPosMode (-k) := fun h ↦ ((isPosMode_neg_iff h0).mp h) hp
          simp only [h0, ↓reduceDIte, hp, hneg0, hnp]
          apply Complex.ext <;> simp
        · have hnp : isPosMode (-k) := (isPosMode_neg_iff h0).mpr hp
          simp only [h0, ↓reduceDIte, hp, hneg0, hnp]
          apply Complex.ext <;> simp⟩
  left_inv c := by
    ext1; funext k
    dsimp
    by_cases h0 : k.val = 0
    · have hconj : star (c.1 k) = c.1 k := by
        simpa [(neg_eq_self_fourierModeIdx_iff k).mpr h0] using (c.2 k).symm
      have him : (c.1 k).im = 0 := by
        have h := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at h
        linarith
      simp only [h0]
      exact Complex.ext rfl him.symm
    · by_cases hp : isPosMode k
      · simp [h0, hp]
      · have heq_neg : c.1 k = star (c.1 (-k)) := by
          have := c.2 (-k); rwa [neg_neg] at this
        simp only [h0, hp]
        rw [heq_neg]
        apply Complex.ext <;> simp
  right_inv f := by
    funext x
    dsimp
    rcases x with ⟨k, hk⟩ | ⟨⟨⟨k, hk0⟩, hkp⟩, b⟩
    · simp [hk]
    · have hp : isPosMode k := hkp
      cases b
      · simp [hk0, hp]
      · simp [hk0, hp]

private lemma abs_hermitianCoeffEquiv_le {d κ : ℕ}
    (c : {c : FourierModeIdx d κ → ℂ // ∀ k, c (-k) = star (c k)}) (x : hermitianIdx d κ) :
    |hermitianCoeffEquiv d κ c x| ≤ ‖c.1‖ := by
  rcases x with ⟨k, hk⟩ | ⟨⟨⟨k, hk0⟩, hkp⟩, b⟩
  · exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm c.1 k)
  · cases b
    · exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm c.1 k)
    · exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm c.1 k)

private lemma norm_hermitian_le_sqrt_two {d κ : ℕ}
    (c : {c : FourierModeIdx d κ → ℂ // ∀ k, c (-k) = star (c k)}) :
    ‖c.1‖ ≤ Real.sqrt 2 * ‖hermitianCoeffEquiv d κ c‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  have hsq : ‖c.1 k‖ ^ 2 ≤ (Real.sqrt 2 * ‖hermitianCoeffEquiv d κ c‖) ^ 2 := by
    have hr_sq : ‖c.1 k‖ ^ 2 = (c.1 k).re ^ 2 + (c.1 k).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    by_cases h0 : k.val = 0
    · have hconj : star (c.1 k) = c.1 k := by
        simpa [(neg_eq_self_fourierModeIdx_iff k).mpr h0] using (c.2 k).symm
      have him : (c.1 k).im = 0 := by
        have h := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at h
        linarith
      have hre_le : |(c.1 k).re| ≤ ‖hermitianCoeffEquiv d κ c‖ :=
        (norm_le_pi_norm (hermitianCoeffEquiv d κ c) (Sum.inl ⟨k, h0⟩))
      rw [hr_sq, him, zero_pow two_ne_zero, add_zero, ← sq_abs]
      have h1 : |(c.1 k).re| ^ 2 ≤ ‖hermitianCoeffEquiv d κ c‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hre_le 2
      have h2 : ‖hermitianCoeffEquiv d κ c‖ ^ 2 ≤ 2 * ‖hermitianCoeffEquiv d κ c‖ ^ 2 := by
        nlinarith [sq_nonneg ‖hermitianCoeffEquiv d κ c‖]
      calc |(c.1 k).re| ^ 2 ≤ 2 * ‖hermitianCoeffEquiv d κ c‖ ^ 2 := h1.trans h2
        _ = (Real.sqrt 2 * ‖hermitianCoeffEquiv d κ c‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
    · have hpair_le : |(c.1 k).re| ≤ ‖hermitianCoeffEquiv d κ c‖ ∧
          |(c.1 k).im| ≤ ‖hermitianCoeffEquiv d κ c‖ := by
        by_cases hp : isPosMode k
        · exact ⟨norm_le_pi_norm (hermitianCoeffEquiv d κ c) (Sum.inr (⟨⟨k, h0⟩, hp⟩, false)),
            norm_le_pi_norm (hermitianCoeffEquiv d κ c) (Sum.inr (⟨⟨k, h0⟩, hp⟩, true))⟩
        · have hcneg : c.1 k = star (c.1 (-k)) := by
            have := c.2 (-k); rwa [neg_neg] at this
          have hneg0 : (-k).val ≠ 0 := by simpa using h0
          have hnp : isPosMode (-k) := (isPosMode_neg_iff h0).mpr hp
          rw [hcneg]
          refine ⟨?_, ?_⟩
          · have hre := norm_le_pi_norm (hermitianCoeffEquiv d κ c)
              (Sum.inr (⟨⟨-k, hneg0⟩, hnp⟩, false))
            simpa [hermitianCoeffEquiv, Complex.star_def, Complex.conj_re] using hre
          · have him := norm_le_pi_norm (hermitianCoeffEquiv d κ c)
              (Sum.inr (⟨⟨-k, hneg0⟩, hnp⟩, true))
            simpa [hermitianCoeffEquiv, Complex.star_def, Complex.conj_im, abs_neg] using him
      rw [hr_sq, ← sq_abs (c.1 k).re, ← sq_abs (c.1 k).im]
      have hre2 : |(c.1 k).re| ^ 2 ≤ ‖hermitianCoeffEquiv d κ c‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hpair_le.1 2
      have him2 : |(c.1 k).im| ^ 2 ≤ ‖hermitianCoeffEquiv d κ c‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hpair_le.2 2
      calc |(c.1 k).re| ^ 2 + |(c.1 k).im| ^ 2
          ≤ ‖hermitianCoeffEquiv d κ c‖ ^ 2 + ‖hermitianCoeffEquiv d κ c‖ ^ 2 :=
            add_le_add hre2 him2
        _ = (Real.sqrt 2 * ‖hermitianCoeffEquiv d κ c‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2

private def layerIdx (d dc κ : ℕ) : Type :=
  (Fin dc × Fin dc) ⊕ (hermitianIdx d κ × Fin dc × Fin dc) ⊕ (hermitianIdx d κ × Fin dc)

private instance instFintypeLayerIdx (d dc κ : ℕ) : Fintype (layerIdx d dc κ) := by
  unfold layerIdx; infer_instance

private lemma card_layerIdx (d dc κ : ℕ) :
    Fintype.card (layerIdx d dc κ) = layerParamDim d dc κ := by
  rw [layerParamDim_def]
  have hcard : Fintype.card (hermitianIdx d κ) = (2 * κ - 1) ^ d := by
    rw [card_hermitianIdx, card_fourierModeIdx]
  let e : layerIdx d dc κ ≃
      (Fin dc × Fin dc) ⊕ (hermitianIdx d κ × Fin dc × Fin dc) ⊕ (hermitianIdx d κ × Fin dc) :=
    Equiv.refl _
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hcard]
  rw [card_fourierModeIdx]; ring

private def paramsIdx (arch : FNOArch) : Type :=
  (Fin arch.dc × Fin arch.din) ⊕ (Fin arch.L × layerIdx arch.d arch.dc arch.κ) ⊕
    (Fin arch.dout × Fin arch.dc)

private instance instFintypeParamsIdx (arch : FNOArch) : Fintype (paramsIdx arch) := by
  unfold paramsIdx; infer_instance

private lemma card_paramsIdx (arch : FNOArch) :
    Fintype.card (paramsIdx arch) = paramDim arch := by
  rw [paramDim_def]
  let e : paramsIdx arch ≃
      (Fin arch.dc × Fin arch.din) ⊕ (Fin arch.L × layerIdx arch.d arch.dc arch.κ) ⊕
        (Fin arch.dout × Fin arch.dc) :=
    Equiv.refl _
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fin, card_layerIdx, add_assoc]

private def PhatSlice {d dc κ : ℕ} (θ : FNOLayerParams d dc κ) (i j : Fin dc) :
    {c : FourierModeIdx d κ → ℂ // ∀ k, c (-k) = star (c k)} :=
  ⟨fun k ↦ θ.Phat k i j, fun k ↦ θ.Phat_neg k i j⟩

private def bhatSlice {d dc κ : ℕ} (θ : FNOLayerParams d dc κ) (i : Fin dc) :
    {c : FourierModeIdx d κ → ℂ // ∀ k, c (-k) = star (c k)} :=
  ⟨fun k ↦ θ.bhat k i, fun k ↦ θ.bhat_neg k i⟩

private def layerIdxLinearEquiv (d dc κ : ℕ) :
    FNOLayerParams d dc κ ≃ₗ[ℝ] (layerIdx d dc κ → ℝ) where
  toFun θ := Sum.elim (fun ij ↦ θ.W ij.1 ij.2)
    (Sum.elim (fun kij ↦ hermitianCoeffEquiv d κ (PhatSlice θ kij.2.1 kij.2.2) kij.1)
      (fun ki ↦ hermitianCoeffEquiv d κ (bhatSlice θ ki.2) ki.1))
  invFun f :=
    { W := fun i j ↦ f (Sum.inl (i, j))
      Phat := fun k i j ↦
        ((hermitianCoeffEquiv d κ).symm (fun x ↦ f (Sum.inr (Sum.inl (x, i, j))))).1 k
      bhat := fun k i ↦
        ((hermitianCoeffEquiv d κ).symm (fun x ↦ f (Sum.inr (Sum.inr (x, i))))).1 k
      Phat_neg := fun k i j ↦
        ((hermitianCoeffEquiv d κ).symm (fun x ↦ f (Sum.inr (Sum.inl (x, i, j))))).2 k
      bhat_neg := fun k i ↦
        ((hermitianCoeffEquiv d κ).symm (fun x ↦ f (Sum.inr (Sum.inr (x, i))))).2 k }
  map_add' θ₁ θ₂ := by
    ext x
    rcases x with ⟨i, j⟩ | ⟨x, i, j⟩ | ⟨x, i⟩
    · rfl
    · rcases x with ⟨k, hk⟩ | ⟨p, b⟩
      · rfl
      · cases b <;> rfl
    · rcases x with ⟨k, hk⟩ | ⟨p, b⟩
      · rfl
      · cases b <;> rfl
  map_smul' c θ := by
    ext x
    rcases x with ⟨i, j⟩ | ⟨x, i, j⟩ | ⟨x, i⟩
    · rfl
    · rcases x with ⟨k, hk⟩ | ⟨p, b⟩
      · change ((c : ℂ) * θ.Phat k i j).re = c * (θ.Phat k i j).re; simp
      · cases b
        · change ((c : ℂ) * θ.Phat p.1.1 i j).re = c * (θ.Phat p.1.1 i j).re; simp
        · change ((c : ℂ) * θ.Phat p.1.1 i j).im = c * (θ.Phat p.1.1 i j).im; simp
    · rcases x with ⟨k, hk⟩ | ⟨p, b⟩
      · change ((c : ℂ) * θ.bhat k i).re = c * (θ.bhat k i).re; simp
      · cases b
        · change ((c : ℂ) * θ.bhat p.1.1 i).re = c * (θ.bhat p.1.1 i).re; simp
        · change ((c : ℂ) * θ.bhat p.1.1 i).im = c * (θ.bhat p.1.1 i).im; simp
  left_inv θ := by
    ext
    · rfl
    · rename_i k i j
      exact congrArg (fun s : {c : FourierModeIdx d κ → ℂ // ∀ m, c (-m) = star (c m)} ↦ s.1 k)
        ((hermitianCoeffEquiv d κ).left_inv (PhatSlice θ i j))
    · rename_i k i
      exact congrArg (fun s : {c : FourierModeIdx d κ → ℂ // ∀ m, c (-m) = star (c m)} ↦ s.1 k)
        ((hermitianCoeffEquiv d κ).left_inv (bhatSlice θ i))
  right_inv f := by
    ext x
    rcases x with ⟨i, j⟩ | ⟨x, i, j⟩ | ⟨x, i⟩
    · rfl
    · exact congrFun ((hermitianCoeffEquiv d κ).right_inv
        (fun y ↦ f (Sum.inr (Sum.inl (y, i, j))))) x
    · exact congrFun ((hermitianCoeffEquiv d κ).right_inv
        (fun y ↦ f (Sum.inr (Sum.inr (y, i))))) x

private lemma norm_layerIdxLinearEquiv_le {d dc κ : ℕ} (θ : FNOLayerParams d dc κ) :
    ‖layerIdxLinearEquiv d dc κ θ‖ ≤ ‖θ‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg θ)]
  rintro (⟨i, j⟩ | ⟨x, i, j⟩ | ⟨x, i⟩)
  · exact ((norm_le_pi_norm (θ.W i) j).trans (norm_le_pi_norm θ.W i)).trans (norm_W_le_layer θ)
  · have h1 := abs_hermitianCoeffEquiv_le (PhatSlice θ i j) x
    have h2 : ‖(PhatSlice θ i j).1‖ ≤ ‖θ.Phat‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg θ.Phat)]
      intro k
      exact ((norm_le_pi_norm (θ.Phat k i) j).trans (norm_le_pi_norm (θ.Phat k) i)).trans
        (norm_le_pi_norm θ.Phat k)
    exact (h1.trans h2).trans (norm_Phat_le_layer θ)
  · have h1 := abs_hermitianCoeffEquiv_le (bhatSlice θ i) x
    have h2 : ‖(bhatSlice θ i).1‖ ≤ ‖θ.bhat‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg θ.bhat)]
      intro k
      exact (norm_le_pi_norm (θ.bhat k) i).trans (norm_le_pi_norm θ.bhat k)
    exact (h1.trans h2).trans (norm_bhat_le_layer θ)

private lemma norm_layer_le_sqrt_two_mul {d dc κ : ℕ} (θ : FNOLayerParams d dc κ) :
    ‖θ‖ ≤ Real.sqrt 2 * ‖layerIdxLinearEquiv d dc κ θ‖ := by
  rw [norm_layerParams_eq]
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hW : ‖θ.W‖ ≤ Real.sqrt 2 * ‖layerIdxLinearEquiv d dc κ θ‖ := by
    have hW0 : ‖θ.W‖ ≤ ‖layerIdxLinearEquiv d dc κ θ‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      exact norm_le_pi_norm (layerIdxLinearEquiv d dc κ θ) (Sum.inl (i, j))
    exact hW0.trans (le_mul_of_one_le_left (norm_nonneg _) h1)
  have hP : ‖θ.Phat‖ ≤ Real.sqrt 2 * ‖layerIdxLinearEquiv d dc κ θ‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    have hslice := norm_le_pi_norm (PhatSlice θ i j).1 k
    have hbd := norm_hermitian_le_sqrt_two (PhatSlice θ i j)
    have hpi : ‖hermitianCoeffEquiv d κ (PhatSlice θ i j)‖ ≤
        ‖layerIdxLinearEquiv d dc κ θ‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro x
      exact norm_le_pi_norm (layerIdxLinearEquiv d dc κ θ) (Sum.inr (Sum.inl (x, i, j)))
    exact (hslice.trans hbd).trans (mul_le_mul_of_nonneg_left hpi (by positivity))
  have hb : ‖θ.bhat‖ ≤ Real.sqrt 2 * ‖layerIdxLinearEquiv d dc κ θ‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hslice := norm_le_pi_norm (bhatSlice θ i).1 k
    have hbd := norm_hermitian_le_sqrt_two (bhatSlice θ i)
    have hpi : ‖hermitianCoeffEquiv d κ (bhatSlice θ i)‖ ≤
        ‖layerIdxLinearEquiv d dc κ θ‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro x
      exact norm_le_pi_norm (layerIdxLinearEquiv d dc κ θ) (Sum.inr (Sum.inr (x, i)))
    exact (hslice.trans hbd).trans (mul_le_mul_of_nonneg_left hpi (by positivity))
  exact max_le hW (max_le hP hb)

private def paramsIdxLinearEquiv (arch : FNOArch) :
    FNOParams arch ≃ₗ[ℝ] (paramsIdx arch → ℝ) where
  toFun θ := Sum.elim (fun ij ↦ θ.lift ij.1 ij.2)
    (Sum.elim (fun ℓx ↦ layerIdxLinearEquiv arch.d arch.dc arch.κ (θ.layers ℓx.1) ℓx.2)
      (fun ij ↦ θ.proj ij.1 ij.2))
  invFun f :=
    { lift := fun i j ↦ f (Sum.inl (i, j))
      layers := fun ℓ ↦ (layerIdxLinearEquiv arch.d arch.dc arch.κ).symm
        (fun x ↦ f (Sum.inr (Sum.inl (ℓ, x))))
      proj := fun i j ↦ f (Sum.inr (Sum.inr (i, j))) }
  map_add' θ₁ θ₂ := by
    ext x
    rcases x with ⟨i, j⟩ | ⟨ℓ, y⟩ | ⟨i, j⟩
    · rfl
    · change layerIdxLinearEquiv arch.d arch.dc arch.κ (θ₁.layers ℓ + θ₂.layers ℓ) y =
        layerIdxLinearEquiv arch.d arch.dc arch.κ (θ₁.layers ℓ) y +
          layerIdxLinearEquiv arch.d arch.dc arch.κ (θ₂.layers ℓ) y
      rw [LinearEquiv.map_add]; rfl
    · rfl
  map_smul' c θ := by
    ext x
    rcases x with ⟨i, j⟩ | ⟨ℓ, y⟩ | ⟨i, j⟩
    · rfl
    · change layerIdxLinearEquiv arch.d arch.dc arch.κ (c • θ.layers ℓ) y =
        c * layerIdxLinearEquiv arch.d arch.dc arch.κ (θ.layers ℓ) y
      rw [LinearEquiv.map_smul]; rfl
    · rfl
  left_inv θ := by
    ext1
    · rfl
    · funext ℓ
      exact (layerIdxLinearEquiv arch.d arch.dc arch.κ).left_inv (θ.layers ℓ)
    · rfl
  right_inv f := by
    ext x
    rcases x with ⟨i, j⟩ | ⟨ℓ, y⟩ | ⟨i, j⟩
    · rfl
    · change layerIdxLinearEquiv arch.d arch.dc arch.κ
        ((layerIdxLinearEquiv arch.d arch.dc arch.κ).symm
          (fun z ↦ f (Sum.inr (Sum.inl (ℓ, z))))) y = f (Sum.inr (Sum.inl (ℓ, y)))
      simp
    · rfl

private lemma norm_paramsIdxLinearEquiv_le {arch : FNOArch} (θ : FNOParams arch) :
    ‖paramsIdxLinearEquiv arch θ‖ ≤ ‖θ‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg θ)]
  rintro (⟨i, j⟩ | ⟨ℓ, y⟩ | ⟨i, j⟩)
  · exact ((norm_le_pi_norm (θ.lift i) j).trans (norm_le_pi_norm θ.lift i)).trans
      (norm_lift_le θ)
  · exact (norm_le_pi_norm (layerIdxLinearEquiv arch.d arch.dc arch.κ (θ.layers ℓ)) y).trans
      ((norm_layerIdxLinearEquiv_le (θ.layers ℓ)).trans (norm_layers_le θ ℓ))
  · exact ((norm_le_pi_norm (θ.proj i) j).trans (norm_le_pi_norm θ.proj i)).trans
      (norm_proj_le θ)

private lemma norm_fnoParams_le_sqrt_two_mul {arch : FNOArch} (θ : FNOParams arch) :
    ‖θ‖ ≤ Real.sqrt 2 * ‖paramsIdxLinearEquiv arch θ‖ := by
  rw [norm_fnoParams_eq]
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hlift : ‖θ.lift‖ ≤ Real.sqrt 2 * ‖paramsIdxLinearEquiv arch θ‖ := by
    have h0 : ‖θ.lift‖ ≤ ‖paramsIdxLinearEquiv arch θ‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      exact norm_le_pi_norm (paramsIdxLinearEquiv arch θ) (Sum.inl (i, j))
    exact h0.trans (le_mul_of_one_le_left (norm_nonneg _) h1)
  have hlayers : ‖θ.layers‖ ≤ Real.sqrt 2 * ‖paramsIdxLinearEquiv arch θ‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro ℓ
    have hbd := norm_layer_le_sqrt_two_mul (θ.layers ℓ)
    have hpi : ‖layerIdxLinearEquiv arch.d arch.dc arch.κ (θ.layers ℓ)‖ ≤
        ‖paramsIdxLinearEquiv arch θ‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro y
      exact norm_le_pi_norm (paramsIdxLinearEquiv arch θ) (Sum.inr (Sum.inl (ℓ, y)))
    exact hbd.trans (mul_le_mul_of_nonneg_left hpi (by positivity))
  have hproj : ‖θ.proj‖ ≤ Real.sqrt 2 * ‖paramsIdxLinearEquiv arch θ‖ := by
    have h0 : ‖θ.proj‖ ≤ ‖paramsIdxLinearEquiv arch θ‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      exact norm_le_pi_norm (paramsIdxLinearEquiv arch θ) (Sum.inr (Sum.inr (i, j)))
    exact h0.trans (le_mul_of_one_le_left (norm_nonneg _) h1)
  exact max_le hlift (max_le hlayers hproj)

/-- Real linear equivalence between `FNOParams arch` (with Hermitian complex Fourier
multipliers and biases) and `Fin (paramDim arch) → ℝ`, satisfying
`‖fnoParamsFinEquiv arch θ‖ ≤ ‖θ‖` and `‖θ‖ ≤ √2 * ‖fnoParamsFinEquiv arch θ‖`. -/
def fnoParamsFinEquiv (arch : FNOArch) : FNOParams arch ≃ₗ[ℝ] (Fin (paramDim arch) → ℝ) :=
  (paramsIdxLinearEquiv arch).trans
    (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFinOfCardEq (card_paramsIdx arch)).symm)

private lemma norm_fnoParamsFinEquiv_eq {arch : FNOArch} (θ : FNOParams arch) :
    ‖fnoParamsFinEquiv arch θ‖ = ‖paramsIdxLinearEquiv arch θ‖ := by
  let e : Fin (paramDim arch) ≃ paramsIdx arch :=
    (Fintype.equivFinOfCardEq (card_paramsIdx arch)).symm
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact norm_le_pi_norm (paramsIdxLinearEquiv arch θ) (e i)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro x
    have h := norm_le_pi_norm (fnoParamsFinEquiv arch θ) (e.symm x)
    simpa [fnoParamsFinEquiv, e] using h

lemma norm_fnoParamsFinEquiv_le {arch : FNOArch} (θ : FNOParams arch) :
    ‖fnoParamsFinEquiv arch θ‖ ≤ ‖θ‖ := by
  rw [norm_fnoParamsFinEquiv_eq]
  exact norm_paramsIdxLinearEquiv_le θ

lemma norm_fnoParams_le_sqrt_two_fnoParamsFinEquiv {arch : FNOArch} (θ : FNOParams arch) :
    ‖θ‖ ≤ Real.sqrt 2 * ‖fnoParamsFinEquiv arch θ‖ := by
  rw [norm_fnoParamsFinEquiv_eq]
  exact norm_fnoParams_le_sqrt_two_mul θ

/-- Bounded continuous linear equivalence `FNOParams arch ≃L[ℝ] (Fin (paramDim arch) → ℝ)`. -/
def fnoParamsCLE (arch : FNOArch) : FNOParams arch ≃L[ℝ] (Fin (paramDim arch) → ℝ) :=
  let L := fnoParamsFinEquiv arch
  { toLinearEquiv := L
    continuous_toFun := by
      refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun θ θ' ↦ ?_)
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      change ‖L θ - L θ'‖ ≤ ‖θ - θ'‖
      rw [← map_sub L θ θ']
      exact norm_fnoParamsFinEquiv_le (θ - θ')
    continuous_invFun := by
      refine LipschitzWith.continuous (K := Real.toNNReal (Real.sqrt 2))
        (LipschitzWith.of_dist_le_mul fun f g ↦ ?_)
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
      change ‖L.symm f - L.symm g‖ ≤ Real.sqrt 2 * ‖f - g‖
      have hsub := norm_fnoParams_le_sqrt_two_fnoParamsFinEquiv (L.symm (f - g))
      simpa [L, map_sub] using hsub }

theorem isCompact_closedBall_fnoParams (arch : FNOArch) (B : ℝ) :
    IsCompact (Metric.closedBall (0 : FNOParams arch) B) := by
  by_cases hB : 0 ≤ B
  · have hc_cube : IsCompact (Set.pi Set.univ (fun _ : Fin (paramDim arch) ↦ Icc (-B) B)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have himg : Metric.closedBall (0 : FNOParams arch) B =
        ((fnoParamsCLE arch).symm ''
          Set.pi Set.univ (fun _ : Fin (paramDim arch) ↦ Icc (-B) B)) ∩
          Metric.closedBall (0 : FNOParams arch) B := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro hθ
        refine ⟨⟨fnoParamsFinEquiv arch θ, ?_, ?_⟩, hθ⟩
        · have hnorm : ‖fnoParamsFinEquiv arch θ‖ ≤ B := (norm_fnoParamsFinEquiv_le θ).trans hθ
          intro i _
          have hi := (pi_norm_le_iff_of_nonneg hB).mp hnorm i
          rw [Real.norm_eq_abs, abs_le] at hi
          exact hi
        · exact (fnoParamsFinEquiv arch).left_inv θ
      · rintro ⟨_, hθ⟩; exact hθ
    rw [himg]
    exact (hc_cube.image (fnoParamsCLE arch).symm.continuous).inter_right
      Metric.isClosed_closedBall
  · have hemp : Metric.closedBall (0 : FNOParams arch) B = ∅ := by
      ext θ; simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_empty_iff_false, iff_false]
      linarith [norm_nonneg θ]
    rw [hemp]; exact isCompact_empty

end ParamFlattening

/-! ### 2. Covering-Number Transfer and Parameter-Ball Covering Bound -/

section CoveringLemmas

/-- External covering-number transfer under a `K`-Lipschitz map:
$\mathcal{N}^{\mathrm{ext}}(K \varepsilon, f(A)) \le \mathcal{N}^{\mathrm{ext}}(\varepsilon, A)$. -/
theorem lem_lip_covering_external {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) (A : Set X) (ε : ℝ≥0) :
    Metric.externalCoveringNumber (K * ε) (f '' A) ≤ Metric.externalCoveringNumber ε A := by
  by_cases hA : Metric.externalCoveringNumber ε A = ⊤
  · rw [hA]; exact le_top
  · simp only [Metric.externalCoveringNumber, le_iInf_iff]
    intro C hC
    exact (hC.image_lipschitz hf).externalCoveringNumber_le_encard.trans (Set.encard_image_le f C)

/-- Internal covering-number transfer under a map that is `K`-Lipschitz on `A`:
$\mathcal{N}(K \varepsilon, f(A)) \le \mathcal{N}(\varepsilon, A)$. -/
theorem lem_lip_covering {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {A : Set X} {K : ℝ≥0} (hf : LipschitzOnWith K f A) (ε : ℝ≥0) :
    Metric.coveringNumber (K * ε) (f '' A) ≤ Metric.coveringNumber ε A :=
  SoftplusNetwork.coveringNumber_image_le_of_lipschitzOnWith hf ε

/-- Covering bound for `Metric.closedBall (0 : FNOParams arch) B` ($B > 0$, $\varepsilon > 0$) via
external covering and realified Hermitian parameter coordinates:
$\mathcal{N}^{\mathrm{ext}}(\sqrt{2} \varepsilon, \overline{B}_B(0)) \le
\lceil B / \varepsilon \rceil^{d_\theta}$. -/
theorem externalCoveringNumber_closedBall_fnoParams_le (arch : FNOArch) {B : ℝ} (hB : 0 < B)
    {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.externalCoveringNumber (Real.toNNReal (Real.sqrt 2) * ε)
        (Metric.closedBall (0 : FNOParams arch) B) ≤
      ((Nat.ceil (B / (ε : ℝ)) : ℕ∞)) ^ paramDim arch := by
  have hsub : fnoParamsFinEquiv arch '' Metric.closedBall (0 : FNOParams arch) B ⊆
      Set.pi Set.univ (fun _ : Fin (paramDim arch) ↦ Icc (-B) B) := by
    rintro _ ⟨θ, hθ, rfl⟩ i _
    have hnorm : ‖fnoParamsFinEquiv arch θ‖ ≤ B :=
      (norm_fnoParamsFinEquiv_le θ).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hθ)
    have hi := (pi_norm_le_iff_of_nonneg hB.le).mp hnorm i
    rw [Real.norm_eq_abs, abs_le] at hi
    exact hi
  have hcov_cube : Metric.coveringNumber ε
      (Set.pi Set.univ (fun _ : Fin (paramDim arch) ↦ Icc (-B) B)) ≤
      ((Nat.ceil (B / (ε : ℝ)) : ℕ∞)) ^ paramDim arch := by
    refine (SoftplusNetwork.coveringNumber_pi_univ_le ε (Icc (-B) B)).trans ?_
    rw [Fintype.card_fin]
    exact pow_le_pow_left' (SoftplusNetwork.coveringNumber_Icc_neg_self_le hB hε) (paramDim arch)
  have hlip : LipschitzWith (Real.toNNReal (Real.sqrt 2)) (fnoParamsCLE arch).symm := by
    refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    have hsub' := norm_fnoParams_le_sqrt_two_fnoParamsFinEquiv
      ((fnoParamsCLE arch).symm f - (fnoParamsCLE arch).symm g)
    have happly : fnoParamsFinEquiv arch
        ((fnoParamsCLE arch).symm f - (fnoParamsCLE arch).symm g) = f - g := by
      change (fnoParamsCLE arch) ((fnoParamsCLE arch).symm f - (fnoParamsCLE arch).symm g) = f - g
      simp
    rwa [happly] at hsub'
  have himg_eq : Metric.closedBall (0 : FNOParams arch) B =
      (fnoParamsCLE arch).symm '' (fnoParamsFinEquiv arch ''
        Metric.closedBall (0 : FNOParams arch) B) := by
    ext θ; constructor
    · intro hθ
      exact ⟨fnoParamsFinEquiv arch θ, ⟨θ, hθ, rfl⟩, (fnoParamsFinEquiv arch).left_inv θ⟩
    · rintro ⟨_, ⟨θ', hθ', rfl⟩, rfl⟩
      have hsymm : (fnoParamsCLE arch).symm (fnoParamsFinEquiv arch θ') = θ' :=
        (fnoParamsCLE arch).symm_apply_apply θ'
      rwa [hsymm]
  have hext_cube : Metric.externalCoveringNumber ε
      (Set.pi Set.univ (fun _ : Fin (paramDim arch) ↦ Icc (-B) B)) ≤
      ((Nat.ceil (B / (ε : ℝ)) : ℕ∞)) ^ paramDim arch :=
    (Metric.externalCoveringNumber_le_coveringNumber _ _).trans hcov_cube
  have hmono_img : Metric.externalCoveringNumber ε
      (fnoParamsFinEquiv arch '' Metric.closedBall (0 : FNOParams arch) B) ≤
      ((Nat.ceil (B / (ε : ℝ)) : ℕ∞)) ^ paramDim arch :=
    (Metric.externalCoveringNumber_mono_set hsub).trans hext_cube
  rw [himg_eq]
  exact (lem_lip_covering_external hlip _ ε).trans hmono_img

end CoveringLemmas

end Papers.arxiv_2405_15992
end
