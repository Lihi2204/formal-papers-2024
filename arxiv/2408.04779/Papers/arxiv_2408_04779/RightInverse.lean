module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
D. A. Caprio, F. Lenarduzzi, A. Messaoudi, and I. Tsokanos,
"Shadowing and Stability of Non-Invertible p-adic Dynamics", arXiv:2408.04779 (2026-04-29),
https://arxiv.org/abs/2408.04779. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.MetricSpace.Isometry
public import Papers.arxiv_2408_04779.Basic

import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Sequences

/-!
# Right Inverses, Shadowing, and Stability of Non-Invertible $p$-adic Dynamics

Perturbation of contracting right inverses, shadowing, strong Lipschitz structural stability, and
topological stability for non-invertible $p$-adic dynamical systems on $\mathbb{Z}_p$ and
$\mathbb{Q}_p$, together with Furno's decomposition and stability of locally scaling maps on
$\mathbb{Z}_p$.

## Main declarations

- `Dynamics.PadicNonInvertible.lipConst_pos_of_rightInverse`,
  `Dynamics.PadicNonInvertible.exists_rightInverse_add_perturbation`,
  `Dynamics.PadicNonInvertible.exists_rightInverse_add_perturbation_padicInt`,
  `Dynamics.PadicNonInvertible.exists_rightInverse_add_perturbation_padic`: persistence and
  Lipschitz control of contracting right inverses under small $\delta$-Lipschitz perturbations.
- `Dynamics.PadicNonInvertible.hasShadowing_of_rightInverses_uniform`,
  `Dynamics.PadicNonInvertible.hasShadowing_of_rightInverses_padicInt`,
  `Dynamics.PadicNonInvertible.hasShadowing_of_rightInverses_padic`: positive shadowing from a
  covering family of contracting right inverses.
- `Dynamics.PadicNonInvertible.claim_1_2_conjugacy`,
  `Dynamics.PadicNonInvertible.stronglyLipschitz_and_topStable_of_rightInverses_padicInt`,
  `Dynamics.PadicNonInvertible.stronglyLipschitz_and_topStable_of_rightInverses_padic`,
  `Dynamics.PadicNonInvertible.theorem1_dilations_padicInt`,
  `Dynamics.PadicNonInvertible.theorem1_dilations_padic`: strong Lipschitz structural stability
  and topological stability for maps admitting an open pairwise-disjoint covering family of
  contracting right inverses on $\mathbb{Z}_p$ and $\mathbb{Q}_p$.
- `Dynamics.PadicNonInvertible.exists_isometryEquiv_locallyScaling`,
  `Dynamics.PadicNonInvertible.locallyScaling_shadowing_and_stability`: Furno's factorization
  $f = \sigma^k \circ w$ and stability of $(p^{-k}, p^k)$-locally scaling maps on $\mathbb{Z}_p$.

## Source correspondence

- `arXiv:2408.04779` (compiled `.tex`):
  - `\label{Lem1_Right Inverse of Noises}`: `exists_rightInverse_add_perturbation`,
    `exists_rightInverse_add_perturbation_padicInt`,
    `exists_rightInverse_add_perturbation_padic`.
  - `\label{Theor1_Dilations in p-adics}` & `\label{Claim 1.2}`: `claim_1_2_conjugacy`,
    `hasShadowing_of_rightInverses_padicInt`, `hasShadowing_of_rightInverses_padic`,
    `stronglyLipschitz_and_topStable_of_rightInverses_padicInt`,
    `stronglyLipschitz_and_topStable_of_rightInverses_padic`,
    `theorem1_dilations_padicInt`, `theorem1_dilations_padic`.
  - `\label{Lem1_Locally Scaling Maps}` & `\label{Cor1_Locally Scaling Maps}`:
    `exists_isometryEquiv_locallyScaling`, `locallyScaling_shadowing_and_stability`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped ENNReal

namespace Dynamics.PadicNonInvertible

private lemma ultra_norm_sub_le_max {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    (x y : X) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

/-! ### Perturbation of contracting right inverses -/

section RightInversePerturbation

private lemma norm_sub_le_of_lipConst {X : Type*} [NormedAddCommGroup X] {R : X → X}
    (hR : IsContraction R) (x y : X) : ‖R x - R y‖ ≤ (lipConst R).toReal * ‖x - y‖ := by
  have htop : lipConst R ≠ ⊤ := (hR.lipConst_lt_one.trans_le le_top).ne
  exact (lipConst_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (by rw [ENNReal.ofReal_toReal htop]) x y

/-- Every right inverse $R : X \to X$ of a map on a nontrivial normed additive group is
injective and therefore has strictly positive extended Lipschitz constant $\mathrm{Lip}(R) > 0$.
-/
theorem lipConst_pos_of_rightInverse {X : Type*} [NormedAddCommGroup X] [Nontrivial X]
    {f R : X → X} (hinv : f ∘ R = id) : 0 < lipConst R := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hRxy : R x ≠ R y := fun h ↦ by
    have hfx : f (R x) = x := congr_fun hinv x
    have hfy : f (R y) = y := congr_fun hinv y
    exact hxy (by rw [← hfx, ← hfy, h])
  have hnum : ‖R x - R y‖ₑ ≠ 0 := by simp [sub_eq_zero, hRxy]
  have hdiv : 0 < ‖R x - R y‖ₑ / ‖x - y‖ₑ :=
    pos_iff_ne_zero.mpr fun h ↦ by
      rcases ENNReal.div_eq_zero_iff.mp h with h0 | htop
      · exact hnum h0
      · exact eNorm_ne_top htop
  rw [lipConst_def]
  exact hdiv.trans_le (le_iSup₂ (f := fun u v : X ↦ ‖R u - R v‖ₑ / ‖u - v‖ₑ) x y)

private lemma exists_rightInverse_add_perturbation_core {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] [CompleteSpace X] {f R φ : X → X} {c δ : ℝ}
    (hinv : f ∘ R = id) (hc0 : 0 ≤ c) (hLip : ∀ x y, ‖R x - R y‖ ≤ c * ‖x - y‖)
    (hδ0 : 0 < δ) (hδc : δ * c < 1) (hφ : IsDeltaLipschitz φ δ) :
    ∃ (eH : X ≃ᵢ X),
      (f + φ) ∘ (R ∘ eH.symm) = id ∧
      Set.range (R ∘ eH.symm) = Set.range R ∧
      (∀ y₁ y₂, ‖(R ∘ eH.symm) y₁ - (R ∘ eH.symm) y₂‖ ≤ c * ‖y₁ - y₂‖) ∧
      lipConst (R ∘ eH.symm) = lipConst R := by
  obtain ⟨hφ_lip, -⟩ := isDeltaLipschitz_iff.mp hφ
  let H : X → X := fun x ↦ x + φ (R x)
  have hφR : ∀ x₁ x₂, ‖φ (R x₁) - φ (R x₂)‖ ≤ (δ * c) * ‖x₁ - x₂‖ := fun x₁ x₂ ↦
    (hφ_lip (R x₁) (R x₂)).trans
      ((mul_le_mul_of_nonneg_left (hLip x₁ x₂) hδ0.le).trans_eq (mul_assoc _ _ _).symm)
  have hH_norm : ∀ x₁ x₂, ‖H x₁ - H x₂‖ = ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    rcases eq_or_ne x₁ x₂ with rfl | hne
    · simp
    · have hsub_pos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hlt : ‖φ (R x₁) - φ (R x₂)‖ < ‖x₁ - x₂‖ :=
        (hφR x₁ x₂).trans_lt (mul_lt_of_lt_one_left hsub_pos hδc)
      have heq : H x₁ - H x₂ = (x₁ - x₂) + (φ (R x₁) - φ (R x₂)) := by
        dsimp only [H]; abel
      rw [heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  have hH_iso : Isometry H := isometry_iff_dist_eq.mpr fun x₁ x₂ ↦ by
    simpa only [dist_eq_norm] using hH_norm x₁ x₂
  have hH_surj : Function.Surjective H := fun z ↦ by
    let Φ : X → X := fun x ↦ z - φ (R x)
    have hΦ : IsContraction Φ := isContraction_iff.mpr
      ⟨δ * c, mul_nonneg hδ0.le hc0, hδc, fun x₁ x₂ ↦ by
        dsimp only [Φ]
        rw [sub_sub_sub_cancel_left, norm_sub_rev]
        exact hφR x₁ x₂⟩
    obtain ⟨x, hx, -⟩ := hΦ.exists_unique_fixedPoint
    refine ⟨x, ?_⟩
    dsimp only [H]
    nth_rw 1 [← hx]
    dsimp only [Φ]
    exact sub_add_cancel z (φ (R x))
  let eH : X ≃ᵢ X :=
    { toEquiv := Equiv.ofBijective H ⟨hH_iso.injective, hH_surj⟩
      isometry_toFun := hH_iso }
  have heH_apply : ∀ x, eH x = x + φ (R x) := fun _ ↦ rfl
  refine ⟨eH, ?_, ?_, ?_, ?_⟩
  · ext y
    have hfR : f (R (eH.symm y)) = eH.symm y := congr_fun hinv (eH.symm y)
    have hHy : eH (eH.symm y) = y := eH.apply_symm_apply y
    dsimp only [Function.comp_def, Pi.add_apply]
    rw [hfR, ← heH_apply, hHy]; rfl
  · rw [Set.range_comp, eH.symm.range_eq_univ, Set.image_univ]
  · intro y₁ y₂
    have hdist : ‖eH.symm y₁ - eH.symm y₂‖ = ‖y₁ - y₂‖ := by
      simpa only [dist_eq_norm] using eH.symm.dist_eq y₁ y₂
    rw [← hdist]
    exact hLip (eH.symm y₁) (eH.symm y₂)
  · refine le_antisymm ?_ ?_
    · rw [lipConst_def]
      refine iSup₂_le fun y₁ y₂ ↦ ?_
      have hdist : ‖eH.symm y₁ - eH.symm y₂‖ₑ = ‖y₁ - y₂‖ₑ := by
        simpa only [eDist_eq_eNorm_sub] using eH.symm.edist_eq y₁ y₂
      dsimp only [Function.comp_def]
      rw [← hdist, lipConst_def]
      exact le_iSup₂ (f := fun u v : X ↦ ‖R u - R v‖ₑ / ‖u - v‖ₑ) (eH.symm y₁) (eH.symm y₂)
    · rw [lipConst_def]
      refine iSup₂_le fun x₁ x₂ ↦ ?_
      have hdist : ‖eH x₁ - eH x₂‖ₑ = ‖x₁ - x₂‖ₑ := by
        simpa only [eDist_eq_eNorm_sub] using eH.edist_eq x₁ x₂
      have hx1 : (R ∘ eH.symm) (eH x₁) = R x₁ := by simp
      have hx2 : (R ∘ eH.symm) (eH x₂) = R x₂ := by simp
      rw [← hdist, ← hx1, ← hx2, lipConst_def]
      exact le_iSup₂ (f := fun u v : X ↦ ‖(R ∘ eH.symm) u - (R ∘ eH.symm) v‖ₑ / ‖u - v‖ₑ)
        (eH x₁) (eH x₂)

/-- Perturbation of a contracting right inverse on a complete nontrivial ultrametric normed
additive group: if $f \circ R = \mathrm{id}$, $R$ is a contraction, $\delta \in (0,
\mathrm{Lip}(R)^{-1} - 1)$, and $\varphi \in \mathrm{Lip}_\delta(X)$, then $g := f + \varphi$
admits a contracting right inverse $\tilde{R}$ with the same range as $R$ and
$\mathrm{Lip}(\tilde{R}) = \mathrm{Lip}(R) \le \mathrm{Lip}(R) / (1 - \delta \mathrm{Lip}(R)) <
1$. -/
theorem exists_rightInverse_add_perturbation {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] [CompleteSpace X] [Nontrivial X]
    {f R φ : X → X} {δ : ℝ} (hinv : f ∘ R = id) (hR : IsContraction R)
    (hδ0 : 0 < δ) (hδ1 : δ < ((lipConst R).toReal)⁻¹ - 1) (hφ : IsDeltaLipschitz φ δ) :
    ∃ R' : X → X, IsContraction R' ∧ (f + φ) ∘ R' = id ∧ Set.range R' = Set.range R ∧
      lipConst R' = lipConst R ∧
      (lipConst R').toReal ≤ (lipConst R).toReal / (1 - δ * (lipConst R).toReal) ∧
      (lipConst R).toReal / (1 - δ * (lipConst R).toReal) < 1 := by
  set c : ℝ := (lipConst R).toReal
  have hpos : 0 < lipConst R := lipConst_pos_of_rightInverse hinv
  have hlt1 : lipConst R < 1 := hR.lipConst_lt_one
  have htop : lipConst R ≠ ⊤ := (hlt1.trans_le le_top).ne
  have hc0 : 0 < c := ENNReal.toReal_pos hpos.ne' htop
  have hc1 : c < 1 := (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr (by simpa using hlt1)
  have hmul : δ * c < 1 - c := by
    have h1 : δ + 1 < c⁻¹ := lt_sub_iff_add_lt.mp hδ1
    have h2 : (δ + 1) * c < c⁻¹ * c := mul_lt_mul_of_pos_right h1 hc0
    rw [inv_mul_cancel₀ hc0.ne', add_mul, one_mul] at h2
    linarith
  have hδc : δ * c < 1 := hmul.trans (by linarith)
  have hden_pos : 0 < 1 - δ * c := sub_pos.mpr hδc
  have hden_le : 1 - δ * c ≤ 1 := sub_le_self 1 (mul_nonneg hδ0.le hc0.le)
  obtain ⟨eH, hcomp, hrange, hLip', hlip_eq⟩ :=
    exists_rightInverse_add_perturbation_core hinv hc0.le (norm_sub_le_of_lipConst hR) hδ0 hδc hφ
  refine ⟨R ∘ eH.symm, isContraction_iff.mpr ⟨c, hc0.le, hc1, hLip'⟩, hcomp, hrange, hlip_eq,
    ?_, ?_⟩
  · rw [hlip_eq]
    exact le_div_iff₀ hden_pos |>.mpr (mul_le_of_le_one_right hc0.le hden_le)
  · exact (div_lt_one hden_pos).mpr (by linarith)

/-- Persistence of a contracting right inverse under a $\delta$-Lipschitz perturbation on
$\mathbb{Z}_p$ for $\delta \in (0, \mathrm{Lip}(R)^{-1} - 1)$. -/
theorem exists_rightInverse_add_perturbation_padicInt {p : ℕ} [Fact p.Prime]
    {f R φ : ℤ_[p] → ℤ_[p]} {δ : ℝ} (hinv : f ∘ R = id) (hR : IsContraction R)
    (hδ0 : 0 < δ) (hδ1 : δ < ((lipConst R).toReal)⁻¹ - 1) (hφ : IsDeltaLipschitz φ δ) :
    ∃ R' : ℤ_[p] → ℤ_[p], IsContraction R' ∧ (f + φ) ∘ R' = id ∧ Set.range R' = Set.range R ∧
      lipConst R' = lipConst R ∧
      (lipConst R').toReal ≤ (lipConst R).toReal / (1 - δ * (lipConst R).toReal) ∧
      (lipConst R).toReal / (1 - δ * (lipConst R).toReal) < 1 :=
  exists_rightInverse_add_perturbation hinv hR hδ0 hδ1 hφ

/-- Persistence of a contracting right inverse under a $\delta$-Lipschitz perturbation on
$\mathbb{Q}_p$ for $\delta \in (0, \mathrm{Lip}(R)^{-1} - 1)$. -/
theorem exists_rightInverse_add_perturbation_padic {p : ℕ} [Fact p.Prime]
    {f R φ : ℚ_[p] → ℚ_[p]} {δ : ℝ} (hinv : f ∘ R = id) (hR : IsContraction R)
    (hδ0 : 0 < δ) (hδ1 : δ < ((lipConst R).toReal)⁻¹ - 1) (hφ : IsDeltaLipschitz φ δ) :
    ∃ R' : ℚ_[p] → ℚ_[p], IsContraction R' ∧ (f + φ) ∘ R' = id ∧ Set.range R' = Set.range R ∧
      lipConst R' = lipConst R ∧
      (lipConst R').toReal ≤ (lipConst R).toReal / (1 - δ * (lipConst R).toReal) ∧
      (lipConst R).toReal / (1 - δ * (lipConst R).toReal) < 1 :=
  exists_rightInverse_add_perturbation hinv hR hδ0 hδ1 hφ

end RightInversePerturbation

/-! ### Shadowing and stability from covering families of contracting right inverses -/

section ShadowingAndStability

private noncomputable def shiftLp {X : Type*} [NormedAddCommGroup X]
    (z : lp (fun _ : ℕ ↦ X) ∞) : lp (fun _ : ℕ ↦ X) ∞ :=
  lpInftyMk (fun n ↦ z (n + 1)) ⟨‖z‖, fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero z (n + 1)⟩

private lemma shiftLp_apply {X : Type*} [NormedAddCommGroup X]
    (z : lp (fun _ : ℕ ↦ X) ∞) (n : ℕ) : shiftLp z n = z (n + 1) :=
  lpInftyMk_apply _ _ n

private noncomputable def pseudoOrbitOp {X ι : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {f : X → X} {R : ι → X → X} {c δ : ℝ}
    (hc0 : 0 ≤ c) (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (x : ℕ → X) (iSeq : ℕ → ι)
    (hx : ∀ n, ‖f (x n) - x (n + 1)‖ ≤ δ) (hi : ∀ n, R (iSeq n) (f (x n)) = x n)
    (u : lp (fun _ : ℕ ↦ X) ∞) : lp (fun _ : ℕ ↦ X) ∞ :=
  lpInftyMk (fun n ↦ R (iSeq n) (x (n + 1) + u (n + 1)) - x n)
    ⟨c * max δ ‖u‖, fun n ↦ by
      rw [← hi n]
      refine (hLip (iSeq n) _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hc0
      rw [show x (n + 1) + u (n + 1) - f (x n) = (x (n + 1) - f (x n)) + u (n + 1) by abel]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
      · simpa only [norm_sub_rev] using hx n
      · exact lp.norm_apply_le_norm ENNReal.top_ne_zero u (n + 1)⟩

private lemma pseudoOrbitOp_apply {X ι : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {f : X → X} {R : ι → X → X} {c δ : ℝ}
    (hc0 : 0 ≤ c) (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (x : ℕ → X) (iSeq : ℕ → ι)
    (hx : ∀ n, ‖f (x n) - x (n + 1)‖ ≤ δ) (hi : ∀ n, R (iSeq n) (f (x n)) = x n)
    (u : lp (fun _ : ℕ ↦ X) ∞) (n : ℕ) :
    pseudoOrbitOp hc0 hLip x iSeq hx hi u n = R (iSeq n) (x (n + 1) + u (n + 1)) - x n :=
  lpInftyMk_apply _ _ n

private lemma exists_unique_pseudoOrbit_fixedPoint {X ι : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] [CompleteSpace X] {f : X → X} {R : ι → X → X} {c δ : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (x : ℕ → X) (iSeq : ℕ → ι)
    (hx : ∀ n, ‖f (x n) - x (n + 1)‖ ≤ δ) (hi : ∀ n, R (iSeq n) (f (x n)) = x n) :
    ∃! z : lp (fun _ : ℕ ↦ X) ∞, ∀ n, R (iSeq n) (x (n + 1) + z (n + 1)) = x n + z n := by
  let F := pseudoOrbitOp hc0 hLip x iSeq hx hi
  have hF_contr : ∀ u v : lp (fun _ : ℕ ↦ X) ∞, ∀ n : ℕ, ‖F u n - F v n‖ ≤ c * ‖u - v‖ := by
    intro u v n
    dsimp only [F]
    rw [pseudoOrbitOp_apply, pseudoOrbitOp_apply, sub_sub_sub_cancel_right]
    refine (hLip (iSeq n) _ _).trans (mul_le_mul_of_nonneg_left ?_ hc0)
    rw [add_sub_add_left_eq_sub, ← Pi.sub_apply, ← lp.coeFn_sub]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (u - v) (n + 1)
  obtain ⟨z, hz, hz_uniq⟩ := exists_unique_lp_infty_fixedPoint hc0 hc1 hF_contr
  refine ⟨z, fun n ↦ ?_, fun w hw ↦ hz_uniq w (lp.ext (funext fun n ↦ ?_))⟩
  · have hzn : F z n = z n := congr_arg (fun u : lp (fun _ : ℕ ↦ X) ∞ ↦ u n) hz
    dsimp only [F] at hzn
    rw [pseudoOrbitOp_apply] at hzn
    exact (eq_add_of_sub_eq hzn).trans (add_comm _ _)
  · dsimp only [F]
    rw [pseudoOrbitOp_apply]
    exact sub_eq_of_eq_add ((hw n).trans (add_comm _ _))

private lemma norm_pseudoOrbit_fixedPoint_le {X ι : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {f : X → X} {R : ι → X → X} {c δ : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    {x : ℕ → X} {iSeq : ℕ → ι} (hδ : 0 ≤ δ)
    (hx : ∀ n, ‖f (x n) - x (n + 1)‖ ≤ δ) (hi : ∀ n, R (iSeq n) (f (x n)) = x n)
    {z : lp (fun _ : ℕ ↦ X) ∞}
    (hz : ∀ n, R (iSeq n) (x (n + 1) + z (n + 1)) = x n + z n) : ‖z‖ ≤ c * δ := by
  refine lp_infty_norm_le_of_forall_le_max (σ := Nat.succ) hc0 hc1 (mul_nonneg hc0 hδ) fun n ↦ ?_
  have hzn : z n = (R (iSeq n) (x (n + 1) + z (n + 1)) - R (iSeq n) (x (n + 1))) +
      (R (iSeq n) (x (n + 1)) - R (iSeq n) (f (x n))) := by
    rw [hi n, hz n]; abel
  rw [hzn]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · refine (hLip (iSeq n) _ _).trans_eq ?_
    rw [add_sub_cancel_left]
  · refine (hLip (iSeq n) _ _).trans (mul_le_mul_of_nonneg_left ?_ hc0)
    simpa only [norm_sub_rev] using hx n

private lemma iterate_add_fixedPoint {X ι : Type*} [NormedAddCommGroup X] {f : X → X}
    {R : ι → X → X} (hinv : ∀ i, f ∘ R i = id) {x : ℕ → X} {iSeq : ℕ → ι} {z : ℕ → X}
    (hz : ∀ n, R (iSeq n) (x (n + 1) + z (n + 1)) = x n + z n) (n : ℕ) :
    f^[n] (x 0 + z 0) = x n + z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← hz n]
    exact congr_fun (hinv (iSeq n)) (x (n + 1) + z (n + 1))

private lemma exists_rightInverse_at_of_cov {X ι : Type*} {f : X → X} {R : ι → X → X}
    (hinv : ∀ i, f ∘ R i = id) (hcov : (⋃ i, Set.range (R i)) = Set.univ) (u : X) :
    ∃ i : ι, R i (f u) = u := by
  have hu : u ∈ ⋃ i, Set.range (R i) := hcov.symm ▸ Set.mem_univ u
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hu
  exact ⟨i, congrArg (R i) (congr_fun (hinv i) y)⟩

/-- Positive shadowing on a complete ultrametric normed additive group admitting a covering
family of uniform $c$-contractive right inverses ($0 \le c < 1$). -/
theorem hasShadowing_of_rightInverses_uniform {X ι : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] [CompleteSpace X] {f : X → X} {R : ι → X → X} {c : ℝ}
    (hinv : ∀ i, f ∘ R i = id) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (hcov : (⋃ i, Set.range (R i)) = Set.univ) : HasShadowing f := by
  rw [hasShadowing_iff]
  intro ε hε
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  rw [isPseudoOrbit_iff] at hx
  choose iSeq hiSeq using fun n ↦ exists_rightInverse_at_of_cov hinv hcov (x n)
  obtain ⟨z, hz, -⟩ := exists_unique_pseudoOrbit_fixedPoint hc0 hc1 hLip x iSeq hx hiSeq
  have hznorm : ‖z‖ ≤ c * ε :=
    norm_pseudoOrbit_fixedPoint_le hc0 hc1 hLip hε.le hx hiSeq hz
  refine ⟨x 0 + z 0, shadows_iff.mpr fun n ↦ ?_⟩
  rw [iterate_add_fixedPoint hinv hz n, sub_add_cancel_left, norm_neg]
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero z n).trans
    (hznorm.trans (mul_le_of_le_one_left hε.le hc1.le))

/-- Positive shadowing on $\mathbb{Z}_p$ for a map admitting a covering family of contracting
right inverses. -/
theorem hasShadowing_of_rightInverses_padicInt {p : ℕ} [Fact p.Prime] {ι : Type*}
    {f : ℤ_[p] → ℤ_[p]} {R : ι → ℤ_[p] → ℤ_[p]} (hinv : ∀ i, f ∘ R i = id)
    (hcontr : ∀ i, IsContraction (R i)) (hcov : (⋃ i, Set.range (R i)) = Set.univ) :
    HasShadowing f := by
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast Fact.out (p := p.Prime) |>.one_lt
  exact hasShadowing_of_rightInverses_uniform hinv (inv_nonneg.mpr (by linarith))
    (inv_lt_one_of_one_lt₀ hp_gt)
    (fun i x y ↦ norm_sub_le_inv_p_mul_of_isContraction_padicInt (hcontr i) x y) hcov

/-- Positive shadowing on $\mathbb{Q}_p$ for a map admitting a covering family of contracting
right inverses. -/
theorem hasShadowing_of_rightInverses_padic {p : ℕ} [Fact p.Prime] {ι : Type*}
    {f : ℚ_[p] → ℚ_[p]} {R : ι → ℚ_[p] → ℚ_[p]} (hinv : ∀ i, f ∘ R i = id)
    (hcontr : ∀ i, IsContraction (R i)) (hcov : (⋃ i, Set.range (R i)) = Set.univ) :
    HasShadowing f := by
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast Fact.out (p := p.Prime) |>.one_lt
  exact hasShadowing_of_rightInverses_uniform hinv (inv_nonneg.mpr (by linarith))
    (inv_lt_one_of_one_lt₀ hp_gt)
    (fun i x y ↦ norm_sub_le_inv_p_mul_of_isContraction_padic (hcontr i) x y) hcov

private noncomputable def coverIdx {X ι : Type*} {R : ι → X → X}
    (hcov : (⋃ i, Set.range (R i)) = Set.univ) (u : X) : ι :=
  (Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ u)).choose

private lemma coverIdx_mem {X ι : Type*} {R : ι → X → X}
    (hcov : (⋃ i, Set.range (R i)) = Set.univ) (u : X) :
    u ∈ Set.range (R (coverIdx hcov u)) :=
  (Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ u)).choose_spec

private lemma coverIdx_apply_f {X ι : Type*} {f : X → X} {R : ι → X → X}
    (hinv : ∀ i, f ∘ R i = id) (hcov : (⋃ i, Set.range (R i)) = Set.univ) (u : X) :
    R (coverIdx hcov u) (f u) = u := by
  obtain ⟨y, hy⟩ := coverIdx_mem hcov u
  have hfy : f u = y := by rw [← hy]; exact congr_fun (hinv (coverIdx hcov u)) y
  rw [hfy, hy]

private lemma coverIdx_eq_of_mem {X ι : Type*} {R : ι → X → X}
    (hcov : (⋃ i, Set.range (R i)) = Set.univ)
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.range (R i)))
    {u : X} {i : ι} (hu : u ∈ Set.range (R i)) : coverIdx hcov u = i := by
  by_contra hne
  exact (hdisj hne).notMem_of_mem_left (coverIdx_mem hcov u) hu

private noncomputable def conjSeq {X ι : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    [CompleteSpace X] {f g : X → X} {R : ι → X → X} {c δ : ℝ}
    (hinv : ∀ i, f ∘ R i = id) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (hcov : (⋃ i, Set.range (R i)) = Set.univ)
    (hfg : ∀ u, ‖f u - g u‖ ≤ δ) (x : X) : lp (fun _ : ℕ ↦ X) ∞ :=
  (exists_unique_pseudoOrbit_fixedPoint hc0 hc1 hLip (fun n ↦ g^[n] x)
    (fun n ↦ coverIdx hcov (g^[n] x))
    (fun n ↦ by rw [Function.iterate_succ_apply']; exact hfg (g^[n] x))
    (fun n ↦ coverIdx_apply_f hinv hcov (g^[n] x))).exists.choose

private lemma conjSeq_spec {X ι : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    [CompleteSpace X] {f g : X → X} {R : ι → X → X} {c δ : ℝ}
    (hinv : ∀ i, f ∘ R i = id) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (hcov : (⋃ i, Set.range (R i)) = Set.univ)
    (hfg : ∀ u, ‖f u - g u‖ ≤ δ) (x : X) (n : ℕ) :
    R (coverIdx hcov (g^[n] x)) (g^[n + 1] x + conjSeq hinv hc0 hc1 hLip hcov hfg x (n + 1)) =
      g^[n] x + conjSeq hinv hc0 hc1 hLip hcov hfg x n :=
  (exists_unique_pseudoOrbit_fixedPoint hc0 hc1 hLip (fun m ↦ g^[m] x)
    (fun m ↦ coverIdx hcov (g^[m] x))
    (fun m ↦ by rw [Function.iterate_succ_apply']; exact hfg (g^[m] x))
    (fun m ↦ coverIdx_apply_f hinv hcov (g^[m] x))).exists.choose_spec n

private lemma conjSeq_unique {X ι : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    [CompleteSpace X] {f g : X → X} {R : ι → X → X} {c δ : ℝ}
    (hinv : ∀ i, f ∘ R i = id) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (hcov : (⋃ i, Set.range (R i)) = Set.univ)
    (hfg : ∀ u, ‖f u - g u‖ ≤ δ) (x : X) (w : lp (fun _ : ℕ ↦ X) ∞)
    (hw : ∀ n, R (coverIdx hcov (g^[n] x)) (g^[n + 1] x + w (n + 1)) = g^[n] x + w n) :
    w = conjSeq hinv hc0 hc1 hLip hcov hfg x :=
  (exists_unique_pseudoOrbit_fixedPoint hc0 hc1 hLip (fun m ↦ g^[m] x)
    (fun m ↦ coverIdx hcov (g^[m] x))
    (fun m ↦ by rw [Function.iterate_succ_apply']; exact hfg (g^[m] x))
    (fun m ↦ coverIdx_apply_f hinv hcov (g^[m] x))).unique hw
    (conjSeq_spec hinv hc0 hc1 hLip hcov hfg x)

private lemma norm_conjSeq_le {X ι : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    [CompleteSpace X] {f g : X → X} {R : ι → X → X} {c δ : ℝ}
    (hinv : ∀ i, f ∘ R i = id) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (hcov : (⋃ i, Set.range (R i)) = Set.univ) (hδ : 0 ≤ δ)
    (hfg : ∀ u, ‖f u - g u‖ ≤ δ) (x : X) :
    ‖conjSeq hinv hc0 hc1 hLip hcov hfg x‖ ≤ c * δ :=
  norm_pseudoOrbit_fixedPoint_le hc0 hc1 hLip hδ
    (fun m ↦ by rw [Function.iterate_succ_apply']; exact hfg (g^[m] x))
    (fun m ↦ coverIdx_apply_f hinv hcov (g^[m] x))
    (conjSeq_spec hinv hc0 hc1 hLip hcov hfg x)

private noncomputable def conjMap {X ι : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    [CompleteSpace X] {f g : X → X} {R : ι → X → X} {c δ : ℝ}
    (hinv : ∀ i, f ∘ R i = id) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (hcov : (⋃ i, Set.range (R i)) = Set.univ)
    (hfg : ∀ u, ‖f u - g u‖ ≤ δ) (x : X) : X :=
  x + conjSeq hinv hc0 hc1 hLip hcov hfg x 0

private lemma norm_conjMap_sub_le {X ι : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    [CompleteSpace X] {f g : X → X} {R : ι → X → X} {c δ : ℝ}
    (hinv : ∀ i, f ∘ R i = id) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (hcov : (⋃ i, Set.range (R i)) = Set.univ) (hδ : 0 ≤ δ)
    (hfg : ∀ u, ‖f u - g u‖ ≤ δ) (x : X) :
    ‖conjMap hinv hc0 hc1 hLip hcov hfg x - x‖ ≤ c * δ := by
  dsimp only [conjMap]
  rw [add_sub_cancel_left]
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ 0).trans
    (norm_conjSeq_le hinv hc0 hc1 hLip hcov hδ hfg x)

private lemma f_conjMap_eq {X ι : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    [CompleteSpace X] {f g : X → X} {R : ι → X → X} {c δ : ℝ}
    (hinv : ∀ i, f ∘ R i = id) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (hcov : (⋃ i, Set.range (R i)) = Set.univ)
    (hfg : ∀ u, ‖f u - g u‖ ≤ δ) (x : X) :
    f (conjMap hinv hc0 hc1 hLip hcov hfg x) =
      conjMap hinv hc0 hc1 hLip hcov hfg (g x) := by
  let z := conjSeq hinv hc0 hc1 hLip hcov hfg
  have hshift : shiftLp (z x) = z (g x) := conjSeq_unique hinv hc0 hc1 hLip hcov hfg (g x)
    (shiftLp (z x)) fun n ↦ by
    simpa only [shiftLp_apply, ← Function.iterate_succ_apply] using
      conjSeq_spec hinv hc0 hc1 hLip hcov hfg x (n + 1)
  have hz0 : z (g x) 0 = z x 1 := by rw [← hshift, shiftLp_apply]
  dsimp only [conjMap]
  change f (x + z x 0) = g x + z (g x) 0
  have hspec0 : R (coverIdx hcov x) (g x + z x 1) = x + z x 0 := by
    simpa only [zero_add, Function.iterate_zero_apply, Function.iterate_one] using
      conjSeq_spec hinv hc0 hc1 hLip hcov hfg x 0
  rw [hz0]
  dsimp only [z]
  rw [← hspec0]
  exact congr_fun (hinv (coverIdx hcov x)) _

private lemma iterate_f_conjMap {X ι : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    [CompleteSpace X] {f g : X → X} {R : ι → X → X} {c δ : ℝ}
    (hinv : ∀ i, f ∘ R i = id) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (hcov : (⋃ i, Set.range (R i)) = Set.univ)
    (hfg : ∀ u, ‖f u - g u‖ ≤ δ) (x : X) (n : ℕ) :
    f^[n] (conjMap hinv hc0 hc1 hLip hcov hfg x) =
      g^[n] x + conjSeq hinv hc0 hc1 hLip hcov hfg x n := by
  dsimp only [conjMap]
  simpa only [Function.iterate_zero_apply] using
    iterate_add_fixedPoint hinv (x := fun m ↦ g^[m] x)
      (z := ⇑(conjSeq hinv hc0 hc1 hLip hcov hfg x))
      (conjSeq_spec hinv hc0 hc1 hLip hcov hfg x) n

private lemma continuous_conjMap {X ι : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    [CompleteSpace X] {f g : X → X} {R : ι → X → X} {c δ : ℝ}
    (hg : Continuous g) (hinv : ∀ i, f ∘ R i = id) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (hcov : (⋃ i, Set.range (R i)) = Set.univ) (hopen : ∀ i, IsOpen (Set.range (R i)))
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.range (R i)))
    (hδ : 0 ≤ δ) (hfg : ∀ u, ‖f u - g u‖ ≤ δ) :
    Continuous (conjMap hinv hc0 hc1 hLip hcov hfg) := by
  let z := conjSeq hinv hc0 hc1 hLip hcov hfg
  let h := conjMap hinv hc0 hc1 hLip hcov hfg
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  have htend : Tendsto (fun k : ℕ ↦ c ^ (k + 1) * (c * δ)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp
      (tendsto_add_atTop_nat 1)).mul_const (c * δ)
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  have hmem : ∀ m ∈ Finset.range (k + 1),
      ∀ᶠ x' in 𝓝 x, g^[m] x' ∈ Set.range (R (coverIdx hcov (g^[m] x))) := fun m _ ↦
    (hg.iterate m).continuousAt.preimage_mem_nhds
      ((hopen _).mem_nhds (coverIdx_mem hcov (g^[m] x)))
  have hdist : ∀ m ∈ Finset.range (k + 2),
      ∀ᶠ x' in 𝓝 x, dist (g^[m] x') (g^[m] x) < ε := fun m _ ↦
    (hg.iterate m).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  filter_upwards [(Filter.eventually_all_finset _).mpr hmem,
    (Filter.eventually_all_finset _).mpr hdist] with x' hx1 hx2
  have hidx : ∀ m ≤ k, coverIdx hcov (g^[m] x') = coverIdx hcov (g^[m] x) := fun m hm ↦
    coverIdx_eq_of_mem hcov hdisj (hx1 m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
  have hgdist : ∀ m ≤ k + 1, ‖g^[m] x - g^[m] x'‖ < ε := fun m hm ↦ by
    rw [← dist_eq_norm, dist_comm]
    exact hx2 m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  let d : ℕ → ℝ := fun m ↦ ‖z x m - z x' m‖
  have hstep : ∀ m ≤ k, d m < ε ∨ d m ≤ c * d (m + 1) := fun m hm ↦ by
    have hsp := conjSeq_spec hinv hc0 hc1 hLip hcov hfg x m
    have hsp' := conjSeq_spec hinv hc0 hc1 hLip hcov hfg x' m
    rw [hidx m hm] at hsp'
    have hsub : z x m - z x' m =
        (R (coverIdx hcov (g^[m] x)) (g^[m + 1] x + z x (m + 1)) -
          R (coverIdx hcov (g^[m] x)) (g^[m + 1] x' + z x' (m + 1))) -
        (g^[m] x - g^[m] x') := by
      have heq1 : z x m =
          R (coverIdx hcov (g^[m] x)) (g^[m + 1] x + z x (m + 1)) - g^[m] x :=
        eq_sub_of_add_eq' hsp.symm
      have heq2 : z x' m =
          R (coverIdx hcov (g^[m] x)) (g^[m + 1] x' + z x' (m + 1)) - g^[m] x' :=
        eq_sub_of_add_eq' hsp'.symm
      rw [heq1, heq2]; abel
    have hle1 : d m ≤ max
        (max (c * ‖g^[m + 1] x - g^[m + 1] x'‖) (c * d (m + 1))) ‖g^[m] x - g^[m] x'‖ := by
      change ‖z x m - z x' m‖ ≤ _
      rw [hsub]
      refine (ultra_norm_sub_le_max _ _).trans (max_le_max ?_ le_rfl)
      refine (hLip _ _ _).trans ?_
      rw [show (g^[m + 1] x + z x (m + 1)) - (g^[m + 1] x' + z x' (m + 1)) =
          (g^[m + 1] x - g^[m + 1] x') + (z x (m + 1) - z x' (m + 1)) by abel]
      refine (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) hc0).trans_eq ?_
      exact mul_max_of_nonneg _ _ hc0
    have hgm : ‖g^[m] x - g^[m] x'‖ < ε := hgdist m (Nat.le_succ_of_le hm)
    have hgm1 : c * ‖g^[m + 1] x - g^[m + 1] x'‖ < ε :=
      (mul_le_of_le_one_left (norm_nonneg _) hc1.le).trans_lt (hgdist (m + 1) (Nat.succ_le_succ hm))
    rcases le_max_iff.mp hle1 with hleft | hright
    · rcases le_max_iff.mp hleft with h1 | h2
      · exact .inl (h1.trans_lt hgm1)
      · exact .inr h2
    · exact .inl (hright.trans_lt hgm)
  have hind : ∀ r ≤ k + 1, d (k + 1 - r) < ε ∨ d (k + 1 - r) ≤ c ^ r * d (k + 1) := by
    intro r hr
    induction r with
    | zero => exact .inr (by simp)
    | succ r ih =>
      have hr' : r ≤ k + 1 := Nat.le_of_succ_le hr
      have hm : k + 1 - (r + 1) ≤ k := by omega
      have hm1 : k + 1 - (r + 1) + 1 = k + 1 - r := by omega
      rcases hstep (k + 1 - (r + 1)) hm with hlt | hle
      · exact .inl hlt
      · rw [hm1] at hle
        rcases ih hr' with hlt' | hle'
        · exact .inl (hle.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hc1.le).trans_lt hlt'))
        · exact .inr (hle.trans ((mul_le_mul_of_nonneg_left hle' hc0).trans_eq
            (by rw [← mul_assoc, pow_succ'])))
  have hd0 : d 0 < ε := by
    have hfin := hind (k + 1) le_rfl
    rw [Nat.sub_self] at hfin
    rcases hfin with hlt | hle
    · exact hlt
    · have hdk1 : d (k + 1) ≤ c * δ := by
        change ‖z x (k + 1) - z x' (k + 1)‖ ≤ c * δ
        refine (ultra_norm_sub_le_max _ _).trans (max_le ?_ ?_)
        · exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ (k + 1)).trans
            (norm_conjSeq_le hinv hc0 hc1 hLip hcov hδ hfg x)
        · exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ (k + 1)).trans
            (norm_conjSeq_le hinv hc0 hc1 hLip hcov hδ hfg x')
      exact (hle.trans (mul_le_mul_of_nonneg_left hdk1 (pow_nonneg hc0 _))).trans_lt hk
  rw [dist_eq_norm, norm_sub_rev]
  change ‖h x - h x'‖ < ε
  have hhsub : h x - h x' = (x - x') + (z x 0 - z x' 0) := by
    dsimp only [h, conjMap]; abel
  rw [hhsub]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt (by simpa using hgdist 0 (by omega)) hd0)

private lemma conjMap_comp_eq_id {X ι : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    [CompleteSpace X] {f g : X → X} {R R' : ι → X → X} {c δ : ℝ}
    (hinv : ∀ i, f ∘ R i = id) (hinv' : ∀ i, g ∘ R' i = id)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (hLip' : ∀ i x y, ‖R' i x - R' i y‖ ≤ c * ‖x - y‖)
    (hcov : (⋃ i, Set.range (R i)) = Set.univ)
    (hcov' : (⋃ i, Set.range (R' i)) = Set.univ)
    (hdisj' : Pairwise (Disjoint on fun i ↦ Set.range (R' i)))
    (hrange : ∀ i, Set.range (R' i) = Set.range (R i))
    (hfg : ∀ u, ‖f u - g u‖ ≤ δ) (hgf : ∀ u, ‖g u - f u‖ ≤ δ) (x : X) :
    conjMap hinv' hc0 hc1 hLip' hcov' hgf (conjMap hinv hc0 hc1 hLip hcov hfg x) = x := by
  let z := conjSeq hinv hc0 hc1 hLip hcov hfg
  let h := conjMap hinv hc0 hc1 hLip hcov hfg
  let z' := conjSeq hinv' hc0 hc1 hLip' hcov' hgf
  let h' := conjMap hinv' hc0 hc1 hLip' hcov' hgf
  have hz' : -z x = z' (h x) := conjSeq_unique hinv' hc0 hc1 hLip' hcov' hgf (h x) (-z x)
    fun n ↦ by
    have hf_iter : ∀ m, f^[m] (h x) = g^[m] x + z x m :=
      iterate_f_conjMap hinv hc0 hc1 hLip hcov hfg x
    have hf_mem : f^[n] (h x) ∈ Set.range (R' (coverIdx hcov (g^[n] x))) := by
      rw [hrange, hf_iter n, ← conjSeq_spec hinv hc0 hc1 hLip hcov hfg x n]
      exact Set.mem_range_self _
    have hidx' : coverIdx hcov' (f^[n] (h x)) = coverIdx hcov (g^[n] x) :=
      coverIdx_eq_of_mem hcov' hdisj' hf_mem
    have hg_mem : g^[n] x ∈ Set.range (R' (coverIdx hcov (g^[n] x))) := by
      rw [hrange]
      exact coverIdx_mem hcov (g^[n] x)
    obtain ⟨w, hw⟩ := hg_mem
    have hgw : g (R' (coverIdx hcov (g^[n] x)) w) = w :=
      congr_fun (hinv' (coverIdx hcov (g^[n] x))) w
    have hRw : R' (coverIdx hcov (g^[n] x)) (g^[n + 1] x) = g^[n] x := by
      rw [Function.iterate_succ_apply']
      conv_lhs => arg 2; arg 1; rw [← hw]
      rw [hgw, hw]
    rw [hidx']
    simp only [lp.coeFn_neg, Pi.neg_apply, hf_iter, add_neg_cancel_right, hRw]
  have h1 : z' (h x) 0 = -z x 0 := by
    rw [← hz', lp.coeFn_neg, Pi.neg_apply]
  change h' (h x) = x
  dsimp only [h', h, conjMap]
  change x + z x 0 + z' (h x) 0 = x
  rw [h1]
  abel

/-- Conjugacy of a map and its $\delta$-Lipschitz perturbation: under uniform contraction rate
$c \in [0, 1)$ across a family of right inverses, if $\delta > 0$ satisfies $\delta c < 1$
and $\varphi \in \mathrm{Lip}_\delta(X)$, then there exists a homeomorphism $h : X \simeq_t X$
conjugating $f$ to $f + \varphi$ with $\|h(x) - x\| \le c \delta$ and
$\|h^{-1}(y) - y\| \le c \delta$. -/
theorem claim_1_2_conjugacy {X ι : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    [CompleteSpace X] {f φ : X → X} {R : ι → X → X} {c δ : ℝ}
    (hf : Continuous f) (hinv : ∀ i, f ∘ R i = id)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (hcov : (⋃ i, Set.range (R i)) = Set.univ) (hopen : ∀ i, IsOpen (Set.range (R i)))
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.range (R i)))
    (hδ0 : 0 < δ) (hδc : δ * c < 1) (hφ : IsDeltaLipschitz φ δ) :
    ∃ h : X ≃ₜ X, (∀ x, ‖h x - x‖ ≤ c * δ) ∧ (∀ y, ‖h.symm y - y‖ ≤ c * δ) ∧
      ∀ x, f (h x) = h (f x + φ x) := by
  let g : X → X := f + φ
  have hg : Continuous g := hf.add hφ.continuous
  have hfg : ∀ u, ‖f u - g u‖ ≤ δ := fun u ↦ by
    change ‖f u - (f u + φ u)‖ ≤ δ
    simpa only [sub_add_cancel_left, norm_neg] using (isDeltaLipschitz_iff.mp hφ).2 u
  have hgf : ∀ u, ‖g u - f u‖ ≤ δ := fun u ↦ by rw [norm_sub_rev]; exact hfg u
  have hex : ∀ i, ∃ R' : X → X, g ∘ R' = id ∧ Set.range R' = Set.range (R i) ∧
      ∀ y₁ y₂, ‖R' y₁ - R' y₂‖ ≤ c * ‖y₁ - y₂‖ := fun i ↦ by
    obtain ⟨eH, h1, h2, h3, _⟩ :=
      exists_rightInverse_add_perturbation_core (hinv i) hc0 (hLip i) hδ0 hδc hφ
    exact ⟨R i ∘ eH.symm, h1, h2, h3⟩
  choose R' hinv' hrange hLip' using hex
  have hcov' : (⋃ i, Set.range (R' i)) = Set.univ := by
    simp_rw [hrange]; exact hcov
  have hopen' : ∀ i, IsOpen (Set.range (R' i)) := fun i ↦ by
    rw [hrange i]; exact hopen i
  have hdisj' : Pairwise (Disjoint on fun i ↦ Set.range (R' i)) := fun i j hij ↦ by
    dsimp only [Function.onFun]
    rw [hrange i, hrange j]; exact hdisj hij
  let hFun := conjMap hinv hc0 hc1 hLip hcov hfg
  let hInv := conjMap hinv' hc0 hc1 hLip' hcov' hgf
  have hleft : Function.LeftInverse hInv hFun := fun x ↦
    conjMap_comp_eq_id hinv hinv' hc0 hc1 hLip hLip' hcov hcov' hdisj' hrange hfg hgf x
  have hright : Function.RightInverse hInv hFun := fun y ↦
    conjMap_comp_eq_id hinv' hinv hc0 hc1 hLip' hLip hcov' hcov hdisj
      (fun i ↦ (hrange i).symm) hgf hfg y
  let hEquiv : X ≃ X := ⟨hFun, hInv, hleft, hright⟩
  let hHomeo : X ≃ₜ X :=
    { toEquiv := hEquiv
      continuous_toFun :=
        continuous_conjMap hg hinv hc0 hc1 hLip hcov hopen hdisj hδ0.le hfg
      continuous_invFun :=
        continuous_conjMap hf hinv' hc0 hc1 hLip' hcov' hopen' hdisj' hδ0.le hgf }
  refine ⟨hHomeo, fun x ↦ norm_conjMap_sub_le hinv hc0 hc1 hLip hcov hδ0.le hfg x,
    fun y ↦ norm_conjMap_sub_le hinv' hc0 hc1 hLip' hcov' hδ0.le hgf y,
    fun x ↦ f_conjMap_eq hinv hc0 hc1 hLip hcov hfg x⟩

private lemma isStronglyLipschitzStructurallyStable_and_isTopologicallyStable_uniform
    {X ι : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] [CompleteSpace X]
    {f : X → X} {R : ι → X → X} {c : ℝ}
    (hf : Continuous f) (hinv : ∀ i, f ∘ R i = id)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hLip : ∀ i x y, ‖R i x - R i y‖ ≤ c * ‖x - y‖)
    (hcov : (⋃ i, Set.range (R i)) = Set.univ) (hopen : ∀ i, IsOpen (Set.range (R i)))
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.range (R i))) :
    IsStronglyLipschitzStructurallyStable f ∧ IsTopologicallyStable f := by
  rw [isStronglyLipschitzStructurallyStable_iff, isTopologicallyStable_iff]
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · let δ := min ε 1
    have hδ0 : 0 < δ := lt_min hε zero_lt_one
    have hδc : δ * c < 1 :=
      (mul_le_of_le_one_left hc0 (min_le_right ε 1)).trans_lt hc1
    refine ⟨δ, hδ0, fun φ hφ ↦ ?_⟩
    obtain ⟨h, hdist, -, hconj⟩ :=
      claim_1_2_conjugacy hf hinv hc0 hc1 hLip hcov hopen hdisj hδ0 hδc hφ
    refine ⟨h, fun x ↦ (hdist x).trans ?_, hconj⟩
    exact (mul_le_of_le_one_left hδ0.le hc1.le).trans (min_le_left ε 1)
  · refine ⟨ε, hε, fun g hg hfg ↦ ?_⟩
    refine ⟨conjMap hinv hc0 hc1 hLip hcov hfg,
      continuous_conjMap hg hinv hc0 hc1 hLip hcov hopen hdisj hε.le hfg,
      fun x ↦ (norm_conjMap_sub_le hinv hc0 hc1 hLip hcov hε.le hfg x).trans
        (mul_le_of_le_one_left hε.le hc1.le),
      fun x ↦ f_conjMap_eq hinv hc0 hc1 hLip hcov hfg x⟩

/-- Strong Lipschitz structural stability and topological stability on $\mathbb{Z}_p$ for a
continuous map admitting an open, pairwise-disjoint, covering family of contracting right
inverses. -/
theorem stronglyLipschitz_and_topStable_of_rightInverses_padicInt
    {p : ℕ} [Fact p.Prime] {ι : Type*} {f : ℤ_[p] → ℤ_[p]} {R : ι → ℤ_[p] → ℤ_[p]}
    (hf : Continuous f) (hinv : ∀ i, f ∘ R i = id) (hcontr : ∀ i, IsContraction (R i))
    (hcov : (⋃ i, Set.range (R i)) = Set.univ) (hopen : ∀ i, IsOpen (Set.range (R i)))
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.range (R i))) :
    IsStronglyLipschitzStructurallyStable f ∧ IsTopologicallyStable f := by
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast Fact.out (p := p.Prime) |>.one_lt
  exact isStronglyLipschitzStructurallyStable_and_isTopologicallyStable_uniform hf hinv
    (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hp_gt)
    (fun i x y ↦ norm_sub_le_inv_p_mul_of_isContraction_padicInt (hcontr i) x y)
    hcov hopen hdisj

/-- Strong Lipschitz structural stability and topological stability on $\mathbb{Q}_p$ for a
continuous map admitting an open, pairwise-disjoint, covering family of contracting right
inverses. -/
theorem stronglyLipschitz_and_topStable_of_rightInverses_padic
    {p : ℕ} [Fact p.Prime] {ι : Type*} {f : ℚ_[p] → ℚ_[p]} {R : ι → ℚ_[p] → ℚ_[p]}
    (hf : Continuous f) (hinv : ∀ i, f ∘ R i = id) (hcontr : ∀ i, IsContraction (R i))
    (hcov : (⋃ i, Set.range (R i)) = Set.univ) (hopen : ∀ i, IsOpen (Set.range (R i)))
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.range (R i))) :
    IsStronglyLipschitzStructurallyStable f ∧ IsTopologicallyStable f := by
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast Fact.out (p := p.Prime) |>.one_lt
  exact isStronglyLipschitzStructurallyStable_and_isTopologicallyStable_uniform hf hinv
    (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hp_gt)
    (fun i x y ↦ norm_sub_le_inv_p_mul_of_isContraction_padic (hcontr i) x y)
    hcov hopen hdisj

/-- Dilations in $\mathbb{Z}_p$: a continuous map admitting a covering family of contracting
right inverses has positive shadowing, and if the ranges of the right inverses are open and
pairwise disjoint, then it is strongly Lipschitz structurally stable and topologically stable. -/
theorem theorem1_dilations_padicInt {p : ℕ} [Fact p.Prime] {ι : Type*}
    {f : ℤ_[p] → ℤ_[p]} {R : ι → ℤ_[p] → ℤ_[p]}
    (hf : Continuous f) (hinv : ∀ i, f ∘ R i = id) (hcontr : ∀ i, IsContraction (R i))
    (hcov : (⋃ i, Set.range (R i)) = Set.univ) :
    HasShadowing f ∧
      ((∀ i, IsOpen (Set.range (R i))) →
        Pairwise (Disjoint on fun i ↦ Set.range (R i)) →
        IsStronglyLipschitzStructurallyStable f ∧ IsTopologicallyStable f) :=
  ⟨hasShadowing_of_rightInverses_padicInt hinv hcontr hcov, fun hopen hdisj ↦
    stronglyLipschitz_and_topStable_of_rightInverses_padicInt
      hf hinv hcontr hcov hopen hdisj⟩

/-- Dilations in $\mathbb{Q}_p$: a continuous map admitting a covering family of contracting
right inverses has positive shadowing, and if the ranges of the right inverses are open and
pairwise disjoint, then it is strongly Lipschitz structurally stable and topologically stable. -/
theorem theorem1_dilations_padic {p : ℕ} [Fact p.Prime] {ι : Type*}
    {f : ℚ_[p] → ℚ_[p]} {R : ι → ℚ_[p] → ℚ_[p]}
    (hf : Continuous f) (hinv : ∀ i, f ∘ R i = id) (hcontr : ∀ i, IsContraction (R i))
    (hcov : (⋃ i, Set.range (R i)) = Set.univ) :
    HasShadowing f ∧
      ((∀ i, IsOpen (Set.range (R i))) →
        Pairwise (Disjoint on fun i ↦ Set.range (R i)) →
        IsStronglyLipschitzStructurallyStable f ∧ IsTopologicallyStable f) :=
  ⟨hasShadowing_of_rightInverses_padic hinv hcontr hcov, fun hopen hdisj ↦
    stronglyLipschitz_and_topStable_of_rightInverses_padic
      hf hinv hcontr hcov hopen hdisj⟩

end ShadowingAndStability

/-! ### Locally scaling maps on $\mathbb{Z}_p$ -/

section LocallyScaling

private lemma isometry_surjective_of_compactSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    {w : X → X} (hw : Isometry w) : Function.Surjective w := by
  intro y
  by_contra hy
  have hopen : IsOpen (Set.range w)ᶜ := (isCompact_range hw.continuous).isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen y hy
  have hw_iter_iso : ∀ m : ℕ, Isometry (w^[m]) := fun m ↦ by
    induction m with
    | zero => exact isometry_id
    | succ m ih => rw [Function.iterate_succ']; exact hw.comp ih
  have hsep : ∀ m n : ℕ, m < n → ε ≤ dist (w^[m] y) (w^[n] y) := fun m n hmn ↦ by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
    have hiter : w^[n] y = w^[m] (w^[k + 1] y) := by
      rw [hk, Nat.add_assoc, Function.iterate_add_apply]
    rw [hiter, (hw_iter_iso m).dist_eq, dist_comm]
    by_contra! hlt
    have hmem : w^[k + 1] y ∈ (Set.range w)ᶜ := hball (Metric.mem_ball.mpr hlt)
    rw [Function.iterate_succ_apply'] at hmem
    exact hmem (Set.mem_range_self _)
  obtain ⟨z, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq (fun n ↦ w^[n] y)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq ε hε
  exact (hsep (φ N) (φ (N + 1)) (hφ_mono (Nat.lt_succ_self N))).not_gt
    (hN N le_rfl (N + 1) (Nat.le_succ N))

private lemma iterate_digitShift_natCast_add_pow_mul {p : ℕ} [hp : Fact p.Prime]
    {k a : ℕ} (ha : a < p ^ k) (y : ℤ_[p]) :
    (PadicInt.digitShift (p := p))^[k] ((a : ℤ_[p]) + (p : ℤ_[p]) ^ k * y) = y := by
  let z : ℤ_[p] := (a : ℤ_[p]) + (p : ℤ_[p]) ^ k * y
  have hnorm : ‖z - (a : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    change ‖(a : ℤ_[p]) + (p : ℤ_[p]) ^ k * y - (a : ℤ_[p])‖ ≤ _
    rw [add_sub_cancel_left, norm_mul, norm_pow, PadicInt.norm_p, inv_pow, ← zpow_natCast,
      ← zpow_neg]
    exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _) (PadicInt.norm_le_one y)
  have happr : z.appr k = a := (PadicInt.appr_eq_iff_norm_sub_le z ha).mpr hnorm
  have heq := PadicInt.eq_appr_add_pow_mul_iterate_digitShift z k
  rw [happr] at heq
  have hp0 : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  exact mul_left_cancel₀ hp0 (add_left_cancel (a := (a : ℤ_[p])) (heq.symm.trans rfl))

/-- Furno's representation of $(p^{-k}, p^k)$-locally scaling maps: every $(p^{-k},
p^k)$-locally scaling map $f : \mathbb{Z}_p \to \mathbb{Z}_p$ ($k \ge 1$) factors as
$f = \sigma^k \circ w$ for a bijective isometry $w : \mathbb{Z}_p \simeq_i \mathbb{Z}_p$. -/
theorem exists_isometryEquiv_locallyScaling {p : ℕ} [hp : Fact p.Prime] {k : ℕ}
    {f : ℤ_[p] → ℤ_[p]} (hf : IsLocallyScaling k k f) :
    ∃ w : ℤ_[p] ≃ᵢ ℤ_[p], f = (PadicInt.digitShift (p := p))^[k] ∘ w := by
  obtain ⟨_, _, hscale⟩ := isLocallyScaling_iff.mp hf
  let wFun : ℤ_[p] → ℤ_[p] := fun x ↦ (x.appr k : ℤ_[p]) + (p : ℤ_[p]) ^ k * f x
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hnorm_pow : ‖(p : ℤ_[p]) ^ k‖ = (p : ℝ) ^ (-(k : ℤ)) := by
    rw [norm_pow, PadicInt.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hw_norm : ∀ x y : ℤ_[p], ‖wFun x - wFun y‖ = ‖x - y‖ := fun x y ↦ by
    by_cases hxy : ‖x - y‖ ≤ (p : ℝ) ^ (-(k : ℤ))
    · have hy_appr : y.appr k = x.appr k := by
        refine (PadicInt.appr_eq_iff_norm_sub_le y (x.appr_lt k)).mpr ?_
        rw [show y - (x.appr k : ℤ_[p]) = (y - x) + (x - (x.appr k : ℤ_[p])) by abel]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · simpa only [norm_sub_rev] using hxy
        · exact PadicInt.norm_sub_appr_le x k
      have hsub : wFun x - wFun y = (p : ℤ_[p]) ^ k * (f x - f y) := by
        dsimp only [wFun]; rw [hy_appr]; ring
      rw [hsub, norm_mul, hnorm_pow, hscale x y hxy, ← mul_assoc, zpow_neg,
        inv_mul_cancel₀ (zpow_ne_zero _ hp_pos.ne'), one_mul]
    · push Not at hxy
      have herr_le : ‖(x - (x.appr k : ℤ_[p])) - (y - (y.appr k : ℤ_[p]))‖ ≤
          (p : ℝ) ^ (-(k : ℤ)) :=
        (ultra_norm_sub_le_max _ _).trans
          (max_le (PadicInt.norm_sub_appr_le x k) (PadicInt.norm_sub_appr_le y k))
      have herr_lt : ‖(x - (x.appr k : ℤ_[p])) - (y - (y.appr k : ℤ_[p]))‖ < ‖x - y‖ :=
        herr_le.trans_lt hxy
      have happr_eq : ((x.appr k : ℤ_[p]) - (y.appr k : ℤ_[p])) =
          (x - y) - ((x - (x.appr k : ℤ_[p])) - (y - (y.appr k : ℤ_[p]))) := by abel
      have happr_norm : ‖(x.appr k : ℤ_[p]) - (y.appr k : ℤ_[p])‖ = ‖x - y‖ := by
        have hne : ‖x - y‖ ≠ ‖-((x - (x.appr k : ℤ_[p])) - (y - (y.appr k : ℤ_[p])))‖ := by
          rw [norm_neg]; exact herr_lt.ne'
        have hle : ‖-((x - (x.appr k : ℤ_[p])) - (y - (y.appr k : ℤ_[p])))‖ ≤ ‖x - y‖ := by
          rw [norm_neg]; exact herr_lt.le
        rw [happr_eq, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne,
          max_eq_left hle]
      have htail_lt :
          ‖(p : ℤ_[p]) ^ k * (f x - f y)‖ < ‖(x.appr k : ℤ_[p]) - (y.appr k : ℤ_[p])‖ := by
        rw [happr_norm, norm_mul, hnorm_pow]
        exact (mul_le_of_le_one_right (zpow_nonneg hp_pos.le _) (PadicInt.norm_le_one _)).trans_lt
          hxy
      have hsub : wFun x - wFun y =
          ((x.appr k : ℤ_[p]) - (y.appr k : ℤ_[p])) + (p : ℤ_[p]) ^ k * (f x - f y) := by
        dsimp only [wFun]; ring
      rw [hsub, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm htail_lt.ne',
        max_eq_left htail_lt.le, happr_norm]
  have hw_iso : Isometry wFun := isometry_iff_dist_eq.mpr fun x y ↦ by
    simpa only [dist_eq_norm] using hw_norm x y
  have hw_surj : Function.Surjective wFun := isometry_surjective_of_compactSpace hw_iso
  let w : ℤ_[p] ≃ᵢ ℤ_[p] :=
    { toEquiv := Equiv.ofBijective wFun ⟨hw_iso.injective, hw_surj⟩
      isometry_toFun := hw_iso }
  refine ⟨w, funext fun x ↦ ?_⟩
  exact (iterate_digitShift_natCast_add_pow_mul (x.appr_lt k) (f x)).symm

/-- Every $(p^{-k}, p^k)$-locally scaling map $f : \mathbb{Z}_p \to \mathbb{Z}_p$ ($k \ge 1$)
has positive shadowing, is strongly Lipschitz structurally stable, and is topologically stable. -/
theorem locallyScaling_shadowing_and_stability {p : ℕ} [hp : Fact p.Prime] {k : ℕ}
    {f : ℤ_[p] → ℤ_[p]} (hf : IsLocallyScaling k k f) :
    HasShadowing f ∧ IsStronglyLipschitzStructurallyStable f ∧ IsTopologicallyStable f := by
  obtain ⟨hk1, -, -⟩ := isLocallyScaling_iff.mp hf
  obtain ⟨w, hfw⟩ := exists_isometryEquiv_locallyScaling hf
  have hcont : Continuous f := by
    rw [hfw]
    exact (PadicInt.continuous_digitShift.iterate k).comp w.continuous
  let R : Fin (p ^ k) → ℤ_[p] → ℤ_[p] := fun a x ↦ w.symm ((a.val : ℤ_[p]) + (p : ℤ_[p]) ^ k * x)
  have hinv : ∀ a, f ∘ R a = id := fun a ↦ funext fun x ↦ by
    dsimp only [Function.comp_def, R, id_eq]
    rw [hfw]
    dsimp only [Function.comp_def]
    rw [w.apply_symm_apply]
    exact iterate_digitShift_natCast_add_pow_mul a.isLt x
  have hcontr : ∀ a, IsContraction (R a) := fun a ↦ by
    have hp_gt : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    refine isContraction_iff.mpr
      ⟨(p : ℝ) ^ (-(k : ℤ)), zpow_nonneg (by linarith) _, ?_, fun x y ↦ ?_⟩
    · rw [zpow_neg, zpow_natCast]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp_gt (by omega))
    · rw [← dist_eq_norm, show dist (R a x) (R a y) =
          dist ((a.val : ℤ_[p]) + (p : ℤ_[p]) ^ k * x) ((a.val : ℤ_[p]) + (p : ℤ_[p]) ^ k * y)
          from w.symm.dist_eq _ _]
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_pow, PadicInt.norm_p,
        inv_pow, ← zpow_natCast, ← zpow_neg]
  have hrange :
      ∀ a : Fin (p ^ k), Set.range (R a) = (fun y : ℤ_[p] ↦ (w y).appr k) ⁻¹' {a.val} := by
    intro a
    ext y
    simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, R]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, rfl⟩
      rw [w.apply_symm_apply]
      refine (PadicInt.appr_eq_iff_norm_sub_le _ a.isLt).mpr ?_
      rw [add_sub_cancel_left, norm_mul, norm_pow, PadicInt.norm_p, inv_pow, ← zpow_natCast,
        ← zpow_neg]
      exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _) (PadicInt.norm_le_one x)
    · refine ⟨(PadicInt.digitShift (p := p))^[k] (w y), w.injective ?_⟩
      rw [w.apply_symm_apply, ← hy]
      exact (PadicInt.eq_appr_add_pow_mul_iterate_digitShift (w y) k).symm
  have hcov : (⋃ a, Set.range (R a)) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨⟨(w y).appr k, (w y).appr_lt k⟩, ?_⟩
    rw [hrange]
    rfl
  have hopen : ∀ a, IsOpen (Set.range (R a)) := fun a ↦ by
    rw [hrange a]
    exact (isOpen_discrete {a.val}).preimage ((PadicInt.continuous_appr k).comp w.continuous)
  have hdisj : Pairwise (Disjoint on fun a ↦ Set.range (R a)) := fun a b hab ↦ by
    dsimp only [Function.onFun]
    rw [hrange a, hrange b, Set.disjoint_left]
    intro y hya hyb
    exact hab (Fin.ext (hya.symm.trans hyb))
  obtain ⟨hshad, hstab⟩ := theorem1_dilations_padicInt hcont hinv hcontr hcov
  exact ⟨hshad, hstab hopen hdisj⟩

end LocallyScaling

end Dynamics.PadicNonInvertible
