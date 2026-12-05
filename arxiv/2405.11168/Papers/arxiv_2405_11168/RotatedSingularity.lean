module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alphonse Finel, "A fast and robust discrete
   FFT-based solver for computational homogenization", arXiv:2405.11168,
   https://arxiv.org/abs/2405.11168v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11168.RotatedGreen

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Voigt Singular Sets, Cyclic Symmetry, $(\pi,\pi,\pi)$ Discontinuity, and Integral Scaling

Voigt singularity classification along $L_{100}, L_{010}, L_{001}$, cyclic coordinate symmetry,
$(\pi,\pi,\pi)$ discontinuity, and real-space integral scaling from Appendix B (`sec:appendixB`)
of Finel (`arXiv:2405.11168`).

## Source correspondence
* `main.tex` (`arXiv:2405.11168`), Section `\ref{sec:appendixB}`:
  Eqs. `\eqref{eq:De}`–`\eqref{eq:G_ij_theta}`, `\eqref{eq:G_ij_theta_phi}`, and
  `\eqref{eq:G_ij_r_continuous}`.

## Formalization Notes
* Appendix B (`main.tex:1384, 1414–1450`): non-analyticity along $L_{100}, L_{010}, L_{001}$ and at
  $(\pi, \pi, \pi)$ fails on the 6 disjoint-index Voigt pairs `disjointVoigtPairs`
  (`12, 13, 23, 14, 25, 36`) when $C_{12} + C_{44} = 0$ under Born stability (see
  `exists_tendsto_rotStrainGreen_of_add_eq_zero` and
  `auxeticCubicTensor_rotStrainGreen_counterexample` in `ErrataAndWitnesses.lean`).
-/

public section
namespace Papers.arxiv_2405_11168
open Matrix
open scoped BigOperators

/-! ### 5. Voigt Classification $S_{100}, S_{010}, S_{001}$ and Cyclic Symmetry -/
section VoigtClassification

/-- All 21 unordered symmetric Voigt index pairs `(I, J)` with `I ≤ J` on `Fin 6`. -/
def voigtUpperPairs : Finset (Fin 6 × Fin 6) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
theorem voigtUpperPairs_def :
    voigtUpperPairs = Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ p.1 ≤ p.2 := by rfl
@[simp, grind =] theorem mem_voigtUpperPairs_iff {p : Fin 6 × Fin 6} :
    p ∈ voigtUpperPairs ↔ p.1 ≤ p.2 := by simp [voigtUpperPairs_def]
/-- Singular Voigt index set $S_{100}$ (Eq. `eq:De`). -/
def S100 : Finset (Fin 6 × Fin 6) :=
  {(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3), (4, 4), (4, 5), (5, 5)}
/-- Singular Voigt index set $S_{010}$. -/
def S010 : Finset (Fin 6 × Fin 6) :=
  {(0, 0), (0, 2), (0, 4), (2, 2), (2, 4), (3, 3), (3, 5), (4, 4), (5, 5)}
/-- Singular Voigt index set $S_{001}$. -/
def S001 : Finset (Fin 6 × Fin 6) :=
  {(0, 0), (0, 1), (0, 5), (1, 1), (1, 5), (3, 3), (3, 4), (4, 4), (5, 5)}
theorem S100_def :
    S100 = {(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3), (4, 4), (4, 5), (5, 5)} := by rfl
theorem S010_def :
    S010 = {(0, 0), (0, 2), (0, 4), (2, 2), (2, 4), (3, 3), (3, 5), (4, 4), (5, 5)} := by rfl
theorem S001_def :
    S001 = {(0, 0), (0, 1), (0, 5), (1, 1), (1, 5), (3, 3), (3, 4), (4, 4), (5, 5)} := by rfl
theorem card_voigtUpperPairs : voigtUpperPairs.card = 21 := by rw [voigtUpperPairs_def]; decide
theorem card_S100 : S100.card = 9 := by rw [S100_def]; decide
theorem card_S010 : S010.card = 9 := by rw [S010_def]; decide
theorem card_S001 : S001.card = 9 := by rw [S001_def]; decide
/-- Complement of $S_{100} \cup S_{010} \cup S_{001}$ among the 21 symmetric Voigt pairs. -/
theorem voigtUpperPairs_sdiff_union :
    voigtUpperPairs \ (S100 ∪ S010 ∪ S001) = {(0, 3), (1, 4), (2, 5)} := by
  rw [voigtUpperPairs_def, S100_def, S010_def, S001_def]; decide

/-- The 6 unordered Voigt pairs `(I, J)` (`12, 13, 23, 14, 25, 36`) whose Cartesian index sets
are disjoint, on which `rotStrainGreen` vanishes identically whenever `C₁₂ + C₄₄ = 0`. -/
def disjointVoigtPairs : Finset (Fin 6 × Fin 6) :=
  {(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)}
theorem disjointVoigtPairs_def :
    disjointVoigtPairs = {(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)} := by rfl
theorem card_disjointVoigtPairs : disjointVoigtPairs.card = 6 := by
  rw [disjointVoigtPairs_def]; decide
theorem disjointVoigtPairs_subset_voigtUpperPairs :
    disjointVoigtPairs ⊆ voigtUpperPairs := by
  rw [disjointVoigtPairs_def, voigtUpperPairs_def]; decide

/-- Every symmetric Voigt pair outside `S100` has identically zero `L_{100}` limit. -/
theorem cubicL100StrainGreenLimit_eq_zero_of_notMem_S100 (C₁₁ C₁₂ C₄₄ θ : ℝ)
    {p : Fin 6 × Fin 6} (hp : p ∈ voigtUpperPairs) (hnot : p ∉ S100) :
    cubicL100StrainGreenLimit C₁₁ C₁₂ C₄₄ θ (Elasticity.voigtIdx p.1).1
      (Elasticity.voigtIdx p.1).2 (Elasticity.voigtIdx p.2).1
      (Elasticity.voigtIdx p.2).2 = 0 := by
  rw [voigtUpperPairs_def] at hp; rw [S100_def] at hnot; rcases p with ⟨a, b⟩
  rcases fin6_eq a with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_eq b with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact absurd hp (by decide) | exact absurd hnot (by decide) |
    simp [cubicL100StrainGreenLimit_apply, cubicL100GreenLimit_apply]

/-- Along `l100Ray`, every Voigt component outside `S100` tends to `0` as `ε → 0`. -/
theorem tendsto_rotStrainGreen_l100Ray_eq_zero_of_notMem_S100 {C₁₁ C₁₂ C₄₄ q₁ θ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + C₁₂ + 2 * C₄₄)
    (hq₁ : Real.sin ((q₁ - Real.pi) / 2) ≠ 0) {p : Fin 6 × Fin 6} (hp : p ∈ voigtUpperPairs)
    (hnot : p ∉ S100) : Filter.Tendsto (fun ε : ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄)
        (l100Ray q₁ ε θ) (Elasticity.voigtIdx p.1).1 (Elasticity.voigtIdx p.1).2
        (Elasticity.voigtIdx p.2).1 (Elasticity.voigtIdx p.2).2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
  have ht := tendsto_rotStrainGreen_l100Ray h11 h44 hsub hadd hq₁ (θ := θ)
    (Elasticity.voigtIdx p.1).1 (Elasticity.voigtIdx p.1).2 (Elasticity.voigtIdx p.2).1
    (Elasticity.voigtIdx p.2).2
  rwa [cubicL100StrainGreenLimit_eq_zero_of_notMem_S100 C₁₁ C₁₂ C₄₄ θ hp hnot,
    Complex.ofReal_zero] at ht

/-- Closed-form limit $g_{24}(\theta)$ of $G_{24}$ along $L_{100}$ (Eq. `eq:G_ij_theta`). -/
noncomputable def g24Limit (C₁₁ C₁₂ C₄₄ θ : ℝ) : ℝ := (1 / 2 : ℝ) * Real.cos θ * Real.sin θ *
  (C₁₁ * Real.sin θ ^ 2 - C₁₂ * Real.cos θ ^ 2) / cubicL100BlockDet C₁₁ C₁₂ C₄₄ θ
theorem g24Limit_def (C₁₁ C₁₂ C₄₄ : ℝ) : g24Limit C₁₁ C₁₂ C₄₄ = fun θ ↦ (1 / 2 : ℝ) *
    Real.cos θ * Real.sin θ * (C₁₁ * Real.sin θ ^ 2 - C₁₂ * Real.cos θ ^ 2) /
      cubicL100BlockDet C₁₁ C₁₂ C₄₄ θ := by rfl
@[simp, grind =] theorem g24Limit_apply (C₁₁ C₁₂ C₄₄ θ : ℝ) : g24Limit C₁₁ C₁₂ C₄₄ θ =
    (1 / 2 : ℝ) * Real.cos θ * Real.sin θ * (C₁₁ * Real.sin θ ^ 2 - C₁₂ * Real.cos θ ^ 2) /
      cubicL100BlockDet C₁₁ C₁₂ C₄₄ θ := by rfl
theorem cubicL100StrainGreenLimit_24 (C₁₁ C₁₂ C₄₄ θ : ℝ) :
    cubicL100StrainGreenLimit C₁₁ C₁₂ C₄₄ θ 1 1 1 2 = g24Limit C₁₁ C₁₂ C₄₄ θ := by
  simp only [cubicL100StrainGreenLimit_apply, cubicL100GreenLimit_apply, g24Limit_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring
theorem tendsto_rotStrainGreen_l100Ray_24 {C₁₁ C₁₂ C₄₄ q₁ θ : ℝ} (h11 : 0 < C₁₁) (h44 : 0 < C₄₄)
    (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + C₁₂ + 2 * C₄₄)
    (hq₁ : Real.sin ((q₁ - Real.pi) / 2) ≠ 0) : Filter.Tendsto
      (fun ε : ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) (l100Ray q₁ ε θ) 1 1 1 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (g24Limit C₁₁ C₁₂ C₄₄ θ : ℂ)) := by
  have ht := tendsto_rotStrainGreen_l100Ray h11 h44 hsub hadd hq₁ (θ := θ) 1 1 1 2
  rwa [cubicL100StrainGreenLimit_24] at ht
theorem g24Limit_zero (C₁₁ C₁₂ C₄₄ : ℝ) : g24Limit C₁₁ C₁₂ C₄₄ 0 = 0 := by simp
private lemma half_sqrt2_sq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
theorem g24Limit_pi_div_four {C₁₁ C₁₂ C₄₄ : ℝ} (hsub : C₁₁ - C₁₂ ≠ 0)
    (hadd : C₁₁ + C₁₂ + 2 * C₄₄ ≠ 0) :
    g24Limit C₁₁ C₁₂ C₄₄ (Real.pi / 4) = 1 / (2 * (C₁₁ + C₁₂ + 2 * C₄₄)) := by
  rw [g24Limit_apply, cubicL100BlockDet_eq, Real.cos_pi_div_four, Real.sin_pi_div_four,
    mul_assoc (1 / 2 : ℝ), ← sq, half_sqrt2_sq]; field_simp [hsub, hadd]; ring
/-- Non-constancy of $g_{24}(\theta)$: $g_{24}(0) = 0 \ne g_{24}(\pi/4) > 0$. -/
theorem g24Limit_zero_ne_pi_div_four {C₁₁ C₁₂ C₄₄ : ℝ} (hsub : 0 < C₁₁ - C₁₂)
    (hadd : 0 < C₁₁ + C₁₂ + 2 * C₄₄) :
    g24Limit C₁₁ C₁₂ C₄₄ 0 ≠ g24Limit C₁₁ C₁₂ C₄₄ (Real.pi / 4) := by
  rw [g24Limit_zero, g24Limit_pi_div_four hsub.ne' hadd.ne']; exact ne_of_lt (by positivity)

private lemma tendsto_affineRay_nhdsWithin (x v : Fin 3 → ℝ) (hv : v ≠ 0) :
    Filter.Tendsto (fun ε : ℝ ↦ fun a : Fin 3 ↦ x a + ε * v a) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhdsWithin x {x}ᶜ) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_pi_nhds.mpr fun a ↦ by
    have hc : Continuous (fun ε : ℝ ↦ x a + ε * v a) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε heq; apply hv; ext a
  exact (mul_eq_zero.mp (add_eq_left.mp (congrFun (Set.mem_singleton_iff.mp heq) a))
    ).resolve_left (Set.mem_compl_singleton_iff.mp hε)

private lemma not_exists_tendsto_of_two_rays {f : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    {r₁ r₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ : ℝ} (hne : l₁ ≠ l₂)
    (hr₁ : Filter.Tendsto r₁ (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhdsWithin x {x}ᶜ))
    (hr₂ : Filter.Tendsto r₂ (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhdsWithin x {x}ᶜ))
    (hf₁ : Filter.Tendsto (fun ε ↦ f (r₁ ε)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (l₁ : ℂ)))
    (hf₂ : Filter.Tendsto (fun ε ↦ f (r₂ ε)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (l₂ : ℂ))) :
    ¬ ∃ L : ℂ, Filter.Tendsto f (nhdsWithin x {x}ᶜ) (nhds L) := by
  rintro ⟨L, hL⟩; exact hne <| Complex.ofReal_injective <|
    (tendsto_nhds_unique (hL.comp hr₁) hf₁).symm.trans (tendsto_nhds_unique (hL.comp hr₂) hf₂)

private lemma not_exists_tendsto_l100_of_limit_ne {C₁₁ C₁₂ C₄₄ q₁ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd' : 0 < C₁₁ + C₁₂ + 2 * C₄₄)
    (hq₁ : Real.sin ((q₁ - Real.pi) / 2) ≠ 0) {i j k l : Fin 3} {θ₁ θ₂ : ℝ}
    (hne : cubicL100StrainGreenLimit C₁₁ C₁₂ C₄₄ θ₁ i j k l ≠
      cubicL100StrainGreenLimit C₁₁ C₁₂ C₄₄ θ₂ i j k l) : ¬ ∃ L : ℂ, Filter.Tendsto
      (fun q : Fin 3 → ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q i j k l)
      (nhdsWithin ![q₁, Real.pi, Real.pi] {![q₁, Real.pi, Real.pi]}ᶜ) (nhds L) := by
  have hray (θ : ℝ) : Filter.Tendsto (l100Ray q₁ · θ) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhdsWithin ![q₁, Real.pi, Real.pi] {![q₁, Real.pi, Real.pi]}ᶜ) :=
    (tendsto_affineRay_nhdsWithin ![q₁, Real.pi, Real.pi] ![0, Real.sin θ, Real.cos θ] fun h ↦ by
      have h1 := congrFun h 1; have h2 := congrFun h 2; have hsq := Real.cos_sq_add_sin_sq θ
      simp_all).congr fun ε ↦ funext fun a ↦ by rcases fin3_eq a with rfl | rfl | rfl <;> simp
  exact not_exists_tendsto_of_two_rays hne (hray θ₁) (hray θ₂)
    (tendsto_rotStrainGreen_l100Ray h11 h44 hsub hadd' hq₁ (θ := θ₁) i j k l)
    (tendsto_rotStrainGreen_l100Ray h11 h44 hsub hadd' hq₁ (θ := θ₂) i j k l)

/-- Non-existence of a continuous continuation of $G_{24}(\underline{q})$ at any point
$(q_1, \pi, \pi)$ of $L_{100}$ with $\sin\frac{q_1 - \pi}{2} \ne 0$. -/
theorem not_exists_tendsto_rotStrainGreen_24_l100 {C₁₁ C₁₂ C₄₄ q₁ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + C₁₂ + 2 * C₄₄)
    (hq₁ : Real.sin ((q₁ - Real.pi) / 2) ≠ 0) : ¬ ∃ L : ℂ, Filter.Tendsto
      (fun q : Fin 3 → ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q 1 1 1 2)
      (nhdsWithin ![q₁, Real.pi, Real.pi] {![q₁, Real.pi, Real.pi]}ᶜ) (nhds L) :=
  not_exists_tendsto_l100_of_limit_ne h11 h44 hsub hadd hq₁ (θ₁ := 0) (θ₂ := Real.pi / 4) <| by
    rw [cubicL100StrainGreenLimit_24, cubicL100StrainGreenLimit_24]
    exact g24Limit_zero_ne_pi_div_four hsub hadd

private lemma cubicL100GreenLimit_zero {C₁₁ C₁₂ C₄₄ : ℝ} (h11 : C₁₁ ≠ 0) (h44 : C₄₄ ≠ 0) :
    cubicL100GreenLimit C₁₁ C₁₂ C₄₄ 0 = !![C₄₄⁻¹, 0, 0; 0, C₁₁⁻¹, 0; 0, 0, C₄₄⁻¹] := by
  ext i j; rcases fin3_eq i with rfl | rfl | rfl <;>
    rcases fin3_eq j with rfl | rfl | rfl <;> simp <;> field_simp [h11, h44]
private lemma cubicL100GreenLimit_pi_div_two {C₁₁ C₁₂ C₄₄ : ℝ} (h11 : C₁₁ ≠ 0) (h44 : C₄₄ ≠ 0) :
    cubicL100GreenLimit C₁₁ C₁₂ C₄₄ (Real.pi / 2) = !![C₄₄⁻¹, 0, 0; 0, C₄₄⁻¹, 0; 0, 0, C₁₁⁻¹] := by
  ext i j; rcases fin3_eq i with rfl | rfl | rfl <;>
    rcases fin3_eq j with rfl | rfl | rfl <;> simp <;> field_simp [h11, h44]
private lemma cubicL100GreenLimit_pi_div_four {C₁₁ C₁₂ C₄₄ : ℝ}
    (hsub : C₁₁ - C₁₂ ≠ 0) (hadd' : C₁₁ + C₁₂ + 2 * C₄₄ ≠ 0) :
    let d := (C₁₁ - C₁₂) * (C₁₁ + C₁₂ + 2 * C₄₄)
    cubicL100GreenLimit C₁₁ C₁₂ C₄₄ (Real.pi / 4) = !![C₄₄⁻¹, 0, 0;
      0, 2 * (C₁₁ + C₄₄) / d, -2 * (C₁₂ + C₄₄) / d;
      0, -2 * (C₁₂ + C₄₄) / d, 2 * (C₁₁ + C₄₄) / d] := by
  have hd : cubicL100BlockDet C₁₁ C₁₂ C₄₄ (Real.pi / 4) =
      (1 / 4 : ℝ) * (C₁₁ - C₁₂) * (C₁₁ + C₁₂ + 2 * C₄₄) := by
    rw [cubicL100BlockDet_eq, Real.cos_pi_div_four, Real.sin_pi_div_four, ← sq, half_sqrt2_sq]; ring
  ext i j; rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    simp only [cubicL100GreenLimit_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hd,
      Real.cos_pi_div_four, Real.sin_pi_div_four, mul_assoc, ← sq, half_sqrt2_sq] <;>
    (field_simp [hsub, hadd']; ring)

/-- Non-existence of a continuous continuation along $L_{100}$ for **every** Voigt pair
`p ∈ S100` under Born stability (with `C₁₂ + C₄₄ ≠ 0` when `p = (1, 2)`). -/
theorem not_exists_tendsto_rotStrainGreen_l100_of_mem_S100 {C₁₁ C₁₂ C₄₄ q₁ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + 2 * C₁₂)
    (hq₁ : Real.sin ((q₁ - Real.pi) / 2) ≠ 0) {p : Fin 6 × Fin 6} (hp : p ∈ S100)
    (hoff : p = (1, 2) → C₁₂ + C₄₄ ≠ 0) : ¬ ∃ L : ℂ, Filter.Tendsto (fun q : Fin 3 → ℝ ↦
        rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q (Elasticity.voigtIdx p.1).1
          (Elasticity.voigtIdx p.1).2 (Elasticity.voigtIdx p.2).1 (Elasticity.voigtIdx p.2).2)
      (nhdsWithin ![q₁, Real.pi, Real.pi] {![q₁, Real.pi, Real.pi]}ᶜ) (nhds L) := by
  have ⟨hsum, hadd'⟩ : 0 < C₁₁ + C₁₂ ∧ 0 < C₁₁ + C₁₂ + 2 * C₄₄ := ⟨by linarith, by linarith⟩
  have hW0 := cubicL100GreenLimit_zero (C₁₂ := C₁₂) h11.ne' h44.ne'
  have hW2 := cubicL100GreenLimit_pi_div_two (C₁₂ := C₁₂) h11.ne' h44.ne'
  have hW4 := cubicL100GreenLimit_pi_div_four hsub.ne' hadd'.ne'
  let noLim {i j k l : Fin 3} (θ₁ θ₂ : ℝ) := not_exists_tendsto_l100_of_limit_ne
    h11 h44 hsub hadd' hq₁ (i := i) (j := j) (k := k) (l := l) (θ₁ := θ₁) (θ₂ := θ₂)
  rw [S100_def] at hp; rcases (by simpa using hp : p = (1, 1) ∨ p = (1, 2) ∨ p = (1, 3) ∨
      p = (2, 2) ∨ p = (2, 3) ∨ p = (3, 3) ∨ p = (4, 4) ∨ p = (4, 5) ∨ p = (5, 5)) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | simpa only [Elasticity.voigtIdx_one, Elasticity.voigtIdx_three] using
        not_exists_tendsto_rotStrainGreen_24_l100 h11 h44 hsub hadd' hq₁
    | exact (noLim 0 (Real.pi / 2) <| by
        simp only [cubicL100StrainGreenLimit_apply]; rw [hW0, hW2]; simp
        linarith [inv_pos.mpr h11, inv_pos.mpr h44])
    | exact (noLim 0 (Real.pi / 4) <| by
        simp only [cubicL100StrainGreenLimit_apply, hW0, hW4, one_div, Fin.isValue, ne_eq,
          Elasticity.voigtIdx_one, Elasticity.voigtIdx_two, Elasticity.voigtIdx_three,
          Elasticity.voigtIdx_four, Elasticity.voigtIdx_five, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_four,
          Real.sin_pi_div_four, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
        field_simp [h44.ne', hsub.ne', hadd'.ne']; rw [Real.sq_sqrt (by norm_num)]
        first | linarith | (intro; nlinarith [hsub, hsum]) |
          exact fun _ ↦ hoff rfl (by linarith))

/-- Cyclic coordinate permutation `0 ↦ 1 ↦ 2 ↦ 0` on `Fin 3`. -/
def cyc3 (i : Fin 3) : Fin 3 := i + 1
theorem cyc3_def : cyc3 = fun i : Fin 3 ↦ i + 1 := by rfl
@[simp, grind =] theorem cyc3_apply (i : Fin 3) : cyc3 i = i + 1 := by rfl
theorem cyc3_cyc3_cyc3 (i : Fin 3) : cyc3 (cyc3 (cyc3 i)) = i := by revert i; decide
/-- Cyclic permutation `cyc3` packaged as a permutation of `Fin 3`. -/
def cyc3Equiv : Equiv.Perm (Fin 3) := ⟨cyc3, fun i ↦ cyc3 (cyc3 i), cyc3_cyc3_cyc3, cyc3_cyc3_cyc3⟩
@[simp, grind =] theorem cyc3Equiv_apply (i : Fin 3) : cyc3Equiv i = cyc3 i := by rfl
/-- Induced cyclic permutation on the 6 Voigt indices `0..5`. -/
def cycVoigt (a : Fin 6) : Fin 6 := ![1, 2, 0, 4, 5, 3] a
theorem cycVoigt_def : cycVoigt = ![1, 2, 0, 4, 5, 3] := by rfl
@[simp, grind =] theorem cycVoigt_apply (a : Fin 6) : cycVoigt a = ![1, 2, 0, 4, 5, 3] a := by rfl
/-- Canonical upper-triangularized Voigt pair map induced by `cyc3`. -/
def cycVoigtPair (p : Fin 6 × Fin 6) : Fin 6 × Fin 6 :=
  if cycVoigt p.1 ≤ cycVoigt p.2 then (cycVoigt p.1, cycVoigt p.2)
  else (cycVoigt p.2, cycVoigt p.1)
theorem cycVoigtPair_def : cycVoigtPair = fun p : Fin 6 × Fin 6 ↦ if cycVoigt p.1 ≤ cycVoigt p.2
    then (cycVoigt p.1, cycVoigt p.2) else (cycVoigt p.2, cycVoigt p.1) := by rfl
@[simp, grind =] theorem cycVoigtPair_apply (p : Fin 6 × Fin 6) : cycVoigtPair p =
    if cycVoigt p.1 ≤ cycVoigt p.2 then (cycVoigt p.1, cycVoigt p.2)
    else (cycVoigt p.2, cycVoigt p.1) := by rfl

theorem rotRealDir_comp_cyc3 (q : Fin 3 → ℝ) (i : Fin 3) :
    rotRealDir (q ∘ cyc3) i = rotRealDir q (cyc3 i) := by
  rcases fin3_eq i with rfl | rfl | rfl <;> (simp [rotRealDir_apply]; ring)
theorem rotSymbol_comp_cyc3 (q : Fin 3 → ℝ) (i : Fin 3) :
    rotSymbol (q ∘ cyc3) i = rotSymbol q (cyc3 i) := by
  rw [rotSymbol_eq_phase_mul_rotRealDir, rotSymbol_eq_phase_mul_rotRealDir, rotRealDir_comp_cyc3,
    show ((q ∘ cyc3) 0 : ℂ) + ((q ∘ cyc3) 1 : ℂ) + ((q ∘ cyc3) 2 : ℂ) =
      (q 0 : ℂ) + (q 1 : ℂ) + (q 2 : ℂ) by simp [cyc3]; ring]
theorem cubicTensor_cyc3 (C₁₁ C₁₂ C₄₄ : ℝ) (i j k l : Fin 3) :
    cubicTensor C₁₁ C₁₂ C₄₄ (cyc3 i) (cyc3 j) (cyc3 k) (cyc3 l) =
      cubicTensor C₁₁ C₁₂ C₄₄ i j k l := by
  simp only [cubicTensor_apply, Matrix.one_apply, show ∀ a b : Fin 3, (cyc3 a = cyc3 b) ↔ a = b
    from fun _ _ ↦ cyc3Equiv.injective.eq_iff]
theorem rotInvGreen_cubicTensor_comp_cyc3 (C₁₁ C₁₂ C₄₄ : ℝ) (q : Fin 3 → ℝ) (i k : Fin 3) :
    rotInvGreen (cubicTensor C₁₁ C₁₂ C₄₄) (q ∘ cyc3) i k =
      rotInvGreen (cubicTensor C₁₁ C₁₂ C₄₄) q (cyc3 i) (cyc3 k) := by
  simp only [rotInvGreen_apply, Elasticity.acousticTensor_apply, Pi.smul_apply, smul_eq_mul,
    rotRealDir_comp_cyc3]
  exact Fintype.sum_equiv cyc3Equiv _ _ fun j ↦
    Fintype.sum_equiv cyc3Equiv _ _ fun l ↦ by simp only [cyc3Equiv_apply, cubicTensor_cyc3]
theorem rotGreen_cubicTensor_comp_cyc3 (C₁₁ C₁₂ C₄₄ : ℝ) (q : Fin 3 → ℝ) (i k : Fin 3) :
    rotGreen (cubicTensor C₁₁ C₁₂ C₄₄) (q ∘ cyc3) i k =
      rotGreen (cubicTensor C₁₁ C₁₂ C₄₄) q (cyc3 i) (cyc3 k) := by
  rw [rotGreen_eq_inv, rotGreen_eq_inv, show rotInvGreen (cubicTensor C₁₁ C₁₂ C₄₄) (q ∘ cyc3) =
      Matrix.reindex cyc3Equiv.symm cyc3Equiv.symm (rotInvGreen (cubicTensor C₁₁ C₁₂ C₄₄) q) from
    Matrix.ext (rotInvGreen_cubicTensor_comp_cyc3 C₁₁ C₁₂ C₄₄ q), Matrix.inv_reindex]; rfl
theorem rotStrainGreen_cubicTensor_comp_cyc3 (C₁₁ C₁₂ C₄₄ : ℝ) (q : Fin 3 → ℝ)
    (i j k l : Fin 3) : rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) (q ∘ cyc3) i j k l =
      rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q (cyc3 i) (cyc3 j) (cyc3 k) (cyc3 l) := by
  simp only [rotStrainGreen_apply, rotSymbol_comp_cyc3, rotGreen_cubicTensor_comp_cyc3]

private lemma voigtIdx_cycVoigt (a : Fin 6) : Elasticity.voigtIdx (cycVoigt a) =
    if a = 3 ∨ a = 4 then (cyc3 (Elasticity.voigtIdx a).2, cyc3 (Elasticity.voigtIdx a).1)
    else (cyc3 (Elasticity.voigtIdx a).1, cyc3 (Elasticity.voigtIdx a).2) := by
  rcases fin6_eq a with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Cyclic Voigt equivariance of the rotated strain Green tensor for a cubic medium. -/
theorem rotStrainGreen_cubicTensor_voigt_comp_cyc3 (C₁₁ C₁₂ C₄₄ : ℝ) (q : Fin 3 → ℝ)
    (p : Fin 6 × Fin 6) :
    rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q
        (Elasticity.voigtIdx (cycVoigtPair p).1).1 (Elasticity.voigtIdx (cycVoigtPair p).1).2
        (Elasticity.voigtIdx (cycVoigtPair p).2).1 (Elasticity.voigtIdx (cycVoigtPair p).2).2 =
      rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) (q ∘ cyc3)
        (Elasticity.voigtIdx p.1).1 (Elasticity.voigtIdx p.1).2
        (Elasticity.voigtIdx p.2).1 (Elasticity.voigtIdx p.2).2 := by
  have hmin := Elasticity.hasMinorSymm_iff.mp
    (hasMinorSymm_rotStrainGreenReal (cubicTensor C₁₁ C₁₂ C₄₄) q)
  have hmaj := Elasticity.hasMajorSymm_iff.mp
    (hasMajorSymm_rotStrainGreenReal (hasMajorSymm_cubicTensor C₁₁ C₁₂ C₄₄) q)
  rw [rotStrainGreen_cubicTensor_comp_cyc3, rotStrainGreen_eq_ofReal, rotStrainGreen_eq_ofReal]
  congr 1; set G := rotStrainGreenReal (cubicTensor C₁₁ C₁₂ C₄₄) q
  have hl (a k l) : G (Elasticity.voigtIdx (cycVoigt a)).1 (Elasticity.voigtIdx (cycVoigt a)).2
      k l = G (cyc3 (Elasticity.voigtIdx a).1) (cyc3 (Elasticity.voigtIdx a).2) k l := by
    rw [voigtIdx_cycVoigt]; split_ifs <;> [exact (hmin _ _ _ _).1; rfl]
  have hr (i j b) : G i j (Elasticity.voigtIdx (cycVoigt b)).1
      (Elasticity.voigtIdx (cycVoigt b)).2 =
      G i j (cyc3 (Elasticity.voigtIdx b).1) (cyc3 (Elasticity.voigtIdx b).2) := by
    rw [voigtIdx_cycVoigt]; split_ifs <;> [exact (hmin _ _ _ _).2; rfl]
  rw [cycVoigtPair_apply]; split_ifs <;> [rw [hl, hr]; rw [hmaj, hl, hr]]

/-- Ray in reciprocal space approaching $L_{010}$ via cyclic shift of `l100Ray`. -/
noncomputable def l010Ray (q₂ ε θ : ℝ) : Fin 3 → ℝ :=
  ![Real.pi + ε * Real.cos θ, q₂, Real.pi + ε * Real.sin θ]
theorem l010Ray_def (q₂ ε θ : ℝ) :
    l010Ray q₂ ε θ = ![Real.pi + ε * Real.cos θ, q₂, Real.pi + ε * Real.sin θ] := by rfl
@[simp, grind =] theorem l010Ray_apply (q₂ ε θ : ℝ) (i : Fin 3) :
    l010Ray q₂ ε θ i = ![Real.pi + ε * Real.cos θ, q₂, Real.pi + ε * Real.sin θ] i := by rfl
/-- Ray in reciprocal space approaching $L_{001}$ via cyclic shift of `l100Ray`. -/
noncomputable def l001Ray (q₃ ε θ : ℝ) : Fin 3 → ℝ :=
  ![Real.pi + ε * Real.sin θ, Real.pi + ε * Real.cos θ, q₃]
theorem l001Ray_def (q₃ ε θ : ℝ) :
    l001Ray q₃ ε θ = ![Real.pi + ε * Real.sin θ, Real.pi + ε * Real.cos θ, q₃] := by rfl
@[simp, grind =] theorem l001Ray_apply (q₃ ε θ : ℝ) (i : Fin 3) :
    l001Ray q₃ ε θ i = ![Real.pi + ε * Real.sin θ, Real.pi + ε * Real.cos θ, q₃] i := by rfl

private lemma cycVoigtPair_S_facts : ∀ p ∈ voigtUpperPairs,
    (cycVoigtPair (cycVoigtPair p) ∈ voigtUpperPairs ∧
      cycVoigtPair (cycVoigtPair (cycVoigtPair p)) = p ∧
      (cycVoigtPair (cycVoigtPair p) ∈ S100 ↔ p ∈ S010) ∧
      (cycVoigtPair (cycVoigtPair p) = (1, 2) ↔ p = (0, 2))) ∧
    (cycVoigtPair p ∈ voigtUpperPairs ∧ (cycVoigtPair p ∈ S100 ↔ p ∈ S001) ∧
      (cycVoigtPair p = (1, 2) ↔ p = (0, 1)) ∧
      (cycVoigtPair (cycVoigtPair p) ∈ S010 ↔ p ∈ S001)) := by
  rw [voigtUpperPairs_def, S100_def, S010_def, S001_def]; decide

/-- Along `l010Ray`, every Voigt component outside `S010` tends to `0` as `ε → 0`. -/
theorem tendsto_rotStrainGreen_l010Ray_eq_zero_of_notMem_S010 {C₁₁ C₁₂ C₄₄ q₂ θ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + C₁₂ + 2 * C₄₄)
    (hq₂ : Real.sin ((q₂ - Real.pi) / 2) ≠ 0) {p : Fin 6 × Fin 6} (hp : p ∈ voigtUpperPairs)
    (hnot : p ∉ S010) : Filter.Tendsto (fun ε : ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄)
        (l010Ray q₂ ε θ) (Elasticity.voigtIdx p.1).1 (Elasticity.voigtIdx p.1).2
        (Elasticity.voigtIdx p.2).1 (Elasticity.voigtIdx p.2).2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
  rcases (cycVoigtPair_S_facts p hp).1 with ⟨hp', h3, hiff, _⟩
  exact (tendsto_rotStrainGreen_l100Ray_eq_zero_of_notMem_S100 h11 h44 hsub hadd hq₂ (θ := θ) hp'
    (mt hiff.mp hnot)).congr fun ε ↦ by
    have heq := rotStrainGreen_cubicTensor_voigt_comp_cyc3 C₁₁ C₁₂ C₄₄ (l010Ray q₂ ε θ)
      (cycVoigtPair (cycVoigtPair p))
    rwa [h3, (by ext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp :
      l010Ray q₂ ε θ ∘ cyc3 = l100Ray q₂ ε θ), eq_comm] at heq

/-- Along `l001Ray`, every Voigt component outside `S001` tends to `0` as `ε → 0`. -/
theorem tendsto_rotStrainGreen_l001Ray_eq_zero_of_notMem_S001 {C₁₁ C₁₂ C₄₄ q₃ θ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + C₁₂ + 2 * C₄₄)
    (hq₃ : Real.sin ((q₃ - Real.pi) / 2) ≠ 0) {p : Fin 6 × Fin 6} (hp : p ∈ voigtUpperPairs)
    (hnot : p ∉ S001) : Filter.Tendsto (fun ε : ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄)
        (l001Ray q₃ ε θ) (Elasticity.voigtIdx p.1).1 (Elasticity.voigtIdx p.1).2
        (Elasticity.voigtIdx p.2).1 (Elasticity.voigtIdx p.2).2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
  rcases cycVoigtPair_S_facts p hp with ⟨⟨hp', h3, _, _⟩, ⟨_, _, _, hiff⟩⟩
  exact (tendsto_rotStrainGreen_l010Ray_eq_zero_of_notMem_S010 h11 h44 hsub hadd hq₃ (θ := θ) hp'
    (mt hiff.mp hnot)).congr fun ε ↦ by
    have heq := rotStrainGreen_cubicTensor_voigt_comp_cyc3 C₁₁ C₁₂ C₄₄ (l001Ray q₃ ε θ)
      (cycVoigtPair (cycVoigtPair p))
    rwa [h3, (by ext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp :
      l001Ray q₃ ε θ ∘ cyc3 = l010Ray q₃ ε θ), eq_comm] at heq

private lemma not_exists_tendsto_rotStrainGreen_cyc3 {C₁₁ C₁₂ C₄₄ : ℝ} {x : Fin 3 → ℝ}
    {p : Fin 6 × Fin 6} (hno : ¬ ∃ L : ℂ, Filter.Tendsto (fun q : Fin 3 → ℝ ↦
      rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q (Elasticity.voigtIdx (cycVoigtPair p).1).1
        (Elasticity.voigtIdx (cycVoigtPair p).1).2 (Elasticity.voigtIdx (cycVoigtPair p).2).1
        (Elasticity.voigtIdx (cycVoigtPair p).2).2)
      (nhdsWithin (x ∘ cyc3 ∘ cyc3) {x ∘ cyc3 ∘ cyc3}ᶜ) (nhds L)) :
    ¬ ∃ L : ℂ, Filter.Tendsto (fun q : Fin 3 → ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q
        (Elasticity.voigtIdx p.1).1 (Elasticity.voigtIdx p.1).2
        (Elasticity.voigtIdx p.2).1 (Elasticity.voigtIdx p.2).2)
      (nhdsWithin x {x}ᶜ) (nhds L) := by
  rintro ⟨L, hL⟩; refine hno ⟨L, Filter.Tendsto.congr (fun q ↦
    (rotStrainGreen_cubicTensor_voigt_comp_cyc3 C₁₁ C₁₂ C₄₄ q p).symm) (hL.comp ?_)⟩
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_pi_nhds.mpr fun i ↦ by
    simpa only [Function.comp_apply, cyc3_cyc3_cyc3] using ((continuous_apply
      (cyc3 i)).tendsto (x ∘ cyc3 ∘ cyc3)).mono_left nhdsWithin_le_nhds) (by
    filter_upwards [self_mem_nhdsWithin] with q hq heq
    exact Set.mem_compl_singleton_iff.mp hq <| funext fun i ↦ by
      simpa only [Function.comp_apply, cyc3_cyc3_cyc3] using
        congrFun (Set.mem_singleton_iff.mp heq) (cyc3 (cyc3 i)))

/-- Non-existence of a continuous continuation along $L_{010}$ for **every** Voigt pair
`p ∈ S010` under Born stability (with `C₁₂ + C₄₄ ≠ 0` when `p = (0, 2)`). -/
theorem not_exists_tendsto_rotStrainGreen_l010_of_mem_S010 {C₁₁ C₁₂ C₄₄ q₂ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + 2 * C₁₂)
    (hq₂ : Real.sin ((q₂ - Real.pi) / 2) ≠ 0) {p : Fin 6 × Fin 6} (hp : p ∈ S010)
    (hoff : p = (0, 2) → C₁₂ + C₄₄ ≠ 0) : ¬ ∃ L : ℂ, Filter.Tendsto (fun q : Fin 3 → ℝ ↦
        rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q (Elasticity.voigtIdx p.1).1
          (Elasticity.voigtIdx p.1).2 (Elasticity.voigtIdx p.2).1 (Elasticity.voigtIdx p.2).2)
      (nhdsWithin ![Real.pi, q₂, Real.pi] {![Real.pi, q₂, Real.pi]}ᶜ) (nhds L) := by
  rcases (cycVoigtPair_S_facts p ((by rw [S010_def, voigtUpperPairs_def]; decide :
    ∀ x ∈ S010, x ∈ voigtUpperPairs) p hp)).1 with ⟨_, _, hiff, heq12⟩
  refine not_exists_tendsto_rotStrainGreen_cyc3 (not_exists_tendsto_rotStrainGreen_cyc3 ?_)
  rw [show ((![Real.pi, q₂, Real.pi] ∘ cyc3 ∘ cyc3) ∘ cyc3 ∘ cyc3) = ![q₂, Real.pi, Real.pi] by
    ext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp]
  exact not_exists_tendsto_rotStrainGreen_l100_of_mem_S100 h11 h44 hsub hadd hq₂
    (hiff.mpr hp) fun h ↦ hoff (heq12.mp h)

/-- Non-existence of a continuous continuation along $L_{001}$ for **every** Voigt pair
`p ∈ S001` under Born stability (with `C₁₂ + C₄₄ ≠ 0` when `p = (0, 1)`). -/
theorem not_exists_tendsto_rotStrainGreen_l001_of_mem_S001 {C₁₁ C₁₂ C₄₄ q₃ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + 2 * C₁₂)
    (hq₃ : Real.sin ((q₃ - Real.pi) / 2) ≠ 0) {p : Fin 6 × Fin 6} (hp : p ∈ S001)
    (hoff : p = (0, 1) → C₁₂ + C₄₄ ≠ 0) : ¬ ∃ L : ℂ, Filter.Tendsto (fun q : Fin 3 → ℝ ↦
        rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q (Elasticity.voigtIdx p.1).1
          (Elasticity.voigtIdx p.1).2 (Elasticity.voigtIdx p.2).1 (Elasticity.voigtIdx p.2).2)
      (nhdsWithin ![Real.pi, Real.pi, q₃] {![Real.pi, Real.pi, q₃]}ᶜ) (nhds L) := by
  rcases (cycVoigtPair_S_facts p ((by rw [S001_def, voigtUpperPairs_def]; decide :
    ∀ x ∈ S001, x ∈ voigtUpperPairs) p hp)).2 with ⟨_, hiff, heq12, _⟩
  refine not_exists_tendsto_rotStrainGreen_cyc3 ?_
  rw [show (![Real.pi, Real.pi, q₃] ∘ cyc3 ∘ cyc3) = ![q₃, Real.pi, Real.pi] by
    ext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp]
  exact not_exists_tendsto_rotStrainGreen_l100_of_mem_S100 h11 h44 hsub hadd hq₃
    (hiff.mpr hp) fun h ↦ hoff (heq12.mp h)

/-- Every Voigt pair in `voigtUpperPairs \ (S100 ∪ S010 ∪ S001)` (`{(0, 3), (1, 4), (2, 5)}`,
Voigt `{14, 25, 36}`) tends to `0` along `l100Ray`, `l010Ray`, and `l001Ray`. -/
theorem tendsto_rotStrainGreen_regular_lines_eq_zero {C₁₁ C₁₂ C₄₄ q₀ θ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + C₁₂ + 2 * C₄₄)
    (hq₀ : Real.sin ((q₀ - Real.pi) / 2) ≠ 0) {p : Fin 6 × Fin 6}
    (hp : p ∈ voigtUpperPairs \ (S100 ∪ S010 ∪ S001)) :
    let G := fun ray : ℝ → Fin 3 → ℝ ↦ fun ε : ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄)
      (ray ε) (Elasticity.voigtIdx p.1).1 (Elasticity.voigtIdx p.1).2
      (Elasticity.voigtIdx p.2).1 (Elasticity.voigtIdx p.2).2
    Filter.Tendsto (G (l100Ray q₀ · θ)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) ∧
      Filter.Tendsto (G (l010Ray q₀ · θ)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) ∧
      Filter.Tendsto (G (l001Ray q₀ · θ)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
  rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union] at hp; rcases hp with ⟨hpv, hnot⟩
  exact ⟨tendsto_rotStrainGreen_l100Ray_eq_zero_of_notMem_S100 h11 h44 hsub hadd hq₀ hpv (by tauto),
    tendsto_rotStrainGreen_l010Ray_eq_zero_of_notMem_S010 h11 h44 hsub hadd hq₀ hpv (by tauto),
    tendsto_rotStrainGreen_l001Ray_eq_zero_of_notMem_S001 h11 h44 hsub hadd hq₀ hpv (by tauto)⟩

/-- When `C₁₂ + C₄₄ = 0`, the rotated inverse Green matrix `rotInvGreen` is diagonal for every
wavevector `q : Fin 3 → ℝ`. -/
theorem rotInvGreen_cubicTensor_eq_diagonal {C₁₁ C₁₂ C₄₄ : ℝ} (hdiag : C₁₂ + C₄₄ = 0)
    (q : Fin 3 → ℝ) :
    rotInvGreen (cubicTensor C₁₁ C₁₂ C₄₄) q =
      Matrix.diagonal fun i ↦ rotInvGreen (cubicTensor C₁₁ C₁₂ C₄₄) q i i := by
  rw [rotInvGreen_def, acousticTensor_cubicTensor_eq, show C₁₂ + C₄₄ = 0 from hdiag]
  ext i j
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    simp only [Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

/-- When `C₁₂ + C₄₄ = 0`, every off-diagonal entry of `rotGreen` vanishes identically on `ℝ³`. -/
theorem rotGreen_cubicTensor_offDiag_eq_zero {C₁₁ C₁₂ C₄₄ : ℝ} (hdiag : C₁₂ + C₄₄ = 0)
    (q : Fin 3 → ℝ) {a b : Fin 3} (hab : a ≠ b) :
    rotGreen (cubicTensor C₁₁ C₁₂ C₄₄) q a b = 0 := by
  rw [rotGreen_eq_inv, rotInvGreen_cubicTensor_eq_diagonal hdiag q, Matrix.inv_diagonal,
    Matrix.diagonal_apply_ne _ hab]

/-- When `C₁₂ + C₄₄ = 0`, `rotStrainGreen` vanishes identically for all `q : Fin 3 → ℝ` whenever
`{i, j} ∩ {k, l} = ∅`. -/
theorem rotStrainGreen_cubicTensor_eq_zero_of_add_eq_zero {C₁₁ C₁₂ C₄₄ : ℝ}
    (hdiag : C₁₂ + C₄₄ = 0) (q : Fin 3 → ℝ) {i j k l : Fin 3}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q i j k l = 0 := by
  rw [rotStrainGreen_eq_ofReal, rotStrainGreenReal_apply]
  dsimp only
  rw [rotGreen_cubicTensor_offDiag_eq_zero hdiag q hjk,
    rotGreen_cubicTensor_offDiag_eq_zero hdiag q hik,
    rotGreen_cubicTensor_offDiag_eq_zero hdiag q hjl,
    rotGreen_cubicTensor_offDiag_eq_zero hdiag q hil]
  simp

/-- When `C₁₂ + C₄₄ = 0`, `rotStrainGreen` vanishes identically on all 6 Voigt pairs in
`disjointVoigtPairs` (`12, 13, 23, 14, 25, 36`). -/
theorem rotStrainGreen_cubicTensor_voigt_eq_zero_of_mem_disjoint {C₁₁ C₁₂ C₄₄ : ℝ}
    (hdiag : C₁₂ + C₄₄ = 0) (q : Fin 3 → ℝ) {p : Fin 6 × Fin 6}
    (hp : p ∈ disjointVoigtPairs) :
    rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q (Elasticity.voigtIdx p.1).1
      (Elasticity.voigtIdx p.1).2 (Elasticity.voigtIdx p.2).1 (Elasticity.voigtIdx p.2).2 = 0 := by
  rw [disjointVoigtPairs_def] at hp
  rcases (by simpa using hp : p = (0, 1) ∨ p = (0, 2) ∨ p = (1, 2) ∨ p = (0, 3) ∨
      p = (1, 4) ∨ p = (2, 5)) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one, Elasticity.voigtIdx_two,
      Elasticity.voigtIdx_three, Elasticity.voigtIdx_four, Elasticity.voigtIdx_five]
     exact rotStrainGreen_cubicTensor_eq_zero_of_add_eq_zero hdiag q
       (by decide) (by decide) (by decide) (by decide))

/-- Counterexample disproving unconditional non-analyticity on `disjointVoigtPairs`: whenever
`C₁₂ + C₄₄ = 0`, `G_IJ` converges to `0` at every point `x : Fin 3 → ℝ` for all
`p ∈ disjointVoigtPairs` (`12, 13, 23, 14, 25, 36`). -/
theorem exists_tendsto_rotStrainGreen_of_add_eq_zero {C₁₁ C₁₂ C₄₄ : ℝ}
    (hdiag : C₁₂ + C₄₄ = 0) {p : Fin 6 × Fin 6} (hp : p ∈ disjointVoigtPairs)
    (x : Fin 3 → ℝ) :
    ∃ L : ℂ, Filter.Tendsto (fun q : Fin 3 → ℝ ↦
        rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q (Elasticity.voigtIdx p.1).1
          (Elasticity.voigtIdx p.1).2 (Elasticity.voigtIdx p.2).1 (Elasticity.voigtIdx p.2).2)
      (nhdsWithin x {x}ᶜ) (nhds L) :=
  ⟨0, tendsto_const_nhds.congr fun q ↦
    (rotStrainGreen_cubicTensor_voigt_eq_zero_of_mem_disjoint hdiag q hp).symm⟩

/-- Literal `.tex` counterexample on $S_{100}$: for `p = (1, 2) ∈ S100` (`23`), when
`C₁₂ + C₄₄ = 0`, `G_{23}` has a continuous limit (`0`) at every point of $L_{100}$. -/
theorem exists_tendsto_rotStrainGreen_l100_23_of_add_eq_zero {C₁₁ C₁₂ C₄₄ : ℝ}
    (hdiag : C₁₂ + C₄₄ = 0) (q₁ : ℝ) :
    ∃ L : ℂ, Filter.Tendsto
      (fun q : Fin 3 → ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q 1 1 2 2)
      (nhdsWithin ![q₁, Real.pi, Real.pi] {![q₁, Real.pi, Real.pi]}ᶜ) (nhds L) := by
  simpa only [Elasticity.voigtIdx_one, Elasticity.voigtIdx_two] using
    exists_tendsto_rotStrainGreen_of_add_eq_zero (C₁₁ := C₁₁) hdiag (p := (1, 2)) (by decide)
      ![q₁, Real.pi, Real.pi]

/-- Literal `.tex` counterexample on $S_{010}$: for `p = (0, 2) ∈ S010` (`13`), when
`C₁₂ + C₄₄ = 0`, `G_{13}` has a continuous limit (`0`) at every point of $L_{010}$. -/
theorem exists_tendsto_rotStrainGreen_l010_13_of_add_eq_zero {C₁₁ C₁₂ C₄₄ : ℝ}
    (hdiag : C₁₂ + C₄₄ = 0) (q₂ : ℝ) :
    ∃ L : ℂ, Filter.Tendsto
      (fun q : Fin 3 → ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q 0 0 2 2)
      (nhdsWithin ![Real.pi, q₂, Real.pi] {![Real.pi, q₂, Real.pi]}ᶜ) (nhds L) := by
  simpa only [Elasticity.voigtIdx_zero, Elasticity.voigtIdx_two] using
    exists_tendsto_rotStrainGreen_of_add_eq_zero (C₁₁ := C₁₁) hdiag (p := (0, 2)) (by decide)
      ![Real.pi, q₂, Real.pi]

/-- Literal `.tex` counterexample on $S_{001}$: for `p = (0, 1) ∈ S001` (`12`), when
`C₁₂ + C₄₄ = 0`, `G_{12}` has a continuous limit (`0`) at every point of $L_{001}$. -/
theorem exists_tendsto_rotStrainGreen_l001_12_of_add_eq_zero {C₁₁ C₁₂ C₄₄ : ℝ}
    (hdiag : C₁₂ + C₄₄ = 0) (q₃ : ℝ) :
    ∃ L : ℂ, Filter.Tendsto
      (fun q : Fin 3 → ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q 0 0 1 1)
      (nhdsWithin ![Real.pi, Real.pi, q₃] {![Real.pi, Real.pi, q₃]}ᶜ) (nhds L) := by
  simpa only [Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one] using
    exists_tendsto_rotStrainGreen_of_add_eq_zero (C₁₁ := C₁₁) hdiag (p := (0, 1)) (by decide)
      ![Real.pi, Real.pi, q₃]

end VoigtClassification

/-! ### 6. Ray Limits and Discontinuity at $(\pi, \pi, \pi)$ -/
section PiPointDiscontinuity

/-- Straight ray $(\pi, \pi, \pi) + \varepsilon \underline{u}$ approaching $(\pi, \pi, \pi)$. -/
noncomputable def piRay (u : Fin 3 → ℝ) (ε : ℝ) : Fin 3 → ℝ := fun i ↦ Real.pi + ε * u i
theorem piRay_def (u : Fin 3 → ℝ) (ε : ℝ) : piRay u ε = fun i ↦ Real.pi + ε * u i := by rfl
@[simp, grind =]
theorem piRay_apply (u : Fin 3 → ℝ) (ε : ℝ) (i : Fin 3) : piRay u ε i = Real.pi + ε * u i := by rfl
/-- Effective leading direction $(\frac12 u_2 u_3, \frac12 u_1 u_3, \frac12 u_1 u_2)$. -/
noncomputable def piRayDir (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(1 / 2 : ℝ) * u 1 * u 2, (1 / 2 : ℝ) * u 0 * u 2, (1 / 2 : ℝ) * u 0 * u 1]
theorem piRayDir_def (u : Fin 3 → ℝ) : piRayDir u =
    ![(1 / 2 : ℝ) * u 1 * u 2, (1 / 2 : ℝ) * u 0 * u 2, (1 / 2 : ℝ) * u 0 * u 1] := by rfl
@[simp, grind =] theorem piRayDir_apply (u : Fin 3 → ℝ) (i : Fin 3) : piRayDir u i =
    ![(1 / 2 : ℝ) * u 1 * u 2, (1 / 2 : ℝ) * u 0 * u 2, (1 / 2 : ℝ) * u 0 * u 1] i := by rfl
/-- Directional limit tensor at $(\pi, \pi, \pi)$ along ray direction `u`. -/
noncomputable def piRayStrainGreenLimit (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (u : Fin 3 → ℝ) : Elasticity.FourthOrderTensor (Fin 3) := fun i j k l ↦
  let v := piRayDir u; let W := (Elasticity.acousticTensor lam0 v)⁻¹
  (1 / 4 : ℝ) * (v i * W j k * v l + v j * W i k * v l + v i * W j l * v k + v j * W i l * v k)
theorem piRayStrainGreenLimit_def (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (u : Fin 3 → ℝ) :
    piRayStrainGreenLimit lam0 u = fun i j k l ↦ let v := piRayDir u
      let W := (Elasticity.acousticTensor lam0 v)⁻¹; (1 / 4 : ℝ) *
        (v i * W j k * v l + v j * W i k * v l + v i * W j l * v k + v j * W i l * v k) := by rfl
@[simp, grind =] theorem piRayStrainGreenLimit_apply (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (u : Fin 3 → ℝ) (i j k l : Fin 3) : piRayStrainGreenLimit lam0 u i j k l =
      let v := piRayDir u; let W := (Elasticity.acousticTensor lam0 v)⁻¹; (1 / 4 : ℝ) *
        (v i * W j k * v l + v j * W i k * v l + v i * W j l * v k + v j * W i l * v k) := by rfl

private lemma tendsto_scaled_rotRealDir_piRay (u : Fin 3 → ℝ) (a : Fin 3) :
    Filter.Tendsto (fun ε : ℝ ↦ (2 * rotRealDir (piRay u ε) a) / ε ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (piRayDir u a)) := by
  have hc (b) := tendsto_cos_mul_half (u b); have hs (b) := tendsto_sin_mul_half_div (u b)
  have hpi (b : Fin 3) (ε : ℝ) : (Real.pi + ε * u b) / 2 = ε * u b / 2 + Real.pi / 2 := by ring
  have hcg {f : ℝ → ℝ} {L : ℝ} (ht : Filter.Tendsto f (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds L))
      (hL : L = piRayDir u a) (hf : ∀ ε ≠ 0, f ε = 2 * rotRealDir (piRay u ε) a / ε ^ 2) :=
    (hL ▸ ht).congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hf ε hε)
  rcases fin3_eq a with rfl | rfl | rfl <;>
    [refine hcg ((((hc 0).const_mul 2).mul (hs 1)).mul (hs 2)) (by simp; ring) ?_;
     refine hcg ((((hs 0).const_mul 2).mul (hc 1)).mul (hs 2)) (by simp; ring) ?_;
     refine hcg ((((hs 0).const_mul 2).mul (hs 1)).mul (hc 2)) (by simp; ring) ?_] <;>
    (intro ε hε; first | rw [rotRealDir_zero] | rw [rotRealDir_one] | rw [rotRealDir_two]
     simp only [piRay_apply, hpi, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]; field_simp)

/-- Directional limit of `rotStrainGreen` along any ray `piRay u ε` into $(\pi, \pi, \pi)$ for
which the acoustic tensor at `piRayDir u` is invertible (Eq. `eq:G_ij_theta_phi`). -/
theorem tendsto_rotStrainGreen_piRay (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    {u : Fin 3 → ℝ} (hdet : (Elasticity.acousticTensor lam0 (piRayDir u)).det ≠ 0)
    (i j k l : Fin 3) : Filter.Tendsto (fun ε : ℝ ↦ rotStrainGreen lam0 (piRay u ε) i j k l)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((piRayStrainGreenLimit lam0 u i j k l : ℝ) : ℂ)) := by
  have hv := tendsto_scaled_rotRealDir_piRay u
  have hQ : Filter.Tendsto (fun ε : ℝ ↦ (ε ^ 4)⁻¹ • rotInvGreen lam0 (piRay u ε))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (Elasticity.acousticTensor lam0 (piRayDir u))) := by
    rw [tendsto_matrix_iff]; intro a b; rw [Elasticity.acousticTensor_apply]
    exact (tendsto_finsetSum _ fun c _ ↦ tendsto_finsetSum _ fun d _ ↦
      ((hv c).mul tendsto_const_nhds).mul (hv d)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Matrix.smul_apply, smul_eq_mul, rotInvGreen_apply, Elasticity.acousticTensor_apply,
        Finset.mul_sum, Pi.smul_apply]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by
        field_simp [Set.mem_compl_singleton_iff.mp hε])
  exact tendsto_rotStrainGreen_of_dir_and_green (scale := fun ε ↦ ε ^ 2)
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact pow_ne_zero 2 hε) hv
    ((tendsto_matrix_inv_fin_three hQ hdet).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [rotGreen_eq_inv, smul_inv_fin_three (inv_ne_zero (pow_ne_zero 4
        (Set.mem_compl_singleton_iff.mp hε))), inv_inv, show (ε ^ 2) ^ 2 = ε ^ 4 by ring])) i j k l

private lemma not_exists_tendsto_pi_of_limit_ne (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    {u₁ u₂ : Fin 3 → ℝ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hd₁ : (Elasticity.acousticTensor lam0 (piRayDir u₁)).det ≠ 0)
    (hd₂ : (Elasticity.acousticTensor lam0 (piRayDir u₂)).det ≠ 0) {i j k l : Fin 3}
    (hne : piRayStrainGreenLimit lam0 u₁ i j k l ≠ piRayStrainGreenLimit lam0 u₂ i j k l) :
    ¬ ∃ L : ℂ, Filter.Tendsto (fun q : Fin 3 → ℝ ↦ rotStrainGreen lam0 q i j k l)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L) :=
  not_exists_tendsto_of_two_rays hne (tendsto_affineRay_nhdsWithin (fun _ ↦ Real.pi) u₁ hu₁)
    (tendsto_affineRay_nhdsWithin (fun _ ↦ Real.pi) u₂ hu₂)
    (tendsto_rotStrainGreen_piRay lam0 hd₁ i j k l) (tendsto_rotStrainGreen_piRay lam0 hd₂ i j k l)

private noncomputable def piRayU1 : Fin 3 → ℝ := ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2]
private noncomputable def piRayU2 : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
private noncomputable def piRayU3 : Fin 3 → ℝ := fun _ ↦ 1 / Real.sqrt 3
private lemma piRayU1_ne_zero : piRayU1 ≠ 0 :=
  fun h ↦ by have := congrFun h 1; simp [piRayU1] at this
private lemma piRayDir_sq2 : (2 : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 4⁻¹ := by
  rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
private lemma piRayDir_sq3 : (2 : ℝ)⁻¹ * (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 6⁻¹ := by
  rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
private lemma piRayDir_u1 : piRayDir piRayU1 = ![1 / 4, 0, 0] := by
  ext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp [piRayU1, piRayDir_sq2]
private lemma piRayDir_u2 : piRayDir piRayU2 = ![0, 0, 1 / 4] := by
  ext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp [piRayU2, piRayDir_sq2]
private lemma piRayDir_u3 : piRayDir piRayU3 = ![1 / 6, 1 / 6, 1 / 6] := by
  ext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp [piRayU3, piRayDir_sq3]
private lemma acousticTensor_cubic_u1 (C₁₁ C₁₂ C₄₄ : ℝ) :
    Elasticity.acousticTensor (cubicTensor C₁₁ C₁₂ C₄₄) (piRayDir piRayU1) =
      Matrix.diagonal ![C₁₁ / 16, C₄₄ / 16, C₄₄ / 16] := by
  rw [acousticTensor_cubicTensor_eq, piRayDir_u1]; ext i j
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;> simp <;> ring
private lemma det_diag3_ne_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (Matrix.diagonal ![a, b, c]).det ≠ 0 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_three]
  exact mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne'
private lemma det_acousticTensor_cubic_u1_ne_zero {C₁₁ C₁₂ C₄₄ : ℝ} (h11 : 0 < C₁₁)
    (h44 : 0 < C₄₄) : (Elasticity.acousticTensor (cubicTensor C₁₁ C₁₂ C₄₄)
      (piRayDir piRayU1)).det ≠ 0 := by
  rw [acousticTensor_cubic_u1]
  exact det_diag3_ne_zero (by positivity) (by positivity) (by positivity)
private lemma inv_diagonal_fin3 {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i ↦ (d i)⁻¹ := Matrix.inv_eq_right_inv <| by
  rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, hd]

/-- Discontinuity of Voigt component $G_{11}$ at $(\pi, \pi, \pi)$ along unit rays
`![0, 1/√2, 1/√2]` (limit $C_{11}^{-1} > 0$) and `![1/√2, 1/√2, 0]` (limit $0$). -/
theorem not_exists_tendsto_rotStrainGreen_11_pi {C₁₁ C₁₂ C₄₄ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) : ¬ ∃ L : ℂ, Filter.Tendsto
      (fun q : Fin 3 → ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q 0 0 0 0)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L) := by
  have hQ₂ : Elasticity.acousticTensor (cubicTensor C₁₁ C₁₂ C₄₄) (piRayDir piRayU2) =
      Matrix.diagonal ![C₄₄ / 16, C₄₄ / 16, C₁₁ / 16] := by
    rw [acousticTensor_cubicTensor_eq, piRayDir_u2]; ext i j; rcases fin3_eq i with rfl | rfl |
      rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;> simp <;> ring
  have hlim₁ : piRayStrainGreenLimit (cubicTensor C₁₁ C₁₂ C₄₄) piRayU1 0 0 0 0 = C₁₁⁻¹ := by
    simp only [piRayStrainGreenLimit_apply]; rw [acousticTensor_cubic_u1, inv_diagonal_fin3
      (fun i ↦ by rcases fin3_eq i with rfl | rfl | rfl <;> simp only [Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
        positivity), piRayDir_u1]
    simp only [Matrix.cons_val_zero, Matrix.diagonal_apply_eq, inv_div]; field_simp [h11.ne']; ring
  exact not_exists_tendsto_pi_of_limit_ne _ piRayU1_ne_zero
    (fun (h : piRayU2 = 0) ↦ by have := congrFun h 0; simp [piRayU2] at this)
    (det_acousticTensor_cubic_u1_ne_zero h11 h44)
    (by rw [hQ₂]; exact det_diag3_ne_zero (by positivity) (by positivity) (by positivity))
    (by rw [hlim₁, piRayStrainGreenLimit_apply, piRayDir_u2]; simp [inv_ne_zero h11.ne'])

private lemma piRayU3_inv_and_det {C₁₁ C₁₂ C₄₄ : ℝ} (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂)
    (hadd : 0 < C₁₁ + 2 * C₁₂) :
    let a : ℝ := C₁₁ - C₁₂ + C₄₄
    let b : ℝ := C₁₂ + C₄₄
    (Elasticity.acousticTensor (cubicTensor C₁₁ C₁₂ C₄₄) (piRayDir piRayU3))⁻¹ =
        (Matrix.of fun i j : Fin 3 ↦
          (36 : ℝ) * ((if i = j then a⁻¹ else 0) - b / (a * (a + 3 * b)))) ∧
      (Elasticity.acousticTensor (cubicTensor C₁₁ C₁₂ C₄₄) (piRayDir piRayU3)).det ≠ 0 := by
  intro a b
  have ⟨ha, hab, hab1, hab2⟩ : 0 < a ∧ 0 < a + 3 * b ∧ a + b * 3 ≠ 0 ∧ b * 3 + a ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hQ₃ : Elasticity.acousticTensor (cubicTensor C₁₁ C₁₂ C₄₄) (piRayDir piRayU3) =
      Matrix.of fun i j : Fin 3 ↦ (1 / 36 : ℝ) * ((if i = j then a else 0) + b) := by
    rw [acousticTensor_cubicTensor_eq, piRayDir_u3]; ext i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [a, b] <;> ring
  set W₃ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ (36 : ℝ) * ((if i = j then a⁻¹ else 0) - b / (a * (a + 3 * b)))
  have hmul₃ : Elasticity.acousticTensor (cubicTensor C₁₁ C₁₂ C₄₄) (piRayDir piRayU3) * W₃ = 1 := by
    rw [hQ₃]; ext i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      (simp [W₃, Matrix.mul_apply, Fin.sum_univ_three]
       field_simp [ha.ne', hab.ne', hab1, hab2]; ring)
  exact ⟨Matrix.inv_eq_right_inv hmul₃,
    fun hz ↦ by have h1 := congrArg Matrix.det hmul₃; simp [hz] at h1⟩

private lemma piRayU3_ne_zero : piRayU3 ≠ 0 :=
  fun h ↦ by have := congrFun h 0; simp [piRayU3] at this

private lemma piRayStrainGreenLimit_cubic_u1 {C₁₁ C₁₂ C₄₄ : ℝ} (h11 : 0 < C₁₁) (h44 : 0 < C₄₄)
    (i j k l : Fin 3) :
    let d : Fin 3 → ℝ := ![16 / C₁₁, 16 / C₄₄, 16 / C₄₄]
    let v : Fin 3 → ℝ := ![1 / 4, 0, 0]
    piRayStrainGreenLimit (cubicTensor C₁₁ C₁₂ C₄₄) piRayU1 i j k l = (1 / 4 : ℝ) *
      (v i * (if j = k then d j else 0) * v l + v j * (if i = k then d i else 0) * v l +
       v i * (if j = l then d j else 0) * v k + v j * (if i = l then d i else 0) * v k) := by
  intro d v
  simp only [piRayStrainGreenLimit_apply]
  rw [acousticTensor_cubic_u1, inv_diagonal_fin3 (fun m ↦ by
    rcases fin3_eq m with rfl | rfl | rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> positivity), piRayDir_u1]
  have hd : ∀ m : Fin 3, (![C₁₁ / 16, C₄₄ / 16, C₄₄ / 16] m)⁻¹ = d m := fun m ↦ by
    rcases fin3_eq m with rfl | rfl | rfl <;>
      simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, inv_div]
  simp only [Matrix.diagonal_apply, hd]; rfl

private lemma piRayStrainGreenLimit_cubic_u1_zero {C₁₁ C₁₂ C₄₄ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) {i j k l : Fin 3}
    (h : (i ≠ 0 ∧ j ≠ 0) ∨ (k ≠ 0 ∧ l ≠ 0) ∨ (i = 0 ∧ j = 0 ∧ k ≠ l)) :
    piRayStrainGreenLimit (cubicTensor C₁₁ C₁₂ C₄₄) piRayU1 i j k l = 0 := by
  rw [piRayStrainGreenLimit_cubic_u1 h11 h44]
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    rcases fin3_eq k with rfl | rfl | rfl <;> rcases fin3_eq l with rfl | rfl | rfl <;>
    first | exact absurd h (by decide) |
      (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring)

private lemma piRayStrainGreenLimit_cubic_u3 {C₁₁ C₁₂ C₄₄ : ℝ} (h44 : 0 < C₄₄)
    (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + 2 * C₁₂) (i j k l : Fin 3) :
    let a : ℝ := C₁₁ - C₁₂ + C₄₄
    let b : ℝ := C₁₂ + C₄₄
    let w : Fin 3 → Fin 3 → ℝ := fun r s ↦ (if r = s then a⁻¹ else 0) - b / (a * (a + 3 * b))
    piRayStrainGreenLimit (cubicTensor C₁₁ C₁₂ C₄₄) piRayU3 i j k l =
      (1 / 4 : ℝ) * (w j k + w i k + w j l + w i l) := by
  intro a b w
  simp only [piRayStrainGreenLimit_apply]
  rw [(piRayU3_inv_and_det h44 hsub hadd).1, piRayDir_u3]
  have hv : ∀ m : Fin 3, (![1 / 6, 1 / 6, 1 / 6] : Fin 3 → ℝ) m = 1 / 6 := fun m ↦ by
    fin_cases m <;> rfl
  simp only [hv, Matrix.of_apply]; ring

private lemma piRayU3_lim_twoDiag_ne_zero {a b : ℝ} (ha : 0 < a) (hab : 0 < a + 3 * b)
    (hab' : 0 < a + b) :
    (1 / 4 : ℝ) * ((a⁻¹ - b / (a * (a + 3 * b))) + (a⁻¹ - b / (a * (a + 3 * b))) +
      -(b / (a * (a + 3 * b))) + -(b / (a * (a + 3 * b)))) ≠ 0 := by
  have h1 : b * 3 + a ≠ 0 := by linarith
  have h2 : a + b * 3 ≠ 0 := by linarith
  have heq : (1 / 4 : ℝ) * ((a⁻¹ - b / (a * (a + 3 * b))) + (a⁻¹ - b / (a * (a + 3 * b))) +
      -(b / (a * (a + 3 * b))) + -(b / (a * (a + 3 * b)))) =
      (a + b) / (2 * a * (a + 3 * b)) := by
    field_simp [ha.ne', hab.ne', h1, h2]; ring
  rw [heq]; exact ne_of_gt (by positivity)

private lemma piRayU3_lim_oneDiag_ne_zero {a b : ℝ} (ha : 0 < a) (hab : 0 < a + 3 * b)
    (hsub : a - b ≠ 0) :
    (1 / 4 : ℝ) * (-(b / (a * (a + 3 * b))) + -(b / (a * (a + 3 * b))) +
      (a⁻¹ - b / (a * (a + 3 * b))) + -(b / (a * (a + 3 * b)))) ≠ 0 := by
  have h1 : b * 3 + a ≠ 0 := by linarith
  have h2 : a + b * 3 ≠ 0 := by linarith
  have heq : (1 / 4 : ℝ) * (-(b / (a * (a + 3 * b))) + -(b / (a * (a + 3 * b))) +
      (a⁻¹ - b / (a * (a + 3 * b))) + -(b / (a * (a + 3 * b)))) =
      (a - b) / (4 * a * (a + 3 * b)) := by
    field_simp [ha.ne', hab.ne', h1, h2]; ring
  rw [heq]; exact div_ne_zero hsub (by positivity)

private lemma not_exists_tendsto_pi_u1_u3 {C₁₁ C₁₂ C₄₄ : ℝ} (h11 : 0 < C₁₁) (h44 : 0 < C₄₄)
    (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + 2 * C₁₂) {i j k l : Fin 3}
    (h1 : piRayStrainGreenLimit (cubicTensor C₁₁ C₁₂ C₄₄) piRayU1 i j k l = 0)
    (h3 : piRayStrainGreenLimit (cubicTensor C₁₁ C₁₂ C₄₄) piRayU3 i j k l ≠ 0) :
    ¬ ∃ L : ℂ, Filter.Tendsto
      (fun q : Fin 3 → ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q i j k l)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L) :=
  not_exists_tendsto_pi_of_limit_ne _ piRayU1_ne_zero piRayU3_ne_zero
    (det_acousticTensor_cubic_u1_ne_zero h11 h44) (piRayU3_inv_and_det h44 hsub hadd).2
    (by rw [h1]; exact h3.symm)

/-- Discontinuity of the $L$-regular Voigt component $G_{14}$ (index `(0, 0, 1, 2)`) at
$(\pi, \pi, \pi)$ along unit rays `![0, 1/√2, 1/√2]` and `![1/√3, 1/√3, 1/√3]`. -/
theorem not_exists_tendsto_rotStrainGreen_14_pi {C₁₁ C₁₂ C₄₄ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + 2 * C₁₂)
    (hoff : C₁₂ + C₄₄ ≠ 0) : ¬ ∃ L : ℂ, Filter.Tendsto
      (fun q : Fin 3 → ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q 0 0 1 2)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L) := by
  set a : ℝ := C₁₁ - C₁₂ + C₄₄; set b : ℝ := C₁₂ + C₄₄
  have ha : 0 < a := by linarith
  have hab : 0 < a + 3 * b := by linarith
  refine not_exists_tendsto_pi_u1_u3 h11 h44 hsub hadd
    (piRayStrainGreenLimit_cubic_u1_zero h11 h44 (by decide)) ?_
  rw [piRayStrainGreenLimit_cubic_u3 h44 hsub hadd]
  have hlim : (1 / 4 : ℝ) *
      (((if (0 : Fin 3) = 1 then a⁻¹ else 0) - b / (a * (a + 3 * b))) +
       ((if (0 : Fin 3) = 1 then a⁻¹ else 0) - b / (a * (a + 3 * b))) +
       ((if (0 : Fin 3) = 2 then a⁻¹ else 0) - b / (a * (a + 3 * b))) +
       ((if (0 : Fin 3) = 2 then a⁻¹ else 0) - b / (a * (a + 3 * b)))) =
      -b / (a * (a + 3 * b)) := by
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_sub]
    field_simp [ha.ne', hab.ne']; ring
  rw [hlim]; exact div_ne_zero (neg_ne_zero.mpr hoff) (mul_ne_zero ha.ne' hab.ne')

private lemma not_exists_tendsto_rotStrainGreen_12_pi {C₁₁ C₁₂ C₄₄ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + 2 * C₁₂)
    (hoff : C₁₂ + C₄₄ ≠ 0) : ¬ ∃ L : ℂ, Filter.Tendsto
      (fun q : Fin 3 → ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q 0 0 1 1)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L) := by
  set a : ℝ := C₁₁ - C₁₂ + C₄₄; set b : ℝ := C₁₂ + C₄₄
  have ha : 0 < a := by linarith
  have hab : 0 < a + 3 * b := by linarith
  refine not_exists_tendsto_pi_u1_u3 h11 h44 hsub hadd
    (piRayStrainGreenLimit_cubic_u1_zero h11 h44 (by decide)) ?_
  rw [piRayStrainGreenLimit_cubic_u3 h44 hsub hadd]
  have hlim : (1 / 4 : ℝ) *
      (((if (0 : Fin 3) = 1 then a⁻¹ else 0) - b / (a * (a + 3 * b))) +
       ((if (0 : Fin 3) = 1 then a⁻¹ else 0) - b / (a * (a + 3 * b))) +
       ((if (0 : Fin 3) = 1 then a⁻¹ else 0) - b / (a * (a + 3 * b))) +
       ((if (0 : Fin 3) = 1 then a⁻¹ else 0) - b / (a * (a + 3 * b)))) =
      -b / (a * (a + 3 * b)) := by
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_sub]
    field_simp [ha.ne', hab.ne']; ring
  rw [hlim]; exact div_ne_zero (neg_ne_zero.mpr hoff) (mul_ne_zero ha.ne' hab.ne')

private lemma not_exists_tendsto_rotStrainGreen_15_pi {C₁₁ C₁₂ C₄₄ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + 2 * C₁₂) :
    ¬ ∃ L : ℂ, Filter.Tendsto
      (fun q : Fin 3 → ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q 0 0 0 2)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L) := by
  refine not_exists_tendsto_pi_u1_u3 h11 h44 hsub hadd
    (piRayStrainGreenLimit_cubic_u1_zero h11 h44 (by decide)) ?_
  rw [piRayStrainGreenLimit_cubic_u3 h44 hsub hadd]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_sub]
  exact piRayU3_lim_twoDiag_ne_zero (by linarith) (by linarith) (by linarith)

private lemma not_exists_tendsto_rotStrainGreen_16_pi {C₁₁ C₁₂ C₄₄ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + 2 * C₁₂) :
    ¬ ∃ L : ℂ, Filter.Tendsto
      (fun q : Fin 3 → ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q 0 0 0 1)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L) := by
  refine not_exists_tendsto_pi_u1_u3 h11 h44 hsub hadd
    (piRayStrainGreenLimit_cubic_u1_zero h11 h44 (by decide)) ?_
  rw [piRayStrainGreenLimit_cubic_u3 h44 hsub hadd]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_sub]
  exact piRayU3_lim_twoDiag_ne_zero (by linarith) (by linarith) (by linarith)

private lemma not_exists_tendsto_rotStrainGreen_66_pi {C₁₁ C₁₂ C₄₄ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) : ¬ ∃ L : ℂ, Filter.Tendsto
      (fun q : Fin 3 → ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q 0 1 0 1)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L) := by
  have hQ₂ : Elasticity.acousticTensor (cubicTensor C₁₁ C₁₂ C₄₄) (piRayDir piRayU2) =
      Matrix.diagonal ![C₄₄ / 16, C₄₄ / 16, C₁₁ / 16] := by
    rw [acousticTensor_cubicTensor_eq, piRayDir_u2]; ext i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp <;> ring
  have hlim₁ : piRayStrainGreenLimit (cubicTensor C₁₁ C₁₂ C₄₄) piRayU1 0 1 0 1 =
      (4 * C₄₄)⁻¹ := by
    rw [piRayStrainGreenLimit_cubic_u1 h11 h44]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [h44.ne']; ring
  exact not_exists_tendsto_pi_of_limit_ne _ piRayU1_ne_zero
    (fun (h : piRayU2 = 0) ↦ by have := congrFun h 0; simp [piRayU2] at this)
    (det_acousticTensor_cubic_u1_ne_zero h11 h44)
    (by rw [hQ₂]; exact det_diag3_ne_zero (by positivity) (by positivity) (by positivity))
    (by rw [hlim₁, piRayStrainGreenLimit_apply, piRayDir_u2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero, ne_eq,
          inv_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
        exact h44.ne')

private def piRayU5 : Fin 3 → ℝ := ![1, 1, 2]
private lemma piRayU5_ne_zero : piRayU5 ≠ 0 :=
  fun h ↦ by have := congrFun h 0; simp [piRayU5] at this
private lemma piRayDir_u5 : piRayDir piRayU5 = ![1, 1, 1 / 2] := by
  ext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp [piRayU5]

private lemma not_exists_tendsto_rotStrainGreen_45_pi {C₁₁ C₁₂ C₄₄ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + 2 * C₁₂) :
    ¬ ∃ L : ℂ, Filter.Tendsto
      (fun q : Fin 3 → ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q 1 2 0 2)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L) := by
  by_cases h12 : C₁₁ - 2 * C₁₂ = 0
  · set c : ℝ := C₁₂
    set z : ℝ := C₄₄
    have hc : 0 < c := by linarith
    have hz : 0 < z := h44
    have h2c : C₁₁ = 2 * c := by linarith
    set d₁ : ℝ := 4 * c + z
    set d₂ : ℝ := 8 * c ^ 2 + 49 * c * z + 32 * z ^ 2
    have hd1 : 0 < d₁ := by positivity
    have hd2 : 0 < d₂ := by positivity
    have hQ₅ : Elasticity.acousticTensor (cubicTensor C₁₁ C₁₂ C₄₄) (piRayDir piRayU5) =
        !![(8 * c + 5 * z) / 4, (4 * c + 4 * z) / 4, (2 * c + 2 * z) / 4;
          (4 * c + 4 * z) / 4, (8 * c + 5 * z) / 4, (2 * c + 2 * z) / 4;
          (2 * c + 2 * z) / 4, (2 * c + 2 * z) / 4, (2 * c + 8 * z) / 4] := by
      rw [acousticTensor_cubicTensor_eq, piRayDir_u5, h2c]
      ext i j; rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
        simp [c, z] <;> ring
    let w00 : ℝ := 2 * (12 * c ^ 2 + 66 * c * z + 36 * z ^ 2) / (d₁ * d₂)
    let w01 : ℝ := -8 * (c ^ 2 + 8 * c * z + 7 * z ^ 2) / (d₁ * d₂)
    let w02 : ℝ := -2 * (2 * c + 2 * z) * d₁ / (d₁ * d₂)
    let w22 : ℝ := 6 * d₁ * (4 * c + 3 * z) / (d₁ * d₂)
    let W₅ : Matrix (Fin 3) (Fin 3) ℝ :=
      !![w00, w01, w02; w01, w00, w02; w02, w02, w22]
    have hmul₅ :
        Elasticity.acousticTensor (cubicTensor C₁₁ C₁₂ C₄₄) (piRayDir piRayU5) * W₅ = 1 := by
      rw [hQ₅]; ext i j
      rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
        (simp [W₅, w00, w01, w02, w22, Matrix.mul_apply, Fin.sum_univ_three]
         field_simp [hd1.ne', hd2.ne']; ring)
    have hlim₅ : piRayStrainGreenLimit (cubicTensor C₁₁ C₁₂ C₄₄) piRayU5 1 2 0 2 =
        3 * c * (13 * c + 10 * z) / (2 * d₁ * d₂) := by
      simp only [piRayStrainGreenLimit_apply]
      rw [Matrix.inv_eq_right_inv hmul₅, piRayDir_u5]
      simp [W₅, w01, w02, w22]; field_simp [hd1.ne', hd2.ne']; ring
    exact not_exists_tendsto_pi_of_limit_ne _ piRayU1_ne_zero piRayU5_ne_zero
      (det_acousticTensor_cubic_u1_ne_zero h11 h44)
      (fun hdz ↦ by
        have h1 := congrArg Matrix.det hmul₅
        have hdz' :
            (Elasticity.acousticTensor (cubicTensor C₁₁ C₁₂ C₄₄) (piRayDir piRayU5)).det = 0 :=
          hdz
        rw [Matrix.det_mul, hdz', zero_mul] at h1
        exact absurd h1 (by norm_num))
      (fun heq ↦ by
        rw [piRayStrainGreenLimit_cubic_u1_zero h11 h44 (by decide), hlim₅] at heq
        exact absurd heq.symm (ne_of_gt (by positivity)))
  · refine not_exists_tendsto_pi_u1_u3 h11 h44 hsub hadd
      (piRayStrainGreenLimit_cubic_u1_zero h11 h44 (by decide)) ?_
    rw [piRayStrainGreenLimit_cubic_u3 h44 hsub hadd]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_sub]
    exact piRayU3_lim_oneDiag_ne_zero (by linarith) (by linarith) (fun h ↦ h12 (by linarith))

private lemma not_exists_tendsto_rotStrainGreen_pi_orbit {C₁₁ C₁₂ C₄₄ : ℝ}
    (p : Fin 6 × Fin 6)
    (hno : ¬ ∃ L : ℂ, Filter.Tendsto (fun q : Fin 3 → ℝ ↦
        rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q (Elasticity.voigtIdx p.1).1
          (Elasticity.voigtIdx p.1).2 (Elasticity.voigtIdx p.2).1 (Elasticity.voigtIdx p.2).2)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L))
    {q : Fin 6 × Fin 6}
    (hq : q = p ∨ cycVoigtPair q = p ∨ cycVoigtPair (cycVoigtPair q) = p) :
    ¬ ∃ L : ℂ, Filter.Tendsto (fun x : Fin 3 → ℝ ↦
        rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) x (Elasticity.voigtIdx q.1).1
          (Elasticity.voigtIdx q.1).2 (Elasticity.voigtIdx q.2).1 (Elasticity.voigtIdx q.2).2)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L) := by
  rcases hq with rfl | rfl | rfl
  · exact hno
  · exact not_exists_tendsto_rotStrainGreen_cyc3 hno
  · exact not_exists_tendsto_rotStrainGreen_cyc3 (not_exists_tendsto_rotStrainGreen_cyc3 hno)

private lemma voigtUpperPairs_mem_seven_orbits : ∀ q ∈ voigtUpperPairs,
    (q = (0, 0) ∨ cycVoigtPair q = (0, 0) ∨ cycVoigtPair (cycVoigtPair q) = (0, 0)) ∨
    (q = (5, 5) ∨ cycVoigtPair q = (5, 5) ∨ cycVoigtPair (cycVoigtPair q) = (5, 5)) ∨
    (q = (0, 1) ∨ cycVoigtPair q = (0, 1) ∨ cycVoigtPair (cycVoigtPair q) = (0, 1)) ∨
    (q = (0, 3) ∨ cycVoigtPair q = (0, 3) ∨ cycVoigtPair (cycVoigtPair q) = (0, 3)) ∨
    (q = (0, 4) ∨ cycVoigtPair q = (0, 4) ∨ cycVoigtPair (cycVoigtPair q) = (0, 4)) ∨
    (q = (0, 5) ∨ cycVoigtPair q = (0, 5) ∨ cycVoigtPair (cycVoigtPair q) = (0, 5)) ∨
    (q = (3, 4) ∨ cycVoigtPair q = (3, 4) ∨ cycVoigtPair (cycVoigtPair q) = (3, 4)) := by
  rw [voigtUpperPairs_def]; decide

private lemma mem_disjointVoigtPairs_of_orbit_01 : ∀ q ∈ voigtUpperPairs,
    (q = (0, 1) ∨ cycVoigtPair q = (0, 1) ∨ cycVoigtPair (cycVoigtPair q) = (0, 1)) →
    q ∈ disjointVoigtPairs := by
  rw [voigtUpperPairs_def, disjointVoigtPairs_def]; decide

private lemma mem_disjointVoigtPairs_of_orbit_03 : ∀ q ∈ voigtUpperPairs,
    (q = (0, 3) ∨ cycVoigtPair q = (0, 3) ∨ cycVoigtPair (cycVoigtPair q) = (0, 3)) →
    q ∈ disjointVoigtPairs := by
  rw [voigtUpperPairs_def, disjointVoigtPairs_def]; decide

/-- Discontinuity of **every** symmetric Voigt component $G_{IJ}$ (`p ∈ voigtUpperPairs`,
all 21 components) at $(\pi, \pi, \pi)$ under Born stability, with the sharp guard
`C₁₂ + C₄₄ ≠ 0` on the 6 disjoint-index Voigt pairs `disjointVoigtPairs` (`12, 13, 23, 14, 25, 36`)
and unconditionally on the remaining 15 Voigt pairs (Eq. `eq:G_ij_theta_phi`). -/
theorem not_exists_tendsto_rotStrainGreen_pi_of_mem_voigtUpperPairs {C₁₁ C₁₂ C₄₄ : ℝ}
    (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + 2 * C₁₂)
    {p : Fin 6 × Fin 6} (hp : p ∈ voigtUpperPairs)
    (hoff : p ∈ disjointVoigtPairs → C₁₂ + C₄₄ ≠ 0) :
    ¬ ∃ L : ℂ, Filter.Tendsto (fun q : Fin 3 → ℝ ↦
        rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q (Elasticity.voigtIdx p.1).1
          (Elasticity.voigtIdx p.1).2 (Elasticity.voigtIdx p.2).1
          (Elasticity.voigtIdx p.2).2)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L) := by
  have h11 : 0 < C₁₁ := by linarith
  rcases voigtUpperPairs_mem_seven_orbits p hp with h | h | h | h | h | h | h
  · exact not_exists_tendsto_rotStrainGreen_pi_orbit (0, 0) (by
      simpa only [Elasticity.voigtIdx_zero] using
        not_exists_tendsto_rotStrainGreen_11_pi h11 h44) h
  · exact not_exists_tendsto_rotStrainGreen_pi_orbit (5, 5) (by
      simpa only [Elasticity.voigtIdx_five] using
        not_exists_tendsto_rotStrainGreen_66_pi h11 h44) h
  · exact not_exists_tendsto_rotStrainGreen_pi_orbit (0, 1) (by
      simpa only [Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one] using
        not_exists_tendsto_rotStrainGreen_12_pi h11 h44 hsub hadd
          (hoff (mem_disjointVoigtPairs_of_orbit_01 p hp h))) h
  · exact not_exists_tendsto_rotStrainGreen_pi_orbit (0, 3) (by
      simpa only [Elasticity.voigtIdx_zero, Elasticity.voigtIdx_three] using
        not_exists_tendsto_rotStrainGreen_14_pi h11 h44 hsub hadd
          (hoff (mem_disjointVoigtPairs_of_orbit_03 p hp h))) h
  · exact not_exists_tendsto_rotStrainGreen_pi_orbit (0, 4) (by
      simpa only [Elasticity.voigtIdx_zero, Elasticity.voigtIdx_four] using
        not_exists_tendsto_rotStrainGreen_15_pi h11 h44 hsub hadd) h
  · exact not_exists_tendsto_rotStrainGreen_pi_orbit (0, 5) (by
      simpa only [Elasticity.voigtIdx_zero, Elasticity.voigtIdx_five] using
        not_exists_tendsto_rotStrainGreen_16_pi h11 h44 hsub hadd) h
  · exact not_exists_tendsto_rotStrainGreen_pi_orbit (3, 4) (by
      simpa only [Elasticity.voigtIdx_three, Elasticity.voigtIdx_four] using
        not_exists_tendsto_rotStrainGreen_45_pi h11 h44 hsub hadd) h

/-- Literal `.tex` counterexample at $(\pi, \pi, \pi)$: when `C₁₂ + C₄₄ = 0`, all 6 Voigt
components `p ∈ disjointVoigtPairs` (`12, 13, 23, 14, 25, 36`) converge continuously to `0`
at `(π, π, π)`. -/
theorem exists_tendsto_rotStrainGreen_pi_of_add_eq_zero {C₁₁ C₁₂ C₄₄ : ℝ}
    (hdiag : C₁₂ + C₄₄ = 0) {p : Fin 6 × Fin 6} (hp : p ∈ disjointVoigtPairs) :
    ∃ L : ℂ, Filter.Tendsto (fun q : Fin 3 → ℝ ↦
        rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) q (Elasticity.voigtIdx p.1).1
          (Elasticity.voigtIdx p.1).2 (Elasticity.voigtIdx p.2).1 (Elasticity.voigtIdx p.2).2)
      (nhdsWithin (fun _ : Fin 3 ↦ Real.pi) {fun _ : Fin 3 ↦ Real.pi}ᶜ) (nhds L) :=
  exists_tendsto_rotStrainGreen_of_add_eq_zero hdiag hp (fun _ : Fin 3 ↦ Real.pi)

end PiPointDiscontinuity

/-! ### 7. Continuous Integral Scaling Identity -/
section ContinuousIntegralScaling

/-- Continuous-limit real-space approximation
$G_{24}(0, l_2, l_3) = \exp(i\pi(l_2 + l_3))\, I(l_2, l_3)$ from Eq. `eq:G_ij_r_continuous`. -/
noncomputable def g24ContinuousIntegral (cInt : ℝ → ℝ → ℂ) (l₂ l₃ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (Real.pi : ℂ) * ((l₂ : ℂ) + (l₃ : ℂ))) * cInt l₂ l₃
theorem g24ContinuousIntegral_def (cInt : ℝ → ℝ → ℂ) (l₂ : ℝ) :
    g24ContinuousIntegral cInt l₂ = fun l₃ : ℝ ↦
      Complex.exp (Complex.I * (Real.pi : ℂ) * ((l₂ : ℂ) + (l₃ : ℂ))) * cInt l₂ l₃ := by rfl
@[simp, grind =] theorem g24ContinuousIntegral_apply (cInt : ℝ → ℝ → ℂ) (l₂ l₃ : ℝ) :
    g24ContinuousIntegral cInt l₂ l₃ =
      Complex.exp (Complex.I * (Real.pi : ℂ) * ((l₂ : ℂ) + (l₃ : ℂ))) * cInt l₂ l₃ := by rfl

/-- Exact scaling identity for `g24ContinuousIntegral`: scaling `(l₂, l₃) ↦ (s * l₂, s * l₃)`
yields the prefactor `s⁻² * exp(i π (s - 1)(l₂ + l₃))`. -/
theorem g24ContinuousIntegral_scale {cInt : ℝ → ℝ → ℂ}
    (hscale : ∀ {s : ℝ}, 0 < s → ∀ l₂ l₃, cInt (s * l₂) (s * l₃) = (s : ℂ)⁻¹ ^ 2 * cInt l₂ l₃)
    {s : ℝ} (hs : 0 < s) (l₂ l₃ : ℝ) :
    g24ContinuousIntegral cInt (s * l₂) (s * l₃) =
      (s : ℂ)⁻¹ ^ 2 * Complex.exp (Complex.I * (Real.pi : ℂ) * ((s : ℂ) - 1) *
        ((l₂ : ℂ) + (l₃ : ℂ))) * g24ContinuousIntegral cInt l₂ l₃ := by
  rw [g24ContinuousIntegral_apply, g24ContinuousIntegral_apply, hscale hs,
    show Complex.I * (Real.pi : ℂ) * ((s * l₂ : ℝ) + (s * l₃ : ℝ)) = Complex.I * (Real.pi : ℂ) *
      ((s : ℂ) - 1) * ((l₂ : ℂ) + (l₃ : ℂ)) + Complex.I * (Real.pi : ℂ) *
      ((l₂ : ℂ) + (l₃ : ℂ)) by push_cast; ring, Complex.exp_add]; ring

end ContinuousIntegralScaling

end Papers.arxiv_2405_11168
