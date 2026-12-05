module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dymond, Vojtěch Kaluža, "Planar
   bilipschitz extension from separated nets", arXiv:2410.22294,
   https://arxiv.org/abs/2410.22294, DOI: https://doi.org/10.1112/jlms.70540. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Holder.PlanarBiLipschitz.Kovalev
public import PaperLib.Analysis.PlanarBiLipschitz.Switching
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.PlanarBiLipschitz.PiecewiseAffine
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Simultaneous Switching and Planar Bi-Lipschitz Preliminaries (`arXiv:2410.22294`)

This module formalizes the simultaneous point-switching tool and the planar bi-Lipschitz
preliminaries from Dymond and Kaluža (`arXiv:2410.22294`,
`2d_p.tex`): simultaneous point switching in pairwise disjoint open
segment thickenings, the piecewise-affine curve bi-Lipschitz criterion, the `10`-bi-Lipschitz
bijection between the closed unit disk and the unit square, Kovalev's unit-square boundary
extension and component-preserving line straightening, and transition-point / frontier gluing of
Lipschitz and bi-Lipschitz mappings in `ℝ²`.

Simultaneous switching (`exists_simultaneous_switching`), the piecewise-affine curve criterion
(`symmBiLipschitzWith_piecewiseAffine_criterion`), the disk-to-square bijection
(`exists_ten_bilipschitz_disk_to_unitSquare`), and the gluing and sharpness lemmas
(`dist_le_mul_gluePair_of_transition`, `one_le_of_transition_nonempty`,
`not_lipschitz_gluePair_of_lt_one_counterexample`,
`symmBiLipschitzOnWith_gluePair_of_frontier_subset`) hold under standard Lean axioms; the
unit-square boundary extension and line-straightening theorems
(`exists_unitSquare_boundary_extension`, `exists_line_straightening`) additionally depend on
Kovalev's published circle-to-disk and line-to-plane bi-Lipschitz extension megatheorems
(`EuclideanSpace.exists_kovalev_circle_extension` and
`EuclideanSpace.exists_kovalev_line_extension`).

## Main declarations

- `Papers.arxiv_2410_22294.exists_simultaneous_switching`: simultaneous bi-Lipschitz swapping of
  points `x ∈ X` with targets `y x` inside pairwise disjoint open segment thickenings.
- `Papers.arxiv_2410_22294.symmBiLipschitzWith_piecewiseAffine_criterion`: sufficient conditions
  for a piecewise-affine curve `γ : ℝ → ℝ²` to be globally symmetrically bi-Lipschitz under either
  a coarse far-away lower bound or a node bi-Lipschitz condition.
- `Papers.arxiv_2410_22294.exists_ten_bilipschitz_disk_to_unitSquare`: `10`-bi-Lipschitz
  bijection between `closedBall 0 1` and `[0, 1]²`.
- `Papers.arxiv_2410_22294.exists_unitSquare_boundary_extension`:
  `(2 * 10 ^ 16 * L)`-bi-Lipschitz extension from `∂[0, 1]²` to `[0, 1]²`.
- `Papers.arxiv_2410_22294.exists_line_straightening`: `(2000 * L)`-bi-Lipschitz straightening
  of an `L`-bi-Lipschitz curve `ξ : ℝ → ℝ²` sending complementary components `W_minus, W_plus`
  onto the open lower and upper half-planes.
- `Papers.arxiv_2410_22294.dist_le_mul_gluePair_of_transition`,
  `Papers.arxiv_2410_22294.one_le_of_transition_nonempty`,
  `Papers.arxiv_2410_22294.not_lipschitz_gluePair_of_lt_one_counterexample`,
  `Papers.arxiv_2410_22294.symmBiLipschitzOnWith_gluePair_of_frontier_subset`: Lipschitz and
  bi-Lipschitz gluing of compatible planar maps via `Set.gluePair`, automatic `1 ≤ C` when both
  relative complements are nonempty, and a concrete planar counterexample for `0 < C < 1` when
  `A₁ \ A₂ = ∅`.

## Source correspondence

- `2d_p.tex` (`arXiv:2410.22294`):
  `\label{thm:simultaneous_switching}`,
  `\label{cor:gluing_bilip}`.

## Formalization Notes

- In `\label{lem:gluing_lip}` (`2d_p.tex` L518), when `A₁ \ A₂ = ∅` or `A₂ \ A₁ = ∅` the
  cross-transition hypothesis holds vacuously for `0 < C < 1`, whereas `(C * L)`-Lipschitzness on
  `A₁ ∪ A₂` requires `1 ≤ C` (`not_lipschitz_gluePair_of_lt_one_counterexample`); whenever both
  `A₁ \ A₂` and `A₂ \ A₁` are nonempty, the triangle inequality forces `1 ≤ C` automatically
  (`one_le_of_transition_nonempty`), and `dist_le_mul_gluePair_of_transition` states `1 ≤ C`.
-/

public section

open EuclideanSpace Filter MeasureTheory Metric PaperLib.EuclideanSpace Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2410_22294

/-- Given `X ⊆ ℝ²`, targets `y : ℝ² → ℝ²`, and positive radii `r : ℝ² → ℝ` whose open segment
thickenings `segmentThickening x (y x) (r x)` are pairwise disjoint over `x ∈ X`, with
`r x ≤ ‖y x - x‖ / 2` for active points `y x ≠ x` and bounded active ratio `‖y x - x‖ / r x`,
there exists a bi-Lipschitz map `Γ : ℝ² → ℝ²` swapping `x` and `y x` for all `x ∈ X`, fixing all
points outside the active thickenings, and having symmetric bi-Lipschitz constant at most
`max 1 (sSup ((fun x ↦ 4 * ‖y x - x‖ ^ 2 / (r x) ^ 2) '' {x ∈ X | y x ≠ x}))`. -/
theorem exists_simultaneous_switching {X : Set (EuclideanSpace ℝ (Fin 2))}
    {y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {r : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hr_pos : ∀ x ∈ X, 0 < r x)
    (hdisj : X.PairwiseDisjoint (fun x ↦ segmentThickening x (y x) (r x)))
    (hr_le : ∀ x ∈ X, y x ≠ x → r x ≤ ‖y x - x‖ / 2)
    (hbdd : BddAbove ((fun x ↦ ‖y x - x‖ / r x) '' {x ∈ X | y x ≠ x})) :
    ∃ Γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith
        (max 1 (sSup ((fun x ↦ 4 * ‖y x - x‖ ^ 2 / (r x) ^ 2) '' {x ∈ X | y x ≠ x}))) Γ ∧
      (∀ x ∈ X, Γ x = y x ∧ Γ (y x) = x) ∧
      (∀ p ∉ ⋃ x ∈ {x ∈ X | y x ≠ x}, segmentThickening x (y x) (r x), Γ p = p) := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ X | y x ≠ x}
  let S₂ : Set ℝ := (fun x ↦ 4 * ‖y x - x‖ ^ 2 / (r x) ^ 2) '' A
  obtain ⟨B, hB⟩ := hbdd
  have hbdd₂ : BddAbove S₂ := by
    refine ⟨4 * (max B 0) ^ 2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hrx : 0 < r x := hr_pos x hx.1
    have hle : ‖y x - x‖ / r x ≤ max B 0 :=
      (hB (mem_image_of_mem _ hx)).trans (le_max_left B 0)
    rw [show 4 * ‖y x - x‖ ^ 2 / (r x) ^ 2 = 4 * (‖y x - x‖ / r x) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hrx.le) hle 2) (by positivity)
  obtain ⟨Φ, hΦ_bi, -, hΦ_swap, -, hΦ_fix, -⟩ :=
    exists_simultaneousSwitch hr_pos hdisj hr_le (le_max_left 1 (sSup S₂)) fun x hx hne ↦
      (le_csSup hbdd₂ (mem_image_of_mem _ ⟨hx, hne⟩)).trans (le_max_right 1 (sSup S₂))
  exact ⟨Φ, hΦ_bi, hΦ_swap, hΦ_fix⟩

private lemma affine_eq_and_deriv_on_Icc {a b : ℝ} (hab : a < b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {A : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hγA : EqOn γ A (Icc a b)) :
    (∀ s ∈ Icc a b,
      γ s = ((b - s) / (b - a)) • γ a + ((s - a) / (b - a)) • γ b) ∧
    (∀ t ∈ Ioo a b, ‖deriv γ t‖ = ‖γ b - γ a‖ / (b - a)) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hAa : A a = γ a := (hγA ⟨le_rfl, hab.le⟩).symm
  have hAb : A b = γ b := (hγA ⟨hab.le, le_rfl⟩).symm
  have hA_eq : ∀ s : ℝ, A s = (s - a) • A.linear 1 + γ a := fun s ↦ by
    have hv := A.map_vadd a (s - a)
    have hsmul : A.linear (s - a) = (s - a) • A.linear 1 := by
      simpa using A.linear.map_smul (s - a) (1 : ℝ)
    rw [vadd_eq_add, sub_add_cancel] at hv
    rw [hv, vadd_eq_add, hsmul, hAa]
  have hlin : A.linear 1 = (b - a)⁻¹ • (γ b - γ a) := by
    have hb := hA_eq b
    rw [hAb] at hb
    have hsub : γ b - γ a = (b - a) • A.linear 1 := by rw [hb, add_sub_cancel_right]
    rw [hsub, inv_smul_smul₀ hba_pos.ne']
  refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hγA hs, hA_eq s, hlin, smul_smul]
    have h1 : (b - s) / (b - a) = 1 - (s - a) * (b - a)⁻¹ := by
      field_simp [hba_pos.ne']; ring
    rw [h1, div_eq_mul_inv (s - a) (b - a)]
    module
  · have hev : γ =ᶠ[𝓝 t] fun s ↦ (s - a) • A.linear 1 + γ a := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      rw [hγA hs, hA_eq s]
    have hderA : HasDerivAt (fun s : ℝ ↦ (s - a) • A.linear 1 + γ a) (A.linear 1) t := by
      simpa using (((hasDerivAt_id t).sub_const a).smul_const (A.linear 1)).add_const (γ a)
    have hd : deriv γ t = A.linear 1 := (hderA.congr_of_eventuallyEq hev).deriv
    rw [hd, hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hba_pos.le), inv_mul_eq_div]

/-- Let `γ : ℝ → ℝ²` be affine on each interval `[p n, p (n + 1)]` of a strictly increasing
sequence `p : ℤ → ℝ`, with vertex angles at least `α ∈ (0, π)`, almost-everywhere derivative norm
in `[C₁⁻¹, C₁]`, and non-adjacent segment separation at least `C₂` for positive constants
`C₁, C₂, C₃, C₄`. Then `γ` is globally symmetrically
`max (4 * C₁ / √(1 - cos α)) (max C₄ (C₃ / C₂))`-bi-Lipschitz under the coarse far-away lower
bound, and `max (4 * C₁ / √(1 - cos α)) (10 * C₁ * C₃ / C₂)`-bi-Lipschitz when `γ` is
`C₁`-bi-Lipschitz on `range p` with constant segment length `C₃`. -/
theorem symmBiLipschitzWith_piecewiseAffine_criterion {p : ℤ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {C₁ C₂ C₃ C₄ α : ℝ}
    (hp : StrictMono p) (hα : α ∈ Ioo 0 Real.pi)
    (hγ_aff : ∀ n : ℤ, ∃ A : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2), EqOn γ A (Icc (p n) (p (n + 1))))
    (hangle : ∀ n : ℤ,
      α ≤ InnerProductGeometry.angle (γ (p (n - 1)) - γ (p n)) (γ (p (n + 1)) - γ (p n)))
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄)
    (hspeed : ∀ᵐ t : ℝ, C₁⁻¹ ≤ ‖deriv γ t‖ ∧ ‖deriv γ t‖ ≤ C₁)
    (hbuffer : ∀ n m : ℤ, 2 ≤ |n - m| →
      ∀ x ∈ segment ℝ (γ (p (n - 1))) (γ (p n)),
      ∀ y ∈ segment ℝ (γ (p (m - 1))) (γ (p m)), C₂ ≤ ‖x - y‖) :
    ((∀ t₁ t₂ : ℝ, C₃ ≤ |t₂ - t₁| → C₄⁻¹ * |t₂ - t₁| ≤ ‖γ t₂ - γ t₁‖) →
        SymmBiLipschitzWith
          (max (4 * C₁ / Real.sqrt (1 - Real.cos α)) (max C₄ (C₃ / C₂))) γ) ∧
    ((SymmBiLipschitzOnWith C₁ γ (range p) ∧ ∀ n : ℤ, ‖γ (p n) - γ (p (n - 1))‖ = C₃) →
        SymmBiLipschitzWith
          (max (4 * C₁ / Real.sqrt (1 - Real.cos α)) (10 * C₁ * C₃ / C₂)) γ) := by
  have ht : ∀ k : ℤ, p (k - 1) < p k := fun k ↦ hp (by omega)
  have hseg : ∀ k : ℤ,
      (∀ s ∈ Icc (p (k - 1)) (p k),
        γ s = ((p k - s) / (p k - p (k - 1))) • γ (p (k - 1)) +
          ((s - p (k - 1)) / (p k - p (k - 1))) • γ (p k)) ∧
      (C₁⁻¹ ≤ ‖γ (p k) - γ (p (k - 1))‖ / (p k - p (k - 1)) ∧
        ‖γ (p k) - γ (p (k - 1))‖ / (p k - p (k - 1)) ≤ C₁) := by
    intro k
    obtain ⟨A, hA⟩ := hγ_aff (k - 1)
    rw [show p (k - 1 + 1) = p k from congrArg p (by ring)] at hA
    obtain ⟨hcomb, hder⟩ := affine_eq_and_deriv_on_Icc (ht k) hA
    have hvol_ne : volume (Ioo (p (k - 1)) (p k)) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (ht k))).ne'
    have hex : ∃ t₀ ∈ Ioo (p (k - 1)) (p k), C₁⁻¹ ≤ ‖deriv γ t₀‖ ∧ ‖deriv γ t₀‖ ≤ C₁ := by
      by_contra hno
      push Not at hno
      refine hvol_ne (measure_mono_null (fun t ht_mem ↦ ?_) (ae_iff.mp hspeed))
      exact fun hgood ↦ not_le_of_gt (hno t ht_mem hgood.1) hgood.2
    obtain ⟨t₀, ht₀, hsp₀⟩ := hex
    rw [hder t₀ ht₀] at hsp₀
    exact ⟨hcomb, hsp₀⟩
  have hα_ioc : α ∈ Ioc 0 Real.pi := ⟨hα.1, hα.2.le⟩
  have hangle_inner : ∀ k : ℤ,
      ⟪γ (p (k - 1)) - γ (p k), γ (p (k + 1)) - γ (p k)⟫ ≤
        Real.cos α * ‖γ (p (k - 1)) - γ (p k)‖ * ‖γ (p (k + 1)) - γ (p k)‖ :=
    fun k ↦ inner_le_cos_mul_norm_of_le_angle hα.1.le (hangle k)
  exact ⟨fun hfar ↦ symmBiLipschitzWith_piecewiseAffine_of_far ht (fun k ↦ (hseg k).1)
      hC₁ hC₂ hC₃ hα_ioc (fun k ↦ (hseg k).2) hangle_inner hbuffer hC₄ hfar,
    fun ⟨hnode, hlen⟩ ↦ symmBiLipschitzWith_piecewiseAffine_of_nodes ht (fun k ↦ (hseg k).1)
      hC₁ hC₂ hC₃ hα_ioc (fun k ↦ (hseg k).2) hangle_inner hbuffer hnode (fun k ↦ (hlen k).le)⟩

/-- There exists a `10`-bi-Lipschitz bijection between the closed Euclidean unit disk
`closedBall 0 1` and the unit square `unitSquare = [0, 1]²` in `ℝ²`. -/
theorem exists_ten_bilipschitz_disk_to_unitSquare :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      BijOn Φ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) unitSquare ∧
      SymmBiLipschitzOnWith 10 Φ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨unitDiskToUnitSquare, bijOn_unitDiskToUnitSquare,
    symmBiLipschitzWith_unitDiskToUnitSquare.symmBiLipschitzOnWith _⟩

/-- Every symmetrically `L`-bi-Lipschitz map `f` on the boundary `frontier unitSquare` of
`[0, 1]²` extends to a symmetrically `(2 * 10 ^ 16 * L)`-bi-Lipschitz map `F` on `unitSquare`. -/
theorem exists_unitSquare_boundary_extension {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f (frontier unitSquare)) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (2 * 10 ^ 16 * L) F unitSquare ∧
      EqOn F f (frontier unitSquare) :=
  exists_kovalev_unitSquare_extension hf

/-- For any symmetrically `L`-bi-Lipschitz curve `ξ : ℝ → ℝ²` whose complement `(range ξ)ᶜ` is the
union of two connected sets `W_minus` and `W_plus`, there exists a symmetrically
`(2000 * L)`-bi-Lipschitz map `Φ : ℝ² → ℝ²` sending `ξ t` to `(t, 0)` for all `t : ℝ`, `W_minus`
onto the open lower half-plane `ℝ × (-∞, 0)`, and `W_plus` onto the open upper half-plane
`ℝ × (0, ∞)`. -/
theorem exists_line_straightening {L : ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : SymmBiLipschitzWith L ξ)
    {W_minus W_plus : Set (EuclideanSpace ℝ (Fin 2))}
    (hW_minus_conn : IsConnected W_minus) (hW_plus_conn : IsConnected W_plus)
    (hW_union : W_minus ∪ W_plus = (range ξ)ᶜ) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith (2000 * L) Φ ∧
      (∀ t : ℝ, Φ (ξ t) = !₂[t, 0]) ∧
      Φ '' W_minus = planarLowerHalfPlane ∧
      Φ '' W_plus = planarUpperHalfPlane := by
  obtain ⟨Φ, hΦ_bi, -, hΦ_line, hΦ_minus, hΦ_plus⟩ :=
    exists_kovalev_straightening hξ hW_minus_conn hW_plus_conn hW_union
  exact ⟨Φ, hΦ_bi, hΦ_line, hΦ_minus, hΦ_plus⟩

/-- If `f₁` and `f₂` agree on `A₁ ∩ A₂`, are `L`-Lipschitz on `A₁` and `A₂` (`0 ≤ L`), and admit
intersection transition points `z ∈ A₁ ∩ A₂` with `‖x - z‖ + ‖y - z‖ ≤ C * ‖x - y‖` (`1 ≤ C`) for
all `x ∈ A₁ \ A₂` and `y ∈ A₂ \ A₁`, then `gluePair A₁ f₁ f₂` is `(C * L)`-Lipschitz on
`A₁ ∪ A₂`. -/
theorem dist_le_mul_gluePair_of_transition
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L C : ℝ} (hL : 0 ≤ L) (hC : 1 ≤ C)
    (hcompat : EqOn f₁ f₂ (A₁ ∩ A₂))
    (hlip₁ : ∀ x ∈ A₁, ∀ y ∈ A₁, ‖f₁ x - f₁ y‖ ≤ L * ‖x - y‖)
    (hlip₂ : ∀ x ∈ A₂, ∀ y ∈ A₂, ‖f₂ x - f₂ y‖ ≤ L * ‖x - y‖)
    (htrans : ∀ x ∈ A₁ \ A₂, ∀ y ∈ A₂ \ A₁,
      ∃ z ∈ A₁ ∩ A₂, ‖x - z‖ + ‖y - z‖ ≤ C * ‖x - y‖) :
    ∀ x ∈ A₁ ∪ A₂, ∀ y ∈ A₁ ∪ A₂,
      ‖gluePair A₁ f₁ f₂ x - gluePair A₁ f₁ f₂ y‖ ≤ (C * L) * ‖x - y‖ := by
  intro x hx y hy
  rw [← dist_eq_norm, ← dist_eq_norm]
  refine dist_le_mul_union_of_transition hL hC (eqOn_gluePair_left A₁ f₁ f₂)
    (eqOn_gluePair_right hcompat)
    (fun a ha b hb ↦ by simpa only [dist_eq_norm] using hlip₁ a ha b hb)
    (fun a ha b hb ↦ by simpa only [dist_eq_norm] using hlip₂ a ha b hb) ?_ x hx y hy
  intro a ha b hb
  obtain ⟨z, hz, hsum⟩ := htrans a ha b hb
  exact ⟨z, hz, by simpa only [dist_eq_norm, norm_sub_rev z b] using hsum⟩

/-- Whenever both `A₁ \ A₂` and `A₂ \ A₁` are nonempty in a normed additive group, the
cross-transition bound `‖x - z‖ + ‖y - z‖ ≤ C * ‖x - y‖` forces `1 ≤ C`. -/
theorem one_le_of_transition_nonempty {E : Type*} [NormedAddCommGroup E]
    {A₁ A₂ : Set E} {C : ℝ}
    (h₁ : (A₁ \ A₂).Nonempty) (h₂ : (A₂ \ A₁).Nonempty)
    (htrans : ∀ x ∈ A₁ \ A₂, ∀ y ∈ A₂ \ A₁, ∃ z ∈ A₁ ∩ A₂, ‖x - z‖ + ‖y - z‖ ≤ C * ‖x - y‖) :
    1 ≤ C := by
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  obtain ⟨z, -, hz⟩ := htrans x hx y hy
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr fun heq ↦ hy.2 (heq ▸ hx.1)
  have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
    simpa only [norm_sub_rev z y] using norm_sub_le_norm_sub_add_norm_sub x z y
  exact (le_mul_iff_one_le_left hpos).mp (htri.trans hz)

/-- Concrete planar counterexample showing that for `0 < C < 1` (`C = 1 / 2`, `L = 1`), compatible
`L`-Lipschitz maps `f₁ = id` and `f₂ = id` on nonempty proper subsets `A₁ = closedBall 0 1` and
`A₂ = closedBall 0 2` of `ℝ²` satisfy the cross-transition hypothesis vacuously while
`gluePair A₁ f₁ f₂` fails to be `(C * L)`-Lipschitz on `A₁ ∪ A₂`. -/
theorem not_lipschitz_gluePair_of_lt_one_counterexample :
    let A₁ : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    let A₂ : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 2
    let f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let L : ℝ := 1
    let C : ℝ := 1 / 2
    A₁.Nonempty ∧ A₁ ≠ univ ∧ A₂.Nonempty ∧ A₂ ≠ univ ∧
    1 ≤ L ∧ 0 < C ∧ C < 1 ∧
    EqOn f₁ f₂ (A₁ ∩ A₂) ∧
    (∀ x ∈ A₁, ∀ y ∈ A₁, ‖f₁ x - f₁ y‖ ≤ L * ‖x - y‖) ∧
    (∀ x ∈ A₂, ∀ y ∈ A₂, ‖f₂ x - f₂ y‖ ≤ L * ‖x - y‖) ∧
    (∀ x ∈ A₁ \ A₂, ∀ y ∈ A₂ \ A₁,
      ∃ z ∈ A₁ ∩ A₂, ‖x - z‖ + ‖y - z‖ ≤ C * ‖x - y‖) ∧
    ¬ (∀ x ∈ A₁ ∪ A₂, ∀ y ∈ A₁ ∪ A₂,
      ‖gluePair A₁ f₁ f₂ x - gluePair A₁ f₁ f₂ y‖ ≤ (C * L) * ‖x - y‖) := by
  dsimp only
  have hnorm : ∀ {a : ℝ}, 0 ≤ a → ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖ = a := fun {a} ha ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq ha]
  have h0_A₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have h1_A₁ : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 1 := by
    rw [mem_closedBall, dist_zero_right, hnorm zero_le_one]
  refine ⟨⟨0, h0_A₁⟩, fun hA₁ ↦ ?_, ⟨0, mem_closedBall_self zero_le_two⟩, fun hA₂ ↦ ?_,
    le_rfl, by norm_num, by norm_num, eqOn_refl id _,
    fun x _ y _ ↦ by simp, fun x _ y _ ↦ by simp,
    fun x hx ↦ False.elim (hx.2 (closedBall_subset_closedBall (by norm_num) hx.1)),
    fun hlip ↦ ?_⟩
  · have h3 : (!₂[3, 0] : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 1 := hA₁ ▸ mem_univ _
    rw [mem_closedBall, dist_zero_right, hnorm (by norm_num)] at h3
    norm_num at h3
  · have h3 : (!₂[3, 0] : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 2 := hA₂ ▸ mem_univ _
    rw [mem_closedBall, dist_zero_right, hnorm (by norm_num)] at h3
    norm_num at h3
  · have hbad := hlip !₂[1, 0] (Or.inl h1_A₁) 0 (Or.inl h0_A₁)
    rw [gluePair_of_mem_left h1_A₁, gluePair_of_mem_left h0_A₁] at hbad
    simp only [id_eq, sub_zero, hnorm zero_le_one] at hbad
    norm_num at hbad

/-- If `f₁` and `f₂` agree on `A₁ ∩ A₂`, are symmetrically `L`-bi-Lipschitz on `A₁` and `A₂`,
satisfy `frontier A₁ ⊆ A₁ ∩ A₂`, and have overlap image
`(f₁ '' A₁) ∩ (f₂ '' A₂) = f₁ '' (A₁ ∩ A₂)`, then `gluePair A₁ f₁ f₂` is symmetrically
`L`-bi-Lipschitz on `A₁ ∪ A₂`. -/
theorem symmBiLipschitzOnWith_gluePair_of_frontier_subset
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 2))} {L : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hcompat : EqOn f₁ f₂ (A₁ ∩ A₂))
    (hf₁ : SymmBiLipschitzOnWith L f₁ A₁)
    (hf₂ : SymmBiLipschitzOnWith L f₂ A₂)
    (hfr : frontier A₁ ⊆ A₁ ∩ A₂)
    (himg : (f₁ '' A₁) ∩ (f₂ '' A₂) = f₁ '' (A₁ ∩ A₂)) :
    SymmBiLipschitzOnWith L (gluePair A₁ f₁ f₂) (A₁ ∪ A₂) :=
  symmBiLipschitzOnWith_union_of_frontier_subset (eqOn_gluePair_left A₁ f₁ f₂)
    (eqOn_gluePair_right hcompat) hf₁ hf₂ hfr himg

end Papers.arxiv_2410_22294
