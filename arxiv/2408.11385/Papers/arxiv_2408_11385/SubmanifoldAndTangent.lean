module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Papers.arxiv_2408_11385.Basic

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth Local Parametrization Around Regular Points

Structural regularity properties on subtrees and strict child-distance inequalities at regular
points, smoothness of edge lengths on the positive locus, and the local `C^∞` hyperboloid
parametrization of `feasibleSet leaves` around any regular point of dimension `n_v * (n - 1)`
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2408.11385».ParamSpace`, `Papers.«arxiv-2408.11385».ConfigSpace`:
  Euclidean parameter space of dimension `n_v * (n - 1)` and inner-vertex configuration space.
- `Papers.«arxiv-2408.11385».isRegular_left`, `Papers.«arxiv-2408.11385».isRegular_right`,
  `Papers.«arxiv-2408.11385».isRegular_strict_ineq`: subtree restriction and strict child-distance
  inequality `|h(v_i^R) - h(v_i^L)| < ‖v_i^L - v_i^R‖` at any regular configuration.
- `Papers.«arxiv-2408.11385».continuous_edgeLen`, `Papers.«arxiv-2408.11385».contDiffOn_edgeLen`:
  continuity and smoothness of edge lengths away from zero-length edges.
- `Papers.«arxiv-2408.11385».IsRegularParametrization`,
  `Papers.«arxiv-2408.11385».mem_nhdsWithin_of_isRegularParametrization`,
  `Papers.«arxiv-2408.11385».propParametrization`: local `C^∞` regular hyperboloid parametrization
  of `feasibleSet leaves` around any regular point, of dimension `n_v * (n - 1)`.

## Source correspondence

Anchored to `Length-minimizing_LED_Trees_0824.tex`
(`arXiv:2408.11385v1`, `\label{secTheFeasibleSet}`):

- `\label{defRegularity}`, `\label{eqHypExistence}`: `isRegular_left`, `isRegular_right`,
  `isRegular_strict_ineq`.
- `\label{propParametrization}`, `\label{eqSigma12Ineq}`, `\label{eqMapsabcew}`: `ParamSpace`,
  `ConfigSpace`, `continuous_edgeLen`, `contDiffOn_edgeLen`, `IsRegularParametrization`,
  `mem_nhdsWithin_of_isRegularParametrization`, `contDiffOn_infty_of_isRegularParametrization`,
  `propParametrization`.
-/

@[expose] public section

namespace Papers.arxiv_2408_11385

open Finset Set
open scoped RealInnerProductSpace Topology ContDiff

/-! ### 1. Orthogonal Reflections and Hyperboloid Sheet Parametrization -/

section ReflectionsAndHyperboloid

variable {n : ℕ}

/-- Householder reflection of `x` across the hyperplane `u⊥`. -/
private noncomputable def orthoRefl (u x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x - (2 * ⟪x, u⟫ / ‖u‖ ^ 2) • u

private lemma orthoRefl_apply (u x : EuclideanSpace ℝ (Fin n)) :
    orthoRefl u x = x - (2 * ⟪x, u⟫ / ‖u‖ ^ 2) • u := rfl

private lemma orthoRefl_add (u x y : EuclideanSpace ℝ (Fin n)) :
    orthoRefl u (x + y) = orthoRefl u x + orthoRefl u y := by
  simp only [orthoRefl_apply, inner_add_left]
  rw [show 2 * (⟪x, u⟫ + ⟪y, u⟫) / ‖u‖ ^ 2 =
    2 * ⟪x, u⟫ / ‖u‖ ^ 2 + 2 * ⟪y, u⟫ / ‖u‖ ^ 2 by ring, add_smul]
  abel

private lemma orthoRefl_smul (u : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    orthoRefl u (c • x) = c • orthoRefl u x := by
  simp only [orthoRefl_apply, real_inner_smul_left, smul_sub, smul_smul]; ring_nf

private lemma orthoRefl_inner (u x y : EuclideanSpace ℝ (Fin n)) :
    ⟪orthoRefl u x, orthoRefl u y⟫ = ⟪x, y⟫ := by
  by_cases hu : u = 0
  · subst hu; simp [orthoRefl_apply]
  have hnu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  simp only [orthoRefl_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm u y, real_inner_comm u x]
  field_simp [hnu]; ring

private lemma orthoRefl_norm (u x : EuclideanSpace ℝ (Fin n)) : ‖orthoRefl u x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, orthoRefl_inner]

private lemma orthoRefl_involutive (u x : EuclideanSpace ℝ (Fin n)) :
    orthoRefl u (orthoRefl u x) = x := by
  by_cases hu : u = 0
  · subst hu; simp [orthoRefl_apply]
  have hnu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  have hdot : ⟪orthoRefl u x, u⟫ = -⟪x, u⟫ := by
    simp only [orthoRefl_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hnu]; ring
  rw [orthoRefl_apply, hdot, orthoRefl_apply,
    show 2 * -⟪x, u⟫ / ‖u‖ ^ 2 = -(2 * ⟪x, u⟫ / ‖u‖ ^ 2) by ring, neg_smul, sub_neg_eq_add,
    sub_add_cancel]

private lemma orthoRefl_self {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    orthoRefl u u = -u := by
  have hnu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  rw [orthoRefl_apply, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hnu, two_smul]; abel

/-- Smooth isometric transport sending `w₀` to `w` when `‖w₀‖ = ‖w‖ = 1` and `w + w₀ ≠ 0`. -/
private noncomputable def hyperRefl (w₀ w x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  orthoRefl (w + w₀) (orthoRefl w₀ x)

/-- Inverse of `hyperRefl w₀ w`. -/
private noncomputable def hyperReflInv (w₀ w y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  orthoRefl w₀ (orthoRefl (w + w₀) y)

private lemma hyperRefl_add (w₀ w x y : EuclideanSpace ℝ (Fin n)) :
    hyperRefl w₀ w (x + y) = hyperRefl w₀ w x + hyperRefl w₀ w y := by
  simp only [hyperRefl, orthoRefl_add]

private lemma hyperRefl_smul (w₀ w : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperRefl w₀ w (c • x) = c • hyperRefl w₀ w x := by
  simp only [hyperRefl, orthoRefl_smul]

private lemma hyperRefl_inner (w₀ w x y : EuclideanSpace ℝ (Fin n)) :
    ⟪hyperRefl w₀ w x, hyperRefl w₀ w y⟫ = ⟪x, y⟫ := by simp only [hyperRefl, orthoRefl_inner]

private lemma hyperRefl_norm (w₀ w x : EuclideanSpace ℝ (Fin n)) : ‖hyperRefl w₀ w x‖ = ‖x‖ := by
  simp only [hyperRefl, orthoRefl_norm]

private lemma hyperRefl_left_inv (w₀ w x : EuclideanSpace ℝ (Fin n)) :
    hyperReflInv w₀ w (hyperRefl w₀ w x) = x := by
  simp only [hyperRefl, hyperReflInv, orthoRefl_involutive]

private lemma hyperRefl_right_inv (w₀ w y : EuclideanSpace ℝ (Fin n)) :
    hyperRefl w₀ w (hyperReflInv w₀ w y) = y := by
  simp only [hyperRefl, hyperReflInv, orthoRefl_involutive]

private lemma hyperRefl_self {w₀ w : EuclideanSpace ℝ (Fin n)} (hw₀ : ‖w₀‖ = 1) (hw : ‖w‖ = 1)
    (hne : w + w₀ ≠ 0) : hyperRefl w₀ w w₀ = w := by
  have hw₀_ne : w₀ ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  rw [hyperRefl, orthoRefl_self hw₀_ne, orthoRefl_apply]
  have hnorm_sq : ‖w + w₀‖ ^ 2 = 2 * (1 + ⟪w, w₀⟫) := by
    rw [norm_add_sq_real, hw, hw₀]; ring
  have hpos : 1 + ⟪w, w₀⟫ ≠ 0 := fun h0 ↦ hne (norm_eq_zero.1 (sq_eq_zero_iff.1 (by
    rw [hnorm_sq, h0, mul_zero])))
  have hdot : ⟪-w₀, w + w₀⟫ = -(1 + ⟪w, w₀⟫) := by
    rw [inner_neg_left, inner_add_right, real_inner_comm w₀ w, real_inner_self_eq_norm_sq, hw₀]
    ring
  rw [hdot, hnorm_sq, show 2 * -(1 + ⟪w, w₀⟫) / (2 * (1 + ⟪w, w₀⟫)) = -1 by field_simp [hpos],
    neg_smul, one_smul, sub_neg_eq_add]
  abel

private lemma hyperRefl_inner_eq_zero {w₀ w x : EuclideanSpace ℝ (Fin n)} (hw₀ : ‖w₀‖ = 1)
    (hw : ‖w‖ = 1) (hne : w + w₀ ≠ 0) (hx : ⟪x, w₀⟫ = 0) : ⟪hyperRefl w₀ w x, w⟫ = 0 := by
  calc ⟪hyperRefl w₀ w x, w⟫ = ⟪hyperRefl w₀ w x, hyperRefl w₀ w w₀⟫ := by
        rw [hyperRefl_self hw₀ hw hne]
    _ = ⟪x, w₀⟫ := hyperRefl_inner w₀ w x w₀
    _ = 0 := hx

private lemma contDiffOn_orthoRefl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {u x : E → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffOn ℝ ⊤ u s) (hx : ContDiffOn ℝ ⊤ x s) (h0 : ∀ p ∈ s, u p ≠ 0) :
    ContDiffOn ℝ ⊤ (fun p ↦ orthoRefl (u p) (x p)) s := by
  simp only [orthoRefl_apply]
  exact hx.sub (((contDiffOn_const.mul (hx.inner ℝ hu)).div (hu.norm_sq ℝ)
    fun p hp ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 p hp))).smul hu)

private lemma contDiffOn_hyperRefl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {w₀ : EuclideanSpace ℝ (Fin n)} {w x : E → EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffOn ℝ ⊤ w s) (hx : ContDiffOn ℝ ⊤ x s) (hne : ∀ p ∈ s, w p + w₀ ≠ 0) :
    ContDiffOn ℝ ⊤ (fun p ↦ hyperRefl w₀ (w p) (x p)) s := by
  have hw₀ : ContDiffOn ℝ ⊤ (fun _ : E ↦ w₀) s := contDiffOn_const
  have href : ContDiffOn ℝ ⊤ (fun p ↦ orthoRefl w₀ (x p)) s := by
    simp only [orthoRefl_apply]
    exact hx.sub (((contDiffOn_const.mul (hx.inner ℝ hw₀)).div_const (‖w₀‖ ^ 2)).smul hw₀)
  exact contDiffOn_orthoRefl (hw.add hw₀) href hne

private lemma continuousOn_hyperReflInv {E : Type*} [TopologicalSpace E]
    {s : Set E} {w₀ : EuclideanSpace ℝ (Fin n)} {w y : E → EuclideanSpace ℝ (Fin n)}
    (hw : ContinuousOn w s) (hy : ContinuousOn y s) (hne : ∀ p ∈ s, w p + w₀ ≠ 0) :
    ContinuousOn (fun p ↦ hyperReflInv w₀ (w p) (y p)) s := by
  have hw₀ : ContinuousOn (fun _ : E ↦ w₀) s := continuousOn_const
  have h1 : ContinuousOn (fun p ↦ orthoRefl (w p + w₀) (y p)) s := by
    simp only [orthoRefl_apply]
    have hw0 := hw.add hw₀
    exact hy.sub (((continuousOn_const.mul (hy.inner hw0)).div (hw0.norm.pow 2)
      fun p hp ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hne p hp))).smul hw0)
  simp only [hyperReflInv, orthoRefl_apply]
  exact h1.sub (((continuousOn_const.mul (h1.inner hw₀)).div_const (‖w₀‖ ^ 2)).smul hw₀)

/-- Orthonormal basis of `(ℝ ∙ w₀)ᗮ` indexed by `Fin (n - 1)` when `1 ≤ n` and `w₀ ≠ 0`. -/
private noncomputable def orthoBasisComplement (hn : 1 ≤ n) {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : w₀ ≠ 0) : OrthonormalBasis (Fin (n - 1)) ℝ (Submodule.span ℝ {w₀})ᗮ :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  OrthonormalBasis.fromOrthogonalSpanSingleton (n - 1) hw₀

/-- Constant linear isometric embedding
`EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] (ℝ ∙ w₀)ᗮ ↪ ℝⁿ`. -/
private noncomputable def orthoSubspaceIso (hn : 1 ≤ n) {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : w₀ ≠ 0) : EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Submodule.span ℝ {w₀})ᗮ.subtypeₗᵢ.comp
    (orthoBasisComplement hn hw₀).repr.symm.toLinearIsometry

/-- Constant continuous linear projection `ℝⁿ →L[ℝ] EuclideanSpace ℝ (Fin (n - 1))` inverting
`orthoSubspaceIso` on `(ℝ ∙ w₀)ᗮ`. -/
private noncomputable def orthoSubspaceProj (hn : 1 ≤ n) {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : w₀ ≠ 0) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  (orthoBasisComplement hn hw₀).repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Submodule.span ℝ {w₀})ᗮ.orthogonalProjectionOnto

private lemma orthoSubspaceIso_mem (hn : 1 ≤ n) {w₀ : EuclideanSpace ℝ (Fin n)} (hw₀ : w₀ ≠ 0)
    (z : EuclideanSpace ℝ (Fin (n - 1))) :
    orthoSubspaceIso hn hw₀ z ∈ (Submodule.span ℝ {w₀})ᗮ :=
  ((orthoBasisComplement hn hw₀).repr.symm z).2

private lemma inner_orthoSubspaceIso_eq_zero (hn : 1 ≤ n) {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : w₀ ≠ 0) (z : EuclideanSpace ℝ (Fin (n - 1))) :
    ⟪orthoSubspaceIso hn hw₀ z, w₀⟫ = 0 :=
  (Submodule.mem_orthogonal_singleton_iff_inner_left).1 (orthoSubspaceIso_mem hn hw₀ z)

private lemma orthoSubspaceProj_iso (hn : 1 ≤ n) {w₀ : EuclideanSpace ℝ (Fin n)} (hw₀ : w₀ ≠ 0)
    (z : EuclideanSpace ℝ (Fin (n - 1))) :
    orthoSubspaceProj hn hw₀ (orthoSubspaceIso hn hw₀ z) = z := by
  let b := orthoBasisComplement hn hw₀
  have hmem := orthoSubspaceIso_mem hn hw₀ z
  have hproj : (Submodule.span ℝ {w₀})ᗮ.orthogonalProjectionOnto
      (orthoSubspaceIso hn hw₀ z) = ⟨orthoSubspaceIso hn hw₀ z, hmem⟩ := Subtype.ext <| by
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem (fun _ _ ↦ by simp)
  change b.repr ((Submodule.span ℝ {w₀})ᗮ.orthogonalProjectionOnto _) = z
  rw [hproj]; exact b.repr.apply_symm_apply z

private lemma orthoSubspaceIso_proj_of_inner_eq_zero (hn : 1 ≤ n) {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : w₀ ≠ 0) {y : EuclideanSpace ℝ (Fin n)} (hy : ⟪y, w₀⟫ = 0) :
    orthoSubspaceIso hn hw₀ (orthoSubspaceProj hn hw₀ y) = y := by
  let b := orthoBasisComplement hn hw₀
  have hmem : y ∈ (Submodule.span ℝ {w₀})ᗮ :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left).2 hy
  have hproj : (Submodule.span ℝ {w₀})ᗮ.orthogonalProjectionOnto y = ⟨y, hmem⟩ := Subtype.ext <| by
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem (fun _ _ ↦ by simp)
  change (b.repr.symm (b.repr ((Submodule.span ℝ {w₀})ᗮ.orthogonalProjectionOnto y)) :
    EuclideanSpace ℝ (Fin n)) = y
  rw [hproj, b.repr.symm_apply_apply]

/-- Semi-minor axis `b = √(ε² - a²)` of a non-degenerate hyperboloid sheet. -/
private noncomputable def hyperboloidB (ε a : ℝ) : ℝ := √(ε ^ 2 - a ^ 2)

/-- Axial coordinate `s(z) = (a / b) * √(b² + ‖z‖²)` along `w`. -/
private noncomputable def hyperboloidS (a b : ℝ) (z : EuclideanSpace ℝ (Fin (n - 1))) : ℝ :=
  (a / b) * √(b ^ 2 + ‖z‖ ^ 2)

/-- Explicit smooth parametrization of a non-degenerate hyperboloid sheet around `w₀`. -/
private noncomputable def hyperboloidPoint (hn : 1 ≤ n) {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : w₀ ≠ 0) (a ε : ℝ) (c w : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n - 1))) : EuclideanSpace ℝ (Fin n) :=
  c + hyperboloidS a (hyperboloidB ε a) z • w + hyperRefl w₀ w (orthoSubspaceIso hn hw₀ z)

private lemma hyperboloidB_pos {ε a : ℝ} (h : |a| < ε) : 0 < hyperboloidB ε a := by
  rw [hyperboloidB, Real.sqrt_pos]; nlinarith [abs_nonneg a, sq_abs a]

private lemma hyperboloidB_sq {ε a : ℝ} (h : |a| < ε) : hyperboloidB ε a ^ 2 = ε ^ 2 - a ^ 2 := by
  rw [hyperboloidB, Real.sq_sqrt]; nlinarith [abs_nonneg a, sq_abs a]

private lemma norm_smul_add_sq {w z' : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1)
    (hz : ⟪z', w⟫ = 0) (t : ℝ) : ‖t • w + z'‖ ^ 2 = t ^ 2 + ‖z'‖ ^ 2 := by
  have h0 : ⟪t • w, z'⟫ = 0 := by rw [real_inner_smul_left, real_inner_comm, hz, mul_zero]
  rw [norm_add_sq_real, h0, norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs]; ring

private lemma hyperboloidPoint_dists (hn : 1 ≤ n) {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : w₀ ≠ 0) (hw₀_norm : ‖w₀‖ = 1) {a ε : ℝ} (haε : |a| < ε)
    {c w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1) (hne : w + w₀ ≠ 0)
    (z : EuclideanSpace ℝ (Fin (n - 1))) :
    let p := hyperboloidPoint hn hw₀ a ε c w z
    let b := hyperboloidB ε a
    let r := √(b ^ 2 + ‖z‖ ^ 2)
    dist p (c + ε • w) = (ε / b) * r - a ∧ dist p (c - ε • w) = (ε / b) * r + a ∧
      0 < dist p (c + ε • w) ∧ 0 < dist p (c - ε • w) ∧
      dist p (c + ε • w) - dist p (c - ε • w) = -2 * a ∧
      unitDir p (c + ε • w) ≠ unitDir p (c - ε • w) := by
  intro p b r
  have hb_pos : 0 < b := hyperboloidB_pos haε
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hb_sq : b ^ 2 = ε ^ 2 - a ^ 2 := hyperboloidB_sq haε
  have hε_pos : 0 < ε := lt_of_le_of_lt (abs_nonneg a) haε
  have hr_ge : b ≤ r := by
    dsimp only [r]; conv_lhs => rw [← Real.sqrt_sq hb_pos.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hεr : ε ≤ (ε / b) * r := by
    calc ε = (ε / b) * b := by field_simp [hb_ne]
      _ ≤ (ε / b) * r := mul_le_mul_of_nonneg_left hr_ge (div_nonneg hε_pos.le hb_pos.le)
  have hd1_pos : 0 < (ε / b) * r - a := by linarith [le_abs_self a, haε]
  have hd2_pos : 0 < (ε / b) * r + a := by linarith [neg_le_abs a, haε]
  let z' := hyperRefl w₀ w (orthoSubspaceIso hn hw₀ z)
  have hz'_orth : ⟪z', w⟫ = 0 :=
    hyperRefl_inner_eq_zero hw₀_norm hw hne (inner_orthoSubspaceIso_eq_zero hn hw₀ z)
  have hz'_norm : ‖z'‖ = ‖z‖ :=
    (hyperRefl_norm w₀ w _).trans ((orthoSubspaceIso hn hw₀).norm_map z)
  let s := hyperboloidS a b z
  have hpv1 : p - (c + ε • w) = (s - ε) • w + z' := by
    dsimp only [p, hyperboloidPoint, z', b, s]; module
  have hpv2 : p - (c - ε • w) = (s + ε) • w + z' := by
    dsimp only [p, hyperboloidPoint, z', b, s]; module
  have hr2 : r ^ 2 = b ^ 2 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hs_def : s = (a / b) * r := rfl
  have hd1 : dist p (c + ε • w) = (ε / b) * r - a := by
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hd1_pos.le, hpv1,
      norm_smul_add_sq hw hz'_orth, hz'_norm, hs_def]
    field_simp [hb_ne]; nlinarith [hb_sq, hr2]
  have hd2 : dist p (c - ε • w) = (ε / b) * r + a := by
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hd2_pos.le, hpv2,
      norm_smul_add_sq hw hz'_orth, hz'_norm, hs_def]
    field_simp [hb_ne]; nlinarith [hb_sq, hr2]
  refine ⟨hd1, hd2, hd1 ▸ hd1_pos, hd2 ▸ hd2_pos, by linarith, ?_⟩
  intro heq
  have hdot := congrArg (fun u ↦ ⟪u, w⟫) heq
  simp only [unitDir_def, real_inner_smul_left] at hdot
  have hin1 : ⟪p - (c + ε • w), w⟫ = s - ε := by
    rw [hpv1, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, hz'_orth]; simp
  have hin2 : ⟪p - (c - ε • w), w⟫ = s + ε := by
    rw [hpv2, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, hz'_orth]; simp
  rw [hin1, hin2, ← dist_eq_norm p (c + ε • w), ← dist_eq_norm p (c - ε • w), hd1, hd2,
    ← div_eq_inv_mul, ← div_eq_inv_mul, div_eq_div_iff hd1_pos.ne' hd2_pos.ne', hs_def] at hdot
  have hcross : ((a / b) * r + ε) * ((ε / b) * r - a) -
      ((a / b) * r - ε) * ((ε / b) * r + a) = 0 := by linarith
  have hbr : ((a / b) * r + ε) * ((ε / b) * r - a) -
      ((a / b) * r - ε) * ((ε / b) * r + a) = 2 * ((ε ^ 2 - a ^ 2) / b) * r := by ring
  rw [hbr, ← hb_sq] at hcross
  have hzero : 2 * b * r = 0 := by field_simp [hb_ne] at hcross ⊢; linarith
  linarith [mul_pos (mul_pos two_pos hb_pos) (lt_of_lt_of_le hb_pos hr_ge)]

private lemma hyperboloidPoint_converse (hn : 1 ≤ n) {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : w₀ ≠ 0) (hw₀_norm : ‖w₀‖ = 1) {a ε : ℝ} (haε : |a| < ε)
    {c w p : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1) (hne : w + w₀ ≠ 0)
    (hdiff : dist p (c + ε • w) - dist p (c - ε • w) = -2 * a) :
    let z' := (p - c) - ⟪p - c, w⟫ • w
    let z := orthoSubspaceProj hn hw₀ (hyperReflInv w₀ w z')
    hyperboloidPoint hn hw₀ a ε c w z = p := by
  intro z' z
  have hb_pos := hyperboloidB_pos haε
  have hb_ne := hb_pos.ne'
  have hb_sq := hyperboloidB_sq haε
  have hε_pos : 0 < ε := lt_of_le_of_lt (abs_nonneg a) haε
  let d₁ := dist p (c + ε • w); let d₂ := dist p (c - ε • w); let s := ⟪p - c, w⟫
  have hz'_orth : ⟪z', w⟫ = 0 := by
    simp only [z', inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw]; ring
  have hpc : p - c = s • w + z' := by dsimp only [z', s]; module
  have hd1_sq : d₁ ^ 2 = (s - ε) ^ 2 + ‖z'‖ ^ 2 := by
    have h1 : p - (c + ε • w) = (s - ε) • w + z' := by
      have : p - (c + ε • w) = (p - c) - ε • w := by module
      rw [this, hpc]; module
    rw [show d₁ = ‖p - (c + ε • w)‖ from dist_eq_norm _ _, h1, norm_smul_add_sq hw hz'_orth]
  have hd2_sq : d₂ ^ 2 = (s + ε) ^ 2 + ‖z'‖ ^ 2 := by
    have h2 : p - (c - ε • w) = (s + ε) • w + z' := by
      have : p - (c - ε • w) = (p - c) + ε • w := by module
      rw [this, hpc]; module
    rw [show d₂ = ‖p - (c - ε • w)‖ from dist_eq_norm _ _, h2, norm_smul_add_sq hw hz'_orth]
  let lam := (d₁ + d₂) / 2
  have hsum_ge : 2 * ε ≤ d₁ + d₂ := by
    have hdist : dist (c + ε • w) (c - ε • w) = 2 * ε := by
      rw [dist_eq_norm, show (c + ε • w) - (c - ε • w) = (2 * ε) • w by module,
        norm_smul, hw, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith [dist_triangle_left (c + ε • w) (c - ε • w) p]
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hs_eq : s = a * lam / ε := by
    have h1 : d₁ ^ 2 - d₂ ^ 2 = -4 * s * ε := by rw [hd1_sq, hd2_sq]; ring
    have h2 : d₁ ^ 2 - d₂ ^ 2 = (d₁ - d₂) * (d₁ + d₂) := by ring
    rw [hdiff] at h2
    have h3 : -4 * s * ε = -2 * a * (2 * lam) := by dsimp only [lam] at h2 ⊢; linarith
    field_simp [hε_pos.ne']; linarith
  have hsqrt_eq : √(hyperboloidB ε a ^ 2 + ‖z'‖ ^ 2) = lam * hyperboloidB ε a / ε := by
    have hd1 : d₁ = lam - a := by dsimp only [lam]; linarith
    have hd2 : d₂ = lam + a := by dsimp only [lam]; linarith
    have hsum_sq : d₁ ^ 2 + d₂ ^ 2 = 2 * (s ^ 2 + ε ^ 2 + ‖z'‖ ^ 2) := by rw [hd1_sq, hd2_sq]; ring
    rw [hd1, hd2, hs_eq] at hsum_sq
    have hreq : hyperboloidB ε a ^ 2 + ‖z'‖ ^ 2 = (lam * hyperboloidB ε a / ε) ^ 2 := by
      field_simp [hε_pos.ne'] at hsum_sq ⊢; nlinarith [hb_sq]
    rw [hreq, Real.sqrt_sq (by positivity)]
  have hinv_orth : ⟪hyperReflInv w₀ w z', w₀⟫ = 0 := by
    calc ⟪hyperReflInv w₀ w z', w₀⟫
        = ⟪hyperRefl w₀ w (hyperReflInv w₀ w z'), hyperRefl w₀ w w₀⟫ :=
            (hyperRefl_inner w₀ w _ _).symm
      _ = ⟪z', w⟫ := by rw [hyperRefl_right_inv, hyperRefl_self hw₀_norm hw hne]
      _ = 0 := hz'_orth
  have hz_iso := orthoSubspaceIso_proj_of_inner_eq_zero hn hw₀ hinv_orth
  have hz_norm : ‖z‖ = ‖z'‖ := by
    rw [← (orthoSubspaceIso hn hw₀).norm_map z, hz_iso, hyperReflInv, orthoRefl_norm,
      orthoRefl_norm]
  have hs_match : hyperboloidS a (hyperboloidB ε a) z = s := by
    rw [hyperboloidS, hz_norm, hsqrt_eq, hs_eq]; field_simp [hb_ne, hε_pos.ne']
  dsimp only [hyperboloidPoint]
  rw [hs_match, hz_iso, hyperRefl_right_inv]
  have hp_eq : c + s • w + z' = p := by
    rw [show c + s • w + z' = c + (s • w + z') by module, ← hpc]; module
  exact hp_eq

private lemma hyperboloidPoint_left_inv (hn : 1 ≤ n) {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : w₀ ≠ 0) (hw₀_norm : ‖w₀‖ = 1) (a ε : ℝ) {c w : EuclideanSpace ℝ (Fin n)}
    (hw : ‖w‖ = 1) (hne : w + w₀ ≠ 0) (z : EuclideanSpace ℝ (Fin (n - 1))) :
    let p := hyperboloidPoint hn hw₀ a ε c w z
    orthoSubspaceProj hn hw₀ (hyperReflInv w₀ w ((p - c) - ⟪p - c, w⟫ • w)) = z := by
  intro p
  let r := hyperRefl w₀ w (orthoSubspaceIso hn hw₀ z)
  have hr_orth : ⟪r, w⟫ = 0 :=
    hyperRefl_inner_eq_zero hw₀_norm hw hne (inner_orthoSubspaceIso_eq_zero hn hw₀ z)
  have hpc : p - c = hyperboloidS a (hyperboloidB ε a) z • w + r := by
    dsimp only [p, hyperboloidPoint, r]; module
  have hz' : (p - c) - ⟪p - c, w⟫ • w = r := by
    rw [hpc, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, hr_orth]; simp
  rw [hz']; dsimp only [r]; rw [hyperRefl_left_inv, orthoSubspaceProj_iso]

private lemma contDiffOn_hyperboloidPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : 1 ≤ n) {w₀ : EuclideanSpace ℝ (Fin n)} (hw₀ : w₀ ≠ 0)
    {S : Set E} {a ε : E → ℝ} {c w : E → EuclideanSpace ℝ (Fin n)}
    (ha : ContDiffOn ℝ ⊤ a S) (hε : ContDiffOn ℝ ⊤ ε S)
    (hc : ContDiffOn ℝ ⊤ c S) (hw : ContDiffOn ℝ ⊤ w S)
    (hcond : ∀ x ∈ S, |a x| < ε x ∧ w x + w₀ ≠ 0) :
    ContDiffOn ℝ ⊤
      (fun p : E × EuclideanSpace ℝ (Fin (n - 1)) ↦
        hyperboloidPoint hn hw₀ (a p.1) (ε p.1) (c p.1) (w p.1) p.2) (S ×ˢ Set.univ) := by
  have hmaps : MapsTo (Prod.fst : E × EuclideanSpace ℝ (Fin (n - 1)) → E) (S ×ˢ Set.univ) S :=
    fun _ hp ↦ hp.1
  have ha1 := ha.comp contDiff_fst.contDiffOn hmaps
  have hε1 := hε.comp contDiff_fst.contDiffOn hmaps
  have hc1 := hc.comp contDiff_fst.contDiffOn hmaps
  have hw1 := hw.comp contDiff_fst.contDiffOn hmaps
  have hb : ContDiffOn ℝ ⊤ (fun p : E × EuclideanSpace ℝ (Fin (n - 1)) ↦
      hyperboloidB (ε p.1) (a p.1)) (S ×ˢ Set.univ) :=
    ((hε1.pow 2).sub (ha1.pow 2)).sqrt fun p hp ↦ by
      have hlt := (hcond p.1 hp.1).1; dsimp; nlinarith [sq_abs (a p.1), abs_nonneg (a p.1)]
  have hb_pos : ∀ p ∈ S ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin (n - 1)))),
      hyperboloidB (ε p.1) (a p.1) ≠ 0 :=
    fun p hp ↦ (hyperboloidB_pos (hcond p.1 hp.1).1).ne'
  have hrad : ContDiffOn ℝ ⊤ (fun p : E × EuclideanSpace ℝ (Fin (n - 1)) ↦
      √(hyperboloidB (ε p.1) (a p.1) ^ 2 + ‖p.2‖ ^ 2)) (S ×ˢ Set.univ) :=
    ((hb.pow 2).add (contDiff_snd.contDiffOn.norm_sq ℝ)).sqrt fun p hp ↦ by
      have hbp := hyperboloidB_pos (hcond p.1 hp.1).1; positivity
  have hs := (ha1.div hb hb_pos).mul hrad
  have hiso : ContDiffOn ℝ ⊤ (fun p : E × EuclideanSpace ℝ (Fin (n - 1)) ↦
      orthoSubspaceIso hn hw₀ p.2) (S ×ˢ Set.univ) :=
    ((orthoSubspaceIso hn hw₀).toContinuousLinearMap.contDiff.comp contDiff_snd).contDiffOn
  exact (hc1.add (hs.smul hw1)).add (contDiffOn_hyperRefl hw1 hiso fun p hp ↦ (hcond p.1 hp.1).2)

private lemma fderiv_hyperboloidPoint_z_inj (hn : 1 ≤ n) {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : w₀ ≠ 0) (hw₀_norm : ‖w₀‖ = 1) {a ε : ℝ} (haε : |a| < ε)
    {c w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1) (hne : w + w₀ ≠ 0)
    (z : EuclideanSpace ℝ (Fin (n - 1))) :
    Function.Injective (fderiv ℝ (hyperboloidPoint hn hw₀ a ε c w) z) := by
  let b := hyperboloidB ε a
  have hb_pos := hyperboloidB_pos haε
  let sfn : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun z' ↦ hyperboloidS a b z'
  have hsfn_diff : DifferentiableAt ℝ sfn z :=
    (differentiableAt_const _).mul (((differentiableAt_const _).add
      (differentiableAt_id.norm_sq ℝ)).sqrt
        (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb_pos) (sq_nonneg _))))
  let L : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap :=
        { toFun := fun dz ↦ hyperRefl w₀ w (orthoSubspaceIso hn hw₀ dz)
          map_add' := fun x y ↦ by rw [map_add, hyperRefl_add]
          map_smul' := fun r x ↦ by rw [map_smul, hyperRefl_smul, RingHom.id_apply] }
      cont := by
        have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ orthoRefl w₀ x) := by
          simp only [orthoRefl_apply]; fun_prop
        have h3 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ orthoRefl (w + w₀) x) := by
          simp only [orthoRefl_apply]; fun_prop
        exact h3.comp (h2.comp (orthoSubspaceIso hn hw₀).continuous) }
  have hfderiv : HasFDerivAt (hyperboloidPoint hn hw₀ a ε c w)
      ((fderiv ℝ sfn z).smulRight w + L) z := by
    have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin (n - 1)) ↦ c)
        (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n)) z :=
      hasFDerivAt_const c z
    have h2 : HasFDerivAt (fun z' ↦ sfn z' • w) ((fderiv ℝ sfn z).smulRight w) z :=
      hsfn_diff.hasFDerivAt.smul_const w
    have h3 : HasFDerivAt L L z := L.hasFDerivAt
    have hsum := (h1.fun_add h2).fun_add h3
    rw [zero_add] at hsum
    exact hsum
  rw [hfderiv.fderiv]
  intro dz₁ dz₂ hdz
  have h0 : (fderiv ℝ sfn z (dz₁ - dz₂)) • w + L (dz₁ - dz₂) = 0 := by
    change ((fderiv ℝ sfn z).smulRight w + L) (dz₁ - dz₂) = 0
    rw [map_sub, sub_eq_zero.2 hdz]
  have hL0 : L (dz₁ - dz₂) = 0 := by
    have hp := congrArg (fun v ↦ v - ⟪v, w⟫ • w) h0
    have hLw : ⟪L (dz₁ - dz₂), w⟫ = 0 :=
      hyperRefl_inner_eq_zero hw₀_norm hw hne (inner_orthoSubspaceIso_eq_zero hn hw₀ _)
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, hLw] at hp
    simpa using hp
  have hnorm0 : ‖dz₁ - dz₂‖ = 0 := by
    have hLn : ‖L (dz₁ - dz₂)‖ = ‖dz₁ - dz₂‖ :=
      (hyperRefl_norm w₀ w _).trans ((orthoSubspaceIso hn hw₀).norm_map _)
    rw [← hLn, hL0, norm_zero]
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

end ReflectionsAndHyperboloid

/-! ### 2. Structural Regularity, Child-Distance Strict Inequality, and Smooth Subtrees -/

section RegularityAndSubtrees

variable {t : BinaryTree Unit} {n : ℕ}

/-- Regularity restricts to the left subtree of a composite binary tree. -/
lemma isRegular_left {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)} (h : IsRegular leaves β) :
    IsRegular (fun x ↦ leaves (.left x)) (fun x ↦ β (.left x)) := by
  obtain ⟨hfeas, hpos, hdir⟩ := (isRegular_iff leaves β).1 h
  refine (isRegular_iff _ _).2 ⟨mem_feasibleSet_left_map hfeas, fun e ↦ ?_, fun i ↦ ?_⟩
  · rw [edgeLen_left_map]; exact hpos (.left e.1, e.2)
  · rw [← uLeft_left, ← uRight_left]; exact hdir (.left i)

/-- Regularity restricts to the right subtree of a composite binary tree. -/
lemma isRegular_right {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)} (h : IsRegular leaves β) :
    IsRegular (fun x ↦ leaves (.right x)) (fun x ↦ β (.right x)) := by
  obtain ⟨hfeas, hpos, hdir⟩ := (isRegular_iff leaves β).1 h
  refine (isRegular_iff _ _).2 ⟨mem_feasibleSet_right_map hfeas, fun e ↦ ?_, fun i ↦ ?_⟩
  · rw [edgeLen_right_map]; exact hpos (.right e.1, e.2)
  · rw [← uLeft_right, ← uRight_right]; exact hdir (.right i)

private lemma unitDir_eq_of_norm_add_eq {a b : EuclideanSpace ℝ (Fin n)}
    (ha : a ≠ 0) (hb : b ≠ 0) (heq : ‖a + b‖ = ‖a‖ + ‖b‖) :
    unitDir (a + b) 0 = unitDir a 0 := by
  have hsq : ‖a + b‖ ^ 2 = (‖a‖ + ‖b‖) ^ 2 := by rw [heq]
  rw [norm_add_sq_real] at hsq
  have hinner : ⟪a, b⟫ = ‖a‖ * ‖b‖ := by linarith
  have hdiff_sq : ‖‖b‖ • a - ‖a‖ • b‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right, hinner]
    ring
  have hrel : ‖b‖ • a = ‖a‖ • b := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff_sq))
  have hcomb : ‖a‖ • (a + b) = ‖a + b‖ • a := by rw [smul_add, ← hrel, heq, add_smul]
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hnab : ‖a + b‖ ≠ 0 := by linarith [norm_pos_iff.2 ha, norm_pos_iff.2 hb]
  simp only [unitDir_def, sub_zero]
  calc ‖a + b‖⁻¹ • (a + b)
      = (‖a + b‖⁻¹ * ‖a‖⁻¹) • (‖a‖ • (a + b)) := by
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ hna, mul_one]
    _ = (‖a + b‖⁻¹ * ‖a‖⁻¹) • (‖a + b‖ • a) := by rw [hcomb]
    _ = ‖a‖⁻¹ • a := by
          rw [smul_smul, mul_comm ‖a + b‖⁻¹ ‖a‖⁻¹, mul_assoc, inv_mul_cancel₀ hnab, mul_one]

/-- At any regular point, the strict child-distance inequality
`|h(v_i^R) - h(v_i^L)| < ‖v_i^L - v_i^R‖` holds at every inner vertex `i`. -/
theorem isRegular_strict_ineq {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : InnerVertex t → EuclideanSpace ℝ (Fin n)} (h : IsRegular leaves β)
    (i : InnerVertex t) :
    |subtreeHeight leaves β (rightChild i) - subtreeHeight leaves β (leftChild i)| <
      dist (fullPos leaves β (leftChild i)) (fullPos leaves β (rightChild i)) := by
  obtain ⟨hfeas, hpos, hdir⟩ := (isRegular_iff leaves β).1 h
  refine lt_of_le_of_ne (dist_children_ge_abs_height_diff hfeas i) ?_
  intro heq
  have hdiff := (mem_feasibleSet_iff_hyperboloid leaves β).1 hfeas i
  let p := β i
  let v₁ := fullPos leaves β (leftChild i)
  let v₂ := fullPos leaves β (rightChild i)
  have hpv1 : p - v₁ ≠ 0 := by
    have h0 := hpos (i, false)
    rw [edgeLen_left] at h0
    exact sub_ne_zero.2 (dist_pos.1 h0)
  have hpv2 : p - v₂ ≠ 0 := by
    have h0 := hpos (i, true)
    rw [edgeLen_right] at h0
    exact sub_ne_zero.2 (dist_pos.1 h0)
  have hv12 : v₁ ≠ v₂ := by
    intro hv
    apply hdir i
    rw [uLeft_def, uRight_def]
    have hv' : fullPos leaves β (leftChild i) = fullPos leaves β (rightChild i) := hv
    rw [hv']
  have heq' : dist v₁ v₂ = |dist p v₁ - dist p v₂| := by
    rw [← heq, ← hdiff, edgeLen_left, edgeLen_right]
  apply hdir i
  rcases le_or_gt (dist p v₂) (dist p v₁) with hle12 | hlt12
  · rw [abs_of_nonneg (sub_nonneg.2 hle12)] at heq'
    have hsum : ‖(p - v₂) + (v₂ - v₁)‖ = ‖p - v₂‖ + ‖v₂ - v₁‖ := by
      rw [show (p - v₂) + (v₂ - v₁) = p - v₁ by abel, ← dist_eq_norm p v₁,
        ← dist_eq_norm p v₂, ← dist_eq_norm v₂ v₁, dist_comm v₂ v₁]; linarith
    have hu := unitDir_eq_of_norm_add_eq hpv2 (sub_ne_zero.2 hv12.symm) hsum
    rw [show (p - v₂) + (v₂ - v₁) = p - v₁ by abel] at hu
    rw [uLeft_def, uRight_def]
    simpa only [unitDir_def, sub_zero] using hu
  · rw [abs_of_neg (sub_neg.2 hlt12)] at heq'
    have hsum : ‖(p - v₁) + (v₁ - v₂)‖ = ‖p - v₁‖ + ‖v₁ - v₂‖ := by
      rw [show (p - v₁) + (v₁ - v₂) = p - v₂ by abel, ← dist_eq_norm p v₂,
        ← dist_eq_norm p v₁, ← dist_eq_norm v₁ v₂]; linarith
    have hu := unitDir_eq_of_norm_add_eq hpv1 (sub_ne_zero.2 hv12) hsum
    rw [show (p - v₁) + (v₁ - v₂) = p - v₂ by abel] at hu
    rw [uLeft_def, uRight_def]
    simpa only [unitDir_def, sub_zero] using hu.symm

/-- Root vertex position of a tree realization `(t, leaves, β)`. -/
private def rootPos (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  fullPos leaves β (rootVertex t)

/-- Root height `h(v_r)` of a tree realization `(t, leaves, β)`. -/
private noncomputable def rootHeight (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) : ℝ :=
  subtreeHeight leaves β (rootVertex t)

private lemma continuous_rootPos (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) :
    Continuous (rootPos leaves) := by
  cases t with
  | nil =>
    have h : rootPos leaves = fun _ ↦ leaves .here := by
      funext β; rw [rootPos, rootVertex_nil, fullPos_inr]
    rw [h]; exact continuous_const
  | node u l r =>
    cases u
    have h : rootPos leaves = fun β ↦ β .root := by
      funext β; rw [rootPos, rootVertex_node, fullPos_inl]
    rw [h]; exact continuous_apply InnerVertex.root

/-- Continuity of the edge length `β ↦ edgeLen leaves β e` on `InnerVertex t → ℝⁿ`. -/
lemma continuous_edgeLen (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (e : TreeEdge t) :
    Continuous (fun β ↦ edgeLen leaves β e) := by
  have h1 : Continuous (fun β : InnerVertex t → EuclideanSpace ℝ (Fin n) ↦ β e.1) :=
    continuous_apply e.1
  have h2 : Continuous (fun β : InnerVertex t → EuclideanSpace ℝ (Fin n) ↦
      fullPos leaves β (child e.1 e.2)) := by
    cases child e.1 e.2 with
    | inl j => simpa only [fullPos_inl] using continuous_apply j
    | inr _ => simpa only [fullPos_inr] using continuous_const
  simp_rw [edgeLen_def]
  exact h1.dist h2

private lemma continuous_rootHeight (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) :
    Continuous (rootHeight leaves) := by
  have h : rootHeight leaves =
      fun β ↦ ∑ e ∈ leftLeafPathEdges (rootVertex t), edgeLen leaves β e := by
    funext β; rw [rootHeight, subtreeHeight_def, vertexHeight_def]
  rw [h]
  refine Finset.induction_on (leftLeafPathEdges (rootVertex t)) (by simp [continuous_const])
    fun a s has ih ↦ ?_
  simp_rw [Finset.sum_insert has]; exact (continuous_edgeLen leaves a).add ih

private lemma rootHeight_left_eq {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)) :
    subtreeHeight leaves β (leftChild .root) =
      rootHeight (fun x ↦ leaves (.left x)) (fun x ↦ β (.left x)) := by
  rw [rootHeight, leftChild_root, subtreeHeight_left_map]

private lemma rootHeight_right_eq {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)) :
    subtreeHeight leaves β (rightChild .root) =
      rootHeight (fun x ↦ leaves (.right x)) (fun x ↦ β (.right x)) := by
  rw [rootHeight, rightChild_root, subtreeHeight_right_map]

private lemma isRegular_node {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : InnerVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    (hL : IsRegular (fun x ↦ leaves (.left x)) (fun x ↦ β (.left x)))
    (hR : IsRegular (fun x ↦ leaves (.right x)) (fun x ↦ β (.right x)))
    (hroot_eq : edgeLen leaves β (.root, false) - edgeLen leaves β (.root, true) =
      subtreeHeight leaves β (rightChild .root) - subtreeHeight leaves β (leftChild .root))
    (hposL : 0 < edgeLen leaves β (.root, false))
    (hposR : 0 < edgeLen leaves β (.root, true))
    (hdir : uLeft leaves β .root ≠ uRight leaves β .root) : IsRegular leaves β := by
  obtain ⟨hLfeas, hLpos, hLdir⟩ := (isRegular_iff _ _).1 hL
  obtain ⟨hRfeas, hRpos, hRdir⟩ := (isRegular_iff _ _).1 hR
  refine (isRegular_iff leaves β).2 ⟨?_, fun ⟨i, b⟩ ↦ ?_, fun i ↦ ?_⟩
  · exact (mem_feasibleSet_node_iff leaves β).2 ⟨by linarith, hLfeas, hRfeas⟩
  · cases i with
    | root => cases b <;> assumption
    | left x => rw [← edgeLen_left_map leaves β (x, b)]; exact hLpos (x, b)
    | right x => rw [← edgeLen_right_map leaves β (x, b)]; exact hRpos (x, b)
  · cases i with
    | root => exact hdir
    | left x => rw [uLeft_left, uRight_left]; exact hLdir x
    | right x => rw [uLeft_right, uRight_right]; exact hRdir x

private lemma contDiffOn_rootPos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) {S : Set E}
    {σ : E → InnerVertex t → EuclideanSpace ℝ (Fin n)} (hσ : ContDiffOn ℝ ⊤ σ S) :
    ContDiffOn ℝ ⊤ (fun u ↦ rootPos leaves (σ u)) S := by
  cases t with
  | nil => simp_rw [rootPos, rootVertex_nil, fullPos_inr]; exact contDiffOn_const
  | node u l r =>
    cases u
    simp_rw [rootPos, rootVertex_node, fullPos_inl]
    exact (ContinuousLinearMap.proj (R := ℝ) (ι := InnerVertex (.node () l r))
      (φ := fun _ ↦ EuclideanSpace ℝ (Fin n)) .root).contDiff.comp_contDiffOn hσ

/-- Smoothness (`C^∞`) of the edge length `u ↦ edgeLen leaves (σ u) e` on any set `S` where `σ`
is `C^∞` and the edge length stays strictly positive. -/
lemma contDiffOn_edgeLen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (e : TreeEdge t) {S : Set E}
    {σ : E → InnerVertex t → EuclideanSpace ℝ (Fin n)} (hσ : ContDiffOn ℝ ⊤ σ S)
    (hpos : ∀ u ∈ S, 0 < edgeLen leaves (σ u) e) :
    ContDiffOn ℝ ⊤ (fun u ↦ edgeLen leaves (σ u) e) S := by
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (ι := InnerVertex t)
    (φ := fun _ ↦ EuclideanSpace ℝ (Fin n)) e.1).contDiff.comp_contDiffOn hσ
  have h2 : ContDiffOn ℝ ⊤ (fun u ↦ fullPos leaves (σ u) (child e.1 e.2)) S := by
    cases hch : child e.1 e.2 with
    | inl j =>
      simp_rw [fullPos_inl]
      exact (ContinuousLinearMap.proj (R := ℝ) (ι := InnerVertex t)
        (φ := fun _ ↦ EuclideanSpace ℝ (Fin n)) j).contDiff.comp_contDiffOn hσ
    | inr _ =>
      simp_rw [fullPos_inr]
      exact contDiffOn_const
  simp_rw [edgeLen_def]
  exact h1.dist ℝ h2 fun u hu ↦ dist_pos.1 (hpos u hu)

private lemma contDiffOn_rootHeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) {S : Set E}
    {σ : E → InnerVertex t → EuclideanSpace ℝ (Fin n)} (hσ : ContDiffOn ℝ ⊤ σ S)
    (hpos : ∀ u ∈ S, ∀ e : TreeEdge t, 0 < edgeLen leaves (σ u) e) :
    ContDiffOn ℝ ⊤ (fun u ↦ rootHeight leaves (σ u)) S := by
  simp_rw [rootHeight, subtreeHeight_def, vertexHeight_def]
  exact ContDiffOn.sum fun e _ ↦ contDiffOn_edgeLen leaves e hσ (fun u hu ↦ hpos u hu e)

end RegularityAndSubtrees

/-! ### 3. Local Smooth Parametrization Near Any Regular Point -/

section Parametrization

variable {t : BinaryTree Unit} {n : ℕ}

/-- Euclidean parameter space `ℝ^{n_v (n - 1)}` for local parametrizations of `feasibleSet`. -/
abbrev ParamSpace (t : BinaryTree Unit) (n : ℕ) :=
  EuclideanSpace ℝ (Fin (Fintype.card (InnerVertex t) * (n - 1)))

/-- Ambient configuration space `(ℝⁿ)^{n_v}` of inner-vertex coordinates. -/
abbrev ConfigSpace (t : BinaryTree Unit) (n : ℕ) :=
  InnerVertex t → EuclideanSpace ℝ (Fin n)

/-- Predicate stating that `(U, u₀, σ)` is a `C^∞` regular local parametrization of
`feasibleSet leaves` around `β₀` of dimension `n_v * (n - 1)`. -/
def IsRegularParametrization (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β₀ : ConfigSpace t n) (U : Set (ParamSpace t n)) (u₀ : ParamSpace t n)
    (σ : ParamSpace t n → ConfigSpace t n) : Prop :=
  IsOpen U ∧ u₀ ∈ U ∧ σ u₀ = β₀ ∧ σ '' U ⊆ feasibleSet leaves ∧
    (∀ u ∈ U, IsRegular leaves (σ u)) ∧
    (∃ V : Set (ConfigSpace t n), IsOpen V ∧ β₀ ∈ V ∧ V ∩ feasibleSet leaves = σ '' U) ∧
    ContDiffOn ℝ ⊤ σ U ∧ Set.InjOn σ U ∧
    (∃ g : ConfigSpace t n → ParamSpace t n, ContinuousOn g (σ '' U) ∧ ∀ u ∈ U, g (σ u) = u) ∧
    (∀ u ∈ U, Function.Injective (fderiv ℝ σ u))

/-- Unfolding equation for `IsRegularParametrization`. -/
theorem isRegularParametrization_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β₀ : ConfigSpace t n) (U : Set (ParamSpace t n)) (u₀ : ParamSpace t n)
    (σ : ParamSpace t n → ConfigSpace t n) :
    IsRegularParametrization leaves β₀ U u₀ σ =
      (IsOpen U ∧ u₀ ∈ U ∧ σ u₀ = β₀ ∧ σ '' U ⊆ feasibleSet leaves ∧
        (∀ u ∈ U, IsRegular leaves (σ u)) ∧
        (∃ V : Set (ConfigSpace t n), IsOpen V ∧ β₀ ∈ V ∧ V ∩ feasibleSet leaves = σ '' U) ∧
        ContDiffOn ℝ ⊤ σ U ∧ Set.InjOn σ U ∧
        (∃ g : ConfigSpace t n → ParamSpace t n,
          ContinuousOn g (σ '' U) ∧ ∀ u ∈ U, g (σ u) = u) ∧
        (∀ u ∈ U, Function.Injective (fderiv ℝ σ u))) := rfl

/-- Equivalence characterization of `IsRegularParametrization`. -/
@[simp, grind =]
theorem isRegularParametrization_iff (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β₀ : ConfigSpace t n) (U : Set (ParamSpace t n)) (u₀ : ParamSpace t n)
    (σ : ParamSpace t n → ConfigSpace t n) :
    IsRegularParametrization leaves β₀ U u₀ σ ↔
      (IsOpen U ∧ u₀ ∈ U ∧ σ u₀ = β₀ ∧ σ '' U ⊆ feasibleSet leaves ∧
        (∀ u ∈ U, IsRegular leaves (σ u)) ∧
        (∃ V : Set (ConfigSpace t n), IsOpen V ∧ β₀ ∈ V ∧ V ∩ feasibleSet leaves = σ '' U) ∧
        ContDiffOn ℝ ⊤ σ U ∧ Set.InjOn σ U ∧
        (∃ g : ConfigSpace t n → ParamSpace t n,
          ContinuousOn g (σ '' U) ∧ ∀ u ∈ U, g (σ u) = u) ∧
        (∀ u ∈ U, Function.Injective (fderiv ℝ σ u))) := Iff.rfl

/-- Any regular parametrization covers a neighborhood of `β₀` in `feasibleSet leaves`. -/
theorem mem_nhdsWithin_of_isRegularParametrization
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β₀ : ConfigSpace t n}
    {U : Set (ParamSpace t n)} {u₀ : ParamSpace t n} {σ : ParamSpace t n → ConfigSpace t n}
    (h : IsRegularParametrization leaves β₀ U u₀ σ) :
    σ '' U ∈ 𝓝[feasibleSet leaves] β₀ := by
  rcases (isRegularParametrization_iff _ _ _ _ _).1 h with
    ⟨_, _, _, _, _, ⟨V, hVo, hβV, hVeq⟩, _⟩
  exact mem_nhdsWithin.2 ⟨V, hVo, hβV, hVeq.subset⟩

/-- Smoothness (`C^∞`, i.e. `(⊤ : ℕ∞)`) of any regular local parametrization `σ` on `U`. -/
theorem contDiffOn_infty_of_isRegularParametrization
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β₀ : ConfigSpace t n}
    {U : Set (ParamSpace t n)} {u₀ : ParamSpace t n} {σ : ParamSpace t n → ConfigSpace t n}
    (h : IsRegularParametrization leaves β₀ U u₀ σ) :
    ContDiffOn ℝ (⊤ : ℕ∞) σ U :=
  ((isRegularParametrization_iff _ _ _ _ _).1 h).2.2.2.2.2.2.1.of_le le_top

private def joinInnerEquiv (l r : BinaryTree Unit) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (((InnerVertex l → E) × (InnerVertex r → E)) × E) ≃L[ℝ]
      (InnerVertex (.node () l r) → E) where
  toFun x
    | .root => x.2
    | .left i => x.1.1 i
    | .right i => x.1.2 i
  invFun f := ((fun i ↦ f (.left i), fun i ↦ f (.right i)), f .root)
  left_inv x := by rcases x with ⟨⟨_, _⟩, _⟩; rfl
  right_inv f := by ext i; cases i <;> rfl
  map_add' x y := by ext i; cases i <;> rfl
  map_smul' c x := by ext i; cases i <;> rfl
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    cases i with
    | root => exact continuous_snd
    | left x => exact (continuous_apply x).comp (continuous_fst.comp continuous_fst)
    | right x => exact (continuous_apply x).comp (continuous_snd.comp continuous_fst)
  continuous_invFun := by
    refine Continuous.prodMk ?_ (continuous_apply (InnerVertex.root))
    exact Continuous.prodMk (continuous_pi fun x ↦ continuous_apply (InnerVertex.left x))
      (continuous_pi fun x ↦ continuous_apply (InnerVertex.right x))

private noncomputable def splitDomainEquiv (l r : BinaryTree Unit) (n : ℕ) :
    ParamSpace (.node () l r) n ≃L[ℝ]
      (ParamSpace l n × ParamSpace r n) × EuclideanSpace ℝ (Fin (n - 1)) := by
  have hd : Fintype.card (InnerVertex (.node () l r)) * (n - 1) =
      (Fintype.card (InnerVertex l) * (n - 1) +
        Fintype.card (InnerVertex r) * (n - 1)) + (n - 1) := by
    have hc : Fintype.card (InnerVertex (.node () l r)) =
        Fintype.card (InnerVertex l) + Fintype.card (InnerVertex r) + 1 := by
      rw [card_innerVertex, card_innerVertex, card_innerVertex, BinaryTree.numNodes]
    rw [hc]; ring
  let e1 := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hd)).toContinuousLinearEquiv
  let e2 := EuclideanSpace.finAddEquivProd (𝕜 := ℝ)
    (n := Fintype.card (InnerVertex l) * (n - 1) + Fintype.card (InnerVertex r) * (n - 1))
    (m := n - 1)
  let e3 := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)
    (n := Fintype.card (InnerVertex l) * (n - 1))
    (m := Fintype.card (InnerVertex r) * (n - 1))).prodCongr
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n - 1))))
  exact (e1.trans e2).trans e3

private lemma open_preimage_shrink {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {S : Set F} {g : F → E} (hg : ContinuousOn g S) {U' : Set E} (hU' : IsOpen U') :
    ∃ W : Set F, IsOpen W ∧ W ∩ S = S ∩ g ⁻¹' U' := by
  have hcont : Continuous (S.domRestrict g) := continuousOn_iff_continuous_domRestrict.1 hg
  rcases isOpen_induced_iff.1 (hU'.preimage hcont) with ⟨W, hWo, hW⟩
  refine ⟨W, hWo, ?_⟩
  ext y; constructor
  · rintro ⟨hyW, hyS⟩; exact ⟨hyS, by
      have : (⟨y, hyS⟩ : S) ∈ Subtype.val ⁻¹' W := hyW; rw [hW] at this; exact this⟩
  · rintro ⟨hyS, hyU⟩; exact ⟨by
      have : (⟨y, hyS⟩ : S) ∈ (S.domRestrict g) ⁻¹' U' := hyU; rw [← hW] at this; exact this, hyS⟩

private def nodeGoodPair {l r : BinaryTree Unit}
    (leavesL : LeafVertex l → EuclideanSpace ℝ (Fin n))
    (leavesR : LeafVertex r → EuclideanSpace ℝ (Fin n))
    (w₀ : EuclideanSpace ℝ (Fin n)) (q : ConfigSpace l n × ConfigSpace r n) : Prop :=
  |rootHeight leavesL q.1 - rootHeight leavesR q.2| <
      dist (rootPos leavesL q.1) (rootPos leavesR q.2) ∧
    0 < dist (rootPos leavesL q.1) (rootPos leavesR q.2) +
      ⟪rootPos leavesL q.1 - rootPos leavesR q.2, w₀⟫

private lemma isOpen_nodeGoodPair {l r : BinaryTree Unit}
    (leavesL : LeafVertex l → EuclideanSpace ℝ (Fin n))
    (leavesR : LeafVertex r → EuclideanSpace ℝ (Fin n)) (w₀ : EuclideanSpace ℝ (Fin n)) :
    IsOpen {q | nodeGoodPair leavesL leavesR w₀ q} := by
  have hL := (continuous_rootPos leavesL).comp (continuous_fst : Continuous (Prod.fst :
    ConfigSpace l n × ConfigSpace r n → _))
  have hR := (continuous_rootPos leavesR).comp (continuous_snd : Continuous (Prod.snd :
    ConfigSpace l n × ConfigSpace r n → _))
  have hhL := (continuous_rootHeight leavesL).comp (continuous_fst : Continuous (Prod.fst :
    ConfigSpace l n × ConfigSpace r n → _))
  have hhR := (continuous_rootHeight leavesR).comp (continuous_snd : Continuous (Prod.snd :
    ConfigSpace l n × ConfigSpace r n → _))
  exact (isOpen_lt (hhL.sub hhR).abs (hL.dist hR)).inter
    (isOpen_lt continuous_const ((hL.dist hR).add ((hL.sub hR).inner continuous_const)))

/-- Local `C^∞` regular hyperboloid parametrization of `feasibleSet leaves` around any regular
point `β₀`, of dimension `n_v * (n - 1)`. -/
theorem propParametrization (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β₀ : ConfigSpace t n) (hreg : IsRegular leaves β₀) :
    ∃ U u₀ σ, IsRegularParametrization leaves β₀ U u₀ σ := by
  induction t with
  | nil =>
    have hc0 : Fintype.card (InnerVertex .nil) * (n - 1) = 0 := by
      rw [card_innerVertex, BinaryTree.numNodes]; simp
    have hsub : Subsingleton (ParamSpace .nil n) :=
      ⟨fun x y ↦ by ext i; exact Fin.elim0 (Fin.cast hc0 i)⟩
    let σ₀ : ParamSpace .nil n → ConfigSpace .nil n := fun _ i ↦ nomatch i
    refine ⟨Set.univ, 0, σ₀, (isRegularParametrization_iff _ _ _ _ _).2
      ⟨isOpen_univ, trivial, ?_, ?_, ?_, ⟨Set.univ, isOpen_univ, trivial, ?_⟩,
        contDiffOn_const, ?_, ?_, ?_⟩⟩
    · ext i; exact nomatch i
    · intro _ _; exact (mem_feasibleSet_iff _ _).2 fun i ↦ nomatch i
    · intro _ _
      refine (isRegular_iff _ _).2 ⟨(mem_feasibleSet_iff _ _).2 (fun i ↦ (nomatch i)), ?_, ?_⟩
      · rintro ⟨i, _⟩; exact nomatch i
      · intro i; exact nomatch i
    · ext β
      exact ⟨fun _ ↦ ⟨0, trivial, by ext i; exact nomatch i⟩,
        fun _ ↦ ⟨trivial, (mem_feasibleSet_iff _ _).2 fun i ↦ nomatch i⟩⟩
    · intro _ _ _ _ _; exact Subsingleton.elim _ _
    · exact ⟨fun _ ↦ 0, continuousOn_const, fun u _ ↦ Subsingleton.elim 0 u⟩
    · intro _ _ _ _ _; exact Subsingleton.elim _ _
  | node u l r ihl ihr =>
    cases u
    obtain ⟨hreg_feas, hreg_pos, _⟩ := (isRegular_iff leaves β₀).1 hreg
    have hne_root : β₀ .root ≠ fullPos leaves β₀ (leftChild .root) := by
      have hpos := hreg_pos (.root, false)
      rw [edgeLen_left] at hpos
      exact dist_pos.1 hpos
    have hn : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      exact hne_root (by ext i; exact Fin.elim0 i)
    let leavesL : LeafVertex l → EuclideanSpace ℝ (Fin n) := fun x ↦ leaves (.left x)
    let leavesR : LeafVertex r → EuclideanSpace ℝ (Fin n) := fun x ↦ leaves (.right x)
    let β₀L : ConfigSpace l n := fun x ↦ β₀ (.left x)
    let β₀R : ConfigSpace r n := fun x ↦ β₀ (.right x)
    obtain ⟨U₁, u₁, σ₁, hU₁o, hu₁, hσ₁u, _, hσ₁reg, ⟨V₁, hV₁o, _, hV₁eq⟩,
      hσ₁diff, _, ⟨g₁, hg₁c, hg₁inv⟩, hσ₁fd⟩ := ihl leavesL β₀L (isRegular_left hreg)
    obtain ⟨U₂, u₂, σ₂, hU₂o, hu₂, hσ₂u, _, hσ₂reg, ⟨V₂, hV₂o, _, hV₂eq⟩,
      hσ₂diff, _, ⟨g₂, hg₂c, hg₂inv⟩, hσ₂fd⟩ := ihr leavesR β₀R (isRegular_right hreg)
    have hL_c : fullPos leaves β₀ (leftChild .root) = rootPos leavesL β₀L := by
      rw [leftChild_root, ← fullPos_left_map, rootPos]
    have hR_c : fullPos leaves β₀ (rightChild .root) = rootPos leavesR β₀R := by
      rw [rightChild_root, ← fullPos_right_map, rootPos]
    have hineq₀ : |rootHeight leavesR β₀R - rootHeight leavesL β₀L| <
        dist (rootPos leavesL β₀L) (rootPos leavesR β₀R) := by
      have h0 := isRegular_strict_ineq hreg .root
      rwa [hL_c, hR_c, rootHeight_left_eq, rootHeight_right_eq] at h0
    have hv₀_ne : rootPos leavesL β₀L ≠ rootPos leavesR β₀R :=
      dist_pos.1 (lt_of_le_of_lt (abs_nonneg _) hineq₀)
    let w₀ : EuclideanSpace ℝ (Fin n) := unitDir (rootPos leavesL β₀L) (rootPos leavesR β₀R)
    have hw₀_norm : ‖w₀‖ = 1 := norm_unitDir hv₀_ne
    have hw₀_ne : w₀ ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    have hβ₀_good : nodeGoodPair leavesL leavesR w₀ (β₀L, β₀R) := by
      refine ⟨by simpa only [abs_sub_comm] using hineq₀, ?_⟩
      have hdist := dist_pos.2 hv₀_ne
      have hin : ⟪rootPos leavesL β₀L - rootPos leavesR β₀R, w₀⟫ =
          dist (rootPos leavesL β₀L) (rootPos leavesR β₀R) := by
        simp only [w₀, unitDir_def, real_inner_smul_right, real_inner_self_eq_norm_sq,
          ← dist_eq_norm]
        have hd := hdist.ne'; field_simp [hd]
      linarith
    have hpre_open : IsOpen ((U₁ ×ˢ U₂) ∩
        (fun p : ParamSpace l n × ParamSpace r n ↦ (σ₁ p.1, σ₂ p.2)) ⁻¹'
          {q | nodeGoodPair leavesL leavesR w₀ q}) :=
      ((hσ₁diff.continuousOn.comp
          (continuousOn_fst : ContinuousOn Prod.fst (U₁ ×ˢ U₂))
          (fun _ (hp : _ ∈ U₁ ×ˢ U₂) ↦ hp.1)).prodMk
        (hσ₂diff.continuousOn.comp
          (continuousOn_snd : ContinuousOn Prod.snd (U₁ ×ˢ U₂))
          (fun _ (hp : _ ∈ U₁ ×ˢ U₂) ↦ hp.2))).isOpen_inter_preimage
          (hU₁o.prod hU₂o) (isOpen_nodeGoodPair leavesL leavesR w₀)
    rcases isOpen_prod_iff.1 hpre_open u₁ u₂
        ⟨⟨hu₁, hu₂⟩, by simpa [hσ₁u, hσ₂u] using hβ₀_good⟩ with
      ⟨U₁', U₂', hU₁'o, hU₂'o, hu₁', hu₂', hsub_prod⟩
    have hU₁'_sub : U₁' ⊆ U₁ := fun x hx ↦ (@hsub_prod (x, u₂) ⟨hx, hu₂'⟩).1.1
    have hU₂'_sub : U₂' ⊆ U₂ := fun x hx ↦ (@hsub_prod (u₁, x) ⟨hu₁', hx⟩).1.2
    obtain ⟨W₁, hW₁o, hW₁eq⟩ := open_preimage_shrink hg₁c hU₁'o
    obtain ⟨W₂, hW₂o, hW₂eq⟩ := open_preimage_shrink hg₂c hU₂'o
    let V₁' := W₁ ∩ V₁; let V₂' := W₂ ∩ V₂
    have hV₁'eq : V₁' ∩ feasibleSet leavesL = σ₁ '' U₁' := by
      rw [show V₁' ∩ feasibleSet leavesL = W₁ ∩ (V₁ ∩ feasibleSet leavesL) by
        ext x; simp [V₁', and_assoc], hV₁eq, hW₁eq]
      ext x; constructor
      · rintro ⟨⟨u, hu, rfl⟩, hgu⟩
        rw [Set.mem_preimage, hg₁inv u hu] at hgu
        exact ⟨u, hgu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, hU₁'_sub hu, rfl⟩, by simpa [hg₁inv u (hU₁'_sub hu)] using hu⟩
    have hV₂'eq : V₂' ∩ feasibleSet leavesR = σ₂ '' U₂' := by
      rw [show V₂' ∩ feasibleSet leavesR = W₂ ∩ (V₂ ∩ feasibleSet leavesR) by
        ext x; simp [V₂', and_assoc], hV₂eq, hW₂eq]
      ext x; constructor
      · rintro ⟨⟨u, hu, rfl⟩, hgu⟩
        rw [Set.mem_preimage, hg₂inv u hu] at hgu
        exact ⟨u, hgu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, hU₂'_sub hu, rfl⟩, by simpa [hg₂inv u (hU₂'_sub hu)] using hu⟩
    let aFn : ConfigSpace l n × ConfigSpace r n → ℝ :=
      fun q ↦ (rootHeight leavesL q.1 - rootHeight leavesR q.2) / 2
    let epsFn : ConfigSpace l n × ConfigSpace r n → ℝ :=
      fun q ↦ dist (rootPos leavesL q.1) (rootPos leavesR q.2) / 2
    let cFn : ConfigSpace l n × ConfigSpace r n → EuclideanSpace ℝ (Fin n) :=
      fun q ↦ (1 / 2 : ℝ) • (rootPos leavesL q.1 + rootPos leavesR q.2)
    let wFn : ConfigSpace l n × ConfigSpace r n → EuclideanSpace ℝ (Fin n) :=
      fun q ↦ unitDir (rootPos leavesL q.1) (rootPos leavesR q.2)
    let η : (ParamSpace l n × ParamSpace r n) × EuclideanSpace ℝ (Fin (n - 1)) →
        EuclideanSpace ℝ (Fin n) :=
      fun p ↦ hyperboloidPoint hn hw₀_ne
        (aFn (σ₁ p.1.1, σ₂ p.1.2)) (epsFn (σ₁ p.1.1, σ₂ p.1.2))
        (cFn (σ₁ p.1.1, σ₂ p.1.2)) (wFn (σ₁ p.1.1, σ₂ p.1.2)) p.2
    let split := splitDomainEquiv l r n
    let join := joinInnerEquiv l r (EuclideanSpace ℝ (Fin n))
    let σ' : (ParamSpace l n × ParamSpace r n) × EuclideanSpace ℝ (Fin (n - 1)) →
        ConfigSpace (.node () l r) n := fun p ↦ join ((σ₁ p.1.1, σ₂ p.1.2), η p)
    let U : Set (ParamSpace (.node () l r) n) := split ⁻¹' ((U₁' ×ˢ U₂') ×ˢ Set.univ)
    let σ := σ' ∘ split
    let z₀ := orthoSubspaceProj hn hw₀_ne (hyperReflInv w₀ w₀
      ((β₀ .root - cFn (β₀L, β₀R)) - ⟪β₀ .root - cFn (β₀L, β₀R), w₀⟫ • w₀))
    let u₀ := split.symm ((u₁, u₂), z₀)
    have hgood_props : ∀ q, nodeGoodPair leavesL leavesR w₀ q →
        |aFn q| < epsFn q ∧ ‖wFn q‖ = 1 ∧ wFn q + w₀ ≠ 0 ∧
        cFn q + epsFn q • wFn q = rootPos leavesL q.1 ∧
        cFn q - epsFn q • wFn q = rootPos leavesR q.2 := by
      rintro q ⟨habs, hpos_w⟩
      have hdist_pos := lt_of_le_of_lt (abs_nonneg _) habs
      have hne_pos := dist_pos.1 hdist_pos
      have hw_ne : wFn q + w₀ ≠ 0 := fun hzero ↦ by
        have hdot := congrArg (fun v ↦ ⟪v, w₀⟫) hzero
        simp only [inner_add_left, inner_zero_left, real_inner_self_eq_norm_sq, hw₀_norm] at hdot
        have hpos_eq : dist (rootPos leavesL q.1) (rootPos leavesR q.2) +
            ⟪rootPos leavesL q.1 - rootPos leavesR q.2, w₀⟫ =
            dist (rootPos leavesL q.1) (rootPos leavesR q.2) * (1 + ⟪wFn q, w₀⟫) := by
          simp only [wFn, unitDir_def, real_inner_smul_left, ← dist_eq_norm]
          have hd := hdist_pos.ne'; field_simp [hd]
        rw [show 1 + ⟪wFn q, w₀⟫ = 0 by norm_num at hdot; linarith, mul_zero] at hpos_eq
        linarith
      have hdiff_vec : (2 * epsFn q) • wFn q = rootPos leavesL q.1 - rootPos leavesR q.2 := by
        simp only [epsFn, wFn, unitDir_def, ← dist_eq_norm, smul_smul]
        have hd := hdist_pos.ne'
        rw [show 2 * (dist (rootPos leavesL q.1) (rootPos leavesR q.2) / 2) *
          (dist (rootPos leavesL q.1) (rootPos leavesR q.2))⁻¹ = 1 by field_simp [hd], one_smul]
      refine ⟨by dsimp only [aFn, epsFn]; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
                 linarith,
        norm_unitDir hne_pos, hw_ne, ?_, ?_⟩
      · have h1 : cFn q + epsFn q • wFn q = (1 / 2 : ℝ) • ((rootPos leavesL q.1 +
          rootPos leavesR q.2) + (2 * epsFn q) • wFn q) := by dsimp only [cFn]; module
        rw [h1, hdiff_vec]; module
      · have h2 : cFn q - epsFn q • wFn q = (1 / 2 : ℝ) • ((rootPos leavesL q.1 +
          rootPos leavesR q.2) - (2 * epsFn q) • wFn q) := by dsimp only [cFn]; module
        rw [h2, hdiff_vec]; module
    have hσ_mem_feas_reg : ∀ p ∈ (U₁' ×ˢ U₂') ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin (n - 1)))),
        σ' p ∈ feasibleSet leaves ∧ IsRegular leaves (σ' p) := by
      rintro ⟨⟨t', s'⟩, z'⟩ ⟨⟨ht', hs'⟩, _⟩
      obtain ⟨haε, hw_norm, hw_ne, hv1_eq, hv2_eq⟩ :=
        hgood_props (σ₁ t', σ₂ s') (@hsub_prod (t', s') ⟨ht', hs'⟩).2
      obtain ⟨_, _, hd1_pos, hd2_pos, hdiff_dist, hdir_ne⟩ :=
        hyperboloidPoint_dists hn hw₀_ne hw₀_norm haε (c := cFn (σ₁ t', σ₂ s')) hw_norm hw_ne z'
      let β := σ' ((t', s'), z')
      have hβ_root : β .root = hyperboloidPoint hn hw₀_ne (aFn (σ₁ t', σ₂ s'))
          (epsFn (σ₁ t', σ₂ s')) (cFn (σ₁ t', σ₂ s')) (wFn (σ₁ t', σ₂ s')) z' := rfl
      have hβL : (fun x ↦ β (.left x)) = σ₁ t' := rfl
      have hβR : (fun x ↦ β (.right x)) = σ₂ s' := rfl
      have hL_leaves : (fun x ↦ leaves (.left x)) = leavesL := rfl
      have hR_leaves : (fun x ↦ leaves (.right x)) = leavesR := rfl
      have hL_c' : fullPos leaves β (leftChild .root) = rootPos leavesL (σ₁ t') := by
        rw [leftChild_root, ← fullPos_left_map, hL_leaves, hβL, rootPos]
      have hR_c' : fullPos leaves β (rightChild .root) = rootPos leavesR (σ₂ s') := by
        rw [rightChild_root, ← fullPos_right_map, hR_leaves, hβR, rootPos]
      have hroot_eq : edgeLen leaves β (.root, false) - edgeLen leaves β (.root, true) =
          subtreeHeight leaves β (rightChild .root) -
            subtreeHeight leaves β (leftChild .root) := by
        rw [edgeLen_left, edgeLen_right, hL_c', hR_c', rootHeight_left_eq, rootHeight_right_eq,
          hL_leaves, hR_leaves, hβL, hβR, hβ_root, ← hv1_eq, ← hv2_eq, hdiff_dist]
        dsimp only [aFn]; ring
      have hL_reg : IsRegular (fun x ↦ leaves (.left x)) (fun x ↦ β (.left x)) := by
        rw [hL_leaves, hβL]; exact hσ₁reg t' (hU₁'_sub ht')
      have hR_reg : IsRegular (fun x ↦ leaves (.right x)) (fun x ↦ β (.right x)) := by
        rw [hR_leaves, hβR]; exact hσ₂reg s' (hU₂'_sub hs')
      have hreg_β := isRegular_node hL_reg hR_reg hroot_eq
        (by rw [edgeLen_left, hL_c', hβ_root, ← hv1_eq]; exact hd1_pos)
        (by rw [edgeLen_right, hR_c', hβ_root, ← hv2_eq]; exact hd2_pos)
        (by rw [uLeft_def, uRight_def, hL_c', hR_c', hβ_root, ← hv1_eq, ← hv2_eq]; exact hdir_ne)
      exact ⟨((isRegular_iff _ _).1 hreg_β).1, hreg_β⟩
    have hσu₀ : σ u₀ = β₀ := by
      obtain ⟨haε₀, _, hw_ne₀, hv1_eq₀, hv2_eq₀⟩ := hgood_props (β₀L, β₀R) hβ₀_good
      have hroot_diff : dist (β₀ .root) (cFn (β₀L, β₀R) + epsFn (β₀L, β₀R) • w₀) -
          dist (β₀ .root) (cFn (β₀L, β₀R) - epsFn (β₀L, β₀R) • w₀) = -2 * aFn (β₀L, β₀R) := by
        rw [hv1_eq₀, hv2_eq₀, ← hL_c, ← hR_c]
        have hhy := (mem_feasibleSet_iff_hyperboloid leaves β₀).1 hreg_feas .root
        rw [← edgeLen_left leaves β₀ .root, ← edgeLen_right leaves β₀ .root, hhy,
          rootHeight_left_eq, rootHeight_right_eq]
        dsimp only [aFn]; ring
      have hη_eq : η ((u₁, u₂), z₀) = β₀ .root := by
        dsimp only [η]; rw [hσ₁u, hσ₂u]
        exact hyperboloidPoint_converse hn hw₀_ne hw₀_norm haε₀ hw₀_norm hw_ne₀ hroot_diff
      have hσ_app : σ u₀ = σ' ((u₁, u₂), z₀) := by
        dsimp only [σ, u₀]; rw [Function.comp_apply, split.apply_symm_apply]
      rw [hσ_app]
      funext i; cases i with
      | root => exact hη_eq
      | left x =>
        have hL : σ' ((u₁, u₂), z₀) (.left x) = σ₁ u₁ x := rfl
        rw [hL, hσ₁u]
      | right x =>
        have hR : σ' ((u₁, u₂), z₀) (.right x) = σ₂ u₂ x := rfl
        rw [hR, hσ₂u]
    have hV_open : ∃ V : Set (ConfigSpace (.node () l r) n),
        IsOpen V ∧ β₀ ∈ V ∧ V ∩ feasibleSet leaves = σ '' U := by
      let V : Set (ConfigSpace (.node () l r) n) :=
        (fun β ↦ fun x ↦ β (.left x)) ⁻¹' (W₁ ∩ V₁) ∩
          ((fun β ↦ fun x ↦ β (.right x)) ⁻¹' (W₂ ∩ V₂) ∩
            (fun β ↦ (fun x ↦ β (.left x), fun x ↦ β (.right x))) ⁻¹'
              {q | nodeGoodPair leavesL leavesR w₀ q})
      have hL_cont : Continuous (fun β : ConfigSpace (.node () l r) n ↦ fun x ↦ β (.left x)) :=
        continuous_pi fun x ↦ continuous_apply (InnerVertex.left x)
      have hR_cont : Continuous (fun β : ConfigSpace (.node () l r) n ↦ fun x ↦ β (.right x)) :=
        continuous_pi fun x ↦ continuous_apply (InnerVertex.right x)
      refine ⟨V, ((hW₁o.inter hV₁o).preimage hL_cont).inter
          (((hW₂o.inter hV₂o).preimage hR_cont).inter
            ((isOpen_nodeGoodPair leavesL leavesR w₀).preimage (hL_cont.prodMk hR_cont))),
        ⟨by have h : β₀L ∈ σ₁ '' U₁' := ⟨u₁, hu₁', hσ₁u⟩; rw [← hV₁'eq] at h; exact h.1,
         by have h : β₀R ∈ σ₂ '' U₂' := ⟨u₂, hu₂', hσ₂u⟩; rw [← hV₂'eq] at h; exact h.1,
         hβ₀_good⟩, ?_⟩
      ext β; constructor
      · rintro ⟨⟨hβV₁, hβV₂, hβgood⟩, hβfeas⟩
        obtain ⟨_, hβL_feas, hβR_feas⟩ := (mem_feasibleSet_node_iff leaves β).1 hβfeas
        have hβL_mem : (fun x ↦ β (.left x)) ∈ σ₁ '' U₁' := by
          rw [← hV₁'eq]; exact ⟨hβV₁, hβL_feas⟩
        have hβR_mem : (fun x ↦ β (.right x)) ∈ σ₂ '' U₂' := by
          rw [← hV₂'eq]; exact ⟨hβV₂, hβR_feas⟩
        rcases hβL_mem with ⟨t', ht', ht'eq⟩
        rcases hβR_mem with ⟨s', hs', hs'eq⟩
        let q := (fun x ↦ β (.left x), fun x ↦ β (.right x))
        obtain ⟨haε, hw_norm, hw_ne, hv1_eq, hv2_eq⟩ := hgood_props q hβgood
        let z' := orthoSubspaceProj hn hw₀_ne (hyperReflInv w₀ (wFn q)
          ((β .root - cFn q) - ⟪β .root - cFn q, wFn q⟫ • wFn q))
        have hL_c' : rootPos leavesL q.1 = fullPos leaves β (leftChild .root) := by
          rw [leftChild_root, ← fullPos_left_map, rootPos]
        have hR_c' : rootPos leavesR q.2 = fullPos leaves β (rightChild .root) := by
          rw [rightChild_root, ← fullPos_right_map, rootPos]
        have hdiff_β : dist (β .root) (cFn q + epsFn q • wFn q) -
            dist (β .root) (cFn q - epsFn q • wFn q) = -2 * aFn q := by
          rw [hv1_eq, hv2_eq, hL_c', hR_c']
          have hhy := (mem_feasibleSet_iff_hyperboloid leaves β).1 hβfeas .root
          rw [← edgeLen_left leaves β .root, ← edgeLen_right leaves β .root, hhy,
            rootHeight_left_eq, rootHeight_right_eq]
          dsimp only [aFn]; ring
        have hη_β : η ((t', s'), z') = β .root := by
          dsimp only [η]; rw [ht'eq, hs'eq]
          exact hyperboloidPoint_converse hn hw₀_ne hw₀_norm haε hw_norm hw_ne hdiff_β
        refine ⟨split.symm ((t', s'), z'), ?_, ?_⟩
        · dsimp only [U]
          rw [Set.mem_preimage, split.apply_symm_apply]
          exact ⟨⟨ht', hs'⟩, trivial⟩
        · have hσ_app : σ (split.symm ((t', s'), z')) = σ' ((t', s'), z') := by
            dsimp only [σ]; rw [Function.comp_apply, split.apply_symm_apply]
          rw [hσ_app]
          funext i; cases i with
          | root => exact hη_β
          | left x =>
            have hL : σ' ((t', s'), z') (.left x) = σ₁ t' x := rfl
            rw [hL]; exact congrFun ht'eq x
          | right x =>
            have hR : σ' ((t', s'), z') (.right x) = σ₂ s' x := rfl
            rw [hR]; exact congrFun hs'eq x
      · rintro ⟨u', hu', rfl⟩
        have hu'_prod :
            split u' ∈ (U₁' ×ˢ U₂') ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin (n - 1)))) :=
          hu'
        have hL_mem : σ₁ (split u').1.1 ∈ V₁' := by
          have := mem_image_of_mem σ₁ hu'_prod.1.1; rw [← hV₁'eq] at this; exact this.1
        have hR_mem : σ₂ (split u').1.2 ∈ V₂' := by
          have := mem_image_of_mem σ₂ hu'_prod.1.2; rw [← hV₂'eq] at this; exact this.1
        exact ⟨⟨hL_mem, hR_mem, (hsub_prod hu'_prod.1).2⟩,
          (hσ_mem_feas_reg (split u') hu'_prod).1⟩
    have hcontDiff_σ' : ContDiffOn ℝ ⊤ σ' ((U₁' ×ˢ U₂') ×ˢ Set.univ) := by
      let S₁₂ := U₁' ×ˢ U₂'
      have hσ₁_S := hσ₁diff.comp
        (contDiff_fst.contDiffOn : ContDiffOn ℝ ⊤ Prod.fst S₁₂)
        (fun _ (hq : _ ∈ S₁₂) ↦ hU₁'_sub hq.1)
      have hσ₂_S := hσ₂diff.comp
        (contDiff_snd.contDiffOn : ContDiffOn ℝ ⊤ Prod.snd S₁₂)
        (fun _ (hq : _ ∈ S₁₂) ↦ hU₂'_sub hq.2)
      have hp₁_S := contDiffOn_rootPos leavesL hσ₁_S
      have hp₂_S := contDiffOn_rootPos leavesR hσ₂_S
      have hh₁_S := contDiffOn_rootHeight leavesL hσ₁_S fun q hq e ↦
        ((isRegular_iff _ _).1 (hσ₁reg q.1 (hU₁'_sub hq.1))).2.1 e
      have hh₂_S := contDiffOn_rootHeight leavesR hσ₂_S fun q hq e ↦
        ((isRegular_iff _ _).1 (hσ₂reg q.2 (hU₂'_sub hq.2))).2.1 e
      have hne_dist :
          ∀ q ∈ S₁₂, rootPos leavesL (σ₁ q.1) ≠ rootPos leavesR (σ₂ q.2) :=
        fun q hq ↦ dist_pos.1 (lt_of_le_of_lt (abs_nonneg _) (hsub_prod hq).2.1)
      have hd_S := hp₁_S.dist ℝ hp₂_S hne_dist
      have hw_S : ContDiffOn ℝ ⊤ (fun q ↦ wFn (σ₁ q.1, σ₂ q.2)) S₁₂ := by
        have hinv := hd_S.inv fun q hq ↦ dist_ne_zero.2 (hne_dist q hq)
        exact (hinv.smul (hp₁_S.sub hp₂_S)).congr fun q _ ↦ by
          simp [wFn, unitDir_def, ← dist_eq_norm]
      have hc_S : ContDiffOn ℝ ⊤ (fun q ↦ cFn (σ₁ q.1, σ₂ q.2)) S₁₂ :=
        ((contDiffOn_const (c := (1 / 2 : ℝ))).smul (hp₁_S.add hp₂_S)).congr fun _ _ ↦ by
          simp [cFn]
      have hη_diff := contDiffOn_hyperboloidPoint hn hw₀_ne ((hh₁_S.sub hh₂_S).div_const 2)
        (hd_S.div_const 2) hc_S hw_S fun q hq ↦ by
          obtain ⟨haε, _, hw_ne, _⟩ := hgood_props _ (hsub_prod hq).2; exact ⟨haε, hw_ne⟩
      have hmaps_fst : MapsTo (Prod.fst : (ParamSpace l n × ParamSpace r n) ×
          EuclideanSpace ℝ (Fin (n - 1)) → ParamSpace l n × ParamSpace r n)
          (S₁₂ ×ˢ Set.univ) S₁₂ := fun _ hp ↦ hp.1
      exact join.toContinuousLinearMap.contDiff.comp_contDiffOn
        (((hσ₁_S.comp contDiff_fst.contDiffOn hmaps_fst).prodMk
          (hσ₂_S.comp contDiff_fst.contDiffOn hmaps_fst)).prodMk hη_diff)
    have hg_exists : ∃ g : ConfigSpace (.node () l r) n → ParamSpace (.node () l r) n,
        ContinuousOn g (σ '' U) ∧ ∀ u ∈ U, g (σ u) = u := by
      let g : ConfigSpace (.node () l r) n → ParamSpace (.node () l r) n := fun β ↦
        let q := (fun x ↦ β (.left x), fun x ↦ β (.right x))
        split.symm ((g₁ q.1, g₂ q.2), orthoSubspaceProj hn hw₀_ne (hyperReflInv w₀ (wFn q)
          ((β .root - cFn q) - ⟪β .root - cFn q, wFn q⟫ • wFn q)))
      refine ⟨g, ?_, ?_⟩
      · have hV_sub : σ '' U ⊆ {β | (fun x ↦ β (.left x)) ∈ σ₁ '' U₁ ∧
            (fun x ↦ β (.right x)) ∈ σ₂ '' U₂ ∧
            nodeGoodPair leavesL leavesR w₀
              (fun x ↦ β (.left x), fun x ↦ β (.right x))} := by
          rintro _ ⟨u', hu', rfl⟩
          exact ⟨⟨(split u').1.1, hU₁'_sub hu'.1.1, rfl⟩,
            ⟨(split u').1.2, hU₂'_sub hu'.1.2, rfl⟩, (hsub_prod hu'.1).2⟩
        have hL_cont : Continuous (fun β : ConfigSpace (.node () l r) n ↦ fun x ↦ β (.left x)) :=
          continuous_pi fun x ↦ continuous_apply (InnerVertex.left x)
        have hR_cont : Continuous (fun β : ConfigSpace (.node () l r) n ↦ fun x ↦ β (.right x)) :=
          continuous_pi fun x ↦ continuous_apply (InnerVertex.right x)
        have hg₁_on := hg₁c.comp hL_cont.continuousOn fun β hβ ↦ (hV_sub hβ).1
        have hg₂_on := hg₂c.comp hR_cont.continuousOn fun β hβ ↦ (hV_sub hβ).2.1
        have hp₁_on := (continuous_rootPos leavesL).comp hL_cont
        have hp₂_on := (continuous_rootPos leavesR).comp hR_cont
        have hw_on : ContinuousOn (fun β : ConfigSpace (.node () l r) n ↦
            wFn (fun x ↦ β (.left x), fun x ↦ β (.right x))) (σ '' U) := by
          have hd_ne : ∀ β ∈ σ '' U, dist (rootPos leavesL (fun x ↦ β (.left x)))
              (rootPos leavesR (fun x ↦ β (.right x))) ≠ 0 := fun β hβ ↦
            ne_of_gt (lt_of_le_of_lt (abs_nonneg _) (hV_sub hβ).2.2.1)
          exact (((hp₁_on.dist hp₂_on).continuousOn.inv₀ hd_ne).smul
            (hp₁_on.sub hp₂_on).continuousOn).congr fun β _ ↦ by
              simp [wFn, unitDir_def, ← dist_eq_norm]
        have hdiff_on : ContinuousOn (fun β : ConfigSpace (.node () l r) n ↦
            β .root - cFn (fun x ↦ β (.left x), fun x ↦ β (.right x))) (σ '' U) :=
          ((continuous_apply (InnerVertex.root)).sub
            ((hp₁_on.add hp₂_on).const_smul (1 / 2 : ℝ))).continuousOn
        have hz'_on := hdiff_on.sub ((hdiff_on.inner (𝕜 := ℝ) hw_on).smul hw_on)
        have href_on := continuousOn_hyperReflInv hw_on hz'_on fun β hβ ↦
          (hgood_props _ (hV_sub hβ).2.2).2.2.1
        exact split.symm.continuous.comp_continuousOn ((hg₁_on.prodMk hg₂_on).prodMk
          ((orthoSubspaceProj hn hw₀_ne).continuous.comp_continuousOn href_on))
      · intro u' hu'
        have hu'_prod : split u' ∈ (U₁' ×ˢ U₂') ×ˢ
            (Set.univ : Set (EuclideanSpace ℝ (Fin (n - 1)))) := hu'
        obtain ⟨_, hw_norm, hw_ne, _⟩ := hgood_props _ (hsub_prod hu'_prod.1).2
        have h1 := hg₁inv _ (hU₁'_sub hu'_prod.1.1)
        have h2 := hg₂inv _ (hU₂'_sub hu'_prod.1.2)
        have h3 := hyperboloidPoint_left_inv hn hw₀_ne hw₀_norm
          (aFn (σ₁ (split u').1.1, σ₂ (split u').1.2))
          (epsFn (σ₁ (split u').1.1, σ₂ (split u').1.2))
          (c := cFn (σ₁ (split u').1.1, σ₂ (split u').1.2)) hw_norm hw_ne (split u').2
        dsimp only [g]
        change split.symm ((g₁ (fun x ↦ σ u' (.left x)), g₂ (fun x ↦ σ u' (.right x))), _) = u'
        change g₁ (σ₁ (split u').1.1) = (split u').1.1 at h1
        change g₂ (σ₂ (split u').1.2) = (split u').1.2 at h2
        rw [show (fun x ↦ σ u' (.left x)) = σ₁ (split u').1.1 from rfl,
          show (fun x ↦ σ u' (.right x)) = σ₂ (split u').1.2 from rfl, h1, h2]
        have h3' : orthoSubspaceProj hn hw₀_ne (hyperReflInv w₀
            (wFn (σ₁ (split u').1.1, σ₂ (split u').1.2))
            ((σ u' .root - cFn (σ₁ (split u').1.1, σ₂ (split u').1.2)) -
              ⟪σ u' .root - cFn (σ₁ (split u').1.1, σ₂ (split u').1.2),
                wFn (σ₁ (split u').1.1, σ₂ (split u').1.2)⟫ •
              wFn (σ₁ (split u').1.1, σ₂ (split u').1.2))) = (split u').2 := h3
        rw [h3']; exact split.symm_apply_apply u'
    refine ⟨U, u₀, σ, ((hU₁'o.prod hU₂'o).prod isOpen_univ).preimage split.continuous,
      by simp [U, u₀, hu₁', hu₂'], hσu₀,
      by rintro _ ⟨u', hu', rfl⟩; exact (hσ_mem_feas_reg (split u') hu').1,
      fun u' hu' ↦ (hσ_mem_feas_reg (split u') hu').2,
      hV_open, hcontDiff_σ'.comp split.contDiff.contDiffOn (fun _ hu' ↦ hu'),
      ?_, hg_exists, ?_⟩
    · rcases hg_exists with ⟨g, _, hginv⟩
      intro x₁ hx₁ x₂ hx₂ heq; rw [← hginv x₁ hx₁, ← hginv x₂ hx₂, heq]
    · intro u' hu'
      have hu'_prod : split u' ∈ (U₁' ×ˢ U₂') ×ˢ
          (Set.univ : Set (EuclideanSpace ℝ (Fin (n - 1)))) := hu'
      have hopen_prod : IsOpen ((U₁' ×ˢ U₂') ×ˢ
          (Set.univ : Set (EuclideanSpace ℝ (Fin (n - 1))))) :=
        (hU₁'o.prod hU₂'o).prod isOpen_univ
      have hdiff_at : DifferentiableAt ℝ σ' (split u') :=
        ((hcontDiff_σ'.differentiableOn (by simp)) _ hu'_prod).differentiableAt
          (hopen_prod.mem_nhds hu'_prod)
      change Function.Injective (fderiv ℝ (σ' ∘ split) u')
      rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.coe_comp]
      refine Function.Injective.comp ?_ (by simpa using split.injective)
      intro dv₁ dv₂ hdv
      have hsub : fderiv ℝ σ' (split u') (dv₁ - dv₂) = 0 := by rw [map_sub, sub_eq_zero.2 hdv]
      have hη_eq : η = fun p ↦ (join.symm (σ' p)).2 := funext fun p ↦ by simp [σ']
      have hdiff_η : DifferentiableAt ℝ η (split u') := by
        rw [hη_eq]
        exact (differentiableAt_snd (𝕜 := ℝ)).comp (split u')
          (join.symm.differentiableAt.comp (split u') hdiff_at)
      have hdiff₁ : DifferentiableAt ℝ σ₁ (split u').1.1 :=
        (hσ₁diff _ (hU₁'_sub hu'_prod.1.1)).differentiableWithinAt (by simp) |>.differentiableAt
          (hU₁o.mem_nhds (hU₁'_sub hu'_prod.1.1))
      have hdiff₂ : DifferentiableAt ℝ σ₂ (split u').1.2 :=
        (hσ₂diff _ (hU₂'_sub hu'_prod.1.2)).differentiableWithinAt (by simp) |>.differentiableAt
          (hU₂o.mem_nhds (hU₂'_sub hu'_prod.1.2))
      have h1 : HasFDerivAt (fun p : (ParamSpace l n × ParamSpace r n) ×
          EuclideanSpace ℝ (Fin (n - 1)) ↦ σ₁ p.1.1)
          ((fderiv ℝ σ₁ (split u').1.1).comp
            ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) (split u') :=
        hdiff₁.hasFDerivAt.comp (split u')
          (((ContinuousLinearMap.fst ℝ (ParamSpace l n) (ParamSpace r n)).comp
            (ContinuousLinearMap.fst ℝ (ParamSpace l n × ParamSpace r n)
              (EuclideanSpace ℝ (Fin (n - 1))))).hasFDerivAt)
      have h2 : HasFDerivAt (fun p : (ParamSpace l n × ParamSpace r n) ×
          EuclideanSpace ℝ (Fin (n - 1)) ↦ σ₂ p.1.2)
          ((fderiv ℝ σ₂ (split u').1.2).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) (split u') :=
        hdiff₂.hasFDerivAt.comp (split u')
          (((ContinuousLinearMap.snd ℝ (ParamSpace l n) (ParamSpace r n)).comp
            (ContinuousLinearMap.fst ℝ (ParamSpace l n × ParamSpace r n)
              (EuclideanSpace ℝ (Fin (n - 1))))).hasFDerivAt)
      have hderiv_σ' : HasFDerivAt σ' (join.toContinuousLinearMap.comp
          (((fderiv ℝ σ₁ (split u').1.1).comp ((ContinuousLinearMap.fst ℝ _ _).comp
            (ContinuousLinearMap.fst ℝ _ _))).prod ((fderiv ℝ σ₂ (split u').1.2).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) |>.prod
            (fderiv ℝ η (split u')))) (split u') :=
        join.hasFDerivAt.comp (split u') ((h1.prodMk h2).prodMk hdiff_η.hasFDerivAt)
      rw [hderiv_σ'.fderiv] at hsub
      have hinner0 : (((fderiv ℝ σ₁ (split u').1.1).comp ((ContinuousLinearMap.fst ℝ _ _).comp
          (ContinuousLinearMap.fst ℝ _ _))).prod ((fderiv ℝ σ₂ (split u').1.2).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) |>.prod
          (fderiv ℝ η (split u'))) (dv₁ - dv₂) = 0 := join.injective (by simpa using hsub)
      have hdt0 : (dv₁ - dv₂).1.1 = 0 := hσ₁fd _ (hU₁'_sub hu'_prod.1.1)
        (by simpa using congrArg (fun p ↦ p.1.1) hinner0)
      have hds0 : (dv₁ - dv₂).1.2 = 0 := hσ₂fd _ (hU₂'_sub hu'_prod.1.2)
        (by simpa using congrArg (fun p ↦ p.1.2) hinner0)
      have hdv_eq : dv₁ - dv₂ = (0, (dv₁ - dv₂).2) := Prod.ext (Prod.ext hdt0 hds0) rfl
      have hslice : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin (n - 1)) ↦ η ((split u').1, z'))
          ((fderiv ℝ η (split u')).comp (ContinuousLinearMap.inr ℝ _ _)) (split u').2 :=
        hdiff_η.hasFDerivAt.comp (split u').2
          ((hasFDerivAt_const (split u').1 (split u').2).prodMk (hasFDerivAt_id (split u').2))
      have hslice_eq :
          (fderiv ℝ (fun z' ↦ η ((split u').1, z')) (split u').2) (dv₁ - dv₂).2 = 0 := by
        rw [hslice.fderiv]; change fderiv ℝ η (split u') (0, (dv₁ - dv₂).2) = 0
        rw [← hdv_eq]; exact congrArg Prod.snd hinner0
      obtain ⟨haε, hw_norm, hw_ne, _⟩ := hgood_props _ (hsub_prod hu'_prod.1).2
      have hdz0 : (dv₁ - dv₂).2 = 0 := fderiv_hyperboloidPoint_z_inj hn hw₀_ne hw₀_norm haε hw_norm
        hw_ne (split u').2 (by simpa [η] using hslice_eq)
      exact sub_eq_zero.1 (by rw [hdv_eq, hdz0]; rfl)

end Parametrization

end Papers.arxiv_2408_11385
