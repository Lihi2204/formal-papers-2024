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

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2408_11385.RootPathTangent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Stationary Points of the Total Tree Length

Stationary points of the total length functional `totalLen` on the LED feasible set
`feasibleSet leaves`, first-order necessary optimality at regular local minimizers, absence of
regular local maxima in ambient dimension `n ≥ 2`, collinearity of the root with its two children,
properly forked stationary points, edge-length functionals along root paths, anti-parallel
exclusions via the height-preserving root-collinear tangent vector `tauH`, coplanarity of incident
edges at every non-root inner vertex, and pairwise non-collinearity of incident unit directions at
properly forked stationary points under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2408.11385».IsStationaryPoint`,
  `Papers.«arxiv-2408.11385».isStationaryPoint_of_isLocalMinOn`,
  `Papers.«arxiv-2408.11385».isStationaryPoint_of_isLengthMinimizer`,
  `Papers.«arxiv-2408.11385».not_isLocalMaxOn_totalLen`: stationary points, first-order necessity,
  and exclusion of regular local maxima.
- `Papers.«arxiv-2408.11385».lemma1`,
  `Papers.«arxiv-2408.11385».root_mem_openSegment_children`: opposite root unit vectors and open
  segment placement of `.root`.
- `Papers.«arxiv-2408.11385».IsProperlyForked`, `Papers.«arxiv-2408.11385».lambda0`,
  `Papers.«arxiv-2408.11385».edgeLenPlus`, `Papers.«arxiv-2408.11385».edgeLenMinus`,
  `Papers.«arxiv-2408.11385».hasFDerivAt_lambda0`: properly forked stationary points and root-path
  edge-length functions.
- `Papers.«arxiv-2408.11385».lemma2`, `Papers.«arxiv-2408.11385».lemma4`,
  `Papers.«arxiv-2408.11385».finrank_span_uLeft_uRight_uUp_le_two`: exclusion of `u_i^L = -u_i^U`
  and `u_i^R = -u_i^U`, linear dependence of `(u_i^L, u_i^R, u_i^U)`, and dimension bound `≤ 2` on
  their span.
- `Papers.«arxiv-2408.11385».tauHDir`, `Papers.«arxiv-2408.11385».tauH`,
  `Papers.«arxiv-2408.11385».tauH_mem_admissibleTangents`,
  `Papers.«arxiv-2408.11385».tauH_mem_tangentSpace`,
  `Papers.«arxiv-2408.11385».fderiv_vertexHeight_tauH_eq_zero`,
  `Papers.«arxiv-2408.11385».fderiv_totalLen_tauH`, `Papers.«arxiv-2408.11385».lemma3`,
  `Papers.«arxiv-2408.11385».pairwise_not_collinear_of_isProperlyForked`: height-preserving
  root-collinear tangent directions, exclusion of `u_i^L = -u_i^R`, and pairwise linear
  independence of incident unit directions.

## Source correspondence

Anchored to `Length-minimizing_LED_Trees_0824.tex`
(`arXiv:2408.11385v1`, `\label{secStationaryPoints}`):

- `\label{secStationaryPoints}` (stationary points and absence of local maxima):
  `IsStationaryPoint`, `isStationaryPoint_of_isLocalMinOn`,
  `isStationaryPoint_of_isLengthMinimizer`, `not_isLocalMaxOn_totalLen`.
- `\label{lemma1}`: `lemma1`, `root_mem_openSegment_children`.
- `\label{def3dimStatPoint}`: `IsProperlyForked`.
- `\label{notLambdas}`: `lambda0`, `edgeLenPlus`, `edgeLenMinus`, `hasFDerivAt_lambda0`.
- `\label{lemma2}`: `lemma2`.
- `\label{lemma3}` (`\tau_h(w_i)` construction and anti-parallel exclusion): `tauHDir`, `tauH`,
  `tauH_mem_admissibleTangents`, `tauH_mem_tangentSpace`, `fderiv_vertexHeight_tauH_eq_zero`,
  `fderiv_totalLen_tauH`, `lemma3`.
- `\label{lemma4}` and section summary: `lemma4`, `finrank_span_uLeft_uRight_uUp_le_two`,
  `pairwise_not_collinear_of_isProperlyForked`.
-/

public section

namespace Papers.arxiv_2408_11385

open Finset Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Stationary Points, First-Order Necessity, and Absence of Local Maxima -/

section StationaryBasics

variable {t : BinaryTree Unit} {n : ℕ}

/-- A regular configuration `β` is a stationary point of `totalLen leaves` on `feasibleSet leaves`
if `∇_τ λ(β) = 0` for every `τ ∈ tangentSpace leaves β`. -/
def IsStationaryPoint (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) : Prop :=
  IsRegular leaves β ∧ ∀ τ ∈ tangentSpace leaves β, fderiv ℝ (totalLen leaves) β τ = 0

/-- Definitional unfolding of `IsStationaryPoint`. -/
theorem isStationaryPoint_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) :
    IsStationaryPoint leaves β =
      (IsRegular leaves β ∧ ∀ τ ∈ tangentSpace leaves β, fderiv ℝ (totalLen leaves) β τ = 0) := by
  rfl

/-- Characterization of `IsStationaryPoint`. -/
@[simp, grind =] theorem isStationaryPoint_iff
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (β : ConfigSpace t n) :
    IsStationaryPoint leaves β ↔
      IsRegular leaves β ∧ ∀ τ ∈ tangentSpace leaves β, fderiv ℝ (totalLen leaves) β τ = 0 := by
  rfl

/-- First-order necessary optimality condition: any regular local minimizer of `totalLen leaves` on
`feasibleSet leaves` is a stationary point. -/
theorem isStationaryPoint_of_isLocalMinOn
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hreg : IsRegular leaves β) (hmin : IsLocalMinOn (totalLen leaves) (feasibleSet leaves) β) :
    IsStationaryPoint leaves β := by
  refine ⟨hreg, fun τ hτ ↦ ?_⟩
  have hpos := ((isRegular_iff leaves β).1 hreg).2.1
  obtain ⟨γ, ⟨ε, hε, hγ_feas⟩, hγ0, hγ_deriv⟩ := exists_curve_of_mem_tangentSpace hreg hτ
  have hcomp : HasDerivAt (totalLen leaves ∘ γ) (fderiv ℝ (totalLen leaves) β τ) 0 := by
    have hf : HasFDerivAt (totalLen leaves) (fderiv ℝ (totalLen leaves) β) (γ 0) := by
      rw [hγ0]; exact (hasFDerivAt_totalLen hpos).differentiableAt.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hγ_deriv
  have hloc : IsLocalMin (totalLen leaves ∘ γ) 0 := by
    rcases Filter.eventually_iff_exists_mem.1 hmin with ⟨S, hS, hS_le⟩
    rcases mem_nhdsWithin.1 hS with ⟨U, hUo, hβU, hUS⟩
    have hpre : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hγ_deriv.continuousAt.preimage_mem_nhds (hUo.mem_nhds (hγ0 ▸ hβU))
    have hIoo : Set.Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
    filter_upwards [hpre, hIoo] with s hsU hsI
    change totalLen leaves (γ 0) ≤ totalLen leaves (γ s)
    rw [hγ0]
    exact hS_le (γ s) (hUS ⟨hsU, hγ_feas s hsI⟩)
  rw [← hcomp.deriv]
  exact hloc.deriv_eq_zero

/-- Any regular global length minimizer is a stationary point. -/
theorem isStationaryPoint_of_isLengthMinimizer
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hreg : IsRegular leaves β) (hmin : IsLengthMinimizer leaves β) :
    IsStationaryPoint leaves β := by
  refine isStationaryPoint_of_isLocalMinOn hreg ?_
  rw [IsLocalMinOn, nhdsWithin]
  exact Filter.eventually_inf_principal.2 (Filter.Eventually.of_forall hmin.2)

private lemma exists_unit_orth_of_two_le {n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 ∧ ⟪v, w⟫ = 0 := by
  have hfin_E : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hle_span : Module.finrank ℝ (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n)))) ≤ 1 :=
    finrank_span_le_card ({v} : Set (EuclideanSpace ℝ (Fin n)))
  have hsum := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n))))
  have hpos_orth : 0 < Module.finrank ℝ
      (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n))))ᗮ := by omega
  obtain ⟨w₀, hw₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos_orth
  have hw₀_val_ne : (w₀ : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h ↦ hw₀_ne (Subtype.ext h)
  refine ⟨unitDir (w₀ : EuclideanSpace ℝ (Fin n)) 0, norm_unitDir hw₀_val_ne, ?_⟩
  have horth := (Submodule.mem_orthogonal_singleton_iff_inner_right).1 w₀.2
  rw [unitDir_def, sub_zero, real_inner_smul_right, horth, mul_zero]

private lemma root_collinear_children {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n}
    (hpos : ∀ e : TreeEdge (.node () l r), 0 < edgeLen leaves β e)
    (hopp : uLeft leaves β .root = -uRight leaves β .root) :
    let p := fullPos leaves β (leftChild .root)
    let q := fullPos leaves β (rightChild .root)
    let dL := edgeLen leaves β (.root, false)
    let dR := edgeLen leaves β (.root, true)
    β .root - p = dL • uLeft leaves β .root ∧
      β .root - q = dR • (-uLeft leaves β .root) ∧
      p - q = (dL + dR) • (-uLeft leaves β .root) ∧
      dist p q = dL + dR ∧
      unitDir p q = -uLeft leaves β .root := by
  have hdL : 0 < edgeLen leaves β (.root, false) := hpos (.root, false)
  have hdR : 0 < edgeLen leaves β (.root, true) := hpos (.root, true)
  have hsum_pos : 0 < edgeLen leaves β (.root, false) + edgeLen leaves β (.root, true) :=
    add_pos hdL hdR
  have huL : β .root - fullPos leaves β (leftChild .root) =
      edgeLen leaves β (.root, false) • uLeft leaves β .root := by
    rw [uLeft_def, unitDir_def, smul_smul, ← dist_eq_norm, ← edgeLen_left,
      mul_inv_cancel₀ hdL.ne', one_smul]
  have huR : β .root - fullPos leaves β (rightChild .root) =
      edgeLen leaves β (.root, true) • (-uLeft leaves β .root) := by
    have hneg : uRight leaves β .root = -uLeft leaves β .root := by rw [hopp, neg_neg]
    rw [← hneg, uRight_def, unitDir_def, smul_smul, ← dist_eq_norm, ← edgeLen_right,
      mul_inv_cancel₀ hdR.ne', one_smul]
  have hpq : fullPos leaves β (leftChild .root) - fullPos leaves β (rightChild .root) =
      (edgeLen leaves β (.root, false) + edgeLen leaves β (.root, true)) •
        (-uLeft leaves β .root) := by
    calc fullPos leaves β (leftChild .root) - fullPos leaves β (rightChild .root)
        = (β .root - fullPos leaves β (rightChild .root)) -
            (β .root - fullPos leaves β (leftChild .root)) := by abel
      _ = _ := by rw [huL, huR]; module
  have hnorm : ‖fullPos leaves β (leftChild .root) - fullPos leaves β (rightChild .root)‖ =
      edgeLen leaves β (.root, false) + edgeLen leaves β (.root, true) := by
    rw [hpq, norm_smul, Real.norm_eq_abs, norm_neg, norm_uLeft hdL, mul_one, abs_of_pos hsum_pos]
  have hunit : unitDir (fullPos leaves β (leftChild .root))
      (fullPos leaves β (rightChild .root)) = -uLeft leaves β .root := by
    rw [unitDir_def, hnorm, hpq, smul_smul, inv_mul_cancel₀ hsum_pos.ne', one_smul]
  exact ⟨huL, huR, hpq, by rwa [dist_eq_norm], hunit⟩

private lemma root_sum_update_tangent {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n}
    (hpos : ∀ e : TreeEdge (.node () l r), 0 < edgeLen leaves β e) :
    let w := uLeft leaves β .root + uRight leaves β .root
    let τ : ConfigSpace (.node () l r) n := Function.update 0 .root w
    τ ∈ tangentSpace leaves β ∧ fderiv ℝ (totalLen leaves) β τ = ‖w‖ ^ 2 := by
  let w := uLeft leaves β .root + uRight leaves β .root
  let τ : ConfigSpace (.node () l r) n := Function.update 0 .root w
  refine ⟨?_, ?_⟩
  · rw [mem_tangentSpace_iff_components hpos]
    intro k
    by_cases hk : k = .root
    · subst hk
      rw [fderiv_constraintComponent_update_same hpos .root w]
      dsimp [w]
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, norm_uLeft (hpos (.root, false)),
        norm_uRight (hpos (.root, true)), real_inner_comm (uRight leaves β .root)]
      ring
    · exact fderiv_constraintComponent_update_of_innerDepth_le hpos (by simp) hk w
  · rw [fderiv_totalLen_apply hpos τ, Finset.sum_eq_single .root]
    · simp only [τ, Function.update_self, uUp_root, add_zero]
      exact real_inner_self_eq_norm_sq w
    · intro k _ hk; simp [τ, hk]
    · intro hmem; exact absurd (Finset.mem_univ (.root : InnerVertex (.node () l r))) hmem

private lemma hyperbola_rad_sq_id {a b c rad s : ℝ} (hb : b ≠ 0)
    (hb_sq : b ^ 2 = c ^ 2 - a ^ 2) (hrad_sq : rad ^ 2 = b ^ 2 + s ^ 2) :
    (-((a / b) * rad + c)) ^ 2 + s ^ 2 = ((c / b) * rad + a) ^ 2 ∧
      (-((a / b) * rad - c)) ^ 2 + s ^ 2 = ((c / b) * rad - a) ^ 2 := by
  constructor <;> { field_simp [hb]; nlinarith [hb_sq, hrad_sq] }

/-- On any non-nil full binary tree in ambient dimension `n ≥ 2`, `totalLen leaves` has no local
maximum on `feasibleSet leaves` at any regular configuration `β`. -/
theorem not_isLocalMaxOn_totalLen {l r : BinaryTree Unit} {n : ℕ} (hn : 2 ≤ n)
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hreg : IsRegular leaves β) :
    ¬ IsLocalMaxOn (totalLen leaves) (feasibleSet leaves) β := by
  intro hmax
  obtain ⟨hfeas, hpos, _⟩ := (isRegular_iff leaves β).1 hreg
  by_cases hopp : uLeft leaves β .root = -uRight leaves β .root
  · obtain ⟨huL, _, _, hdist_sum, hunit_pq⟩ := root_collinear_children hpos hopp
    let p := fullPos leaves β (leftChild .root)
    let q := fullPos leaves β (rightChild .root)
    have hstrict := isRegular_strict_ineq hreg .root
    have hpq_pos : 0 < dist p q := lt_of_le_of_lt (abs_nonneg _) hstrict
    have hpq_ne : p ≠ q := dist_pos.1 hpq_pos
    let c : ℝ := dist p q / 2
    have hc_pos : 0 < c := by dsimp [c]; linarith
    let a : ℝ := (subtreeHeight leaves β (rightChild .root) -
      subtreeHeight leaves β (leftChild .root)) / 2
    have ha_lt : |a| < c := by
      change |(subtreeHeight leaves β (rightChild .root) -
        subtreeHeight leaves β (leftChild .root)) / 2| < dist p q / 2
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      have hstrict' : |subtreeHeight leaves β (rightChild .root) -
          subtreeHeight leaves β (leftChild .root)| < dist p q := hstrict
      linarith
    let b : ℝ := √(c ^ 2 - a ^ 2)
    have hb_pos : 0 < b := by
      dsimp [b]; rw [Real.sqrt_pos]; nlinarith [abs_nonneg a, sq_abs a]
    have hb_sq : b ^ 2 = c ^ 2 - a ^ 2 := by
      dsimp [b]; rw [Real.sq_sqrt]; nlinarith [abs_nonneg a, sq_abs a]
    let m : EuclideanSpace ℝ (Fin n) := (2 : ℝ)⁻¹ • (p + q)
    let e : EuclideanSpace ℝ (Fin n) := unitDir p q
    have he_norm : ‖e‖ = 1 := norm_unitDir hpq_ne
    have hpe : p - m = c • e := by
      have hpq_norm : ‖p - q‖ = 2 * c := by dsimp [c]; rw [dist_eq_norm]; ring
      dsimp [m, e]; rw [unitDir_def]
      have h1 : p - (2 : ℝ)⁻¹ • (p + q) = (2 : ℝ)⁻¹ • (p - q) := by module
      rw [h1, smul_smul, hpq_norm]; congr 1; field_simp [hc_pos.ne']
    have hqe : q - m = -(c • e) := by
      have hsum : (p - m) + (q - m) = 0 := by dsimp [m]; module
      rw [eq_neg_of_add_eq_zero_right hsum, hpe]
    have hroot_diff : edgeLen leaves β (.root, false) - edgeLen leaves β (.root, true) = 2 * a := by
      have hh := (mem_feasibleSet_iff_hyperboloid leaves β).1 hfeas .root
      change edgeLen leaves β (.root, false) - edgeLen leaves β (.root, true) =
        2 * ((subtreeHeight leaves β (rightChild .root) -
          subtreeHeight leaves β (leftChild .root)) / 2)
      linarith
    have hroot_sum : edgeLen leaves β (.root, false) + edgeLen leaves β (.root, true) = 2 * c := by
      have hd : dist p q = 2 * c := by dsimp [c]; ring
      linarith [hdist_sum]
    have hroot_eq : β .root = m - a • e := by
      have hL_val : edgeLen leaves β (.root, false) = c + a := by linarith
      have hm_p : p = m + c • e := by rw [← hpe]; abel
      have he_u : e = -uLeft leaves β .root := hunit_pq
      have huL' : β .root - p = (c + a) • (-e) := by rw [huL, hL_val, he_u, neg_neg]
      calc β .root = p + (β .root - p) := by abel
        _ = (m + c • e) + (c + a) • (-e) := by rw [huL', hm_p]
        _ = m - a • e := by module
    obtain ⟨w, hw_norm, hew⟩ := exists_unit_orth_of_two_le hn e
    let rPt : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      m - ((a / b) * √(b ^ 2 + s ^ 2)) • e + s • w
    let γ : ℝ → ConfigSpace (.node () l r) n := fun s ↦ Function.update β .root (rPt s)
    have hγ0 : γ 0 = β := by
      ext k
      by_cases hk : k = .root
      · subst hk
        simp only [γ, Function.update_self, rPt, sq, mul_zero, add_zero, zero_smul]
        rw [← sq, Real.sqrt_sq hb_pos.le, div_mul_cancel₀ _ hb_pos.ne', hroot_eq]
      · simp [γ, hk]
    have hγ_cont : Continuous γ := by
      refine continuous_pi fun k ↦ ?_
      by_cases hk : k = .root
      · subst hk; simp only [γ, Function.update_self]
        exact (continuous_const.sub
          ((continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).sqrt)).smul
            continuous_const)).add (continuous_id.smul continuous_const)
      · simp only [γ, Function.update_of_ne hk]; exact continuous_const
    have hdists : ∀ s : ℝ,
        dist (rPt s) p = (c / b) * √(b ^ 2 + s ^ 2) + a ∧
        dist (rPt s) q = (c / b) * √(b ^ 2 + s ^ 2) - a := by
      intro s
      set rad := √(b ^ 2 + s ^ 2)
      have hrad_ge : b ≤ rad := by
        dsimp [rad]; conv_lhs => rw [← Real.sqrt_sq hb_pos.le]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
      have hcrad : c ≤ (c / b) * rad := by
        calc c = (c / b) * b := by field_simp [hb_pos.ne']
          _ ≤ (c / b) * rad := mul_le_mul_of_nonneg_left hrad_ge (by positivity)
      have hd1_pos : 0 < (c / b) * rad + a := by linarith [neg_le_abs a, ha_lt]
      have hd2_pos : 0 < (c / b) * rad - a := by linarith [le_abs_self a, ha_lt]
      have hrad_sq : rad ^ 2 = b ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
      have horth_sw : ∀ u : ℝ, ‖u • e + s • w‖ ^ 2 = u ^ 2 + s ^ 2 := by
        intro u
        rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hew, mul_zero, mul_zero,
          mul_zero, add_zero, norm_smul, norm_smul, he_norm, hw_norm, Real.norm_eq_abs,
          Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
      have hv1 : rPt s - p = (-((a / b) * rad + c)) • e + s • w := by
        have hp' : p = m + c • e := by rw [← hpe]; abel
        dsimp [rPt]; rw [hp']; module
      have hv2 : rPt s - q = (-((a / b) * rad - c)) • e + s • w := by
        have hq' : q = m - c • e := by rw [← sub_add_cancel q m, hqe]; abel
        dsimp [rPt]; rw [hq']; module
      obtain ⟨hid1, hid2⟩ := hyperbola_rad_sq_id hb_pos.ne' hb_sq hrad_sq
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hd1_pos.le, hv1, horth_sw]; exact hid1
      · rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hd2_pos.le, hv2, horth_sw]; exact hid2
    have hL_eq : ∀ s : ℝ, (fun x ↦ γ s (.left x)) = fun x ↦ β (.left x) :=
      fun _ ↦ funext fun _ ↦ Function.update_of_ne (by intro h; cases h) _ _
    have hR_eq : ∀ s : ℝ, (fun x ↦ γ s (.right x)) = fun x ↦ β (.right x) :=
      fun _ ↦ funext fun _ ↦ Function.update_of_ne (by intro h; cases h) _ _
    have hfpL : ∀ s : ℝ, fullPos leaves (γ s) (leftChild .root) = p := fun s ↦ by
      change fullPos leaves (γ s) (leftChild .root) = fullPos leaves β (leftChild .root)
      rw [leftChild_root, ← fullPos_left_map, ← fullPos_left_map, hL_eq s]
    have hfpR : ∀ s : ℝ, fullPos leaves (γ s) (rightChild .root) = q := fun s ↦ by
      change fullPos leaves (γ s) (rightChild .root) = fullPos leaves β (rightChild .root)
      rw [rightChild_root, ← fullPos_right_map, ← fullPos_right_map, hR_eq s]
    have hγ_feas : ∀ s : ℝ, γ s ∈ feasibleSet leaves := by
      intro s
      obtain ⟨_, hL_f, hR_f⟩ := (mem_feasibleSet_node_iff leaves β).1 hfeas
      refine (mem_feasibleSet_node_iff leaves (γ s)).2 ⟨?_, hL_eq s ▸ hL_f, hR_eq s ▸ hR_f⟩
      have hsubL : subtreeHeight leaves (γ s) (leftChild .root) =
          subtreeHeight leaves β (leftChild .root) := by
        rw [leftChild_root, subtreeHeight_left_map, subtreeHeight_left_map, hL_eq s]
      have hsubR : subtreeHeight leaves (γ s) (rightChild .root) =
          subtreeHeight leaves β (rightChild .root) := by
        rw [rightChild_root, subtreeHeight_right_map, subtreeHeight_right_map, hR_eq s]
      obtain ⟨hd1, hd2⟩ := hdists s
      simp only [edgeLen_left, edgeLen_right, γ, Function.update_self, hfpL s, hfpR s, hsubL, hsubR,
        hd1, hd2]
      dsimp [a]; linarith
    have hγ_strict : ∀ s : ℝ, s ≠ 0 → totalLen leaves β < totalLen leaves (γ s) := by
      intro s hs
      have hnonroot : ∀ edge : TreeEdge (.node () l r), edge.1 ≠ .root →
          edgeLen leaves (γ s) edge = edgeLen leaves β edge := by
        rintro ⟨k, b_e⟩ hk
        simp only [edgeLen_def, γ, Function.update_of_ne hk]
        cases hch : child k b_e with
        | inr _ => rfl
        | inl j =>
          have hj : j ≠ .root := by
            intro hjr; subst hjr; exact child_ne_rootVertex (t := .node () l r) k b_e hch
          simp [hj]
      have hsplit_len : ∀ β' : ConfigSpace (.node () l r) n,
          totalLen leaves β' = edgeLen leaves β' (.root, false) + edgeLen leaves β' (.root, true) +
            ∑ edge ∈ Finset.univ.filter (fun e : TreeEdge (.node () l r) ↦ e.1 ≠ .root),
              edgeLen leaves β' edge := by
        intro β'
        rw [totalLen_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun e : TreeEdge (.node () l r) ↦ e.1 = .root)]
        have hroot_edges : Finset.univ.filter (fun e : TreeEdge (.node () l r) ↦ e.1 = .root) =
            {(.root, false), (.root, true)} := by
          ext ⟨k, b_e⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]; cases b_e <;> simp
        rw [hroot_edges, Finset.sum_pair (by intro h; injection h with _ hb; cases hb)]
      rw [hsplit_len β, hsplit_len (γ s), Finset.sum_congr rfl fun edge hedge ↦
        hnonroot edge (Finset.mem_filter.1 hedge).2]
      obtain ⟨hd1, hd2⟩ := hdists s
      have hs_sum : edgeLen leaves (γ s) (.root, false) + edgeLen leaves (γ s) (.root, true) =
          2 * (c / b) * √(b ^ 2 + s ^ 2) := by
        simp only [edgeLen_left, edgeLen_right, γ, Function.update_self, hfpL s, hfpR s, hd1, hd2]
        ring
      rw [hroot_sum, hs_sum]
      have hs_sq : 0 < s ^ 2 := sq_pos_of_ne_zero hs
      have hrad_gt : b < √(b ^ 2 + s ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq hb_pos.le]
        exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have hmul : 2 * (c / b) * b < 2 * (c / b) * √(b ^ 2 + s ^ 2) :=
        mul_lt_mul_of_pos_left hrad_gt (by positivity)
      have hcancel : 2 * (c / b) * b = 2 * c := by field_simp [hb_pos.ne']
      linarith
    rcases Filter.eventually_iff_exists_mem.1 hmax with ⟨S, hS, hS_ge⟩
    rcases mem_nhdsWithin.1 hS with ⟨U, hUo, hβU, hUS⟩
    have hpre : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hγ_cont.continuousAt.preimage_mem_nhds (hUo.mem_nhds (hγ0 ▸ hβU))
    rcases Metric.mem_nhds_iff.1 hpre with ⟨δ, hδ_pos, hδ_sub⟩
    have hmemU : γ (δ / 2) ∈ U := hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith)
    linarith [hS_ge (γ (δ / 2)) (hUS ⟨hmemU, hγ_feas (δ / 2)⟩),
      hγ_strict (δ / 2) (half_pos hδ_pos).ne']
  · obtain ⟨hτ_mem, hτ_fderiv⟩ := root_sum_update_tangent hpos
    let w := uLeft leaves β .root + uRight leaves β .root
    have hw_ne : w ≠ 0 := fun h0 ↦ hopp (eq_neg_of_add_eq_zero_left h0)
    let τ : ConfigSpace (.node () l r) n := Function.update 0 .root w
    obtain ⟨γ, ⟨ε, hε, hγ_feas⟩, hγ0, hγ_deriv⟩ := exists_curve_of_mem_tangentSpace hreg hτ_mem
    have hcomp : HasDerivAt (totalLen leaves ∘ γ) (fderiv ℝ (totalLen leaves) β τ) 0 := by
      have hf : HasFDerivAt (totalLen leaves) (fderiv ℝ (totalLen leaves) β) (γ 0) := by
        rw [hγ0]; exact (hasFDerivAt_totalLen hpos).differentiableAt.hasFDerivAt
      exact hf.comp_hasDerivAt 0 hγ_deriv
    have hloc : IsLocalMax (totalLen leaves ∘ γ) 0 := by
      rcases Filter.eventually_iff_exists_mem.1 hmax with ⟨S, hS, hS_ge⟩
      rcases mem_nhdsWithin.1 hS with ⟨U, hUo, hβU, hUS⟩
      have hpre : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
        hγ_deriv.continuousAt.preimage_mem_nhds (hUo.mem_nhds (hγ0 ▸ hβU))
      filter_upwards [hpre, Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with s hsU hsI
      change totalLen leaves (γ s) ≤ totalLen leaves (γ 0)
      rw [hγ0]; exact hS_ge (γ s) (hUS ⟨hsU, hγ_feas s hsI⟩)
    have hderiv0 : fderiv ℝ (totalLen leaves) β τ = 0 := hcomp.deriv ▸ hloc.deriv_eq_zero
    have hderiv_pos : 0 < fderiv ℝ (totalLen leaves) β τ := by
      change 0 < fderiv ℝ (totalLen leaves) β (Function.update 0 .root w)
      rw [hτ_fderiv]; exact pow_pos (norm_pos_iff.2 hw_ne) 2
    linarith

end StationaryBasics

/-! ### 2. Collinearity at the Root and Properly Forked Stationary Points -/

section Lemma1AndDefs

variable {t : BinaryTree Unit} {n : ℕ}

/-- At any stationary point `β` of `totalLen leaves` on `feasibleSet leaves`, the root child unit
directions satisfy `uLeft leaves β .root = -uRight leaves β .root`. -/
theorem lemma1 {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hstat : IsStationaryPoint leaves β) :
    uLeft leaves β .root = -uRight leaves β .root := by
  obtain ⟨hreg, hzero⟩ := (isStationaryPoint_iff leaves β).1 hstat
  obtain ⟨hτ_mem, hτ_fderiv⟩ := root_sum_update_tangent (((isRegular_iff leaves β).1 hreg).2.1)
  have h0 := (hzero _ hτ_mem).symm.trans hτ_fderiv
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (sq_eq_zero_iff.1 h0.symm))

/-- At any stationary point `β`, the root position `β .root` lies in the open Euclidean segment
connecting its two children, and the sum of its two child edge lengths equals the inter-child
distance. -/
theorem root_mem_openSegment_children {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hstat : IsStationaryPoint leaves β) :
    β .root ∈ openSegment ℝ (fullPos leaves β (leftChild .root))
        (fullPos leaves β (rightChild .root)) ∧
      edgeLen leaves β (.root, false) + edgeLen leaves β (.root, true) =
        dist (fullPos leaves β (leftChild .root)) (fullPos leaves β (rightChild .root)) := by
  have hpos := ((isRegular_iff leaves β).1 hstat.1).2.1
  obtain ⟨huL, huR, _, hdist_sum, _⟩ := root_collinear_children hpos (lemma1 hstat)
  let p := fullPos leaves β (leftChild .root)
  let q := fullPos leaves β (rightChild .root)
  let dL := edgeLen leaves β (.root, false)
  let dR := edgeLen leaves β (.root, true)
  have hdL : 0 < dL := hpos (.root, false)
  have hdR : 0 < dR := hpos (.root, true)
  have hsum_pos : 0 < dL + dR := add_pos hdL hdR
  have hcomb : dR • (β .root - p) + dL • (β .root - q) = 0 := by
    change dR • (β .root - fullPos leaves β (leftChild .root)) +
      dL • (β .root - fullPos leaves β (rightChild .root)) = 0
    rw [huL, huR]; dsimp [dL, dR]; module
  have hseg : (dR / (dL + dR)) • p + (dL / (dL + dR)) • q = β .root := by
    apply smul_right_injective (M := EuclideanSpace ℝ (Fin n)) hsum_pos.ne'
    dsimp only
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum_pos.ne',
      mul_div_cancel₀ _ hsum_pos.ne']
    have h1 : dR • p + dL • q - (dL + dR) • β .root =
        -(dR • (β .root - p) + dL • (β .root - q)) := by module
    exact sub_eq_zero.1 (by rw [h1, hcomb, neg_zero])
  exact ⟨⟨dR / (dL + dR), dL / (dL + dR), div_pos hdR hsum_pos, div_pos hdL hsum_pos,
    by field_simp [hsum_pos.ne']; ring, hseg⟩, hdist_sum.symm⟩

/-- A stationary point `β` is *properly forked* if at every non-root inner vertex `i`, the three
incident unit vectors `uLeft leaves β i`, `uRight leaves β i`, and `uUp β i` are pairwise
distinct. -/
def IsProperlyForked (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) : Prop :=
  IsStationaryPoint leaves β ∧
    ∀ i : InnerVertex t, parentInner i ≠ none →
      uLeft leaves β i ≠ uRight leaves β i ∧
        uLeft leaves β i ≠ uUp β i ∧
        uRight leaves β i ≠ uUp β i

/-- Definitional unfolding of `IsProperlyForked`. -/
theorem isProperlyForked_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) :
    IsProperlyForked leaves β =
      (IsStationaryPoint leaves β ∧
        ∀ i : InnerVertex t, parentInner i ≠ none →
          uLeft leaves β i ≠ uRight leaves β i ∧
            uLeft leaves β i ≠ uUp β i ∧
            uRight leaves β i ≠ uUp β i) := by rfl

/-- Characterization of `IsProperlyForked`. -/
@[simp, grind =] theorem isProperlyForked_iff
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (β : ConfigSpace t n) :
    IsProperlyForked leaves β ↔
      IsStationaryPoint leaves β ∧
        ∀ i : InnerVertex t, parentInner i ≠ none →
          uLeft leaves β i ≠ uRight leaves β i ∧
            uLeft leaves β i ≠ uUp β i ∧
            uRight leaves β i ≠ uUp β i := by rfl

/-- Euclidean distance `λ_0(β)` between the two children of `.root`. -/
noncomputable def lambda0 {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace (.node () l r) n) : ℝ :=
  dist (fullPos leaves β (leftChild .root)) (fullPos leaves β (rightChild .root))

/-- Definitional unfolding of `lambda0`. -/
theorem lambda0_def {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace (.node () l r) n) :
    lambda0 leaves β =
      dist (fullPos leaves β (leftChild .root)) (fullPos leaves β (rightChild .root)) := by rfl

/-- Length `λ_k^+(β)` of the on-path edge `(k, b)`. -/
noncomputable def edgeLenPlus (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (k : InnerVertex t) (b : Bool) : ℝ :=
  edgeLen leaves β (k, b)

/-- Definitional unfolding of `edgeLenPlus`. -/
theorem edgeLenPlus_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (k : InnerVertex t) (b : Bool) :
    edgeLenPlus leaves β k b = edgeLen leaves β (k, b) := by rfl

/-- Application lemma for `edgeLenPlus`. -/
@[simp] theorem edgeLenPlus_apply (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (k : InnerVertex t) (b : Bool) :
    edgeLenPlus leaves β k b = edgeLen leaves β (k, b) := by rfl

/-- Length `λ_k^-(β)` of the off-path edge `(k, !b)`. -/
noncomputable def edgeLenMinus (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (k : InnerVertex t) (b : Bool) : ℝ :=
  edgeLen leaves β (k, !b)

/-- Definitional unfolding of `edgeLenMinus`. -/
theorem edgeLenMinus_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (k : InnerVertex t) (b : Bool) :
    edgeLenMinus leaves β k b = edgeLen leaves β (k, !b) := by rfl

/-- Application lemma for `edgeLenMinus`. -/
@[simp] theorem edgeLenMinus_apply (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (k : InnerVertex t) (b : Bool) :
    edgeLenMinus leaves β k b = edgeLen leaves β (k, !b) := by rfl

/-- Fréchet derivative of `lambda0 leaves` whenever `0 < lambda0 leaves β`. -/
theorem hasFDerivAt_lambda0 {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hpos : 0 < lambda0 leaves β) :
    HasFDerivAt (lambda0 leaves)
      ((innerSL ℝ (unitDir (fullPos leaves β (leftChild .root))
          (fullPos leaves β (rightChild .root)))).comp
        (dFullPos .root true - dFullPos .root false)) β := by
  let diff : ConfigSpace (.node () l r) n → EuclideanSpace ℝ (Fin n) :=
    fun β' ↦ fullPos leaves β' (leftChild .root) - fullPos leaves β' (rightChild .root)
  have hedge : ∀ b : Bool,
      HasFDerivAt (fun β' ↦ β' .root - fullPos leaves β' (child .root b))
        (dFullPos .root b) β := by
    intro b
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (ι := InnerVertex (.node () l r))
      (φ := fun _ ↦ EuclideanSpace ℝ (Fin n)) .root).hasFDerivAt (x := β)
    cases hch : child (t := .node () l r) .root b with
    | inl j =>
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (ι := InnerVertex (.node () l r))
        (φ := fun _ ↦ EuclideanSpace ℝ (Fin n)) j).hasFDerivAt (x := β)
      simp only [fullPos_inl]
      exact (h1.sub h2).congr_fderiv (by ext τ; simp [dFullPos_apply, hch])
    | inr lv =>
      have h2 : HasFDerivAt (𝕜 := ℝ) (fun _ : ConfigSpace (.node () l r) n ↦ leaves lv) 0 β :=
        hasFDerivAt_const (leaves lv) β
      simp only [fullPos_inr]
      exact (h1.sub h2).congr_fderiv (by ext τ; simp [dFullPos_apply, hch])
  have hdiff_lin : HasFDerivAt diff (dFullPos .root true - dFullPos .root false) β := by
    have heq_diff : diff = fun β' ↦
        (β' .root - fullPos leaves β' (child .root true)) -
          (β' .root - fullPos leaves β' (child .root false)) := by
      funext β'; simp only [diff, child_true, child_false]; abel
    rw [heq_diff]; exact (hedge true).sub (hedge false)
  have hsq : HasFDerivAt (fun β' ↦ ‖diff β'‖ ^ 2)
      ((2 • innerSL ℝ (diff β)).comp (dFullPos .root true - dFullPos .root false)) β :=
    (hasStrictFDerivAt_norm_sq (diff β)).hasFDerivAt.comp β hdiff_lin
  have hnorm_eq : ‖diff β‖ = lambda0 leaves β := by rw [lambda0_def, dist_eq_norm]
  have hne : ‖diff β‖ ^ 2 ≠ 0 := by rw [hnorm_eq]; exact pow_ne_zero 2 hpos.ne'
  have hsqrt := hsq.sqrt hne
  have heq_fn : (fun β' ↦ √(‖diff β'‖ ^ 2)) = lambda0 leaves := by
    funext β'; rw [Real.sqrt_sq (norm_nonneg _), lambda0_def, dist_eq_norm]
  rw [heq_fn] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext τ
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    nsmul_eq_mul, innerSL_apply_apply]
  have hr : √(‖diff β‖ ^ 2) = ‖diff β‖ := Real.sqrt_sq (norm_nonneg _)
  have hnorm_ne : ‖diff β‖ ≠ 0 := by linarith
  rw [hr, unitDir_def, real_inner_smul_left]
  dsimp only [diff]; field_simp [hnorm_ne]; ring

end Lemma1AndDefs

/-! ### 3. Coplanarity and Anti-Parallel Exclusions at Properly Forked Stationary Points -/

section ProperForkedAndCoplanarity

variable {t : BinaryTree Unit} {n : ℕ}

private lemma update_mem_tangentSpace_of_inner_eq
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    {i : InnerVertex t} (hi : parentInner i ≠ none) {w : EuclideanSpace ℝ (Fin n)}
    (hw_tan : ⟪uLeft leaves β i - uRight leaves β i, w⟫ = 0)
    (hw_up : ⟪uLeft leaves β i + uUp β i, w⟫ = 0) :
    Function.update (0 : ConfigSpace t n) i w ∈ tangentSpace leaves β := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨b, _, hch⟩ := (parentEdge_eq_parentInner i).2 p hp
  rw [mem_tangentSpace_iff_components hpos]
  intro k
  by_cases hki : k = i
  · subst hki; rw [fderiv_constraintComponent_update_same hpos k w, hw_tan]
  · rw [fderiv_constraintComponent_update_parentInner hpos hch k w,
      phiCoef_ne_true hki, zero_mul, add_zero, phiCoef_child_false hch k]
    simp only [hki, ↓reduceIte, add_zero]
    rw [← mul_add, ← inner_add_left, hw_up, mul_zero]

/-- At any properly forked stationary point `β`, for every non-root inner vertex `i`, neither
`uLeft leaves β i` nor `uRight leaves β i` equals `-uUp β i`. -/
theorem lemma2 {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpf : IsProperlyForked leaves β) {i : InnerVertex t} (hi : parentInner i ≠ none) :
    uLeft leaves β i ≠ -uUp β i ∧ uRight leaves β i ≠ -uUp β i := by
  obtain ⟨hstat, hfork⟩ := (isProperlyForked_iff leaves β).1 hpf
  obtain ⟨hreg, hzero⟩ := (isStationaryPoint_iff leaves β).1 hstat
  have hpos := ((isRegular_iff leaves β).1 hreg).2.1
  obtain ⟨_, hLU, hRU⟩ := hfork i hi
  let w := uLeft leaves β i + uRight leaves β i
  have hw_tan : ⟪uLeft leaves β i - uRight leaves β i, w⟫ = 0 := by
    dsimp [w]
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_uLeft (hpos (i, false)), norm_uRight (hpos (i, true)),
      real_inner_comm (uRight leaves β i)]
    ring
  have hw_eq : ⟪uLeft leaves β i, w⟫ = ⟪uRight leaves β i, w⟫ :=
    sub_eq_zero.1 (by rwa [← inner_sub_left])
  have hw_R : ∀ h_opp : uLeft leaves β i ≠ -uRight leaves β i, ⟪uRight leaves β i, w⟫ ≠ 0 := by
    intro h_opp h0
    have hww : ⟪w, w⟫ = 0 := by dsimp [w]; rw [inner_add_left, hw_eq, h0, add_zero]
    exact h_opp (eq_neg_of_add_eq_zero_left (inner_self_eq_zero.1 hww))
  constructor
  · intro heqL
    have h_opp : uLeft leaves β i ≠ -uRight leaves β i := by
      intro hneg; apply hRU; rw [heqL, neg_inj] at hneg; exact hneg.symm
    have hw_up : ⟪uLeft leaves β i + uUp β i, w⟫ = 0 := by
      have : uLeft leaves β i + uUp β i = 0 := by rw [heqL, neg_add_cancel]
      rw [this, inner_zero_left]
    have h0 := hzero _ (update_mem_tangentSpace_of_inner_eq hpos hi hw_tan hw_up)
    rw [fderiv_totalLen_apply hpos, Finset.sum_eq_single i] at h0
    · simp only [Function.update_self] at h0
      have hsum : uLeft leaves β i + uRight leaves β i + uUp β i = uRight leaves β i := by
        rw [heqL]; abel
      rw [hsum] at h0; exact hw_R h_opp h0
    · intro k _ hki; simp [hki]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · intro heqR
    have h_opp : uLeft leaves β i ≠ -uRight leaves β i := by
      intro hneg; apply hLU; rw [heqR] at hneg; simpa using hneg
    have hw_up : ⟪uLeft leaves β i + uUp β i, w⟫ = 0 := by
      rw [inner_add_left, hw_eq, ← inner_add_left]
      have : uRight leaves β i + uUp β i = 0 := by rw [heqR, neg_add_cancel]
      rw [this, inner_zero_left]
    have h0 := hzero _ (update_mem_tangentSpace_of_inner_eq hpos hi hw_tan hw_up)
    rw [fderiv_totalLen_apply hpos, Finset.sum_eq_single i] at h0
    · simp only [Function.update_self] at h0
      have hsum : uLeft leaves β i + uRight leaves β i + uUp β i = uLeft leaves β i := by
        rw [heqR]; abel
      rw [hsum, hw_eq] at h0; exact hw_R h_opp h0
    · intro k _ hki; simp [hki]
    · intro hm; exact absurd (Finset.mem_univ i) hm

/-- At any stationary point `β` of `totalLen leaves` on `feasibleSet leaves`, for every non-root
inner vertex `i`, the triple `(uLeft leaves β i, uRight leaves β i, uUp β i)` is linearly dependent
over `ℝ`. -/
theorem lemma4 {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hstat : IsStationaryPoint leaves β) {i : InnerVertex t} (hi : parentInner i ≠ none) :
    ¬ LinearIndependent ℝ ![uLeft leaves β i, uRight leaves β i, uUp β i] := by
  intro hli
  have hpos := ((isRegular_iff leaves β).1 hstat.1).2.1
  let v : Fin 3 → EuclideanSpace ℝ (Fin n) := ![uLeft leaves β i, uRight leaves β i, uUp β i]
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range v)
  have hfinV : Module.finrank ℝ V = 3 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  let T : V →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun w ↦ (⟪uLeft leaves β i - uRight leaves β i, (w : EuclideanSpace ℝ (Fin n))⟫,
        ⟪uLeft leaves β i + uUp β i, (w : EuclideanSpace ℝ (Fin n))⟫)
      map_add' := fun x y ↦ by simp [inner_add_right]
      map_smul' := fun r x ↦ by simp [real_inner_smul_right] }
  have hnot_inj : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hfin2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    omega
  obtain ⟨w_sub, hw_ker, hw_ne⟩ : ∃ w_sub : V, T w_sub = 0 ∧ w_sub ≠ 0 := by
    by_contra! hall
    exact hnot_inj ((injective_iff_map_eq_zero T).2 hall)
  let w : EuclideanSpace ℝ (Fin n) := w_sub.1
  have hw_ne0 : w ≠ 0 := fun h ↦ hw_ne (Subtype.ext h)
  have hw_tan : ⟪uLeft leaves β i - uRight leaves β i, w⟫ = 0 := (Prod.mk.inj hw_ker).1
  have hw_up : ⟪uLeft leaves β i + uUp β i, w⟫ = 0 := (Prod.mk.inj hw_ker).2
  have h0 := hstat.2 _ (update_mem_tangentSpace_of_inner_eq hpos hi hw_tan hw_up)
  rw [fderiv_totalLen_apply hpos, Finset.sum_eq_single i] at h0
  · simp only [Function.update_self] at h0
    have hwR : ⟪uRight leaves β i, w⟫ = ⟪uLeft leaves β i, w⟫ :=
      (sub_eq_zero.1 (by rwa [← inner_sub_left])).symm
    have hwU : ⟪uUp β i, w⟫ = -⟪uLeft leaves β i, w⟫ :=
      eq_neg_of_add_eq_zero_right (by rwa [← inner_add_left])
    rw [inner_add_left, inner_add_left, hwR, hwU] at h0
    have hwL0 : ⟪uLeft leaves β i, w⟫ = 0 := by linarith
    have hwR0 : ⟪uRight leaves β i, w⟫ = 0 := by rw [hwR, hwL0]
    have hwU0 : ⟪uUp β i, w⟫ = 0 := by rw [hwU, hwL0, neg_zero]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 w_sub.2
    have hc' : ∑ m, c m • v m = w := hc
    have hv0 : v 0 = uLeft leaves β i := rfl
    have hv1 : v 1 = uRight leaves β i := rfl
    have hv2 : v 2 = uUp β i := rfl
    have hww : ⟪∑ m, c m • v m, w⟫ = 0 := by
      rw [Fin.sum_univ_three, hv0, hv1, hv2]
      simp only [inner_add_left, real_inner_smul_left, hwL0, hwR0, hwU0, mul_zero, add_zero]
    rw [hc'] at hww
    exact hw_ne0 (inner_self_eq_zero.1 hww)
  · intro k _ hki; simp [hki]
  · intro hm; exact absurd (Finset.mem_univ i) hm

/-- Coplanarity of incident edges: at any stationary point `β`, for every non-root inner vertex `i`,
the subspace spanned by `uLeft leaves β i`, `uRight leaves β i`, and `uUp β i` has dimension at
most `2`. -/
theorem finrank_span_uLeft_uRight_uUp_le_two
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hstat : IsStationaryPoint leaves β) {i : InnerVertex t} (hi : parentInner i ≠ none) :
    Module.finrank ℝ
      (Submodule.span ℝ {uLeft leaves β i, uRight leaves β i, uUp β i}) ≤ 2 := by
  classical
  let v : Fin 3 → EuclideanSpace ℝ (Fin n) := ![uLeft leaves β i, uRight leaves β i, uUp β i]
  obtain ⟨g, hg_sum, j, hgj⟩ := Fintype.not_linearIndependent_iff.1 (lemma4 hstat hi)
  let S : Finset (EuclideanSpace ℝ (Fin n)) := (Finset.univ.erase j).image v
  have hv_mem : ∀ m : Fin 3, v m ∈ Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin n))) := by
    intro m
    by_cases hmj : m = j
    · subst hmj
      have herase := Finset.add_sum_erase Finset.univ (fun k ↦ g k • v k) (Finset.mem_univ m)
      rw [hg_sum] at herase
      have hvm : v m = (-(g m)⁻¹) • ∑ k ∈ Finset.univ.erase m, g k • v k := by
        apply smul_right_injective (M := EuclideanSpace ℝ (Fin n)) hgj
        dsimp only
        rw [smul_smul, mul_neg, mul_inv_cancel₀ hgj, neg_one_smul]
        exact eq_neg_of_add_eq_zero_left herase
      rw [hvm]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk ↦ ?_)
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem v hk)))
    · exact Submodule.subset_span (Finset.mem_coe.2
        (Finset.mem_image_of_mem v (Finset.mem_erase.2 ⟨hmj, Finset.mem_univ m⟩)))
  have hsub : Submodule.span ℝ {uLeft leaves β i, uRight leaves β i, uUp β i} ≤
      Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl)
    · exact hv_mem 0
    · exact hv_mem 1
    · exact hv_mem 2
  have hcard : S.card ≤ 2 := Finset.card_image_le.trans (by simp)
  exact (Submodule.finrank_mono hsub).trans ((finrank_span_finset_le_card S).trans hcard)

private lemma linearIndependent_pair_of_norm_eq_one {u w : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hne : u ≠ w) (hnopp : u ≠ -w) :
    LinearIndependent ℝ ![u, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg0 : g 0 = 0 := by
    by_contra hg0_ne
    have hu_eq : u = (-(g 1 / g 0)) • w := by
      apply smul_right_injective (M := EuclideanSpace ℝ (Fin n)) hg0_ne
      dsimp only
      rw [smul_smul, mul_neg, mul_div_cancel₀ _ hg0_ne, neg_smul]
      exact eq_neg_of_add_eq_zero_left hg
    have hnorm := (congrArg norm hu_eq).symm
    rw [hu, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_eq (zero_le_one' ℝ)] at hnorm
    rcases hnorm with h1 | h1
    · exact hne (by rw [hu_eq, h1, one_smul])
    · exact hnopp (by rw [hu_eq, h1, neg_one_smul])
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at hg
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
    exact (smul_eq_zero.1 hg).resolve_right hw_ne
  intro k; fin_cases k
  · exact hg0
  · exact hg1

/-- Height-preserving, root-collinear direction field `tauHDir` along the root path of `i`. -/
noncomputable def tauHDir {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace (.node () l r) n) (i k : InnerVertex (.node () l r)) :
    EuclideanSpace ℝ (Fin n) :=
  hpDir leaves β i k

/-- Definitional unfolding of `tauHDir`. -/
theorem tauHDir_def {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace (.node () l r) n) (i k : InnerVertex (.node () l r)) :
    tauHDir leaves β i k = hpDir leaves β i k := by rfl

/-- Height-preserving, root-collinear tangent vector `tauH leaves β i w₀` constructed from `w₀` at
inner vertex `i`. -/
noncomputable def tauH {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace (.node () l r) n) (i : InnerVertex (.node () l r))
    (w₀ : EuclideanSpace ℝ (Fin n)) : ConfigSpace (.node () l r) n :=
  rootPathTangent leaves β i w₀ (tauHDir leaves β i)

/-- Definitional unfolding of `tauH`. -/
theorem tauH_def {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace (.node () l r) n) (i : InnerVertex (.node () l r))
    (w₀ : EuclideanSpace ℝ (Fin n)) :
    tauH leaves β i w₀ = rootPathTangent leaves β i w₀ (tauHDir leaves β i) := by rfl

/-- At `i`, `tauH` evaluates to `w₀`. -/
@[simp] theorem tauH_self {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace (.node () l r) n) (i : InnerVertex (.node () l r))
    (w₀ : EuclideanSpace ℝ (Fin n)) :
    tauH leaves β i w₀ i = w₀ := by
  rw [tauH_def, rootPathTangent_self]

/-- Membership of `tauH leaves β i w₀` in `admissibleTangents leaves β i w₀` when
`⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0`. -/
theorem tauH_mem_admissibleTangents {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hreg : IsRegular leaves β)
    {i : InnerVertex (.node () l r)} {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : ⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0) :
    tauH leaves β i w₀ ∈ admissibleTangents leaves β i w₀ := by
  have heq : tauHDir leaves β i = hpDir leaves β i := funext fun k ↦ tauHDir_def leaves β i k
  rw [tauH_def, heq]; exact (lemHP hreg hw₀).1

/-- Membership of `tauH leaves β i w₀` in `tangentSpace leaves β` when
`⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0`. -/
theorem tauH_mem_tangentSpace {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hreg : IsRegular leaves β)
    {i : InnerVertex (.node () l r)} {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : ⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0) :
    tauH leaves β i w₀ ∈ tangentSpace leaves β := by
  have heq : tauHDir leaves β i = hpDir leaves β i := funext fun k ↦ tauHDir_def leaves β i k
  rw [tauH_def, heq]; exact (lemHP hreg hw₀).2.1

/-- Along `tauH leaves β i w₀`, vertex height is preserved to first order at every strict ancestor
`k` of `i` satisfying `uPlus leaves β k b ≠ -uMinus leaves β k b`. -/
theorem fderiv_vertexHeight_tauH_eq_zero {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hreg : IsRegular leaves β)
    {i k c : InnerVertex (.node () l r)} {b : Bool} {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : ⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0)
    (hstep : rootPathStep k i = some (b, c))
    (hne_opp : uPlus leaves β k b ≠ -uMinus leaves β k b) :
    fderiv ℝ (fun β' ↦ vertexHeight leaves β' (Sum.inl k)) β (tauH leaves β i w₀) = 0 := by
  have heq : tauHDir leaves β i = hpDir leaves β i := funext fun m ↦ tauHDir_def leaves β i m
  rw [tauH_def, heq]; exact (lemHP hreg hw₀).2.2.2 k b c hstep hne_opp

private lemma rootPathStep_root_isSome_of_ne_root {l r : BinaryTree Unit}
    {i : InnerVertex (.node () l r)} (hi : i ≠ .root) :
    ∃ b c, rootPathStep .root i = some (b, c) := by
  have hwalk : ∀ d (c : InnerVertex (.node () l r)),
      innerDepth c = d → c ≠ .root → (c = i ∨ (rootPathStep c i).isSome) →
      ∃ b_r c_r, rootPathStep .root i = some (b_r, c_r) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro c hcd hc_ne hc_anc
      have hc_par : parentInner c ≠ none :=
        fun hn ↦ hc_ne (innerVertex_eq_root_of_parentInner_none hn)
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hc_par
      obtain ⟨b, _, hch⟩ := (parentEdge_eq_parentInner c).2 p hp
      have hst : rootPathStep p i = some (b, c) :=
        (rootPathStep_eq_some_iff p i b c).2 ⟨hch, hc_anc⟩
      by_cases hpr : p = .root
      · subst hpr; exact ⟨b, c, hst⟩
      · have hlt : innerDepth p < d := hcd ▸ innerDepth_lt_of_child_eq_inl p b c hch
        exact ih (innerDepth p) hlt p rfl hpr (Or.inr (by rw [hst]; rfl))
  exact hwalk (innerDepth i) i rfl hi (Or.inl rfl)

private lemma fderiv_lambda0_tauH_eq {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n}
    (hpos : ∀ e : TreeEdge (.node () l r), 0 < edgeLen leaves β e)
    (hroot : uLeft leaves β .root = -uRight leaves β .root)
    {i c_r : InnerVertex (.node () l r)} {b_r : Bool}
    (hstep_r : rootPathStep .root i = some (b_r, c_r)) (w₀ : EuclideanSpace ℝ (Fin n)) :
    0 < lambda0 leaves β ∧
      fderiv ℝ (lambda0 leaves) β (tauH leaves β i w₀) =
        ⟪uUp β c_r, tauH leaves β i w₀ c_r⟫ := by
  obtain ⟨_, _, _, hdist_sum, hunit_pq⟩ := root_collinear_children hpos hroot
  have hlam_pos : 0 < lambda0 leaves β := by
    rw [lambda0_def, hdist_sum]
    exact add_pos (hpos (.root, false)) (hpos (.root, true))
  refine ⟨hlam_pos, ?_⟩
  rw [(hasFDerivAt_lambda0 hlam_pos).fderiv]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, innerSL_apply_apply, dFullPos_apply,
    hunit_pq]
  have hch_r : child .root b_r = Sum.inl c_r := child_eq_of_rootPathStep hstep_r
  have hoff : ∀ j, child .root (!b_r) = Sum.inl j → tauH leaves β i w₀ j = 0 := by
    intro j hch_off
    rw [tauH_def]
    refine rootPathTangent_of_not_anc leaves β w₀ _ ?_ ?_
    · intro hji; subst hji
      have hst' := (rootPathStep_eq_some_iff .root j (!b_r) j).2 ⟨hch_off, Or.inl rfl⟩
      rw [hstep_r] at hst'; cases b_r <;> simp at hst'
    · cases hst : rootPathStep j i with
      | none => rfl
      | some _ =>
        exfalso
        have hst' := (rootPathStep_eq_some_iff .root i (!b_r) j).2
          ⟨hch_off, Or.inr (by rw [hst]; rfl)⟩
        rw [hstep_r] at hst'; cases b_r <;> simp at hst'
  cases b_r
  · have hu_up : uUp β c_r = -uLeft leaves β .root :=
      uUp_eq_neg_uLeft_of_leftChild (leaves := leaves) (child_false .root ▸ hch_r)
    rw [hch_r, hu_up]
    cases hch_t : child .root true with
    | inr _ => simp [sub_sub_cancel]
    | inl j => simp [hoff j hch_t, sub_sub_cancel]
  · have hu_up : uUp β c_r = -uRight leaves β .root :=
      uUp_eq_neg_uRight_of_rightChild (leaves := leaves) (child_true .root ▸ hch_r)
    rw [hch_r, hu_up, hroot, neg_neg]
    cases hch_f : child .root false with
    | inr _ => simp [inner_neg_right]
    | inl j => simp [hoff j hch_f, inner_neg_right]

private lemma tauH_orth_uMinus {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hreg : IsRegular leaves β)
    {i k c : InnerVertex (.node () l r)} {b : Bool} {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : ⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0)
    (hstep : rootPathStep k i = some (b, c))
    (hne_opp : uPlus leaves β k b ≠ -uMinus leaves β k b) :
    ⟪uMinus leaves β k b, tauH leaves β i w₀ k⟫ = 0 := by
  have hpos := ((isRegular_iff leaves β).1 hreg).2.1
  have heq : tauHDir leaves β i = hpDir leaves β i := funext fun m ↦ tauHDir_def leaves β i m
  have hdir : ∀ k' b' c', rootPathStep k' i = some (b', c') →
      ⟪uMinus leaves β k' b' - uPlus leaves β k' b', hpDir leaves β i k'⟫ ≠ 0 :=
    fun k' _ _ hst ↦ inner_uMinus_sub_uPlus_hpDir_ne_zero hreg i k' hst
  have hvh := fderiv_vertexHeight_tauH_eq_zero hreg hw₀ hstep hne_opp
  rw [tauH_def, heq] at hvh ⊢
  rwa [fderiv_vertexHeight_rootPathTangent hpos hw₀ (hpDir leaves β i) hdir hstep] at hvh

private lemma tauH_step_eq {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hreg : IsRegular leaves β)
    {i k c : InnerVertex (.node () l r)} {b : Bool} {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : ⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0)
    (hstep : rootPathStep k i = some (b, c))
    (hne_opp : uPlus leaves β k b ≠ -uMinus leaves β k b) :
    ⟪uPlus leaves β k b, tauH leaves β i w₀ k⟫ +
      ⟪uChildMinus leaves β i c + uUp β c, tauH leaves β i w₀ c⟫ = 0 := by
  have hadm : ⟪uMinus leaves β k b - uPlus leaves β k b, tauHDir leaves β i k⟫ ≠ 0 := by
    rw [tauHDir_def]; exact inner_uMinus_sub_uPlus_hpDir_ne_zero hreg i k hstep
  have hτk := rootPathTangent_of_step leaves β w₀ (tauHDir leaves β i) hstep
  have hdot : ⟪uMinus leaves β k b - uPlus leaves β k b, tauH leaves β i w₀ k⟫ =
      ⟪uChildMinus leaves β i c + uUp β c, tauH leaves β i w₀ c⟫ := by
    rw [tauH_def, hτk, real_inner_smul_right, div_mul_cancel₀ _ hadm]
  rw [inner_sub_left, tauH_orth_uMinus hreg hw₀ hstep hne_opp, zero_sub] at hdot
  linarith

private lemma innerDepth_child_eq_succ :
    ∀ {t' : BinaryTree Unit} (p' c' : InnerVertex t') (b' : Bool),
      child p' b' = Sum.inl c' → innerDepth c' = innerDepth p' + 1 := by
  intro t'
  induction t' with
  | nil => intro p'; exact nomatch p'
  | node u l' r' ihl' ihr' =>
    cases u; intro p' c' b' hch'
    cases p' with
    | root =>
      cases b'
      · cases l' with
        | nil => simp at hch'
        | node ul _ _ =>
          cases ul; simp only [child_false, leftChild_root, rootVertex_node, Sum.map_inl,
            Sum.inl.injEq] at hch'; subst hch'; simp
      · cases r' with
        | nil => simp at hch'
        | node ur _ _ =>
          cases ur; simp only [child_true, rightChild_root, rootVertex_node, Sum.map_inl,
            Sum.inl.injEq] at hch'; subst hch'; simp
    | left pl =>
      rw [child_left] at hch'
      cases hsub : child pl b' with
      | inr _ => rw [hsub] at hch'; simp at hch'
      | inl cl =>
        rw [hsub, Sum.map_inl, Sum.inl.injEq] at hch'; subst hch'; simp [ihl' pl cl b' hsub]
    | right pr =>
      rw [child_right] at hch'
      cases hsub : child pr b' with
      | inr _ => rw [hsub] at hch'; simp at hch'
      | inl cr =>
        rw [hsub, Sum.map_inl, Sum.inl.injEq] at hch'; subst hch'; simp [ihr' pr cr b' hsub]

private lemma anc_eq_of_innerDepth_eq {i k₁ k₂ : InnerVertex t}
    (h1 : k₁ = i ∨ (rootPathStep k₁ i).isSome)
    (h2 : k₂ = i ∨ (rootPathStep k₂ i).isSome)
    (hdeq : innerDepth k₁ = innerDepth k₂) : k₁ = k₂ := by
  suffices ∀ d (a₁ a₂ : InnerVertex t),
      innerDepth i - innerDepth a₁ ≤ d →
      (a₁ = i ∨ (rootPathStep a₁ i).isSome) →
      (a₂ = i ∨ (rootPathStep a₂ i).isSome) →
      innerDepth a₁ = innerDepth a₂ → a₁ = a₂ from
    this (innerDepth i) k₁ k₂ (by omega) h1 h2 hdeq
  intro d
  induction d with
  | zero =>
    intro a₁ a₂ hle ha1 ha2 hadeq
    rcases ha1 with rfl | hs1
    · rcases ha2 with rfl | hs2
      · rfl
      · rcases Option.isSome_iff_exists.1 hs2 with ⟨⟨_, _⟩, hst2⟩
        exfalso; have := innerDepth_lt_of_rootPathStep hst2; omega
    · rcases Option.isSome_iff_exists.1 hs1 with ⟨⟨_, _⟩, hst1⟩
      exfalso; have := innerDepth_lt_of_rootPathStep hst1; omega
  | succ d ih =>
    intro a₁ a₂ hle ha1 ha2 hadeq
    rcases ha1 with rfl | hs1
    · rcases ha2 with rfl | hs2
      · rfl
      · rcases Option.isSome_iff_exists.1 hs2 with ⟨⟨_, _⟩, hst2⟩
        exfalso; have := innerDepth_lt_of_rootPathStep hst2; omega
    · rcases Option.isSome_iff_exists.1 hs1 with ⟨⟨b₁, c₁⟩, hst1⟩
      have hlt1 := innerDepth_lt_of_rootPathStep hst1
      rcases ha2 with rfl | hs2
      · exfalso; omega
      · rcases Option.isSome_iff_exists.1 hs2 with ⟨⟨b₂, c₂⟩, hst2⟩
        have hch1 := child_eq_of_rootPathStep hst1
        have hch2 := child_eq_of_rootPathStep hst2
        have hd1 := innerDepth_child_eq_succ a₁ c₁ b₁ hch1
        have hd2 := innerDepth_child_eq_succ a₂ c₂ b₂ hch2
        have hc1_anc := ((rootPathStep_eq_some_iff a₁ i b₁ c₁).1 hst1).2
        have hc2_anc := ((rootPathStep_eq_some_iff a₂ i b₂ c₂).1 hst2).2
        have hc_eq : c₁ = c₂ := ih c₁ c₂ (by omega) hc1_anc hc2_anc (by omega)
        have hp1 := parentInner_child_eq_inl hch1
        rw [hc_eq, parentInner_child_eq_inl hch2] at hp1
        exact Option.some.inj hp1.symm

/-- Telescopic directional derivative formula for `totalLen leaves` along `tauH leaves β i w₀`:
when `uLeft leaves β .root = -uRight leaves β .root` and
`uPlus leaves β k b ≠ -uMinus leaves β k b` at all intermediate strict ancestors `k ≠ .root` of a
non-root vertex `i` (with root-child ancestor `c_r`), for any `w₀` satisfying
`⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0`:
- if `c_r = i` (`i` is a child of `.root`), the derivative equals
  `2 * ⟪uRight leaves β i, w₀⟫ + fderiv ℝ (lambda0 leaves) β (tauH leaves β i w₀)`;
- if `c_r ≠ i` (`i` has depth at least `2`), the derivative equals
  `⟪uRight leaves β i, w₀⟫ + fderiv ℝ (lambda0 leaves) β (tauH leaves β i w₀)`. -/
theorem fderiv_totalLen_tauH {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hreg : IsRegular leaves β)
    (hroot : uLeft leaves β .root = -uRight leaves β .root)
    {i c_r : InnerVertex (.node () l r)} {b_r : Bool}
    (hstep_r : rootPathStep .root i = some (b_r, c_r))
    (hinter : ∀ k b c, k ≠ .root → rootPathStep k i = some (b, c) →
      uPlus leaves β k b ≠ -uMinus leaves β k b)
    {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : ⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0) :
    fderiv ℝ (totalLen leaves) β (tauH leaves β i w₀) =
      (if c_r = i then 2 * ⟪uRight leaves β i, w₀⟫ else ⟪uRight leaves β i, w₀⟫) +
        fderiv ℝ (lambda0 leaves) β (tauH leaves β i w₀) := by
  have hpos := ((isRegular_iff leaves β).1 hreg).2.1
  have hw_eq : ⟪uLeft leaves β i, w₀⟫ = ⟪uRight leaves β i, w₀⟫ :=
    sub_eq_zero.1 (by rwa [← inner_sub_left])
  obtain ⟨_, hlam_deriv⟩ := fderiv_lambda0_tauH_eq hpos hroot hstep_r w₀
  rw [hlam_deriv, fderiv_totalLen_apply hpos]
  let τ := tauH leaves β i w₀
  have hroot_term : ⟪uLeft leaves β .root + uRight leaves β .root + uUp β .root, τ .root⟫ = 0 := by
    rw [hroot, neg_add_cancel, uUp_root, add_zero, inner_zero_left]
  have hchain : ∀ d (c : InnerVertex (.node () l r)),
      innerDepth i - innerDepth c ≤ d →
      (c = i ∨ (rootPathStep c i).isSome) →
      c ≠ .root →
      (∑ m ∈ Finset.univ.filter (fun m ↦ innerDepth c ≤ innerDepth m),
          ⟪uLeft leaves β m + uRight leaves β m + uUp β m, τ m⟫) =
        (if c = i then 2 * ⟪uRight leaves β i, w₀⟫ + ⟪uUp β i, w₀⟫
         else ⟪uRight leaves β i, w₀⟫ + ⟪uUp β c, τ c⟫) := by
    intro d
    induction d with
    | zero =>
      intro c hle hanc _
      rcases hanc with rfl | hsome
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single c]
        · have hτc : τ c = w₀ := tauH_self leaves β c w₀
          rw [hτc, inner_add_left, inner_add_left, hw_eq]; ring
        · intro m hm hmc
          have hdm : innerDepth c ≤ innerDepth m := (Finset.mem_filter.1 hm).2
          have hτm : τ m = 0 := by
            dsimp only [τ]; rw [tauH_def]
            refine rootPathTangent_of_not_anc leaves β w₀ _ hmc ?_
            cases hst : rootPathStep m c with
            | none => rfl
            | some _ => exfalso; have := innerDepth_lt_of_rootPathStep hst; omega
          rw [hτm, inner_zero_right]
        · intro hm; exfalso; exact hm (Finset.mem_filter.2 ⟨Finset.mem_univ c, le_rfl⟩)
      · rcases Option.isSome_iff_exists.1 hsome with ⟨⟨_, _⟩, hst⟩
        exfalso; have := innerDepth_lt_of_rootPathStep hst; omega
    | succ d ih =>
      intro c hle hanc hcr
      rcases hanc with rfl | hsome
      · exact ih c (by omega) (Or.inl rfl) hcr
      · rcases Option.isSome_iff_exists.1 hsome with ⟨⟨bc, cc⟩, hstc⟩
        have hci : c ≠ i := fun h ↦ by subst h; simp at hstc
        have hlt_cc := innerDepth_child_of_rootPathStep hstc
        have hlt_ci := innerDepth_lt_of_rootPathStep hstc
        have hcc_anc := ((rootPathStep_eq_some_iff c i bc cc).1 hstc).2
        have hcc_ne_r : cc ≠ .root := fun h0 ↦ by subst h0; simp at hlt_cc
        have hsplit_set : Finset.univ.filter (fun m ↦ innerDepth c ≤ innerDepth m) =
            insert c (Finset.univ.filter (fun m ↦ innerDepth cc ≤ innerDepth m) ∪
              Finset.univ.filter (fun m ↦ innerDepth c ≤ innerDepth m ∧
                innerDepth m < innerDepth cc ∧ m ≠ c)) := by
          ext m
          by_cases hmc : m = c
          · subst hmc; simp
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_union, hmc, false_or, ne_eq, not_false_eq_true, and_true]; omega
        have hc_not_in : c ∉ Finset.univ.filter (fun m ↦ innerDepth cc ≤ innerDepth m) ∪
            Finset.univ.filter (fun m ↦ innerDepth c ≤ innerDepth m ∧
              innerDepth m < innerDepth cc ∧ m ≠ c) := by
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            not_true_eq_false, and_false, or_false]; omega
        have hdisj : Disjoint (Finset.univ.filter (fun m ↦ innerDepth cc ≤ innerDepth m))
            (Finset.univ.filter (fun m ↦ innerDepth c ≤ innerDepth m ∧
              innerDepth m < innerDepth cc ∧ m ≠ c)) := by
          rw [Finset.disjoint_left]
          intro m hm1 hm2
          have h1 := (Finset.mem_filter.1 hm1).2
          have h2 := (Finset.mem_filter.1 hm2).2
          omega
        rw [hsplit_set, Finset.sum_insert hc_not_in, Finset.sum_union hdisj]
        have hmid_zero : (∑ m ∈ Finset.univ.filter (fun m ↦ innerDepth c ≤ innerDepth m ∧
            innerDepth m < innerDepth cc ∧ m ≠ c),
            ⟪uLeft leaves β m + uRight leaves β m + uUp β m, τ m⟫) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          obtain ⟨hd1, hd2, hmc⟩ := (Finset.mem_filter.1 hm).2
          have hcd_eq : innerDepth cc = innerDepth c + 1 :=
            innerDepth_child_eq_succ c cc bc (child_eq_of_rootPathStep hstc)
          have hdm_eq : innerDepth m = innerDepth c := by omega
          have hτm : τ m = 0 := by
            dsimp only [τ]; rw [tauH_def]
            refine rootPathTangent_of_not_anc leaves β w₀ _ (by intro h; subst h; omega) ?_
            cases hstm : rootPathStep m i with
            | none => rfl
            | some _ =>
              exfalso
              exact hmc (anc_eq_of_innerDepth_eq (Or.inr (by rw [hstm]; rfl))
                (Or.inr (by rw [hstc]; rfl)) hdm_eq)
          rw [hτm, inner_zero_right]
        rw [hmid_zero, add_zero, ih cc (by omega) hcc_anc hcc_ne_r]
        simp only [hci, ↓reduceIte]
        have hne_opp := hinter c bc cc hcr hstc
        have horth_c := tauH_orth_uMinus hreg hw₀ hstc hne_opp
        have hstep_eq := tauH_step_eq hreg hw₀ hstc hne_opp
        have hu_sum_c : uLeft leaves β c + uRight leaves β c =
            uPlus leaves β c bc + uMinus leaves β c bc := by cases bc <;> simp [add_comm]
        have hc_term : ⟪uLeft leaves β c + uRight leaves β c + uUp β c, τ c⟫ =
            ⟪uPlus leaves β c bc, τ c⟫ + ⟪uUp β c, τ c⟫ := by
          rw [hu_sum_c, inner_add_left, inner_add_left]
          change ⟪uPlus leaves β c bc, τ c⟫ + ⟪uMinus leaves β c bc, τ c⟫ + ⟪uUp β c, τ c⟫ = _
          rw [horth_c, add_zero]
        rw [hc_term]
        by_cases hcci : cc = i
        · subst hcci
          simp only [↓reduceIte, uChildMinus_self, tauH_self] at hstep_eq ⊢
          rw [inner_add_left, hw_eq] at hstep_eq; linarith
        · simp only [hcci, ↓reduceIte]
          rcases hcc_anc with rfl | hs_cc
          · exact absurd rfl hcci
          · rcases Option.isSome_iff_exists.1 hs_cc with ⟨⟨bcc, ccc⟩, hst_cc⟩
            have horth_cc := tauH_orth_uMinus hreg hw₀ hst_cc
              (hinter cc bcc ccc hcc_ne_r hst_cc)
            rw [uChildMinus_of_step leaves β hst_cc, inner_add_left, horth_cc,
              zero_add] at hstep_eq
            dsimp only [τ]; linarith
  have hcr_ne_r : c_r ≠ .root := by
    have := innerDepth_child_of_rootPathStep hstep_r
    intro h0; subst h0; simp at this
  have hcr_anc := ((rootPathStep_eq_some_iff .root i b_r c_r).1 hstep_r).2
  have hcr_dep : innerDepth c_r = 1 := by
    simpa using innerDepth_child_eq_succ .root c_r b_r (child_eq_of_rootPathStep hstep_r)
  have huniv_split : (∑ m : InnerVertex (.node () l r),
      ⟪uLeft leaves β m + uRight leaves β m + uUp β m, τ m⟫) =
      ⟪uLeft leaves β .root + uRight leaves β .root + uUp β .root, τ .root⟫ +
        ∑ m ∈ Finset.univ.filter (fun m ↦ innerDepth c_r ≤ innerDepth m),
          ⟪uLeft leaves β m + uRight leaves β m + uUp β m, τ m⟫ := by
    have heq_set : (Finset.univ : Finset (InnerVertex (.node () l r))) =
        insert .root (Finset.univ.filter (fun m ↦ innerDepth c_r ≤ innerDepth m)) := by
      ext m
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, hcr_dep, true_iff]
      cases m <;> simp
    conv_lhs => rw [heq_set]
    rw [Finset.sum_insert (by simp [hcr_dep])]
  rw [huniv_split, hroot_term, zero_add, hchain (innerDepth i) c_r (by omega) hcr_anc hcr_ne_r]
  split_ifs with hcri
  · subst hcri; rw [tauH_self]
  · rfl

private lemma inner_uUp_ne_zero_of_orth_uMinus {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hpf : IsProperlyForked leaves β)
    {k : InnerVertex (.node () l r)} (hkr : k ≠ .root) (b : Bool)
    (hne_opp : uPlus leaves β k b ≠ -uMinus leaves β k b)
    {v : EuclideanSpace ℝ (Fin n)}
    (horth : ⟪uMinus leaves β k b, v⟫ = 0)
    (hplus : ⟪uPlus leaves β k b, v⟫ ≠ 0) :
    ⟪uUp β k, v⟫ ≠ 0 := by
  have hk_par : parentInner k ≠ none := fun hn ↦ hkr (innerVertex_eq_root_of_parentInner_none hn)
  obtain ⟨hstat, hfork⟩ := (isProperlyForked_iff leaves β).1 hpf
  obtain ⟨_, hpos, hdir⟩ := (isRegular_iff leaves β).1 hstat.1
  obtain ⟨_, hLU, hRU⟩ := hfork k hk_par
  obtain ⟨hnLU, hnRU⟩ := lemma2 hpf hk_par
  obtain ⟨pk, hpk⟩ := Option.ne_none_iff_exists'.1 hk_par
  obtain ⟨bk, _, hchk⟩ := (parentEdge_eq_parentInner k).2 pk hpk
  have hnormU : ‖uUp β k‖ = 1 := norm_uUp hchk (hpos (pk, bk))
  have hnormM : ‖uMinus leaves β k b‖ = 1 := by
    cases b <;> simp [norm_uLeft (hpos _), norm_uRight (hpos _)]
  have hnormP : ‖uPlus leaves β k b‖ = 1 := by
    cases b <;> simp [norm_uLeft (hpos _), norm_uRight (hpos _)]
  have hne_PM : uPlus leaves β k b ≠ uMinus leaves β k b := by
    cases b <;> simp [hdir k, (hdir k).symm]
  have hne_MU : uMinus leaves β k b ≠ uUp β k := by cases b <;> simp [hRU, hLU]
  have hnopp_MU : uMinus leaves β k b ≠ -uUp β k := by cases b <;> simp [hnRU, hnLU]
  have hli_PM := linearIndependent_pair_of_norm_eq_one hnormP hnormM hne_PM hne_opp
  have hli_MU := linearIndependent_pair_of_norm_eq_one hnormM hnormU hne_MU hnopp_MU
  obtain ⟨g, hg_sum, j, hgj⟩ := Fintype.not_linearIndependent_iff.1 (lemma4 hstat hk_par)
  rw [Fin.sum_univ_three] at hg_sum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hg_sum
  obtain ⟨aP, aM, hcomb, hnz⟩ :
      ∃ aP aM : ℝ,
        aP • uPlus leaves β k b + aM • uMinus leaves β k b + g 2 • uUp β k = 0 ∧
          (aP ≠ 0 ∨ aM ≠ 0 ∨ g 2 ≠ 0) := by
    cases b
    · refine ⟨g 0, g 1, by simpa using hg_sum, ?_⟩
      fin_cases j
      · exact Or.inl hgj
      · exact Or.inr (Or.inl hgj)
      · exact Or.inr (Or.inr hgj)
    · refine ⟨g 1, g 0, ?_, ?_⟩
      · simp only [uPlus_true, uMinus_true]
        rw [add_comm (g 1 • uRight leaves β k) (g 0 • uLeft leaves β k)]; exact hg_sum
      · fin_cases j
        · exact Or.inr (Or.inl hgj)
        · exact Or.inl hgj
        · exact Or.inr (Or.inr hgj)
  have hg2_ne : g 2 ≠ 0 := by
    intro hg2_0
    rw [hg2_0, zero_smul, add_zero] at hcomb
    have hrel := Fintype.linearIndependent_iff.1 hli_PM ![aP, aM] (by
      rw [Fin.sum_univ_two]; simpa using hcomb)
    rcases hnz with h | h | h
    · exact h (hrel 0)
    · exact h (hrel 1)
    · exact h hg2_0
  have haP_ne : aP ≠ 0 := by
    intro haP0
    rw [haP0, zero_smul, zero_add] at hcomb
    have hrel := Fintype.linearIndependent_iff.1 hli_MU ![aM, g 2] (by
      rw [Fin.sum_univ_two]; simpa using hcomb)
    exact hg2_ne (hrel 1)
  intro hUp0
  have hinner := congrArg (fun x ↦ ⟪x, v⟫) hcomb
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left, horth, hUp0, mul_zero,
    add_zero] at hinner
  exact mul_ne_zero haP_ne hplus hinner

/-- At any properly forked stationary point `β`, for every non-root inner vertex `i`,
`uLeft leaves β i ≠ -uRight leaves β i`. -/
theorem lemma3 {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpf : IsProperlyForked leaves β) {i : InnerVertex t} (hi : parentInner i ≠ none) :
    uLeft leaves β i ≠ -uRight leaves β i := by
  cases t with
  | nil => exact nomatch i
  | node u l r =>
    cases u
    suffices ∀ d (i : InnerVertex (.node () l r)),
        innerDepth i = d → parentInner i ≠ none → uLeft leaves β i ≠ -uRight leaves β i from
      this (innerDepth i) i rfl hi
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hid hi_par heq_opp
      have hi_ne_root : i ≠ .root := fun hr ↦ hi_par (by subst hr; simp)
      obtain ⟨hstat, hfork⟩ := (isProperlyForked_iff leaves β).1 hpf
      obtain ⟨hreg, hzero⟩ := (isStationaryPoint_iff leaves β).1 hstat
      have hpos := ((isRegular_iff leaves β).1 hreg).2.1
      obtain ⟨_, hLU, _⟩ := hfork i hi_par
      obtain ⟨hnLU, _⟩ := lemma2 hpf hi_par
      obtain ⟨pi, hpi⟩ := Option.ne_none_iff_exists'.1 hi_par
      obtain ⟨bi, _, hchi⟩ := (parentEdge_eq_parentInner i).2 pi hpi
      have hnormU : ‖uUp β i‖ = 1 := norm_uUp hchi (hpos (pi, bi))
      have hnormL : ‖uLeft leaves β i‖ = 1 := norm_uLeft (hpos (i, false))
      let w₀ := uUp β i - ⟪uUp β i, uLeft leaves β i⟫ • uLeft leaves β i
      have hwL : ⟪uLeft leaves β i, w₀⟫ = 0 := by
        dsimp [w₀]; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnormL,
          real_inner_comm (uLeft leaves β i)]; ring
      have hwR : ⟪uRight leaves β i, w₀⟫ = 0 := by
        have hR_eq : uRight leaves β i = -uLeft leaves β i := by rw [heq_opp, neg_neg]
        rw [hR_eq, inner_neg_left, hwL, neg_zero]
      have hw₀ : ⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0 := by
        rw [inner_sub_left, hwL, hwR, sub_self]
      have hw₀_ne : w₀ ≠ 0 := by
        intro hw0
        have hli_UL := linearIndependent_pair_of_norm_eq_one hnormU hnormL hLU.symm
          (fun h ↦ hnLU (by rw [h, neg_neg]))
        have hrel := Fintype.linearIndependent_iff.1 hli_UL
          ![(1 : ℝ), -⟪uUp β i, uLeft leaves β i⟫] (by
            rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
              neg_smul, ← sub_eq_add_neg]; exact hw0)
        exact one_ne_zero (hrel 0)
      have hwU : ⟪uUp β i, w₀⟫ ≠ 0 := by
        have hww : ⟪w₀, w₀⟫ = ⟪uUp β i, w₀⟫ := by
          change ⟪uUp β i - ⟪uUp β i, uLeft leaves β i⟫ • uLeft leaves β i, w₀⟫ = _
          rw [inner_sub_left, real_inner_smul_left, hwL, mul_zero, sub_zero]
        rw [← hww]; exact inner_self_ne_zero.2 hw₀_ne
      have hinter : ∀ k b c, k ≠ .root → rootPathStep k i = some (b, c) →
          uPlus leaves β k b ≠ -uMinus leaves β k b := by
        intro k b c hkr hst
        have hk_no_opp := ih (innerDepth k) (hid ▸ innerDepth_lt_of_rootPathStep hst) k rfl
          (fun hn ↦ hkr (innerVertex_eq_root_of_parentInner_none hn))
        cases b
        · simpa using hk_no_opp
        · simp only [uPlus_true, uMinus_true]; exact fun hneg ↦ hk_no_opp (by rw [hneg, neg_neg])
      have hroot := lemma1 hstat
      obtain ⟨b_r, c_r, hstep_r⟩ := rootPathStep_root_isSome_of_ne_root hi_ne_root
      let τ := tauH leaves β i w₀
      have htot := fderiv_totalLen_tauH hreg hroot hstep_r hinter hw₀
      rw [hzero τ (tauH_mem_tangentSpace hreg hw₀), hwR, mul_zero, ite_self, zero_add] at htot
      obtain ⟨_, hlam_eq⟩ := fderiv_lambda0_tauH_eq hpos hroot hstep_r w₀
      have hcr_zero : ⟪uUp β c_r, τ c_r⟫ = 0 := by dsimp only [τ]; linarith
      have hnonzero : ∀ m (c : InnerVertex (.node () l r)),
          innerDepth i - innerDepth c ≤ m → c ≠ .root → (c = i ∨ (rootPathStep c i).isSome) →
          ⟪uUp β c, τ c⟫ ≠ 0 := by
        intro m
        induction m with
        | zero =>
          intro c hle _ hanc
          rcases hanc with rfl | hs
          · dsimp only [τ]; rw [tauH_self]; exact hwU
          · rcases Option.isSome_iff_exists.1 hs with ⟨⟨_, _⟩, hst⟩
            exfalso; have := innerDepth_lt_of_rootPathStep hst; omega
        | succ m ihm =>
          intro c hle hcr hanc
          rcases hanc with rfl | hs
          · dsimp only [τ]; rw [tauH_self]; exact hwU
          · rcases Option.isSome_iff_exists.1 hs with ⟨⟨bc, cc⟩, hstc⟩
            have hlt_cc := innerDepth_child_of_rootPathStep hstc
            have hlt_ci := innerDepth_lt_of_rootPathStep hstc
            have hcc_anc := ((rootPathStep_eq_some_iff c i bc cc).1 hstc).2
            have hcc_ne_r : cc ≠ .root := fun h0 ↦ by subst h0; simp at hlt_cc
            have hUp_cc : ⟪uUp β cc, τ cc⟫ ≠ 0 := ihm cc (by omega) hcc_ne_r hcc_anc
            have hcm_cc : ⟪uChildMinus leaves β i cc, τ cc⟫ = 0 := by
              by_cases hcci : cc = i
              · subst hcci; simp only [uChildMinus_self]; dsimp only [τ]; rw [tauH_self]; exact hwL
              · rcases hcc_anc with rfl | hs_cc
                · exact absurd rfl hcci
                · rcases Option.isSome_iff_exists.1 hs_cc with ⟨⟨bcc, ccc⟩, hst_cc⟩
                  rw [uChildMinus_of_step leaves β hst_cc]
                  exact tauH_orth_uMinus hreg hw₀ hst_cc (hinter cc bcc ccc hcc_ne_r hst_cc)
            have hne_opp_c := hinter c bc cc hcr hstc
            have hstep_c := tauH_step_eq hreg hw₀ hstc hne_opp_c
            rw [inner_add_left] at hstep_c
            dsimp only [τ] at hcm_cc hUp_cc ⊢
            rw [hcm_cc, zero_add] at hstep_c
            exact inner_uUp_ne_zero_of_orth_uMinus hpf hcr bc hne_opp_c
              (tauH_orth_uMinus hreg hw₀ hstc hne_opp_c) (fun hp0 ↦ hUp_cc (by linarith))
      have hcr_ne_r : c_r ≠ .root := by
        have := innerDepth_child_of_rootPathStep hstep_r; intro h0; subst h0; simp at this
      exact hnonzero (innerDepth i) c_r (by omega) hcr_ne_r
        ((rootPathStep_eq_some_iff .root i b_r c_r).1 hstep_r).2 hcr_zero

/-- Pairwise non-collinearity of incident unit directions: at any properly forked stationary point
`β`, for every non-root inner vertex `i`, any two of the three incident unit directions
`uLeft leaves β i`, `uRight leaves β i`, and `uUp β i` are linearly independent over `ℝ`. -/
theorem pairwise_not_collinear_of_isProperlyForked
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpf : IsProperlyForked leaves β) {i : InnerVertex t} (hi : parentInner i ≠ none) :
    LinearIndependent ℝ ![uLeft leaves β i, uRight leaves β i] ∧
      LinearIndependent ℝ ![uLeft leaves β i, uUp β i] ∧
      LinearIndependent ℝ ![uRight leaves β i, uUp β i] := by
  obtain ⟨hstat, hfork⟩ := (isProperlyForked_iff leaves β).1 hpf
  have hpos := ((isRegular_iff leaves β).1 hstat.1).2.1
  obtain ⟨hLR, hLU, hRU⟩ := hfork i hi
  obtain ⟨hnLU, hnRU⟩ := lemma2 hpf hi
  have hnLR := lemma3 hpf hi
  obtain ⟨pi, hpi⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨bi, _, hchi⟩ := (parentEdge_eq_parentInner i).2 pi hpi
  have hnormL : ‖uLeft leaves β i‖ = 1 := norm_uLeft (hpos (i, false))
  have hnormR : ‖uRight leaves β i‖ = 1 := norm_uRight (hpos (i, true))
  have hnormU : ‖uUp β i‖ = 1 := norm_uUp hchi (hpos (pi, bi))
  exact ⟨linearIndependent_pair_of_norm_eq_one hnormL hnormR hLR hnLR,
    linearIndependent_pair_of_norm_eq_one hnormL hnormU hLU hnLU,
    linearIndependent_pair_of_norm_eq_one hnormR hnormU hRU hnRU⟩

end ProperForkedAndCoplanarity

end Papers.arxiv_2408_11385
