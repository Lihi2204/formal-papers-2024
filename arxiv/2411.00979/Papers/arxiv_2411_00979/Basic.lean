module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v2, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.BregmanMartingale

/-!
# Problem Setup for Generalized Minty Variational Inequalities (`arXiv:2411.00979`)

Formalizes the Generalized Minty Variational Inequality (GMVI) problem `(P)`, its `ε`-gap
relaxation `(P_ε)`, the duality gap `gmviGap`, the Minty–Stampacchia equivalence for convex
regularizers `g`, finite-sum and block-coordinate decompositions via orthogonal projections
`blockProj`, component vs. full Lipschitz hierarchies, and the sampling-weighted Lipschitz parameter
`Lpq` from Section 1.1 of `arXiv:2411.00979v2`.

## Main declarations

- `IsMintyGMVISol`, `IsStampacchiaGMVISol`, `gmviGap`, `IsEpsGMVISol`: GMVI solution predicates
  and gap functional, with Minty–Stampacchia bridge `isStampacchiaGMVISol_iff_isMintyGMVISol` and
  weighted-average gap inequality `gmviGap_weighted_avg_le`.
- `IsFiniteSumDecomp`, `IsBlockPartition`, `blockProj`, `IsBlockSeparable`: finite-sum operator
  decomposition and block-coordinate projection operators `U^j`.
- `IsCompLipschitz`, `IsFullLipschitz`, `isFullLipschitz_sum_of_isCompLipschitz`,
  `isCompLipschitz_blockProj_of_isFullLipschitz`: component and full Lipschitz bounds with
  tightness witnesses for both extremes of `‖λ‖_∞ ≤ L ≤ ‖λ‖_1`.
- `lpqRatioSet`, `Lpq`, `IsLpqBound`, `Lpq_le_of_isLpqBound`, `isLpqBound_Lpq_of_bddAbove`,
  `Lpq_le_sqrt_sum_of_isCompLipschitz`: weighted component Lipschitz parameter `L_{p,q}`.

## Source correspondence

Read against `main.tex` (`sec:problem-setup`, `arXiv:2411.00979v2`):

- `\eqref{eq:main-problem}`: `IsMintyGMVISol`.
- `\eqref{eq:main-problem-eps}`: `IsEpsGMVISol`.
- `\eqref{eq:gap-def}`: `gmviGap`.
- `\eqref{eq:finite-sum}`: `IsFiniteSumDecomp`, `blockProj`, `isFiniteSumDecomp_blockProj`.
- `\eqref{eq:block-Lip-assmpt}`, `\eqref{eq:full-Lip-assmpt}`, `\eqref{eq:component-vs-full-Lip}`:
  `IsCompLipschitz`, `IsFullLipschitz`, `isFullLipschitz_sum_of_isCompLipschitz`,
  `isCompLipschitz_blockProj_of_isFullLipschitz`, `exists_eq_component_vs_full_lip_left`,
  `exists_eq_component_vs_full_lip_right`.
- `\eqref{eq:Lpq-def}`: `lpqRatioSet`, `Lpq`, `IsLpqBound`, `Lpq_le_sqrt_sum_of_isCompLipschitz`.

## Formalization notes

None in Section 1.1; note that the lower bound `max_j L_j ≤ L` in
`\eqref{eq:component-vs-full-Lip}` applies specifically to block-coordinate decompositions
`F_j = U^j F` with coordinate-monotone dual norms (unlike general cancelling finite sums).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2411_00979

section GMVIProblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Minty GMVI solution `(P)`**: `xStar ∈ domG` satisfies
`⟪F x, x - xStar⟫_ℝ + g x - g xStar ≥ 0` for all `x ∈ domG`. -/
def IsMintyGMVISol (domG : Set E) (F : E → E) (g : E → ℝ) (xStar : E) : Prop :=
  xStar ∈ domG ∧ ∀ x ∈ domG, 0 ≤ ⟪F x, x - xStar⟫_ℝ + g x - g xStar

@[grind =]
theorem isMintyGMVISol_iff {domG : Set E} {F : E → E} {g : E → ℝ} {xStar : E} :
    IsMintyGMVISol domG F g xStar ↔
      xStar ∈ domG ∧ ∀ x ∈ domG, 0 ≤ ⟪F x, x - xStar⟫_ℝ + g x - g xStar :=
  Iff.rfl

theorem IsMintyGMVISol.mem {domG : Set E} {F : E → E} {g : E → ℝ} {xStar : E}
    (h : IsMintyGMVISol domG F g xStar) : xStar ∈ domG :=
  h.1

theorem IsMintyGMVISol.ineq {domG : Set E} {F : E → E} {g : E → ℝ} {xStar x : E}
    (h : IsMintyGMVISol domG F g xStar) (hx : x ∈ domG) :
    0 ≤ ⟪F x, x - xStar⟫_ℝ + g x - g xStar :=
  h.2 x hx

/-- **Stampacchia GMVI solution**: `xStar ∈ domG` satisfies
`⟪F xStar, x - xStar⟫_ℝ + g x - g xStar ≥ 0` for all `x ∈ domG`. -/
def IsStampacchiaGMVISol (domG : Set E) (F : E → E) (g : E → ℝ) (xStar : E) : Prop :=
  xStar ∈ domG ∧ ∀ x ∈ domG, 0 ≤ ⟪F xStar, x - xStar⟫_ℝ + g x - g xStar

@[grind =]
theorem isStampacchiaGMVISol_iff {domG : Set E} {F : E → E} {g : E → ℝ} {xStar : E} :
    IsStampacchiaGMVISol domG F g xStar ↔
      xStar ∈ domG ∧ ∀ x ∈ domG, 0 ≤ ⟪F xStar, x - xStar⟫_ℝ + g x - g xStar :=
  Iff.rfl

theorem IsStampacchiaGMVISol.mem {domG : Set E} {F : E → E} {g : E → ℝ} {xStar : E}
    (h : IsStampacchiaGMVISol domG F g xStar) : xStar ∈ domG :=
  h.1

theorem IsStampacchiaGMVISol.ineq {domG : Set E} {F : E → E} {g : E → ℝ} {xStar x : E}
    (h : IsStampacchiaGMVISol domG F g xStar) (hx : x ∈ domG) :
    0 ≤ ⟪F xStar, x - xStar⟫_ℝ + g x - g xStar :=
  h.2 x hx

/-- When `g = 0`, `IsStampacchiaGMVISol` coincides with `GameTheory.IsVariationalInequalitySol`. -/
theorem isStampacchiaGMVISol_zero_iff_isVariationalInequalitySol
    {domG : Set E} {F : E → E} {xStar : E} :
    IsStampacchiaGMVISol domG F 0 xStar ↔ GameTheory.IsVariationalInequalitySol domG F xStar := by
  simp [isStampacchiaGMVISol_iff, GameTheory.isVariationalInequalitySol_iff]

/-- **GMVI gap functional** `\mathrm{Gap}(x̂, x) = ⟪F x, x̂ - x⟫_ℝ - g x + g x̂`. -/
def gmviGap (F : E → E) (g : E → ℝ) (xHat x : E) : ℝ :=
  ⟪F x, xHat - x⟫_ℝ - g x + g xHat

@[grind =]
theorem gmviGap_apply (F : E → E) (g : E → ℝ) (xHat x : E) :
    gmviGap F g xHat x = ⟪F x, xHat - x⟫_ℝ - g x + g xHat := by
  rfl

/-- **`ε`-approximate GMVI solution `(P_ε)`**: `xEps ∈ domG` with `gmviGap F g xEps x ≤ ε` for
all `x ∈ domG`. -/
def IsEpsGMVISol (domG : Set E) (F : E → E) (g : E → ℝ) (ε : ℝ) (xEps : E) : Prop :=
  xEps ∈ domG ∧ ∀ x ∈ domG, gmviGap F g xEps x ≤ ε

@[grind =]
theorem isEpsGMVISol_iff {domG : Set E} {F : E → E} {g : E → ℝ} {ε : ℝ} {xEps : E} :
    IsEpsGMVISol domG F g ε xEps ↔ xEps ∈ domG ∧ ∀ x ∈ domG, gmviGap F g xEps x ≤ ε :=
  Iff.rfl

theorem IsEpsGMVISol.mem {domG : Set E} {F : E → E} {g : E → ℝ} {ε : ℝ} {xEps : E}
    (h : IsEpsGMVISol domG F g ε xEps) : xEps ∈ domG :=
  h.1

theorem IsEpsGMVISol.gap_le {domG : Set E} {F : E → E} {g : E → ℝ} {ε : ℝ} {xEps x : E}
    (h : IsEpsGMVISol domG F g ε xEps) (hx : x ∈ domG) : gmviGap F g xEps x ≤ ε :=
  h.2 x hx

/-- Exact `ε = 0` approximate GMVI solutions coincide with Minty GMVI solutions `(P)`. -/
theorem isEpsGMVISol_zero_iff_isMintyGMVISol {domG : Set E} {F : E → E} {g : E → ℝ} {xStar : E} :
    IsEpsGMVISol domG F g 0 xStar ↔ IsMintyGMVISol domG F g xStar := by
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  have hneg : xStar - x = -(x - xStar) := by abel
  rw [gmviGap_apply, hneg, inner_neg_right]
  constructor <;> intro h <;> linarith

/-- Any Stampacchia solution `xStar` satisfies `0 ≤ gmviGap F g y xStar` for all `y ∈ domG`. -/
theorem IsStampacchiaGMVISol.gap_nonneg {domG : Set E} {F : E → E} {g : E → ℝ} {xStar y : E}
    (h : IsStampacchiaGMVISol domG F g xStar) (hy : y ∈ domG) :
    0 ≤ gmviGap F g y xStar := by
  have hi := h.ineq hy
  rw [gmviGap_apply]
  linarith

/-- For monotone `F` on `domG`, every Stampacchia GMVI solution is a Minty GMVI solution. -/
theorem IsStampacchiaGMVISol.isMintyGMVISol {domG : Set E} {F : E → E} {g : E → ℝ} {xStar : E}
    (hmono : GameTheory.IsMonotoneOperatorOn domG F)
    (h : IsStampacchiaGMVISol domG F g xStar) : IsMintyGMVISol domG F g xStar := by
  refine ⟨h.mem, fun x hx ↦ ?_⟩
  have hm := hmono x hx xStar h.mem
  rw [inner_sub_left] at hm
  linarith [h.ineq hx]

/-- **Minty–Stampacchia lemma for regularized VIs**: if `domG` is convex, `g` is convex on `domG`,
and `F` is continuous on `domG`, every Minty GMVI solution is a Stampacchia GMVI solution. -/
theorem IsMintyGMVISol.isStampacchiaGMVISol {domG : Set E} {F : E → E} {g : E → ℝ} {xStar : E}
    (hconv_dom : Convex ℝ domG) (hconv_g : ConvexOn ℝ domG g) (hcont : ContinuousOn F domG)
    (h : IsMintyGMVISol domG F g xStar) : IsStampacchiaGMVISol domG F g xStar := by
  refine ⟨h.mem, fun x hx ↦ ?_⟩
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let z : ℕ → E := fun n ↦ (1 - t n) • xStar + t n • x
  have ht_pos : ∀ n, 0 < t n := fun _ ↦ Nat.one_div_pos_of_nat
  have ht_le : ∀ n, t n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hz_mem : ∀ n, z n ∈ domG := fun n ↦
    hconv_dom h.mem hx (sub_nonneg.mpr (ht_le n)) (ht_pos n).le (sub_add_cancel 1 (t n))
  have hnonneg : ∀ n, 0 ≤ ⟪F (z n), x - xStar⟫_ℝ + g x - g xStar := by
    intro n
    have hsub : z n - xStar = t n • (x - xStar) := by
      dsimp only [z]
      module
    have hg : g (z n) ≤ (1 - t n) * g xStar + t n * g x := by
      simpa only [z, smul_eq_mul] using
        hconv_g.2 h.mem hx (sub_nonneg.mpr (ht_le n)) (ht_pos n).le (sub_add_cancel 1 (t n))
    have hm := h.ineq (hz_mem n)
    rw [hsub, real_inner_smul_right] at hm
    have hmul : 0 ≤ t n * (⟪F (z n), x - xStar⟫_ℝ + g x - g xStar) := by linarith
    exact (mul_nonneg_iff_of_pos_left (ht_pos n)).mp hmul
  have ht_lim : Tendsto t Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz_lim : Tendsto z Filter.atTop (𝓝 xStar) := by
    have h1 : Tendsto (fun n ↦ (1 - t n) • xStar + t n • x) Filter.atTop
        (𝓝 ((1 - (0 : ℝ)) • xStar + (0 : ℝ) • x)) :=
      ((tendsto_const_nhds.sub ht_lim).smul_const xStar).add (ht_lim.smul_const x)
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using h1
  have hz_within : Tendsto z Filter.atTop (𝓝[domG] xStar) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Eventually.of_forall hz_mem⟩
  have hF_lim : Tendsto (fun n ↦ F (z n)) Filter.atTop (𝓝 (F xStar)) :=
    (hcont xStar h.mem).tendsto.comp hz_within
  have hlim : Tendsto (fun n ↦ ⟪F (z n), x - xStar⟫_ℝ + g x - g xStar) Filter.atTop
      (𝓝 (⟪F xStar, x - xStar⟫_ℝ + g x - g xStar)) :=
    ((hF_lim.inner tendsto_const_nhds).add_const (g x)).sub_const (g xStar)
  exact ge_of_tendsto' hlim hnonneg

/-- Equivalence between Stampacchia and Minty GMVI solutions for monotone continuous `F` and
convex `g` on a convex domain `domG`. -/
theorem isStampacchiaGMVISol_iff_isMintyGMVISol {domG : Set E} {F : E → E} {g : E → ℝ} {xStar : E}
    (hconv_dom : Convex ℝ domG) (hconv_g : ConvexOn ℝ domG g)
    (hmono : GameTheory.IsMonotoneOperatorOn domG F) (hcont : ContinuousOn F domG) :
    IsStampacchiaGMVISol domG F g xStar ↔ IsMintyGMVISol domG F g xStar :=
  ⟨fun h ↦ h.isMintyGMVISol hmono, fun h ↦ h.isStampacchiaGMVISol hconv_dom hconv_g hcont⟩

/-- **Weighted-average GMVI gap bound**: for monotone `F` and convex `g` on `domG`, if
`xBar = A⁻¹ • ∑ i ∈ s, a i • xSeq i` with `0 ≤ a i`, `∑ i ∈ s, a i = A > 0`, and
`xSeq i ∈ domG`, then `xBar ∈ domG` and
`gmviGap F g xBar x ≤ A⁻¹ * ∑ i ∈ s, a i * (⟪F (xSeq i), xSeq i - x⟫_ℝ + g (xSeq i) - g x)`
for every `x ∈ domG`. -/
theorem gmviGap_weighted_avg_mem_and_le {ι : Type*} (s : Finset ι)
    {domG : Set E} {F : E → E} {g : E → ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn domG F)
    (hconv_g : ConvexOn ℝ domG g)
    {a : ι → ℝ} {xSeq : ι → E} {A : ℝ}
    (hA : 0 < A) (ha_nn : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i = A)
    (hx_mem : ∀ i ∈ s, xSeq i ∈ domG) :
    let xBar := A⁻¹ • ∑ i ∈ s, a i • xSeq i
    xBar ∈ domG ∧ ∀ x ∈ domG,
      gmviGap F g xBar x ≤
        A⁻¹ * ∑ i ∈ s, a i * (⟪F (xSeq i), xSeq i - x⟫_ℝ + g (xSeq i) - g x) := by
  intro xBar
  let w : ι → ℝ := fun i ↦ a i / A
  have hw_nn : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ div_nonneg (ha_nn i hi) hA.le
  have hw_sum : ∑ i ∈ s, w i = 1 := by
    simp only [w, ← Finset.sum_div, hsum, div_self hA.ne']
  have hxBar_eq : xBar = ∑ i ∈ s, w i • xSeq i := by
    dsimp only [xBar, w]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, div_eq_inv_mul]
  have hxBar_mem : xBar ∈ domG := by
    rw [hxBar_eq]
    exact hconv_g.1.sum_mem hw_nn hw_sum hx_mem
  refine ⟨hxBar_mem, fun x hx ↦ ?_⟩
  have hg_conv : g xBar ≤ ∑ i ∈ s, w i * g (xSeq i) := by
    rw [hxBar_eq]
    simpa only [smul_eq_mul] using hconv_g.map_sum_le hw_nn hw_sum hx_mem
  have hinner_eq : ⟪F x, xBar - x⟫_ℝ = ∑ i ∈ s, w i * ⟪F x, xSeq i - x⟫_ℝ := by
    have hsub : xBar - x = ∑ i ∈ s, w i • (xSeq i - x) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, hxBar_eq]
    rw [hsub, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
  have hmono_term : ∀ i ∈ s, ⟪F x, xSeq i - x⟫_ℝ ≤ ⟪F (xSeq i), xSeq i - x⟫_ℝ := fun i hi ↦ by
    have hm := hmono (xSeq i) (hx_mem i hi) x hx
    rw [inner_sub_left] at hm
    linarith
  have hsum_le : ∑ i ∈ s, w i * ⟪F x, xSeq i - x⟫_ℝ ≤
      ∑ i ∈ s, w i * ⟪F (xSeq i), xSeq i - x⟫_ℝ :=
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hmono_term i hi) (hw_nn i hi)
  have hg_const : g x = ∑ i ∈ s, w i * g x := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  calc
    gmviGap F g xBar x = ⟪F x, xBar - x⟫_ℝ - g x + g xBar := rfl
    _ ≤ (∑ i ∈ s, w i * ⟪F (xSeq i), xSeq i - x⟫_ℝ) -
          (∑ i ∈ s, w i * g x) + ∑ i ∈ s, w i * g (xSeq i) := by
      linarith
    _ = ∑ i ∈ s, w i * (⟪F (xSeq i), xSeq i - x⟫_ℝ + g (xSeq i) - g x) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = A⁻¹ * ∑ i ∈ s, a i * (⟪F (xSeq i), xSeq i - x⟫_ℝ + g (xSeq i) - g x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [w]
      rw [div_eq_inv_mul, mul_assoc]

end GMVIProblem

section FiniteSumAndBlocks

/-- **Finite-sum decomposition**: `F x = ∑ j, Fcomp j x` for all `x ∈ domG`. -/
def IsFiniteSumDecomp {E : Type*} [AddCommMonoid E] (domG : Set E) (F : E → E) {m : ℕ}
    (Fcomp : Fin m → E → E) : Prop :=
  ∀ x ∈ domG, F x = ∑ j : Fin m, Fcomp j x

@[grind =]
theorem isFiniteSumDecomp_iff {E : Type*} [AddCommMonoid E] {domG : Set E} {F : E → E} {m : ℕ}
    {Fcomp : Fin m → E → E} :
    IsFiniteSumDecomp domG F Fcomp ↔ ∀ x ∈ domG, F x = ∑ j : Fin m, Fcomp j x :=
  Iff.rfl

/-- Partition of `Fin d` into `m` pairwise disjoint coordinate blocks `blocks j`. -/
def IsBlockPartition {d m : ℕ} (blocks : Fin m → Finset (Fin d)) : Prop :=
  Pairwise (fun j₁ j₂ ↦ Disjoint (blocks j₁) (blocks j₂)) ∧
    ∀ i : Fin d, ∃ j : Fin m, i ∈ blocks j

@[grind =]
theorem isBlockPartition_iff {d m : ℕ} {blocks : Fin m → Finset (Fin d)} :
    IsBlockPartition blocks ↔
      Pairwise (fun j₁ j₂ ↦ Disjoint (blocks j₁) (blocks j₂)) ∧
        ∀ i : Fin d, ∃ j : Fin m, i ∈ blocks j :=
  Iff.rfl

/-- Each coordinate `i : Fin d` belongs to a unique block `j` under `IsBlockPartition`. -/
theorem IsBlockPartition.existsUnique_mem {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) (i : Fin d) : ∃! j : Fin m, i ∈ blocks j := by
  obtain ⟨j, hj⟩ := hb.2 i
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hb.1 hne) hj' hj

private def blockProjLin {d m : ℕ} (blocks : Fin m → Finset (Fin d)) (j : Fin m) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun i ↦ if i ∈ blocks j then x i else 0
  map_add' x y := by
    ext i
    by_cases hi : i ∈ blocks j <;> simp [hi]
  map_smul' c x := by
    ext i
    by_cases hi : i ∈ blocks j <;> simp [hi]

/-- **Block projection operator `U^j`**: zeros out all coordinates outside `blocks j`. -/
noncomputable def blockProj {d m : ℕ} (blocks : Fin m → Finset (Fin d)) (j : Fin m) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (blockProjLin blocks j).mkContinuous 1 fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ blocks j
    · simp [blockProjLin, hi]
    · simp [blockProjLin, hi, sq_nonneg]

/-- Evaluation of `blockProj blocks j x` at coordinate `i`. -/
theorem blockProj_apply {d m : ℕ} (blocks : Fin m → Finset (Fin d)) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    blockProj blocks j x i = if i ∈ blocks j then x i else 0 := by
  rfl

@[simp, grind =]
theorem blockProj_apply_mem {d m : ℕ} (blocks : Fin m → Finset (Fin d)) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) {i : Fin d} (hi : i ∈ blocks j) :
    blockProj blocks j x i = x i := by
  simp [blockProj_apply, hi]

@[simp, grind =]
theorem blockProj_apply_notMem {d m : ℕ} (blocks : Fin m → Finset (Fin d)) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) {i : Fin d} (hi : i ∉ blocks j) :
    blockProj blocks j x i = 0 := by
  simp [blockProj_apply, hi]

/-- `blockProj` is idempotent: `U^j (U^j x) = U^j x`. -/
@[simp]
theorem blockProj_idem {d m : ℕ} (blocks : Fin m → Finset (Fin d)) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) :
    blockProj blocks j (blockProj blocks j x) = blockProj blocks j x := by
  ext i
  by_cases hi : i ∈ blocks j <;> simp [hi]

/-- Distinct blocks under `IsBlockPartition` have orthogonal projections: `U^j₁ (U^j₂ x) = 0`. -/
theorem blockProj_comp_eq_zero {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    blockProj blocks j₁ (blockProj blocks j₂ x) = 0 := by
  ext i
  by_cases hi₁ : i ∈ blocks j₁
  · have hi₂ : i ∉ blocks j₂ := Finset.disjoint_left.mp (hb.1 hne) hi₁
    simp [hi₁, hi₂]
  · simp [hi₁]

/-- Nonexpansiveness of `blockProj`: `‖blockProj blocks j x‖ ≤ ‖x‖`. -/
theorem norm_blockProj_le {d m : ℕ} (blocks : Fin m → Finset (Fin d)) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) : ‖blockProj blocks j x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i ∈ blocks j
  · simp [hi]
  · simp [hi, sq_nonneg]

/-- Symmetry of `blockProj` with respect to the Euclidean inner product. -/
theorem inner_blockProj_left {d m : ℕ} (blocks : Fin m → Finset (Fin d)) (j : Fin m)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪blockProj blocks j x, y⟫_ℝ = ⟪x, blockProj blocks j y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, blockProj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ blocks j <;> simp [hi]

/-- Under a block partition `IsBlockPartition blocks`, `∑ j, blockProj blocks j x = x`. -/
theorem sum_blockProj {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin m, blockProj blocks j x = x := by
  ext i
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  obtain ⟨j₀, hj₀, huniq⟩ := hb.existsUnique_mem i
  rw [Finset.sum_eq_single j₀]
  · simp [hj₀]
  · intro j _ hne
    have hnot : i ∉ blocks j := fun hj ↦ hne (huniq j hj)
    simp [hnot]
  · intro hmem
    exact absurd (Finset.mem_univ j₀) hmem

/-- Block-coordinate decomposition `F x = ∑ j, blockProj blocks j (F x)` on any domain `domG`. -/
theorem isFiniteSumDecomp_blockProj {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) (domG : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsFiniteSumDecomp domG F (fun j x ↦ blockProj blocks j (F x)) :=
  fun x _ ↦ (sum_blockProj hb (F x)).symm

/-- **Block-separable scalar function**: `f x = ∑ j, fBlock j (blockProj blocks j x)`. -/
def IsBlockSeparable {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x, f x = ∑ j : Fin m, fBlock j (blockProj blocks j x)

@[grind =]
theorem isBlockSeparable_iff {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsBlockSeparable blocks f fBlock ↔
      ∀ x, f x = ∑ j : Fin m, fBlock j (blockProj blocks j x) :=
  Iff.rfl

end FiniteSumAndBlocks

section LipschitzAndLpqDefs

variable {E : Type*} [Sub E]

/-- **Component Lipschitz condition**: each `Fcomp j` has dual-norm Lipschitz constant `Lvec j ≥ 0`
on `domG`. -/
def IsCompLipschitz (domG : Set E) (pNorm qNorm : E → ℝ) {m : ℕ}
    (Fcomp : Fin m → E → E) (Lvec : Fin m → ℝ) : Prop :=
  ∀ j, 0 ≤ Lvec j ∧
    ∀ x ∈ domG, ∀ y ∈ domG, qNorm (Fcomp j x - Fcomp j y) ≤ Lvec j * pNorm (x - y)

@[grind =]
theorem isCompLipschitz_iff {domG : Set E} {pNorm qNorm : E → ℝ} {m : ℕ}
    {Fcomp : Fin m → E → E} {Lvec : Fin m → ℝ} :
    IsCompLipschitz domG pNorm qNorm Fcomp Lvec ↔
      ∀ j, 0 ≤ Lvec j ∧
        ∀ x ∈ domG, ∀ y ∈ domG, qNorm (Fcomp j x - Fcomp j y) ≤ Lvec j * pNorm (x - y) :=
  Iff.rfl

/-- **Full-operator Lipschitz condition**: `F` has dual-norm Lipschitz constant `L ≥ 0` on
`domG`. -/
def IsFullLipschitz (domG : Set E) (pNorm qNorm : E → ℝ) (F : E → E) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x ∈ domG, ∀ y ∈ domG, qNorm (F x - F y) ≤ L * pNorm (x - y)

@[grind =]
theorem isFullLipschitz_iff {domG : Set E} {pNorm qNorm : E → ℝ} {F : E → E} {L : ℝ} :
    IsFullLipschitz domG pNorm qNorm F L ↔
      0 ≤ L ∧ ∀ x ∈ domG, ∀ y ∈ domG, qNorm (F x - F y) ≤ L * pNorm (x - y) :=
  Iff.rfl

/-- Set of squared Lipschitz ratios defining `Lpq` (`eq:Lpq-def`). -/
def lpqRatioSet (domG : Set E) (pNorm qNorm : E → ℝ) {m : ℕ}
    (Fcomp : Fin m → E → E) (p q : Fin m → ℝ) : Set ℝ :=
  { r : ℝ | ∃ x ∈ domG, ∃ y ∈ domG, pNorm (x - y) ≠ 0 ∧
    r = (∑ j : Fin m, (p j * q j ^ 2)⁻¹ * qNorm (Fcomp j x - Fcomp j y) ^ 2) /
      pNorm (x - y) ^ 2 }

theorem mem_lpqRatioSet_iff {domG : Set E} {pNorm qNorm : E → ℝ} {m : ℕ}
    {Fcomp : Fin m → E → E} {p q : Fin m → ℝ} {r : ℝ} :
    r ∈ lpqRatioSet domG pNorm qNorm Fcomp p q ↔
      ∃ x ∈ domG, ∃ y ∈ domG, pNorm (x - y) ≠ 0 ∧
        r = (∑ j : Fin m, (p j * q j ^ 2)⁻¹ * qNorm (Fcomp j x - Fcomp j y) ^ 2) /
          pNorm (x - y) ^ 2 :=
  Iff.rfl

/-- **Weighted component Lipschitz constant `L_{p,q}`** (`eq:Lpq-def`). -/
noncomputable def Lpq (domG : Set E) (pNorm qNorm : E → ℝ) {m : ℕ}
    (Fcomp : Fin m → E → E) (p q : Fin m → ℝ) : ℝ :=
  Real.sqrt (sSup (lpqRatioSet domG pNorm qNorm Fcomp p q))

theorem Lpq_def (domG : Set E) (pNorm qNorm : E → ℝ) {m : ℕ}
    (Fcomp : Fin m → E → E) (p q : Fin m → ℝ) :
    Lpq domG pNorm qNorm Fcomp p q =
      Real.sqrt (sSup (lpqRatioSet domG pNorm qNorm Fcomp p q)) := by
  rfl

theorem Lpq_nonneg (domG : Set E) (pNorm qNorm : E → ℝ) {m : ℕ}
    (Fcomp : Fin m → E → E) (p q : Fin m → ℝ) :
    0 ≤ Lpq domG pNorm qNorm Fcomp p q :=
  Real.sqrt_nonneg _

/-- Quadratic component-Lipschitz inequality with constant `Lval`:
`∑ j, (p_j * q_j^2)⁻¹ * qNorm (F_j x - F_j y)^2 ≤ Lval^2 * pNorm (x - y)^2` for `x, y ∈ domG`. -/
def IsLpqBound (domG : Set E) (pNorm qNorm : E → ℝ) {m : ℕ}
    (Fcomp : Fin m → E → E) (p q : Fin m → ℝ) (Lval : ℝ) : Prop :=
  0 ≤ Lval ∧ ∀ x ∈ domG, ∀ y ∈ domG,
    ∑ j : Fin m, (p j * q j ^ 2)⁻¹ * qNorm (Fcomp j x - Fcomp j y) ^ 2 ≤
      Lval ^ 2 * pNorm (x - y) ^ 2

@[grind =]
theorem isLpqBound_iff {domG : Set E} {pNorm qNorm : E → ℝ} {m : ℕ}
    {Fcomp : Fin m → E → E} {p q : Fin m → ℝ} {Lval : ℝ} :
    IsLpqBound domG pNorm qNorm Fcomp p q Lval ↔
      0 ≤ Lval ∧ ∀ x ∈ domG, ∀ y ∈ domG,
        ∑ j : Fin m, (p j * q j ^ 2)⁻¹ * qNorm (Fcomp j x - Fcomp j y) ^ 2 ≤
          Lval ^ 2 * pNorm (x - y) ^ 2 :=
  Iff.rfl

/-- Any valid `IsLpqBound` constant `Lval` bounds `lpqRatioSet` above by `Lval ^ 2` and satisfies
`Lpq ≤ Lval`. -/
theorem bddAbove_lpqRatioSet_of_isLpqBound {domG : Set E} {pNorm qNorm : E → ℝ} {m : ℕ}
    {Fcomp : Fin m → E → E} {p q : Fin m → ℝ} {Lval : ℝ}
    (hb : IsLpqBound domG pNorm qNorm Fcomp p q Lval) :
    BddAbove (lpqRatioSet domG pNorm qNorm Fcomp p q) ∧
      Lpq domG pNorm qNorm Fcomp p q ≤ Lval := by
  have hmem : ∀ r ∈ lpqRatioSet domG pNorm qNorm Fcomp p q, r ≤ Lval ^ 2 := by
    rintro r ⟨x, hx, y, hy, hne, rfl⟩
    exact (div_le_iff₀ (sq_pos_of_ne_zero hne)).mpr (hb.2 x hx y hy)
  refine ⟨⟨Lval ^ 2, hmem⟩, ?_⟩
  rw [Lpq_def]
  by_cases hne : (lpqRatioSet domG pNorm qNorm Fcomp p q).Nonempty
  · exact Real.sqrt_le_iff.mpr ⟨hb.1, csSup_le hne hmem⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty, Real.sqrt_zero]
    exact hb.1

end LipschitzAndLpqDefs

section LipschitzAndLpq

/-- `ℓ_∞` norm of a finite real vector `v : Fin m → ℝ` (`0` when `m = 0`). -/
def linftyNormVec {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.sup' h (fun j ↦ |v j|)
  else 0

theorem linftyNormVec_def {m : ℕ} (v : Fin m → ℝ) :
    linftyNormVec v =
      if h : (Finset.univ : Finset (Fin m)).Nonempty then
        Finset.univ.sup' h (fun j ↦ |v j|)
      else 0 := by
  rfl

theorem le_linftyNormVec {m : ℕ} (v : Fin m → ℝ) (j : Fin m) : |v j| ≤ linftyNormVec v := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [linftyNormVec_def]
  split_ifs
  exact Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ j)

theorem linftyNormVec_le_iff {m : ℕ} [NeZero m] {v : Fin m → ℝ} {c : ℝ} :
    linftyNormVec v ≤ c ↔ ∀ j, |v j| ≤ c := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  rw [linftyNormVec_def]
  split_ifs
  simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

/-- **Left tightness of `‖λ‖_∞ ≤ L ≤ ‖λ‖_1`**: on `ℝ²` with coordinate blocks `{0}, {1}` and
`F = id ≠ 0`, both minimal component Lipschitz constants equal `1` and the minimal full Lipschitz
constant is `L = 1 = ‖λ‖_∞ < 2 = ‖λ‖_1`. -/
theorem exists_eq_component_vs_full_lip_left :
    ∃ (blocks : Fin 2 → Finset (Fin 2))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Lvec : Fin 2 → ℝ) (L : ℝ),
      F ≠ 0 ∧
      IsBlockPartition blocks ∧
      IsCompLipschitz Set.univ norm norm (fun j x ↦ blockProj blocks j (F x)) Lvec ∧
      (∀ Lvec', IsCompLipschitz Set.univ norm norm (fun j x ↦ blockProj blocks j (F x)) Lvec' →
        ∀ j, Lvec j ≤ Lvec' j) ∧
      IsFullLipschitz Set.univ norm norm F L ∧
      (∀ L', IsFullLipschitz Set.univ norm norm F L' → L ≤ L') ∧
      linftyNormVec Lvec = L ∧
      L < ∑ j, Lvec j := by
  let blocks : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
  have hb : IsBlockPartition blocks := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [blocks]
    · fin_cases i
      · exact ⟨0, by simp [blocks]⟩
      · exact ⟨1, by simp [blocks]⟩
  let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0, Fin.sum_univ_two]
  have he1_norm : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e1, Fin.sum_univ_two]
  refine ⟨blocks, id, fun _ ↦ 1, 1, ?_, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hval := congrFun h0 e0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hval
    simp [e0] at hcoord
  · refine fun j ↦ ⟨zero_le_one, fun x _ y _ ↦ ?_⟩
    dsimp only [id_eq]
    rw [one_mul, ← map_sub (blockProj blocks j)]
    exact norm_blockProj_le blocks j (x - y)
  · intro Lvec' hL' j
    fin_cases j
    · have hle := (hL' 0).2 e0 (Set.mem_univ _) 0 (Set.mem_univ _)
      have hbp : blockProj blocks 0 e0 = e0 := by
        ext i; fin_cases i <;> simp [blockProj_apply, blocks, e0]
      simp only [id_eq, map_zero, sub_zero, hbp, he0_norm, mul_one] at hle
      exact hle
    · have hle := (hL' 1).2 e1 (Set.mem_univ _) 0 (Set.mem_univ _)
      have hbp : blockProj blocks 1 e1 = e1 := by
        ext i; fin_cases i <;> simp [blocks, e1]
      simp only [id_eq, map_zero, sub_zero, hbp, he1_norm, mul_one] at hle
      exact hle
  · exact ⟨zero_le_one, fun x _ y _ ↦ by simp⟩
  · intro L' hL'
    have hle := hL'.2 e0 (Set.mem_univ _) 0 (Set.mem_univ _)
    simp only [id_eq, sub_zero, he0_norm, mul_one] at hle
    exact hle
  · apply le_antisymm
    · exact linftyNormVec_le_iff.mpr fun j ↦ by norm_num
    · simpa using le_linftyNormVec (fun _ : Fin 2 ↦ (1 : ℝ)) 0
  · norm_num

/-- **Right tightness of `‖λ‖_∞ ≤ L ≤ ‖λ‖_1`**: for the `1`-dim finite sum `F = F_0 + F_1 ≠ 0`
with `F_0 = F_1 = id` on `ℝ`, the minimal component constants are `L_0 = L_1 = 1` and the minimal
full Lipschitz constant satisfies `‖λ‖_∞ = 1 < 2 = L = ‖λ‖_1`. -/
theorem exists_eq_component_vs_full_lip_right :
    ∃ (F : ℝ → ℝ) (Fcomp : Fin 2 → ℝ → ℝ) (Lvec : Fin 2 → ℝ) (L : ℝ),
      F ≠ 0 ∧
      IsFiniteSumDecomp Set.univ F Fcomp ∧
      IsCompLipschitz Set.univ norm norm Fcomp Lvec ∧
      (∀ Lvec', IsCompLipschitz Set.univ norm norm Fcomp Lvec' → ∀ j, Lvec j ≤ Lvec' j) ∧
      IsFullLipschitz Set.univ norm norm F L ∧
      (∀ L', IsFullLipschitz Set.univ norm norm F L' → L ≤ L') ∧
      linftyNormVec Lvec < L ∧
      L = ∑ j, Lvec j := by
  refine ⟨fun x ↦ 2 * x, fun _ x ↦ x, fun _ ↦ 1, 2, ?_, fun x _ ↦ ?_, fun j ↦ ?_,
    fun Lvec' hL' j ↦ ?_, ?_, fun L' hL' ↦ ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 1
    norm_num at h1
  · simp [two_mul]
  · exact ⟨zero_le_one, fun x _ y _ ↦ by simp⟩
  · have hle := (hL' j).2 1 (Set.mem_univ _) 0 (Set.mem_univ _)
    simp only [sub_zero, norm_one, mul_one] at hle
    exact hle
  · refine ⟨by norm_num, fun x _ y _ ↦ ?_⟩
    rw [show (2 * x - 2 * y : ℝ) = 2 * (x - y) by ring, norm_mul, Real.norm_of_nonneg (by norm_num)]
  · have hle := hL'.2 1 (Set.mem_univ _) 0 (Set.mem_univ _)
    simp only [mul_one, mul_zero, sub_zero, norm_one] at hle
    norm_num at hle
    exact hle
  · have hlinf : linftyNormVec (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
      apply le_antisymm
      · exact linftyNormVec_le_iff.mpr fun _ ↦ by norm_num
      · simpa using le_linftyNormVec (fun _ : Fin 2 ↦ (1 : ℝ)) 0
    rw [hlinf]
    norm_num
  · simp

/-- For a block-coordinate decomposition `Fcomp j x = blockProj blocks j (F x)` with
coordinate-monotone dual norm `qNorm (U^j v) ≤ qNorm v`, any full Lipschitz constant `L` is also a
valid uniform upper bound for every block Lipschitz constant (`‖λ‖_∞ ≤ L`). -/
theorem isCompLipschitz_blockProj_of_isFullLipschitz {d m : ℕ}
    {blocks : Fin m → Finset (Fin d)}
    {domG : Set (EuclideanSpace ℝ (Fin d))}
    {pNorm qNorm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_mono : ∀ j v, qNorm (blockProj blocks j v) ≤ qNorm v)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hfull : IsFullLipschitz domG pNorm qNorm F L) :
    IsCompLipschitz domG pNorm qNorm (fun j x ↦ blockProj blocks j (F x)) (fun _ ↦ L) := by
  intro j
  refine ⟨hfull.1, fun x hx y hy ↦ ?_⟩
  rw [← map_sub (blockProj blocks j)]
  exact (hq_mono j (F x - F y)).trans (hfull.2 x hx y hy)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The full operator `F = ∑ j, Fcomp j` is `(∑ j, Lvec j)`-Lipschitz on `domG` whenever each
component `Fcomp j` is `Lvec j`-Lipschitz (`L ≤ ‖λ‖₁`). -/
theorem isFullLipschitz_sum_of_isCompLipschitz {domG : Set E} {pNorm qNorm : E → ℝ} {m : ℕ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) {F : E → E} {Fcomp : Fin m → E → E} {Lvec : Fin m → ℝ}
    (hsum : IsFiniteSumDecomp domG F Fcomp)
    (hlip : IsCompLipschitz domG pNorm qNorm Fcomp Lvec) :
    IsFullLipschitz domG pNorm qNorm F (∑ j, Lvec j) := by
  refine ⟨Finset.sum_nonneg fun j _ ↦ (hlip j).1, fun x hx y hy ↦ ?_⟩
  rw [hsum x hx, hsum y hy, ← Finset.sum_sub_distrib]
  have htri : ∀ (s : Finset (Fin m)) (u : Fin m → E),
      qNorm (∑ j ∈ s, u j) ≤ ∑ j ∈ s, qNorm (u j) := by
    intro s u
    classical
    induction s using Finset.induction_on with
    | empty => simp [hd.map_zero_right]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Optimization.isDualNormPair_add_le_right hd _ _).trans (add_le_add le_rfl ih)
  calc
    qNorm (∑ j : Fin m, (Fcomp j x - Fcomp j y)) ≤
        ∑ j : Fin m, qNorm (Fcomp j x - Fcomp j y) := htri _ _
    _ ≤ ∑ j : Fin m, Lvec j * pNorm (x - y) :=
      Finset.sum_le_sum fun j _ ↦ (hlip j).2 x hx y hy
    _ = (∑ j : Fin m, Lvec j) * pNorm (x - y) := (Finset.sum_mul _ _ _).symm

/-- If `lpqRatioSet` is bounded above (i.e. `Lpq < ∞`), then `Lpq` satisfies `IsLpqBound`. -/
theorem isLpqBound_Lpq_of_bddAbove {domG : Set E} {pNorm qNorm : E → ℝ} {m : ℕ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    {Fcomp : Fin m → E → E} {p q : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hbdd : BddAbove (lpqRatioSet domG pNorm qNorm Fcomp p q)) :
    IsLpqBound domG pNorm qNorm Fcomp p q (Lpq domG pNorm qNorm Fcomp p q) := by
  refine ⟨Lpq_nonneg _ _ _ _ _ _, fun x hx y hy ↦ ?_⟩
  by_cases h0 : pNorm (x - y) = 0
  · have hxy : x = y := sub_eq_zero.mp ((Optimization.isDualNormPair_eq_zero_iff_left hd).mp h0)
    subst hxy
    simp [sub_self, hd.map_zero_right, hd.map_zero_left]
  · have hr : (∑ j : Fin m, (p j * q j ^ 2)⁻¹ * qNorm (Fcomp j x - Fcomp j y) ^ 2) /
        pNorm (x - y) ^ 2 ≤ sSup (lpqRatioSet domG pNorm qNorm Fcomp p q) :=
      le_csSup hbdd ⟨x, hx, y, hy, h0, rfl⟩
    have hr_nn : 0 ≤ sSup (lpqRatioSet domG pNorm qNorm Fcomp p q) := by
      have hterm_nn : 0 ≤ (∑ j : Fin m, (p j * q j ^ 2)⁻¹ *
          qNorm (Fcomp j x - Fcomp j y) ^ 2) / pNorm (x - y) ^ 2 := by
        refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (sq_nonneg _)
        have hpj := hp j
        have hqj : 0 ≤ q j ^ 2 := sq_nonneg _
        have hqn : 0 ≤ qNorm (Fcomp j x - Fcomp j y) ^ 2 := sq_nonneg _
        positivity
      exact hterm_nn.trans hr
    have hsq : Lpq domG pNorm qNorm Fcomp p q ^ 2 =
        sSup (lpqRatioSet domG pNorm qNorm Fcomp p q) := by
      rw [Lpq_def, Real.sq_sqrt hr_nn]
    rw [hsq]
    exact (div_le_iff₀ (sq_pos_of_ne_zero h0)).mp hr

/-- Under component Lipschitzness `IsCompLipschitz`, `√(∑ j, (p_j q_j^2)⁻¹ L_j^2)` is a valid
`IsLpqBound` and upper-bounds `Lpq` (`eq:Lpq-def`). -/
theorem isLpqBound_and_Lpq_le_of_isCompLipschitz {domG : Set E} {pNorm qNorm : E → ℝ} {m : ℕ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) {Fcomp : Fin m → E → E} {Lvec p q : Fin m → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    (hlip : IsCompLipschitz domG pNorm qNorm Fcomp Lvec) :
    let bound := Real.sqrt (∑ j : Fin m, (p j * q j ^ 2)⁻¹ * Lvec j ^ 2)
    IsLpqBound domG pNorm qNorm Fcomp p q bound ∧
      Lpq domG pNorm qNorm Fcomp p q ≤ bound := by
  intro bound
  have hsum_nn : 0 ≤ ∑ j : Fin m, (p j * q j ^ 2)⁻¹ * Lvec j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ by
      have hpj := (hp j).le
      have hqj := (hq j).le
      positivity
  have hbound : IsLpqBound domG pNorm qNorm Fcomp p q bound := by
    refine ⟨Real.sqrt_nonneg _, fun x hx y hy ↦ ?_⟩
    rw [Real.sq_sqrt hsum_nn, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hq_le := (hlip j).2 x hx y hy
    have hq_sq : qNorm (Fcomp j x - Fcomp j y) ^ 2 ≤ (Lvec j * pNorm (x - y)) ^ 2 :=
      pow_le_pow_left₀ (hd.nonneg_right _) hq_le 2
    have hw_nn : 0 ≤ (p j * q j ^ 2)⁻¹ := inv_nonneg.mpr (mul_nonneg (hp j).le (sq_nonneg _))
    calc
      (p j * q j ^ 2)⁻¹ * qNorm (Fcomp j x - Fcomp j y) ^ 2 ≤
          (p j * q j ^ 2)⁻¹ * (Lvec j * pNorm (x - y)) ^ 2 := mul_le_mul_of_nonneg_left hq_sq hw_nn
      _ = (p j * q j ^ 2)⁻¹ * Lvec j ^ 2 * pNorm (x - y) ^ 2 := by ring
  exact ⟨hbound, (bddAbove_lpqRatioSet_of_isLpqBound hbound).2⟩

end LipschitzAndLpq

end Papers.arxiv_2411_00979
