module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Vu Vinh Huy Khoa, Juan
   Enrique Martínez-Legaz, Boris S. Mordukhovich, "Relationships between Global and Local
   Monotonicity of Operators", arXiv:2403.20227, https://arxiv.org/abs/2403.20227. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_20227/README.md.
-/

public import Papers.arxiv_2403_20227.HilbertMaximal
public import Papers.arxiv_2403_20227.SingleValued

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Global and Local Maximal Monotonicity of Single-Valued Operators in Hilbert Spaces

Formalization under standard Lean axioms of the equivalence between global and local maximal
monotonicity for single-valued operators on real Hilbert spaces from `arXiv:2403.20227`:

1. **Single-valued local-to-global maximal monotonicity**: combining the single-valued
   segment-continuous local-to-global monotonicity theorem on convex domains with the Hilbert-space
   closed-graph hypomonotone maximal monotonicity theorem establishes that a proper partial
   single-valued operator $T : D \to X$ with convex domain $D$, closed graph, and segment
   continuity is globally maximal monotone if and only if it is locally maximal monotone around
   every point of its graph
   (`isMaximalMonotone_partialOp_iff_forall_isHilbertLocallyMaximalMonotoneAt`), together with its
   type-(A) formulation, its `IsAtMostSingleValued` set-valued specialization, and its total-map
   specialization for continuous operators $T : X \to X$.
2. **Infinite-dimensional nonlinear proper-domain witness on $\ell^2(\mathbb{N})$**: the radial
   blow-up operator $x \mapsto (1 - \|x\|)^{-1} x$ on the proper open unit ball
   $B(0, 1) \subsetneq \ell^2(\mathbb{N})$ has nonempty proper convex domain, closed graph,
   segment continuity, non-homogeneity, global maximal monotonicity, and local maximal monotonicity
   around every graph point (`exists_infiniteDimensional_singleValuedMaximal_witness`).

## Main declarations

- **Single-valued maximal monotonicity equivalences**:
  `isMaximalMonotone_partialOp_iff_forall_isHilbertLocallyMaximalMonotoneAt`,
  `isMaximalMonotone_partialOp_iff_forall_isHilbertLocallyMaximalMonotoneTypeA`,
  `isMaximalMonotone_iff_forall_locallyMaximalAt_of_isAtMostSingleValued`,
  `isMaximalMonotone_ofFun_iff_forall_isHilbertLocallyMaximalMonotoneAt`.
- **Infinite-dimensional radial blow-up witness on $\ell^2(\mathbb{N})$**:
  `lpOpenBallBlowupFun`, `lpOpenBallBlowupFun_def`, `lpOpenBallBlowupFun_apply`,
  `lpOpenBallBlowupOp`, `lpOpenBallBlowupOp_def`, `mem_lpOpenBallBlowupOp_iff`,
  `continuous_lpOpenBallBlowupFun`, `isSegmentContinuous_lpOpenBallBlowupFun`,
  `mem_graph_lpOpenBallBlowupOp_iff`, `isClosed_graph_lpOpenBallBlowupOp`,
  `isSetMonotone_lpOpenBallBlowupOp`, `isMaximalMonotone_lpOpenBallBlowupOp`,
  `isHilbertLocallyMaximalMonotoneAt_lpOpenBallBlowupOp`,
  `exists_infiniteDimensional_singleValuedMaximal_witness`.

## Source correspondence

Anchored to `draft-monotone.tex`:
- Section 1 (standing properness assumption $\mathrm{dom}\, T \neq \varnothing$,
  lines 120–125) and Section 6, Corollary 6.5 (lines 581–593):
  `isMaximalMonotone_partialOp_iff_forall_isHilbertLocallyMaximalMonotoneAt`,
  `isMaximalMonotone_partialOp_iff_forall_isHilbertLocallyMaximalMonotoneTypeA`,
  `isMaximalMonotone_iff_forall_locallyMaximalAt_of_isAtMostSingleValued`,
  `isMaximalMonotone_ofFun_iff_forall_isHilbertLocallyMaximalMonotoneAt`,
  `lpOpenBallBlowupFun`, `lpOpenBallBlowupOp`,
  `exists_infiniteDimensional_singleValuedMaximal_witness`.
-/

@[expose] public section

open Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2403_20227

/-! ### Equivalence of Global and Local Maximal Monotonicity for Single-Valued Operators -/

section SingleValuedMaximalEquivalence

/-- For a partial single-valued operator $T : D \to X$ on a real Hilbert space $X$ with nonempty
convex domain $D$ and closed graph that is continuous relative to every segment in $D$, global
maximal monotonicity of `partialOp D T` is equivalent to local maximal monotonicity around every
point of its graph. -/
theorem isMaximalMonotone_partialOp_iff_forall_isHilbertLocallyMaximalMonotoneAt
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {D : Set X} (hne : D.Nonempty) (hD : Convex ℝ D) {T : D → X}
    (hclosed : IsClosed (MonotoneOperator.graph (partialOp D T)))
    (hcont : IsSegmentContinuous D T) :
    MonotoneOperator.IsMaximalMonotone (partialOp D T) ↔
      ∀ u v : X, v ∈ partialOp D T u →
        IsHilbertLocallyMaximalMonotoneAt (partialOp D T) u v := by
  refine ⟨fun hmax u v _ ↦
    MonotoneOperator.IsMaximalMonotone.isHilbertLocallyMaximalMonotoneAt hmax u v, fun hloc ↦ ?_⟩
  have hloc_mono : ∀ u v : X, v ∈ partialOp D T u →
      IsHilbertLocallyMonotoneAt (partialOp D T) u v :=
    fun u v huv ↦ (hloc u v huv).isHilbertLocallyMonotoneAt
  have hmono : MonotoneOperator.IsSetMonotone (partialOp D T) :=
    (isHilbertLocallyMonotoneAt_forall_iff_isSetMonotone_partialOp hD hcont).mp hloc_mono
  have hhypo : MonotoneOperator.IsSetHypomonotone 1 (partialOp D T) :=
    MonotoneOperator.IsSetMonotone.isSetHypomonotone hmono zero_le_one
  exact (isMaximalMonotone_iff_forall_isHilbertLocallyMaximalMonotoneAt
    (isProper_partialOp_iff.mpr hne) ⟨1, zero_lt_one, hhypo⟩ hclosed).mpr hloc

/-- Type-(A) counterpart of
`isMaximalMonotone_partialOp_iff_forall_isHilbertLocallyMaximalMonotoneAt` via Pennanen's
Hilbert-space equivalence between type-(A) and type-(B) local maximal monotonicity. -/
theorem isMaximalMonotone_partialOp_iff_forall_isHilbertLocallyMaximalMonotoneTypeA
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {D : Set X} (hne : D.Nonempty) (hD : Convex ℝ D) {T : D → X}
    (hclosed : IsClosed (MonotoneOperator.graph (partialOp D T)))
    (hcont : IsSegmentContinuous D T) :
    MonotoneOperator.IsMaximalMonotone (partialOp D T) ↔
      ∀ u v : X, v ∈ partialOp D T u →
        IsHilbertLocallyMaximalMonotoneTypeA (partialOp D T) u v := by
  rw [isMaximalMonotone_partialOp_iff_forall_isHilbertLocallyMaximalMonotoneAt hne hD hclosed hcont]
  exact forall₂_congr fun u v ↦ imp_congr_right fun huv ↦
    (isHilbertLocallyMaximalMonotoneTypeA_iff huv).symm

/-- Set-valued `IsAtMostSingleValued` corollary: if a proper operator $S : X \rightrightarrows X$
on a real Hilbert space $X$ is at most single-valued with convex effective domain and closed graph,
and admits a segment-continuous selection on its effective domain, then global maximal monotonicity
of $S$ is equivalent to local maximal monotonicity around every point of its graph. -/
theorem isMaximalMonotone_iff_forall_locallyMaximalAt_of_isAtMostSingleValued
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {S : X → Set X} (hproper : IsProper S) (hS : MonotoneOperator.IsAtMostSingleValued S)
    (hD : Convex ℝ (MonotoneOperator.effectiveDomain S))
    (hclosed : IsClosed (MonotoneOperator.graph S))
    {f : MonotoneOperator.effectiveDomain S → X}
    (hf_mem : ∀ x : MonotoneOperator.effectiveDomain S, f x ∈ S x.1)
    (hf_cont : IsSegmentContinuous (MonotoneOperator.effectiveDomain S) f) :
    MonotoneOperator.IsMaximalMonotone S ↔
      ∀ u v : X, v ∈ S u → IsHilbertLocallyMaximalMonotoneAt S u v := by
  have heq : S = partialOp (MonotoneOperator.effectiveDomain S) f := by
    funext x; ext v; rw [mem_partialOp_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨hx, hfx⟩ ↦ hfx ▸ hf_mem ⟨x, hx⟩⟩
    have hdom : x ∈ MonotoneOperator.effectiveDomain S :=
      MonotoneOperator.mem_effectiveDomain_iff.mpr ⟨v, hx⟩
    exact ⟨hdom, MonotoneOperator.isAtMostSingleValued_iff.mp hS x (hf_mem ⟨x, hdom⟩) hx⟩
  have hne : (MonotoneOperator.effectiveDomain S).Nonempty := isProper_iff.mp hproper
  have hclosed' : IsClosed (MonotoneOperator.graph
      (partialOp (MonotoneOperator.effectiveDomain S) f)) := heq ▸ hclosed
  rw [heq]
  exact isMaximalMonotone_partialOp_iff_forall_isHilbertLocallyMaximalMonotoneAt
    hne hD hclosed' hf_cont

/-- Total-map corollary: for a continuous single-valued operator $T : X \to X$ on a real Hilbert
space $X$, global maximal monotonicity of `MonotoneOperator.ofFun T` is equivalent to local maximal
monotonicity around every point of its graph. -/
theorem isMaximalMonotone_ofFun_iff_forall_isHilbertLocallyMaximalMonotoneAt
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {T : X → X} (hcont : Continuous T) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun T) ↔
      ∀ u v : X, v ∈ MonotoneOperator.ofFun T u →
        IsHilbertLocallyMaximalMonotoneAt (MonotoneOperator.ofFun T) u v := by
  have heq : partialOp (Set.univ : Set X) (fun x : (Set.univ : Set X) ↦ T x.1) =
      MonotoneOperator.ofFun T := by funext x; ext v; simp [mem_partialOp_iff, eq_comm]
  have hclosed_ofFun : IsClosed (MonotoneOperator.graph (MonotoneOperator.ofFun T)) := by
    have hgra : MonotoneOperator.graph (MonotoneOperator.ofFun T) =
        {p : X × X | p.2 = T p.1} := by ext p; rfl
    rw [hgra]
    exact isClosed_eq continuous_snd (hcont.comp continuous_fst)
  rw [← heq]
  exact isMaximalMonotone_partialOp_iff_forall_isHilbertLocallyMaximalMonotoneAt
    ⟨0, trivial⟩ convex_univ (heq.symm ▸ hclosed_ofFun)
    (isSegmentContinuous_of_continuous (hcont.comp continuous_subtype_val))

end SingleValuedMaximalEquivalence

/-! ### Infinite-Dimensional Radial Blow-Up Witness on $\ell^2(\mathbb{N})$ -/

section InfiniteDimensionalBlowupWitness

/-- Nonlinear radial blow-up operator $x \mapsto (1 - \|x\|)^{-1} x$ defined on the proper open
unit ball $B(0, 1) \subsetneq \ell^2(\mathbb{N})$. -/
noncomputable def lpOpenBallBlowupFun
    (x : Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (1 - ‖(x : lp (fun _ : ℕ ↦ ℝ) 2)‖)⁻¹ • (x : lp (fun _ : ℕ ↦ ℝ) 2)

/-- Definitional unfolding of `lpOpenBallBlowupFun`. -/
theorem lpOpenBallBlowupFun_def
    (x : Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :
    lpOpenBallBlowupFun x =
      (1 - ‖(x : lp (fun _ : ℕ ↦ ℝ) 2)‖)⁻¹ • (x : lp (fun _ : ℕ ↦ ℝ) 2) := rfl

/-- Pointwise evaluation of `lpOpenBallBlowupFun`. -/
@[simp, grind =] theorem lpOpenBallBlowupFun_apply
    (x : Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :
    lpOpenBallBlowupFun x =
      (1 - ‖(x : lp (fun _ : ℕ ↦ ℝ) 2)‖)⁻¹ • (x : lp (fun _ : ℕ ↦ ℝ) 2) := rfl

/-- Set-valued lift of the radial blow-up map `lpOpenBallBlowupFun` on the open unit ball
$B(0, 1) \subsetneq \ell^2(\mathbb{N})$. -/
noncomputable def lpOpenBallBlowupOp :
    lp (fun _ : ℕ ↦ ℝ) 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  partialOp (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) lpOpenBallBlowupFun

/-- Definitional unfolding of `lpOpenBallBlowupOp`. -/
theorem lpOpenBallBlowupOp_def :
    lpOpenBallBlowupOp =
      partialOp (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) lpOpenBallBlowupFun := rfl

/-- Membership characterization for `lpOpenBallBlowupOp`. -/
@[simp, grind =] theorem mem_lpOpenBallBlowupOp_iff {x y : lp (fun _ : ℕ ↦ ℝ) 2} :
    y ∈ lpOpenBallBlowupOp x ↔ ‖x‖ < 1 ∧ (1 - ‖x‖)⁻¹ • x = y := by
  rw [lpOpenBallBlowupOp_def, mem_partialOp_iff]
  simp only [Metric.mem_ball, dist_zero_right, lpOpenBallBlowupFun_apply]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy⟩⟩

/-- `lpOpenBallBlowupFun` is continuous on the open unit ball of $\ell^2(\mathbb{N})$. -/
theorem continuous_lpOpenBallBlowupFun : Continuous lpOpenBallBlowupFun := by
  refine Continuous.smul (Continuous.inv₀
    (continuous_const.sub (continuous_norm.comp continuous_subtype_val)) fun x ↦ ?_)
    continuous_subtype_val
  have hx : ‖(x : lp (fun _ : ℕ ↦ ℝ) 2)‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using x.2
  exact sub_ne_zero.mpr (ne_of_gt hx)

/-- `lpOpenBallBlowupFun` is continuous relative to every line segment in the open unit ball of
$\ell^2(\mathbb{N})$. -/
theorem isSegmentContinuous_lpOpenBallBlowupFun :
    IsSegmentContinuous (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) lpOpenBallBlowupFun :=
  isSegmentContinuous_of_continuous continuous_lpOpenBallBlowupFun

/-- Closed-equation characterization of the graph of `lpOpenBallBlowupOp`: a pair $(x, y)$ belongs
to $\mathrm{gph}(\mathrm{lpOpenBallBlowupOp})$ if and only if $\|x\| \le 1$ and
$(1 - \|x\|) y = x$. -/
theorem mem_graph_lpOpenBallBlowupOp_iff {p : lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2} :
    p ∈ MonotoneOperator.graph lpOpenBallBlowupOp ↔ ‖p.1‖ ≤ 1 ∧ (1 - ‖p.1‖) • p.2 = p.1 := by
  rcases p with ⟨x, y⟩
  change y ∈ lpOpenBallBlowupOp x ↔ ‖x‖ ≤ 1 ∧ (1 - ‖x‖) • y = x
  rw [mem_lpOpenBallBlowupOp_iff]
  constructor
  · rintro ⟨hx, rfl⟩
    have hne : 1 - ‖x‖ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
    exact ⟨hx.le, smul_inv_smul₀ hne x⟩
  · rintro ⟨hx_le, heq⟩
    have hx_lt : ‖x‖ < 1 := by
      rcases lt_or_eq_of_le hx_le with hlt | hnorm1
      · exact hlt
      · exfalso
        have hx0 : x = 0 := by
          rw [hnorm1, sub_self, zero_smul] at heq
          exact heq.symm
        rw [hx0, norm_zero] at hnorm1
        exact zero_ne_one hnorm1
    have hne : 1 - ‖x‖ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx_lt)
    refine ⟨hx_lt, ?_⟩
    calc (1 - ‖x‖)⁻¹ • x
        = (1 - ‖x‖)⁻¹ • ((1 - ‖x‖) • y) := by rw [heq]
      _ = y := inv_smul_smul₀ hne y

/-- The graph of `lpOpenBallBlowupOp` is closed in $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$.
-/
theorem isClosed_graph_lpOpenBallBlowupOp :
    IsClosed (MonotoneOperator.graph lpOpenBallBlowupOp) := by
  have heq : MonotoneOperator.graph lpOpenBallBlowupOp =
      {p : lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2 | ‖p.1‖ ≤ 1} ∩
        {p : lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2 | (1 - ‖p.1‖) • p.2 = p.1} := by
    ext p; exact mem_graph_lpOpenBallBlowupOp_iff
  rw [heq]
  exact (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
    (isClosed_eq
      ((continuous_const.sub (continuous_norm.comp continuous_fst)).smul continuous_snd)
      continuous_fst)

private lemma radial_blowup_inner_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y : H} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    0 ≤ ⟪x - y, (1 - ‖x‖)⁻¹ • x - (1 - ‖y‖)⁻¹ • y⟫_ℝ := by
  let a : ℝ := ‖x‖
  let b : ℝ := ‖y‖
  have ha1 : 0 < 1 - a := sub_pos.mpr hx
  have hb1 : 0 < 1 - b := sub_pos.mpr hy
  let c₁ : ℝ := (1 - a)⁻¹
  let c₂ : ℝ := (1 - b)⁻¹
  have hc₁ : 0 < c₁ := inv_pos.mpr ha1
  have hc₂ : 0 < c₂ := inv_pos.mpr hb1
  have hexp : ⟪x - y, c₁ • x - c₂ • y⟫_ℝ =
      c₁ * a ^ 2 - (c₁ + c₂) * ⟪x, y⟫_ℝ + c₂ * b ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x]
    dsimp [a, b]
    ring
  have hcs : (c₁ + c₂) * ⟪x, y⟫_ℝ ≤ (c₁ + c₂) * (a * b) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm x y) (add_nonneg hc₁.le hc₂.le)
  have hident : c₁ * a ^ 2 - (c₁ + c₂) * (a * b) + c₂ * b ^ 2 =
      (a - b) ^ 2 / ((1 - a) * (1 - b)) := by
    dsimp [c₁, c₂]
    field_simp [ha1.ne', hb1.ne']
    ring
  have hquot_nn : 0 ≤ (a - b) ^ 2 / ((1 - a) * (1 - b)) := by positivity
  change 0 ≤ ⟪x - y, c₁ • x - c₂ • y⟫_ℝ
  linarith

/-- `lpOpenBallBlowupOp` is globally monotone on $\ell^2(\mathbb{N})$. -/
theorem isSetMonotone_lpOpenBallBlowupOp : MonotoneOperator.IsSetMonotone lpOpenBallBlowupOp := by
  rw [MonotoneOperator.isSetMonotone_iff]
  intro x y u v hu hv
  rcases mem_lpOpenBallBlowupOp_iff.mp hu with ⟨hx, rfl⟩
  rcases mem_lpOpenBallBlowupOp_iff.mp hv with ⟨hy, rfl⟩
  exact radial_blowup_inner_nonneg hx hy

private lemma exists_radial_blowup_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (z : H) :
    ∃ x : H, ‖x‖ < 1 ∧ (1 - ‖x‖)⁻¹ • x = z - x := by
  let r : ℝ := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  let s : ℝ := Real.sqrt (r ^ 2 + 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = r ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hr_lt_s : r < s := (sq_lt_sq₀ hr hs_pos.le).mp (by linarith)
  let d : ℝ := 2 + r + s
  have hd_pos : 0 < d := by dsimp [d]; positivity
  let c : ℝ := 2 / d
  have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
  let x : H := c • z
  have hx_norm : ‖x‖ = 2 * r / d := by
    rw [norm_smul, Real.norm_of_nonneg hc_nonneg]
    change (2 / d) * r = 2 * r / d
    ring
  have hx_lt : ‖x‖ < 1 := by
    rw [hx_norm, div_lt_one hd_pos]
    dsimp [d]
    linarith [hr_lt_s]
  have h1x_pos : 0 < 1 - 2 * r / d := by
    rw [← hx_norm]
    exact sub_pos.mpr hx_lt
  have hprod : (1 - 2 * r / d) * (1 - 2 / d) = 2 / d := by
    field_simp [hd_pos.ne']
    dsimp [d]
    linear_combination hs_sq
  have hscalar : (1 - 2 * r / d)⁻¹ * (2 / d) = 1 - 2 / d :=
    calc (1 - 2 * r / d)⁻¹ * (2 / d)
        = (1 - 2 * r / d)⁻¹ * ((1 - 2 * r / d) * (1 - 2 / d)) := by rw [hprod]
      _ = 1 - 2 / d := inv_mul_cancel_left₀ h1x_pos.ne' (1 - 2 / d)
  refine ⟨x, hx_lt, ?_⟩
  rw [hx_norm, show x = (2 / d) • z from rfl, smul_smul, hscalar, sub_smul, one_smul]

/-- `lpOpenBallBlowupOp` is globally maximal monotone on $\ell^2(\mathbb{N})$. -/
theorem isMaximalMonotone_lpOpenBallBlowupOp :
    MonotoneOperator.IsMaximalMonotone lpOpenBallBlowupOp :=
  MonotoneOperator.IsSetMonotone.isMaximalMonotone_of_surjective_id_add
    isSetMonotone_lpOpenBallBlowupOp fun z ↦ by
      obtain ⟨x, hx_lt, hx_eq⟩ := exists_radial_blowup_resolvent z
      exact ⟨x, mem_lpOpenBallBlowupOp_iff.mpr ⟨hx_lt, hx_eq⟩⟩

/-- `lpOpenBallBlowupOp` is locally maximal monotone around every point of its graph. -/
theorem isHilbertLocallyMaximalMonotoneAt_lpOpenBallBlowupOp :
    ∀ u v : lp (fun _ : ℕ ↦ ℝ) 2, v ∈ lpOpenBallBlowupOp u →
      IsHilbertLocallyMaximalMonotoneAt lpOpenBallBlowupOp u v :=
  (isMaximalMonotone_partialOp_iff_forall_isHilbertLocallyMaximalMonotoneAt
    ⟨0, Metric.mem_ball_self zero_lt_one⟩ (convex_ball 0 1)
    isClosed_graph_lpOpenBallBlowupOp isSegmentContinuous_lpOpenBallBlowupFun).mp
    isMaximalMonotone_lpOpenBallBlowupOp

/-- Joint intended-domain non-vacuity witness on the infinite-dimensional Hilbert space
$\ell^2(\mathbb{N})$ (`¬ FiniteDimensional`): the open unit ball
$D = B(0, 1) \subsetneq \ell^2(\mathbb{N})$ is a nonempty proper convex subset, and the nonlinear
radial blow-up operator `lpOpenBallBlowupOp` has closed graph, segment-continuous restriction
`lpOpenBallBlowupFun`, non-homogeneous action, global maximal monotonicity, and local maximal
monotonicity around every point of its graph. -/
theorem exists_infiniteDimensional_singleValuedMaximal_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1).Nonempty ∧
      Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ≠ Set.univ ∧
      Convex ℝ (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
      IsClosed (MonotoneOperator.graph lpOpenBallBlowupOp) ∧
      IsSegmentContinuous (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) lpOpenBallBlowupFun ∧
      (∃ x₁ x₂ : Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
        (x₁ : lp (fun _ : ℕ ↦ ℝ) 2) = (2 : ℝ) • (x₂ : lp (fun _ : ℕ ↦ ℝ) 2) ∧
          lpOpenBallBlowupFun x₁ ≠ (2 : ℝ) • lpOpenBallBlowupFun x₂) ∧
      MonotoneOperator.IsMaximalMonotone lpOpenBallBlowupOp ∧
      (∀ u v : lp (fun _ : ℕ ↦ ℝ) 2, v ∈ lpOpenBallBlowupOp u →
        IsHilbertLocallyMaximalMonotoneAt lpOpenBallBlowupOp u v) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let D : Set H := Metric.ball (0 : H) 1
  let e₀ : H := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by dsimp [e₀]; rw [lp.norm_single (by norm_num), norm_one]
  have hD_proper : D ≠ Set.univ := fun heq ↦ by
    have hmem : e₀ ∈ D := heq ▸ trivial
    rw [Metric.mem_ball, dist_zero_right, he₀_norm] at hmem
    exact lt_irrefl 1 hmem
  let x₁ : D := ⟨(1 / 2 : ℝ) • e₀, by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm]
    norm_num⟩
  let x₂ : D := ⟨(1 / 4 : ℝ) • e₀, by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm]
    norm_num⟩
  have hx₁₂ : (x₁ : H) = (2 : ℝ) • (x₂ : H) := by
    change (1 / 2 : ℝ) • e₀ = (2 : ℝ) • ((1 / 4 : ℝ) • e₀); rw [smul_smul]; norm_num
  have hx₁_norm : ‖(x₁ : H)‖ = 1 / 2 := by
    change ‖(1 / 2 : ℝ) • e₀‖ = 1 / 2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  have hx₂_norm : ‖(x₂ : H)‖ = 1 / 4 := by
    change ‖(1 / 4 : ℝ) • e₀‖ = 1 / 4
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  have hTx₁ : lpOpenBallBlowupFun x₁ = e₀ := by
    rw [lpOpenBallBlowupFun_apply, hx₁_norm]
    change (1 - (1 / 2 : ℝ))⁻¹ • ((1 / 2 : ℝ) • e₀) = e₀
    rw [smul_smul]
    norm_num
  have hTx₂ : lpOpenBallBlowupFun x₂ = (1 / 3 : ℝ) • e₀ := by
    rw [lpOpenBallBlowupFun_apply, hx₂_norm]
    change (1 - (1 / 4 : ℝ))⁻¹ • ((1 / 4 : ℝ) • e₀) = (1 / 3 : ℝ) • e₀
    rw [smul_smul]
    norm_num
  have hnonlin : lpOpenBallBlowupFun x₁ ≠ (2 : ℝ) • lpOpenBallBlowupFun x₂ := fun heq ↦ by
    rw [hTx₁, hTx₂, smul_smul] at heq
    have hval := congrArg (‖·‖) heq
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm] at hval
    norm_num at hval
  exact ⟨MonotoneOperator.not_finiteDimensional_lp_two_nat,
    ⟨0, Metric.mem_ball_self zero_lt_one⟩, hD_proper, convex_ball 0 1,
    isClosed_graph_lpOpenBallBlowupOp, isSegmentContinuous_lpOpenBallBlowupFun,
    ⟨x₁, x₂, hx₁₂, hnonlin⟩, isMaximalMonotone_lpOpenBallBlowupOp,
    isHilbertLocallyMaximalMonotoneAt_lpOpenBallBlowupOp⟩

end InfiniteDimensionalBlowupWitness

end Papers.arxiv_2403_20227
