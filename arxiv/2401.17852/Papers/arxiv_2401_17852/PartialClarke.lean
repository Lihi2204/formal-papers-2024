module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Value Functions, Clarke Regularity, and Partial Clarke Subdifferential Calculus

Lower-level value function (`bilevelValueFun`), argmin correspondence (`bilevelArgminSet`),
coordinate projection (`prodLpFstSet`), Lipschitz-guarded Clarke regularity (`IsClarkeRegularAt`)
built on `VariationalAnalysis.HasRightDirDerivAt` (with Fréchet bridge
`hasRightDirDerivAt_of_hasFDerivAt`) and `VariationalAnalysis.IsClarkeRegularAt`, and
standard-Lean-axiom partial Clarke calculus (`partialClarkeGradX`, `partialClarkeGradY`,
Section 2 of `smoothing_bilevel.tex`).
-/

public section

open Filter Set Topology
open scoped NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2401_17852

private lemma prodLp_ext {E F : Type*} {p q : WithLp 2 (E × F)}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Round-trip identity for `WithLp.toLp 2 (z.fst, z.snd)`. -/
theorem toLp_fst_snd {E F : Type*} (z : WithLp 2 (E × F)) :
    WithLp.toLp 2 (z.fst, z.snd) = z := prodLp_ext rfl rfl

/-- Continuity of `WithLp.toLp 2` on `E × F`. -/
theorem continuous_toLp_prod {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun p : E × F ↦ WithLp.toLp 2 p) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous

/-- Squared norm decomposition on the Hilbert product `WithLp 2 (E × F)`. -/
theorem prodLp_norm_sq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (z : WithLp 2 (E × F)) :
    ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]; rfl

private lemma dist_toLp_fst {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x₁ x₂ : E) (y : F) :
    dist (WithLp.toLp 2 (x₁, y)) (WithLp.toLp 2 (x₂, y)) = dist x₁ x₂ := by
  have hsub : WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y) = WithLp.toLp 2 (x₁ - x₂, 0) :=
    prodLp_ext rfl (sub_self y)
  rw [dist_eq_norm, dist_eq_norm, hsub, ← Real.sqrt_sq (norm_nonneg (x₁ - x₂)),
    ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (x₁ - x₂, 0))), prodLp_norm_sq]; simp

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]; exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma ereal_le_limsup_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (h.and hb).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

/-! ### 1. Lower-Level Value Function, Argmin Set, and Coordinate Projection -/

section ValueFunAndProjection

/-- Lower-level optimal value function `v(x) = sInf ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y)`. -/
noncomputable def bilevelValueFun {E F : Type*}
    (Y : Set F) (g : WithLp 2 (E × F) → ℝ) (x : E) : ℝ :=
  sInf ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y)

/-- Pointwise evaluation formula for `bilevelValueFun Y g x`. -/
theorem bilevelValueFun_apply {E F : Type*} (Y : Set F) (g : WithLp 2 (E × F) → ℝ) (x : E) :
    bilevelValueFun Y g x = sInf ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y) := by rfl

/-- Evaluation of `bilevelValueFun` on a singleton feasible set `{y}`. -/
@[simp, grind =] theorem bilevelValueFun_singleton {E F : Type*} (y : F)
    (g : WithLp 2 (E × F) → ℝ) (x : E) :
    bilevelValueFun {y} g x = g (WithLp.toLp 2 (x, y)) := by
  rw [bilevelValueFun_apply, image_singleton, csInf_singleton]

/-- Upper bound `bilevelValueFun Y g x ≤ g (x, y)` for `y ∈ Y` when bounded below on `Y`. -/
theorem bilevelValueFun_le_of_mem {E F : Type*} {Y : Set F} {g : WithLp 2 (E × F) → ℝ} {x : E}
    (hbdd : BddBelow ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y)) {y : F} (hy : y ∈ Y) :
    bilevelValueFun Y g x ≤ g (WithLp.toLp 2 (x, y)) := csInf_le hbdd ⟨y, hy, rfl⟩

/-- Lower bound `c ≤ bilevelValueFun Y g x` from a uniform lower bound on `Y.Nonempty`. -/
theorem le_bilevelValueFun_of_forall {E F : Type*} {Y : Set F} (hY : Y.Nonempty)
    {g : WithLp 2 (E × F) → ℝ} {x : E} {c : ℝ}
    (hc : ∀ y ∈ Y, c ≤ g (WithLp.toLp 2 (x, y))) : c ≤ bilevelValueFun Y g x :=
  le_csInf (hY.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hc y hy)

/-- Lower-level solution correspondence `S(x) = argmin_{y ∈ Y} g(x, y)`. -/
def bilevelArgminSet {E F : Type*} (Y : Set F) (g : WithLp 2 (E × F) → ℝ) (x : E) : Set F :=
  {y ∈ Y | IsMinOn (fun y' ↦ g (WithLp.toLp 2 (x, y'))) Y y}

/-- Membership characterization for the lower-level solution set `bilevelArgminSet Y g x`. -/
theorem mem_bilevelArgminSet_iff {E F : Type*} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {x : E} {y : F} :
    y ∈ bilevelArgminSet Y g x ↔ y ∈ Y ∧ IsMinOn (fun y' ↦ g (WithLp.toLp 2 (x, y'))) Y y :=
  Iff.rfl

/-- Every lower-level minimizer `y ∈ bilevelArgminSet Y g x` belongs to `Y`. -/
theorem bilevelArgminSet_subset {E F : Type*} (Y : Set F) (g : WithLp 2 (E × F) → ℝ) (x : E) :
    bilevelArgminSet Y g x ⊆ Y := fun _ hy ↦ hy.1

/-- At any `y ∈ bilevelArgminSet Y g x`, `bilevelValueFun Y g x = g (WithLp.toLp 2 (x, y))`. -/
theorem bilevelValueFun_eq_of_mem_bilevelArgminSet {E F : Type*} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {x : E} {y : F} (hy : y ∈ bilevelArgminSet Y g x) :
    bilevelValueFun Y g x = g (WithLp.toLp 2 (x, y)) :=
  IsLeast.csInf_eq ⟨⟨y, hy.1, rfl⟩, by rintro _ ⟨y', hy', rfl⟩; exact hy.2 hy'⟩

/-- Boundedness below of `y ↦ g (x, y)` on `Y` whenever `bilevelArgminSet Y g x` is nonempty. -/
theorem bddBelow_image_of_nonempty_bilevelArgminSet {E F : Type*} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {x : E} (hne : (bilevelArgminSet Y g x).Nonempty) :
    BddBelow ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y) :=
  let ⟨y, hy⟩ := hne; ⟨g (WithLp.toLp 2 (x, y)), by rintro _ ⟨y', hy', rfl⟩; exact hy.2 hy'⟩

/-- Value-attainment characterization of `bilevelArgminSet Y g x` when bounded below. -/
theorem mem_bilevelArgminSet_iff_eq_bilevelValueFun {E F : Type*} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {x : E}
    (hbdd : BddBelow ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y)) {y : F} :
    y ∈ bilevelArgminSet Y g x ↔ y ∈ Y ∧ g (WithLp.toLp 2 (x, y)) = bilevelValueFun Y g x := by
  refine ⟨fun hy ↦ ⟨hy.1, (bilevelValueFun_eq_of_mem_bilevelArgminSet hy).symm⟩,
    fun ⟨hy, heq⟩ ↦ ⟨hy, fun y' hy' ↦ ?_⟩⟩
  change g (WithLp.toLp 2 (x, y)) ≤ g (WithLp.toLp 2 (x, y'))
  rw [heq]; exact bilevelValueFun_le_of_mem hbdd hy'

/-- If `x ↦ g (WithLp.toLp 2 (x, y))` is `L`-Lipschitz on `U` for every `y ∈ Y` and
`bilevelArgminSet Y g x` is nonempty on `U`, then `bilevelValueFun Y g` is `L`-Lipschitz on `U`. -/
theorem lipschitzOnWith_bilevelValueFun_of_lipschitzOnWith {E F : Type*}
    [PseudoMetricSpace E] {Y : Set F} {U : Set E} {L : ℝ≥0}
    {g : WithLp 2 (E × F) → ℝ}
    (hlip : ∀ y ∈ Y, LipschitzOnWith L (fun x ↦ g (WithLp.toLp 2 (x, y))) U)
    (hatt : ∀ x ∈ U, (bilevelArgminSet Y g x).Nonempty) :
    LipschitzOnWith L (bilevelValueFun Y g) U := by
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  obtain ⟨y₁, hy₁⟩ := hatt x₁ hx₁; obtain ⟨y₂, hy₂⟩ := hatt x₂ hx₂
  rw [Real.dist_eq, abs_le]
  have hbound : ∀ {a b : E} {ya yb : F}, a ∈ U → b ∈ U →
      ya ∈ bilevelArgminSet Y g a → yb ∈ bilevelArgminSet Y g b →
      bilevelValueFun Y g a - bilevelValueFun Y g b ≤ L * dist a b := fun ha hb hya hyb ↦ by
    rw [bilevelValueFun_eq_of_mem_bilevelArgminSet hya,
      bilevelValueFun_eq_of_mem_bilevelArgminSet hyb]
    exact (sub_le_sub_right (hya.2 hyb.1) _).trans
      ((le_abs_self _).trans ((hlip _ hyb.1).dist_le_mul _ ha _ hb))
  have h21 := hbound hx₂ hx₁ hy₂ hy₁; rw [dist_comm] at h21
  exact ⟨by linarith, hbound hx₁ hx₂ hy₁ hy₂⟩

/-- Joint `L`-Lipschitz specialization for `bilevelValueFun Y g` on `U`. -/
theorem lipschitzOnWith_bilevelValueFun_of_joint_lipschitzOnWith {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Y : Set F} {U : Set E} {L : ℝ≥0} {g : WithLp 2 (E × F) → ℝ}
    (hlip : LipschitzOnWith L g (WithLp.toLp 2 '' (U ×ˢ Y)))
    (hatt : ∀ x ∈ U, (bilevelArgminSet Y g x).Nonempty) :
    LipschitzOnWith L (bilevelValueFun Y g) U :=
  lipschitzOnWith_bilevelValueFun_of_lipschitzOnWith (fun y hy ↦
    LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ by
      simpa [dist_toLp_fst x₁ x₂ y] using
        hlip.dist_le_mul _ ⟨(x₁, y), ⟨hx₁, hy⟩, rfl⟩ _ ⟨(x₂, y), ⟨hx₂, hy⟩, rfl⟩) hatt

/-- First-coordinate projection `π_x(S) = (fun p ↦ (WithLp.ofLp p).1) '' S`. -/
def prodLpFstSet {E F : Type*} (S : Set (WithLp 2 (E × F))) : Set E :=
  (fun p ↦ (WithLp.ofLp p).1) '' S

/-- Membership characterization for the first-coordinate projection `prodLpFstSet S`. -/
theorem mem_prodLpFstSet_iff {E F : Type*} {S : Set (WithLp 2 (E × F))} {x : E} :
    x ∈ prodLpFstSet S ↔ ∃ y : F, WithLp.toLp 2 (x, y) ∈ S :=
  ⟨fun ⟨p, hp, hfst⟩ ↦ ⟨(WithLp.ofLp p).2, by
      rw [← hfst]; exact (WithLp.toLp_ofLp (p := 2) p).symm ▸ hp⟩,
    fun ⟨y, hy⟩ ↦ ⟨WithLp.toLp 2 (x, y), hy, rfl⟩⟩

/-- Monotonicity of `prodLpFstSet` with respect to set inclusion. -/
theorem prodLpFstSet_mono {E F : Type*} {S₁ S₂ : Set (WithLp 2 (E × F))} (h : S₁ ⊆ S₂) :
    prodLpFstSet S₁ ⊆ prodLpFstSet S₂ := image_mono h

end ValueFunAndProjection

/-! ### 2. Directional Derivatives, Clarke Regularity, Partial Clarke Calculus, and USC -/

section ClarkeRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Negation rule for `VariationalAnalysis.HasRightDirDerivAt`. -/
theorem HasRightDirDerivAt.neg {φ : E → ℝ} {x₀ d : E} {L : ℝ}
    (h : VariationalAnalysis.HasRightDirDerivAt φ x₀ d L) :
    VariationalAnalysis.HasRightDirDerivAt (-φ) x₀ d (-L) :=
  (Filter.Tendsto.neg h).congr fun t ↦ by simp only [Pi.neg_apply]; ring

/-- Addition rule for `VariationalAnalysis.HasRightDirDerivAt`. -/
theorem HasRightDirDerivAt.add {φ ψ : E → ℝ} {x₀ d : E} {L₁ L₂ : ℝ}
    (h₁ : VariationalAnalysis.HasRightDirDerivAt φ x₀ d L₁)
    (h₂ : VariationalAnalysis.HasRightDirDerivAt ψ x₀ d L₂) :
    VariationalAnalysis.HasRightDirDerivAt (φ + ψ) x₀ d (L₁ + L₂) :=
  (Filter.Tendsto.add h₁ h₂).congr fun t ↦ by simp only [Pi.add_apply]; ring

/-- Fréchet differentiability implies right directional differentiability in every direction. -/
theorem hasRightDirDerivAt_of_hasFDerivAt {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {x₀ : E}
    (hf : HasFDerivAt φ φ' x₀) (d : E) :
    VariationalAnalysis.HasRightDirDerivAt φ x₀ d (φ' d) :=
  VariationalAnalysis.hasGateauxDerivAt_real_iff.1
    (VariationalAnalysis.hasGateauxDerivAt_of_hasFDerivAt hf) d

/-- Lipschitz-guarded Clarke regularity of `φ : E → ℝ` at `x₀ : E`: `φ` satisfies
`VariationalAnalysis.IsLocallyLipschitzAt φ x₀` together with
`VariationalAnalysis.IsClarkeRegularAt φ x₀`. -/
def IsClarkeRegularAt (φ : E → ℝ) (x₀ : E) : Prop :=
  VariationalAnalysis.IsLocallyLipschitzAt φ x₀ ∧ VariationalAnalysis.IsClarkeRegularAt φ x₀

/-- Logical characterization of `Papers.arxiv_2401_17852.IsClarkeRegularAt`. -/
theorem isClarkeRegularAt_iff {φ : E → ℝ} {x₀ : E} :
    IsClarkeRegularAt φ x₀ ↔
      VariationalAnalysis.IsLocallyLipschitzAt φ x₀ ∧
        VariationalAnalysis.IsClarkeRegularAt φ x₀ :=
  Iff.rfl

/-- Clarke regularity at `x₀` implies local Lipschitz continuity at `x₀`. -/
theorem IsClarkeRegularAt.isLocallyLipschitzAt {φ : E → ℝ} {x₀ : E}
    (h : IsClarkeRegularAt φ x₀) : VariationalAnalysis.IsLocallyLipschitzAt φ x₀ := h.1

/-- A Clarke regular function at `x₀` has classical right directional derivative equal to
`(VariationalAnalysis.clarkeDirDeriv φ x₀ d).toReal` in every direction `d`. -/
theorem IsClarkeRegularAt.hasRightDirDerivAt_toReal {φ : E → ℝ} {x₀ : E}
    (h : IsClarkeRegularAt φ x₀) (d : E) :
    VariationalAnalysis.HasRightDirDerivAt φ x₀ d
      (VariationalAnalysis.clarkeDirDeriv φ x₀ d).toReal :=
  (VariationalAnalysis.isClarkeRegularAt_iff_hasRightDirDerivAt h.1).1 h.2 d

/-- For a Clarke regular function at `x₀`, `VariationalAnalysis.clarkeDirDeriv φ x₀ d` is finite
and equals the `EReal` coercion of its `.toReal` value. -/
theorem IsClarkeRegularAt.clarkeDirDeriv_eq_coe {φ : E → ℝ} {x₀ : E}
    (h : IsClarkeRegularAt φ x₀) (d : E) :
    VariationalAnalysis.clarkeDirDeriv φ x₀ d =
      ((VariationalAnalysis.clarkeDirDeriv φ x₀ d).toReal : EReal) :=
  let ⟨_, hK⟩ := h.1
  (hK.coe_toReal_clarkeDirDeriv d).symm

/-- Under `VariationalAnalysis.IsLocallyLipschitzAt φ x₀`, Clarke regularity is equivalent to the
classical right directional derivative equaling `(clarkeDirDeriv φ x₀ d).toReal` in every
direction. -/
theorem isClarkeRegularAt_iff_of_isLocallyLipschitzAt {φ : E → ℝ} {x₀ : E}
    (hφ : VariationalAnalysis.IsLocallyLipschitzAt φ x₀) :
    IsClarkeRegularAt φ x₀ ↔
      ∀ d : E, VariationalAnalysis.HasRightDirDerivAt φ x₀ d
        (VariationalAnalysis.clarkeDirDeriv φ x₀ d).toReal := by
  rw [isClarkeRegularAt_iff, and_iff_right hφ]
  exact VariationalAnalysis.isClarkeRegularAt_iff_hasRightDirDerivAt hφ

/-- Strict Fréchet differentiability implies Clarke regularity. -/
theorem isClarkeRegularAt_of_hasStrictFDerivAt {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {x₀ : E}
    (hf : HasStrictFDerivAt φ φ' x₀) : IsClarkeRegularAt φ x₀ := by
  obtain ⟨K, U, hU, hlip⟩ := hf.exists_lipschitzOnWith
  refine ⟨⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
    ⟨U, hU, hlip⟩⟩, ?_⟩
  exact (VariationalAnalysis.hasStrongDerivAt_of_hasStrictFDerivAt hf).isClarkeRegularAt

private lemma slice_limsup_le_clarkeDirDeriv (φ : E → ℝ) (x₀ d : E) :
    Filter.limsup (fun t : ℝ ↦ (((φ (x₀ + t • d) - φ x₀) / t : ℝ) : EReal)) (𝓝[>] 0) ≤
      VariationalAnalysis.clarkeDirDeriv φ x₀ d := by
  rw [VariationalAnalysis.clarkeDirDeriv_def]
  exact limsup_comp_le_of_tendsto (tendsto_const_nhds.prodMk tendsto_id)
    (fun p : E × ℝ ↦ (((φ (p.1 + p.2 • d) - φ p.1) / p.2 : ℝ) : EReal))

/-- Any right directional derivative `L` of a locally Lipschitz `φ` at `x₀` satisfies
`L ≤ (VariationalAnalysis.clarkeDirDeriv φ x₀ d).toReal`. -/
theorem HasRightDirDerivAt.le_toReal_clarkeDirDeriv {φ : E → ℝ} {x₀ d : E} {L : ℝ}
    (hlip : VariationalAnalysis.IsLocallyLipschitzAt φ x₀)
    (hd : VariationalAnalysis.HasRightDirDerivAt φ x₀ d L) :
    L ≤ (VariationalAnalysis.clarkeDirDeriv φ x₀ d).toReal := by
  rcases hlip with ⟨K, hK⟩
  have hle : (L : EReal) ≤ VariationalAnalysis.clarkeDirDeriv φ x₀ d :=
    ((continuous_coe_real_ereal.tendsto L).comp hd).limsup_eq.symm.le.trans
      (slice_limsup_le_clarkeDirDeriv φ x₀ d)
  rwa [← hK.coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff] at hle

/-- Perturbation invariance of `clarkeDirDeriv` under a strictly differentiable summand. -/
theorem clarkeDirDeriv_add_of_hasStrictFDerivAt {φ ψ : E → ℝ} {ψ' : E →L[ℝ] ℝ} {x₀ : E}
    (hφ : VariationalAnalysis.IsLocallyLipschitzAt φ x₀) (hψ : HasStrictFDerivAt ψ ψ' x₀) (d : E) :
    (VariationalAnalysis.clarkeDirDeriv (φ + ψ) x₀ d).toReal =
      (VariationalAnalysis.clarkeDirDeriv φ x₀ d).toReal + ψ' d := by
  obtain ⟨Kψ, Uψ, hUψ, hlipψ⟩ := hψ.exists_lipschitzOnWith
  have hψ_lip : VariationalAnalysis.IsLocallyLipschitzAt ψ x₀ :=
    ⟨Kψ, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨Uψ, hUψ, hlipψ⟩⟩
  have hle1 := VariationalAnalysis.toReal_clarkeDirDeriv_add_le_add hφ hψ_lip d
  rw [hψ.clarkeDirDeriv_eq d, EReal.toReal_coe] at hle1
  have hle2 := VariationalAnalysis.toReal_clarkeDirDeriv_add_le_add (hφ.add hψ_lip) hψ_lip.neg d
  rw [show φ + ψ + -ψ = φ by ext z; simp, hψ.neg.clarkeDirDeriv_eq d, neg_apply,
    EReal.toReal_coe] at hle2; linarith

/-- Adding a strictly differentiable function preserves `IsClarkeRegularAt`. -/
theorem IsClarkeRegularAt.add_of_hasStrictFDerivAt {φ ψ : E → ℝ} {ψ' : E →L[ℝ] ℝ} {x₀ : E}
    (hφ_lip : VariationalAnalysis.IsLocallyLipschitzAt φ x₀) (hφ_reg : IsClarkeRegularAt φ x₀)
    (hψ : HasStrictFDerivAt ψ ψ' x₀) : IsClarkeRegularAt (φ + ψ) x₀ := by
  obtain ⟨Kψ, Uψ, hUψ, hlipψ⟩ := hψ.exists_lipschitzOnWith
  have hψ_lip : VariationalAnalysis.IsLocallyLipschitzAt ψ x₀ :=
    ⟨Kψ, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨Uψ, hUψ, hlipψ⟩⟩
  refine (isClarkeRegularAt_iff_of_isLocallyLipschitzAt (hφ_lip.add hψ_lip)).2 fun d ↦ ?_
  rw [clarkeDirDeriv_add_of_hasStrictFDerivAt hφ_lip hψ d]
  exact HasRightDirDerivAt.add (hφ_reg.hasRightDirDerivAt_toReal d)
    (hasRightDirDerivAt_of_hasFDerivAt hψ.hasFDerivAt d)

/-- Secant upper bound on `(VariationalAnalysis.clarkeDirDeriv φ x₀ d).toReal` for a locally
Lipschitz convex continuous function on an open set `Ω`. -/
theorem toReal_clarkeDirDeriv_le_secant_of_convexOn_open {Ω : Set E} (hΩ : IsOpen Ω) {x₀ : E}
    (hx₀ : x₀ ∈ Ω) {K : ℝ} {φ : E → ℝ} (hlip : VariationalAnalysis.IsLocallyLipschitzWithAt K φ x₀)
    (hconv : ConvexOn ℝ Ω φ) (hcontOn : ContinuousOn φ Ω) {d : E} {t₀ : ℝ} (ht₀_pos : 0 < t₀)
    (ht₀Ω : x₀ + t₀ • d ∈ Ω) :
    (VariationalAnalysis.clarkeDirDeriv φ x₀ d).toReal ≤ (φ (x₀ + t₀ • d) - φ x₀) / t₀ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 := ContinuousWithinAt.continuousAt (hcontOn x₀ hx₀) (hΩ.mem_nhds hx₀)
  have h2 := ContinuousWithinAt.continuousAt (hcontOn _ ht₀Ω) (hΩ.mem_nhds ht₀Ω)
  have hshift : Continuous (fun z : E ↦ z + t₀ • d) := continuous_id.add continuous_const
  have hdiff_lim : Tendsto (fun z : E ↦ (φ (z + t₀ • d) - φ z) / t₀) (𝓝 x₀)
      (𝓝 ((φ (x₀ + t₀ • d) - φ x₀) / t₀)) :=
    ((h2.tendsto.comp (hshift.tendsto x₀)).sub h1.tendsto).div_const t₀
  have hnhds_z : ∀ᶠ z : E in 𝓝 x₀, z ∈ Ω ∧ z + t₀ • d ∈ Ω ∧
      (φ (z + t₀ • d) - φ z) / t₀ < (φ (x₀ + t₀ • d) - φ x₀) / t₀ + ε :=
    Filter.Eventually.and (hΩ.mem_nhds hx₀)
      (((hshift.tendsto x₀).eventually (hΩ.mem_nhds ht₀Ω)).and
        (hdiff_lim.eventually (Iio_mem_nhds (by linarith))))
  have hsup : VariationalAnalysis.clarkeDirDeriv φ x₀ d ≤
      (((φ (x₀ + t₀ • d) - φ x₀) / t₀ + ε : ℝ) : EReal) := by
    rw [VariationalAnalysis.clarkeDirDeriv_def]
    refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [prod_mem_prod hnhds_z (Ioo_mem_nhdsGT ht₀_pos)] with
      p ⟨⟨hzΩ, hztΩ, hlt⟩, ht0, htt₀⟩
    rw [EReal.coe_le_coe_iff, div_le_iff₀ ht0]
    have hcomb : p.1 + p.2 • d = (1 - p.2 / t₀) • p.1 + (p.2 / t₀) • (p.1 + t₀ • d) := by
      rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ ht₀_pos.ne']; abel
    have hcvx := hconv.2 hzΩ hztΩ (sub_nonneg.2 ((div_le_one ht₀_pos).2 htt₀.le))
      (div_nonneg ht0.le ht₀_pos.le) (sub_add_cancel 1 (p.2 / t₀))
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcvx
    calc φ (p.1 + p.2 • d) - φ p.1 ≤ (p.2 / t₀) * (φ (p.1 + t₀ • d) - φ p.1) := by linarith
      _ = ((φ (p.1 + t₀ • d) - φ p.1) / t₀) * p.2 := by ring
      _ ≤ ((φ (x₀ + t₀ • d) - φ x₀) / t₀ + ε) * p.2 := mul_le_mul_of_nonneg_right hlt.le ht0.le
  exact EReal.coe_le_coe_iff.1 ((hlip.coe_toReal_clarkeDirDeriv d).le.trans hsup)

/-- Convex functions on an open set `Ω` continuous at `x₀ ∈ Ω` are Clarke regular at `x₀`. -/
theorem isClarkeRegularAt_of_convexOn_of_continuousAt {Ω : Set E} (hΩ : IsOpen Ω) {x₀ : E}
    (hx₀ : x₀ ∈ Ω) {φ : E → ℝ} (hconv : ConvexOn ℝ Ω φ) (hcont : ContinuousAt φ x₀) :
    IsClarkeRegularAt φ x₀ := by
  have hex_cont : ∃ x ∈ Ω, ContinuousAt φ x := ⟨x₀, hx₀, hcont⟩
  have hlipOn : LocallyLipschitzOn Ω φ :=
    ((hconv.continuousOn_tfae hΩ ⟨x₀, hx₀⟩).out 3 1).mp hex_cont
  obtain ⟨K₀, U₀, hU₀_nhds, hK₀⟩ := hlipOn hx₀
  rw [nhdsWithin_eq_nhds.2 (hΩ.mem_nhds hx₀)] at hU₀_nhds
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt φ x₀ :=
    ⟨K₀, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U₀, hU₀_nhds, hK₀⟩⟩
  exact ⟨hlip, VariationalAnalysis.isClarkeRegularAt_of_convexOn hΩ hx₀ hconv hlip⟩

/-- In finite dimensions, any function convex on an open set `Ω` is Clarke regular on `Ω`. -/
theorem isClarkeRegularAt_of_convexOn [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {φ : E → ℝ} (hconv : ConvexOn ℝ Ω φ) : IsClarkeRegularAt φ x₀ := by
  have hc_on : ContinuousOn φ Ω := hΩ.interior_eq ▸ hconv.continuousOn_interior
  exact isClarkeRegularAt_of_convexOn_of_continuousAt hΩ hx₀ hconv
    (ContinuousWithinAt.continuousAt (hc_on x₀ hx₀) (hΩ.mem_nhds hx₀))

section NonLipschitzWitness

/-- Non-Lipschitz spike witness on `ℝ`: there exists a function `φ : ℝ → ℝ` (namely `x ^ 2` at
`x = (n + 1)⁻¹` and `0` elsewhere) having right directional derivative `0` at `0` in every
direction, `VariationalAnalysis.clarkeDirDeriv φ 0 1 = ⊤`, and `¬ IsClarkeRegularAt φ 0`. -/
theorem not_isClarkeRegularAt_of_nonLipschitz_spike :
    ∃ φ : ℝ → ℝ, (∀ d : ℝ, VariationalAnalysis.HasRightDirDerivAt φ 0 d 0) ∧
      VariationalAnalysis.clarkeDirDeriv φ 0 1 = ⊤ ∧ ¬ IsClarkeRegularAt φ 0 := by
  classical
  let φ : ℝ → ℝ := fun x ↦ if ∃ n : ℕ, x = ((n : ℝ) + 1)⁻¹ then x ^ 2 else 0
  refine ⟨φ, ?_⟩
  have hφ0 : φ 0 = 0 := by
    simp only [φ, ite_eq_right_iff]
    rintro ⟨n, hn⟩
    exact absurd hn.symm (inv_ne_zero (by positivity))
  have hφ_nonneg : ∀ x : ℝ, 0 ≤ φ x := fun x ↦ by
    dsimp only [φ]; split_ifs <;> positivity
  have hφ_le_sq : ∀ x : ℝ, φ x ≤ x ^ 2 := fun x ↦ by
    dsimp only [φ]; split_ifs
    · exact le_rfl
    · exact sq_nonneg x
  have hderiv : ∀ d : ℝ, VariationalAnalysis.HasRightDirDerivAt φ 0 d 0 := fun d ↦ by
    rw [VariationalAnalysis.hasRightDirDerivAt_iff]
    have hlow : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
    have hupp : Tendsto (fun t : ℝ ↦ t * d ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ht0.mul_const (d ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add, hφ0, sub_zero, smul_eq_mul]
      exact div_nonneg (hφ_nonneg (t * d)) ht.le
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add, hφ0, sub_zero, smul_eq_mul]
      calc φ (t * d) / t ≤ (t * d) ^ 2 / t :=
            div_le_div_of_nonneg_right (hφ_le_sq (t * d)) ht.le
        _ = t * d ^ 2 := by field_simp
  have htop : VariationalAnalysis.clarkeDirDeriv φ 0 1 = ⊤ := by
    rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq, sInf_eq_top]
    intro b hb
    change (∀ᶠ p : ℝ × ℝ in 𝓝 0 ×ˢ 𝓝[>] 0,
      (((φ (p.1 + p.2 • 1) - φ p.1) / p.2 : ℝ) : EReal) ≤ b) at hb
    induction b using EReal.rec with
    | bot =>
      exfalso
      rcases hb.exists with ⟨p, hp⟩
      exact absurd hp (not_le_of_gt (EReal.bot_lt_coe _))
    | top => rfl
    | coe M =>
      exfalso
      rw [Filter.eventually_prod_iff] at hb
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := hb
      obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1 hP
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hQ
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      let x : ℝ := ((n : ℝ) + 1)⁻¹
      have hx_lt_r : x < r := by simpa [x, one_div] using hn
      have hx_prev : ((n : ℝ) + 2)⁻¹ < x := by
        simpa [x] using inv_strictAnti₀ (by positivity) (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2)
      let M' : ℝ := max M 0 + 1
      have hM'_pos : 0 < M' := by positivity
      let t : ℝ := min (δ / 2) (min ((x - ((n : ℝ) + 2)⁻¹) / 2) (x ^ 2 / (2 * M')))
      have ht_pos : 0 < t :=
        lt_min (half_pos hδ) (lt_min (div_pos (sub_pos.2 hx_prev) (by norm_num)) (by positivity))
      have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have ht_lt_gap : t < x - ((n : ℝ) + 2)⁻¹ :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (sub_pos.2 hx_prev))
      have ht_lt_M' : t < x ^ 2 / M' := by
        have h1 : t ≤ (x ^ 2 / M') / 2 :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (by rw [div_div, mul_comm 2 M'])
        exact h1.trans_lt (half_lt_self (by positivity))
      have hxt_mem : P (x - t) := hr_sub <| by
        have hpos : 0 < x - t := by linarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hpos.le]
        linarith
      have ht_mem : Q t := hδ_sub ⟨by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]; exact ht_lt_δ, ht_pos⟩
      have hφ_xt : φ (x - t) = 0 := by
        simp only [φ, ite_eq_right_iff]
        rintro ⟨m, hm⟩
        exfalso
        have hm1 : ((n : ℝ) + 2)⁻¹ < ((m : ℝ) + 1)⁻¹ := hm ▸ (by linarith)
        have hm2 : ((m : ℝ) + 1)⁻¹ < ((n : ℝ) + 1)⁻¹ := hm ▸ (by linarith : x - t < x)
        rw [inv_lt_inv₀ (by positivity) (by positivity)] at hm1 hm2
        have hn1 : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (n : ℝ) + 1)
        have hn2 : n < m := by exact_mod_cast (by linarith : (n : ℝ) < (m : ℝ))
        omega
      have hφ_x : φ (x - t + t • 1) = x ^ 2 := by
        rw [smul_eq_mul, mul_one, sub_add_cancel]
        dsimp only [φ]; exact ite_eq_left_iff.2 fun h ↦ absurd ⟨n, rfl⟩ h
      have hbound := EReal.coe_le_coe_iff.1 (hPQ hxt_mem ht_mem)
      rw [hφ_x, hφ_xt, sub_zero] at hbound
      have hlt_M' : M' < x ^ 2 / t := (lt_div_iff₀ ht_pos).2 (by
        have := mul_lt_mul_of_pos_right ht_lt_M' hM'_pos
        rw [div_mul_cancel₀ _ hM'_pos.ne', mul_comm] at this; exact this)
      have hM_lt : M < M' := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
      linarith
  exact ⟨hderiv, htop, fun hreg ↦
    let ⟨_, hK⟩ := hreg.1
    hK.clarkeDirDeriv_ne_top 1 htop⟩

end NonLipschitzWitness

end ClarkeRegularity

section PartialClarkeDefs

/-- Partial Clarke generalized gradient `∂_x g(x, y)` with respect to the first variable. -/
def partialClarkeGradX {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : WithLp 2 (E × F) → ℝ) (x : E) (y : F) : Set E :=
  VariationalAnalysis.clarkeGradSubdiff (fun x' ↦ g (WithLp.toLp 2 (x', y))) x

/-- Membership characterization for the first-variable partial Clarke subdifferential
`partialClarkeGradX g x y`. -/
theorem mem_partialClarkeGradX_iff {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : WithLp 2 (E × F) → ℝ} {x ξ : E} {y : F} :
    ξ ∈ partialClarkeGradX g x y ↔
      ξ ∈ VariationalAnalysis.clarkeGradSubdiff (fun x' ↦ g (WithLp.toLp 2 (x', y))) x := Iff.rfl

/-- Partial Clarke generalized gradient `∂_y g(x, y)` with respect to the second variable. -/
def partialClarkeGradY {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : WithLp 2 (E × F) → ℝ) (x : E) (y : F) : Set F :=
  VariationalAnalysis.clarkeGradSubdiff (fun y' ↦ g (WithLp.toLp 2 (x, y'))) y

/-- Membership characterization for the second-variable partial Clarke subdifferential
`partialClarkeGradY g x y`. -/
theorem mem_partialClarkeGradY_iff {E F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {g : WithLp 2 (E × F) → ℝ} {x : E} {y η : F} :
    η ∈ partialClarkeGradY g x y ↔
      η ∈ VariationalAnalysis.clarkeGradSubdiff (fun y' ↦ g (WithLp.toLp 2 (x, y'))) y := Iff.rfl

end PartialClarkeDefs

section PartialClarkeAndUSC

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma hasStrictFDerivAt_half_mul_norm_sq_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ρ : ℝ) (x₀ : H) :
    HasStrictFDerivAt (fun x : H ↦ (ρ / 2) * ‖x‖ ^ 2) (innerSL ℝ (ρ • x₀)) x₀ := by
  convert (hasStrictFDerivAt_norm_sq x₀).const_mul (ρ / 2) using 1
  ext v; simp [innerSL_apply_apply]; ring

/-- Clarke generalized gradient of `u ↦ -f u + (ρ / 2) * ‖u‖ ^ 2` at `x`. -/
theorem clarkeGradSubdiff_neg_add_quad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (ρ : ℝ) (x : H) :
    VariationalAnalysis.clarkeGradSubdiff (fun u ↦ -f u + (ρ / 2) * ‖u‖ ^ 2) x =
      -VariationalAnalysis.clarkeGradSubdiff f x + {ρ • x} := by
  have hfn : (fun u : H ↦ -f u + (ρ / 2) * ‖u‖ ^ 2) = -f + fun u ↦ (ρ / 2) * ‖u‖ ^ 2 :=
    funext fun _ ↦ rfl
  rw [hfn, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
    (hasStrictFDerivAt_half_mul_norm_sq_local ρ x), VariationalAnalysis.clarkeGradSubdiff_neg]

private lemma clarkeDirDeriv_sliceX_le (g : WithLp 2 (E × F) → ℝ) (x₀ : E) (y₀ : F) (d : E) :
    VariationalAnalysis.clarkeDirDeriv (fun x' ↦ g (WithLp.toLp 2 (x', y₀))) x₀ d ≤
      VariationalAnalysis.clarkeDirDeriv g (WithLp.toLp 2 (x₀, y₀)) (WithLp.toLp 2 (d, 0)) := by
  rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
  have hcont : Continuous (fun x' : E ↦ WithLp.toLp 2 (x', y₀)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have htend : Tendsto (fun p : E × ℝ ↦ (WithLp.toLp 2 (p.1, y₀), p.2))
      (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 (WithLp.toLp 2 (x₀, y₀)) ×ˢ 𝓝[>] 0) :=
    ((hcont.tendsto x₀).comp tendsto_fst).prodMk tendsto_snd
  refine le_of_eq_of_le ?_ (limsup_comp_le_of_tendsto htend
    (fun q : WithLp 2 (E × F) × ℝ ↦
      (((g (q.1 + q.2 • WithLp.toLp 2 (d, 0)) - g q.1) / q.2 : ℝ) : EReal)))
  congr 1; ext ⟨x', t⟩
  rw [show WithLp.toLp 2 (x', y₀) + t • WithLp.toLp 2 (d, 0) = WithLp.toLp 2 (x' + t • d, y₀)
    from prodLp_ext (by simp) (by simp)]

/-- Hahn–Banach partial subdifferential inclusion (`Clarke` Prop. 2.3.16, standard Lean axioms):
if `g` is locally Lipschitz at `(x₀, y₀)`, then
`partialClarkeGradX g x₀ y₀ ⊆ prodLpFstSet (∂g(x₀, y₀))`. -/
theorem partialClarkeGradX_subset_prodLpFstSet_clarkeGradSubdiff [CompleteSpace E] [CompleteSpace F]
    {g : WithLp 2 (E × F) → ℝ} {x₀ : E} {y₀ : F}
    (hg : VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀))) :
    partialClarkeGradX g x₀ y₀ ⊆
      prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) := by
  intro ξ hξ; rcases hg with ⟨K, hK⟩
  set z₀ : WithLp 2 (E × F) := WithLp.toLp 2 (x₀, y₀)
  let e := (WithLp.linearEquiv 2 ℝ (E × F)).toLinearMap
  let sndMap : WithLp 2 (E × F) →ₗ[ℝ] F := (LinearMap.snd ℝ E F).comp e
  let fstMap : WithLp 2 (E × F) →ₗ[ℝ] E := (LinearMap.fst ℝ E F).comp e
  let V : Submodule ℝ (WithLp 2 (E × F)) := LinearMap.ker sndMap
  let f₀_raw : WithLp 2 (E × F) →ₗ[ℝ] ℝ := (innerSL ℝ ξ).toLinearMap.comp fstMap
  let f₀ : WithLp 2 (E × F) →ₗ.[ℝ] ℝ := ⟨V, f₀_raw.domRestrict V⟩
  let p : WithLp 2 (E × F) → ℝ := fun w ↦ (VariationalAnalysis.clarkeDirDeriv g z₀ w).toReal
  have hp_hmul : ∀ c : ℝ, 0 < c → ∀ w : WithLp 2 (E × F), p (c • w) = c * p w := fun c hc w ↦ by
    dsimp only [p]; rw [← EReal.coe_eq_coe_iff, hK.coe_toReal_clarkeDirDeriv, EReal.coe_mul,
      hK.coe_toReal_clarkeDirDeriv, VariationalAnalysis.clarkeDirDeriv_smul_right_of_pos g z₀ w hc]
  have hf₀_le : ∀ u : f₀.domain, f₀ u ≤ p u := by
    rintro ⟨u, hu⟩
    have hu_eq : u = WithLp.toLp 2 (u.fst, 0) := prodLp_ext rfl (LinearMap.mem_ker.1 hu)
    change ⟪ξ, u.fst⟫ ≤ (VariationalAnalysis.clarkeDirDeriv g z₀ u).toReal
    rw [← EReal.coe_le_coe_iff, hK.coe_toReal_clarkeDirDeriv, hu_eq]
    exact (hξ u.fst).trans (clarkeDirDeriv_sliceX_le g x₀ y₀ u.fst)
  obtain ⟨ℓ, hℓ_ext, hℓ_le⟩ := exists_extension_of_le_sublinear f₀ p hp_hmul
    (fun w₁ w₂ ↦ hK.toReal_clarkeDirDeriv_add_le w₁ w₂) hf₀_le
  let L : WithLp 2 (E × F) →L[ℝ] ℝ := ℓ.mkContinuous K fun w ↦ abs_le.2 ⟨by
    have h1 := hℓ_le (-w); rw [map_neg] at h1
    have h2 := hK.abs_toReal_clarkeDirDeriv_le (-w); rw [norm_neg] at h2
    linarith [le_abs_self (p (-w))],
    (hℓ_le w).trans ((le_abs_self (p w)).trans (hK.abs_toReal_clarkeDirDeriv_le w))⟩
  let ζ : WithLp 2 (E × F) := (InnerProductSpace.toDual ℝ (WithLp 2 (E × F))).symm L
  have hζ_mem : ζ ∈ VariationalAnalysis.clarkeGradSubdiff g z₀ := by
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff, VariationalAnalysis.mem_clarkeSubdiff_iff]
    intro w
    rw [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply,
      ← hK.coe_toReal_clarkeDirDeriv w, EReal.coe_le_coe_iff]
    exact hℓ_le w
  have hζ_fst : ζ.fst = ξ := ext_inner_right ℝ fun d ↦ by
    have hdV : WithLp.toLp 2 (d, 0) ∈ V := by simp [V, sndMap, e]
    have hL : ⟪ζ, WithLp.toLp 2 (d, 0)⟫ = L (WithLp.toLp 2 (d, 0)) := by simp [ζ]
    rw [WithLp.prod_inner_apply] at hL
    simpa [L, f₀, f₀_raw, fstMap, e] using hL.trans (hℓ_ext ⟨WithLp.toLp 2 (d, 0), hdV⟩)
  have hζ_eq : WithLp.toLp 2 (ξ, ζ.snd) = ζ := prodLp_ext hζ_fst.symm rfl
  exact mem_prodLpFstSet_iff.2 ⟨ζ.snd, by rwa [hζ_eq]⟩

/-- Any vector `ξ` supporting `φ` locally near `x₀` belongs to
`VariationalAnalysis.clarkeGradSubdiff φ x₀`. -/
theorem mem_clarkeGradSubdiff_of_local_subgradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} {x₀ ξ : H} {U : Set H} (hU : U ∈ 𝓝 x₀)
    (hsub : ∀ x ∈ U, φ x₀ + ⟪ξ, x - x₀⟫ ≤ φ x) :
    ξ ∈ VariationalAnalysis.clarkeGradSubdiff φ x₀ := by
  intro d
  have hline : Tendsto (fun t : ℝ ↦ x₀ + t • d) (𝓝[>] 0) (𝓝 x₀) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := x₀)).add (ht0.smul_const d)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (⟪ξ, d⟫ : EReal) ≤ (((φ (x₀ + t • d) - φ x₀) / t : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin, hline.eventually hU] with t ht htU
    rw [EReal.coe_le_coe_iff, le_div_iff₀ ht]
    have h := hsub (x₀ + t • d) htU
    rw [add_sub_cancel_left, real_inner_smul_right, mul_comm] at h; linarith
  exact (ereal_le_limsup_of_eventually_le hev).trans (slice_limsup_le_clarkeDirDeriv φ x₀ d)

/-- Partial Clarke subdifferential projection under `x`-convexity (`Clarke` Prop. 2.5.3). -/
theorem prodLpFstSet_clarkeGradSubdiff_subset_partialClarkeGradX_of_convexOn
    {g : WithLp 2 (E × F) → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω) {y₀ : F}
    (hg : VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)))
    (hconv : ∀ᶠ y in 𝓝 y₀, ConvexOn ℝ Ω (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) ⊆
      partialClarkeGradX g x₀ y₀ := by
  intro ξ hξ; obtain ⟨η, hζη⟩ := mem_prodLpFstSet_iff.1 hξ
  obtain ⟨K, hK⟩ := hg; set z₀ := WithLp.toLp 2 (x₀, y₀)
  have hcont_x₀ : ContinuousAt g z₀ := hK.continuousAt
  obtain ⟨hK_nn, W, hW_nhds, hW_lip⟩ := hK
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.1 hW_nhds
  refine mem_clarkeGradSubdiff_of_local_subgradient
    (Metric.ball_mem_nhds x₀ (lt_min hr₁_pos (half_pos hr₂_pos))) fun x' hx' ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hx'_W : Metric.ball (WithLp.toLp 2 (x', y₀)) (r₂ / 2) ⊆ W := fun z hz ↦ hr₂_sub <| by
    rw [Metric.mem_ball] at hz hx' ⊢
    linarith [dist_triangle z (WithLp.toLp 2 (x', y₀)) z₀,
      dist_toLp_fst x' x₀ y₀, hx'.trans_le (min_le_right r₁ (r₂ / 2))]
  have hlip_x' : VariationalAnalysis.IsLocallyLipschitzWithAt K g (WithLp.toLp 2 (x', y₀)) :=
    ⟨hK_nn, W, Filter.mem_of_superset (Metric.ball_mem_nhds _ (half_pos hr₂_pos)) hx'_W, hW_lip⟩
  let shift : WithLp 2 (E × F) → WithLp 2 (E × F) := fun z ↦ z + WithLp.toLp 2 (x' - x₀, 0)
  have hshift_lim : Tendsto shift (𝓝 z₀) (𝓝 (WithLp.toLp 2 (x', y₀))) := by
    have heq : shift z₀ = WithLp.toLp 2 (x', y₀) :=
      prodLp_ext (by simp [shift, z₀]) (by simp [shift, z₀])
    exact heq ▸ (continuous_id.add continuous_const).tendsto z₀
  have hdiff_lim : Tendsto (fun z ↦ g (shift z) - g z) (𝓝 z₀)
      (𝓝 (g (WithLp.toLp 2 (x', y₀)) - g z₀)) :=
    (hlip_x'.continuousAt.tendsto.comp hshift_lim).sub hcont_x₀.tendsto
  have hfst : Tendsto (fun z : WithLp 2 (E × F) ↦ z.fst) (𝓝 z₀) (𝓝 x₀) :=
    ((ContinuousLinearMap.fst ℝ E F).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous).tendsto z₀
  have hsnd : Tendsto (fun z : WithLp 2 (E × F) ↦ z.snd) (𝓝 z₀) (𝓝 y₀) :=
    ((ContinuousLinearMap.snd ℝ E F).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous).tendsto z₀
  have h2 : Tendsto (fun z : WithLp 2 (E × F) ↦ z.fst + (x' - x₀)) (𝓝 z₀) (𝓝 x') := by
    simpa [add_sub_cancel] using hfst.add (tendsto_const_nhds (x := x' - x₀))
  have hz_nhds : ∀ᶠ z : WithLp 2 (E × F) in 𝓝 z₀, z.fst ∈ Ω ∧ z.fst + (x' - x₀) ∈ Ω ∧
      ConvexOn ℝ Ω (fun u ↦ g (WithLp.toLp 2 (u, z.snd))) ∧
      g (shift z) - g z < g (WithLp.toLp 2 (x', y₀)) - g z₀ + ε :=
    (hfst.eventually (hΩ.mem_nhds hx₀)).and
      ((h2.eventually (hΩ.mem_nhds (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hx')))).and
        ((hsnd.eventually hconv).and (hdiff_lim.eventually (Iio_mem_nhds (by linarith)))))
  have hsup : VariationalAnalysis.clarkeDirDeriv g z₀ (WithLp.toLp 2 (x' - x₀, 0)) ≤
      ((g (WithLp.toLp 2 (x', y₀)) - g z₀ + ε : ℝ) : EReal) := by
    rw [VariationalAnalysis.clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [prod_mem_prod hz_nhds (Ioo_mem_nhdsGT zero_lt_one)] with
      p ⟨⟨hz1, hz2, hz3, hz4⟩, ht0, ht1⟩
    rw [EReal.coe_le_coe_iff, div_le_iff₀ ht0]
    have hp1 : p.1 = WithLp.toLp 2 (p.1.fst, p.1.snd) := prodLp_ext rfl rfl
    have hp_step : p.1 + p.2 • WithLp.toLp 2 (x' - x₀, 0) =
        WithLp.toLp 2 ((1 - p.2) • p.1.fst + p.2 • (p.1.fst + (x' - x₀)), p.1.snd) :=
      prodLp_ext (by simp [sub_smul, smul_add]; abel) (by simp)
    have hshift_z : shift p.1 = WithLp.toLp 2 (p.1.fst + (x' - x₀), p.1.snd) :=
      prodLp_ext (by simp [shift]) (by simp [shift])
    have hcvx := hz3.2 hz1 hz2 (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 p.2)
    dsimp only at hcvx
    rw [← hp_step, smul_eq_mul, smul_eq_mul, ← hshift_z, ← hp1] at hcvx
    nlinarith [mul_lt_mul_of_pos_right hz4 ht0]
  have hinner := EReal.coe_le_coe_iff.1 ((hζη (WithLp.toLp 2 (x' - x₀, 0))).trans hsup)
  rw [innerSL_apply_apply, WithLp.prod_inner_apply] at hinner
  simp only [inner_zero_right, add_zero] at hinner; linarith

private lemma hasStrictFDerivAt_fst_norm_sq (ρ : ℝ) (x₀ : E) (y₀ : F) :
    HasStrictFDerivAt (fun p : WithLp 2 (E × F) ↦ (ρ / 2) * ‖p.fst‖ ^ 2)
      (innerSL ℝ (WithLp.toLp 2 (ρ • x₀, 0))) (WithLp.toLp 2 (x₀, y₀)) := by
  let fstCLM : WithLp 2 (E × F) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E F).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap
  have hcomp := (hasStrictFDerivAt_half_mul_norm_sq_local ρ x₀).comp
    (WithLp.toLp 2 (x₀, y₀)) fstCLM.hasStrictFDerivAt
  have heq : (innerSL ℝ (ρ • x₀)).comp fstCLM = innerSL ℝ (WithLp.toLp 2 (ρ • x₀, 0)) := by
    ext w
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply,
      WithLp.prod_inner_apply]; simp [fstCLM]
  rwa [heq] at hcomp

/-- Partial Clarke subdifferential projection under `ρ`-weak concavity in `x`
(`Clarke` Prop. 2.5.3). -/
theorem prodLpFstSet_clarkeGradSubdiff_subset_partialClarkeGradX_of_isWeaklyConcaveOn
    {g : WithLp 2 (E × F) → ℝ} {ρ : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    {y₀ : F} (hg : VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)))
    (hwc : ∀ᶠ y in 𝓝 y₀,
      NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) ⊆
      partialClarkeGradX g x₀ y₀ := by
  intro ξ hξ; obtain ⟨η, hζη⟩ := mem_prodLpFstSet_iff.1 hξ
  let q : WithLp 2 (E × F) → ℝ := fun p ↦ (ρ / 2) * ‖p.fst‖ ^ 2
  have hq_strict := hasStrictFDerivAt_fst_norm_sq ρ x₀ y₀
  obtain ⟨Kq, Uq, hUq, hlipq⟩ := hq_strict.exists_lipschitzOnWith
  have hghat_lip : VariationalAnalysis.IsLocallyLipschitzAt (-g + q) (WithLp.toLp 2 (x₀, y₀)) :=
    hg.neg.add ⟨Kq, Kq.coe_nonneg, Uq, hUq, fun a ha b hb ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using hlipq.dist_le_mul a ha b hb⟩
  have hneg_eq : -WithLp.toLp 2 (-ξ, -η) = WithLp.toLp 2 (ξ, η) :=
    prodLp_ext (by simp) (by simp)
  have hmem_neg : WithLp.toLp 2 (-ξ, -η) ∈
      VariationalAnalysis.clarkeGradSubdiff (-g) (WithLp.toLp 2 (x₀, y₀)) := by
    rw [VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg]; rwa [hneg_eq]
  have hmem_hat : WithLp.toLp 2 (-ξ + ρ • x₀, -η) ∈
      VariationalAnalysis.clarkeGradSubdiff (-g + q) (WithLp.toLp 2 (x₀, y₀)) := by
    rw [VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hq_strict]
    exact ⟨WithLp.toLp 2 (-ξ, -η), hmem_neg, _, rfl, prodLp_ext (by simp) (by simp)⟩
  have hconv_hat : ∀ᶠ y in 𝓝 y₀, ConvexOn ℝ Ω (fun x ↦ (-g + q) (WithLp.toLp 2 (x, y))) :=
    hwc.mono fun y hy ↦ by
      simpa [q, Pi.add_apply, Pi.neg_apply] using NonsmoothOptimization.isWeaklyConcaveOn_iff.1 hy
  have hpart := prodLpFstSet_clarkeGradSubdiff_subset_partialClarkeGradX_of_convexOn hΩ hx₀
    hghat_lip hconv_hat (mem_prodLpFstSet_iff.2 ⟨-η, hmem_hat⟩)
  rw [mem_partialClarkeGradX_iff, show (fun x' ↦ (-g + q) (WithLp.toLp 2 (x', y₀))) =
      fun x' ↦ -g (WithLp.toLp 2 (x', y₀)) + (ρ / 2) * ‖x'‖ ^ 2 from funext fun _ ↦ rfl,
    clarkeGradSubdiff_neg_add_quad] at hpart
  rcases hpart with ⟨u, hu, _, rfl, heq⟩
  exact Set.neg_mem_neg.1 ((add_right_cancel heq) ▸ hu)

/-- Exact singleton projection of `clarkeGradSubdiff g (x₀, y₀)` when `x ↦ g (x, y)` has a jointly
continuous partial gradient near `(x₀, y₀)` (proved via 1D Mean Value Theorem). -/
theorem prodLpFstSet_clarkeGradSubdiff_eq_singleton_of_hasGradientAt
    [CompleteSpace E] [CompleteSpace F]
    {g : WithLp 2 (E × F) → ℝ} {gx : E → F → E} {x₀ : E} {y₀ : F}
    (hg : VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)))
    (hgrad : ∀ᶠ p : E × F in 𝓝 (x₀, y₀),
      HasGradientAt (fun x ↦ g (WithLp.toLp 2 (x, p.2))) (gx p.1 p.2) p.1)
    (hgx_cont : ContinuousAt (fun p : E × F ↦ gx p.1 p.2) (x₀, y₀)) :
    prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) =
      {gx x₀ y₀} := by
  have hsub : prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) ⊆
      {gx x₀ y₀} := by
    intro ξ hξ; obtain ⟨η, hζη⟩ := mem_prodLpFstSet_iff.1 hξ; rw [mem_singleton_iff]
    suffices hall : ∀ d : E, ⟪ξ - gx x₀ y₀, d⟫ ≤ 0 from
      sub_eq_zero.1 (real_inner_self_nonpos.1 (hall (ξ - gx x₀ y₀)))
    intro d
    suffices hle : ∀ ε > (0 : ℝ), ⟪ξ, d⟫ ≤ ⟪gx x₀ y₀, d⟫ + ε * ‖d‖ by
      have h0 : ⟪ξ, d⟫ ≤ ⟪gx x₀ y₀, d⟫ := le_of_forall_pos_le_add fun ε hε ↦ by
        have h1 := hle (ε / (‖d‖ + 1)) (by positivity)
        have h2 : ε / (‖d‖ + 1) * ‖d‖ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg d]
        linarith
      rw [inner_sub_left]; linarith
    intro ε hε
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1
      (hgrad.and (hgx_cont.eventually (Metric.ball_mem_nhds (gx x₀ y₀) hε)))
    have hz_ball : ∀ᶠ z : WithLp 2 (E × F) in 𝓝 (WithLp.toLp 2 (x₀, y₀)),
        (z.fst, z.snd) ∈ Metric.ball (x₀, y₀) (r / 2) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous.tendsto _).eventually
        (Metric.ball_mem_nhds (x₀, y₀) (half_pos hr_pos))
    have ht_small : ∀ᶠ t : ℝ in 𝓝[>] 0, t < (r / 2) / (‖d‖ + 1) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (r / 2) / (‖d‖ + 1)))
        fun _ ht ↦ ht.2
    have hsup : VariationalAnalysis.clarkeDirDeriv g (WithLp.toLp 2 (x₀, y₀))
        (WithLp.toLp 2 (d, 0)) ≤ ((⟪gx x₀ y₀, d⟫ + ε * ‖d‖ : ℝ) : EReal) := by
      rw [VariationalAnalysis.clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le ?_
      filter_upwards [prod_mem_prod hz_ball ht_small,
        prod_mem_prod univ_mem self_mem_nhdsWithin] with p ⟨hpz, hpt⟩ ⟨_, ht0⟩
      rw [EReal.coe_le_coe_iff]
      set x := p.1.fst; set y := p.1.snd
      have hpz' : (x, y) ∈ Metric.ball (x₀, y₀) (r / 2) := hpz
      have hp1 : p.1 = WithLp.toLp 2 (x, y) := prodLp_ext rfl rfl
      have hp_step : p.1 + p.2 • WithLp.toLp 2 (d, 0) = WithLp.toLp 2 (x + p.2 • d, y) :=
        prodLp_ext (by simp [x]) (by simp [y])
      have hseg : ∀ s ∈ Icc (0 : ℝ) p.2, (x + s • d, y) ∈ Metric.ball (x₀, y₀) r := fun s hs ↦ by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hpz' ⊢
        refine ⟨?_, hpz'.2.trans (half_lt_self hr_pos)⟩
        have hsd : ‖s • d‖ < r / 2 := by
          rw [norm_smul, Real.norm_of_nonneg hs.1]
          have h2 : p.2 * ‖d‖ < r / 2 := by
            have := mul_lt_mul_of_pos_left hpt (show 0 < ‖d‖ + 1 by positivity)
            rw [mul_div_cancel₀ _ (by positivity)] at this; nlinarith [norm_nonneg d, ht0.le]
          exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg d)).trans_lt h2
        linarith [dist_triangle (x + s • d) x x₀,
          show dist (x + s • d) x = ‖s • d‖ by rw [dist_eq_norm, add_sub_cancel_left]]
      have hderiv : ∀ s ∈ Icc (0 : ℝ) p.2, HasDerivAt
          (fun τ : ℝ ↦ g (WithLp.toLp 2 (x + τ • d, y))) ⟪gx (x + s • d) y, d⟫ s := fun s hs ↦ by
        have hgs := (hr_ball (hseg s hs)).1.hasFDerivAt
        have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • d) d s := by
          simpa using ((hasDerivAt_id s).smul_const d).const_add x
        have hcomp := hgs.comp_hasDerivAt s hline
        dsimp only [Function.comp_def] at hcomp
        simpa [InnerProductSpace.toDual_apply_apply] using hcomp
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun τ : ℝ ↦ g (WithLp.toLp 2 (x + τ • d, y))) (fun τ : ℝ ↦ ⟪gx (x + τ • d) y, d⟫) ht0
        (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
      rw [zero_smul, add_zero, sub_zero] at hslope; rw [hp_step, hp1, ← hslope]
      have hnorm : ‖gx (x + c • d) y - gx x₀ y₀‖ < ε := by
        simpa [dist_eq_norm] using (hr_ball (hseg c (Ioo_subset_Icc_self hc))).2
      have hcs := real_inner_le_norm (gx (x + c • d) y - gx x₀ y₀) d
      rw [inner_sub_left] at hcs; linarith [mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg d)]
    have hinner := EReal.coe_le_coe_iff.1 ((hζη (WithLp.toLp 2 (d, 0))).trans hsup)
    rw [innerSL_apply_apply, WithLp.prod_inner_apply] at hinner; simpa using hinner
  obtain ⟨ζ, hζ⟩ := hg.nonempty_clarkeGradSubdiff
  have hne : (prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g
      (WithLp.toLp 2 (x₀, y₀)))).Nonempty := ⟨ζ.fst, ⟨ζ, hζ, rfl⟩⟩
  exact (Set.Nonempty.subset_singleton_iff hne).1 hsub

end PartialClarkeAndUSC

end Papers.arxiv_2401_17852
