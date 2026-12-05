module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Phuoc Hai, Felipe Lara, Boris S.
   Mordukhovich, "Regular Subgradients of Marginal Functions with Applications to Calculus and
   Bilevel Programming", arXiv:2405.20737, https://arxiv.org/abs/2405.20737. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.20737/README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2405_20737.AsplundIntersection
public import Papers.arxiv_2405_20737.EpigraphBridges

import PaperLib.Optimization.VariationalAnalysis.AsplundSumRule
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Inequality-Constraint Normals, BCQ, Strict Differentiability, and MFCQ in Asplund Spaces

This module develops the remaining Asplund-space generalized differential calculus needed for
Section 6 of Le Phuoc Hai, Felipe Lara, and Boris S. Mordukhovich, *Regular Subgradients of
Marginal Functions with Applications to Calculus and Bilevel Programming* (`arXiv:2405.20737`),
under standard Lean axioms:

1. **Nonemptiness of `mordukhovichSubdiffReal` for locally Lipschitz functions**
   (`nonempty_mordukhovichSubdiffReal_of_lipschitzOnWith`).
2. **Inequality-system normals under BCQ (`[Mor2006, Theorems 3.8 and 3.86]`)**: active index
   set `activeSet`, Basic Constraint Qualification `SatisfiesBCQ`, and the limiting normal-cone
   representation `mem_mordukhovichNormalCone_iInter_le_zero_of_bcq` (and product form
   `mem_mordukhovichNormalCone_iInter_le_zero_of_bcq_prod` via `prodDual`).
3. **Strict differentiability and `MFCQ ↔ BCQ`**: collapse of `mordukhovichSubdiffReal` to the
   strict Fréchet derivative (`mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt`),
   Mangasarian–Fromovitz Constraint Qualification `SatisfiesMFCQ`, and the equivalence
   `satisfiesBCQ_iff_satisfiesMFCQ_of_hasStrictFDerivAt`.

## Main declarations

- `Papers.«arxiv-2405.20737».prodDual`
- `Papers.«arxiv-2405.20737».nonempty_mordukhovichSubdiffReal_of_lipschitzOnWith`
- `Papers.«arxiv-2405.20737».activeSet`, `Papers.«arxiv-2405.20737».SatisfiesBCQ`
- `Papers.«arxiv-2405.20737».mem_mordukhovichNormalCone_iInter_le_zero_of_bcq`
- `Papers.«arxiv-2405.20737».mem_mordukhovichNormalCone_iInter_le_zero_of_bcq_prod`
- `Papers.«arxiv-2405.20737».mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt`
- `Papers.«arxiv-2405.20737».SatisfiesMFCQ`
- `Papers.«arxiv-2405.20737».satisfiesBCQ_iff_satisfiesMFCQ_of_hasStrictFDerivAt`

## Source correspondence

- Section 6, Lemma 6.5 (limiting normals to inequality constraints): `activeSet`, `SatisfiesBCQ`,
  `mem_mordukhovichNormalCone_iInter_le_zero_of_bcq`,
  `mem_mordukhovichNormalCone_iInter_le_zero_of_bcq_prod`.
- Section 6, Corollary 6.9 (strictly differentiable constraints and MFCQ):
  `mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt`, `SatisfiesMFCQ`,
  `satisfiesBCQ_iff_satisfiesMFCQ_of_hasStrictFDerivAt`.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal Pointwise

namespace Papers.arxiv_2405_20737

section InequalityConstraints

/-- Paired continuous linear functional `(x, y) ↦ ξ x + η y` on `E × F`. -/
noncomputable def prodDual {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (ξ : StrongDual ℝ E) (η : StrongDual ℝ F) :
    StrongDual ℝ (E × F) :=
  ξ.comp (ContinuousLinearMap.fst ℝ E F) + η.comp (ContinuousLinearMap.snd ℝ E F)

theorem prodDual_def {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (ξ : StrongDual ℝ E) (η : StrongDual ℝ F) :
    prodDual ξ η =
      ξ.comp (ContinuousLinearMap.fst ℝ E F) + η.comp (ContinuousLinearMap.snd ℝ E F) := rfl

@[simp, grind =]
theorem prodDual_apply {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (ξ : StrongDual ℝ E) (η : StrongDual ℝ F)
    (p : E × F) : prodDual ξ η p = ξ p.1 + η p.2 := rfl

private lemma prodDual_eq_self {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (ζ : StrongDual ℝ (E × F)) :
    prodDual (ζ.comp (ContinuousLinearMap.inl ℝ E F)) (ζ.comp (ContinuousLinearMap.inr ℝ E F)) =
      ζ := by
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
  conv_rhs => rw [show (x, y) = (x, (0 : F)) + ((0 : E), y) by ext <;> simp]
  simp only [prodDual_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, map_add]

private lemma opNorm_le_of_le_mul_norm' {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : StrongDual ℝ E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : E, ξ v ≤ C * ‖v‖) : ‖ξ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have h' := h (-v); rw [ξ.map_neg, norm_neg] at h'; linarith, h v⟩

private lemma lowerSemicontinuousAt_coe_ereal_calc {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {x : α} (hf : LowerSemicontinuousAt f x) :
    LowerSemicontinuousAt (fun y ↦ (f y : EReal)) x := fun a ha ↦ by
  cases a using EReal.rec with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact False.elim (not_top_lt ha)
  | coe a₀ =>
    exact (hf a₀ (EReal.coe_lt_coe_iff.1 ha)).mono fun _ hy ↦ EReal.coe_lt_coe_iff.2 hy

private lemma norm_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ = 1 :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ by
      by_cases hk : k = j <;> simp [hk])
    (le_trans (by simp) (norm_le_pi_norm (Pi.single j (1 : ℝ) : ι → ℝ) j))

private lemma norm_zero_single_one {Z : Type*} [SeminormedAddCommGroup Z]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    ‖((0 : Z), (Pi.single j (1 : ℝ) : ι → ℝ))‖ = 1 := by
  change max ‖(0 : Z)‖ ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ = 1
  rw [norm_zero, norm_single_one j, max_eq_right zero_le_one]

private lemma tendsto_finset_sum_zero {α : Type*} (S : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ S, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ a ∈ S, f a n) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Active constraint index set `I(zBar) = {i | g i zBar = 0}`. -/
noncomputable def activeSet {Z : Type*} {ι : Type*} [Fintype ι]
    (g : ι → Z → ℝ) (zBar : Z) : Finset ι :=
  by classical exact Finset.univ.filter (fun i ↦ g i zBar = 0)

theorem activeSet_def {Z : Type*} {ι : Type*} [Fintype ι] (g : ι → Z → ℝ) (zBar : Z) :
    activeSet g zBar = by classical exact Finset.univ.filter (fun i ↦ g i zBar = 0) := rfl

@[simp, grind =]
theorem mem_activeSet_iff {Z : Type*} {ι : Type*} [Fintype ι]
    {g : ι → Z → ℝ} {zBar : Z} {i : ι} :
    i ∈ activeSet g zBar ↔ g i zBar = 0 := by
  classical simp [activeSet_def]

/-- Basic Constraint Qualification (BCQ) for a finite inequality system `g i z ≤ 0` at `zBar`:
the only nonnegative linear combination of active-constraint limiting subgradients summing to `0`
is the trivial one. -/
def SatisfiesBCQ {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type*} [Fintype ι] (g : ι → Z → ℝ) (zBar : Z) : Prop :=
  ∀ (lam : ι → ℝ) (xStar : ι → StrongDual ℝ Z),
    (∀ i ∈ activeSet g zBar,
      0 ≤ lam i ∧ xStar i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) zBar) →
    (∑ i ∈ activeSet g zBar, lam i • xStar i = 0) →
    ∀ i ∈ activeSet g zBar, lam i = 0

theorem satisfiesBCQ_def {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type*} [Fintype ι] (g : ι → Z → ℝ) (zBar : Z) :
    SatisfiesBCQ g zBar =
      ∀ (lam : ι → ℝ) (xStar : ι → StrongDual ℝ Z),
        (∀ i ∈ activeSet g zBar,
          0 ≤ lam i ∧ xStar i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) zBar) →
        (∑ i ∈ activeSet g zBar, lam i • xStar i = 0) →
        ∀ i ∈ activeSet g zBar, lam i = 0 := rfl

@[simp, grind =]
theorem satisfiesBCQ_iff {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type*} [Fintype ι] {g : ι → Z → ℝ} {zBar : Z} :
    SatisfiesBCQ g zBar ↔
      ∀ (lam : ι → ℝ) (xStar : ι → StrongDual ℝ Z),
        (∀ i ∈ activeSet g zBar,
          0 ≤ lam i ∧ xStar i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) zBar) →
        (∑ i ∈ activeSet g zBar, lam i • xStar i = 0) →
        ∀ i ∈ activeSet g zBar, lam i = 0 := Iff.rfl

/-- Every locally Lipschitz real-valued function on a real Banach Asplund space has nonempty
Mordukhovich limiting subdifferential at `xBar`. -/
theorem nonempty_mordukhovichSubdiffReal_of_lipschitzOnWith
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (hZ : VariationalAnalysis.IsAsplundSpace Z) {f : Z → ℝ} {K : ℝ≥0} {s : Set Z} {xBar : Z}
    (hs : s ∈ 𝓝 xBar) (hLip : LipschitzOnWith K f s) :
    (VariationalAnalysis.mordukhovichSubdiffReal f xBar).Nonempty := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (interior_mem_nhds.2 hs)
  let r₀ : ℝ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr
  have hs₀ : Metric.closedBall xBar r₀ ⊆ s := fun z hz ↦
    interior_subset (hball (lt_of_le_of_lt hz (half_lt_self hr)))
  let φ : Z × ℝ → ℝ := fun p ↦ p.2 + ((K : ℝ) + 1) * ‖p.1 - xBar‖
  have hLip_φ : LipschitzOnWith (1 + ⟨(K : ℝ) + 1, by positivity⟩) φ Set.univ :=
    (LipschitzWith.of_dist_le_mul (K := 1 + ⟨(K : ℝ) + 1, by positivity⟩) fun p q ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      have h1 : |p.2 - q.2| ≤ ‖p - q‖ := by
        simpa [Real.norm_eq_abs] using norm_snd_le (p - q)
      have h2 : |((K : ℝ) + 1) * ‖p.1 - xBar‖ - ((K : ℝ) + 1) * ‖q.1 - xBar‖| ≤
          ((K : ℝ) + 1) * ‖p - q‖ := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          ((abs_norm_sub_norm_le (p.1 - xBar) (q.1 - xBar)).trans <|
            (le_of_eq (by rw [sub_sub_sub_cancel_right]; rfl)).trans (norm_fst_le (p - q)))
          (by positivity)
      have hsub : φ p - φ q = (p.2 - q.2) + (((K : ℝ) + 1) * ‖p.1 - xBar‖ -
          ((K : ℝ) + 1) * ‖q.1 - xBar‖) := by dsimp [φ]; ring
      rw [hsub]
      refine (abs_add_le _ _).trans ?_
      change _ ≤ (1 + ((K : ℝ) + 1)) * ‖p - q‖
      linarith).lipschitzOnWith
  let Ω : Set (Z × ℝ) := {p | p.1 ∈ Metric.closedBall xBar r₀ ∧ f p.1 ≤ p.2}
  have hf_cont : ContinuousOn f (Metric.closedBall xBar r₀) :=
    (hLip.mono hs₀).continuousOn
  have hΩ_cl : IsClosed Ω := by
    have h1 : IsClosed (Prod.fst ⁻¹' Metric.closedBall xBar r₀ : Set (Z × ℝ)) :=
      Metric.isClosed_closedBall.preimage continuous_fst
    have h2 : ContinuousOn (fun p : Z × ℝ ↦ (f p.1, p.2))
        (Prod.fst ⁻¹' Metric.closedBall xBar r₀) :=
      (hf_cont.comp continuousOn_fst (fun _ h ↦ h)).prodMk continuousOn_snd
    rw [show Ω = {p : Z × ℝ | p.1 ∈ Metric.closedBall xBar r₀ ∧
        (fun p : Z × ℝ ↦ (f p.1, p.2)) p ∈ {q : ℝ × ℝ | q.1 ≤ q.2}} from rfl]
    exact h2.preimage_isClosed_of_isClosed h1 OrderClosedTopology.isClosed_le'
  have hxBar_mem : (xBar, f xBar) ∈ Ω :=
    ⟨Metric.mem_closedBall_self hr₀.le, le_rfl⟩
  have hmin : IsLocalMinOn φ Ω (xBar, f xBar) :=
    eventually_nhdsWithin_iff.2 <| Filter.Eventually.of_forall fun p hp ↦ by
      have h1 := hLip.dist_le_mul p.1 (hs₀ hp.1) xBar (hs₀ (Metric.mem_closedBall_self hr₀.le))
      rw [Real.dist_eq, dist_eq_norm] at h1
      have h2 := (abs_le.1 h1).1
      dsimp [φ]; simp only [sub_self, norm_zero, mul_zero, add_zero]
      linarith [hp.2, norm_nonneg (p.1 - xBar)]
  have hsum := VariationalAnalysis.zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone
    (VariationalAnalysis.isAsplundSpace_prod_real hZ) hxBar_mem hmin
    (Eventually.of_forall fun _ ↦
      (hLip_φ.continuousOn.continuousAt Filter.univ_mem).lowerSemicontinuousAt)
    ⟨1, zero_lt_one, hΩ_cl.inter Metric.isClosed_closedBall⟩
    (Or.inl (VariationalAnalysis.isSNECAtReal_of_lipschitzOnWith Filter.univ_mem hLip_φ))
    fun ξ hξ _ ↦ Set.mem_singleton_iff.1
      (VariationalAnalysis.singularSubdiffReal_subset_singleton_zero_of_lipschitzOnWith
        Filter.univ_mem hLip_φ hξ)
  obtain ⟨ζ, hζ_sub, η, hη_norm, hsum0⟩ := Set.mem_add.1 hsum
  have hη_eq : η = -ζ := eq_neg_of_add_eq_zero_right hsum0
  rw [hη_eq] at hη_norm
  have hζ_snd : ζ (0, 1) = 1 := by
    rcases VariationalAnalysis.mem_mordukhovichSubdiffReal_iff.1 hζ_sub with
      ⟨u, ε, θ, _, hε, _, _, hmem, hweak⟩
    have hev : ∀ n, |(θ n) (0, 1) - 1| ≤ ε n := fun n ↦ le_of_forall_pos_le_add fun σ hσ ↦ by
      have h_nhds := (VariationalAnalysis.mem_analyticEpsSubdiff_coe_iff.1 (hmem n)).2 (σ / 2)
        (by positivity)
      obtain ⟨δ, hδ, hball_n⟩ := Metric.eventually_nhds_iff.1 h_nhds
      let t := δ / 2; have ht : 0 < t := half_pos hδ
      have htest1 := hball_n (y := ((u n).1, (u n).2 + t)) (by
        change max (dist (u n).1 (u n).1) (dist ((u n).2 + t) (u n).2) < δ
        rw [dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht.le,
          max_eq_right ht.le]; exact half_lt_self hδ)
      have htest2 := hball_n (y := ((u n).1, (u n).2 - t)) (by
        change max (dist (u n).1 (u n).1) (dist ((u n).2 - t) (u n).2) < δ
        rw [dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg ht.le,
          max_eq_right ht.le]; exact half_lt_self hδ)
      have hd1 : ((u n).1, (u n).2 + t) - u n = t • ((0 : Z), (1 : ℝ)) := by ext <;> simp
      have hd2 : ((u n).1, (u n).2 - t) - u n = (-t) • ((0 : Z), (1 : ℝ)) := by ext <;> simp
      have hn1 : ‖((u n).1, (u n).2 + t) - u n‖ = t := by
        rw [hd1, norm_smul, Real.norm_of_nonneg ht.le,
          show ‖((0 : Z), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]
      have hn2 : ‖((u n).1, (u n).2 - t) - u n‖ = t := by
        rw [hd2, norm_smul, norm_neg, Real.norm_of_nonneg ht.le,
          show ‖((0 : Z), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]
      rw [hn1, hd1, map_smul, smul_eq_mul] at htest1
      rw [hn2, hd2, map_smul, smul_eq_mul] at htest2
      have hφ1 : φ ((u n).1, (u n).2 + t) - φ (u n) = t := by dsimp [φ]; ring
      have hφ2 : φ ((u n).1, (u n).2 - t) - φ (u n) = -t := by dsimp [φ]; ring
      have hb1 : 1 - (θ n) (0, 1) ≤ ε n + σ / 2 := by
        have : t * (1 - (θ n) (0, 1)) ≤ t * (ε n + σ / 2) := by linarith
        exact le_of_mul_le_mul_left this ht
      have hb2 : (θ n) (0, 1) - 1 ≤ ε n + σ / 2 := by
        have : t * ((θ n) (0, 1) - 1) ≤ t * (ε n + σ / 2) := by linarith
        exact le_of_mul_le_mul_left this ht
      exact (abs_sub_le_iff.2 ⟨hb2, hb1⟩).trans (by linarith)
    have h0 : Tendsto (fun n ↦ |(θ n) (0, 1) - 1|) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) hev hε
    have hweak0 : Tendsto (fun n ↦ (θ n) (0, 1)) atTop (𝓝 (ζ (0, 1))) :=
      ((WeakDual.eval_continuous ((0 : Z), (1 : ℝ))).tendsto (WeakDual.toStrongDual.symm ζ)).comp
        hweak
    have h1 := (hweak0.sub_const (1 : ℝ)).abs
    exact sub_eq_zero.1 (abs_eq_zero.1 (tendsto_nhds_unique h1 h0))
  let ξ : StrongDual ℝ Z := -ζ.comp (ContinuousLinearMap.inl ℝ Z ℝ)
  have hneg_ζ : -ζ = VariationalAnalysis.epigraphLinear ξ := by
    refine ContinuousLinearMap.ext fun ⟨z, t⟩ ↦ ?_
    have h0 : (z, t) = (z, (0 : ℝ)) + t • ((0 : Z), (1 : ℝ)) := by ext <;> simp
    have hlhs : (-ζ) (z, t) = -ζ (z, 0) - t := by
      change -(ζ (z, t)) = -ζ (z, 0) - t
      rw [h0, map_add, map_smul, smul_eq_mul, hζ_snd]; ring
    rw [hlhs]
    simp only [ξ, VariationalAnalysis.epigraphLinear_apply, FunLike.coe_neg, Pi.neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rw [hneg_ζ] at hη_norm
  have hΩ_sub : Ω =ᶠ[𝓝 (xBar, f xBar)]
      VariationalAnalysis.epigraphSet (fun z : Z ↦ (f z : EReal)) := by
    filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds xBar hr₀) Filter.univ_mem] with
      ⟨z, t⟩ hz
    exact ⟨fun h ↦ EReal.coe_le_coe_iff.2 h.2,
      fun h ↦ ⟨Metric.ball_subset_closedBall hz.1, EReal.coe_le_coe_iff.1 h⟩⟩
  rw [VariationalAnalysis.mordukhovichNormalCone_eq_of_eventuallyEq_nhds hΩ_sub] at hη_norm
  have hf_lsc : ∀ᶠ z in 𝓝 xBar, LowerSemicontinuousAt (fun w : Z ↦ (f w : EReal)) z :=
    Filter.Eventually.mono (interior_mem_nhds.2 hs) fun z hz ↦
      lowerSemicontinuousAt_coe_ereal_calc <|
        (hLip.continuousOn.continuousAt
          (Filter.mem_of_superset (isOpen_interior.mem_nhds hz)
            interior_subset)).lowerSemicontinuousAt
  refine ⟨ξ, ?_⟩
  rw [VariationalAnalysis.mordukhovichSubdiffReal_def]
  exact (mem_mordukhovichSubdiff_iff_epigraphSet_normal (fun _ ↦ EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) hf_lsc).2 (by simpa using hη_norm)

private lemma epigraph_coord_isSNCAt {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type*} [Fintype ι] (i : ι) {g : Z → ℝ} {zBar : Z}
    {K : ℝ≥0} {s : Set Z} (hs : s ∈ 𝓝 zBar) (hLip : LipschitzOnWith K g s)
    {tBar : ι → ℝ} (htBar : g zBar ≤ tBar i) :
    VariationalAnalysis.IsSNCAt {p : Z × (ι → ℝ) | g p.1 ≤ p.2 i} (zBar, tBar) := by
  classical
  rw [VariationalAnalysis.isSNCAt_iff]
  refine ⟨htBar, fun u ε η hε0 hε huE hu hmem hweak ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (interior_mem_nhds.2 hs)
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds (zBar, tBar) (half_pos hr)))
  have heval0 : ∀ q : Z × (ι → ℝ), Tendsto (fun n ↦ η n q) atTop (𝓝 0) := fun q ↦
    ((WeakDual.eval_continuous q).tendsto (0 : WeakDual ℝ (Z × (ι → ℝ)))).comp hweak
  let c : ℕ → ℝ := fun n ↦ -(η n) (0, Pi.single i (1 : ℝ))
  have hc_tend : Tendsto c atTop (𝓝 0) := by
    simpa only [c, neg_zero] using (heval0 (0, Pi.single i (1 : ℝ))).neg
  have hη_snd : Tendsto (fun n ↦ ‖(η n).comp (ContinuousLinearMap.inr ℝ Z (ι → ℝ))‖) atTop
      (𝓝 0) := by
    have h_ev : ∀ j : ι, Tendsto (fun n ↦ |(η n) (0, Pi.single j (1 : ℝ))|) atTop (𝓝 0) :=
      fun j ↦ by simpa only [abs_zero] using (heval0 (0, Pi.single j (1 : ℝ))).abs
    have h_bd : ∀ n, ‖(η n).comp (ContinuousLinearMap.inr ℝ Z (ι → ℝ))‖ ≤
        ∑ j : ι, |(η n) (0, Pi.single j (1 : ℝ))| := fun n ↦
      ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun t ↦ by
        have ht : t = ∑ j : ι, t j • Pi.single j (1 : ℝ) := by
          ext k
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have h_eq : ((η n).comp (ContinuousLinearMap.inr ℝ Z (ι → ℝ))) t =
            ∑ j : ι, t j * (η n) (0, Pi.single j (1 : ℝ)) := by
          conv_lhs => rw [ht, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
              smul_eq_mul]
        rw [Real.norm_eq_abs, h_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ j : ι, |t j * (η n) (0, Pi.single j (1 : ℝ))|)
            ≤ ∑ j : ι, |(η n) (0, Pi.single j (1 : ℝ))| * ‖t‖ :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, mul_comm |t j|]
                exact mul_le_mul_of_nonneg_left (norm_le_pi_norm t j) (abs_nonneg _)
          _ = (∑ j : ι, |(η n) (0, Pi.single j (1 : ℝ))|) * ‖t‖ := (Finset.sum_mul _ _ _).symm
    exact squeeze_zero (fun _ ↦ norm_nonneg _) h_bd
      (tendsto_finset_sum_zero Finset.univ fun j _ ↦ h_ev j)
  have hη_fst : Tendsto (fun n ↦ ‖(η n).comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ))‖) atTop
      (𝓝 0) := by
    have hbd : ∀ n ≥ N₀, ‖(η n).comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ))‖ ≤
        |c n| * (K : ℝ) + ε n * max 1 (K : ℝ) := fun n hn ↦ by
      refine opNorm_le_of_le_mul_norm' (by
        have := hε0 n
        have : 0 ≤ max (1 : ℝ) (K : ℝ) := le_trans zero_le_one (le_max_left 1 _)
        positivity) fun v ↦ le_of_forall_pos_le_add fun τ hτ ↦ ?_
      by_cases hv : v = 0
      · subst hv
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, norm_zero,
          mul_zero, zero_add]
        have h0 : η n (0, 0) = 0 := map_zero (η n)
        linarith
      · have hpos_v : 0 < ‖v‖ := norm_pos_iff.2 hv
        have hmax_pos : 0 < max (1 : ℝ) (K : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
        obtain ⟨δ, hδ, hball_n⟩ := (VariationalAnalysis.mem_epsNormalSet_iff_exists_pos.1
          (hmem n)).2.2 (τ / (max 1 (K : ℝ) * ‖v‖)) (div_pos hτ (by positivity))
        have hdist_z : dist (u n).1 zBar < r / 2 := (le_max_left _ _).trans_lt (hN₀ n hn)
        let α := min (δ / (2 * max 1 (K : ℝ) * ‖v‖)) (r / (4 * ‖v‖))
        have hα : 0 < α := lt_min (div_pos hδ (by positivity)) (div_pos hr (by positivity))
        let z := (u n).1 + α • v
        have hz_nrm : ‖z - (u n).1‖ = α * ‖v‖ := by
          rw [show z - (u n).1 = α • v by simp [z], norm_smul, Real.norm_of_nonneg hα.le]
        have hz_s : z ∈ s := by
          have hz_dist : dist z zBar < r := by
            have htri := dist_triangle z (u n).1 zBar
            have hd1 : dist z (u n).1 = α * ‖v‖ := by rw [dist_eq_norm, hz_nrm]
            have hα2 : α * ‖v‖ ≤ r / 4 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
              (norm_nonneg v)).trans_eq (by field_simp [hpos_v.ne'])
            linarith
          exact interior_subset (hball hz_dist)
        have hun_s : (u n).1 ∈ s :=
          interior_subset (hball (lt_trans hdist_z (half_lt_self hr)))
        let t := Function.update (u n).2 i ((u n).2 i + (g z - g (u n).1))
        have hzt_mem : (z, t) ∈ {p : Z × (ι → ℝ) | g p.1 ≤ p.2 i} := by
          change g z ≤ Function.update (u n).2 i ((u n).2 i + (g z - g (u n).1)) i
          rw [Function.update_self]
          linarith [show g (u n).1 ≤ (u n).2 i from huE n]
        have h_lip_z : |g z - g (u n).1| ≤ (K : ℝ) * ‖z - (u n).1‖ := by
          have := hLip.dist_le_mul z hz_s (u n).1 hun_s
          rwa [Real.dist_eq, dist_eq_norm] at this
        have ht_sub : t - (u n).2 = (g z - g (u n).1) • Pi.single i (1 : ℝ) := by
          ext j; by_cases hj : j = i
          · subst hj; simp [t]
          · simp [t, hj]
        have hq_norm : ‖(z, t) - u n‖ ≤ max 1 (K : ℝ) * ‖z - (u n).1‖ := by
          change max ‖z - (u n).1‖ ‖t - (u n).2‖ ≤ _
          refine max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 _)) ?_
          rw [ht_sub, norm_smul, Real.norm_eq_abs, norm_single_one i, mul_one]
          exact h_lip_z.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))
        have htest := hball_n (z, t) hzt_mem (hq_norm.trans_lt <| by
          have hα1 : α ≤ δ / (2 * max 1 (K : ℝ) * ‖v‖) := min_le_left _ _
          calc max 1 (K : ℝ) * ‖z - (u n).1‖ = max 1 (K : ℝ) * α * ‖v‖ := by rw [hz_nrm]; ring
            _ ≤ max 1 (K : ℝ) * (δ / (2 * max 1 (K : ℝ) * ‖v‖)) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα1 hmax_pos.le)
                  (norm_nonneg v)
            _ = δ / 2 := by field_simp [hmax_pos.ne', hpos_v.ne']
            _ < δ := half_lt_self hδ)
        have hev : η n ((z, t) - u n) = α * ((η n) (v, 0)) - (g z - g (u n).1) * c n := by
          have hsub : (z, t) - u n = α • (v, (0 : ι → ℝ)) +
              (g z - g (u n).1) • ((0 : Z), Pi.single i (1 : ℝ)) := by
            refine Prod.ext (by simp [z]) ?_
            change t - (u n).2 = α • (0 : ι → ℝ) + (g z - g (u n).1) • Pi.single i (1 : ℝ)
            rw [smul_zero, zero_add, ht_sub]
          rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          dsimp [c]; ring
        have hcn : (g z - g (u n).1) * c n ≤ |c n| * (K : ℝ) * (α * ‖v‖) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, mul_comm |g z - g (u n).1| |c n|, ← hz_nrm, mul_assoc]
          exact mul_le_mul_of_nonneg_left h_lip_z (abs_nonneg _)
        have hrhs : (ε n + τ / (max 1 (K : ℝ) * ‖v‖)) * ‖(z, t) - u n‖ ≤
            α * ((ε n * max 1 (K : ℝ)) * ‖v‖ + τ) := by
          calc (ε n + τ / (max 1 (K : ℝ) * ‖v‖)) * ‖(z, t) - u n‖
              ≤ (ε n + τ / (max 1 (K : ℝ) * ‖v‖)) * (max 1 (K : ℝ) * (α * ‖v‖)) :=
                mul_le_mul_of_nonneg_left (hz_nrm ▸ hq_norm) (by have := hε0 n; positivity)
            _ = α * ((ε n * max 1 (K : ℝ)) * ‖v‖ + τ) := by
                field_simp [hmax_pos.ne', hpos_v.ne']
        have h1 : α * (((η n).comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ))) v) ≤
            α * ((|c n| * (K : ℝ) + ε n * max 1 (K : ℝ)) * ‖v‖ + τ) := by
          change α * (η n) (v, 0) ≤ _
          linarith
        exact le_of_mul_le_mul_left h1 hα
    rw [← tendsto_add_atTop_iff_nat N₀]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ hbd (m + N₀) (Nat.le_add_left N₀ m)) ?_
    have h1 := ((hc_tend.abs.mul_const (K : ℝ)).add (hε.mul_const (max 1 (K : ℝ)))).comp
      (tendsto_add_atTop_nat N₀)
    simpa [Function.comp_def] using h1
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hη_fst.add hη_snd)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨z, t⟩ ↦ ?_
  have hev : η n (z, t) = ((η n).comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ))) z +
      ((η n).comp (ContinuousLinearMap.inr ℝ Z (ι → ℝ))) t := by
    rw [show (z, t) = (z, (0 : ι → ℝ)) + ((0 : Z), t) by ext <;> simp, map_add]; rfl
  rw [hev]
  have h1 : |((η n).comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ))) z| ≤
      ‖(η n).comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ))‖ * ‖(z, t)‖ :=
    (Real.norm_eq_abs _ ▸ ((η n).comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ))).le_opNorm z).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (z, t)) (norm_nonneg _))
  have h2 : |((η n).comp (ContinuousLinearMap.inr ℝ Z (ι → ℝ))) t| ≤
      ‖(η n).comp (ContinuousLinearMap.inr ℝ Z (ι → ℝ))‖ * ‖(z, t)‖ :=
    (Real.norm_eq_abs _ ▸ ((η n).comp (ContinuousLinearMap.inr ℝ Z (ι → ℝ))).le_opNorm t).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le (z, t)) (norm_nonneg _))
  exact (Real.norm_eq_abs _ ▸ abs_add_le _ _).trans (by nlinarith)

private lemma mem_mordukhovichNormalCone_iInter_le_zero_of_bcq_aux
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (hZ : VariationalAnalysis.IsAsplundSpace Z)
    {ι : Type*} [Fintype ι]
    {g : ι → Z → ℝ} {zBar : Z}
    (hg_mem : ∀ i : ι, g i zBar ≤ 0)
    (hg_lip : ∀ i : ι, ∃ (K : ℝ≥0) (s : Set Z), s ∈ 𝓝 zBar ∧ LipschitzOnWith K (g i) s)
    (hbcq : SatisfiesBCQ g zBar)
    (T : Finset ι)
    {ζ : StrongDual ℝ (Z × (ι → ℝ))}
    (hζ : ζ ∈ VariationalAnalysis.mordukhovichNormalCone
      ((⋂ i ∈ T, {p : Z × (ι → ℝ) | g i p.1 ≤ p.2 i}) ∩
        (Set.univ ×ˢ {t : ι → ℝ | ∀ i, t i ≤ 0})) (zBar, (0 : ι → ℝ))) :
    ∃ (lam : ι → ℝ) (xStar : ι → StrongDual ℝ Z),
      (∀ i ∈ T, 0 ≤ lam i ∧ (i ∉ activeSet g zBar → lam i = 0) ∧
        xStar i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) zBar) ∧
      ζ.comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ)) = ∑ i ∈ T, lam i • xStar i := by
  classical
  have hsub_ne : ∀ i : ι, (VariationalAnalysis.mordukhovichSubdiffReal (g i) zBar).Nonempty :=
    fun i ↦ by
      obtain ⟨K, s, hs, hLip⟩ := hg_lip i
      exact nonempty_mordukhovichSubdiffReal_of_lipschitzOnWith hZ hs hLip
  choose x₀ hx₀ using hsub_ne
  let E : ι → Set (Z × (ι → ℝ)) := fun i ↦ {p | g i p.1 ≤ p.2 i}
  let D0 : Set (Z × (ι → ℝ)) := Set.univ ×ˢ {t : ι → ℝ | ∀ i, t i ≤ 0}
  let pBar : Z × (ι → ℝ) := (zBar, 0)
  have hE_cl : ∀ i : ι, ∃ r > (0 : ℝ), IsClosed (E i ∩ Metric.closedBall pBar r) := fun i ↦ by
    obtain ⟨K, s, hs, hLip⟩ := hg_lip i
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (interior_mem_nhds.2 hs)
    let r₀ : ℝ := r / 2
    have hr₀ : 0 < r₀ := half_pos hr
    have hs₀ : Metric.closedBall zBar r₀ ⊆ s := fun z hz ↦
      interior_subset (hball (lt_of_le_of_lt hz (half_lt_self hr)))
    have hg_cont : ContinuousOn (g i) (Metric.closedBall zBar r₀) :=
      (hLip.mono hs₀).continuousOn
    refine ⟨r₀, hr₀, ?_⟩
    have h_eq : E i ∩ Metric.closedBall pBar r₀ =
        {p : Z × (ι → ℝ) | p ∈ Metric.closedBall pBar r₀ ∧ g i p.1 ≤ p.2 i} :=
      Set.ext fun p ↦ and_comm
    rw [h_eq]
    have hsub_cl : IsClosed (Metric.closedBall pBar r₀) := Metric.isClosed_closedBall
    have hmap_cont : ContinuousOn (fun p : Z × (ι → ℝ) ↦ (g i p.1, p.2 i))
        (Metric.closedBall pBar r₀) := by
      have h1 : ContinuousOn (fun p : Z × (ι → ℝ) ↦ g i p.1) (Metric.closedBall pBar r₀) :=
        hg_cont.comp continuousOn_fst fun p hp ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm] at hp ⊢
          exact (norm_fst_le (p - pBar)).trans hp
      have h2 : ContinuousOn (fun p : Z × (ι → ℝ) ↦ p.2 i) (Metric.closedBall pBar r₀) :=
        ((continuous_apply i).comp continuous_snd).continuousOn
      exact h1.prodMk h2
    exact hmap_cont.preimage_isClosed_of_isClosed hsub_cl OrderClosedTopology.isClosed_le'
  have hE_snc : ∀ i : ι, VariationalAnalysis.IsSNCAt (E i) pBar := fun i ↦ by
    obtain ⟨K, s, hs, hLip⟩ := hg_lip i
    exact epigraph_coord_isSNCAt i hs hLip (hg_mem i)
  have hE_normal : ∀ (i : ι) (θ : StrongDual ℝ (Z × (ι → ℝ))),
      θ ∈ VariationalAnalysis.mordukhovichNormalCone (E i) pBar →
      (g i zBar < 0 → θ = 0) ∧
      (∃ (lam : ℝ) (xStar : StrongDual ℝ Z), 0 ≤ lam ∧
        xStar ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) zBar ∧
        θ.comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ)) = lam • xStar ∧
        θ.comp (ContinuousLinearMap.inr ℝ Z (ι → ℝ)) = (-lam) • ContinuousLinearMap.proj i) := by
    intro i θ hθ
    rcases VariationalAnalysis.mem_mordukhovichNormalCone_iff.1 hθ with
      ⟨_, u, ε, η, hε0, hε, huE, hu, hmem, hweak⟩
    have hη_other : ∀ n (j : ι), j ≠ i → |η n (0, Pi.single j (1 : ℝ))| ≤ ε n := fun n j hj ↦ by
      refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := (VariationalAnalysis.mem_epsNormalSet_iff_exists_pos.1
        (hmem n)).2.2 (τ / 2) (half_pos hτ)
      let sgn : ℝ := if 0 ≤ η n (0, Pi.single j (1 : ℝ)) then 1 else -1
      let s : ℝ := (δ / 2) * sgn
      have hs_abs : |s| = δ / 2 := by
        dsimp [s, sgn]; rw [abs_mul, abs_of_pos (half_pos hδ)]; split_ifs <;> simp
      let q : Z × (ι → ℝ) := ((u n).1, (u n).2 + s • Pi.single j (1 : ℝ))
      have hq_mem : q ∈ E i := by
        change g i (u n).1 ≤ (u n).2 i + s * (Pi.single j (1 : ℝ) : ι → ℝ) i
        rw [Pi.single_eq_of_ne hj.symm, mul_zero, add_zero]
        exact huE n
      have hq_sub : q - u n = s • ((0 : Z), (Pi.single j (1 : ℝ) : ι → ℝ)) := by
        ext <;> simp [q]
      have hq_nrm : ‖q - u n‖ = |s| := by
        rw [hq_sub, norm_smul, Real.norm_eq_abs, norm_zero_single_one j, mul_one]
      have htest := hball q hq_mem (by rw [hq_nrm, hs_abs]; exact half_lt_self hδ)
      rw [hq_nrm, hq_sub, map_smul, smul_eq_mul] at htest
      have h_eq : s * η n (0, Pi.single j (1 : ℝ)) =
          (δ / 2) * |η n (0, Pi.single j (1 : ℝ))| := by
        dsimp [s, sgn]; split_ifs with h
        · rw [abs_of_nonneg h, mul_one]
        · rw [abs_of_neg (lt_of_not_ge h)]; ring
      rw [h_eq, hs_abs] at htest
      have h1 : (δ / 2) * |η n (0, Pi.single j (1 : ℝ))| ≤ (δ / 2) * (ε n + τ / 2) := by
        linarith
      exact (le_of_mul_le_mul_left h1 (half_pos hδ)).trans (by linarith)
    have hη_i : ∀ n, η n (0, Pi.single i (1 : ℝ)) ≤ ε n := fun n ↦ by
      refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := (VariationalAnalysis.mem_epsNormalSet_iff_exists_pos.1
        (hmem n)).2.2 (τ / 2) (half_pos hτ)
      let s : ℝ := δ / 2
      have hs_pos : 0 < s := half_pos hδ
      let q : Z × (ι → ℝ) := ((u n).1, (u n).2 + s • Pi.single i (1 : ℝ))
      have hq_mem : q ∈ E i := by
        change g i (u n).1 ≤ (u n).2 i + s * (Pi.single i (1 : ℝ) : ι → ℝ) i
        rw [Pi.single_eq_same, mul_one]
        linarith [show g i (u n).1 ≤ (u n).2 i from huE n]
      have hq_sub : q - u n = s • ((0 : Z), (Pi.single i (1 : ℝ) : ι → ℝ)) := by
        ext <;> simp [q]
      have hq_nrm : ‖q - u n‖ = s := by
        rw [hq_sub, norm_smul, Real.norm_of_nonneg hs_pos.le, norm_zero_single_one i, mul_one]
      have htest := hball q hq_mem (by rw [hq_nrm]; exact half_lt_self hδ)
      rw [hq_nrm, hq_sub, map_smul, smul_eq_mul] at htest
      have h1 : s * η n (0, Pi.single i (1 : ℝ)) ≤ s * (ε n + τ / 2) := by linarith
      exact (le_of_mul_le_mul_left h1 hs_pos).trans (by linarith)
    have heval : ∀ q : Z × (ι → ℝ), Tendsto (fun n ↦ η n q) atTop (𝓝 (θ q)) :=
      tendsto_iff_forall_eval_tendsto_topDualPairing.1 hweak
    have hθ_other : ∀ j : ι, j ≠ i → θ (0, Pi.single j (1 : ℝ)) = 0 := fun j hj ↦ by
      have h0 : Tendsto (fun n ↦ |η n (0, Pi.single j (1 : ℝ))|) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ hη_other n j hj) hε
      exact abs_eq_zero.1 (tendsto_nhds_unique (heval (0, Pi.single j (1 : ℝ))).abs h0)
    have hθ_i_le : θ (0, Pi.single i (1 : ℝ)) ≤ 0 :=
      le_of_tendsto_of_tendsto (heval (0, Pi.single i (1 : ℝ))) hε (Eventually.of_forall hη_i)
    let lam : ℝ := -θ (0, Pi.single i (1 : ℝ))
    have hlam_nn : 0 ≤ lam := by dsimp [lam]; linarith
    have hθ_snd : θ.comp (ContinuousLinearMap.inr ℝ Z (ι → ℝ)) =
        (-lam) • ContinuousLinearMap.proj i :=
      ContinuousLinearMap.ext fun t ↦ by
        have ht : t = ∑ j : ι, t j • Pi.single j (1 : ℝ) := by
          ext k
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have h_eq : (θ.comp (ContinuousLinearMap.inr ℝ Z (ι → ℝ))) t =
            ∑ j : ι, t j * θ (0, Pi.single j (1 : ℝ)) := by
          conv_lhs => rw [ht, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
              smul_eq_mul]
        rw [h_eq, Finset.sum_eq_single i
          (fun j _ hj ↦ by rw [hθ_other j hj, mul_zero])
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
        simp only [lam, neg_neg, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul, mul_comm]
    obtain ⟨K, s, hs, hLip⟩ := hg_lip i
    have hg_lsc : ∀ᶠ z in 𝓝 zBar, LowerSemicontinuousAt (fun w : Z ↦ (g i w : EReal)) z :=
      Filter.Eventually.mono (interior_mem_nhds.2 hs) fun z hz ↦
        lowerSemicontinuousAt_coe_ereal_calc <|
          (hLip.continuousOn.continuousAt
            (Filter.mem_of_superset (isOpen_interior.mem_nhds hz)
              interior_subset)).lowerSemicontinuousAt
    have hneg_if_lt : g i zBar < 0 → θ = 0 := fun hg_lt ↦ by
      have hnhds_E : E i ∈ 𝓝 pBar := by
        have hcont : ContinuousAt (fun p : Z × (ι → ℝ) ↦ g i p.1 - p.2 i) pBar :=
          ((hLip.continuousOn.continuousAt hs).comp continuous_fst.continuousAt).sub
            ((continuous_apply i).continuousAt.comp continuous_snd.continuousAt)
        have hlt : g i pBar.1 - pBar.2 i < 0 := by simpa [pBar] using hg_lt
        filter_upwards [hcont.eventually (Iio_mem_nhds hlt)] with p hp
        change g i p.1 ≤ p.2 i; linarith
      obtain ⟨N₀, hN₀⟩ :=
        eventually_atTop.1 (hu.eventually (interior_mem_nhds.2 hnhds_E))
      have hη0 : ∀ n ≥ N₀, ‖η n‖ ≤ ε n := fun n hn ↦
        opNorm_le_of_le_mul_norm' (hε0 n) fun d ↦ le_of_forall_pos_le_add fun τ hτ ↦ by
          by_cases hd : d = 0
          · subst hd
            simp only [norm_zero, mul_zero, zero_add]
            have h0 : η n 0 = 0 := map_zero (η n)
            linarith
          · have hpos_d : 0 < ‖d‖ := norm_pos_iff.2 hd
            obtain ⟨δ, hδ, hball⟩ := (VariationalAnalysis.mem_epsNormalSet_iff_exists_pos.1
              (hmem n)).2.2 (τ / ‖d‖) (div_pos hτ hpos_d)
            obtain ⟨r, hr, hrball⟩ :=
              Metric.eventually_nhds_iff.1 (isOpen_interior.mem_nhds (hN₀ n hn))
            let α := min (δ / (2 * ‖d‖)) (r / (2 * ‖d‖))
            have hα : 0 < α := lt_min (div_pos hδ (by positivity)) (div_pos hr (by positivity))
            have hdist : dist (u n + α • d) (u n) < r := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα.le]
              exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg d)).trans_lt <|
                by field_simp [hpos_d.ne']; linarith
            have hmem_p : u n + α • d ∈ E i := interior_subset (hrball hdist)
            have hnorm_p : ‖(u n + α • d) - u n‖ < δ := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα.le]
              exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg d)).trans_lt <|
                by field_simp [hpos_d.ne']; linarith
            have htest := hball (u n + α • d) hmem_p hnorm_p
            rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg hα.le,
              smul_eq_mul] at htest
            have hrhs : (ε n + τ / ‖d‖) * (α * ‖d‖) = α * (ε n * ‖d‖ + τ) := by
              field_simp [hpos_d.ne']
            rw [hrhs] at htest
            exact le_of_mul_le_mul_left htest hα
      have h0 : Tendsto (fun n ↦ ‖η n‖) atTop (𝓝 0) :=
        squeeze_zero_norm' (eventually_atTop.2 ⟨N₀, fun n hn ↦ by simpa using hη0 n hn⟩) hε
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hw : Tendsto (fun n ↦ η n v) atTop (𝓝 (θ v)) := heval v
      have hbd : ∀ n, |η n v| ≤ ‖η n‖ * ‖v‖ := fun n ↦ Real.norm_eq_abs _ ▸ (η n).le_opNorm v
      have hv0 : Tendsto (fun n ↦ |η n v|) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ abs_nonneg _) hbd (by simpa using h0.mul_const ‖v‖)
      exact abs_eq_zero.1 (tendsto_nhds_unique hw.abs hv0)
    refine ⟨hneg_if_lt, ?_⟩
    by_cases hgi : g i zBar < 0
    · have hθ0 := hneg_if_lt hgi
      exact ⟨0, x₀ i, le_rfl, hx₀ i, by simp [hθ0], by simp [hθ0]⟩
    · have hgi_eq0 : g i zBar = 0 := le_antisymm (hg_mem i) (not_lt.1 hgi)
      let ξ_i : StrongDual ℝ Z := θ.comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ))
      have hη_epi : ∀ n, ((η n).comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ))).comp
            (ContinuousLinearMap.fst ℝ Z ℝ) +
          ((η n (0, Pi.single i (1 : ℝ))) • ContinuousLinearMap.snd ℝ Z ℝ) ∈
          VariationalAnalysis.epsNormalSet (ε n)
            (VariationalAnalysis.epigraphSet (fun w : Z ↦ (g i w : EReal)))
            ((u n).1, (u n).2 i) := fun n ↦ by
        rw [VariationalAnalysis.mem_epsNormalSet_iff_exists_pos]
        refine ⟨hε0 n, VariationalAnalysis.mem_epigraphSet_iff.2 (EReal.coe_le_coe_iff.2 (huE n)),
          fun τ hτ ↦ ?_⟩
        obtain ⟨δ, hδ, hball⟩ := (VariationalAnalysis.mem_epsNormalSet_iff_exists_pos.1
          (hmem n)).2.2 τ hτ
        refine ⟨δ, hδ, fun ⟨z, α⟩ hmem_z hnorm_z ↦ ?_⟩
        let t' : ι → ℝ := Function.update (u n).2 i α
        have ht'_mem : (z, t') ∈ E i := by
          change g i z ≤ Function.update (u n).2 i α i
          rw [Function.update_self]; exact EReal.coe_le_coe_iff.1 hmem_z
        have hsub : (z, t') - u n = (z - (u n).1, (α - (u n).2 i) • Pi.single i (1 : ℝ)) := by
          ext k
          · rfl
          · by_cases hk : k = i
            · subst hk; simp [t']
            · simp [t', hk]
        have hnrm : ‖(z, t') - u n‖ = ‖(z, α) - ((u n).1, (u n).2 i)‖ := by
          change max ‖z - (u n).1‖ ‖t' - (u n).2‖ = max ‖z - (u n).1‖ ‖α - (u n).2 i‖
          have ht_nrm : ‖t' - (u n).2‖ = ‖α - (u n).2 i‖ := by
            rw [show t' - (u n).2 = (α - (u n).2 i) • Pi.single i (1 : ℝ) by
              ext k; by_cases hk : k = i <;> simp [t', hk]]
            rw [norm_smul, norm_single_one i, mul_one]
          rw [ht_nrm]
        have htest := hball (z, t') ht'_mem (hnrm ▸ hnorm_z)
        rw [hnrm] at htest
        have hev : η n ((z, t') - u n) =
            η n (z - (u n).1, 0) + (η n (0, Pi.single i (1 : ℝ))) * (α - (u n).2 i) := by
          rw [hsub, show (z - (u n).1, (α - (u n).2 i) • Pi.single i (1 : ℝ)) =
            (z - (u n).1, (0 : ι → ℝ)) + (α - (u n).2 i) • ((0 : Z), Pi.single i (1 : ℝ)) by
              ext <;> simp, map_add, map_smul, smul_eq_mul, mul_comm]
        rw [hev] at htest
        exact htest
      have hweak_epi : Tendsto (fun n ↦ WeakDual.toStrongDual.symm
          (((η n).comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ))).comp
            (ContinuousLinearMap.fst ℝ Z ℝ) +
          ((η n (0, Pi.single i (1 : ℝ))) • ContinuousLinearMap.snd ℝ Z ℝ))) atTop
          (𝓝 (WeakDual.toStrongDual.symm (ξ_i.comp (ContinuousLinearMap.fst ℝ Z ℝ) +
            ((-lam) • ContinuousLinearMap.snd ℝ Z ℝ)))) := by
        rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
        intro ⟨z, α⟩
        have h1 := heval (z, 0)
        have h2 := (heval (0, Pi.single i (1 : ℝ))).const_mul α
        have hsum := h1.add h2
        have hlim_eq : θ (z, 0) + α * θ (0, Pi.single i (1 : ℝ)) =
            (ξ_i.comp (ContinuousLinearMap.fst ℝ Z ℝ) + (-lam) • ContinuousLinearMap.snd ℝ Z ℝ)
              (z, α) := by
          simp [ξ_i, lam, mul_comm]
        rw [hlim_eq] at hsum
        exact hsum.congr fun n ↦ by
          change η n (z, 0) + α * η n (0, Pi.single i (1 : ℝ)) =
            (((η n).comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ))).comp
              (ContinuousLinearMap.fst ℝ Z ℝ) +
            ((η n (0, Pi.single i (1 : ℝ))) • ContinuousLinearMap.snd ℝ Z ℝ)) (z, α)
          simp [mul_comm]
      have hu_epi_tend : Tendsto (fun n ↦ ((u n).1, (u n).2 i)) atTop
          (𝓝 (zBar, ((fun w : Z ↦ (g i w : EReal)) zBar).toReal)) := by
        have h1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 zBar) :=
          continuous_fst.continuousAt.tendsto.comp hu
        have h2 : Tendsto (fun n ↦ (u n).2 i) atTop
            (𝓝 (((fun w : Z ↦ (g i w : EReal)) zBar).toReal)) := by
          have h0 := (((continuous_apply i).comp continuous_snd).continuousAt.tendsto).comp hu
          simpa [Function.comp_def, pBar, hgi_eq0] using h0
        exact h1.prodMk_nhds h2
      have hnorm_epi : ξ_i.comp (ContinuousLinearMap.fst ℝ Z ℝ) +
          ((-lam) • ContinuousLinearMap.snd ℝ Z ℝ) ∈
          VariationalAnalysis.mordukhovichNormalCone
            (VariationalAnalysis.epigraphSet (fun w : Z ↦ (g i w : EReal)))
            (zBar, ((fun w : Z ↦ (g i w : EReal)) zBar).toReal) :=
        VariationalAnalysis.mem_mordukhovichNormalCone_iff.2
          ⟨VariationalAnalysis.mem_epigraphSet_iff.2
            (EReal.le_coe_toReal (EReal.coe_ne_top _)),
          fun n ↦ ((u n).1, (u n).2 i), ε,
          fun n ↦ ((η n).comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ))).comp
            (ContinuousLinearMap.fst ℝ Z ℝ) +
            ((η n (0, Pi.single i (1 : ℝ))) • ContinuousLinearMap.snd ℝ Z ℝ),
          hε0, hε,
          fun n ↦ VariationalAnalysis.mem_epigraphSet_iff.2 (EReal.coe_le_coe_iff.2 (huE n)),
          hu_epi_tend, hη_epi, hweak_epi⟩
      rcases eq_or_lt_of_le hlam_nn with hlam0 | hlam_pos
      · have hξi0 : ξ_i = 0 := by
          obtain ⟨r, hr, hball_s⟩ := Metric.eventually_nhds_iff.1 (interior_mem_nhds.2 hs)
          obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
            (hu.eventually (Metric.ball_mem_nhds pBar (half_pos hr)))
          have hv_le : ∀ v : Z, ξ_i v ≤ 0 := fun v ↦ by
            by_cases hv : v = 0
            · subst hv; simp
            · have hpos_v : 0 < ‖v‖ := norm_pos_iff.2 hv
              have hn_le : ∀ n ≥ N₀, η n (v, 0) ≤
                  |η n (0, Pi.single i (1 : ℝ))| * (K : ℝ) * ‖v‖ +
                    ε n * max 1 (K : ℝ) * ‖v‖ := fun n hn ↦
                le_of_forall_pos_le_add fun τ hτ ↦ by
                  have hmax_pos : 0 < max (1 : ℝ) (K : ℝ) :=
                    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
                  obtain ⟨δ, hδ, hb⟩ := (VariationalAnalysis.mem_epsNormalSet_iff_exists_pos.1
                    (hmem n)).2.2 (τ / (max 1 (K : ℝ) * ‖v‖)) (div_pos hτ (by positivity))
                  have hdist_z : dist (u n).1 zBar < r / 2 :=
                    (le_max_left _ _).trans_lt (hN₀ n hn)
                  let α := min (δ / (2 * max 1 (K : ℝ) * ‖v‖)) (r / (4 * ‖v‖))
                  have hα : 0 < α :=
                    lt_min (div_pos hδ (by positivity)) (div_pos hr (by positivity))
                  let z := (u n).1 + α • v
                  have hz_nrm : ‖z - (u n).1‖ = α * ‖v‖ := by
                    rw [show z - (u n).1 = α • v by simp [z], norm_smul,
                      Real.norm_of_nonneg hα.le]
                  have hz_s : z ∈ s := interior_subset (hball_s <| by
                    have htri := dist_triangle z (u n).1 zBar
                    have hd1 : dist z (u n).1 = α * ‖v‖ := by rw [dist_eq_norm, hz_nrm]
                    have hα2 : α * ‖v‖ ≤ r / 4 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
                      (norm_nonneg v)).trans_eq (by field_simp [hpos_v.ne'])
                    linarith)
                  have hun_s : (u n).1 ∈ s :=
                    interior_subset (hball_s (lt_trans hdist_z (half_lt_self hr)))
                  let t := Function.update (u n).2 i ((u n).2 i + (g i z - g i (u n).1))
                  have hzt_mem : (z, t) ∈ E i := by
                    change g i z ≤ Function.update (u n).2 i ((u n).2 i + (g i z - g i (u n).1)) i
                    rw [Function.update_self]; linarith [show g i (u n).1 ≤ (u n).2 i from huE n]
                  have h_lip_z : |g i z - g i (u n).1| ≤ (K : ℝ) * ‖z - (u n).1‖ := by
                    have := hLip.dist_le_mul z hz_s (u n).1 hun_s
                    rwa [Real.dist_eq, dist_eq_norm] at this
                  have ht_sub : t - (u n).2 = (g i z - g i (u n).1) • Pi.single i (1 : ℝ) := by
                    ext j; by_cases hj : j = i <;> simp [t, hj]
                  have hq_norm : ‖(z, t) - u n‖ ≤ max 1 (K : ℝ) * ‖z - (u n).1‖ := by
                    change max ‖z - (u n).1‖ ‖t - (u n).2‖ ≤ _
                    refine max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 _)) ?_
                    rw [ht_sub, norm_smul, Real.norm_eq_abs, norm_single_one i, mul_one]
                    exact h_lip_z.trans
                      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))
                  have htest := hb (z, t) hzt_mem (hq_norm.trans_lt <| by
                    calc max 1 (K : ℝ) * ‖z - (u n).1‖ = max 1 (K : ℝ) * α * ‖v‖ := by
                          rw [hz_nrm]; ring
                      _ ≤ max 1 (K : ℝ) * (δ / (2 * max 1 (K : ℝ) * ‖v‖)) * ‖v‖ :=
                          mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left (min_le_left _ _) hmax_pos.le)
                            (norm_nonneg v)
                      _ = δ / 2 := by field_simp [hmax_pos.ne', hpos_v.ne']
                      _ < δ := half_lt_self hδ)
                  have hev : η n ((z, t) - u n) =
                      α * η n (v, 0) + (g i z - g i (u n).1) * η n (0, Pi.single i (1 : ℝ)) := by
                    have hsub : (z, t) - u n = α • (v, (0 : ι → ℝ)) +
                        (g i z - g i (u n).1) • ((0 : Z), Pi.single i (1 : ℝ)) := by
                      refine Prod.ext (by simp [z]) ?_
                      change t - (u n).2 =
                        α • (0 : ι → ℝ) + (g i z - g i (u n).1) • Pi.single i (1 : ℝ)
                      rw [smul_zero, zero_add, ht_sub]
                    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
                  have hbd_c : -(g i z - g i (u n).1) * η n (0, Pi.single i (1 : ℝ)) ≤
                      |η n (0, Pi.single i (1 : ℝ))| * (K : ℝ) * (α * ‖v‖) := by
                    refine (le_abs_self _).trans ?_
                    rw [abs_mul, abs_neg, mul_comm |g i z - g i (u n).1|, ← hz_nrm, mul_assoc]
                    exact mul_le_mul_of_nonneg_left h_lip_z (abs_nonneg _)
                  have hrhs : (ε n + τ / (max 1 (K : ℝ) * ‖v‖)) * ‖(z, t) - u n‖ ≤
                      α * ((ε n * max 1 (K : ℝ)) * ‖v‖ + τ) := by
                    calc (ε n + τ / (max 1 (K : ℝ) * ‖v‖)) * ‖(z, t) - u n‖
                        ≤ (ε n + τ / (max 1 (K : ℝ) * ‖v‖)) *
                            (max 1 (K : ℝ) * (α * ‖v‖)) :=
                          mul_le_mul_of_nonneg_left (hz_nrm ▸ hq_norm)
                            (by have := hε0 n; positivity)
                      _ = α * ((ε n * max 1 (K : ℝ)) * ‖v‖ + τ) := by
                          field_simp [hmax_pos.ne', hpos_v.ne']
                  have h1 : α * η n (v, 0) ≤
                      α * ((|η n (0, Pi.single i (1 : ℝ))| * (K : ℝ) * ‖v‖ +
                        ε n * max 1 (K : ℝ) * ‖v‖) + τ) := by linarith
                  exact le_of_mul_le_mul_left h1 hα
              have hlim_r : Tendsto (fun n ↦ |η n (0, Pi.single i (1 : ℝ))| * (K : ℝ) * ‖v‖ +
                  ε n * max 1 (K : ℝ) * ‖v‖) atTop (𝓝 0) := by
                have hc0 : θ (0, Pi.single i (1 : ℝ)) = 0 := by dsimp [lam] at hlam0; linarith
                have h1 : Tendsto (fun n ↦ |η n (0, Pi.single i (1 : ℝ))|) atTop (𝓝 0) := by
                  simpa [hc0] using (heval (0, Pi.single i (1 : ℝ))).abs
                simpa using ((h1.mul_const (K : ℝ)).mul_const ‖v‖).add
                  ((hε.mul_const (max 1 (K : ℝ))).mul_const ‖v‖)
              exact le_of_tendsto_of_tendsto (heval (v, 0)) hlim_r
                (eventually_atTop.2 ⟨N₀, hn_le⟩)
          refine ContinuousLinearMap.ext fun v ↦ le_antisymm (hv_le v) ?_
          change 0 ≤ ξ_i v
          have h := hv_le (-v); rw [map_neg] at h; linarith
        exact ⟨0, x₀ i, le_rfl, hx₀ i, by simp [ξ_i, hξi0], by simp [← hlam0, hθ_snd]⟩
      · have hscaled := VariationalAnalysis.smul_mem_mordukhovichNormalCone
          (inv_nonneg.2 hlam_pos.le) hnorm_epi
        have heq_epi : lam⁻¹ • (ξ_i.comp (ContinuousLinearMap.fst ℝ Z ℝ) +
            ((-lam) • ContinuousLinearMap.snd ℝ Z ℝ)) =
            VariationalAnalysis.epigraphLinear (lam⁻¹ • ξ_i) :=
          ContinuousLinearMap.ext fun ⟨z, α⟩ ↦ by
            change lam⁻¹ * (ξ_i z + (-lam) * α) = lam⁻¹ * ξ_i z - α
            field_simp [hlam_pos.ne']; ring
        rw [heq_epi] at hscaled
        have hsub_mem : lam⁻¹ • ξ_i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) zBar := by
          rw [VariationalAnalysis.mordukhovichSubdiffReal_def]
          exact (mem_mordukhovichSubdiff_iff_epigraphSet_normal (fun _ ↦ EReal.coe_ne_bot _)
            (EReal.coe_ne_top _) hg_lsc).2 hscaled
        refine ⟨lam, lam⁻¹ • ξ_i, hlam_pos.le, hsub_mem, ?_, hθ_snd⟩
        rw [← mul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
  have hD0_conv : Convex ℝ D0 :=
    convex_univ.prod (fun t₁ ht₁ t₂ ht₂ a b ha hb _ i ↦
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (ht₁ i))
        (mul_nonpos_of_nonneg_of_nonpos hb (ht₂ i)))
  have hD0_cl : IsClosed D0 := by
    have h_pi : {t : ι → ℝ | ∀ i, t i ≤ 0} = Set.pi Set.univ (fun _ : ι ↦ Set.Iic (0 : ℝ)) :=
      Set.ext fun t ↦ ⟨fun h i _ ↦ h i, fun h i ↦ h i trivial⟩
    rw [show D0 = Set.univ ×ˢ Set.pi Set.univ (fun _ : ι ↦ Set.Iic (0 : ℝ)) from by
      dsimp [D0]; rw [h_pi]]
    exact isClosed_univ.prod (isClosed_set_pi fun _ _ ↦ isClosed_Iic)
  have h_ind : ∀ S : Finset ι,
      (∃ r > (0 : ℝ), IsClosed (((⋂ i ∈ S, E i) ∩ D0) ∩ Metric.closedBall pBar r)) ∧
      ∀ θ ∈ VariationalAnalysis.mordukhovichNormalCone ((⋂ i ∈ S, E i) ∩ D0) pBar,
        ∃ (lam : ι → ℝ) (xStar : ι → StrongDual ℝ Z),
          (∀ i ∈ S, 0 ≤ lam i ∧ (i ∉ activeSet g zBar → lam i = 0) ∧
            xStar i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) zBar) ∧
          θ.comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ)) = ∑ i ∈ S, lam i • xStar i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨⟨1, zero_lt_one, ?_⟩, ?_⟩
      · simpa using hD0_cl.inter Metric.isClosed_closedBall
      · intro θ hθ
        have hpD0 : pBar ∈ (⋂ i ∈ (∅ : Finset ι), E i) ∩ D0 := by simp [D0, pBar]
        have hconv : Convex ℝ ((⋂ i ∈ (∅ : Finset ι), E i) ∩ D0) := by simpa using hD0_conv
        rw [VariationalAnalysis.mordukhovichNormalCone_eq_frechetNormalCone_of_convex hconv hpD0,
          VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hconv hpD0] at hθ
        refine ⟨fun _ ↦ 0, x₀, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi), ?_⟩
        simp only [Finset.sum_empty]
        refine ContinuousLinearMap.ext fun v ↦ ?_
        have h1 := hθ (zBar + v, 0) (by simp [D0])
        have h2 := hθ (zBar - v, 0) (by simp [D0])
        have hd1 : (zBar + v, (0 : ι → ℝ)) - pBar = (v, 0) := by ext <;> simp [pBar]
        have hd2 : (zBar - v, (0 : ι → ℝ)) - pBar = (-v, 0) := by ext <;> simp [pBar]
        rw [hd1] at h1; rw [hd2] at h2
        have hneg : θ (-v, 0) = -θ (v, 0) := by
          rw [show (-v, (0 : ι → ℝ)) = -(v, (0 : ι → ℝ)) by ext <;> simp, map_neg]
        rw [hneg] at h2
        change θ (v, 0) = 0; linarith
    | @insert a S ha ih =>
      have hset_eq : (⋂ i ∈ insert a S, E i) ∩ D0 = E a ∩ ((⋂ i ∈ S, E i) ∩ D0) := by
        ext p; simp [Finset.mem_insert, and_assoc]
      obtain ⟨⟨r₁, hr₁, hC_cl⟩, ih_norm⟩ := ih
      obtain ⟨r₂, hr₂, hE_cl_a⟩ := hE_cl a
      let r₀ := min r₁ r₂
      have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
      have h_cl_ins : IsClosed (((⋂ i ∈ insert a S, E i) ∩ D0) ∩ Metric.closedBall pBar r₀) := by
        rw [hset_eq]
        have heq : (E a ∩ ((⋂ i ∈ S, E i) ∩ D0)) ∩ Metric.closedBall pBar r₀ =
            (E a ∩ Metric.closedBall pBar r₂) ∩
              (((⋂ i ∈ S, E i) ∩ D0) ∩ Metric.closedBall pBar r₁) ∩
              Metric.closedBall pBar r₀ :=
          Set.ext fun p ↦ ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦
            ⟨⟨⟨h1, Metric.closedBall_subset_closedBall (min_le_right _ _) h3⟩,
              ⟨h2, Metric.closedBall_subset_closedBall (min_le_left _ _) h3⟩⟩, h3⟩,
            fun ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
        rw [heq]
        exact (hE_cl_a.inter hC_cl).inter Metric.isClosed_closedBall
      refine ⟨⟨r₀, hr₀, h_cl_ins⟩, fun θ hθ ↦ ?_⟩
      rw [hset_eq] at hθ
      have hp_E : pBar ∈ E a := hg_mem a
      have hp_S : pBar ∈ (⋂ i ∈ S, E i) ∩ D0 :=
        ⟨Set.mem_iInter₂.2 fun i _ ↦ hg_mem i, trivial, fun _ ↦ le_rfl⟩
      have hqual : ∀ η : StrongDual ℝ (Z × (ι → ℝ)),
          η ∈ VariationalAnalysis.mordukhovichNormalCone (E a) pBar →
          -η ∈ VariationalAnalysis.mordukhovichNormalCone ((⋂ i ∈ S, E i) ∩ D0) pBar →
          η = 0 := by
        intro η hηE hηS
        obtain ⟨hη_lt, lam_a, x_a, hlam_a, hx_a, hη_inl, hη_inr⟩ := hE_normal a η hηE
        by_cases ha_act : a ∈ activeSet g zBar
        · obtain ⟨lam_S, x_S, hS_props, hS_inl⟩ := ih_norm (-η) hηS
          let lam : ι → ℝ := fun i ↦ if i = a then lam_a else if i ∈ S then lam_S i else 0
          let xStar : ι → StrongDual ℝ Z := fun i ↦
            if i = a then x_a else if i ∈ S then x_S i else x₀ i
          have hlam_bcq : ∀ i ∈ activeSet g zBar, 0 ≤ lam i ∧
              xStar i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) zBar := fun i _ ↦ by
            dsimp [lam, xStar]
            split_ifs with h1 h2
            · exact ⟨hlam_a, h1 ▸ hx_a⟩
            · exact ⟨(hS_props i h2).1, (hS_props i h2).2.2⟩
            · exact ⟨le_rfl, hx₀ i⟩
          have hsum0 : ∑ i ∈ activeSet g zBar, lam i • xStar i = 0 := by
            have hact_sum : ∑ i ∈ activeSet g zBar, lam i • xStar i =
                lam_a • x_a + ∑ i ∈ S, lam_S i • x_S i := by
              let U := insert a S
              have hsub_act : ∀ i ∈ activeSet g zBar, i ∉ U → lam i • xStar i = 0 :=
                fun i _ hiU ↦ by
                  have hia : i ≠ a := fun h ↦ hiU (h ▸ Finset.mem_insert_self a S)
                  have hiS : i ∉ S := fun h ↦ hiU (Finset.mem_insert_of_mem h)
                  simp [lam, hia, hiS]
              have hsub_U : ∀ i ∈ U, i ∉ activeSet g zBar → lam i • xStar i = 0 :=
                fun i hiU hiact ↦ by
                  have hia : i ≠ a := fun h ↦ hiact (h ▸ ha_act)
                  have hiS : i ∈ S := (Finset.mem_insert.1 hiU).resolve_left hia
                  simp [lam, hia, (hS_props i hiS).2.1 hiact]
              have h1 : ∑ i ∈ activeSet g zBar, lam i • xStar i =
                  ∑ i ∈ activeSet g zBar ∪ U, lam i • xStar i :=
                Finset.sum_subset Finset.subset_union_left fun i hiU hiA ↦
                  hsub_U i ((Finset.mem_union.1 hiU).resolve_left hiA) hiA
              have h2 : ∑ i ∈ U, lam i • xStar i =
                  ∑ i ∈ activeSet g zBar ∪ U, lam i • xStar i :=
                Finset.sum_subset Finset.subset_union_right fun i hiU hiT ↦
                  hsub_act i ((Finset.mem_union.1 hiU).resolve_right hiT) hiT
              rw [h1, ← h2, Finset.sum_insert ha]
              have h_a : lam a • xStar a = lam_a • x_a := by simp [lam, xStar]
              have h_S : ∑ i ∈ S, lam i • xStar i = ∑ i ∈ S, lam_S i • x_S i :=
                Finset.sum_congr rfl fun i hiS ↦ by
                  have hia : i ≠ a := fun h ↦ ha (h ▸ hiS)
                  simp [lam, xStar, hia, hiS]
              rw [h_a, h_S]
            rw [hact_sum, ← hη_inl, ← hS_inl]
            ext v
            simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.inl_apply, FunLike.coe_neg, Pi.neg_apply, zero_apply,
              add_neg_cancel]
          have hlam_a0 : lam_a = 0 := by
            have := hbcq lam xStar hlam_bcq hsum0 a ha_act
            simpa [lam] using this
          rw [hlam_a0, zero_smul] at hη_inl
          rw [hlam_a0, neg_zero, zero_smul] at hη_inr
          exact ContinuousLinearMap.ext fun ⟨z, t⟩ ↦ by
            have h0 : (z, t) = (z, (0 : ι → ℝ)) + ((0 : Z), t) := by ext <;> simp
            rw [h0, map_add]
            have hL : η (z, 0) = 0 := by
              have := congrArg (fun f : StrongDual ℝ Z ↦ f z) hη_inl; simpa using this
            have hR : η (0, t) = 0 := by
              have := congrArg (fun f : StrongDual ℝ (ι → ℝ) ↦ f t) hη_inr; simpa using this
            simp [hL, hR]
        · rw [mem_activeSet_iff] at ha_act
          exact hη_lt (lt_of_le_of_ne (hg_mem a) ha_act)
      have h_inter := mordukhovichNormalCone_inter_subset
        (isAsplundSpace_prod hZ VariationalAnalysis.isAsplundSpace_of_finiteDimensional)
        hp_E hp_S ⟨r₂, hr₂, hE_cl_a⟩ ⟨r₁, hr₁, hC_cl⟩ (Or.inl (hE_snc a)) hqual hθ
      obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, hsum_ζ⟩ := Set.mem_add.1 h_inter
      obtain ⟨hζ₁_lt, lam_a, x_a, hlam_a, hx_a, hζ₁_inl, hζ₁_inr⟩ := hE_normal a ζ₁ hζ₁
      obtain ⟨lam_S, x_S, hS_props, hζ₂_inl⟩ := ih_norm ζ₂ hζ₂
      let lam : ι → ℝ := fun i ↦ if i = a then lam_a else lam_S i
      let xStar : ι → StrongDual ℝ Z := fun i ↦ if i = a then x_a else x_S i
      refine ⟨lam, xStar, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hiS
        · refine ⟨by simp [lam, hlam_a], fun hi_not ↦ ?_, by simp [xStar, hx_a]⟩
          rw [mem_activeSet_iff] at hi_not
          have hζ₁0 : ζ₁ = 0 := hζ₁_lt (lt_of_le_of_ne (hg_mem i) hi_not)
          have h1 : ((-lam_a) • ContinuousLinearMap.proj i : StrongDual ℝ (ι → ℝ))
              (Pi.single i (1 : ℝ)) = 0 := by
            rw [← hζ₁_inr, hζ₁0]; rfl
          simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
            Pi.single_eq_same, smul_eq_mul, mul_one, neg_eq_zero] at h1
          simpa [lam] using h1
        · have hia : i ≠ a := fun h ↦ ha (h ▸ hiS)
          simpa [lam, xStar, hia] using hS_props i hiS
      · rw [← hsum_ζ]
        have hcomp : (ζ₁ + ζ₂).comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ)) =
            ζ₁.comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ)) +
            ζ₂.comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ)) := by ext; simp
        rw [hcomp, hζ₁_inl, hζ₂_inl, Finset.sum_insert ha]
        have h_a : lam a • xStar a = lam_a • x_a := by simp [lam, xStar]
        have h_S : ∑ i ∈ S, lam i • xStar i = ∑ i ∈ S, lam_S i • x_S i :=
          Finset.sum_congr rfl fun i hiS ↦ by
            have hia : i ≠ a := fun h ↦ ha (h ▸ hiS)
            simp [lam, xStar, hia]
        rw [h_a, h_S]
  exact (h_ind T).2 ζ hζ

/-- Inequality-system normal-cone representation under BCQ: in a real Banach Asplund space `Z`,
for finitely many locally Lipschitz constraints `g i` with `g i zBar ≤ 0` satisfying
`SatisfiesBCQ g zBar`, every limiting normal `ξ` to `{z | ∀ i, g i z ≤ 0}`
at `zBar` is a nonnegative linear combination of active-constraint limiting subgradients
`xStar i ∈ mordukhovichSubdiffReal (g i) zBar` (`i ∈ activeSet g zBar`). -/
theorem mem_mordukhovichNormalCone_iInter_le_zero_of_bcq
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (hZ : VariationalAnalysis.IsAsplundSpace Z)
    {ι : Type*} [Fintype ι]
    {g : ι → Z → ℝ} {zBar : Z}
    (hg_mem : ∀ i : ι, g i zBar ≤ 0)
    (hg_lip : ∀ i : ι, ∃ (K : ℝ≥0) (s : Set Z), s ∈ 𝓝 zBar ∧ LipschitzOnWith K (g i) s)
    (hbcq : SatisfiesBCQ g zBar)
    {ξ : StrongDual ℝ Z}
    (hξ : ξ ∈ VariationalAnalysis.mordukhovichNormalCone (⋂ i : ι, {z | g i z ≤ 0}) zBar) :
    ∃ (lam : ι → ℝ) (xStar : ι → StrongDual ℝ Z),
      (∀ i ∈ activeSet g zBar,
        0 ≤ lam i ∧ xStar i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) zBar) ∧
      ξ = ∑ i ∈ activeSet g zBar, lam i • xStar i := by
  classical
  let E : ι → Set (Z × (ι → ℝ)) := fun i ↦ {p | g i p.1 ≤ p.2 i}
  let D0 : Set (Z × (ι → ℝ)) := Set.univ ×ˢ {t : ι → ℝ | ∀ i, t i ≤ 0}
  let Ω : Set (Z × (ι → ℝ)) := (⋂ i ∈ Finset.univ, E i) ∩ D0
  let ζ : StrongDual ℝ (Z × (ι → ℝ)) := ξ.comp (ContinuousLinearMap.fst ℝ Z (ι → ℝ))
  have hζ_mem : ζ ∈ VariationalAnalysis.mordukhovichNormalCone Ω (zBar, 0) := by
    rcases VariationalAnalysis.mem_mordukhovichNormalCone_iff.1 hξ with
      ⟨_, u, ε, η, hε0, hε, hu_mem, hu, hmem, hweak⟩
    refine VariationalAnalysis.mem_mordukhovichNormalCone_iff.2
      ⟨⟨Set.mem_iInter₂.2 fun i _ ↦ hg_mem i, trivial, fun _ ↦ le_rfl⟩,
      fun n ↦ (u n, 0), ε, fun n ↦ (η n).comp (ContinuousLinearMap.fst ℝ Z (ι → ℝ)),
      hε0, hε,
      fun n ↦ ⟨Set.mem_iInter₂.2 fun i _ ↦ (Set.mem_iInter.1 (hu_mem n) i : g i (u n) ≤ 0),
        trivial, fun _ ↦ le_rfl⟩,
      hu.prodMk_nhds tendsto_const_nhds, fun n ↦ ?_, ?_⟩
    · rw [VariationalAnalysis.mem_epsNormalSet_iff_exists_pos]
      refine ⟨hε0 n, ⟨Set.mem_iInter₂.2 fun i _ ↦ (Set.mem_iInter.1 (hu_mem n) i : g i (u n) ≤ 0),
        trivial, fun _ ↦ le_rfl⟩, fun τ hτ ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ := (VariationalAnalysis.mem_epsNormalSet_iff_exists_pos.1
        (hmem n)).2.2 τ hτ
      refine ⟨δ, hδ, fun ⟨z, t⟩ hzt hnorm ↦ ?_⟩
      have hz_mem : z ∈ ⋂ i : ι, {w | g i w ≤ 0} := Set.mem_iInter.2 fun i ↦
        (Set.mem_iInter₂.1 hzt.1 i (Finset.mem_univ i) : g i z ≤ t i).trans (hzt.2.2 i)
      have hz_nrm : ‖z - u n‖ < δ := (norm_fst_le ((z, t) - (u n, (0 : ι → ℝ)))).trans_lt hnorm
      have htest := hball z hz_mem hz_nrm
      have hev : ((η n).comp (ContinuousLinearMap.fst ℝ Z (ι → ℝ)))
          ((z, t) - (u n, (0 : ι → ℝ))) = η n (z - u n) := rfl
      rw [hev]
      exact htest.trans (mul_le_mul_of_nonneg_left (norm_fst_le ((z, t) - (u n, (0 : ι → ℝ))))
        (by have := hε0 n; positivity))
    · rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
      intro ⟨z, t⟩
      exact ((WeakDual.eval_continuous z).tendsto (WeakDual.toStrongDual.symm ξ)).comp hweak
  obtain ⟨lam, xStar, hprops, h_inl⟩ :=
    mem_mordukhovichNormalCone_iInter_le_zero_of_bcq_aux hZ hg_mem hg_lip hbcq Finset.univ hζ_mem
  refine ⟨lam, xStar, fun i hi ↦ ⟨(hprops i (Finset.mem_univ i)).1,
    (hprops i (Finset.mem_univ i)).2.2⟩, ?_⟩
  have hξ_eq : ξ = ζ.comp (ContinuousLinearMap.inl ℝ Z (ι → ℝ)) := by ext z; rfl
  rw [hξ_eq, h_inl]
  exact (Finset.sum_subset (Finset.subset_univ (activeSet g zBar)) fun i _ hi ↦ by
    rw [(hprops i (Finset.mem_univ i)).2.1 hi, zero_smul]).symm

/-- Product-space version of `mem_mordukhovichNormalCone_iInter_le_zero_of_bcq` for inequality
constraints `g i (x, y) ≤ 0` on `X × Y`. -/
theorem mem_mordukhovichNormalCone_iInter_le_zero_of_bcq_prod
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hX : VariationalAnalysis.IsAsplundSpace X) (hY : VariationalAnalysis.IsAsplundSpace Y)
    {ι : Type*} [Fintype ι]
    {g : ι → X × Y → ℝ} {xBar : X} {yBar : Y}
    (hg_mem : ∀ i : ι, g i (xBar, yBar) ≤ 0)
    (hg_lip : ∀ i : ι, ∃ (K : ℝ≥0) (s : Set (X × Y)),
      s ∈ 𝓝 (xBar, yBar) ∧ LipschitzOnWith K (g i) s)
    (hbcq : SatisfiesBCQ g (xBar, yBar))
    {ζ : StrongDual ℝ (X × Y)}
    (hζ : ζ ∈ VariationalAnalysis.mordukhovichNormalCone
      (⋂ i : ι, {p : X × Y | g i p ≤ 0}) (xBar, yBar)) :
    ∃ (lam : ι → ℝ) (xStar : ι → StrongDual ℝ X) (yStar : ι → StrongDual ℝ Y),
      (∀ i ∈ activeSet g (xBar, yBar),
        0 ≤ lam i ∧ prodDual (xStar i) (yStar i) ∈
          VariationalAnalysis.mordukhovichSubdiffReal (g i) (xBar, yBar)) ∧
      ζ.comp (ContinuousLinearMap.inl ℝ X Y) = ∑ i ∈ activeSet g (xBar, yBar), lam i • xStar i ∧
      ζ.comp (ContinuousLinearMap.inr ℝ X Y) =
        ∑ i ∈ activeSet g (xBar, yBar), lam i • yStar i := by
  obtain ⟨lam, xyStar, hprops, hζ_eq⟩ :=
    mem_mordukhovichNormalCone_iInter_le_zero_of_bcq (isAsplundSpace_prod hX hY) hg_mem hg_lip
      hbcq hζ
  let xStar : ι → StrongDual ℝ X := fun i ↦ (xyStar i).comp (ContinuousLinearMap.inl ℝ X Y)
  let yStar : ι → StrongDual ℝ Y := fun i ↦ (xyStar i).comp (ContinuousLinearMap.inr ℝ X Y)
  refine ⟨lam, xStar, yStar, fun i hi ↦ ⟨(hprops i hi).1, ?_⟩, ?_, ?_⟩
  · simpa [xStar, yStar, prodDual_eq_self (xyStar i)] using (hprops i hi).2
  · rw [hζ_eq]; ext x; simp [xStar]
  · rw [hζ_eq]; ext y; simp [yStar]

end InequalityConstraints

section StrictDiffAndMFCQ

/-- If `f : E → ℝ` has strict Fréchet derivative `f'` at `xBar`, then its Mordukhovich limiting
subdifferential at `xBar` collapses to `{f'}`. -/
theorem mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : StrongDual ℝ E} {xBar : E} (hf : HasStrictFDerivAt f f' xBar) :
    VariationalAnalysis.mordukhovichSubdiffReal f xBar = {f'} := by
  apply Set.Subset.antisymm
  · intro ξ hξ
    rcases VariationalAnalysis.mem_mordukhovichSubdiffReal_iff.1 hξ with
      ⟨u, ε, η, hε0, hε, hu, _, hmem, hweak⟩
    have hnorm0 : Tendsto (fun n ↦ ‖η n - f'‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro σ hσ
      have hlo := (hasStrictFDerivAt_iff_isLittleO.1 hf).bound (show 0 < σ / 4 by positivity)
      obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.1 hlo
      obtain ⟨N₁, hN₁⟩ :=
        eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds xBar (half_pos hr)))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hε.eventually (Iio_mem_nhds (half_pos hσ)))
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hun_ball : dist (u n) xBar < r / 2 := hN₁ n ((le_max_left _ _).trans hn)
      have hε_lt : ε n < σ / 2 := hN₂ n ((le_max_right _ _).trans hn)
      have h_le : ‖η n - f'‖ ≤ ε n + σ / 4 :=
        opNorm_le_of_le_mul_norm' (by have := hε0 n; positivity) fun v ↦
          le_of_forall_pos_le_add fun τ hτ ↦ by
            by_cases hv : v = 0
            · subst hv
              simp only [norm_zero, mul_zero, zero_add]
              have h0 : (η n - f') 0 = 0 := map_zero _
              linarith
            · have hpos_v : 0 < ‖v‖ := norm_pos_iff.2 hv
              have h_nhds := (VariationalAnalysis.mem_analyticEpsSubdiff_coe_iff.1 (hmem n)).2
                (τ / ‖v‖) (div_pos hτ hpos_v)
              obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h_nhds
              let α := min (δ / (2 * ‖v‖)) (r / (4 * ‖v‖))
              have hα : 0 < α := lt_min (div_pos hδ (by positivity)) (div_pos hr (by positivity))
              let x := u n + α • v
              have hx_sub : x - u n = α • v := by simp [x]
              have hx_nrm : ‖x - u n‖ = α * ‖v‖ := by
                rw [hx_sub, norm_smul, Real.norm_of_nonneg hα.le]
              have hx_δ : dist x (u n) < δ := by
                rw [dist_eq_norm, hx_nrm]
                exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg v)).trans_lt <|
                  by field_simp [hpos_v.ne']; linarith
              have hx_r : dist (x, u n) (xBar, xBar) < r := by
                change max (dist x xBar) (dist (u n) xBar) < r
                refine max_lt ?_ (hun_ball.trans (half_lt_self hr))
                have htri := dist_triangle x (u n) xBar
                have hxu : dist x (u n) ≤ r / 4 := by
                  rw [dist_eq_norm, hx_nrm]
                  exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
                    (norm_nonneg v)).trans_eq (by field_simp [hpos_v.ne'])
                linarith
              have hstrict := hr_ball hx_r
              change ‖f x - f (u n) - f' (x - u n)‖ ≤ (σ / 4) * ‖x - u n‖ at hstrict
              rw [Real.norm_eq_abs] at hstrict
              have hsub_le : f x - f (u n) - f' (x - u n) ≤ (σ / 4) * ‖x - u n‖ :=
                (le_abs_self _).trans hstrict
              have htest := hball hx_δ
              have hcomb : (η n - f') (x - u n) ≤
                  (ε n + σ / 4 + τ / ‖v‖) * ‖x - u n‖ := by
                change η n (x - u n) - f' (x - u n) ≤ _
                linarith
              rw [hx_nrm, hx_sub, map_smul, smul_eq_mul] at hcomb
              have hcomb' : α * ((η n - f') v) ≤
                  α * ((ε n + σ / 4) * ‖v‖ + τ) := by
                have h_rhs : (ε n + σ / 4 + τ / ‖v‖) * (α * ‖v‖) =
                    α * ((ε n + σ / 4) * ‖v‖ + τ) := by
                  field_simp [hpos_v.ne']
                linarith
              exact le_of_mul_le_mul_left hcomb' hα
      linarith
    refine Set.mem_singleton_iff.2 (ContinuousLinearMap.ext fun v ↦ ?_)
    have hw : Tendsto (fun n ↦ (η n - f') v) atTop (𝓝 ((ξ - f') v)) := by
      have h1 : Tendsto (fun n ↦ η n v) atTop (𝓝 (ξ v)) :=
        ((WeakDual.eval_continuous v).tendsto (WeakDual.toStrongDual.symm ξ)).comp hweak
      exact h1.sub_const (f' v)
    have hbd : ∀ n, |(η n - f') v| ≤ ‖η n - f'‖ * ‖v‖ :=
      fun n ↦ Real.norm_eq_abs _ ▸ (η n - f').le_opNorm v
    have hv0 : Tendsto (fun n ↦ |(η n - f') v|) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) hbd (by simpa using hnorm0.mul_const ‖v‖)
    exact sub_eq_zero.1 (abs_eq_zero.1 (tendsto_nhds_unique hw.abs hv0))
  · intro ξ hξ
    rw [Set.mem_singleton_iff.1 hξ]
    refine VariationalAnalysis.mem_mordukhovichSubdiffReal_iff.2
      ⟨fun _ ↦ xBar, fun _ ↦ 0, fun _ ↦ f', fun _ ↦ le_rfl, tendsto_const_nhds,
        tendsto_const_nhds, tendsto_const_nhds, fun _ ↦ ?_, tendsto_const_nhds⟩
    rw [VariationalAnalysis.mem_analyticEpsSubdiff_coe_iff]
    refine ⟨le_rfl, fun τ hτ ↦ ?_⟩
    filter_upwards [(hasFDerivAt_iff_isLittleO.1 hf.hasFDerivAt).bound hτ] with y hy
    rw [Real.norm_eq_abs, abs_le] at hy
    linarith [hy.1]

/-- Mangasarian–Fromovitz Constraint Qualification (MFCQ) for a finite inequality system
`g i z ≤ 0` with Fréchet derivatives `g'` at `zBar`: there exists a direction `d : Z` such that
`g' i d < 0` for every active index `i ∈ activeSet g zBar`. -/
def SatisfiesMFCQ {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type*} [Fintype ι] (g : ι → Z → ℝ) (g' : ι → StrongDual ℝ Z) (zBar : Z) : Prop :=
  ∃ d : Z, ∀ i ∈ activeSet g zBar, g' i d < 0

theorem satisfiesMFCQ_def {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type*} [Fintype ι] (g : ι → Z → ℝ) (g' : ι → StrongDual ℝ Z) (zBar : Z) :
    SatisfiesMFCQ g g' zBar = ∃ d : Z, ∀ i ∈ activeSet g zBar, g' i d < 0 := rfl

@[simp, grind =]
theorem satisfiesMFCQ_iff {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type*} [Fintype ι] {g : ι → Z → ℝ} {g' : ι → StrongDual ℝ Z} {zBar : Z} :
    SatisfiesMFCQ g g' zBar ↔ ∃ d : Z, ∀ i ∈ activeSet g zBar, g' i d < 0 := Iff.rfl

/-- Equivalence between BCQ and MFCQ for strictly Fréchet differentiable inequality constraints:
in a real normed space `Z`, when each active constraint `g i`
has strict Fréchet derivative `g' i` at `zBar`, `SatisfiesBCQ g zBar ↔ SatisfiesMFCQ g g' zBar`. -/
theorem satisfiesBCQ_iff_satisfiesMFCQ_of_hasStrictFDerivAt
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type*} [Fintype ι]
    {g : ι → Z → ℝ} {g' : ι → StrongDual ℝ Z} {zBar : Z}
    (hg : ∀ i ∈ activeSet g zBar, HasStrictFDerivAt (g i) (g' i) zBar) :
    SatisfiesBCQ g zBar ↔ SatisfiesMFCQ g g' zBar := by
  classical
  constructor
  · intro hbcq
    by_contra hnot
    rw [satisfiesMFCQ_iff] at hnot
    push Not at hnot
    let J := activeSet g zBar
    let V := J → ℝ
    let K : Set V := {v | ∀ j : J, v j < 0}
    let Lmap : Z →ₗ[ℝ] V :=
      { toFun := fun z j ↦ g' j.1 z
        map_add' := fun x y ↦ by ext j; exact map_add (g' j.1) x y
        map_smul' := fun c x ↦ by ext j; exact map_smul (g' j.1) c x }
    let R : Set V := Set.range Lmap
    have hK_conv : Convex ℝ K := fun v₁ hv₁ v₂ hv₂ a b ha hb hab j ↦ by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simp [hv₂ j]
      · have h1 : a * v₁ j < 0 := mul_neg_of_pos_of_neg ha_pos (hv₁ j)
        have h2 : b * v₂ j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hv₂ j).le
        exact add_lt_of_lt_of_nonpos h1 h2
    have hK_open : IsOpen K := by
      have h_eq : K = ⋂ j : J, (fun v : V ↦ v j) ⁻¹' Set.Iio (0 : ℝ) := by
        ext v; simp [K]
      rw [h_eq]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_Iio.preimage (continuous_apply j)
    have hR_conv : Convex ℝ R := (LinearMap.range Lmap).convex
    have hdisj : Disjoint K R := Set.disjoint_left.2 fun v hvK ⟨d, hd⟩ ↦ by
      obtain ⟨i, hi, hge⟩ := hnot d
      have hlt := hvK ⟨i, hi⟩
      rw [← hd] at hlt
      exact not_lt.2 hge hlt
    obtain ⟨f, u, hfK, hfR⟩ := geometric_hahn_banach_open hK_conv hK_open hR_conv hdisj
    have hu_le0 : u ≤ 0 := by
      have h0 : (0 : V) ∈ R := ⟨0, Lmap.map_zero⟩
      simpa using hfR 0 h0
    have hfR_zero : ∀ z : Z, f (Lmap z) = 0 := fun z ↦ by
      by_contra hne
      let c : ℝ := (u - 1) / f (Lmap z)
      have h1 := hfR (Lmap (c • z)) ⟨c • z, rfl⟩
      rw [Lmap.map_smul, f.map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
      linarith
    have hv0_mem : (fun _ : J ↦ (-1 : ℝ)) ∈ K := fun _ ↦ by norm_num
    have hfu_neg : f (fun _ : J ↦ (-1 : ℝ)) < 0 := (hfK _ hv0_mem).trans_le hu_le0
    let μ : J → ℝ := fun j ↦ f (Pi.single j (1 : ℝ))
    have hf_decomp : ∀ v : V, f v = ∑ j : J, v j * μ j := fun v ↦ by
      have hv : v = ∑ j : J, v j • Pi.single j (1 : ℝ) := by
        ext k
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      conv_lhs => rw [hv, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [f.map_smul, smul_eq_mul]
    have hμ_nn : ∀ j : J, 0 ≤ μ j := fun j ↦ by
      by_contra hneg
      push Not at hneg
      let M : ℝ := (-f (fun _ : J ↦ (-1 : ℝ)) + 1) / (-μ j)
      have hM_pos : 0 < M := div_pos (by linarith) (by linarith)
      let w : V := (fun _ ↦ (-1 : ℝ)) + M • Pi.single j (-1 : ℝ)
      have hw_K : w ∈ K := fun k ↦ by
        change (-1 : ℝ) + M * (Pi.single j (-1 : ℝ) : J → ℝ) k < 0
        by_cases hkj : k = j
        · subst hkj; rw [Pi.single_eq_same]; linarith
        · rw [Pi.single_eq_of_ne hkj]; linarith
      have hfw := (hfK w hw_K).trans_le hu_le0
      have hfw_eq : f w = f (fun _ : J ↦ (-1 : ℝ)) - M * μ j := by
        dsimp [w]; rw [map_add, f.map_smul, smul_eq_mul,
          show (Pi.single j (-1 : ℝ) : V) = -(Pi.single j (1 : ℝ) : V) by
            ext k; by_cases hk : k = j <;> simp [hk],
          f.map_neg]; dsimp [μ]; ring
      have hcancel : M * (-μ j) = -f (fun _ : J ↦ (-1 : ℝ)) + 1 :=
        div_mul_cancel₀ _ (by linarith)
      linarith
    let lam : ι → ℝ := fun i ↦ if hi : i ∈ J then μ ⟨i, hi⟩ else 0
    have hlam_bcq : ∀ i ∈ J, 0 ≤ lam i ∧
        g' i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) zBar := fun i hi ↦ by
      refine ⟨by simp [lam, hi, hμ_nn ⟨i, hi⟩], ?_⟩
      rw [mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt (hg i hi)]
      exact Set.mem_singleton _
    have hsum0 : ∑ i ∈ J, lam i • g' i = 0 := by
      refine ContinuousLinearMap.ext fun z ↦ ?_
      have h0 := hfR_zero z
      rw [hf_decomp] at h0
      have h_attach : (∑ j : J, Lmap z j * μ j) = ∑ i ∈ J, lam i * g' i z := by
        rw [← Finset.sum_attach J]
        exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ by
          dsimp [lam, Lmap]; simp only [hi, ↓reduceDIte, mul_comm]
      rw [h_attach] at h0
      simpa only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, zero_apply] using h0
    have hall0 : ∀ j : J, μ j = 0 := fun ⟨i, hi⟩ ↦ by
      have h0 := hbcq lam g' hlam_bcq hsum0 i hi
      simpa [lam, hi] using h0
    have hfv0 : f (fun _ : J ↦ (-1 : ℝ)) = 0 := by
      rw [hf_decomp]; simp [hall0]
    linarith
  · rintro ⟨d, hd⟩ lam xStar hx hsum i hi
    have h_eq : ∀ j ∈ activeSet g zBar, xStar j = g' j := fun j hj ↦ by
      have hsing := mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt (hg j hj)
      have := (hx j hj).2
      rwa [hsing, Set.mem_singleton_iff] at this
    have h0 : ∑ j ∈ activeSet g zBar, lam j * g' j d = 0 := by
      have := congrArg (fun f : StrongDual ℝ Z ↦ f d) hsum
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, zero_apply] at this
      refine (Finset.sum_congr rfl fun j hj ↦ by rw [h_eq j hj]).symm.trans this
    have h_nonpos : ∀ j ∈ activeSet g zBar, lam j * g' j d ≤ 0 := fun j hj ↦
      mul_nonpos_of_nonneg_of_nonpos (hx j hj).1 (hd j hj).le
    have hi_zero := (Finset.sum_eq_zero_iff_of_nonpos h_nonpos).1 h0 i hi
    exact (mul_eq_zero.1 hi_zero).resolve_right (hd i hi).ne

end StrictDiffAndMFCQ

end Papers.arxiv_2405_20737
