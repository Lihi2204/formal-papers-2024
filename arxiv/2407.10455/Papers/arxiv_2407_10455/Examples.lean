module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "On collectively L-weakly
   compact sets of operators", arXiv:2407.10455, https://arxiv.org/abs/2407.10455v2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLattice.Operators.PhillipsLemma
public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import Papers.arxiv_2407_10455.Defs
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import PaperLib.Analysis.Normed.BanachLattice.BandProjection
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Counterexamples and Distinguishing Examples for Collective Operator Classes

Formalization of Section 2 remarks and examples of `arXiv:2407.10455v2` (Eduard Emelyanov,
*On collectively L-weakly compact sets of operators*), in `namespace Papers.arxiv_2407_10455`:

- Remark (`main.tex:259-261`): `rankOneL1Seq` and `normalizedRankOneL1Ops`.
- `Example \ref{dual-in-example}` (`main.tex:283-321`): `dualExampleL1Op`,
  `dualExampleLInftyOp`, `dualExampleC0Op`, `dualExampleC0DualOp`.
- `Example \ref{example}` (`main.tex:323-332`):
  `exists_pairwise_disjoint_unit_nonneg_of_hasOrderContinuousNorm_not_finite`, `example323Op`,
  `example323_counterexample_of_not_finite_orderContinuousPart`,
  `not_finite_orderContinuousPart_lp_two`.

## Formalization Notes

- At `main.tex:288`, `‖T_n - T_m‖ = 2` (`n ≠ m`) is corrected to `‖T_n - T_m‖ = 1`
  (`norm_dualExampleL1Op_sub`, `norm_dualExampleL1Op_sub_ne_two`).
- At `main.tex:306-309`, collective weak compactness of `{T'_n}` is proved directly via
  Eberlein–Šmulian (`TauCeti.isCompact_closure_toWeakSpace_iff`), bypassing the refuted `Mwc` part
  of Corollary `CLW-MW-are-CWC`.
-/

public section

namespace Papers.arxiv_2407_10455

open Bornology Filter Function Metric PaperLib Set Topology
open scoped ENNReal Pointwise ZeroAtInfty

section Helpers
private lemma zero_lt_infty : (0 : ℝ≥0∞) < ∞ := by simp
private lemma lp_single_disjoint {p : ℝ≥0∞} {m n : ℕ} (hmn : m ≠ n) (a b : ℝ) :
    VectorLattice.Disjoint
      (lp.single (E := fun _ : ℕ ↦ ℝ) p m a) (lp.single (E := fun _ : ℕ ↦ ℝ) p n b) := by
  rw [VectorLattice.disjoint_iff]; ext k
  rw [lp.inf_apply, lp.abs_apply, lp.abs_apply, lp.coeFn_zero, Pi.zero_apply,
    lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2 <;> [exact absurd (h1.symm.trans h2) hmn; simp; simp; simp]
private lemma lp_single_sub_norm_eq_one_infty {m n : ℕ} (hmn : m ≠ n) :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) ∞ m (1 : ℝ) -
      lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ)‖ = 1 := by
  refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_) ?_
  · rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, lp.single_apply, Pi.single_apply,
      Pi.single_apply, Real.norm_eq_abs]
    split_ifs with h1 h2 <;> [exact absurd (h1.symm.trans h2) hmn; norm_num; norm_num; norm_num]
  · have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ m 1 -
      lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n 1) m
    rwa [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self, lp.single_apply_ne ∞ n 1 hmn,
      sub_zero, norm_one] at h
private lemma not_totallyBounded_of_dist_eq_one {X : Type*} [MetricSpace X] {f : ℕ → X}
    (hdist : ∀ m n, m ≠ n → dist (f m) (f n) = 1) : ¬ TotallyBounded (Set.range f) := by
  intro htb; obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp htb (1 / 2) (by norm_num)
  choose g hgt hgball using fun k ↦ mem_iUnion₂.mp (htcov (mem_range_self k))
  have := htfin.to_subtype
  obtain ⟨m, n, hne, hgn⟩ := Finite.exists_ne_map_eq_of_infinite fun k ↦ (⟨g k, hgt k⟩ : t)
  have hgn' : g m = g n := congrArg Subtype.val hgn
  linarith [hdist m n hne, dist_triangle_right (f m) (f n) (g n),
    hgn' ▸ Metric.mem_ball.mp (hgball m), Metric.mem_ball.mp (hgball n)]
private lemma isCompact_closure_of_subset_compact_smul {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {𝒯 : Set (X →L[ℝ] Y)} (y₀ : Y) (hsub : ∀ T ∈ 𝒯, ∀ x ∈ Metric.closedBall (0 : X) 1,
      ∃ c ∈ Metric.closedBall (0 : ℝ) 1, T x = c • y₀) :
    IsCompact (_root_.closure (pooledUnitBallImage 𝒯)) := by
  have hK := (isCompact_closedBall (0 : ℝ) 1).image
    (continuous_id.smul (continuous_const (y := y₀)))
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy ↦ ?_) hK.isClosed)
  obtain ⟨T, hT, x, hx, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
  obtain ⟨c, hc, hTeq⟩ := hsub T hT x hx; exact ⟨c, hc, hTeq.symm⟩
private lemma isCollectively_props_of_isCompact_closure {X F : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    [HasOrderContinuousNorm F] {𝒯 : Set (X →L[ℝ] F)}
    (hK : IsCompact (_root_.closure (pooledUnitBallImage 𝒯))) :
    ContinuousLinearMap.IsCollectivelyCompact 𝒯 ∧ IsCollectivelyLwc 𝒯 ∧
      IsCollectivelyWeaklyCompact 𝒯 ∧ IsCollectivelyLimited 𝒯 ∧
      IsCollectivelyAlmostLimited 𝒯 :=
  let hWcpt := hK.image (toWeakSpaceCLM ℝ F).continuous
  let hLim := isCollectivelyLimited_iff.mpr (NormedSpace.isLimited_of_isCompact_closure ℝ hK)
  ⟨(isCollectivelyCompact_iff_pooledUnitBallImage 𝒯).mpr
      (hK.totallyBounded.subset _root_.subset_closure),
    isCollectivelyLwc_iff.mpr (isLwcBoundedSet_iff.mpr
      ⟨hK.totallyBounded.isBounded.subset _root_.subset_closure,
        NormedSpace.isLwcSet_of_isCompact_closure_of_hasOrderContinuousNorm hK⟩),
    isCollectivelyWeaklyCompact_iff.mpr (isRelWeaklyCompactSet_iff.mpr (hWcpt.of_isClosed_subset
      isClosed_closure (closure_minimal (image_mono _root_.subset_closure) hWcpt.isClosed))),
    hLim, isCollectivelyAlmostLimited_iff.mpr
      (isAlmostLimitedSet_of_isLimited (isCollectivelyLimited_iff.mp hLim))⟩
private lemma isRelWeaklyCompactSet_image_linearIsometryEquiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) {A : Set X} : IsRelWeaklyCompactSet (e '' A) ↔ IsRelWeaklyCompactSet A := by
  rw [isRelWeaklyCompactSet_iff, isRelWeaklyCompactSet_iff,
    TauCeti.isCompact_closure_toWeakSpace_iff, TauCeti.isCompact_closure_toWeakSpace_iff]
  refine ⟨fun hY u hu ↦ ?_, fun hX v hv ↦ ?_⟩
  · obtain ⟨y, σ, hσ, hlim⟩ := hY (fun n ↦ e (u n)) fun n ↦ mem_image_of_mem e (hu n)
    exact ⟨e.symm y, σ, hσ, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim)
        (f.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)).congr fun n ↦ by
          change f (e.symm (e (u (σ n)))) = _; simp⟩
  · choose u hu huv using fun n ↦ (mem_image _ _ _).mp (hv n)
    obtain ⟨x, σ, hσ, hlim⟩ := hX u hu
    exact ⟨e x, σ, hσ, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun g ↦
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim)
        (g.comp e.toContinuousLinearEquiv.toContinuousLinearMap)).congr fun n ↦ by
          change g (e (u (σ n))) = _; rw [huv (σ n)]⟩
private lemma pooledUnitBallImage_intertwiner {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e₁ : X ≃ₗᵢ[ℝ] Z) (e₂ : Y ≃ₗᵢ[ℝ] W) {ι : Type*} (T : ι → X →L[ℝ] Y) (S : ι → Z →L[ℝ] W)
    (hinter : ∀ i x, e₂ (T i x) = S i (e₁ x)) :
    e₂ '' pooledUnitBallImage (Set.range T) = pooledUnitBallImage (Set.range S) := by
  ext w; simp only [mem_image, mem_pooledUnitBallImage_iff, mem_range, mem_closedBall_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, ⟨i, rfl⟩, x, hx, rfl⟩, rfl⟩
    exact ⟨S i, ⟨i, rfl⟩, e₁ x, by rwa [e₁.norm_map], (hinter i x).symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, z, hz, rfl⟩
    exact ⟨T i (e₁.symm z), ⟨T i, ⟨i, rfl⟩, e₁.symm z, by rwa [e₁.symm.norm_map], rfl⟩,
      by rw [hinter i (e₁.symm z), e₁.apply_symm_apply]⟩
private lemma not_isRelWeaklyCompactSet_lp_single_one : ¬ IsRelWeaklyCompactSet
    (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ))) := by
  intro hwc; rw [isRelWeaklyCompactSet_iff, TauCeti.isCompact_closure_toWeakSpace_iff] at hwc
  obtain ⟨x, σ, hσ, hlim⟩ := hwc _ fun n ↦ mem_range_self n
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hlim
  have hx0 : x = 0 := by
    ext m; let φm := lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top
      (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ m (1 : ℝ))
    have hval := tendsto_nhds_unique (hlim φm) (tendsto_const_nhds.congr' <|
      Filter.eventually_atTop.mpr ⟨m + 1, fun k hk ↦ by
        have hgt : m < σ k := lt_of_lt_of_le (Nat.lt_succ_self m) (hk.trans (hσ.id_le k))
        dsimp only [φm]
        rw [lp.dualEquiv_apply_single, lp.single_apply_ne ∞ m 1 hgt.ne', zero_mul]⟩)
    dsimp only [φm] at hval
    rwa [lp.dualEquiv_apply, tsum_eq_single m (fun i hi ↦ by
      rw [lp.single_apply_ne ∞ m 1 hi, zero_mul]), lp.single_apply_self, one_mul] at hval
  let oneInfty : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨fun _ ↦ (1 : ℝ), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩⟩
  have hφ1 := hlim (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top oneInfty)
  simp_rw [show ∀ k, (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top oneInfty)
      (lp.single (E := fun _ : ℕ ↦ ℝ) 1 (σ k) (1 : ℝ)) = 1 from
    fun k ↦ by rw [lp.dualEquiv_apply_single, one_mul], hx0, map_zero] at hφ1
  exact one_ne_zero (tendsto_const_nhds_iff.mp hφ1)
end Helpers

/-! ### Part 1: Normalized Rank-One Operators on `ℓ¹` (Remark) -/

section RankOneL1Remark
/-- The sequence of normalized rank-one operators `x ↦ x 0 • e_n` on `ℓ¹(ℕ, ℝ)`. -/
noncomputable def rankOneL1Seq (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  (lp.evalCLM (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) (p := 1) 0).smulRight
    (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ))
lemma rankOneL1Seq_def (n : ℕ) : rankOneL1Seq n = (lp.evalCLM (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
    (p := 1) 0).smulRight (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)) := rankOneL1Seq.eq_1 n
@[simp] lemma rankOneL1Seq_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    rankOneL1Seq n x = x 0 • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ) := by
  rw [rankOneL1Seq_def]; rfl
/-- Every `rankOneL1Seq n` has operator norm `1`. -/
theorem norm_rankOneL1Seq (n : ℕ) : ‖rankOneL1Seq n‖ = 1 :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [rankOneL1Seq_apply, norm_smul, lp.norm_single zero_lt_one, norm_one, mul_one, one_mul]
      exact lp.norm_apply_le_norm (by norm_num) x 0)
    (by simpa [rankOneL1Seq_apply, lp.norm_single zero_lt_one] using
      (rankOneL1Seq n).le_opNorm (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ)))
/-- Every `rankOneL1Seq n` has rank `1`. -/
theorem finrank_range_rankOneL1Seq (n : ℕ) : Module.finrank ℝ (LinearMap.range (rankOneL1Seq n :
    lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)) = 1 := by
  have hrange : LinearMap.range (rankOneL1Seq n :
      lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1) =
      Submodule.span ℝ {lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)} :=
    le_antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ (rankOneL1Seq_apply n x).symm ▸
        Submodule.smul_mem _ (x 0) (Submodule.subset_span (mem_singleton _)))
      (Submodule.span_le.mpr (singleton_subset_iff.mpr
        ⟨lp.single 1 0 1, by change rankOneL1Seq n (lp.single 1 0 1) = _; simp⟩))
  rw [hrange]; exact finrank_span_singleton fun h0 ↦ one_ne_zero (α := ℝ)
    (by simpa [lp.single_apply_self] using congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 1 ↦ z n) h0)

/-- The set of all normalized rank-one operators on `ℓ¹(ℕ, ℝ)`. -/
def normalizedRankOneL1Ops : Set (lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1) :=
  {T : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 | ‖T‖ = 1 ∧ Module.finrank ℝ
    (LinearMap.range (T : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)) = 1}
lemma normalizedRankOneL1Ops_def : normalizedRankOneL1Ops =
    {T : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 | ‖T‖ = 1 ∧ Module.finrank ℝ
      (LinearMap.range (T : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)) = 1} :=
  normalizedRankOneL1Ops.eq_1
@[simp] lemma mem_normalizedRankOneL1Ops_iff
    {T : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1} :
    T ∈ normalizedRankOneL1Ops ↔ ‖T‖ = 1 ∧ Module.finrank ℝ
      (LinearMap.range (T : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)) = 1 := by
  rw [normalizedRankOneL1Ops_def]; rfl
/-- Each `rankOneL1Seq n` belongs to `normalizedRankOneL1Ops`. -/
theorem rankOneL1Seq_mem_normalizedRankOneL1Ops (n : ℕ) :
    rankOneL1Seq n ∈ normalizedRankOneL1Ops :=
  mem_normalizedRankOneL1Ops_iff.mpr ⟨norm_rankOneL1Seq n, finrank_range_rankOneL1Seq n⟩
/-- The range of `rankOneL1Seq` is contained in `normalizedRankOneL1Ops`. -/
theorem range_rankOneL1Seq_subset_normalizedRankOneL1Ops :
    Set.range rankOneL1Seq ⊆ normalizedRankOneL1Ops := by
  rintro _ ⟨n, rfl⟩; exact rankOneL1Seq_mem_normalizedRankOneL1Ops n

/-- Every normalized rank-one operator on `ℓ¹` is compact, weakly compact, `Lwc`, limited,
and almost limited. -/
theorem individual_props_of_mem_normalizedRankOneL1Ops
    {T : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1} (hT : T ∈ normalizedRankOneL1Ops) :
    IsCompactOperator T ∧ T.IsWeaklyCompact ∧ ContinuousLinearMap.IsLwcOp T ∧
      IsLimitedOp T ∧ IsAlmostLimitedOp T := by
  have : HasOrderContinuousNorm (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.hasOrderContinuousNorm_of_ne_top ENNReal.one_ne_top
  have hC : IsCompactOperator T := LinearMap.HasFiniteRange.isCompactOperator
    (Module.Finite.iff_fg.mp (Module.finite_of_finrank_pos
      (by rw [(mem_normalizedRankOneL1Ops_iff.mp hT).2]; exact Nat.one_pos)))
  have hK := hC.isCompact_closure_image_closedBall 1
  have hLim := isLimitedOp_iff.mpr (NormedSpace.isLimited_of_isCompact_closure ℝ hK)
  exact ⟨hC, hC.isWeaklyCompact, ContinuousLinearMap.isLwcOp_iff.mpr
      (NormedSpace.isLwcSet_of_isCompact_closure_of_hasOrderContinuousNorm hK),
    hLim, isAlmostLimitedOp_iff.mpr (isAlmostLimitedSet_of_isLimited (isLimitedOp_iff.mp hLim))⟩
/-- Each `rankOneL1Seq n` is compact. -/
theorem isCompactOperator_rankOneL1Seq (n : ℕ) : IsCompactOperator (rankOneL1Seq n) :=
  (individual_props_of_mem_normalizedRankOneL1Ops (rankOneL1Seq_mem_normalizedRankOneL1Ops n)).1
/-- Each `rankOneL1Seq n` is weakly compact. -/
theorem isWeaklyCompact_rankOneL1Seq (n : ℕ) : (rankOneL1Seq n).IsWeaklyCompact :=
  (individual_props_of_mem_normalizedRankOneL1Ops
    (rankOneL1Seq_mem_normalizedRankOneL1Ops n)).2.1
/-- Each `rankOneL1Seq n` is L-weakly compact. -/
theorem isLwcOp_rankOneL1Seq (n : ℕ) : ContinuousLinearMap.IsLwcOp (rankOneL1Seq n) :=
  (individual_props_of_mem_normalizedRankOneL1Ops
    (rankOneL1Seq_mem_normalizedRankOneL1Ops n)).2.2.1
/-- Each `rankOneL1Seq n` is limited. -/
theorem isLimitedOp_rankOneL1Seq (n : ℕ) : IsLimitedOp (rankOneL1Seq n) :=
  (individual_props_of_mem_normalizedRankOneL1Ops
    (rankOneL1Seq_mem_normalizedRankOneL1Ops n)).2.2.2.1
/-- Each `rankOneL1Seq n` is almost limited. -/
theorem isAlmostLimitedOp_rankOneL1Seq (n : ℕ) : IsAlmostLimitedOp (rankOneL1Seq n) :=
  (individual_props_of_mem_normalizedRankOneL1Ops
    (rankOneL1Seq_mem_normalizedRankOneL1Ops n)).2.2.2.2

private lemma lp_single_one_mem_pooledUnitBallImage_rankOneL1Seq (n : ℕ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ) ∈ pooledUnitBallImage (Set.range rankOneL1Seq) :=
  mem_pooledUnitBallImage_iff.mpr ⟨rankOneL1Seq n, mem_range_self n,
    lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ),
    by rw [mem_closedBall_zero_iff, lp.norm_single zero_lt_one, norm_one],
    by rw [rankOneL1Seq_apply, lp.single_apply_self, one_smul]⟩
/-- `Set.range rankOneL1Seq` is not collectively L-weakly compact. -/
theorem not_isCollectivelyLwc_range_rankOneL1Seq :
    ¬ IsCollectivelyLwc (Set.range rankOneL1Seq) := by
  intro hLwc; rw [isCollectivelyLwc_iff, isLwcBoundedSet_iff, NormedSpace.isLwcSet_iff] at hLwc
  have hlim := hLwc.2 (fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ))
    (fun n ↦ ⟨_, lp_single_one_mem_pooledUnitBallImage_rankOneL1Seq n, le_rfl⟩)
    fun m n hmn ↦ lp_single_disjoint hmn 1 1
  simp_rw [show ∀ n : ℕ, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)‖ = 1 from
    fun n ↦ by rw [lp.norm_single zero_lt_one, norm_one]] at hlim
  exact one_ne_zero (tendsto_const_nhds_iff.mp hlim)
/-- `Set.range rankOneL1Seq` is not collectively weakly compact. -/
theorem not_isCollectivelyWeaklyCompact_range_rankOneL1Seq :
    ¬ IsCollectivelyWeaklyCompact (Set.range rankOneL1Seq) := fun hwc ↦
  not_isRelWeaklyCompactSet_lp_single_one ((isCollectivelyWeaklyCompact_iff.mp hwc).subset
    fun _ ⟨n, hn⟩ ↦ hn ▸ lp_single_one_mem_pooledUnitBallImage_rankOneL1Seq n)
/-- `Set.range rankOneL1Seq` is not collectively almost limited. -/
theorem not_isCollectivelyAlmostLimited_range_rankOneL1Seq :
    ¬ IsCollectivelyAlmostLimited (Set.range rankOneL1Seq) := by
  intro hal; rw [isCollectivelyAlmostLimited_iff, isAlmostLimitedSet_iff] at hal
  let f : ℕ → OrderedDual (lp (fun _ : ℕ ↦ ℝ) 1) := fun n ↦ OrderedDual.toOrderedDual
    (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ)))
  have hf_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) : OrderedDual.ofOrderedDual (f n) x = x n := by
    dsimp only [f]; rw [OrderedDual.ofOrderedDual_toOrderedDual, lp.dualEquiv_apply,
      tsum_eq_single n (fun i hi ↦ by rw [lp.single_apply_ne ∞ n 1 hi, zero_mul]),
      lp.single_apply_self, one_mul]
  have hf0 (n : ℕ) : 0 ≤ f n := OrderedDual.nonneg_iff.mpr fun x hx ↦
    (hf_apply n x).symm ▸ lp.nonneg_iff.mp hx n
  have hf_null (x : lp (fun _ : ℕ ↦ ℝ) 1) : Tendsto (fun n ↦ OrderedDual.ofOrderedDual (f n) x)
      atTop (𝓝 0) := by
    simp_rw [hf_apply, ← Nat.cofinite_eq_atTop]
    exact (lp.memℓp x).summable_of_one.tendsto_cofinite_zero
  have hf_disj (m n : ℕ) (hmn : m ≠ n) : VectorLattice.Disjoint (f m) (f n) := by
    rw [VectorLattice.disjoint_iff_of_nonneg (hf0 m) (hf0 n)]
    refine le_antisymm (fun x hx ↦ ?_) (le_inf (hf0 m) (hf0 n)); rw [map_zero, zero_apply]
    let y : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (x n)
    have hyx : y ≤ x := lp.le_def.mpr fun i ↦ by
      dsimp only [y]; rw [lp.single_apply, Pi.single_apply]
      split_ifs with h <;> [rw [h]; exact lp.nonneg_iff.mp hx i]
    have h1 := (inf_le_left : f m ⊓ f n ≤ f m) y
      (lp.single_nonneg_iff.mpr (lp.nonneg_iff.mp hx n))
    have h2 := (inf_le_right : f m ⊓ f n ≤ f n) (x - y) (sub_nonneg.mpr hyx)
    dsimp only [y] at h1 h2; rw [hf_apply, lp.single_apply, Pi.single_eq_of_ne hmn] at h1
    rw [hf_apply, lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self, sub_self] at h2
    simpa only [← map_add, add_sub_cancel, add_zero] using add_le_add h1 h2
  obtain ⟨N, hN⟩ := hal.2 f hf_null hf_disj (1 / 2) (by norm_num)
  have hbad := hN N le_rfl _ (lp_single_one_mem_pooledUnitBallImage_rankOneL1Seq N)
  rw [hf_apply, lp.single_apply_self, abs_one] at hbad; norm_num at hbad
private lemma pooledUnitBall_range_rankOneL1Seq_subset :
    pooledUnitBallImage (Set.range rankOneL1Seq) ⊆ pooledUnitBallImage normalizedRankOneL1Ops :=
  pooledUnitBallImage_mono range_rankOneL1Seq_subset_normalizedRankOneL1Ops
/-- `Set.range rankOneL1Seq` is not collectively limited. -/
theorem not_isCollectivelyLimited_range_rankOneL1Seq :
    ¬ IsCollectivelyLimited (Set.range rankOneL1Seq) := fun hlim ↦
  not_isCollectivelyAlmostLimited_range_rankOneL1Seq (isCollectivelyAlmostLimited_iff.mpr
    (isAlmostLimitedSet_of_isLimited (isCollectivelyLimited_iff.mp hlim)))
/-- `normalizedRankOneL1Ops` is not collectively L-weakly compact. -/
theorem not_isCollectivelyLwc_normalizedRankOneL1Ops :
    ¬ IsCollectivelyLwc normalizedRankOneL1Ops := fun h ↦ not_isCollectivelyLwc_range_rankOneL1Seq
  (isCollectivelyLwc_iff.mpr ((isCollectivelyLwc_iff.mp h).subset
    pooledUnitBall_range_rankOneL1Seq_subset))
/-- `normalizedRankOneL1Ops` is not collectively weakly compact. -/
theorem not_isCollectivelyWeaklyCompact_normalizedRankOneL1Ops :
    ¬ IsCollectivelyWeaklyCompact normalizedRankOneL1Ops := fun h ↦
  not_isCollectivelyWeaklyCompact_range_rankOneL1Seq (isCollectivelyWeaklyCompact_iff.mpr
    ((isCollectivelyWeaklyCompact_iff.mp h).subset pooledUnitBall_range_rankOneL1Seq_subset))
/-- `normalizedRankOneL1Ops` is not collectively almost limited. -/
theorem not_isCollectivelyAlmostLimited_normalizedRankOneL1Ops :
    ¬ IsCollectivelyAlmostLimited normalizedRankOneL1Ops := fun h ↦
  not_isCollectivelyAlmostLimited_range_rankOneL1Seq (isCollectivelyAlmostLimited_iff.mpr
    ((isCollectivelyAlmostLimited_iff.mp h).subset pooledUnitBall_range_rankOneL1Seq_subset))
/-- `normalizedRankOneL1Ops` is not collectively limited. -/
theorem not_isCollectivelyLimited_normalizedRankOneL1Ops :
    ¬ IsCollectivelyLimited normalizedRankOneL1Ops := fun h ↦
  not_isCollectivelyLimited_range_rankOneL1Seq (isCollectivelyLimited_iff.mpr
    ((isCollectivelyLimited_iff.mp h).subset pooledUnitBall_range_rankOneL1Seq_subset))
end RankOneL1Remark

/-! ### Part 2: `Example \ref{dual-in-example}` on `ℓ¹`, `ℓ^∞`, and `c₀` -/

section DualExample
/-- Operators `T_n x = x_n e_0` on `ℓ¹(ℕ, ℝ)`. -/
noncomputable def dualExampleL1Op (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  (lp.evalCLM (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) (p := 1) n).smulRight
    (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ))
lemma dualExampleL1Op_def (n : ℕ) : dualExampleL1Op n = (lp.evalCLM (𝕜 := ℝ)
    (E := fun _ : ℕ ↦ ℝ) (p := 1) n).smulRight (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ)) :=
  dualExampleL1Op.eq_1 n
@[simp] lemma dualExampleL1Op_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    dualExampleL1Op n x = x n • lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ) := by
  rw [dualExampleL1Op_def]; rfl
/-- `{dualExampleL1Op n}` is collectively compact, L-weakly compact, weakly compact, limited,
and almost limited. -/
theorem collective_props_range_dualExampleL1Op :
    ContinuousLinearMap.IsCollectivelyCompact (Set.range dualExampleL1Op) ∧
      IsCollectivelyLwc (Set.range dualExampleL1Op) ∧
      IsCollectivelyWeaklyCompact (Set.range dualExampleL1Op) ∧
      IsCollectivelyLimited (Set.range dualExampleL1Op) ∧
      IsCollectivelyAlmostLimited (Set.range dualExampleL1Op) := by
  have : HasOrderContinuousNorm (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.hasOrderContinuousNorm_of_ne_top ENNReal.one_ne_top
  refine isCollectively_props_of_isCompact_closure (isCompact_closure_of_subset_compact_smul
    (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ)) (by
      rintro _ ⟨n, rfl⟩ x hx
      exact ⟨x n, by
        rw [mem_closedBall_zero_iff]
        exact (lp.norm_apply_le_norm (by norm_num) x n).trans (mem_closedBall_zero_iff.mp hx),
        dualExampleL1Op_apply n x⟩))
/-- `{dualExampleL1Op n}` is collectively compact. -/
theorem isCollectivelyCompact_range_dualExampleL1Op :
    ContinuousLinearMap.IsCollectivelyCompact (Set.range dualExampleL1Op) :=
  collective_props_range_dualExampleL1Op.1
/-- `{dualExampleL1Op n}` is collectively L-weakly compact. -/
theorem isCollectivelyLwc_range_dualExampleL1Op : IsCollectivelyLwc (Set.range dualExampleL1Op) :=
  collective_props_range_dualExampleL1Op.2.1
/-- `{dualExampleL1Op n}` is collectively weakly compact. -/
theorem isCollectivelyWeaklyCompact_range_dualExampleL1Op :
    IsCollectivelyWeaklyCompact (Set.range dualExampleL1Op) :=
  collective_props_range_dualExampleL1Op.2.2.1
/-- `{dualExampleL1Op n}` is collectively limited. -/
theorem isCollectivelyLimited_range_dualExampleL1Op :
    IsCollectivelyLimited (Set.range dualExampleL1Op) :=
  collective_props_range_dualExampleL1Op.2.2.2.1
/-- `{dualExampleL1Op n}` is collectively almost limited. -/
theorem isCollectivelyAlmostLimited_range_dualExampleL1Op :
    IsCollectivelyAlmostLimited (Set.range dualExampleL1Op) :=
  collective_props_range_dualExampleL1Op.2.2.2.2
/-- Erratum repair: for `m ≠ n`, `‖T_n - T_m‖ = 1` (and not `2`). -/
theorem norm_dualExampleL1Op_sub {m n : ℕ} (hmn : m ≠ n) :
    ‖dualExampleL1Op n - dualExampleL1Op m‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [sub_apply, dualExampleL1Op_apply, dualExampleL1Op_apply, ← sub_smul, norm_smul,
      lp.norm_single zero_lt_one, norm_one, mul_one, one_mul, Real.norm_eq_abs]
    have hsum := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) x {n, m}
    simp only [ENNReal.toReal_one, Real.rpow_one, Finset.sum_pair hmn.symm, Real.norm_eq_abs]
      at hsum
    exact (abs_sub (x n) (x m)).trans hsum
  · have hle := (dualExampleL1Op n - dualExampleL1Op m).le_opNorm (lp.single 1 n (1 : ℝ))
    rwa [sub_apply, dualExampleL1Op_apply, dualExampleL1Op_apply, lp.single_apply_self,
      lp.single_apply_ne 1 n 1 hmn, one_smul, zero_smul, sub_zero, lp.norm_single zero_lt_one,
      lp.norm_single zero_lt_one, norm_one, mul_one] at hle
/-- For `m ≠ n`, `‖dualExampleL1Op n - dualExampleL1Op m‖ ≠ 2`. -/
theorem norm_dualExampleL1Op_sub_ne_two {m n : ℕ} (hmn : m ≠ n) :
    ‖dualExampleL1Op n - dualExampleL1Op m‖ ≠ 2 := by rw [norm_dualExampleL1Op_sub hmn]; norm_num
/-- `{dualExampleL1Op n}` is not norm totally bounded. -/
theorem not_totallyBounded_range_dualExampleL1Op : ¬ TotallyBounded (Set.range dualExampleL1Op) :=
  not_totallyBounded_of_dist_eq_one fun _ _ hmn ↦ by
    rw [dist_eq_norm, norm_dualExampleL1Op_sub hmn.symm]
/-- `ℓ^∞` conjugate `T'_n f = f_0 e_n` of `dualExampleL1Op n`. -/
noncomputable def dualExampleLInftyOp (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
  (lp.evalCLM (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) (p := ∞) 0).smulRight
    (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ))
lemma dualExampleLInftyOp_def (n : ℕ) : dualExampleLInftyOp n = (lp.evalCLM (𝕜 := ℝ)
    (E := fun _ : ℕ ↦ ℝ) (p := ∞) 0).smulRight (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ)) :=
  dualExampleLInftyOp.eq_1 n
@[simp] lemma dualExampleLInftyOp_apply (n : ℕ) (f : lp (fun _ : ℕ ↦ ℝ) ∞) :
    dualExampleLInftyOp n f = f 0 • lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ) := by
  rw [dualExampleLInftyOp_def]; rfl
/-- Exact intertwiner between `dualExampleLInftyOp n` and `(dualExampleL1Op n).precomp ℝ`. -/
theorem dualExampleLInftyOp_intertwines (n : ℕ) (f : lp (fun _ : ℕ ↦ ℝ) ∞) :
    (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top) (dualExampleLInftyOp n f) =
      (ContinuousLinearMap.precomp ℝ (dualExampleL1Op n) :
        StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
        ((lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top) f) := by
  ext x; rw [lp.dualEquiv_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, dualExampleL1Op_apply, map_smul, smul_eq_mul,
    lp.dualEquiv_apply_single, mul_one, dualExampleLInftyOp_apply, tsum_eq_single n]
  · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_self, one_mul, mul_comm]
  · intro i hi; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.single_apply_ne ∞ n 1 hi, mul_zero, zero_mul]
/-- Operator-level intertwining between `dualExampleLInftyOp n` and `(dualExampleL1Op n).precomp`.
-/
theorem dualExampleLInftyOp_intertwines_comp (n : ℕ) :
    (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (dualExampleLInftyOp n) =
      (ContinuousLinearMap.precomp ℝ (dualExampleL1Op n) :
        StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) →L[ℝ]
          StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)).comp
        (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top).toContinuousLinearEquiv.toContinuousLinearMap :=
  by ext f x; exact DFunLike.congr_fun (dualExampleLInftyOp_intertwines n f) x
private lemma pooledUnitBallImage_dualExampleLInftyOp_eq_precomp :
    (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top) ''
        pooledUnitBallImage (Set.range dualExampleLInftyOp) =
      pooledUnitBallImage (Set.range (fun n ↦
        (ContinuousLinearMap.precomp ℝ (dualExampleL1Op n) :
          StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)))) :=
  pooledUnitBallImage_intertwiner _ _ dualExampleLInftyOp _ dualExampleLInftyOp_intertwines
/-- Every vector in the pooled unit-ball image of `{dualExampleLInftyOp n}` lies in `[-e_n, e_n]`
and vanishes at infinity (`c₀`). -/
theorem pooledUnitBallImage_range_dualExampleLInftyOp_subset_c0
    {y : lp (fun _ : ℕ ↦ ℝ) ∞} (hy : y ∈ pooledUnitBallImage (Set.range dualExampleLInftyOp)) :
    (∃ n : ℕ, y ∈ Set.Icc (-lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ))
        (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ))) ∧ Tendsto (fun k ↦ y k) atTop (𝓝 0) := by
  obtain ⟨_, ⟨n, rfl⟩, f, hf, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
  have hf0 : |f 0| ≤ 1 := Real.norm_eq_abs _ ▸
    (lp.norm_apply_le_norm ENNReal.top_ne_zero f 0).trans (mem_closedBall_zero_iff.mp hf)
  refine ⟨⟨n, lp.le_def.mpr fun k ↦ ?_, lp.le_def.mpr fun k ↦ ?_⟩,
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨n + 1, fun k hk ↦ by
      change (0 : ℝ) = (dualExampleLInftyOp n f) k
      rw [dualExampleLInftyOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.single_apply_ne ∞ n 1 (by omega), mul_zero]⟩)⟩
  · rw [lp.coeFn_neg, Pi.neg_apply, dualExampleLInftyOp_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.single_apply, Pi.single_apply]; split_ifs <;> linarith [abs_le.mp hf0]
  · rw [dualExampleLInftyOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
      Pi.single_apply]; split_ifs <;> simp only [mul_one, mul_zero, le_rfl]
    exact (le_abs_self (f 0)).trans hf0
/-- `{T'_n}` on `ℓ^∞` is collectively limited (via Phillips' lemma). -/
theorem isCollectivelyLimited_range_dualExampleLInftyOp :
    IsCollectivelyLimited (Set.range dualExampleLInftyOp) := by
  rw [isCollectivelyLimited_iff, NormedSpace.isLimited_iff_forall_tendsto]
  have hf0 {f : lp (fun _ : ℕ ↦ ℝ) ∞} (hf : f ∈ closedBall 0 1) : |f 0| ≤ 1 :=
    Real.norm_eq_abs _ ▸ (lp.norm_apply_le_norm ENNReal.top_ne_zero f 0).trans
      (mem_closedBall_zero_iff.mp hf)
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨1, fun y hy ↦ ?_⟩, fun φ hφ ε hε ↦ ?_⟩
  · obtain ⟨_, ⟨n, rfl⟩, f, hf, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
    rw [dualExampleLInftyOp_apply, norm_smul, lp.norm_single zero_lt_infty, norm_one, mul_one,
      Real.norm_eq_abs]; exact hf0 hf
  · obtain ⟨hsum, hlim⟩ := lp.phillips_lemma φ hφ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨N, fun k hk y hy ↦ ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, f, hf, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
    have hlt := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hlt
    rw [dualExampleLInftyOp_apply, map_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (hf0 hf)).trans
      ((hsum k).le_tsum n fun _ _ ↦ abs_nonneg _)).trans_lt hlt
/-- The precomposition adjoints `(dualExampleL1Op n).precomp ℝ` are collectively limited on
`StrongDual ℝ ℓ¹`. -/
theorem isCollectivelyLimited_range_dualExampleL1Op_precomp :
    IsCollectivelyLimited (Set.range (fun n ↦
      (ContinuousLinearMap.precomp ℝ (dualExampleL1Op n) :
        StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)))) := by
  rw [isCollectivelyLimited_iff, ← pooledUnitBallImage_dualExampleLInftyOp_eq_precomp]
  exact (isCollectivelyLimited_iff.mp isCollectivelyLimited_range_dualExampleLInftyOp).image
    (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top).toContinuousLinearEquiv.toContinuousLinearMap
/-- `{T'_n}` on `ℓ^∞` is not collectively compact. -/
theorem not_isCollectivelyCompact_range_dualExampleLInftyOp :
    ¬ ContinuousLinearMap.IsCollectivelyCompact (Set.range dualExampleLInftyOp) := by
  rw [isCollectivelyCompact_iff_pooledUnitBallImage]
  refine fun htb ↦ not_totallyBounded_of_dist_eq_one
    (fun m n hmn ↦ by rw [dist_eq_norm, lp_single_sub_norm_eq_one_infty hmn]) (htb.subset ?_)
  rintro _ ⟨n, rfl⟩
  exact mem_pooledUnitBallImage_iff.mpr ⟨dualExampleLInftyOp n, mem_range_self n,
    lp.single (E := fun _ : ℕ ↦ ℝ) ∞ 0 (1 : ℝ),
    by rw [mem_closedBall_zero_iff, lp.norm_single zero_lt_infty, norm_one],
    by rw [dualExampleLInftyOp_apply, lp.single_apply_self, one_smul]⟩
/-- The precomposition adjoints `(dualExampleL1Op n).precomp ℝ` are not collectively compact on
`StrongDual ℝ ℓ¹`. -/
theorem not_isCollectivelyCompact_range_dualExampleL1Op_precomp :
    ¬ ContinuousLinearMap.IsCollectivelyCompact (Set.range (fun n ↦
      (ContinuousLinearMap.precomp ℝ (dualExampleL1Op n) :
        StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)))) := by
  rw [isCollectivelyCompact_iff_pooledUnitBallImage,
    ← pooledUnitBallImage_dualExampleLInftyOp_eq_precomp, totallyBounded_image_iff
      (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top).isometry.isUniformInducing]
  exact (isCollectivelyCompact_iff_pooledUnitBallImage _).not.mp
    not_isCollectivelyCompact_range_dualExampleLInftyOp

/-- Direct proof via Eberlein–Šmulian that `{T'_n}` on `ℓ^∞` is collectively weakly compact,
avoiding any reliance on collective M-weak compactness. -/
theorem isCollectivelyWeaklyCompact_range_dualExampleLInftyOp :
    IsCollectivelyWeaklyCompact (Set.range dualExampleLInftyOp) := by
  rw [isCollectivelyWeaklyCompact_iff, isRelWeaklyCompactSet_iff,
    TauCeti.isCompact_closure_toWeakSpace_iff]
  intro u hu
  choose T hT f hf hTf using fun k ↦ mem_pooledUnitBallImage_iff.mp (hu k)
  choose n hn using fun k ↦ mem_range.mp (hT k)
  have hu_eq (k) : u k = f k 0 • lp.single (E := fun _ : ℕ ↦ ℝ) ∞ (n k) (1 : ℝ) := by
    rw [← hTf k, ← hn k, dualExampleLInftyOp_apply]
  have hc_mem (k) : f k 0 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp <| Real.norm_eq_abs _ ▸
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (f k) 0).trans (mem_closedBall_zero_iff.mp (hf k))
  by_cases hrep : ∃ m : ℕ, Set.Infinite {k : ℕ | n k = m}
  · obtain ⟨m, hm⟩ := hrep
    have hstep : ∀ M : ℕ, ∃ k, M < k ∧ n k = m := fun M ↦
      let ⟨k, hkm, hkM⟩ := (not_bddAbove_iff.mp hm.not_bddAbove) M; ⟨k, hkM, hkm⟩
    let σ₁ : ℕ → ℕ := Nat.rec (hstep 0).choose fun _ p ↦ (hstep p).choose
    have hσ₁_eq (k) : n (σ₁ k) = m := by
      cases k <;> [exact (hstep 0).choose_spec.2; exact (hstep (σ₁ _)).choose_spec.2]
    obtain ⟨c₀, _, σ₂, hσ₂_mono, hc₀⟩ := isCompact_Icc.isSeqCompact fun k ↦ hc_mem (σ₁ k)
    refine ⟨c₀ • lp.single (E := fun _ : ℕ ↦ ℝ) ∞ m (1 : ℝ), σ₁ ∘ σ₂,
      (strictMono_nat_of_lt_succ fun k ↦ (hstep (σ₁ k)).choose_spec.1).comp hσ₂_mono,
      ((toWeakSpaceCLM ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)).continuous.tendsto _).comp ?_⟩
    rw [show (fun k ↦ u ((σ₁ ∘ σ₂) k)) = fun k ↦ f (σ₁ (σ₂ k)) 0 • lp.single ∞ m (1 : ℝ) by
      ext k; simp [hu_eq, hσ₁_eq]]
    exact hc₀.smul tendsto_const_nhds
  · push Not at hrep; refine ⟨0, id, strictMono_id, ?_⟩
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro g; rw [map_zero]
    have hn_atTop : Tendsto n atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨K, hK⟩ := ((Finset.range M).finite_toSet.biUnion fun m _ ↦ hrep m).bddAbove
      exact ⟨K + 1, fun k hk ↦ by_contra fun hlt ↦
        by have := hK (mem_biUnion (Finset.mem_range.mpr (not_le.mp hlt)) rfl); omega⟩
    let g₀ := g.comp (ZeroAtInftyContinuousMap.toLpInfty ℝ).toContinuousLinearMap
    have hg_null : Tendsto (fun m ↦ ‖g (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ m (1 : ℝ))‖)
        atTop (𝓝 0) := by
      have heq (m : ℕ) : g₀ (ZeroAtInftyContinuousMap.single m (1 : ℝ)) =
          g (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ m (1 : ℝ)) := by
        dsimp only [g₀]; rw [ContinuousLinearMap.comp_apply]; congr 1; ext i
        simp [ZeroAtInftyContinuousMap.toLpInfty_apply, ZeroAtInftyContinuousMap.single_apply,
          lp.single_apply, Pi.single_apply]
      simp_rw [← heq, ← Nat.cofinite_eq_atTop]
      exact (ZeroAtInftyContinuousMap.summable_norm_apply_single_one g₀).tendsto_cofinite_zero
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (by rw [id_eq, hu_eq k, map_smul, norm_smul, Real.norm_eq_abs]; exact
        mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr (hc_mem k)))) (hg_null.comp hn_atTop)
/-- The precomposition adjoints `(dualExampleL1Op n).precomp ℝ` are collectively weakly compact on
`StrongDual ℝ ℓ¹`. -/
theorem isCollectivelyWeaklyCompact_range_dualExampleL1Op_precomp :
    IsCollectivelyWeaklyCompact (Set.range (fun n ↦
      (ContinuousLinearMap.precomp ℝ (dualExampleL1Op n) :
        StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)))) := by
  rw [isCollectivelyWeaklyCompact_iff, ← pooledUnitBallImage_dualExampleLInftyOp_eq_precomp,
    isRelWeaklyCompactSet_image_linearIsometryEquiv]
  exact isCollectivelyWeaklyCompact_iff.mp isCollectivelyWeaklyCompact_range_dualExampleLInftyOp
/-- `{T'_n}` on `ℓ^∞` is collectively `Mwc`. -/
theorem isCollectivelyMwc_range_dualExampleLInftyOp :
    IsCollectivelyMwc (Set.range dualExampleLInftyOp) := by
  rw [isCollectivelyMwc_iff]
  refine ⟨isBounded_pooledUnitBallImage_iff.mp
      (isCollectivelyLimited_iff.mp isCollectivelyLimited_range_dualExampleLInftyOp).isBounded,
    fun x _ hdisj ε hε ↦ ?_⟩
  have hAtMostOne {m n} (hmn : m ≠ n) : x m 0 = 0 ∨ x n 0 = 0 := by
    have h0 : (|x m| ⊓ |x n|) 0 = 0 := by
      have := hdisj m n hmn; rw [VectorLattice.disjoint_iff] at this; rw [this]; rfl
    rw [lp.inf_apply, lp.abs_apply, lp.abs_apply] at h0
    rcases le_total |x m 0| |x n 0| with hle | hle
    · left; rwa [min_eq_left hle, abs_eq_zero] at h0
    · right; rwa [min_eq_right hle, abs_eq_zero] at h0
  rcases em (∃ k₀ : ℕ, x k₀ 0 ≠ 0) with ⟨k₀, hk₀⟩ | hex
  · exact ⟨k₀ + 1, fun k hk T ⟨n, hn⟩ ↦ by subst hn; rwa [dualExampleLInftyOp_apply,
      (hAtMostOne (by omega)).resolve_left hk₀, zero_smul, norm_zero]⟩
  · push Not at hex; exact ⟨0, fun k _ T ⟨n, hn⟩ ↦ by
      subst hn; rwa [dualExampleLInftyOp_apply, hex k, zero_smul, norm_zero]⟩
/-- Operators `S_n x = x_n e_0` on `c₀ = C₀(ℕ, ℝ)`. -/
noncomputable def dualExampleC0Op (n : ℕ) : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ) :=
  (ZeroAtInftyContinuousMap.evalCLM ℝ n).smulRight (ZeroAtInftyContinuousMap.single 0 (1 : ℝ))
lemma dualExampleC0Op_def (n : ℕ) : dualExampleC0Op n =
    (ZeroAtInftyContinuousMap.evalCLM ℝ n).smulRight
      (ZeroAtInftyContinuousMap.single 0 (1 : ℝ)) := dualExampleC0Op.eq_1 n
@[simp] lemma dualExampleC0Op_apply (n : ℕ) (x : C₀(ℕ, ℝ)) :
    dualExampleC0Op n x = x n • ZeroAtInftyContinuousMap.single 0 (1 : ℝ) := by
  rw [dualExampleC0Op_def, ContinuousLinearMap.smulRight_apply,
    ZeroAtInftyContinuousMap.evalCLM_apply]
/-- `{dualExampleC0Op n}` is collectively compact, L-weakly compact, weakly compact, limited, and
almost limited. -/
theorem collective_props_range_dualExampleC0Op :
    ContinuousLinearMap.IsCollectivelyCompact (Set.range dualExampleC0Op) ∧
      IsCollectivelyLwc (Set.range dualExampleC0Op) ∧
      IsCollectivelyWeaklyCompact (Set.range dualExampleC0Op) ∧
      IsCollectivelyLimited (Set.range dualExampleC0Op) ∧
      IsCollectivelyAlmostLimited (Set.range dualExampleC0Op) := by
  have := ZeroAtInftyContinuousMap.hasOrderContinuousNorm_nat
  refine isCollectively_props_of_isCompact_closure (isCompact_closure_of_subset_compact_smul
    (ZeroAtInftyContinuousMap.single 0 (1 : ℝ)) (by
      rintro _ ⟨n, rfl⟩ x hx
      exact ⟨x n, by
        rw [mem_closedBall_zero_iff]
        exact (ZeroAtInftyContinuousMap.norm_coe_le_norm x n).trans
          (mem_closedBall_zero_iff.mp hx), dualExampleC0Op_apply n x⟩))
/-- `{dualExampleC0Op n}` is collectively compact. -/
theorem isCollectivelyCompact_range_dualExampleC0Op :
    ContinuousLinearMap.IsCollectivelyCompact (Set.range dualExampleC0Op) :=
  collective_props_range_dualExampleC0Op.1
/-- `{dualExampleC0Op n}` is collectively L-weakly compact. -/
theorem isCollectivelyLwc_range_dualExampleC0Op : IsCollectivelyLwc (Set.range dualExampleC0Op) :=
  collective_props_range_dualExampleC0Op.2.1
/-- `{dualExampleC0Op n}` is collectively weakly compact. -/
theorem isCollectivelyWeaklyCompact_range_dualExampleC0Op :
    IsCollectivelyWeaklyCompact (Set.range dualExampleC0Op) :=
  collective_props_range_dualExampleC0Op.2.2.1
/-- `{dualExampleC0Op n}` is collectively limited. -/
theorem isCollectivelyLimited_range_dualExampleC0Op :
    IsCollectivelyLimited (Set.range dualExampleC0Op) :=
  collective_props_range_dualExampleC0Op.2.2.2.1
/-- `{dualExampleC0Op n}` is collectively almost limited. -/
theorem isCollectivelyAlmostLimited_range_dualExampleC0Op :
    IsCollectivelyAlmostLimited (Set.range dualExampleC0Op) :=
  collective_props_range_dualExampleC0Op.2.2.2.2
/-- `ℓ¹` conjugate `S'_n f = f_0 e_n` of `dualExampleC0Op n`. -/
noncomputable def dualExampleC0DualOp (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  (lp.evalCLM (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) (p := 1) 0).smulRight
    (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ))
lemma dualExampleC0DualOp_def (n : ℕ) : dualExampleC0DualOp n = (lp.evalCLM (𝕜 := ℝ)
    (E := fun _ : ℕ ↦ ℝ) (p := 1) 0).smulRight (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)) :=
  dualExampleC0DualOp.eq_1 n
@[simp] lemma dualExampleC0DualOp_apply (n : ℕ) (f : lp (fun _ : ℕ ↦ ℝ) 1) :
    dualExampleC0DualOp n f = f 0 • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ) := by
  rw [dualExampleC0DualOp_def]; rfl
/-- `dualExampleC0DualOp n` coincides with `rankOneL1Seq n`. -/
theorem dualExampleC0DualOp_eq_rankOneL1Seq (n : ℕ) : dualExampleC0DualOp n = rankOneL1Seq n := by
  rw [dualExampleC0DualOp_def, rankOneL1Seq_def]
/-- Exact intertwiner between `dualExampleC0DualOp n` and `(dualExampleC0Op n).precomp ℝ`. -/
theorem dualExampleC0DualOp_intertwines (n : ℕ) (f : lp (fun _ : ℕ ↦ ℝ) 1) :
    (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ) (dualExampleC0DualOp n f) =
      (ContinuousLinearMap.precomp ℝ (dualExampleC0Op n) :
        StrongDual ℝ C₀(ℕ, ℝ) →L[ℝ] StrongDual ℝ C₀(ℕ, ℝ))
        ((ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ) f) := by
  ext x; rw [ZeroAtInftyContinuousMap.dualEquiv_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, dualExampleC0Op_apply, map_smul, smul_eq_mul,
    ZeroAtInftyContinuousMap.dualEquiv_apply_single, mul_one, dualExampleC0DualOp_apply,
    tsum_eq_single n]
  · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_self, one_mul, mul_comm]
  · intro i hi; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.single_apply_ne 1 n 1 hi, mul_zero, zero_mul]
/-- Operator-level intertwining between `dualExampleC0DualOp n` and `(dualExampleC0Op n).precomp`.
-/
theorem dualExampleC0DualOp_intertwines_comp (n : ℕ) :
    (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (dualExampleC0DualOp n) =
      (ContinuousLinearMap.precomp ℝ (dualExampleC0Op n) :
        StrongDual ℝ C₀(ℕ, ℝ) →L[ℝ] StrongDual ℝ C₀(ℕ, ℝ)).comp
        (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).toContinuousLinearEquiv.toContinuousLinearMap :=
  by ext f x; exact DFunLike.congr_fun (dualExampleC0DualOp_intertwines n f) x
/-- `{dualExampleC0DualOp n}` on `ℓ¹` is not collectively weakly compact. -/
theorem not_isCollectivelyWeaklyCompact_range_dualExampleC0DualOp :
    ¬ IsCollectivelyWeaklyCompact (Set.range dualExampleC0DualOp) := by
  rw [show Set.range dualExampleC0DualOp = Set.range rankOneL1Seq from
    congrArg Set.range (funext dualExampleC0DualOp_eq_rankOneL1Seq)]
  exact not_isCollectivelyWeaklyCompact_range_rankOneL1Seq
/-- The precomposition adjoints `(dualExampleC0Op n).precomp ℝ` are not collectively weakly
compact on `StrongDual ℝ c₀`. -/
theorem not_isCollectivelyWeaklyCompact_range_dualExampleC0Op_precomp :
    ¬ IsCollectivelyWeaklyCompact (X := StrongDual ℝ C₀(ℕ, ℝ)) (Y := StrongDual ℝ C₀(ℕ, ℝ))
      (Set.range (fun n ↦ (ContinuousLinearMap.precomp ℝ (dualExampleC0Op n) :
        StrongDual ℝ C₀(ℕ, ℝ) →L[ℝ] StrongDual ℝ C₀(ℕ, ℝ)))) := by
  have heq : (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ) ''
      pooledUnitBallImage (Set.range dualExampleC0DualOp) =
      pooledUnitBallImage (Set.range (fun n ↦ (ContinuousLinearMap.precomp ℝ (dualExampleC0Op n) :
        StrongDual ℝ C₀(ℕ, ℝ) →L[ℝ] StrongDual ℝ C₀(ℕ, ℝ)))) :=
    pooledUnitBallImage_intertwiner _ _ dualExampleC0DualOp _ dualExampleC0DualOp_intertwines
  rw [isCollectivelyWeaklyCompact_iff, ← heq, isRelWeaklyCompactSet_image_linearIsometryEquiv]
  exact isCollectivelyWeaklyCompact_iff.not.mp
    not_isCollectivelyWeaklyCompact_range_dualExampleC0DualOp
end DualExample

/-! ### Part 3: `Example \ref{example}` via Order-Continuous Part and Band Projections -/

section OrderContinuousPartExample
section DisjointSequenceConstruction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

omit [NormedSpace ℝ E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] in
private lemma continuous_of_sub_le_abs_diff {f : E → E} (h : ∀ x y : E, f x - f y ≤ |x - y|) :
    Continuous f :=
  (LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact HasSolidNorm.solid (abs_le'.mpr
      ⟨h u v, by simpa only [neg_sub, abs_sub_comm] using h v u⟩)).continuous
omit [NormedSpace ℝ E] [PosSMulMono ℝ E] in
private lemma continuous_posPart_realLattice : Continuous (fun z : E ↦ z⁺) :=
  continuous_of_sub_le_abs_diff fun x y ↦ sub_le_iff_le_add.mpr <| sup_le
    ((add_le_add (le_abs_self (x - y)) (le_posPart y)).trans_eq' (by abel))
    (add_nonneg (abs_nonneg (x - y)) (posPart_nonneg y))
omit [NormedSpace ℝ E] [PosSMulMono ℝ E] in
private lemma continuous_inf_const_realLattice (b : E) : Continuous (fun z : E ↦ z ⊓ b) :=
  continuous_of_sub_le_abs_diff fun x y ↦ sub_le_iff_le_add.mpr <| (inf_le_inf
    ((add_le_add (le_abs_self (x - y)) le_rfl).trans_eq' (by abel))
    (le_add_of_nonneg_left (abs_nonneg _))).trans_eq (add_inf y b |x - y|).symm

private lemma exists_t_posPart_sub_ne_zero {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx0 : x ≠ 0)
    (hnc : ∀ t : ℝ, y ≠ t • x) : ∃ t : ℝ, (y - t • x)⁺ ≠ 0 ∧ (t • x - y)⁺ ≠ 0 := by
  classical
  by_contra hnone; push Not at hnone
  let S : Set ℝ := {t : ℝ | (t • x - y)⁺ = 0}
  have hS0 : (0 : ℝ) ∈ S := by simp [S, posPart_eq_zero, hy]
  have hS_closed : IsClosed S := isClosed_singleton.preimage
    (continuous_posPart_realLattice.comp
      ((continuous_id.smul continuous_const).sub continuous_const))
  have hS_bdd : BddAbove S := ⟨max 0 (‖y‖ / ‖x‖), fun t ht ↦ (le_or_gt t 0).elim
    (fun h ↦ h.trans (le_max_left 0 _)) fun h ↦ by
      have h1 := norm_le_norm_of_nonneg_of_le (smul_nonneg h.le hx)
        (sub_nonpos.mp (posPart_eq_zero.mp ht))
      rw [norm_smul, Real.norm_of_nonneg h.le] at h1
      exact ((le_div_iff₀ (norm_pos_iff.mpr hx0)).mpr h1).trans (le_max_right 0 _)⟩
  have hEq0 : (y - sSup S • x)⁺ = 0 := tendsto_nhds_unique ((continuous_posPart_realLattice.comp
    (continuous_const.sub (continuous_id.smul continuous_const))).tendsto (sSup S) |>.comp <| by
      simpa only [add_zero, one_div] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    ((tendsto_const_nhds (x := (0 : E))).congr fun n ↦ (by_contra fun hne ↦ notMem_of_csSup_lt
      (lt_add_of_pos_right (sSup S) (by positivity)) hS_bdd (hnone _ hne)).symm)
  exact hnc (sSup S) (le_antisymm (sub_nonpos.mp (posPart_eq_zero.mp hEq0))
    (sub_nonpos.mp (posPart_eq_zero.mp (hS_closed.csSup_mem ⟨0, hS0⟩ hS_bdd))))
omit [PosSMulMono ℝ E] [HasSolidNorm E] in
private lemma exists_two_nonneg_not_collinear_of_isOrderIdeal_not_finite
    (D : Submodule ℝ E) (hD : VectorLattice.IsOrderIdeal D) (hinf : ¬ Module.Finite ℝ D) :
    ∃ x ∈ D, ∃ y ∈ D, 0 ≤ x ∧ 0 ≤ y ∧ x ≠ 0 ∧ ∀ t : ℝ, y ≠ t • x := by
  by_contra h; push Not at h
  obtain ⟨x₀, hx₀D, hx₀0, hx₀ne⟩ : ∃ x₀ ∈ D, 0 ≤ x₀ ∧ x₀ ≠ 0 := by_contra fun hzero ↦ by
    push Not at hzero
    have hbot : D = ⊥ := (Submodule.eq_bot_iff D).mpr fun z hz ↦ by
      rw [← posPart_sub_negPart z, hzero z⁺ (hD.posPart_mem hz) (posPart_nonneg z),
        hzero z⁻ (hD.negPart_mem hz) (negPart_nonneg z), sub_zero]
    rw [hbot] at hinf; exact hinf inferInstance
  have hle : D ≤ Submodule.span ℝ {x₀} := fun z hz ↦ by
    obtain ⟨t₁, ht₁⟩ := h x₀ hx₀D z⁺ (hD.posPart_mem hz) hx₀0 (posPart_nonneg z) hx₀ne
    obtain ⟨t₂, ht₂⟩ := h x₀ hx₀D z⁻ (hD.negPart_mem hz) hx₀0 (negPart_nonneg z) hx₀ne
    rw [← posPart_sub_negPart z, ht₁, ht₂, ← sub_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton x₀))
  exact hinf (Module.Finite.of_injective _ (Submodule.inclusion_injective hle))
private lemma principalBandProj_sub_disjoint_self [HasOrderContinuousNorm E]
    {a z : E} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    VectorLattice.Disjoint (z - BanachLattice.principalBandProj ha z) a := by
  let P := BanachLattice.principalBandProj ha
  have hsub0 : 0 ≤ z - P z := sub_nonneg.mpr (BanachLattice.principalBandProj_le ha hz)
  rw [VectorLattice.disjoint_iff_of_nonneg hsub0 ha]
  have htend := BanachLattice.tendsto_principalBandProj_of_nonneg ha hz
  have hPw : P z + (z - P z) ⊓ a ≤ P z := le_of_tendsto_of_tendsto (htend.add tendsto_const_nhds)
    (htend.comp (tendsto_add_atTop_nat 1)) (Filter.Eventually.of_forall fun n ↦ le_inf
      ((add_le_add (ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n, fun _ hk ↦
        inf_le_inf_left z (nsmul_le_nsmul_left ha hk)⟩)) le_rfl).trans
          (add_le_of_le_sub_left inf_le_left))
      (by rw [succ_nsmul]; exact add_le_add inf_le_right inf_le_right))
  exact le_antisymm ((add_le_add_iff_left (P z)).mp (by simpa only [add_zero] using hPw))
    (le_inf hsub0 ha)
private lemma principalBandProj_disjoint_of_disjoint [HasOrderContinuousNorm E]
    {a b z : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : VectorLattice.Disjoint a b) (hz : 0 ≤ z) :
    VectorLattice.Disjoint (BanachLattice.principalBandProj ha z) b := by
  rw [VectorLattice.disjoint_iff_of_nonneg (BanachLattice.principalBandProj_nonneg ha hz) hb]
  have hab0 : b ⊓ a = 0 :=
    (inf_comm b a) ▸ (VectorLattice.disjoint_iff_of_nonneg ha hb).mp hab
  exact tendsto_nhds_unique ((continuous_inf_const_realLattice b).continuousAt.tendsto.comp
    (BanachLattice.tendsto_principalBandProj_of_nonneg ha hz))
    ((tendsto_const_nhds (x := (0 : E))).congr fun n ↦ (le_antisymm ((inf_le_inf_right b
      inf_le_right).trans_eq (by rw [inf_comm]; exact
        BanachLattice.inf_nsmul_eq_zero hb ha hab0 n))
      (le_inf (le_inf hz (nsmul_nonneg ha n)) hb)).symm)
private lemma exists_unit_nonneg_step [HasOrderContinuousNorm E]
    (D : Submodule ℝ E) (hD : VectorLattice.IsOrderIdeal D) (hinf : ¬ Module.Finite ℝ D) :
    ∃ u ∈ D, 0 ≤ u ∧ ‖u‖ = 1 ∧
      ¬ Module.Finite ℝ ↥(D ⊓ VectorLattice.disjointComplementSubmodule {u}) := by
  obtain ⟨x, hxD, y, hyD, hx0, hy0, hxne, hnc⟩ :=
    exists_two_nonneg_not_collinear_of_isOrderIdeal_not_finite D hD hinf
  obtain ⟨t, hane, hbne⟩ := exists_t_posPart_sub_ne_zero hx0 hy0 hxne hnc
  let a : E := (y - t • x)⁺; let b : E := (t • x - y)⁺
  have ha0 : 0 ≤ a := posPart_nonneg _; have hb0 : 0 ≤ b := posPart_nonneg _
  have hab : VectorLattice.Disjoint a b := by
    rw [show b = (y - t • x)⁻ by dsimp only [b]; rw [← posPart_neg, neg_sub]]
    exact VectorLattice.disjoint_posPart_negPart _
  let Da := D ⊓ VectorLattice.disjointComplementSubmodule {a}
  let Db := D ⊓ VectorLattice.disjointComplementSubmodule {b}
  have hsplit : D ≤ Db ⊔ Da := fun z hzD ↦ by
    let P := BanachLattice.principalBandProj ha0
    have hP_mem {w : E} (hw0 : 0 ≤ w) (hwD : w ∈ D) : P w ∈ D := hD.mem_of_nonneg_of_le
      (BanachLattice.principalBandProj_nonneg ha0 hw0)
      (BanachLattice.principalBandProj_le ha0 hw0) hwD
    have hzP_mem : P z ∈ D := by
      rw [← posPart_sub_negPart z, map_sub]
      exact D.sub_mem (hP_mem (posPart_nonneg z) (hD.posPart_mem hzD))
        (hP_mem (negPart_nonneg z) (hD.negPart_mem hzD))
    rw [← add_sub_cancel (P z) z]
    refine Submodule.add_mem_sup ⟨hzP_mem, VectorLattice.mem_disjointComplementSubmodule_iff.mpr
      fun w hw ↦ ?_⟩ ⟨D.sub_mem hzD hzP_mem, VectorLattice.mem_disjointComplementSubmodule_iff.mpr
      fun w hw ↦ ?_⟩
    · rw [mem_singleton_iff.mp hw, ← posPart_sub_negPart z, map_sub, sub_eq_add_neg]
      exact VectorLattice.disjoint_add_left
        (principalBandProj_disjoint_of_disjoint ha0 hb0 hab (posPart_nonneg z))
        (VectorLattice.disjoint_neg_left.mpr <|
          principalBandProj_disjoint_of_disjoint ha0 hb0 hab (negPart_nonneg z))
    · rw [mem_singleton_iff.mp hw, show z - P z = (z⁺ - P z⁺) + (-(z⁻ - P z⁻)) from
        calc z - P z = (z⁺ - z⁻) - (P z⁺ - P z⁻) := by rw [← map_sub, posPart_sub_negPart]
          _ = _ := by abel]
      exact VectorLattice.disjoint_add_left
        (principalBandProj_sub_disjoint_self ha0 (posPart_nonneg z))
        (VectorLattice.disjoint_neg_left.mpr <|
          principalBandProj_sub_disjoint_self ha0 (negPart_nonneg z))
  have hnotboth : ¬ (Module.Finite ℝ ↥Da ∧ Module.Finite ℝ ↥Db) := fun ⟨hfa, hfb⟩ ↦
    let _ : Module.Finite ℝ ↥(Db ⊔ Da) := Module.Finite.iff_fg.mpr
      ((Module.Finite.iff_fg.mp hfb).sup (Module.Finite.iff_fg.mp hfa))
    hinf (Module.Finite.of_injective _ (Submodule.inclusion_injective hsplit))
  have hnorm_unit {v : E} (hv0 : 0 ≤ v) (hvne : v ≠ 0) (hvD : v ∈ D)
      (hvinf : ¬ Module.Finite ℝ ↥(D ⊓ VectorLattice.disjointComplementSubmodule {v})) :
      ∃ u ∈ D, 0 ≤ u ∧ ‖u‖ = 1 ∧
        ¬ Module.Finite ℝ ↥(D ⊓ VectorLattice.disjointComplementSubmodule {u}) := by
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
    refine ⟨‖v‖⁻¹ • v, D.smul_mem _ hvD, smul_nonneg (inv_nonneg.mpr hvpos.le) hv0,
      by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne'],
      ?_⟩
    rwa [show VectorLattice.disjointComplementSubmodule {‖v‖⁻¹ • v} =
        VectorLattice.disjointComplementSubmodule {v} by
      ext w; simp only [VectorLattice.mem_disjointComplementSubmodule_iff, mem_singleton_iff,
        forall_eq]
      exact ⟨fun h ↦ by simpa only [smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul] using
        VectorLattice.disjoint_smul_right ‖v‖ h, fun h ↦ VectorLattice.disjoint_smul_right _ h⟩]
  by_cases hDa : Module.Finite ℝ ↥Da
  · exact hnorm_unit hb0 hbne (hD.posPart_mem (D.sub_mem (D.smul_mem t hxD) hyD))
      fun h ↦ hnotboth ⟨hDa, h⟩
  · exact hnorm_unit ha0 hane (hD.posPart_mem (D.sub_mem hyD (D.smul_mem t hxD))) hDa
/-- Key extraction lemma: any infinite-dimensional real normed lattice with order-continuous norm
admits a pairwise disjoint sequence of unit positive vectors. -/
theorem exists_pairwise_disjoint_unit_nonneg_of_hasOrderContinuousNorm_not_finite
    [HasOrderContinuousNorm E] (hinf : ¬ Module.Finite ℝ E) :
    ∃ u : ℕ → E, (∀ n, 0 ≤ u n ∧ ‖u n‖ = 1) ∧
      (∀ m n, m ≠ n → VectorLattice.Disjoint (u m) (u n)) := by
  classical
  let State : Type _ :=
    { D : Submodule ℝ E // VectorLattice.IsOrderIdeal D ∧ ¬ Module.Finite ℝ D }
  let D₀ : State := ⟨⊤, VectorLattice.isOrderIdeal_top, fun h ↦
    hinf (Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := E)))⟩
  have hstep (s : State) : ∃ u : E, ∃ s' : State, u ∈ s.1 ∧ 0 ≤ u ∧ ‖u‖ = 1 ∧
      s'.1 = s.1 ⊓ VectorLattice.disjointComplementSubmodule {u} := by
    obtain ⟨u, huD, hu0, hunorm, huinf⟩ := exists_unit_nonneg_step s.1 s.2.1 s.2.2
    have hI : VectorLattice.IsOrderIdeal (s.1 ⊓ VectorLattice.disjointComplementSubmodule {u}) :=
      fun _ _ hxy hy ↦ ⟨s.2.1 hxy hy.1,
        (VectorLattice.isBand_disjointComplementSubmodule {u}).isOrderIdeal hxy hy.2⟩
    exact ⟨u, ⟨_, hI, huinf⟩, huD, hu0, hunorm, rfl⟩
  let S : ℕ → State := Nat.rec D₀ fun _ s ↦ (hstep s).choose_spec.choose
  let u : ℕ → E := fun n ↦ (hstep (S n)).choose
  have hu_spec (n : ℕ) : u n ∈ (S n).1 ∧ 0 ≤ u n ∧ ‖u n‖ = 1 ∧
      (S (n + 1)).1 = (S n).1 ⊓ VectorLattice.disjointComplementSubmodule {u n} :=
    (hstep (S n)).choose_spec.choose_spec
  have hS_mono {m n : ℕ} (hmn : m ≤ n) : (S n).1 ≤ (S m).1 :=
    Nat.le.rec le_rfl (fun _ ih ↦ ((hu_spec _).2.2.2 ▸ inf_le_left).trans ih) hmn
  have hdisj_lt {m n : ℕ} (hmn : m < n) : VectorLattice.Disjoint (u n) (u m) := by
    have hmem : u n ∈ (S (m + 1)).1 := hS_mono hmn (hu_spec n).1
    rw [(hu_spec m).2.2.2] at hmem
    exact (VectorLattice.mem_disjointComplementSubmodule_iff.mp hmem.2) (u m) (mem_singleton _)
  exact ⟨u, fun n ↦ ⟨(hu_spec n).2.1, (hu_spec n).2.2.1⟩,
    fun m n hmn ↦ hmn.lt_or_gt.elim (fun h ↦ (hdisj_lt h).symm) hdisj_lt⟩
end DisjointSequenceConstruction

section Example323
/-- Rank-one operators `T_n x = x_n u_n` from `ℓ^∞(ℕ, ℝ)` into `F`. -/
noncomputable def example323Op {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℕ → F) (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] F :=
  (lp.evalCLM (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) (p := ∞) n).smulRight (u n)
lemma example323Op_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : ℕ → F) (n : ℕ) :
    example323Op u n = (lp.evalCLM (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) (p := ∞) n).smulRight (u n) := by
  rw [example323Op.eq_1]
@[simp] lemma example323Op_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℕ → F) (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) : example323Op u n x = x n • u n := by
  rw [example323Op_def]; rfl
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
/-- Lift a pairwise disjoint unit positive sequence from `orderContinuousPart F` to `F`. -/
theorem exists_pairwise_disjoint_unit_orderContinuousPart [CompleteSpace F]
    (hinf : ¬ Module.Finite ℝ (NormedSpace.orderContinuousPart F)) :
    ∃ u : ℕ → F, (∀ n, u n ∈ NormedSpace.orderContinuousPart F) ∧
      (∀ n, 0 ≤ u n ∧ ‖u n‖ = 1) ∧ (∀ m n, m ≠ n → VectorLattice.Disjoint (u m) (u n)) := by
  have : IsOrderedAddMonoid (NormedSpace.orderContinuousPart F) :=
    { add_le_add_left := fun _ _ hab c ↦ add_le_add_left (show (_ : F) ≤ _ from hab) c.1 }
  obtain ⟨v, hv_prop, hv_disj⟩ :=
    exists_pairwise_disjoint_unit_nonneg_of_hasOrderContinuousNorm_not_finite
      (E := NormedSpace.orderContinuousPart F) hinf
  exact ⟨fun n ↦ (v n).1, fun n ↦ (v n).2, hv_prop, fun m n hmn ↦ by
    have hvmn := hv_disj m n hmn; rw [VectorLattice.disjoint_iff] at hvmn ⊢
    exact congrArg Subtype.val hvmn⟩
/-- Each `example323Op u n` is an `Lwc` operator whenever `u n ∈ orderContinuousPart F`. -/
theorem isLwcOp_example323Op {u : ℕ → F} (n : ℕ) (hu : u n ∈ NormedSpace.orderContinuousPart F) :
    ContinuousLinearMap.IsLwcOp (example323Op u n) := by
  rw [ContinuousLinearMap.isLwcOp_iff]
  refine (NormedSpace.isLwcSet_singleton_iff_mem_orderContinuousPart.mpr hu).solidClosure.subset
    ?_
  rintro _ ⟨x, hx, rfl⟩; refine ⟨u n, mem_singleton _, ?_⟩
  rw [example323Op_apply, VectorLattice.abs_smul]
  have hxn : |x n| ≤ 1 := Real.norm_eq_abs _ ▸
    (lp.norm_apply_le_norm ENNReal.top_ne_zero x n).trans (mem_closedBall_zero_iff.mp hx)
  exact (smul_le_smul_of_nonneg_right hxn (abs_nonneg _)).trans_eq (one_smul ℝ _)
omit [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] in
/-- `{example323Op u n}` is not collectively `Lwc` when `(u_n)` is normalized and disjoint. -/
theorem not_isCollectivelyLwc_range_example323Op {u : ℕ → F}
    (hunorm : ∀ n, ‖u n‖ = 1) (hudisj : ∀ m n, m ≠ n → VectorLattice.Disjoint (u m) (u n)) :
    ¬ IsCollectivelyLwc (Set.range (example323Op u)) := by
  intro hLwc; rw [isCollectivelyLwc_iff, isLwcBoundedSet_iff, NormedSpace.isLwcSet_iff] at hLwc
  have hlim := hLwc.2 u (fun n ↦ ⟨u n, mem_pooledUnitBallImage_iff.mpr
    ⟨example323Op u n, mem_range_self n, lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ),
      by rw [mem_closedBall_zero_iff, lp.norm_single zero_lt_infty, norm_one],
      by rw [example323Op_apply, lp.single_apply_self, one_smul]⟩, le_rfl⟩) hudisj
  simp_rw [hunorm] at hlim; exact one_ne_zero (tendsto_const_nhds_iff.mp hlim)
/-- Counterexample on `ℓ^∞ → F` whenever `orderContinuousPart F` is infinite dimensional: there
exists a disjoint normalized sequence `(u_n)` in `(orderContinuousPart F)_+` such that every
`T_n x = x_n u_n` is `Lwc`, `{T_n}` is not collectively `Lwc`, and for the bounded set
`A = {e_n} ⊂ ℓ^∞`, `⋃ n, T_n '' A = {0} ∪ {u_n}` is not `Lwc`. -/
theorem example323_counterexample_of_not_finite_orderContinuousPart [CompleteSpace F]
    (hinf : ¬ Module.Finite ℝ (NormedSpace.orderContinuousPart F)) :
    ∃ u : ℕ → F, (∀ n, u n ∈ NormedSpace.orderContinuousPart F) ∧
      (∀ n, 0 ≤ u n ∧ ‖u n‖ = 1) ∧
      (∀ m n, m ≠ n → VectorLattice.Disjoint (u m) (u n)) ∧
      (∀ n, ContinuousLinearMap.IsLwcOp (example323Op u n)) ∧
      ¬ IsCollectivelyLwc (Set.range (example323Op u)) ∧
      let A : Set (lp (fun _ : ℕ ↦ ℝ) ∞) :=
        Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ))
      Bornology.IsBounded A ∧
        (⋃ n : ℕ, (example323Op u n : lp (fun _ : ℕ ↦ ℝ) ∞ → F) '' A) =
          insert (0 : F) (Set.range u) ∧
        ¬ NormedSpace.IsLwcSet (insert (0 : F) (Set.range u)) := by
  obtain ⟨u, huOC, huprop, hudisj⟩ := exists_pairwise_disjoint_unit_orderContinuousPart hinf
  refine ⟨u, huOC, huprop, hudisj, fun n ↦ isLwcOp_example323Op n (huOC n),
    not_isCollectivelyLwc_range_example323Op (fun n ↦ (huprop n).2) hudisj, ?_⟩
  dsimp only
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨n, rfl⟩; rw [lp.norm_single zero_lt_infty, norm_one]⟩, ?_, fun hLwc ↦ ?_⟩
  · ext y; simp only [mem_iUnion, mem_image, mem_range, mem_insert_iff]
    refine ⟨fun ⟨n, _, ⟨k, rfl⟩, hy⟩ ↦ ?_, ?_⟩
    · rw [← hy, example323Op_apply]; by_cases hkn : k = n
      · subst hkn; right; exact ⟨k, by rw [lp.single_apply_self, one_smul]⟩
      · left; rw [lp.single_apply_ne ∞ k 1 (Ne.symm hkn), zero_smul]
    · rintro (rfl | ⟨n, rfl⟩)
      · exact ⟨0, lp.single ∞ 1 1, ⟨1, rfl⟩, by
          rw [example323Op_apply, lp.single_apply_ne ∞ 1 1 Nat.zero_ne_one, zero_smul]⟩
      · exact ⟨n, lp.single ∞ n 1, ⟨n, rfl⟩, by simp⟩
  · have hlim := (NormedSpace.isLwcSet_iff.mp hLwc) u
      (fun n ↦ ⟨u n, mem_insert_of_mem 0 (mem_range_self n), le_rfl⟩) hudisj
    simp_rw [fun n ↦ (huprop n).2] at hlim; exact one_ne_zero (tendsto_const_nhds_iff.mp hlim)
/-- Non-vacuity witness showing `orderContinuousPart (lp 2)` is infinite dimensional. -/
theorem not_finite_orderContinuousPart_lp_two :
    ¬ Module.Finite ℝ (NormedSpace.orderContinuousPart (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have : HasOrderContinuousNorm (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.hasOrderContinuousNorm_of_ne_top (by norm_num)
  let e : ℕ → NormedSpace.orderContinuousPart (lp (fun _ : ℕ ↦ ℝ) 2) := fun n ↦
    ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ),
      NormedSpace.isLwcSet_singleton_iff_mem_orderContinuousPart.mp
        (NormedSpace.isLwcSet_singleton_of_hasOrderContinuousNorm _)⟩
  have hlin : LinearIndependent ℝ e := linearIndependent_iff'.mpr fun s g hg i his ↦ by
    have hcoord := congrArg (fun x : NormedSpace.orderContinuousPart (lp (fun _ : ℕ ↦ ℝ) 2) ↦
      ((NormedSpace.orderContinuousPart (lp (fun _ : ℕ ↦ ℝ) 2)).subtype x :
        lp (fun _ : ℕ ↦ ℝ) 2) i) hg
    simp only [map_sum, map_smul, map_zero, lp.coeFn_zero, Pi.zero_apply,
      Submodule.subtype_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, e] at hcoord
    rwa [Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [lp.single_apply_ne 2 j 1 hji.symm, mul_zero]) fun hi ↦ absurd his hi,
      lp.single_apply_self, mul_one] at hcoord
  intro hfin
  let N : ℕ := Module.finrank ℝ (NormedSpace.orderContinuousPart (lp (fun _ : ℕ ↦ ℝ) 2)) + 1
  have hle : N ≤ Module.finrank ℝ (NormedSpace.orderContinuousPart (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    simpa [N] using (hlin.comp (Fin.val : Fin N → ℕ) Fin.val_injective).fintype_card_le_finrank
  omega
end Example323
end OrderContinuousPartExample
end Papers.arxiv_2407_10455
end
