module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.ExtendedFrontierDistPairing
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Extended Parallel-Set Trace Approximation and Averaged Collar Limits

This module formalizes Theorem 10.4(i)–(iii) (`\label{thm:extend_traceapprox}`,
`\label{item:extended_averaged_limit}`, `main.tex` lines 4557–4616) of Gui-Qiang G. Chen,
Christopher Irving, and Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula
and Cauchy Fluxes* (`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Theorem 10.4(i)–(iii) (`\label{thm:extend_traceapprox}`, `main.tex` lines 4557–4616)**:
  `integral_trapezoidCutoff_divMeasure_smul_extended`, `exists_null_extendedParallelTraceMeasure`,
  `exists_extendedNormalTraceMeasure_parallelSet`,
  `setIntegral_collar_extendedFrontierDistPairing_eq`,
  `tendsto_averaged_collar_extendedFrontierDistPairing`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric
  ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ContDiff Distributions ENNReal
  MeasureTheory NNReal RealInnerProductSpace Topology

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Theorem 10.4(i)–(iii) (`\label{thm:extend_traceapprox}`): Extended parallel-set trace
approximation and averaged collar limit -/

section ExtendedTraceApproxMain
variable {n : ℕ}

private noncomputable def truncBallFrontierDistLoc (U : Set (Euc (Fin n))) (k : ℕ)
    (x : Euc (Fin n)) : ℝ :=
  min (frontierDist U 0 + ((k : ℝ) + 2)) (frontierDist U x)

private lemma isBoundedLipschitzOn_truncBallFrontierDistLoc (S U : Set (Euc (Fin n))) (k : ℕ) :
    IsBoundedLipschitzOn S (truncBallFrontierDistLoc U k) := by
  have h0 : 0 ≤ frontierDist U 0 := by rw [frontierDist_def]; exact infDist_nonneg
  have hmem (x : Euc (Fin n)) :
      truncBallFrontierDistLoc U k x ∈ Icc (0 : ℝ) (frontierDist U 0 + ((k : ℝ) + 2)) := by
    have hx : 0 ≤ frontierDist U x := by rw [frontierDist_def]; exact infDist_nonneg
    exact ⟨le_min (by positivity) hx, min_le_left _ _⟩
  have hlip : LipschitzWith 1 (truncBallFrontierDistLoc U k) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      have h1 := le_abs_self (frontierDist U x - frontierDist U y)
      have h2 := neg_le_abs (frontierDist U x - frontierDist U y)
      have hd := (lipschitzWith_frontierDist U).dist_le_mul x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hd
      dsimp only [truncBallFrontierDistLoc]
      rcases le_total (frontierDist U 0 + ((k : ℝ) + 2)) (frontierDist U x) with hx | hx <;>
        rcases le_total (frontierDist U 0 + ((k : ℝ) + 2)) (frontierDist U y) with hy | hy <;>
        simp only [min_eq_left, min_eq_right, hx, hy] <;> rw [abs_le] <;>
        exact ⟨by linarith, by linarith⟩
  exact isBoundedLipschitzOn_iff.mpr ⟨⟨frontierDist U 0 + ((k : ℝ) + 2), fun x _ ↦ by
    rw [abs_of_nonneg (hmem x).1]; exact (hmem x).2⟩, ⟨1, hlip.lipschitzOnWith⟩⟩

private lemma truncBallFrontierDistLoc_eq_of_mem_ball {U : Set (Euc (Fin n))} {k : ℕ}
    {x : Euc (Fin n)} (hx : x ∈ Metric.ball (0 : Euc (Fin n)) ((k : ℝ) + 1)) :
    truncBallFrontierDistLoc U k x = frontierDist U x := by
  refine min_eq_right ?_
  have hd := (lipschitzWith_frontierDist U).dist_le_mul x 0
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_zero_right] at hd
  have hlt : ‖x‖ < (k : ℝ) + 1 := mem_ball_zero_iff.mp hx
  linarith [le_abs_self (frontierDist U x - frontierDist U 0)]

/-- **Step 1 of Theorem 10.4 (`main.tex` lines 4595–4601)**: for any open $U \subseteq \Omega$,
$0 < t < s$ with $|\mathbf{F}|(\partial U^t) = |\mathbf{F}|(\partial U^s) = 0$, and $u \in
W^{1,\infty}(\Omega)$, $\int_U \psi_{t,s}^U\,\mathrm{d}(\mathrm{div}(u\mathbf{F})) =
-\int_{U^t \setminus \overline{U^s}} u\,\mathrm{d}(\overline{\nabla d_U \cdot \mathbf{F}}
\mathbin{\llcorner} U)$. -/
theorem integral_trapezoidCutoff_divMeasure_smul_extended (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hFt : F.variation (frontier (parallelSet U t)) = 0)
    (hFs : F.variation (frontier (parallelSet U s)) = 0) (u : TauCeti.W1p volume Ω ⊤) :
    ∫ᵛ x in U, trapezoidCutoff U t s x
        ∂[mulRR; divMeasure (Ω : Set (Euc (Fin n))) (smulVectorMeasure (w1pTopRep Ω u) F)] =
      -∫ᵛ x in parallelSet U t \ closure (parallelSet U s), w1pTopRep Ω u x
        ∂[mulRR; extendedFrontierDistPairing Ω F U] := by
  let G : VecM n := smulVectorMeasure (w1pTopRep Ω u) F
  have hG : IsExtendedDivMeasure (Ω : Set _) G := isExtendedDivMeasure_w1pTop_smul Ω hF u
  have hψ_bl := isBoundedLipschitzOn_trapezoidCutoff (Ω : Set _) hU ht hts.le
  let w : TauCeti.W1p volume Ω ⊤ := w1pTopOfBoundedLipschitz Ω hψ_bl
  have hw_rep : EqOn (w1pTopRep Ω w) (trapezoidCutoff U t s) Ω := fun _ hx ↦
    w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hψ_bl hx
  have htr0 : normalTraceW1Infty Ω G U w = 0 :=
    normalTraceW1Infty_eq_zero_of_eqOn_zero_sdiff_parallelSet Ω hG hU hUΩ ht fun x ⟨hxU, hxnp⟩ ↦ by
      rw [hw_rep (hUΩ hxU)]; exact trapezoidCutoff_of_notMem_parallelSet ht hxnp
  rw [normalTraceW1Infty_eq_neg_integral_sub] at htr0
  have hdiv_U : ∫ᵛ x in U, w1pTopRep Ω w x ∂[mulRR; divMeasure (Ω : Set _) G] =
      ∫ᵛ x in U, trapezoidCutoff U t s x ∂[mulRR; divMeasure (Ω : Set _) G] :=
    VectorMeasure.setIntegral_congr_fun fun x hxU ↦ hw_rep (hUΩ hxU)
  let σw := anzellottiPairing Ω G w
  let O₁ := U \ closure (parallelSet U t)
  let O₂ := parallelSet U s
  let V := parallelSet U t \ closure (parallelSet U s)
  have hG_var_le : G.variation ≤ ENNReal.ofReal ‖TauCeti.W1p.value u‖ • F.variation := by
    refine Measure.le_intro fun B _ _ ↦ ?_
    have hle := variation_smulVectorMeasure_le_smul F (ae_of_all _ (abs_w1pTopRep_le Ω u)) B
    exact hle
  have hfr_zero (r : ℝ) (hFr : F.variation (frontier (parallelSet U r)) = 0) :
      σw.variation (frontier (parallelSet U r)) = 0 := by
    refine nonpos_iff_eq_zero.mp (((variation_anzellottiPairing_le Ω hG w) _).trans ?_)
    rw [smul_apply, smul_eq_mul]
    have hGr : G.variation (frontier (parallelSet U r)) = 0 := by
      refine nonpos_iff_eq_zero.mp ((hG_var_le _).trans_eq ?_)
      simp [hFr]
    simp [hGr]
  have hrem_null : σw (U \ V) = 0 := by
    have hsub : U \ V ⊆ O₁ ∪ O₂ ∪ frontier (parallelSet U t) ∪ frontier (parallelSet U s) := by
      intro x ⟨hxU, hxnV⟩
      by_cases hxt_cl : x ∈ closure (parallelSet U t)
      · by_cases hxt : x ∈ parallelSet U t
        · have hxs_cl : x ∈ closure (parallelSet U s) := by_contra fun hns ↦ hxnV ⟨hxt, hns⟩
          by_cases hxs : x ∈ parallelSet U s
          · exact Or.inl (Or.inl (Or.inr hxs))
          · exact Or.inr (by rw [(isOpen_parallelSet hU s).frontier_eq]; exact ⟨hxs_cl, hxs⟩)
        · exact Or.inl (Or.inr (by rw [(isOpen_parallelSet hU t).frontier_eq]; exact ⟨hxt_cl, hxt⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hxU, hxt_cl⟩))
    have hO₁_var : σw.variation O₁ = 0 :=
      variation_anzellottiPairing_open_eq_zero_of_eqOn_const Ω hG (hU.sdiff isClosed_closure)
        (sdiff_subset.trans hUΩ) (c := 0) fun x hx ↦ by
          rw [hw_rep (hUΩ hx.1)]
          exact trapezoidCutoff_of_notMem_parallelSet ht (fun hxt ↦ hx.2 (subset_closure hxt))
    have hO₂_var : σw.variation O₂ = 0 :=
      variation_anzellottiPairing_open_eq_zero_of_eqOn_const Ω hG (isOpen_parallelSet hU s)
        ((parallelSet_subset_self U (ht.trans hts).le).trans hUΩ) (c := s - t) fun x hx ↦ by
          rw [hw_rep (hUΩ (parallelSet_subset_self U (ht.trans hts).le hx))]
          exact trapezoidCutoff_of_mem_parallelSet ht hts.le hx
    have hv0 : σw.variation (U \ V) = 0 := measure_mono_null hsub
      (measure_union_null (measure_union_null (measure_union_null hO₁_var hO₂_var)
        (hfr_zero t hFt)) (hfr_zero s hFs))
    exact (VectorMeasure.variation_apply_eq_zero
      (hU.measurableSet.diff ((isOpen_parallelSet hU t).sdiff isClosed_closure).measurableSet)).mp
      hv0 (U \ V) subset_rfl
      (hU.measurableSet.diff ((isOpen_parallelSet hU t).sdiff isClosed_closure).measurableSet)
  have hV_sub_U : V ⊆ U := sdiff_subset.trans (parallelSet_subset_self U ht.le)
  have hV_open : IsOpen V := (isOpen_parallelSet hU t).sdiff isClosed_closure
  have hσw_U : σw U = σw V := by
    have hu := σw.of_union disjoint_sdiff_self_right hV_open.measurableSet
      (hU.measurableSet.diff hV_open.measurableSet)
    rw [Set.union_sdiff_cancel hV_sub_U, hrem_null, add_zero] at hu
    exact hu
  have hanz_V : σw V = ∫ᵛ x in V, w1pTopRep Ω u x ∂[mulRR; extendedFrontierDistPairing Ω F U] := by
    have hresG := extendedFrontierDistPairing_restrict_eq_of_eqOn Ω hG hU hUΩ hV_open hV_sub_U
      (u := w) (c := t) fun x hxV ↦ by
        rw [hw_rep (hUΩ (hV_sub_U hxV))]
        exact trapezoidCutoff_of_mem_sdiff ht ⟨hxV.1, fun hxs ↦ hxV.2 (subset_closure hxs)⟩
    have hevalV : σw V = extendedFrontierDistPairing Ω G U V := by
      have he := congrArg (· univ) hresG
      simpa [VectorMeasure.restrict_apply _ hV_open.measurableSet MeasurableSet.univ] using he
    rw [hevalV]
    have hball_m (m : ℕ) : extendedFrontierDistPairing Ω G U (V ∩ Metric.ball 0 ((m : ℝ) + 1)) =
        ∫ᵛ x in V ∩ Metric.ball 0 ((m : ℝ) + 1), w1pTopRep Ω u x
          ∂[mulRR; extendedFrontierDistPairing Ω F U] := by
      let dm := w1pTopOfBoundedLipschitz Ω
        (isBoundedLipschitzOn_truncBallFrontierDistLoc (Ω : Set _) U m)
      have hW_open : IsOpen (V ∩ Metric.ball 0 ((m : ℝ) + 1)) := hV_open.inter Metric.isOpen_ball
      have hW_sub : V ∩ Metric.ball 0 ((m : ℝ) + 1) ⊆ U := inter_subset_left.trans hV_sub_U
      have hrG := extendedFrontierDistPairing_restrict_eq_of_eqOn Ω hG
        (V := V ∩ Metric.ball 0 ((m : ℝ) + 1)) hU hUΩ hW_open hW_sub
        (u := dm) (c := 0) fun x ⟨hxV, hxBm⟩ ↦ by
          dsimp only
          rw [sub_zero, w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ (hUΩ (hV_sub_U hxV)),
            truncBallFrontierDistLoc_eq_of_mem_ball hxBm]
      have hrF := extendedFrontierDistPairing_restrict_eq_of_eqOn Ω hF
        (V := V ∩ Metric.ball 0 ((m : ℝ) + 1)) hU hUΩ hW_open hW_sub
        (u := dm) (c := 0) fun x ⟨hxV, hxBm⟩ ↦ by
          dsimp only
          rw [sub_zero, w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ (hUΩ (hV_sub_U hxV)),
            truncBallFrontierDistLoc_eq_of_mem_ball hxBm]
      have heG := congrArg (· univ) hrG.symm
      rw [VectorMeasure.restrict_apply _ hW_open.measurableSet MeasurableSet.univ,
        VectorMeasure.restrict_apply _ hW_open.measurableSet MeasurableSet.univ,
        univ_inter, anzellottiPairing_w1pTop_smul_left Ω hF,
        signedSmul_apply (integrable_w1pTopRep _ Ω u), hrF] at heG
      exact heG
    have ht_l : Tendsto (fun m : ℕ ↦
        extendedFrontierDistPairing Ω G U (V ∩ Metric.ball 0 ((m : ℝ) + 1))) atTop
        (𝓝 (extendedFrontierDistPairing Ω G U V)) := by
      let τ := extendedFrontierDistPairing Ω G U
      have hrem : Tendsto (fun m : ℕ ↦ τ (V \ Metric.ball 0 ((m : ℝ) + 1))) atTop (𝓝 0) := by
        have hv : Tendsto (fun m : ℕ ↦ (τ.variation (V \ Metric.ball 0 ((m : ℝ) + 1))).toReal)
            atTop (𝓝 0) := by
          have ht0 := tendsto_measure_iInter_atTop
            (s := fun m : ℕ ↦ V \ Metric.ball (0 : Euc (Fin n)) ((m : ℝ) + 1))
            (fun _ ↦
              (hV_open.measurableSet.diff Metric.isOpen_ball.measurableSet).nullMeasurableSet)
            (fun i j hij ↦ sdiff_subset_sdiff subset_rfl
              (Metric.ball_subset_ball (by linarith [Nat.cast_le (α := ℝ).mpr hij])))
            ⟨0, measure_ne_top τ.variation _⟩
          have hemp : (⋂ m : ℕ, V \ Metric.ball 0 ((m : ℝ) + 1)) = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
              obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
              exact (mem_iInter.mp hx m).2 (mem_ball_zero_iff.mpr (by linarith))
          rw [hemp, measure_empty] at ht0
          exact ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht0
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hv
        rw [sub_zero, Real.norm_eq_abs]
        have htr := ENNReal.toReal_mono
          (measure_ne_top τ.variation (V \ Metric.ball 0 ((m : ℝ) + 1)))
          (τ.eNorm_measure_le_variation (V \ Metric.ball 0 ((m : ℝ) + 1)))
        rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at htr
      have hsub0 : τ V - 0 = τ V := sub_zero _
      refine (hsub0 ▸ ((tendsto_const_nhds (x := τ V)).sub hrem)).congr'
        (Eventually.of_forall fun m ↦ ?_)
      dsimp only
      let Bm : Set (Euc (Fin n)) := Metric.ball 0 ((m : ℝ) + 1)
      have hBm : MeasurableSet Bm := Metric.isOpen_ball.measurableSet
      have hu := τ.of_union (disjoint_sdiff_self_right.mono_left (inter_subset_right : V ∩ Bm ⊆ Bm))
        (hV_open.measurableSet.inter hBm) (hV_open.measurableSet.diff hBm)
      rw [Set.inter_union_sdiff] at hu; linarith
    have ht_r : Tendsto (fun m : ℕ ↦ ∫ᵛ x in V ∩ Metric.ball 0 ((m : ℝ) + 1), w1pTopRep Ω u x
          ∂[mulRR; extendedFrontierDistPairing Ω F U]) atTop
        (𝓝 (∫ᵛ x in V, w1pTopRep Ω u x ∂[mulRR; extendedFrontierDistPairing Ω F U])) := by
      have hrew : (fun m : ℕ ↦ ∫ᵛ x in V ∩ Metric.ball 0 ((m : ℝ) + 1), w1pTopRep Ω u x
            ∂[mulRR; extendedFrontierDistPairing Ω F U]) =
          fun m : ℕ ↦ ∫ᵛ x, (V ∩ Metric.ball 0 ((m : ℝ) + 1)).indicator (w1pTopRep Ω u) x
            ∂[mulRR; extendedFrontierDistPairing Ω F U] :=
        funext fun m ↦ (VectorMeasure.integral_indicator
          (hV_open.measurableSet.inter Metric.isOpen_ball.measurableSet)).symm
      rw [hrew, ← VectorMeasure.integral_indicator hV_open.measurableSet]
      refine VectorMeasure.tendsto_integral_of_dominated_convergence
        (fun _ ↦ ‖TauCeti.W1p.value u‖)
        (fun m ↦ ((measurable_w1pTopRep Ω u).indicator
          (hV_open.measurableSet.inter Metric.isOpen_ball.measurableSet)).aestronglyMeasurable)
        (integrable_const _)
        (fun m ↦ ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ V ∩ Metric.ball 0 ((m : ℝ) + 1)
          · simp only [indicator_of_mem hx, Real.norm_eq_abs]; exact abs_w1pTopRep_le Ω u x
          · simp [hx, norm_nonneg _])
        (ae_of_all _ fun x ↦ ?_)
      by_cases hxV : x ∈ V
      · rw [indicator_of_mem hxV]
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt ‖x‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop m₀] with m hm
        have hxb : x ∈ Metric.ball (0 : Euc (Fin n)) ((m : ℝ) + 1) :=
          mem_ball_zero_iff.mpr (hm₀.trans_le (by linarith [Nat.cast_le (α := ℝ).mpr hm]))
        exact (indicator_of_mem (⟨hxV, hxb⟩ : x ∈ V ∩ Metric.ball 0 ((m : ℝ) + 1)) _).symm
      · simp [hxV]
    exact tendsto_nhds_unique ht_l (ht_r.congr fun m ↦ (hball_m m).symm)
  linarith [htr0, hdiv_U, hσw_U, hanz_V]

/-- **Theorem 10.4(i)–(ii) (`\label{thm:extend_traceapprox}`, `main.tex` lines 4557–4572)**:
for any open $U \subseteq \Omega$ (not necessarily bounded or compactly contained in $\Omega$) and
$\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$, there exists a Borel $\mathcal{L}^1$-null set
$N \subseteq (0, \infty)$ such that for every $\varepsilon \in (0, \infty) \setminus N$:
1. `extendedParallelTraceMeasure Ω F U ε` is concentrated on `frontier (parallelSet U ε)` and
   satisfies `HasNormalTraceMeasure Ω F (parallelSet U ε) (extendedParallelTraceMeasure Ω F U ε)`,
2. $\langle \mathbf{F} \cdot \nu, u \rangle_{\partial U^\varepsilon} =
   \int_{\partial U^\varepsilon} u\,\mathrm{d}(\mathbf{F} \cdot \nu)_{\partial U^\varepsilon}$ for
   every $u \in W^{1,\infty}(\Omega)$, and
3. along any sequence $\varepsilon_k \to 0^+$ in $(0, \infty) \setminus N$,
   $\int_{\partial U^{\varepsilon_k}} u\,
   \mathrm{d}(\mathbf{F} \cdot \nu)_{\partial U^{\varepsilon_k}}
   \to \langle \mathbf{F} \cdot \nu, u \rangle_{\partial U}$. -/
theorem exists_null_extendedParallelTraceMeasure (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) :
    ∃ N : Set ℝ, MeasurableSet N ∧ N ⊆ Ioi 0 ∧ volume N = 0 ∧
      (∀ ε ∈ Ioi (0 : ℝ) \ N,
        IsConcentratedOn (extendedParallelTraceMeasure Ω F U ε) (frontier (parallelSet U ε)) ∧
        HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F (parallelSet U ε)
          (extendedParallelTraceMeasure Ω F U ε) ∧
        ∀ u : TauCeti.W1p volume Ω ⊤,
          normalTraceW1Infty Ω F (parallelSet U ε) u =
            ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; extendedParallelTraceMeasure Ω F U ε]) ∧
      (∀ (εs : ℕ → ℝ), Tendsto εs atTop (𝓝[>] 0) → (∀ k, εs k ∈ Ioi (0 : ℝ) \ N) →
        ∀ u : TauCeti.W1p volume Ω ⊤,
          Tendsto
            (fun k ↦ ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; extendedParallelTraceMeasure Ω F U (εs k)])
            atTop (𝓝 (normalTraceW1Infty Ω F U u))) := by
  let dis := exists_isLevelSetDisintegration_extendedFrontierDistPairing Ω hF hU hUΩ
  let τ : Measure ℝ := dis.choose; let μSlice : ℝ → SignM n := dis.choose_spec.choose
  have hdis : IsLevelSetDisintegration U (extendedFrontierDistPairing Ω F U) τ μSlice :=
    dis.choose_spec.choose_spec
  let _ : IsFiniteMeasure τ := hdis.isFiniteMeasure_tau
  have hτ_ac : τ = volume.withDensity (τ.rnDeriv volume) := by
    have h0 := realSingularMeasurePart_extendedFrontierDistPairing_eq_zero Ω hF hU hUΩ hdis
    rw [realSingularMeasurePart_eq_singularPart] at h0
    conv_lhs => rw [← τ.rnDeriv_add_singularPart volume, h0, add_zero]
  obtain ⟨ψ_seq, hψ_dense⟩ := MeasureTheory.exists_isInductiveLimitDenseSeq (Euc (Fin n)) ℝ
  have hP₁ : ∀ᵐ t ∂(volume : Measure ℝ), (frontier U).Nonempty → 0 < t →
      frontier (parallelSet U t) = {x ∈ U | frontierDist U x = t} := by
    rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
    · exact ae_of_all _ fun _ h ↦ False.elim (h.ne_empty hfr_emp)
    · have hU_ne : U.Nonempty := by rw [nonempty_iff_ne_empty]; rintro rfl; simp at hfr
      have hU_univ : U ≠ Set.univ := by rintro rfl; simp at hfr
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (volume_frontier_parallelSet_ne_levelSet hU hU_ne hU_univ)] with t ht _ ht_pos
      exact by_contra fun hne ↦ ht ⟨ht_pos, hne⟩
  have hP₂ : ∀ᵐ t ∂(volume : Measure ℝ), 0 < t →
      F.variation (frontier (parallelSet U t)) = 0 ∧
        (divMeasure (Ω : Set _) F).variation (frontier (parallelSet U t)) = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      ((countable_measure_frontier_parallelSet_ne_zero
        (F.variation + (divMeasure (Ω : Set _) F).variation) hU).measure_zero volume)]
      with t ht ht_pos
    have h0 : (F.variation + (divMeasure (Ω : Set _) F).variation)
        (frontier (parallelSet U t)) = 0 := by_contra fun hne ↦ ht ⟨ht_pos, hne⟩
    rwa [add_apply, add_eq_zero] at h0
  have hemp_ae : ∀ᵐ t ∂(volume : Measure ℝ), frontier U = ∅ → (τ.rnDeriv volume t).toReal = 0 := by
    rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
    · have hτ0 : τ = 0 := by
        have := hdis.tau_eq_map_variation hU
        rw [extendedFrontierDistPairing_eq_zero_of_frontier_eq_empty Ω hF hU hUΩ hfr_emp] at this
        simpa using this
      filter_upwards [hτ0 ▸ Measure.rnDeriv_zero volume] with t ht _; simp [ht]
    · exact ae_of_all _ fun _ h ↦ False.elim (hfr.ne_empty h)
  have hae_rn_var : ∀ᵐ t ∂(volume : Measure ℝ),
      (τ.rnDeriv volume t).toReal = 0 ∨ (μSlice t).variation univ = 1 := by
    let B : Set ℝ := {t | (μSlice t).variation univ ≠ 1}
    have hB_meas : MeasurableSet B :=
      (hdis.measurable_variation_apply MeasurableSet.univ) (measurableSet_singleton 1).compl
    have hτB : τ B = 0 := by
      simpa [ae_iff] using (hdis.ae_variation_eq_one hU).mono fun _ h (hb : _ ≠ 1) ↦ hb h.2
    have hwd_B : ∫⁻ t in B, τ.rnDeriv volume t ∂volume = 0 := by
      rw [← withDensity_apply _ hB_meas]
      exact nonpos_iff_eq_zero.mp ((Measure.withDensity_rnDeriv_le τ volume B).trans_eq hτB)
    filter_upwards [(ae_restrict_iff' hB_meas).mp
      ((lintegral_eq_zero_iff (Measure.measurable_rnDeriv τ volume)).mp hwd_B)] with t ht
    exact (em (t ∈ B)).elim (fun htB ↦ Or.inl (by simp [ht htB]))
      (fun htB ↦ Or.inr (not_not.mp htB))
  have hP₆ : ∀ᵐ t ∂(volume : Measure ℝ), ∀ m : ℕ,
      Tendsto (fun r : ℝ ↦ (2 * r)⁻¹ * ∫ s in Ioo (t - r) (t + r),
          (∫ᵛ x, ψ_seq m x ∂[mulRR; μSlice s]) * (τ.rnDeriv volume s).toReal ∂volume)
        (𝓝[>] 0) (𝓝 ((∫ᵛ x, ψ_seq m x ∂[mulRR; μSlice t]) * (τ.rnDeriv volume t).toReal)) :=
    ae_all_iff.mpr fun m ↦ ae_tendsto_Ioo_average_ext <|
      integrable_slice_mul_rnDeriv hU hdis (ψ_seq m).continuous.measurable (norm_nonneg _)
        fun x ↦ (Real.norm_eq_abs _).symm.trans_le
          (BoundedContinuousFunction.norm_coe_le_norm (ψ_seq m).toBoundedContinuousFunction x)
  let tailFn : ℕ → ℝ → ℝ := fun R s ↦
    ((μSlice s).variation (Metric.closedBall (0 : Euc (Fin n)) R)ᶜ).toReal *
      (τ.rnDeriv volume s).toReal
  have htail_int (R : ℕ) : Integrable (tailFn R) volume := by
    have hmeas : Measurable (tailFn R) :=
      ((hdis.measurable_variation_apply isClosed_closedBall.measurableSet.compl).ennreal_toReal).mul
        (Measure.measurable_rnDeriv τ volume).ennreal_toReal
    refine (@Measure.integrable_toReal_rnDeriv _ _ τ volume _).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hae_rn_var] with s hs
    dsimp only [tailFn]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg]
    rcases hs with h0 | hv1
    · rw [h0, mul_zero]
    · refine mul_le_of_le_one_left ENNReal.toReal_nonneg ?_
      have hle : (μSlice s).variation (Metric.closedBall 0 R)ᶜ ≤ 1 :=
        (measure_mono (subset_univ _)).trans_eq hv1
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  have hP₇ : ∀ᵐ t ∂(volume : Measure ℝ), ∀ R : ℕ,
      Tendsto (fun r : ℝ ↦ (2 * r)⁻¹ * ∫ s in Ioo (t - r) (t + r), tailFn R s ∂volume)
        (𝓝[>] 0) (𝓝 (tailFn R t)) :=
    ae_all_iff.mpr fun R ↦ ae_tendsto_Ioo_average_ext (htail_int R)
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_null⟩ := exists_measurable_superset_of_null <| ae_iff.mp <|
    hP₁.and (hP₂.and (hae_rn_var.and (hemp_ae.and
      ((ae_tendsto_Ioo_average_ext (Measure.integrable_toReal_rnDeriv (μ := τ))).and
        (hP₆.and hP₇)))))
  let N : Set ℝ := N₀ ∩ Ioi 0
  have hmain : ∀ ε ∈ Ioi (0 : ℝ) \ N,
      IsConcentratedOn (extendedParallelTraceMeasure Ω F U ε) (frontier (parallelSet U ε)) ∧
      HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F (parallelSet U ε)
        (extendedParallelTraceMeasure Ω F U ε) ∧
      ∀ u : TauCeti.W1p volume Ω ⊤,
        normalTraceW1Infty Ω F (parallelSet U ε) u =
          ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; extendedParallelTraceMeasure Ω F U ε] := by
    rintro ε ⟨hε_pos : 0 < ε, hε_notN⟩
    obtain ⟨hp₁, hp₂, hp₃, hp₃', hp₅, hp₆, hp₇⟩ :=
      not_not.mp fun hng ↦ hε_notN ⟨hN₀_sub hng, hε_pos⟩
    have hν_eq : extendedParallelTraceMeasure Ω F U ε =
        (τ.rnDeriv volume ε).toReal • μSlice ε :=
      extendedParallelTraceMeasure_eq_smul Ω hF hU hUΩ hε_pos
    rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
    · have hν0 : extendedParallelTraceMeasure Ω F U ε = 0 := by
        rw [hν_eq, hp₃' hfr_emp, zero_smul]
      have hpar_eq : parallelSet U ε = U := by
        ext x; simp [parallelSet_of_pos U hε_pos, hfr_emp, ENNReal.ofReal_lt_top]
      have hw0 (u : TauCeti.W1p volume Ω ⊤) : normalTraceW1Infty Ω F U u = 0 :=
        normalTraceW1Infty_eq_zero_of_frontier_eq_empty Ω hF hU hUΩ hfr_emp u
      rw [hν0, hpar_eq]
      refine ⟨isConcentratedOn_zero _, hasNormalTraceMeasure_iff.mpr
        ⟨isConcentratedOn_zero _, fun φ hφ hcφ hsφ ↦ by
          rw [← normalTraceW1Infty_eq_normalTraceC1 Ω hF hU.measurableSet hφ hcφ hsφ, hw0]; simp⟩,
        fun u ↦ by simp [hw0 u]⟩
    · have hU_ne : U.Nonempty := by rw [nonempty_iff_ne_empty]; rintro rfl; simp at hfr
      have hU_univ : U ≠ Set.univ := by rintro rfl; simp at hfr
      have hconc_ε : IsConcentratedOn (extendedParallelTraceMeasure Ω F U ε)
          (frontier (parallelSet U ε)) := by
        rw [hν_eq, hp₁ hfr hε_pos]; exact (hdis.concentrated_levelSet hε_pos).smul _
      have htrace_u : ∀ u : TauCeti.W1p volume Ω ⊤,
          normalTraceW1Infty Ω F (parallelSet U ε) u =
            ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; extendedParallelTraceMeasure Ω F U ε] := fun u ↦ by
        let νtot := F.variation + (divMeasure (Ω : Set _) F).variation
        have hcnt_fr := countable_measure_frontier_parallelSet_ne_zero νtot hU
        have hC_bad : {r : ℝ | 0 < r ∧ r < ε / 2 ∧
            (νtot (frontier (parallelSet U (ε - r))) ≠ 0 ∨
              νtot (frontier (parallelSet U (ε + r))) ≠ 0)}.Countable := by
          have hinj1 : Function.Injective (fun r : ℝ ↦ ε - r) := fun a b (h : ε - a = ε - b) ↦ by
            linarith
          have hc1 : {r : ℝ | 0 < r ∧ r < ε / 2 ∧
              νtot (frontier (parallelSet U (ε - r))) ≠ 0}.Countable :=
            (hcnt_fr.preimage hinj1).mono fun r ⟨_, hlt, hne⟩ ↦
              show 0 < ε - r ∧ νtot (frontier (parallelSet U (ε - r))) ≠ 0 from ⟨by linarith, hne⟩
          have hc2 : {r : ℝ | 0 < r ∧ r < ε / 2 ∧
              νtot (frontier (parallelSet U (ε + r))) ≠ 0}.Countable :=
            (hcnt_fr.preimage (add_right_injective ε)).mono fun r ⟨hr, _, hne⟩ ↦
              show 0 < ε + r ∧ νtot (frontier (parallelSet U (ε + r))) ≠ 0 from ⟨by linarith, hne⟩
          exact (hc1.union hc2).mono fun r ⟨hr1, hr2, hor⟩ ↦
            hor.elim (fun h ↦ Or.inl ⟨hr1, hr2, h⟩) (fun h ↦ Or.inr ⟨hr1, hr2, h⟩)
        have hex_h (k : ℕ) : ∃ r : ℝ, 0 < r ∧ r < min (ε / 2) (1 / ((k : ℝ) + 1)) ∧
            F.variation (frontier (parallelSet U (ε - r))) = 0 ∧
            F.variation (frontier (parallelSet U (ε + r))) = 0 ∧
            (divMeasure (Ω : Set _) F).variation (frontier (parallelSet U (ε + r))) = 0 := by
          let b : ℝ := min (ε / 2) (1 / ((k : ℝ) + 1))
          have hunc : ¬ (Ioo 0 b).Countable := by
            rw [Cardinal.Real.Ioo_countable_iff]
            linarith [lt_min (half_pos hε_pos) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
          obtain ⟨r, hrI, hr_not⟩ : ∃ r ∈ Ioo 0 b, r ∉ {r : ℝ | 0 < r ∧ r < ε / 2 ∧
              (νtot (frontier (parallelSet U (ε - r))) ≠ 0 ∨
                νtot (frontier (parallelSet U (ε + r))) ≠ 0)} := by
            by_contra! hsub; exact hunc (hC_bad.mono hsub)
          have h1 : νtot (frontier (parallelSet U (ε - r))) = 0 := by_contra fun hne ↦
            hr_not ⟨hrI.1, hrI.2.trans_le (min_le_left _ _), Or.inl hne⟩
          have h2 : νtot (frontier (parallelSet U (ε + r))) = 0 := by_contra fun hne ↦
            hr_not ⟨hrI.1, hrI.2.trans_le (min_le_left _ _), Or.inr hne⟩
          rw [add_apply, add_eq_zero] at h1 h2
          exact ⟨r, hrI.1, hrI.2, h1.1, h2.1, h2.2⟩
        choose hk hk_pos hk_ub hk_Ft hk_Fs _ using hex_h
        have hk_lim : Tendsto hk atTop (𝓝 0) := squeeze_zero (fun k ↦ (hk_pos k).le)
          (fun k ↦ (hk_ub k).le.trans (min_le_right _ _))
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hk_gt : Tendsto hk atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hk_lim
            (Eventually.of_forall hk_pos)
        let G : VecM n := smulVectorMeasure (w1pTopRep Ω u) F
        let σ : SignM n := divMeasure (Ω : Set _) G
        have hσ_fr0 : σ.variation (frontier (parallelSet U ε)) = 0 := by
          obtain ⟨hF0, hdiv0⟩ := hp₂ hε_pos
          rw [show σ = divMeasure (Ω : Set _) G from rfl, divMeasure_w1pTop_smul]
          exact nonpos_iff_eq_zero.mp (((VectorMeasure.variation_add_le _).trans (add_le_add
            (((variation_signedSmul_le_smul _ (ae_of_all _ (abs_w1pTopRep_le Ω u))) _).trans_eq
              (by simp [hdiv0]))
            (((variation_anzellottiPairing_le Ω hF u) _).trans_eq (by simp [hF0])))).trans_eq
            (add_zero 0))
        have ht_cl : Tendsto (fun k ↦ -σ (closure (parallelSet U (ε + hk k)))) atTop
            (𝓝 (normalTraceW1Infty Ω F (parallelSet U ε) u)) := by
          rw [normalTraceW1Infty_def]
          have heval (S : Set (Euc (Fin n))) (hS : MeasurableSet S) :
              σ S = ∫ᵛ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂[mulRR; σ] := by
            rw [VectorMeasure.integral_indicator_const (1 : ℝ) hS, mul_apply', one_mul]
          refine (Tendsto.neg ?_)
          have hrew_cl : (fun k : ℕ ↦ σ (closure (parallelSet U (ε + hk k)))) =
              fun k : ℕ ↦ ∫ᵛ x, (closure (parallelSet U (ε + hk k))).indicator
                (fun _ ↦ (1 : ℝ)) x ∂[mulRR; σ] :=
            funext fun _ ↦ heval _ isClosed_closure.measurableSet
          rw [hrew_cl, heval _ (isOpen_parallelSet hU ε).measurableSet]
          refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun _ ↦ ((measurable_const : Measurable fun _ : Euc (Fin n) ↦ (1 : ℝ)).indicator
              isClosed_closure.measurableSet).aestronglyMeasurable) (integrable_const 1)
            (fun k ↦ ae_of_all _ fun x ↦ by
              by_cases hx : x ∈ closure (parallelSet U (ε + hk k)) <;> simp [hx]) ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp hσ_fr0] with x hx_not_fr
          by_cases hx : x ∈ parallelSet U ε
          · rw [parallelSet_eq_setOf_frontierDist_gt hε_pos hfr] at hx
            rw [indicator_of_mem (by rwa [parallelSet_eq_setOf_frontierDist_gt hε_pos hfr])]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [(tendsto_order.mp hk_lim).2 (frontierDist U x - ε)
              (sub_pos.mpr hx.2)] with k hk_lt
            have hx_mem : x ∈ parallelSet U (ε + hk k) := by
              rw [parallelSet_eq_setOf_frontierDist_gt (by linarith [hk_pos k]) hfr]
              exact ⟨hx.1, by linarith⟩
            exact (indicator_of_mem (subset_closure hx_mem) (fun _ ↦ (1 : ℝ))).symm
          · rw [indicator_of_notMem hx]
            refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦
              (indicator_of_notMem (fun hxcl ↦ hx_not_fr
                ⟨closure_mono (parallelSet_antitone U (by linarith [hk_pos k])) hxcl,
                  by rwa [(isOpen_parallelSet hU ε).interior_eq]⟩) (fun _ ↦ (1 : ℝ))).symm)
        have ht_rem : Tendsto (fun k ↦ (2 * hk k)⁻¹ *
            ∫ᵛ x in parallelSet U (ε - hk k) \ closure (parallelSet U (ε + hk k)),
              frontierDist U x - (ε - hk k) ∂[mulRR; σ]) atTop (𝓝 0) := by
          let Wk := fun k ↦ parallelSet U (ε - hk k) \ closure (parallelSet U (ε + hk k))
          have hWk_m (k : ℕ) : MeasurableSet (Wk k) :=
            (isOpen_parallelSet hU _).measurableSet.diff isClosed_closure.measurableSet
          have hvar_lim : Tendsto (fun k ↦ (σ.variation (Wk k)).toReal) atTop (𝓝 0) := by
            have hlint : Tendsto (fun k ↦ ∫ x, (Wk k).indicator (fun _ ↦ (1 : ℝ)) x ∂σ.variation)
                atTop (𝓝 (∫ _ : Euc (Fin n), (0 : ℝ) ∂σ.variation)) := by
              refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
                (fun k ↦ (measurable_const.indicator (hWk_m k)).aestronglyMeasurable)
                (integrable_const 1)
                (fun k ↦ ae_of_all _ fun x ↦ by by_cases hx : x ∈ Wk k <;> simp [hx]) ?_
              filter_upwards [measure_eq_zero_iff_ae_notMem.mp hσ_fr0] with x hx_not_fr
              refine tendsto_const_nhds.congr' ?_
              by_cases hxε : x ∈ parallelSet U ε
              · rw [parallelSet_eq_setOf_frontierDist_gt hε_pos hfr] at hxε
                filter_upwards [(tendsto_order.mp hk_lim).2 (frontierDist U x - ε)
                  (sub_pos.mpr hxε.2)] with k hk_lt
                have hm : x ∈ parallelSet U (ε + hk k) := by
                  rw [parallelSet_eq_setOf_frontierDist_gt (by linarith [hk_pos k]) hfr]
                  exact ⟨hxε.1, by linarith⟩
                exact (indicator_of_notMem (fun (hw : x ∈ Wk k) ↦ hw.2 (subset_closure hm)) _).symm
              · by_cases hxU : x ∈ U
                · have hlt : frontierDist U x < ε := lt_of_le_of_ne
                    (not_lt.mp fun hgt ↦ hxε <| by
                      rw [parallelSet_eq_setOf_frontierDist_gt hε_pos hfr]; exact ⟨hxU, hgt⟩)
                    fun heq ↦ hx_not_fr <| by rw [hp₁ hfr hε_pos]; exact ⟨hxU, heq⟩
                  filter_upwards [(tendsto_order.mp hk_lim).2 (ε - frontierDist U x)
                    (sub_pos.mpr hlt)] with k hk_lt
                  refine (indicator_of_notMem (fun (hw : x ∈ Wk k) ↦ ?_) _).symm
                  have hw1 := hw.1
                  have hub := (hk_ub k).trans_le (min_le_left _ _)
                  rw [parallelSet_eq_setOf_frontierDist_gt (by linarith) hfr] at hw1
                  linarith [hw1.2]
                · refine Eventually.of_forall fun k ↦ (indicator_of_notMem (fun (hw : x ∈ Wk k) ↦
                    hxU (parallelSet_subset_self U
                      (by linarith [(hk_ub k).trans_le (min_le_left _ _)]) hw.1)) _).symm
            simpa [integral_indicator (hWk_m _), Measure.real_def] using hlint
          refine squeeze_zero_norm (fun k ↦ ?_) hvar_lim
          have hkp := hk_pos k; have hub := (hk_ub k).trans_le (min_le_left _ _)
          have ht_pos : 0 < ε - hk k := by linarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * hk k)),
            ← Real.norm_eq_abs]
          have hbd_W : ∀ᵐ x ∂(σ.restrict (Wk k)).variation,
              ‖frontierDist U x - (ε - hk k)‖ ≤ 2 * hk k := by
            filter_upwards [measure_eq_zero_iff_ae_notMem.mp
              (isConcentratedOn_iff.mp (isConcentratedOn_restrict_self σ (hWk_m k)))] with x hx
            obtain ⟨_, hgt, hle⟩ := parallelSet_diff_closure_subset_setOf_frontierDist_Ioc
              hU hU_ne hU_univ ht_pos (by linarith : ε - hk k < ε + hk k) (not_not.mp hx)
            rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
          have hint_le := (VectorMeasure.norm_integral_le_of_norm_le_const hbd_W).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (by positivity) (by simp : ‖mulRR‖ ≤ 1)) measureReal_nonneg)
          rw [VectorMeasure.variation_restrict (hWk_m k), Measure.real_def,
            Measure.restrict_apply_univ] at hint_le
          exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
            (inv_mul_cancel_left₀ (by positivity) _)
        have ht_lhs : Tendsto (fun k ↦ (2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k),
            (∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; μSlice t]) * (τ.rnDeriv volume t).toReal ∂volume) atTop
            (𝓝 (normalTraceW1Infty Ω F (parallelSet U ε) u)) := by
          have ht_sub : Tendsto (fun k ↦ -σ (closure (parallelSet U (ε + hk k))) -
              (2 * hk k)⁻¹ * ∫ᵛ x in parallelSet U (ε - hk k) \ closure (parallelSet U (ε + hk k)),
                frontierDist U x - (ε - hk k) ∂[mulRR; σ]) atTop
              (𝓝 (normalTraceW1Infty Ω F (parallelSet U ε) u)) := by
            simpa only [sub_zero] using ht_cl.sub ht_rem
          refine ht_sub.congr' (Eventually.of_forall fun k ↦ ?_)
          dsimp only
          have hkp := hk_pos k; have hub := (hk_ub k).trans_le (min_le_left _ _)
          have ht0 : 0 < ε - hk k := by linarith
          have hts : ε - hk k < ε + hk k := by linarith
          have hst_eq := integral_trapezoidCutoff_divMeasure_smul_extended Ω hF hU hUΩ ht0 hts
            (hk_Ft k) (hk_Fs k) u
          rw [integral_trapezoidCutoff_decomp_ext hU ht0 hts] at hst_eq
          let strip := {x ∈ U | ε - hk k < frontierDist U x ∧ frontierDist U x < ε + hk k}
          have hS_m : MeasurableSet strip :=
            hU.measurableSet.inter (isOpen_Ioo.preimage (continuous_frontierDist U)).measurableSet
          have hcol_eq : ∫ᵛ x in parallelSet U (ε - hk k) \ closure (parallelSet U (ε + hk k)),
                w1pTopRep Ω u x ∂[mulRR; extendedFrontierDistPairing Ω F U] =
              ∫ᵛ x in strip, w1pTopRep Ω u x ∂[mulRR; extendedFrontierDistPairing Ω F U] := by
            let Wk := parallelSet U (ε - hk k) \ closure (parallelSet U (ε + hk k))
            have hWk_m : MeasurableSet Wk :=
              ((isOpen_parallelSet hU _).sdiff isClosed_closure).measurableSet
            have hstrip_sub : strip ⊆ Wk := fun x ⟨hxU, hgt, hlt⟩ ↦ by
              refine ⟨by rw [parallelSet_eq_setOf_frontierDist_gt ht0 hfr]; exact ⟨hxU, hgt⟩,
                fun hxcl ↦ ?_⟩
              have hge := closure_parallelSet_subset_setOf_frontierDist_ge hU hU_ne hU_univ
                (ht0.trans hts) hxcl
              linarith [hge.2]
            have hdiff_sub : Wk \ strip ⊆ {x ∈ U | frontierDist U x = ε + hk k} := by
              intro x ⟨hxW, hns⟩
              obtain ⟨hxU, hgt, hle⟩ := parallelSet_diff_closure_subset_setOf_frontierDist_Ioc
                hU hU_ne hU_univ ht0 hts hxW
              exact ⟨hxU, le_antisymm hle (not_lt.mp fun hlt ↦ hns ⟨hxU, hgt, hlt⟩)⟩
            have hdiff0 : ∫ᵛ x in Wk \ strip, w1pTopRep Ω u x
                ∂[mulRR; extendedFrontierDistPairing Ω F U] = 0 := by
              rw [← signedSmul_apply (integrable_w1pTopRep _ Ω u)]
              have hv0 : (signedSmul (w1pTopRep Ω u)
                  (extendedFrontierDistPairing Ω F U)).variation (Wk \ strip) = 0 := by
                refine nonpos_iff_eq_zero.mp
                  (((variation_signedSmul_le_smul _
                    (ae_of_all _ (abs_w1pTopRep_le Ω u))) _).trans_eq
                    ?_)
                rw [smul_apply, smul_eq_mul, measure_mono_null hdiff_sub
                  (variation_extendedFrontierDistPairing_levelSet_eq_zero Ω hF hU hUΩ
                    (ht0.trans hts)), mul_zero]
              exact (VectorMeasure.variation_apply_eq_zero (hWk_m.diff hS_m)).mp hv0 _ subset_rfl
                (hWk_m.diff hS_m)
            have hsp := (signedSmul (w1pTopRep Ω u) (extendedFrontierDistPairing Ω F U)).of_union
              (A := strip) (B := Wk \ strip) disjoint_sdiff_self_right hS_m (hWk_m.diff hS_m)
            rw [Set.union_sdiff_cancel hstrip_sub,
              signedSmul_apply (integrable_w1pTopRep _ Ω u),
              signedSmul_apply (integrable_w1pTopRep _ Ω u),
              signedSmul_apply (integrable_w1pTopRep _ Ω u), hdiff0, add_zero] at hsp
            exact hsp
          have hstrip_dis : ∫ᵛ x in strip, w1pTopRep Ω u x
                ∂[mulRR; extendedFrontierDistPairing Ω F U] =
              ∫ t in Ioo (ε - hk k) (ε + hk k),
                (∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; μSlice t]) *
                  (τ.rnDeriv volume t).toReal ∂volume := by
            have hind_eq : U.indicator (strip.indicator (w1pTopRep Ω u)) =
                strip.indicator (w1pTopRep Ω u) := by
              ext x; by_cases hx : x ∈ strip <;> [simp [hx, hx.1]; simp [hx]]
            have hd_eq := hdis.integral_eq ((measurable_w1pTopRep Ω u).indicator hS_m)
              ⟨‖TauCeti.W1p.value u‖, fun x ↦ by
                by_cases hx : x ∈ strip
                · simp only [indicator_of_mem hx]; exact abs_w1pTopRep_le Ω u x
                · simp [hx, norm_nonneg _]⟩
            rw [hind_eq, VectorMeasure.integral_indicator hS_m] at hd_eq
            rw [hd_eq]
            conv_lhs => rw [hτ_ac]
            rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv τ volume)
                (Measure.rnDeriv_lt_top τ volume),
              ← MeasureTheory.integral_indicator measurableSet_Ioo]
            have hae_vol : ∀ᵐ t ∂volume, τ.rnDeriv volume t ≠ 0 →
                0 < t ∧ IsConcentratedOn (μSlice t) {x ∈ U | frontierDist U x = t} ∧
                  (μSlice t).variation {x ∈ U | frontierDist U x = t} = 1 :=
              (ae_withDensity_iff (Measure.measurable_rnDeriv τ volume)).mp
                (hτ_ac ▸ hdis.ae_slice)
            refine integral_congr_ae (hae_vol.mono fun t htI ↦ ?_)
            dsimp only
            by_cases ht_mem : t ∈ Ioo (ε - hk k) (ε + hk k)
            · rw [indicator_of_mem ht_mem]
              by_cases hrn0 : τ.rnDeriv volume t = 0
              · simp [hrn0]
              · obtain ⟨_, hconc_t, _⟩ := htI hrn0
                have hcongr : strip.indicator (w1pTopRep Ω u) =ᵐ[(μSlice t).variation]
                    w1pTopRep Ω u :=
                  (measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc_t)).mono
                    fun x hx ↦ by
                      obtain ⟨hxU, hxd⟩ := not_not.mp hx
                      exact indicator_of_mem (⟨hxU, hxd ▸ ht_mem⟩ : x ∈ strip) _
                rw [VectorMeasure.integral_congr_ae hcongr, smul_eq_mul, mul_comm]
            · rw [indicator_of_notMem ht_mem]
              by_cases hrn0 : τ.rnDeriv volume t = 0
              · simp [hrn0]
              · obtain ⟨_, hconc_t, _⟩ := htI hrn0
                have hcongr : strip.indicator (w1pTopRep Ω u) =ᵐ[(μSlice t).variation] 0 :=
                  (measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc_t)).mono
                    fun x hx ↦ by
                      obtain ⟨_, hxd⟩ := not_not.mp hx
                      exact indicator_of_notMem (fun (hs : x ∈ strip) ↦ ht_mem (hxd ▸ hs.2)) _
                rw [VectorMeasure.integral_congr_ae hcongr, Pi.zero_def,
                  VectorMeasure.integral_zero, smul_zero]
          rw [hcol_eq, hstrip_dis] at hst_eq
          have h2k : (ε + hk k) - (ε - hk k) = 2 * hk k := by ring
          rw [h2k] at hst_eq
          have h2kne : 2 * hk k ≠ 0 := by positivity
          field_simp [h2kne]; linarith
        rw [hν_eq]
        let T : ℝ → ℝ := fun t ↦ (τ.rnDeriv volume t).toReal
        have hT_int : Integrable T volume := Measure.integrable_toReal_rnDeriv
        have hT_nn : 0 ≤ T ε := ENNReal.toReal_nonneg
        refine eq_of_abs_sub_le_all fun η hη ↦ ?_
        let C_u : ℝ := 2 * (‖TauCeti.W1p.value u‖ + 1)
        have hCu_pos : 0 < C_u := by dsimp [C_u]; positivity
        have htail_lim : Tendsto (fun R : ℕ ↦ tailFn R ε) atTop (𝓝 0) := by
          have hv : Tendsto (fun R : ℕ ↦
              ((μSlice ε).variation (Metric.closedBall (0 : Euc (Fin n)) R)ᶜ).toReal)
              atTop (𝓝 0) := by
            have ht0 := tendsto_measure_iInter_atTop
              (s := fun R : ℕ ↦ (Metric.closedBall (0 : Euc (Fin n)) R)ᶜ)
              (fun _ ↦ isClosed_closedBall.measurableSet.compl.nullMeasurableSet)
              (fun i j hij ↦ compl_subset_compl.mpr
                (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hij)))
              ⟨0, measure_ne_top (μSlice ε).variation _⟩
            have hemp : (⋂ R : ℕ, (Metric.closedBall (0 : Euc (Fin n)) R)ᶜ) = ∅ :=
              eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
                obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
                exact mem_iInter.mp hx R (mem_closedBall_zero_iff.mpr hR.le)
            rw [hemp, measure_empty] at ht0
            exact ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht0
          simpa [tailFn] using hv.mul_const (T ε)
        obtain ⟨R, hR_small⟩ :=
          ((tendsto_order.mp htail_lim).2 (η / (4 * C_u)) (div_pos hη (by positivity))).exists
        let K_R : Set (Euc (Fin n)) :=
          closure (parallelSet U (ε / 2)) ∩ Metric.closedBall 0 R
        have hKR_cpt : IsCompact K_R :=
          (isCompact_closedBall 0 R).of_isClosed_subset
            (isClosed_closure.inter isClosed_closedBall) inter_subset_right
        have hKR_sub : K_R ⊆ (Ω : Set _) :=
          inter_subset_left.trans ((closure_parallelSet_subset hU (half_pos hε_pos)).trans hUΩ)
        obtain ⟨χ, hχ1, hχ01⟩ :=
          TestFunction.exists_eventually_eq_one (Ω := Ω) (n := ⊤) hKR_cpt hKR_sub
        have hf₀_cont : Continuous (fun x ↦ (χ : Euc (Fin n) → ℝ) x * w1pTopRep Ω u x) := by
          have h1 := continuous_indicator_mul Ω.isOpen (continuousOn_w1pTopRep Ω u) χ.continuous
            χ.tsupport_subset
          exact h1.congr fun x ↦ by
            by_cases hx : x ∈ Ω
            · simp [hx, mul_comm]
            · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (χ.tsupport_subset hm)]
        let f₀ : C_c(Euc (Fin n), ℝ) := ⟨⟨fun x ↦ χ x * w1pTopRep Ω u x, hf₀_cont⟩,
          χ.hasCompactSupport.mul_right⟩
        let δ : ℝ := min 1 (η / (4 * (T ε + 1)))
        have hδ : 0 < δ := lt_min zero_lt_one (div_pos hη (by positivity))
        obtain ⟨_, _, hm_approx⟩ := hψ_dense.exists_tsupport_subset_and_forall_norm_sub_lt f₀
        obtain ⟨m, -, hm_lt⟩ := hm_approx δ hδ
        have hslice_est {t : ℝ} (ht_gt : ε / 2 < t) (hv1 : (μSlice t).variation univ = 1) :
            |∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; μSlice t] -
              ∫ᵛ x, (ψ_seq m : Euc (Fin n) → ℝ) x ∂[mulRR; μSlice t]| ≤
              δ + C_u * ((μSlice t).variation (Metric.closedBall 0 R)ᶜ).toReal := by
          let g_diff : Euc (Fin n) → ℝ := fun x ↦ w1pTopRep Ω u x - ψ_seq m x
          have hg_int : (μSlice t).Integrable g_diff :=
            (integrable_w1pTopRep _ Ω u).sub
              ((ψ_seq m).continuous.integrable_of_hasCompactSupport (ψ_seq m).hasCompactSupport)
          change |∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; μSlice t] -
            ∫ᵛ x, (ψ_seq m).toContinuousMap x ∂[mulRR; μSlice t]| ≤ _
          rw [← VectorMeasure.integral_fun_sub (integrable_w1pTopRep _ Ω u)
            ((ψ_seq m).continuous.integrable_of_hasCompactSupport (ψ_seq m).hasCompactSupport)]
          change |∫ᵛ x, g_diff x ∂[mulRR; μSlice t]| ≤ _
          have hB_m : MeasurableSet (Metric.closedBall (0 : Euc (Fin n)) R) :=
            isClosed_closedBall.measurableSet
          have hsp := VectorMeasure.setIntegral_add_compl (μ := μSlice t) (B := mulRR) hB_m hg_int
          rw [← hsp]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · have hae_in : ∀ᵐ x ∂((μSlice t).restrict (Metric.closedBall 0 R)).variation,
                ‖g_diff x‖ ≤ δ := by
              rw [VectorMeasure.variation_restrict hB_m]
              filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
                (isConcentratedOn_iff.mp (hdis.concentrated_levelSet
                  ((half_pos hε_pos).trans ht_gt)))), ae_restrict_mem hB_m] with x hx hxB
              obtain ⟨hxU, hxd⟩ := not_not.mp hx
              have hxKR : x ∈ K_R := ⟨subset_closure (by
                rw [parallelSet_eq_setOf_frontierDist_gt (half_pos hε_pos) hfr]
                exact ⟨hxU, hxd ▸ ht_gt⟩), hxB⟩
              have hχx : (χ : Euc (Fin n) → ℝ) x = 1 := hχ1.self_of_nhdsSet x hxKR
              have hm_x := (hm_lt x).le
              rw [Real.norm_eq_abs] at hm_x ⊢
              rw [abs_sub_comm]
              simpa [g_diff, f₀, hχx] using hm_x
            have h1 := (VectorMeasure.norm_integral_le_of_norm_le_const (B := mulRR) hae_in).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_right hδ.le (by simp : ‖mulRR‖ ≤ 1))
                measureReal_nonneg)
            rw [Real.norm_eq_abs, VectorMeasure.variation_restrict hB_m, Measure.real_def,
              Measure.restrict_apply_univ] at h1
            refine h1.trans (mul_le_of_le_one_right hδ.le ?_)
            have hle1 : (μSlice t).variation (Metric.closedBall 0 R) ≤ 1 :=
              (measure_mono (subset_univ _)).trans_eq hv1
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1
          · have hae_out : ∀ᵐ x ∂((μSlice t).restrict (Metric.closedBall 0 R)ᶜ).variation,
                ‖g_diff x‖ ≤ C_u := by
              refine ae_of_all _ fun x ↦ ?_
              rw [Real.norm_eq_abs]
              have hm_x := (hm_lt x).le; rw [Real.norm_eq_abs] at hm_x
              have hf₀_le : |f₀ x| ≤ ‖TauCeti.W1p.value u‖ := by
                change |χ x * w1pTopRep Ω u x| ≤ _
                rw [abs_mul, abs_of_nonneg (hχ01 x).1]
                exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 x).2).trans
                  (abs_w1pTopRep_le Ω u x)
              have hψ_le : |ψ_seq m x| ≤ ‖TauCeti.W1p.value u‖ + 1 := by
                have := abs_sub_abs_le_abs_sub (ψ_seq m x) (f₀ x)
                linarith [hm_x, hf₀_le, min_le_left (1 : ℝ) (η / (4 * (T ε + 1)))]
              have hu_le := abs_w1pTopRep_le Ω u x
              dsimp [g_diff, C_u]
              linarith [abs_sub (w1pTopRep Ω u x) (ψ_seq m x)]
            have h1 := (VectorMeasure.norm_integral_le_of_norm_le_const (B := mulRR) hae_out).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_right hCu_pos.le (by simp : ‖mulRR‖ ≤ 1))
                measureReal_nonneg)
            rwa [Real.norm_eq_abs, VectorMeasure.variation_restrict hB_m.compl, Measure.real_def,
              Measure.restrict_apply_univ] at h1
        let su : ℝ → ℝ := fun t ↦ ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; μSlice t]
        let sψ : ℝ → ℝ := fun t ↦ ∫ᵛ x, ψ_seq m x ∂[mulRR; μSlice t]
        have hsuT : Integrable (fun t ↦ su t * T t) volume :=
          integrable_slice_mul_rnDeriv hU hdis (measurable_w1pTopRep Ω u) (norm_nonneg _)
            (abs_w1pTopRep_le Ω u)
        have hsψT : Integrable (fun t ↦ sψ t * T t) volume :=
          integrable_slice_mul_rnDeriv hU hdis (ψ_seq m).continuous.measurable (norm_nonneg _)
            fun x ↦ (Real.norm_eq_abs _).symm.trans_le
              (BoundedContinuousFunction.norm_coe_le_norm
                (ψ_seq m).toBoundedContinuousFunction x)
        have hmid_lim : Tendsto (fun k ↦
            |(2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), su t * T t ∂volume - sψ ε * T ε| -
              (δ * ((2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), T t ∂volume) +
                C_u * ((2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), tailFn R t ∂volume) +
                |(2 * hk k)⁻¹ * ∫ t in Ioo (ε - hk k) (ε + hk k), sψ t * T t ∂volume -
                  sψ ε * T ε|))
            atTop (𝓝 (|normalTraceW1Infty Ω F (parallelSet U ε) u - sψ ε * T ε| -
              (δ * T ε + C_u * tailFn R ε + 0))) := by
          have hp6' : Tendsto (fun k ↦ |(2 * hk k)⁻¹ *
              ∫ t in Ioo (ε - hk k) (ε + hk k), sψ t * T t ∂volume - sψ ε * T ε|) atTop (𝓝 0) := by
            have hsub := ((hp₆ m).comp hk_gt).sub (tendsto_const_nhds (x := sψ ε * T ε))
            simpa [sub_self, sψ, T, Function.comp_def] using hsub.abs
          exact ((ht_lhs.sub tendsto_const_nhds).abs).sub
            ((((hp₅.comp hk_gt).const_mul δ).add ((hp₇ R |>.comp hk_gt).const_mul C_u)).add hp6')
        have hle_lim : |normalTraceW1Infty Ω F (parallelSet U ε) u - sψ ε * T ε| ≤
            δ * T ε + C_u * tailFn R ε := by
          have hnonpos := le_of_tendsto hmid_lim (Eventually.of_forall fun k ↦ by
            let Ik := Ioo (ε - hk k) (ε + hk k)
            have hkp := hk_pos k; have hub := (hk_ub k).trans_le (min_le_left _ _)
            have hsplit : ∫ t in Ik, su t * T t ∂volume =
                ∫ t in Ik, sψ t * T t ∂volume + ∫ t in Ik, (su t - sψ t) * T t ∂volume := by
              rw [← integral_add hsψT.integrableOn
                ((hsuT.sub hsψT).integrableOn.congr_fun (fun _ _ ↦ (sub_mul _ _ _).symm)
                  measurableSet_Ioo)]
              exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
            have hbd_k : |(2 * hk k)⁻¹ * ∫ t in Ik, (su t - sψ t) * T t ∂volume| ≤
                δ * ((2 * hk k)⁻¹ * ∫ t in Ik, T t ∂volume) +
                  C_u * ((2 * hk k)⁻¹ * ∫ t in Ik, tailFn R t ∂volume) := by
              rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * hk k)),
                ← Real.norm_eq_abs]
              have hint_bd : ‖∫ t in Ik, (su t - sψ t) * T t ∂volume‖ ≤
                  ∫ t in Ik, (δ * T t + C_u * tailFn R t) ∂volume := by
                refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
                  (((hsuT.sub hsψT).integrableOn.congr_fun (fun _ _ ↦ (sub_mul _ _ _).symm)
                    measurableSet_Ioo).norm)
                  (((hT_int.const_mul δ).add ((htail_int R).const_mul C_u)).integrableOn) ?_)
                filter_upwards [ae_restrict_of_ae hae_rn_var,
                  ae_restrict_mem measurableSet_Ioo] with t ht htI
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                rcases ht with hT0 | hv1
                · simp [T, tailFn, hT0]
                · have hgt : ε / 2 < t := by linarith [htI.1]
                  calc |su t - sψ t| * T t
                      ≤ (δ + C_u * ((μSlice t).variation (Metric.closedBall 0 R)ᶜ).toReal) * T t :=
                        mul_le_mul_of_nonneg_right (hslice_est hgt hv1) ENNReal.toReal_nonneg
                    _ = δ * T t + C_u * tailFn R t := by dsimp [T, tailFn]; ring
              rw [integral_add (hT_int.const_mul δ).integrableOn
                ((htail_int R).const_mul C_u).integrableOn, integral_const_mul,
                integral_const_mul] at hint_bd
              calc (2 * hk k)⁻¹ * ‖∫ t in Ik, (su t - sψ t) * T t ∂volume‖
                  ≤ (2 * hk k)⁻¹ * (δ * ∫ t in Ik, T t ∂volume +
                      C_u * ∫ t in Ik, tailFn R t ∂volume) :=
                    mul_le_mul_of_nonneg_left hint_bd (by positivity)
                _ = δ * ((2 * hk k)⁻¹ * ∫ t in Ik, T t ∂volume) +
                      C_u * ((2 * hk k)⁻¹ * ∫ t in Ik, tailFn R t ∂volume) := by ring
            let A := (2 * hk k)⁻¹ * ∫ t in Ik, sψ t * T t ∂volume - sψ ε * T ε
            let B := (2 * hk k)⁻¹ * ∫ t in Ik, (su t - sψ t) * T t ∂volume
            have heq_ab : (2 * hk k)⁻¹ * ∫ t in Ik, su t * T t ∂volume - sψ ε * T ε = A + B := by
              dsimp [A, B]; rw [hsplit]; ring
            change |(2 * hk k)⁻¹ * ∫ t in Ik, su t * T t ∂volume - sψ ε * T ε| -
              (δ * ((2 * hk k)⁻¹ * ∫ t in Ik, T t ∂volume) +
                C_u * ((2 * hk k)⁻¹ * ∫ t in Ik, tailFn R t ∂volume) + |A|) ≤ 0
            rw [heq_ab]
            linarith [abs_add_le A B, hbd_k])
          linarith
        have hpt_ε : |sψ ε * T ε - ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; T ε • μSlice ε]| ≤
            δ * T ε + C_u * tailFn R ε := by
          rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, mul_comm (T ε)]
          change |sψ ε * T ε - su ε * T ε| ≤ _
          rw [← sub_mul, abs_mul, abs_of_nonneg hT_nn, abs_sub_comm]
          rcases hp₃ with hT0 | hv1
          · dsimp [T, tailFn]; simp [hT0]
          · calc |su ε - sψ ε| * T ε
                ≤ (δ + C_u * ((μSlice ε).variation (Metric.closedBall 0 R)ᶜ).toReal) * T ε :=
                  mul_le_mul_of_nonneg_right (hslice_est (half_lt_self hε_pos) hv1) hT_nn
              _ = δ * T ε + C_u * tailFn R ε := by dsimp [T, tailFn]; ring
        have hδ_le : 2 * (δ * T ε) ≤ η / 2 := by
          calc 2 * (δ * T ε) ≤ 2 * ((η / (4 * (T ε + 1))) * T ε) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (min_le_right _ _) hT_nn) zero_le_two
            _ = (η / 2) * (T ε / (T ε + 1)) := by
                have hpos : T ε + 1 ≠ 0 := by positivity
                field_simp [hpos]; ring
            _ ≤ (η / 2) * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one (by positivity)).mpr (by linarith)) (half_pos hη).le
            _ = η / 2 := mul_one _
        have hR_le : 2 * (C_u * tailFn R ε) ≤ η / 2 := by
          have := mul_lt_mul_of_pos_left hR_small (show 0 < 2 * C_u by positivity)
          have h1 : (2 * C_u) * (η / (4 * C_u)) = η / 2 := by field_simp [hCu_pos.ne']; ring
          linarith
        change |normalTraceW1Infty Ω F (parallelSet U ε) u -
          ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; T ε • μSlice ε]| ≤ η
        calc |normalTraceW1Infty Ω F (parallelSet U ε) u -
              ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; T ε • μSlice ε]|
            ≤ |normalTraceW1Infty Ω F (parallelSet U ε) u - sψ ε * T ε| +
                |sψ ε * T ε - ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; T ε • μSlice ε]| :=
              abs_sub_le _ _ _
          _ ≤ (δ * T ε + C_u * tailFn R ε) + (δ * T ε + C_u * tailFn R ε) :=
              add_le_add hle_lim hpt_ε
          _ ≤ η / 2 + η / 2 := by linarith [hδ_le, hR_le]
          _ = η := add_halves η
      refine ⟨hconc_ε, hasNormalTraceMeasure_iff.mpr
        ⟨hconc_ε.mono (frontier_subset_closure.trans
          ((closure_parallelSet_subset hU hε_pos).trans hUΩ)), fun φ hφ hcφ hsφ ↦ ?_⟩, htrace_u⟩
      rw [← normalTraceW1Infty_eq_normalTraceC1 Ω hF (isOpen_parallelSet hU ε).measurableSet
        hφ hcφ hsφ, htrace_u]
      refine VectorMeasure.integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc_ε)]
        with x hxnot
      exact w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _
        (hUΩ (closure_parallelSet_subset hU hε_pos (frontier_subset_closure (not_not.mp hxnot))))
  exact ⟨N, hN₀_meas.inter measurableSet_Ioi, inter_subset_right,
    measure_mono_null inter_subset_left hN₀_null, hmain, fun εs hεs_lim hεs_mem u ↦
      (tendsto_normalTraceW1Infty_parallelSet Ω F hU u |>.comp hεs_lim).congr
        fun k ↦ (hmain (εs k) (hεs_mem k)).2.2 u⟩

/-- Existential packaging of Theorem 10.4(i)–(ii) (`\label{thm:extend_traceapprox}`). -/
theorem exists_extendedNormalTraceMeasure_parallelSet (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) :
    ∃ (N : Set ℝ) (ν : ℝ → SignM n), MeasurableSet N ∧ N ⊆ Ioi 0 ∧ volume N = 0 ∧
      (∀ ε ∈ Ioi (0 : ℝ) \ N,
        IsConcentratedOn (ν ε) (frontier (parallelSet U ε)) ∧
        HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F (parallelSet U ε) (ν ε) ∧
        ∀ u : TauCeti.W1p volume Ω ⊤,
          normalTraceW1Infty Ω F (parallelSet U ε) u = ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; ν ε]) ∧
      (∀ (εs : ℕ → ℝ), Tendsto εs atTop (𝓝[>] 0) → (∀ k, εs k ∈ Ioi (0 : ℝ) \ N) →
        ∀ u : TauCeti.W1p volume Ω ⊤,
          Tendsto (fun k ↦ ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; ν (εs k)])
            atTop (𝓝 (normalTraceW1Infty Ω F U u))) := by
  obtain ⟨N, hNm, hNs, hN0, h1, h2⟩ := exists_null_extendedParallelTraceMeasure Ω hF hU hUΩ
  exact ⟨N, extendedParallelTraceMeasure Ω F U, hNm, hNs, hN0, h1, h2⟩

/-- Collar coarea identity on arbitrary open $U \subseteq \Omega$: for every $\varepsilon > 0$ and
$u \in W^{1,\infty}(\Omega)$, $\int_{U \setminus \overline{U^\varepsilon}} u\,
\mathrm{d}(\overline{\nabla d_U \cdot \mathbf{F}} \mathbin{\llcorner} U) =
\int_0^\varepsilon \langle \mathbf{F} \cdot \nu, u \rangle_{\partial U^t}\,\mathrm{d}t$. -/
theorem setIntegral_collar_extendedFrontierDistPairing_eq (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {ε : ℝ} (hε : 0 < ε) (u : TauCeti.W1p volume Ω ⊤) :
    ∫ᵛ x in U \ closure (parallelSet U ε), w1pTopRep Ω u x
        ∂[mulRR; extendedFrontierDistPairing Ω F U] =
      ∫ t in Ioo 0 ε, normalTraceW1Infty Ω F (parallelSet U t) u ∂volume := by
  let μ := extendedFrontierDistPairing Ω F U
  rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
  · have htr0 (t : ℝ) (ht : 0 < t) : normalTraceW1Infty Ω F (parallelSet U t) u = 0 := by
      have hp : parallelSet U t = U := by
        ext x; simp [parallelSet_of_pos U ht, hfr_emp, ENNReal.ofReal_lt_top]
      rw [hp]; exact normalTraceW1Infty_eq_zero_of_frontier_eq_empty Ω hF hU hUΩ hfr_emp u
    change ∫ᵛ x in U \ closure (parallelSet U ε), w1pTopRep Ω u x ∂[mulRR; μ] = _
    rw [show μ = 0 from extendedFrontierDistPairing_eq_zero_of_frontier_eq_empty Ω hF hU hUΩ
      hfr_emp, VectorMeasure.restrict_zero, VectorMeasure.integral_zero_vectorMeasure]
    exact (setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t ∈ Ioo 0 ε) ↦ htr0 t ht.1).symm
  · let S₀ : Set (Euc (Fin n)) := {x ∈ U | frontierDist U x < ε}
    let S₁ : Set (Euc (Fin n)) := U \ closure (parallelSet U ε)
    have hS₀_open : IsOpen S₀ := hU.inter (isOpen_Iio.preimage (continuous_frontierDist U))
    have hS₁_open : IsOpen S₁ := hU.sdiff isClosed_closure
    have hS₀_sub : S₀ ⊆ S₁ := fun x ⟨hxU, hlt⟩ ↦
      setOf_infEDist_lt_subset_sdiff_closure_parallelSet U hε ⟨hxU, by
        rw [frontierDist_def, Metric.infDist] at hlt
        exact (ENNReal.lt_ofReal_iff_toReal_lt (Metric.infEDist_ne_top hfr)).mpr hlt⟩
    have hdiff_sub : S₁ \ S₀ ⊆ {x ∈ U | frontierDist U x = ε} := fun x ⟨⟨hxU, hxcl⟩, hnotlt⟩ ↦ by
      have hle : frontierDist U x ≤ ε := not_lt.mp fun hgt ↦ hxcl <| subset_closure <| by
        rw [parallelSet_eq_setOf_frontierDist_gt hε hfr]; exact ⟨hxU, hgt⟩
      exact ⟨hxU, le_antisymm hle (not_lt.mp fun hlt ↦ hnotlt ⟨hxU, hlt⟩)⟩
    have hdiff_zero : ∫ᵛ x in S₁ \ S₀, w1pTopRep Ω u x ∂[mulRR; μ] = 0 := by
      rw [← signedSmul_apply (integrable_w1pTopRep _ Ω u)]
      have hv0 : (signedSmul (w1pTopRep Ω u) μ).variation (S₁ \ S₀) = 0 := by
        refine nonpos_iff_eq_zero.mp
          (((variation_signedSmul_le_smul μ (ae_of_all _ (abs_w1pTopRep_le Ω u))) _).trans_eq ?_)
        rw [smul_apply, smul_eq_mul, measure_mono_null hdiff_sub
          (variation_extendedFrontierDistPairing_levelSet_eq_zero Ω hF hU hUΩ hε), mul_zero]
      exact (VectorMeasure.variation_apply_eq_zero
        (hS₁_open.measurableSet.diff hS₀_open.measurableSet)).mp hv0 _ subset_rfl
        (hS₁_open.measurableSet.diff hS₀_open.measurableSet)
    have hcol_eq : ∫ᵛ x in S₁, w1pTopRep Ω u x ∂[mulRR; μ] =
        ∫ᵛ x in S₀, w1pTopRep Ω u x ∂[mulRR; μ] := by
      have hsp := (signedSmul (w1pTopRep Ω u) μ).of_union disjoint_sdiff_self_right
        hS₀_open.measurableSet (hS₁_open.measurableSet.diff hS₀_open.measurableSet)
      rw [Set.union_sdiff_cancel hS₀_sub, signedSmul_apply (integrable_w1pTopRep _ Ω u),
        signedSmul_apply (integrable_w1pTopRep _ Ω u),
        signedSmul_apply (integrable_w1pTopRep _ Ω u), hdiff_zero, add_zero] at hsp
      exact hsp
    rw [hcol_eq]
    have hφ_int_U : ∫ᵛ x in S₀, w1pTopRep Ω u x ∂[mulRR; μ] =
        ∫ᵛ x in U, S₀.indicator (w1pTopRep Ω u) x ∂[mulRR; μ] := by
      rw [← VectorMeasure.integral_indicator hS₀_open.measurableSet,
        ← VectorMeasure.integral_indicator hU.measurableSet]
      exact VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ S₀ <;> [simp [hx, hx.1]; (by_cases hxU : x ∈ U <;> simp [hx, hxU])])
    rw [hφ_int_U, ← integral_Ioi_extendedParallelTraceMeasure_eq Ω hF hU hUΩ
      ((measurable_w1pTopRep Ω u).indicator hS₀_open.measurableSet)
      ⟨‖TauCeti.W1p.value u‖, fun x _ ↦ by
        by_cases hx : x ∈ S₀
        · simp only [indicator_of_mem hx]; exact abs_w1pTopRep_le Ω u x
        · simp [indicator_of_notMem hx, norm_nonneg _]⟩]
    have hU_ne : U.Nonempty := by rw [nonempty_iff_ne_empty]; rintro rfl; simp at hfr
    have hU_univ : U ≠ Set.univ := by rintro rfl; simp at hfr
    obtain ⟨N, _, _, hN0, hmain, -⟩ := exists_null_extendedParallelTraceMeasure Ω hF hU hUΩ
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0, measure_eq_zero_iff_ae_notMem.mp
      (volume_frontier_parallelSet_ne_levelSet hU hU_ne hU_univ)] with t htnot hfr_eq
    by_cases ht_pos : 0 < t
    · rw [indicator_of_mem (mem_Ioi.mpr ht_pos)]
      obtain ⟨hconc_t, _, htr_t⟩ := hmain t ⟨ht_pos, htnot⟩
      have hlvl_eq : frontier (parallelSet U t) = {x ∈ U | frontierDist U x = t} :=
        by_contra fun hne ↦ hfr_eq ⟨ht_pos, hne⟩
      have hcompl := measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp (hlvl_eq ▸ hconc_t))
      by_cases ht_lt : t < ε
      · rw [indicator_of_mem (⟨ht_pos, ht_lt⟩ : t ∈ Ioo 0 ε), htr_t u]
        exact VectorMeasure.integral_congr_ae (hcompl.mono fun x hx ↦ by
          have hxL := not_not.mp hx
          exact indicator_of_mem (⟨hxL.1, hxL.2.trans_lt ht_lt⟩ : x ∈ S₀) (w1pTopRep Ω u))
      · rw [indicator_of_notMem (fun (hI : t ∈ Ioo 0 ε) ↦ ht_lt hI.2)]
        exact VectorMeasure.integral_eq_zero_of_ae (hcompl.mono fun x hx ↦ by
          have hxL := not_not.mp hx
          exact indicator_of_notMem (fun (hS : x ∈ S₀) ↦ ht_lt (hxL.2 ▸ hS.2)) (w1pTopRep Ω u))
    · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht_pos),
        indicator_of_notMem (fun (hI : t ∈ Ioo 0 ε) ↦ ht_pos hI.1)]

/-- **Theorem 10.4(iii) (`\label{item:extended_averaged_limit}`, `main.tex` lines 4573–4578)**:
for any open $U \subseteq \Omega$, $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$, and
$u \in W^{1,\infty}(\Omega)$, $\varepsilon^{-1} \int_{U \setminus \overline{U^\varepsilon}} u\,
\mathrm{d}(\overline{\nabla d_U \cdot \mathbf{F}} \mathbin{\llcorner} U) \to
\langle \mathbf{F} \cdot \nu, u \rangle_{\partial U}$ as $\varepsilon \to 0^+$. -/
theorem tendsto_averaged_collar_extendedFrontierDistPairing (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) (u : TauCeti.W1p volume Ω ⊤) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ᵛ x in U \ closure (parallelSet U ε), w1pTopRep Ω u x
        ∂[mulRR; extendedFrontierDistPairing Ω F U]) (𝓝[>] 0)
      (𝓝 (normalTraceW1Infty Ω F U u)) := by
  let f : ℝ → ℝ := fun t ↦ normalTraceW1Infty Ω F (parallelSet U t) u
  let L : ℝ := normalTraceW1Infty Ω F U u
  have hf_int : IntegrableOn f (Ioi 0) volume := by
    obtain ⟨N, _, _, hN0, hmain, -⟩ := exists_null_extendedParallelTraceMeasure Ω hF hU hUΩ
    refine (integrableOn_integral_extendedParallelTraceMeasure Ω hF hU hUΩ
      (measurable_w1pTopRep Ω u)
      ⟨‖TauCeti.W1p.value u‖, fun x _ ↦ abs_w1pTopRep_le Ω u x⟩).congr ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr <|
      (measure_eq_zero_iff_ae_notMem.mp hN0).mono fun t htnot htpos ↦
        ((hmain t ⟨htpos, htnot⟩).2.2 u).symm
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_normalTraceW1Infty_parallelSet Ω F hU u) (η / 2) (half_pos hη)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε ⟨hε_pos, hε_lt⟩
  rw [setIntegral_collar_extendedFrontierDistPairing_eq Ω hF hU hUΩ hε_pos u, Real.dist_eq]
  have hconst_int : ε⁻¹ * ∫ _ in Ioo (0 : ℝ) ε, L ∂volume = L := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hε_pos.le, smul_eq_mul, inv_mul_cancel_left₀ hε_pos.ne']
  change |(ε⁻¹ * ∫ t in Ioo 0 ε, f t) - L| < η
  rw [← hconst_int, ← mul_sub, ← integral_sub (hf_int.mono_set fun _ (ht : _ ∈ Ioo 0 ε) ↦ ht.1)
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)),
    abs_mul, abs_of_pos (inv_pos.mpr hε_pos), ← Real.norm_eq_abs]
  have hnorm_le : ‖∫ t in Ioo 0 ε, (f t - L) ∂volume‖ ≤ (η / 2) * ε := by
    have h1 := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioo (0 : ℝ) ε))
        (C := η / 2) <| (ae_restrict_mem measurableSet_Ioo).mono fun t (ht : t ∈ Ioo 0 ε) ↦ by
      have hd := hδ ht.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans hε_lt)
      rw [Real.dist_eq] at hd; exact (Real.norm_eq_abs _).trans_le hd.le
    simpa [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hε_pos.le] using h1
  calc ε⁻¹ * ‖∫ t in Ioo 0 ε, (f t - L) ∂volume‖
      ≤ ε⁻¹ * ((η / 2) * ε) := mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hε_pos.le)
    _ = η / 2 := by field_simp [hε_pos.ne']
    _ < η := half_lt_self hη


end ExtendedTraceApproxMain

end Papers.arxiv_2410_09214
