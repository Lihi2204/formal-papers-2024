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

public import Papers.arxiv_2410_09214.ExtendedTraceSupport
public import Papers.arxiv_2410_09214.TraceParallelSlices
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Papers.arxiv_2410_09214.CubeSkeleton
import TauCeti.MeasureTheory.Covering.Besicovitch
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Extended Boundary-Distance Pairing and Coarea Recovery on General Open Subsets

This module formalizes the extended boundary-distance Anzellotti pairing
$(\overline{\nabla d_U \cdot \mathbf{F}}) \mathbin{\llcorner} U$ and Theorem 10.4(iv) coarea
recovery (`\label{thm:extend_traceapprox}`, `\label{item:extended_recovery}`, `main.tex` lines
4557–4615) on arbitrary (possibly unbounded) open subsets $U \subseteq \Omega$ for Gui-Qiang G.
Chen, Christopher Irving, and Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green
Formula and Cauchy Fluxes* (`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Extended boundary-distance pairing (`main.tex` lines 4558–4615)**:
  `extendedFrontierDistPairing`, `variation_extendedFrontierDistPairing_le`,
  `isConcentratedOn_extendedFrontierDistPairing`,
  `extendedFrontierDistPairing_restrict_eq_of_eqOn`,
  `extendedFrontierDistPairing_eq_of_isBounded`,
  `extendedFrontierDistPairing_eq_zero_of_frontier_eq_empty`,
  `exists_isLevelSetDisintegration_extendedFrontierDistPairing`,
  `extendedParallelTraceMeasure`, `extendedParallelTraceMeasure_eq_smul`.
- **Theorem 10.4(iv) singular-part vanishing and coarea recovery (`main.tex` lines 4580–4615)**:
  `realSingularMeasurePart_extendedFrontierDistPairing_eq_zero`,
  `variation_extendedFrontierDistPairing_levelSet_eq_zero`,
  `integrableOn_integral_extendedParallelTraceMeasure`,
  `integral_Ioi_extendedParallelTraceMeasure_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric
  ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ContDiff Distributions ENNReal
  MeasureTheory NNReal RealInnerProductSpace Topology Papers.arxiv_2410_09214

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Extended boundary-distance pairing on arbitrary open subsets $U \subseteq \Omega$ -/

section ExtendedFrontierDistPairing
variable {n : ℕ}

private noncomputable def truncBallFrontierDist (U : Set (Euc (Fin n))) (k : ℕ)
    (x : Euc (Fin n)) : ℝ :=
  min (frontierDist U 0 + ((k : ℝ) + 2)) (frontierDist U x)

private lemma truncBallFrontierDist_mem_Icc (U : Set (Euc (Fin n))) (k : ℕ) (x : Euc (Fin n)) :
    truncBallFrontierDist U k x ∈ Icc (0 : ℝ) (frontierDist U 0 + ((k : ℝ) + 2)) := by
  have h0 : 0 ≤ frontierDist U 0 := by rw [frontierDist_def]; exact infDist_nonneg
  have hx : 0 ≤ frontierDist U x := by rw [frontierDist_def]; exact infDist_nonneg
  exact ⟨le_min (by positivity) hx, min_le_left _ _⟩

private lemma lipschitzWith_truncBallFrontierDist (U : Set (Euc (Fin n))) (k : ℕ) :
    LipschitzWith 1 (truncBallFrontierDist U k) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have h1 := le_abs_self (frontierDist U x - frontierDist U y)
    have h2 := neg_le_abs (frontierDist U x - frontierDist U y)
    have hd := (lipschitzWith_frontierDist U).dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hd
    dsimp only [truncBallFrontierDist]
    rcases le_total (frontierDist U 0 + ((k : ℝ) + 2)) (frontierDist U x) with hx | hx <;>
      rcases le_total (frontierDist U 0 + ((k : ℝ) + 2)) (frontierDist U y) with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy] <;> rw [abs_le] <;>
      exact ⟨by linarith, by linarith⟩

private lemma isBoundedLipschitzOn_truncBallFrontierDist (S U : Set (Euc (Fin n))) (k : ℕ) :
    IsBoundedLipschitzOn S (truncBallFrontierDist U k) :=
  isBoundedLipschitzOn_iff.mpr ⟨⟨frontierDist U 0 + ((k : ℝ) + 2), fun x _ ↦ by
    rw [abs_of_nonneg (truncBallFrontierDist_mem_Icc U k x).1]
    exact (truncBallFrontierDist_mem_Icc U k x).2⟩,
    ⟨1, (lipschitzWith_truncBallFrontierDist U k).lipschitzOnWith⟩⟩

private lemma truncBallFrontierDist_eq_of_mem_ball {U : Set (Euc (Fin n))} {k : ℕ}
    {x : Euc (Fin n)} (hx : x ∈ Metric.ball (0 : Euc (Fin n)) ((k : ℝ) + 1)) :
    truncBallFrontierDist U k x = frontierDist U x := by
  refine min_eq_right ?_
  have hd := (lipschitzWith_frontierDist U).dist_le_mul x 0
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_zero_right] at hd
  have hlt : ‖x‖ < (k : ℝ) + 1 := mem_ball_zero_iff.mp hx
  linarith [le_abs_self (frontierDist U x - frontierDist U 0)]

private noncomputable def ballPairingPiece (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (U : Set (Euc (Fin n))) (k : ℕ) : SignM n :=
  (anzellottiPairingLip Ω F
    (isBoundedLipschitzOn_truncBallFrontierDist (Ω : Set _) U k)).restrict U

private lemma variation_ballPairingPiece_le (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : MeasurableSet U) (k : ℕ) :
    (ballPairingPiece Ω F U k).variation ≤ F.variation.restrict U := by
  dsimp [ballPairingPiece]
  rw [VectorMeasure.variation_restrict hU]
  have hle := variation_anzellottiPairingLip_le Ω hF
    (isBoundedLipschitzOn_truncBallFrontierDist (Ω : Set _) U k)
    (lipschitzWith_truncBallFrontierDist U k).lipschitzOnWith
  rw [NNReal.coe_one, ENNReal.ofReal_one, one_smul] at hle
  exact Measure.restrict_mono subset_rfl hle

private lemma ballPairingPiece_restrict_ball_eq (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {k m : ℕ} (hkm : k ≤ m) :
    (ballPairingPiece Ω F U k).restrict (Metric.ball 0 ((k : ℝ) + 1)) =
      (ballPairingPiece Ω F U m).restrict (Metric.ball 0 ((k : ℝ) + 1)) := by
  let Bk : Set (Euc (Fin n)) := Metric.ball 0 ((k : ℝ) + 1)
  have hBk_m : MeasurableSet Bk := Metric.isOpen_ball.measurableSet
  have hUBk_open : IsOpen (U ∩ Bk) := hU.inter Metric.isOpen_ball
  dsimp [ballPairingPiece]
  rw [VectorMeasure.restrict_restrict _ hBk_m hU.measurableSet,
    VectorMeasure.restrict_restrict _ hBk_m hU.measurableSet, inter_comm Bk U,
    anzellottiPairingLip_def, anzellottiPairingLip_def]
  refine anzellottiPairing_restrict_eq_of_eqOn Ω hF hUBk_open (inter_subset_left.trans hUΩ)
    fun x ⟨hxU, hxB⟩ ↦ ?_
  have hxBm : x ∈ Metric.ball (0 : Euc (Fin n)) ((m : ℝ) + 1) :=
    Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hkm 1) hxB
  rw [w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ (hUΩ hxU),
    w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ (hUΩ hxU),
    truncBallFrontierDist_eq_of_mem_ball hxB, truncBallFrontierDist_eq_of_mem_ball hxBm]

private noncomputable def ballAnnulus (n : ℕ) : ℕ → Set (Euc (Fin n))
  | 0 => Metric.ball 0 1
  | k + 1 => Metric.ball 0 ((k : ℝ) + 2) \ Metric.ball 0 ((k : ℝ) + 1)

private lemma measurableSet_ballAnnulus (k : ℕ) : MeasurableSet (ballAnnulus n k) := by
  cases k with
  | zero => exact Metric.isOpen_ball.measurableSet
  | succ k => exact Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet

private lemma ballAnnulus_subset_ball (k : ℕ) :
    ballAnnulus n k ⊆ Metric.ball 0 ((k : ℝ) + 1) := by
  cases k with
  | zero => simp [ballAnnulus]
  | succ k =>
    intro x hx; dsimp [ballAnnulus] at hx
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using hx.1

private lemma pairwise_disjoint_ballAnnulus : Pairwise (Disjoint on ballAnnulus n) := by
  have hlt : ∀ {i j : ℕ}, i < j → Disjoint (ballAnnulus n i) (ballAnnulus n j) := by
    intro i j hij
    cases j with
    | zero => omega
    | succ m =>
      rw [disjoint_left]; intro x hxi hxj
      have hxb : x ∈ Metric.ball (0 : Euc (Fin n)) ((i : ℝ) + 1) := ballAnnulus_subset_ball i hxi
      have hsub : Metric.ball (0 : Euc (Fin n)) ((i : ℝ) + 1) ⊆
          Metric.ball 0 ((m : ℝ) + 1) :=
        Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt_succ hij) 1)
      exact hxj.2 (hsub hxb)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

private lemma iUnion_range_ballAnnulus (M : ℕ) :
    (⋃ k ∈ Finset.range (M + 1), ballAnnulus n k) = Metric.ball 0 ((M : ℝ) + 1) := by
  induction M with
  | zero => simp [ballAnnulus]
  | succ M ih =>
    have hsplit : Finset.range (M + 2) = insert (M + 1) (Finset.range (M + 1)) :=
      Finset.range_add_one
    rw [hsplit, Finset.set_biUnion_insert, ih]
    dsimp [ballAnnulus]
    have hsub : Metric.ball (0 : Euc (Fin n)) ((M : ℝ) + 1) ⊆ Metric.ball 0 ((M : ℝ) + 2) :=
      Metric.ball_subset_ball (by linarith)
    have hu : (Metric.ball (0 : Euc (Fin n)) ((M : ℝ) + 2) \
        Metric.ball (0 : Euc (Fin n)) ((M : ℝ) + 1)) ∪
        Metric.ball (0 : Euc (Fin n)) ((M : ℝ) + 1) =
        Metric.ball (0 : Euc (Fin n)) ((M : ℝ) + 2) := by
      rw [union_comm]; exact Set.union_sdiff_cancel hsub
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using hu

private lemma iUnion_ballAnnulus : (⋃ k : ℕ, ballAnnulus n k) = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
  have hmem : x ∈ Metric.ball (0 : Euc (Fin n)) ((M : ℝ) + 1) :=
    mem_ball_zero_iff.mpr (by linarith)
  rw [← iUnion_range_ballAnnulus M] at hmem
  obtain ⟨k, _, hxk⟩ := mem_iUnion₂.mp hmem
  exact mem_iUnion.mpr ⟨k, hxk⟩

/-- **Extended boundary-distance Anzellotti pairing**
$(\overline{\nabla d_U \cdot \mathbf{F}}) \mathbin{\llcorner} U$ defined for **arbitrary**
(possibly unbounded) open subsets $U \subseteq \Omega$ by gluing the locally compatible ball
truncations of $d_U$ (`main.tex` lines 4558–4615). When $U$ is bounded, this agrees identically
with `anzellottiPairingFrontierDist Ω F U`. -/
private lemma ballPairingPiece_m_iUnion (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    {f : ℕ → Set (Euc (Fin n))} (hf : ∀ i, MeasurableSet (f i)) (hdisj : Pairwise (Disjoint on f)) :
    HasSum (fun i ↦ ∑' k : ℕ, ballPairingPiece Ω F U k (f i ∩ ballAnnulus n k))
      (∑' k : ℕ, ballPairingPiece Ω F U k ((⋃ i, f i) ∩ ballAnnulus n k)) := by
  let piece := ballPairingPiece Ω F U
  have hpiece_bound (k : ℕ) (S : Set (Euc (Fin n))) :
      ‖piece k S‖ ≤ (F.variation.restrict U).real S := by
    have htr := ENNReal.toReal_mono (measure_ne_top (F.variation.restrict U) S)
      (((piece k).eNorm_measure_le_variation S).trans
        (variation_ballPairingPiece_le Ω hF hU.measurableSet k S))
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ← Real.norm_eq_abs]
      at htr
  have hsum_ann (B : Set (Euc (Fin n))) (hB : MeasurableSet B) :
      Summable fun k : ℕ ↦ ‖piece k (B ∩ ballAnnulus n k)‖ := by
    have hdB : Pairwise (Disjoint on fun k : ℕ ↦ B ∩ ballAnnulus n k) :=
      pairwise_disjoint_ballAnnulus.mono fun _ _ hd ↦
        hd.mono inter_subset_right inter_subset_right
    have hsum_v : Summable fun k : ℕ ↦ (F.variation.restrict U).real (B ∩ ballAnnulus n k) := by
      simp_rw [Measure.real]
      exact ENNReal.summable_toReal (by
        rw [← measure_iUnion hdB fun k ↦ hB.inter (measurableSet_ballAnnulus k)]
        exact measure_ne_top _ _)
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hpiece_bound k _) hsum_v
  let a : ℕ × ℕ → ℝ := fun p ↦ piece p.2 (f p.1 ∩ ballAnnulus n p.2)
  have hpair_disj : Pairwise (Disjoint on fun p : ℕ × ℕ ↦ f p.1 ∩ ballAnnulus n p.2) := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      have hk : k₁ ≠ k₂ := fun hk ↦ hne (Prod.ext rfl hk)
      exact (pairwise_disjoint_ballAnnulus hk).mono inter_subset_right inter_subset_right
    · exact (hdisj hi).mono inter_subset_left inter_subset_left
  have ha_summ : Summable a := Summable.of_norm <| by
    have hsum_v : Summable fun p : ℕ × ℕ ↦
        (F.variation.restrict U).real (f p.1 ∩ ballAnnulus n p.2) := by
      simp_rw [Measure.real]
      exact ENNReal.summable_toReal (by
        rw [← measure_iUnion hpair_disj fun p ↦ (hf p.1).inter (measurableSet_ballAnnulus p.2)]
        exact measure_ne_top _ _)
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ hpiece_bound p.2 _) hsum_v
  have hcol (k : ℕ) : HasSum (fun i ↦ a (i, k)) (piece k ((⋃ i, f i) ∩ ballAnnulus n k)) := by
    rw [iUnion_inter]
    exact (piece k).m_iUnion (fun i ↦ (hf i).inter (measurableSet_ballAnnulus k))
      (hdisj.mono fun _ _ hd ↦ hd.mono inter_subset_left inter_subset_left)
  have hswap : (∑' i, ∑' k, a (i, k)) = ∑' k, ∑' i, a (i, k) :=
    (Summable.tsum_comm' ha_summ (fun i ↦ (hsum_ann (f i) (hf i)).of_norm)
      (fun k ↦ (hcol k).summable)).symm
  have h2 : (∑' i, ∑' k, a (i, k)) = ∑' k, piece k ((⋃ i, f i) ∩ ballAnnulus n k) :=
    hswap.trans (tsum_congr fun k ↦ (hcol k).tsum_eq)
  rw [← h2]
  refine (Summable.of_norm ?_).hasSum
  have hb (i : ℕ) : ‖∑' k, a (i, k)‖ ≤ (F.variation.restrict U).real (f i) := by
    have hdisj_i : Pairwise (Disjoint on fun k : ℕ ↦ f i ∩ ballAnnulus n k) :=
      pairwise_disjoint_ballAnnulus.mono fun _ _ hd ↦
        hd.mono inter_subset_right inter_subset_right
    have hsv_i : Summable fun k ↦ (F.variation.restrict U).real (f i ∩ ballAnnulus n k) := by
      simp_rw [Measure.real]
      exact ENNReal.summable_toReal (by
        rw [← measure_iUnion hdisj_i (fun k ↦ (hf i).inter (measurableSet_ballAnnulus k))]
        exact measure_ne_top _ _)
    refine (norm_tsum_le_tsum_norm (hsum_ann (f i) (hf i))).trans
      ((Summable.tsum_le_tsum (fun k ↦ hpiece_bound k _) (hsum_ann (f i) (hf i)) hsv_i).trans ?_)
    have hu : (⋃ k, f i ∩ ballAnnulus n k) = f i := by
      rw [← inter_iUnion, iUnion_ballAnnulus, inter_univ]
    have hts := ENNReal.tsum_toReal_eq
      (f := fun k ↦ (F.variation.restrict U) (f i ∩ ballAnnulus n k))
      (fun _ ↦ measure_ne_top _ _)
    rw [← measure_iUnion hdisj_i (fun k ↦ (hf i).inter (measurableSet_ballAnnulus k)), hu] at hts
    exact hts.symm.le
  have hsv : Summable fun i ↦ (F.variation.restrict U).real (f i) := by
    simp_rw [Measure.real]
    exact ENNReal.summable_toReal (by rw [← measure_iUnion hdisj hf]; exact measure_ne_top _ _)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hsv

/-- Signed Radon measure representing the pairing $\langle F \cdot \nabla d_{\partial U}, \cdot
\rangle$ on any open subset $U \subseteq \Omega$ (not necessarily bounded) for an extended
divergence-measure field $F \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$, glued across concentric ball
annuli `ballAnnulus n k` for Lemma 9.2 (`\label{prop:global-paired}`). -/
noncomputable def extendedFrontierDistPairing (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (U : Set (Euc (Fin n))) : SignM n := by
  classical
  exact if h : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F ∧ IsOpen U ∧
      U ⊆ (Ω : Set (Euc (Fin n))) then
    { measureOf' := fun B ↦
        if MeasurableSet B then ∑' k : ℕ, ballPairingPiece Ω F U k (B ∩ ballAnnulus n k) else 0
      empty' := by simp
      not_measurable' := fun B hB ↦ by simp [hB]
      m_iUnion' := fun f hf hdisj ↦ by
        simp only [hf, MeasurableSet.iUnion hf, ↓reduceIte]
        exact ballPairingPiece_m_iUnion Ω h.1 h.2.1 hf hdisj }
  else 0

private lemma extendedFrontierDistPairing_apply_of_mem (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {B : Set (Euc (Fin n))} (hB : MeasurableSet B) :
    extendedFrontierDistPairing Ω F U B =
      ∑' k : ℕ, ballPairingPiece Ω F U k (B ∩ ballAnnulus n k) := by
  classical
  have hcond : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F ∧ IsOpen U ∧
      U ⊆ (Ω : Set (Euc (Fin n))) := ⟨hF, hU, hUΩ⟩
  unfold extendedFrontierDistPairing
  rw [dite_eq_left hcond]
  change (if MeasurableSet B then ∑' k : ℕ, ballPairingPiece Ω F U k (B ∩ ballAnnulus n k)
    else 0) = _
  rw [ite_eq_left hB]

private lemma extendedFrontierDistPairing_restrict_ball_eq (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) (M : ℕ) :
    (extendedFrontierDistPairing Ω F U).restrict (Metric.ball 0 ((M : ℝ) + 1)) =
      (ballPairingPiece Ω F U M).restrict (Metric.ball 0 ((M : ℝ) + 1)) := by
  let BM : Set (Euc (Fin n)) := Metric.ball 0 ((M : ℝ) + 1)
  have hBM : MeasurableSet BM := Metric.isOpen_ball.measurableSet
  ext B hB
  rw [VectorMeasure.restrict_apply _ hBM hB, VectorMeasure.restrict_apply _ hBM hB,
    extendedFrontierDistPairing_apply_of_mem Ω hF hU hUΩ (hB.inter hBM),
    tsum_eq_sum (s := Finset.range (M + 1))]
  · have hunion : B ∩ BM = ⋃ k ∈ Finset.range (M + 1), (B ∩ ballAnnulus n k) := by
      dsimp only [BM]; rw [← iUnion_range_ballAnnulus M, inter_iUnion₂]
    have hdisj : ((Finset.range (M + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun k ↦ B ∩ ballAnnulus n k) :=
      fun _ _ _ _ hne ↦ (pairwise_disjoint_ballAnnulus hne).mono inter_subset_right
        inter_subset_right
    conv_rhs =>
      rw [hunion, (ballPairingPiece Ω F U M).of_biUnion_finset hdisj
        (fun k _ ↦ hB.inter (measurableSet_ballAnnulus k))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub_k : ballAnnulus n k ⊆ BM := (ballAnnulus_subset_ball k).trans
      (Metric.ball_subset_ball (by linarith [Nat.cast_le (α := ℝ).mpr hkM]))
    have hinter_eq : B ∩ BM ∩ ballAnnulus n k = B ∩ ballAnnulus n k := by
      rw [inter_assoc, inter_eq_right.mpr hsub_k]
    have hres := congrArg (fun σ : SignM n ↦ σ (B ∩ ballAnnulus n k))
      (ballPairingPiece_restrict_ball_eq Ω hF hU hUΩ hkM)
    rw [VectorMeasure.restrict_apply _ Metric.isOpen_ball.measurableSet
        (hB.inter (measurableSet_ballAnnulus k)),
      VectorMeasure.restrict_apply _ Metric.isOpen_ball.measurableSet
        (hB.inter (measurableSet_ballAnnulus k)),
      inter_assoc, inter_eq_left.mpr (ballAnnulus_subset_ball k)] at hres
    rw [hinter_eq, hres]
  · intro k hk
    have hgt : M < k := not_le.mp fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    cases k with
    | zero => omega
    | succ m =>
      have hMm : M ≤ m := Nat.le_of_lt_succ hgt
      have hemp : B ∩ BM ∩ ballAnnulus n (m + 1) = ∅ := by
        ext x; simp only [mem_inter_iff, ballAnnulus, Set.mem_sdiff, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hxBM⟩, _, hnot⟩
        exact hnot (Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hMm 1) hxBM)
      rw [hemp, VectorMeasure.empty]

/-- Total-variation bound $|\overline{\nabla d_U \cdot \mathbf{F}} \mathbin{\llcorner} U| \le
|\mathbf{F}| \mathbin{\llcorner} U$ for arbitrary Borel/open $U \subseteq \Omega$. -/
private lemma tendsto_signedMeasure_antitone_iInter_empty_ext (σ : SignM n)
    {E : ℕ → Set (Euc (Fin n))} (hEm : ∀ k, MeasurableSet (E k)) (hEa : Antitone E)
    (hEi : (⋂ k, E k) = ∅) : Tendsto (fun k ↦ σ (E k)) atTop (𝓝 0) := by
  have hv : Tendsto (fun k ↦ (σ.variation (E k)).toReal) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun k ↦ (hEm k).nullMeasurableSet) hEa
      ⟨0, measure_ne_top σ.variation (E 0)⟩
    rw [hEi, measure_empty] at ht
    exact ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hv
  rw [sub_zero, Real.norm_eq_abs]
  have htr := ENNReal.toReal_mono (measure_ne_top σ.variation (E k))
    (σ.eNorm_measure_le_variation (E k))
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at htr

theorem variation_extendedFrontierDistPairing_le (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) :
    (extendedFrontierDistPairing Ω F U).variation ≤ F.variation.restrict U := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun B hB ↦ ?_
  have htend_val : Tendsto
      (fun M : ℕ ↦ ‖extendedFrontierDistPairing Ω F U (B ∩ Metric.ball 0 ((M : ℝ) + 1))‖ₑ)
      atTop (𝓝 ‖extendedFrontierDistPairing Ω F U B‖ₑ) := by
    let σ := extendedFrontierDistPairing Ω F U
    have hrem : Tendsto (fun M : ℕ ↦ σ (B \ Metric.ball 0 ((M : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_signedMeasure_antitone_iInter_empty_ext σ
        (fun _ ↦ hB.diff Metric.isOpen_ball.measurableSet)
        (fun i j hij ↦ sdiff_subset_sdiff subset_rfl
          (Metric.ball_subset_ball (by linarith [Nat.cast_le (α := ℝ).mpr hij])))
        (eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
          exact (mem_iInter.mp hx M).2 (mem_ball_zero_iff.mpr (by linarith)))
    have hadd (M : ℕ) : σ (B ∩ Metric.ball 0 ((M : ℝ) + 1)) =
        σ B - σ (B \ Metric.ball 0 ((M : ℝ) + 1)) := by
      let BM : Set (Euc (Fin n)) := Metric.ball 0 ((M : ℝ) + 1)
      have hBM : MeasurableSet BM := Metric.isOpen_ball.measurableSet
      have hu := σ.of_union (disjoint_sdiff_self_right.mono_left (inter_subset_right : B ∩ BM ⊆ BM))
        (hB.inter hBM) (hB.diff hBM)
      rw [Set.inter_union_sdiff] at hu; linarith
    have hsub0 : σ B - 0 = σ B := sub_zero _
    exact (continuous_eNorm.tendsto _).comp
      ((hsub0 ▸ ((tendsto_const_nhds (x := σ B)).sub hrem)).congr fun M ↦ (hadd M).symm)
  refine le_of_tendsto htend_val (Eventually.of_forall fun M ↦ ?_)
  have hres := congrArg (fun τ : SignM n ↦ τ B)
    (extendedFrontierDistPairing_restrict_ball_eq Ω hF hU hUΩ M)
  rw [VectorMeasure.restrict_apply _ Metric.isOpen_ball.measurableSet hB,
    VectorMeasure.restrict_apply _ Metric.isOpen_ball.measurableSet hB] at hres
  rw [hres]
  exact (((ballPairingPiece Ω F U M).eNorm_measure_le_variation _).trans
    (variation_ballPairingPiece_le Ω hF hU.measurableSet M _)).trans
    (measure_mono inter_subset_left)

/-- `extendedFrontierDistPairing Ω F U` is concentrated on `U`. -/
theorem isConcentratedOn_extendedFrontierDistPairing (Ω : Opens (Euc (Fin n))) (F : VecM n)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) :
    IsConcentratedOn (extendedFrontierDistPairing Ω F U) U := by
  by_cases h : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F ∧ U ⊆ (Ω : Set (Euc (Fin n)))
  · rw [isConcentratedOn_iff]
    refine nonpos_iff_eq_zero.mp
      ((variation_extendedFrontierDistPairing_le Ω h.1 hU h.2 Uᶜ).trans_eq ?_)
    rw [Measure.restrict_apply hU.measurableSet.compl, compl_inter_self, measure_empty]
  · unfold extendedFrontierDistPairing
    have hnot : ¬ (IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F ∧ IsOpen U ∧
        U ⊆ (Ω : Set (Euc (Fin n)))) := fun hc ↦ h ⟨hc.1, hc.2.2⟩
    rw [dite_eq_right hnot]
    exact isConcentratedOn_zero U

/-- Locality of `extendedFrontierDistPairing`: on any open subset $V \subseteq U \subseteq \Omega$
where $u \in W^{1,\infty}(\Omega)$ agrees with $d_U - c$, `(anzellottiPairing Ω F u).restrict V`
coincides with `(extendedFrontierDistPairing Ω F U).restrict V`. -/
theorem extendedFrontierDistPairing_restrict_eq_of_eqOn (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U V : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) (hV : IsOpen V) (hVU : V ⊆ U)
    {u : TauCeti.W1p volume Ω ⊤} {c : ℝ}
    (heq : EqOn (w1pTopRep Ω u) (fun x ↦ frontierDist U x - c) V) :
    (anzellottiPairing Ω F u).restrict V = (extendedFrontierDistPairing Ω F U).restrict V := by
  have hball_eq (M : ℕ) :
      ((anzellottiPairing Ω F u).restrict V).restrict (Metric.ball 0 ((M : ℝ) + 1)) =
        ((extendedFrontierDistPairing Ω F U).restrict V).restrict
          (Metric.ball 0 ((M : ℝ) + 1)) := by
    let BM : Set (Euc (Fin n)) := Metric.ball 0 ((M : ℝ) + 1)
    have hBM : MeasurableSet BM := Metric.isOpen_ball.measurableSet
    rw [VectorMeasure.restrict_restrict _ hBM hV.measurableSet, inter_comm BM V]
    conv_rhs =>
      rw [VectorMeasure.restrict_restrict _ hBM hV.measurableSet, inter_comm BM V,
        ← VectorMeasure.restrict_restrict _ hV.measurableSet hBM]
      dsimp only [BM]
      rw [extendedFrontierDistPairing_restrict_ball_eq Ω hF hU hUΩ M]
      dsimp [ballPairingPiece]
      rw [VectorMeasure.restrict_restrict _ hV.measurableSet hBM,
        VectorMeasure.restrict_restrict _ (hV.measurableSet.inter hBM) hU.measurableSet,
        inter_assoc, inter_comm BM U, ← inter_assoc, inter_eq_left.mpr hVU,
        anzellottiPairingLip_def]
    have h_const0 : (anzellottiPairing Ω F (w1pTopConst Ω c)).restrict (V ∩ BM) = 0 := by
      rw [anzellottiPairing_w1pTopConst Ω hF c, VectorMeasure.restrict_zero]
    have h_add := anzellottiPairing_restrict_eq_of_eqOn Ω hF (V := V ∩ BM)
      (hV.inter Metric.isOpen_ball)
      (inter_subset_left.trans (hVU.trans hUΩ))
      (u₁ := u + w1pTopConst Ω c)
      (u₂ := w1pTopOfBoundedLipschitz Ω
        (isBoundedLipschitzOn_truncBallFrontierDist (Ω : Set _) U M))
      fun x ⟨hxV, hxBM⟩ ↦ by
        have hxΩ := hUΩ (hVU hxV)
        rw [w1pTopRep_add, Pi.add_apply, heq hxV, w1pTopRep_w1pTopConst, indicator_of_mem hxΩ,
          sub_add_cancel, w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ hxΩ,
          truncBallFrontierDist_eq_of_mem_ball hxBM]
    rw [anzellottiPairing_add_right Ω hF, VectorMeasure.restrict_add, h_const0, add_zero] at h_add
    exact h_add
  ext B hB
  have hlim (σ : SignM n) :
      Tendsto (fun M : ℕ ↦ (σ.restrict (Metric.ball 0 ((M : ℝ) + 1))) B) atTop (𝓝 (σ B)) := by
    have hrem : Tendsto (fun M : ℕ ↦ σ (B \ Metric.ball 0 ((M : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_signedMeasure_antitone_iInter_empty_ext σ
        (E := fun M ↦ B \ Metric.ball (0 : Euc (Fin n)) ((M : ℝ) + 1))
        (fun _ ↦ hB.diff Metric.isOpen_ball.measurableSet)
        (fun i j hij ↦ sdiff_subset_sdiff subset_rfl
          (Metric.ball_subset_ball (by linarith [Nat.cast_le (α := ℝ).mpr hij])))
        (eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
          exact (mem_iInter.mp hx M).2 (mem_ball_zero_iff.mpr (by linarith)))
    have hsub0 : σ B - 0 = σ B := sub_zero _
    refine (hsub0 ▸ ((tendsto_const_nhds (x := σ B)).sub hrem)).congr'
      (Eventually.of_forall fun M ↦ ?_)
    dsimp only
    let BM : Set (Euc (Fin n)) := Metric.ball 0 ((M : ℝ) + 1)
    have hBM : MeasurableSet BM := Metric.isOpen_ball.measurableSet
    rw [VectorMeasure.restrict_apply _ hBM hB]
    have hu := σ.of_union (disjoint_sdiff_self_right.mono_left (inter_subset_right : B ∩ BM ⊆ BM))
      (hB.inter hBM) (hB.diff hBM)
    rw [Set.inter_union_sdiff] at hu; linarith
  have hl := hlim ((anzellottiPairing Ω F u).restrict V)
  have hr := hlim ((extendedFrontierDistPairing Ω F U).restrict V)
  exact tendsto_nhds_unique hl (hr.congr fun M ↦ congrArg (· B) (hball_eq M).symm)

/-- When `U` is bounded, `extendedFrontierDistPairing Ω F U` coincides with Sections 3–5's
`anzellottiPairingFrontierDist Ω F U`. -/
theorem extendedFrontierDistPairing_eq_of_isBounded (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) :
    extendedFrontierDistPairing Ω F U = anzellottiPairingFrontierDist Ω F U := by
  let u := w1pTopOfBoundedLipschitz Ω (isBoundedLipschitzOn_truncFrontierDist Ω U)
  have h1 := anzellottiPairingFrontierDist_eq_restrict_of_eqOn Ω hF hU hbdd hUΩ (u := u)
    fun x hxU ↦ (w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ (hUΩ hxU)).trans
      (truncFrontierDist_eq_of_mem_closure hbdd (subset_closure hxU))
  have h2 := extendedFrontierDistPairing_restrict_eq_of_eqOn Ω hF hU hUΩ hU subset_rfl
    (u := u) (c := 0) fun x hxU ↦ by
      dsimp only; rw [sub_zero, w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ (hUΩ hxU),
        truncFrontierDist_eq_of_mem_closure hbdd (subset_closure hxU)]
  have hself : (extendedFrontierDistPairing Ω F U).restrict U =
      extendedFrontierDistPairing Ω F U := by
    ext B hB
    rw [VectorMeasure.restrict_apply _ hU.measurableSet hB]
    have h0 : extendedFrontierDistPairing Ω F U (B \ U) = 0 :=
      (VectorMeasure.variation_apply_eq_zero hU.measurableSet.compl).mp
        (isConcentratedOn_iff.mp (isConcentratedOn_extendedFrontierDistPairing Ω F hU))
        (B \ U) (fun _ hx ↦ hx.2) (hB.diff hU.measurableSet)
    have hu := (extendedFrontierDistPairing Ω F U).of_union
      (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hB.inter hU.measurableSet) (hB.diff hU.measurableSet)
    rw [Set.inter_union_sdiff, h0, add_zero] at hu
    exact hu.symm
  rw [h1, h2, hself]

theorem extendedFrontierDistPairing_eq_zero_of_frontier_eq_empty (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) (hfr : frontier U = ∅) :
    extendedFrontierDistPairing Ω F U = 0 := by
  have hres := extendedFrontierDistPairing_restrict_eq_of_eqOn Ω hF hU hUΩ hU subset_rfl
    (u := w1pTopConst Ω 0) (c := 0) fun x hxU ↦ by
      dsimp only
      rw [sub_zero, w1pTopRep_w1pTopConst, indicator_of_mem (hUΩ hxU), frontierDist_def, hfr]; simp
  rw [anzellottiPairing_w1pTopConst Ω hF 0, VectorMeasure.restrict_zero] at hres
  ext B hB
  have h0_compl : extendedFrontierDistPairing Ω F U (B \ U) = 0 :=
    (VectorMeasure.variation_apply_eq_zero hU.measurableSet.compl).mp
      (isConcentratedOn_iff.mp (isConcentratedOn_extendedFrontierDistPairing Ω F hU))
      (B \ U) (fun _ hx ↦ hx.2) (hB.diff hU.measurableSet)
  have h0_in : extendedFrontierDistPairing Ω F U (B ∩ U) = 0 := by
    have he := congrArg (· B) hres.symm
    rwa [VectorMeasure.restrict_apply _ hU.measurableSet hB, zero_apply] at he
  have hu := (extendedFrontierDistPairing Ω F U).of_union
    (disjoint_sdiff_self_right.mono_left inter_subset_right)
    (hB.inter hU.measurableSet) (hB.diff hU.measurableSet)
  rw [Set.inter_union_sdiff, h0_in, h0_compl, add_zero] at hu
  simp [hu.symm]

/-- Level-set disintegration of `extendedFrontierDistPairing Ω F U` for arbitrary open
$U \subseteq \Omega$. -/
theorem exists_isLevelSetDisintegration_extendedFrontierDistPairing
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) :
    ∃ (τ : Measure ℝ) (μSlice : ℝ → SignM n),
      IsLevelSetDisintegration U (extendedFrontierDistPairing Ω F U) τ μSlice := by
  rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
  · rw [extendedFrontierDistPairing_eq_zero_of_frontier_eq_empty Ω hF hU hUΩ hfr_emp]
    exact ⟨0, fun _ ↦ 0, isLevelSetDisintegration_iff.mpr ⟨isMeasureConcentratedOn_zero _,
      inferInstance, fun _ _ ↦ measurable_const, fun _ _ ↦ measurable_const,
      fun _ _ _ ↦ measurable_const, fun _ _ ↦ isConcentratedOn_zero _, by simp,
      fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
  · have hU_ne : U.Nonempty := by rw [nonempty_iff_ne_empty]; rintro rfl; simp at hfr
    have hU_univ : U ≠ Set.univ := by rintro rfl; simp at hfr
    exact exists_isLevelSetDisintegration hU hU_ne hU_univ _
      (isConcentratedOn_extendedFrontierDistPairing Ω F hU)

/-- Canonical parallel-set normal-trace measure family $(\mathbf{F} \cdot \nu)_{\partial U^t}$
from Theorem 10.4 (`\label{thm:extend_traceapprox}`, `main.tex` line 4564) for arbitrary open
$U \subseteq \Omega$. -/
noncomputable def extendedParallelTraceMeasure (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (U : Set (Euc (Fin n))) (t : ℝ) : SignM n := by
  classical
  exact if h : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F ∧ IsOpen U ∧
      U ⊆ (Ω : Set (Euc (Fin n))) then
    if 0 < t then
      let dis := exists_isLevelSetDisintegration_extendedFrontierDistPairing Ω h.1 h.2.1 h.2.2
      (dis.choose.rnDeriv volume t).toReal • dis.choose_spec.choose t
    else 0
  else 0

theorem extendedParallelTraceMeasure_eq_smul (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {t : ℝ} (ht : 0 < t) :
    let dis := exists_isLevelSetDisintegration_extendedFrontierDistPairing Ω hF hU hUΩ
    extendedParallelTraceMeasure Ω F U t =
      (dis.choose.rnDeriv volume t).toReal • dis.choose_spec.choose t := by
  have hcond : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F ∧ IsOpen U ∧
      U ⊆ (Ω : Set (Euc (Fin n))) := ⟨hF, hU, hUΩ⟩
  unfold extendedParallelTraceMeasure; rw [dite_eq_left hcond, ite_eq_left ht]

end ExtendedFrontierDistPairing

/-! ### 2. Theorem 10.4 (`\label{thm:extend_traceapprox}`): Extended parallel-set trace
approximation and coarea recovery -/

section ExtendedTraceApprox
variable {n : ℕ}

private lemma polarDecomposition_ae_ext (ν : SignM n) :
    ∃ D₁ : Euc (Fin n) → ℝ, Measurable D₁ ∧ (∀ x, |D₁ x| = 1) ∧
      D₁ =ᵐ[ν.variation] ν.rnDeriv ν.variation ∧ ν.variation.withDensityᵥ D₁ = ν := by
  let m := ν.variation; let g_rn := ν.rnDeriv m
  have hg_meas : Measurable g_rn := SignedMeasure.measurable_rnDeriv ν m
  let A₁ : Set (Euc (Fin n)) := {x | |g_rn x| = 1}
  have hA₁ : MeasurableSet A₁ :=
    (continuous_abs.measurable.comp hg_meas) (measurableSet_singleton 1)
  classical
  let D₁ : Euc (Fin n) → ℝ := A₁.piecewise g_rn (fun _ ↦ 1)
  have hD₁_ae : D₁ =ᵐ[m] g_rn :=
    ((VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one ν).mono fun x hx ↦ by
      rwa [VectorMeasure.scalarRNDeriv_real, Real.norm_eq_abs] at hx).mono
      fun x (hx : x ∈ A₁) ↦ by simp [D₁, hx]
  refine ⟨D₁, hg_meas.piecewise hA₁ measurable_const, fun x ↦ ?_, hD₁_ae, ?_⟩
  · by_cases hx : x ∈ A₁
    · simp only [D₁, piecewise_eq_of_mem _ _ _ hx]; exact hx
    · simp [D₁, hx]
  · rw [WithDensityᵥEq.congr_ae hD₁_ae]
    exact SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation ν m Measure.AbsolutelyContinuous.rfl

private lemma integrable_gradient_vectorMeasure (F : VecM n) {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) : F.Integrable (gradient φ) :=
  ((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
    (hφ.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
    (hcφ.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx ↦ by_contra fun hx' ↦
        hx (by simp [fderiv_of_notMem_tsupport ℝ hx'])) (isClosed_tsupport φ)))

private lemma weak_deriv_extendedFrontierDistPairing (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) (hfr : (frontier U).Nonempty)
    {g : Euc (Fin n) → ℝ} (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ Ioi 0) :
    -∫ᵛ x in U, deriv ψ (frontierDist U x) * g x ∂[mulRR; extendedFrontierDistPairing Ω F U] =
      ∫ᵛ x in U, ψ (frontierDist U x) * g x ∂[mulRR; divMeasure (Ω : Set (Euc (Fin n))) F] +
        ∫ᵛ x in U, ψ (frontierDist U x) ∂[mulRR; F.withDensity (gradient g) (innerSL ℝ)] := by
  obtain ⟨δ, hδ, hδ_sub⟩ := hcψ.isCompact.exists_cthickening_subset_open isOpen_Ioi hsψ
  have hψ_zero {t : ℝ} (ht_le : t ≤ δ) : ψ t = 0 := by
    by_contra hne
    exact (lt_irrefl (0 : ℝ)) (hδ_sub (mem_cthickening_of_dist_le 0 t δ _ (subset_tsupport ψ hne)
      (by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (hsψ (subset_tsupport ψ hne))]
        exact ht_le)))
  obtain ⟨R₀, hR₀⟩ := hcg.isCompact.isBounded.subset_closedBall (0 : Euc (Fin n))
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (max R₀ 0)
  have hts_ball : tsupport g ⊆ Metric.ball (0 : Euc (Fin n)) ((K : ℝ) + 1 / 2) := fun x hx ↦ by
    rw [mem_ball_zero_iff]
    calc ‖x‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hx)
      _ ≤ max R₀ 0 := le_max_left _ _
      _ < K := hK_gt
      _ < (K : ℝ) + 1 / 2 := by linarith
  have hball_sub : Metric.closedBall (0 : Euc (Fin n)) ((K : ℝ) + 1 / 2) ⊆
      Metric.ball 0 ((K : ℝ) + 1) :=
    Metric.closedBall_subset_ball (by linarith)
  let BK : Set (Euc (Fin n)) := Metric.ball 0 ((K : ℝ) + 1)
  let d_t := truncBallFrontierDist U K
  have hd_univ := isBoundedLipschitzOn_truncBallFrontierDist univ U K
  have hd_Ω := isBoundedLipschitzOn_truncBallFrontierDist (Ω : Set _) U K
  have hg_Ω := isBoundedLipschitzOn_of_contDiff_hasCompactSupport (Ω : Set _) hg hcg
  let h₀ : Euc (Fin n) → ℝ := fun x ↦ ψ (d_t x) * g x
  have hh₀_univ : IsBoundedLipschitzOn univ h₀ :=
    (hd_univ.comp_contDiff hψ).mul (isBoundedLipschitzOn_of_contDiff_hasCompactSupport univ hg hcg)
  have hh₀_Ω : IsBoundedLipschitzOn (Ω : Set _) h₀ := (hd_Ω.comp_contDiff hψ).mul hg_Ω
  have hh₀_vanish {x : Euc (Fin n)} (hxU : x ∈ U) (hxnot : x ∉ parallelSet U (δ / 2)) :
      h₀ x = 0 := by
    by_cases hxts : x ∈ tsupport g
    · have hxBK : x ∈ BK := hball_sub (Metric.ball_subset_closedBall (hts_ball hxts))
      have hle : frontierDist U x ≤ δ / 2 := not_lt.mp fun hgt ↦ hxnot
        (by rw [parallelSet_eq_setOf_frontierDist_gt (half_pos hδ) hfr]; exact ⟨hxU, hgt⟩)
      dsimp only [h₀, d_t]
      rw [truncBallFrontierDist_eq_of_mem_ball hxBK, hψ_zero (hle.trans (by linarith)), zero_mul]
    · simp [h₀, image_eq_zero_of_notMem_tsupport hxts]
  let φ_t : Euc (Fin n) → ℝ := U.indicator h₀
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hh₀_univ.exists_nonneg_bound
  obtain ⟨K₀, hK₀⟩ := hh₀_univ.exists_lipschitzOnWith
  have hφ_t_bl : IsBoundedLipschitzOn (Ω : Set _) φ_t := by
    refine isBoundedLipschitzOn_iff.mpr ⟨⟨M₀, fun x _ ↦ by
      by_cases hx : x ∈ U
      · simp only [φ_t, indicator_of_mem hx]; exact hM₀ x (mem_univ x)
      · simp [φ_t, hx, hM₀_nn]⟩, ⟨K₀ + Real.toNNReal (M₀ * (2 / δ)),
        LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩⟩
    have hK_add (z w : Euc (Fin n)) (hz : z ∈ U) (hw : w ∉ U) :
        |h₀ z| ≤ ((K₀ + Real.toNNReal (M₀ * (2 / δ)) : ℝ≥0) : ℝ) * dist z w := by
      by_cases hzp : z ∈ parallelSet U (δ / 2)
      · rw [parallelSet_eq_setOf_frontierDist_gt (half_pos hδ) hfr] at hzp
        have h1 : 1 ≤ (2 / δ) * dist z w := by
          rw [div_mul_eq_mul_div, one_le_div hδ]
          linarith [hzp.2.le.trans (frontierDist_le_dist_of_notMem hU hz hw)]
        calc |h₀ z| ≤ M₀ * ((2 / δ) * dist z w) :=
              (hM₀ z (mem_univ z)).trans (by simpa using mul_le_mul_of_nonneg_left h1 hM₀_nn)
          _ ≤ ((K₀ + Real.toNNReal (M₀ * (2 / δ)) : ℝ≥0) : ℝ) * dist z w := by
            have hle_c : M₀ * (2 / δ) ≤ ((K₀ + Real.toNNReal (M₀ * (2 / δ)) : ℝ≥0) : ℝ) := by
              rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]; linarith [K₀.coe_nonneg]
            calc M₀ * ((2 / δ) * dist z w) = (M₀ * (2 / δ)) * dist z w := by ring
              _ ≤ ((K₀ + Real.toNNReal (M₀ * (2 / δ)) : ℝ≥0) : ℝ) * dist z w :=
                mul_le_mul_of_nonneg_right hle_c dist_nonneg
      · rw [hh₀_vanish hz hzp, abs_zero]; positivity
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · simp only [φ_t, indicator_of_mem hxU, indicator_of_mem hyU]
      refine (hK₀.dist_le_mul x (mem_univ x) y (mem_univ y)).trans (mul_le_mul_of_nonneg_right
        (by rw [NNReal.coe_add]; linarith [(Real.toNNReal (M₀ * (2 / δ))).coe_nonneg]) dist_nonneg)
    · simp only [φ_t, indicator_of_mem hxU, indicator_of_notMem hyU, Real.dist_eq, sub_zero]
      exact hK_add x y hxU hyU
    · simp only [φ_t, indicator_of_notMem hxU, indicator_of_mem hyU, Real.dist_eq, zero_sub,
        abs_neg]
      exact (hK_add y x hyU hxU).trans_eq (by rw [dist_comm])
    · simp only [φ_t, indicator_of_notMem hxU, indicator_of_notMem hyU, dist_self]; positivity
  let w := w1pTopOfBoundedLipschitz Ω hφ_t_bl
  have hw_eq : w1pTopRep Ω w = φ_t := funext fun x ↦
    (em (x ∈ (Ω : Set _))).elim (w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hφ_t_bl) fun hxΩ ↦
      (w1pTopRep_of_notMem Ω w hxΩ).trans
        (indicator_of_notMem (fun hxU ↦ hxΩ (hUΩ hxU)) h₀).symm
  have htr0 : normalTraceW1Infty Ω F U w = 0 :=
    normalTraceW1Infty_eq_zero_of_eqOn_zero_sdiff_parallelSet Ω hF hU hUΩ (half_pos hδ)
      fun x ⟨hxU, hxnp⟩ ↦ by
        rw [hw_eq, show φ_t x = U.indicator h₀ x from rfl, indicator_of_mem hxU]
        exact hh₀_vanish hxU hxnp
  rw [normalTraceW1Infty_eq_neg_integral_sub] at htr0
  have hdiv_term : ∫ᵛ x in U, w1pTopRep Ω w x ∂[mulRR; divMeasure (Ω : Set _) F] =
      ∫ᵛ x in U, ψ (frontierDist U x) * g x ∂[mulRR; divMeasure (Ω : Set _) F] := by
    rw [hw_eq]
    refine VectorMeasure.setIntegral_congr_fun fun x hxU ↦ ?_
    simp only [φ_t, indicator_of_mem hxU, h₀, d_t]
    by_cases hxts : x ∈ tsupport g
    · rw [truncBallFrontierDist_eq_of_mem_ball
        (hball_sub (Metric.ball_subset_closedBall (hts_ball hxts)))]
    · simp [image_eq_zero_of_notMem_tsupport hxts]
  have hanz_val : (anzellottiPairing Ω F w) U = (anzellottiPairingLip Ω F hh₀_Ω) U := by
    have hres := anzellottiPairing_restrict_eq_of_eqOn Ω hF hU hUΩ
      (u₁ := w) (u₂ := w1pTopOfBoundedLipschitz Ω hh₀_Ω) fun x hxU ↦ by
        rw [hw_eq, w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hh₀_Ω (hUΩ hxU)]
        exact indicator_of_mem hxU h₀
    simpa [anzellottiPairingLip_def, VectorMeasure.restrict_apply _ hU.measurableSet
      MeasurableSet.univ] using congrArg (fun σ : SignM n ↦ σ univ) hres
  have hg_anz : anzellottiPairingLip Ω F hg_Ω = F.withDensity (gradient g) (innerSL ℝ) := by
    rw [anzellottiPairingLip_def]
    exact anzellottiPairing_eq_withDensity_of_contDiff Ω hF hg
      (value_w1pTopOfBoundedLipschitz_ae Ω hg_Ω)
  obtain ⟨Bψ, _, hBψ⟩ := (hd_Ω.comp_contDiff hψ).exists_nonneg_bound
  have hint_ψ : (F.withDensity (gradient g) (innerSL ℝ)).Integrable
      ((Ω : Set _).indicator (ψ ∘ d_t)) :=
    integrable_of_bdd_indicator_open Ω.isOpen
      (hψ.continuous.comp (lipschitzWith_truncBallFrontierDist U K).continuous).continuousOn Bψ hBψ
  obtain ⟨Bd, hBd⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := frontierDist U 0 + ((K : ℝ) + 2))).image
      (hψ.continuous_deriv le_rfl).norm).bddAbove
  have hdψ_bdd (x : Euc (Fin n)) : |(Ω : Set _).indicator (deriv ψ ∘ d_t) x| ≤ max Bd 0 := by
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      exact ((Real.norm_eq_abs _).symm.trans_le
        (hBd ⟨d_t x, truncBallFrontierDist_mem_Icc U K x, rfl⟩)).trans (le_max_left _ _)
    · simp [hx]
  have hdψ_meas : Measurable ((Ω : Set _).indicator (deriv ψ ∘ d_t)) :=
    measurable_indicator_of_continuousOn_open Ω.isOpen
      ((hψ.continuous_deriv le_rfl).comp
        (lipschitzWith_truncBallFrontierDist U K).continuous).continuousOn
  have hint_dψ :
      (anzellottiPairingLip Ω F hd_Ω).Integrable ((Ω : Set _).indicator (deriv ψ ∘ d_t)) :=
    Integrable.of_bound hdψ_meas.aestronglyMeasurable (max Bd 0)
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hdψ_bdd x))
  obtain ⟨Bg, _, hBg⟩ := hg_Ω.exists_nonneg_bound
  have hint_gd : (anzellottiPairingLip Ω F hd_Ω).Integrable
      ((Ω : Set _).indicator g * (Ω : Set _).indicator (deriv ψ ∘ d_t)) :=
    Integrable.of_bound ((measurable_indicator_of_continuousOn_open Ω.isOpen
      hg.continuous.continuousOn).mul hdψ_meas).aestronglyMeasurable (Bg * max Bd 0)
      (ae_of_all _ fun x ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul ?_ (hdψ_bdd x) (abs_nonneg _) (by positivity)
        by_cases hx : x ∈ Ω
        · rw [indicator_of_mem hx]; exact hBg x hx
        · rw [indicator_of_notMem hx, abs_zero]; positivity)
  have ht1_eq : signedSmul ((Ω : Set _).indicator (ψ ∘ d_t))
      (F.withDensity (gradient g) (innerSL ℝ)) U =
      ∫ᵛ x in U, ψ (frontierDist U x) ∂[mulRR; F.withDensity (gradient g) (innerSL ℝ)] := by
    rw [signedSmul_apply hint_ψ]
    have hts_grad : tsupport (gradient g) ⊆ tsupport g :=
      closure_minimal (fun x hx ↦ by_contra fun hx' ↦
        hx (by rw [(notMem_tsupport_iff_eventuallyEq.mp hx').gradient_eq]; simp))
        (isClosed_tsupport g)
    have hvar0 : (F.withDensity (gradient g) (innerSL ℝ)).variation (tsupport g)ᶜ = 0 := by
      refine nonpos_iff_eq_zero.mp ?_
      have h1 : F.withDensity (gradient g) (innerSL ℝ) =
          (F.restrict (tsupport g)).withDensity (gradient g) (innerSL ℝ) := by
        ext B hB
        rw [VectorMeasure.withDensity_apply (integrable_gradient_vectorMeasure F hg hcg),
          VectorMeasure.withDensity_apply (integrable_gradient_vectorMeasure _ hg hcg),
          VectorMeasure.restrict_restrict _ hB (isClosed_tsupport g).measurableSet,
          ← VectorMeasure.integral_indicator hB,
          ← VectorMeasure.integral_indicator (hB.inter (isClosed_tsupport g).measurableSet)]
        refine VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hxB : x ∈ B
        · by_cases hxg : x ∈ tsupport g
          · simp [hxB, hxg]
          · simp [hxB, hxg]
        · simp [hxB]
      rw [h1]
      have hconc_r : IsConcentratedOn
          ((F.restrict (tsupport g)).withDensity (gradient g) (innerSL ℝ)) (tsupport g) := by
        rw [isConcentratedOn_iff]
        refine (VectorMeasure.variation_apply_eq_zero (isClosed_tsupport g).measurableSet.compl).mpr
          fun E hE _ ↦ ?_
        rw [VectorMeasure.withDensity_apply (integrable_gradient_vectorMeasure _ hg hcg)]
        exact VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun x hxE ↦
          image_eq_zero_of_notMem_tsupport (fun hm ↦ hE hxE (hts_grad hm))
      exact (isConcentratedOn_iff.mp hconc_r).le
    rw [← VectorMeasure.integral_indicator hU.measurableSet,
      ← VectorMeasure.integral_indicator hU.measurableSet]
    refine VectorMeasure.integral_congr_ae
      ((measure_eq_zero_iff_ae_notMem.mp hvar0).mono fun x hx ↦ ?_)
    have hxg : x ∈ tsupport g := not_not.mp hx
    have hxBK : x ∈ BK := hball_sub (Metric.ball_subset_closedBall (hts_ball hxg))
    by_cases hxU : x ∈ U
    · simp [hxU, hUΩ hxU, d_t, truncBallFrontierDist_eq_of_mem_ball hxBK]
    · simp [hxU]
  have ht2_eq : signedSmul ((Ω : Set _).indicator g)
      (signedSmul ((Ω : Set _).indicator (deriv ψ ∘ d_t)) (anzellottiPairingLip Ω F hd_Ω)) U =
      ∫ᵛ x in U, deriv ψ (frontierDist U x) * g x
        ∂[mulRR; extendedFrontierDistPairing Ω F U] := by
    rw [signedSmul_signedSmul hint_dψ, signedSmul_apply hint_gd]
    have hsupp_BK : ∀ x, x ∉ BK → g x = 0 := fun x hxBK ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hxBK (hball_sub (Metric.ball_subset_closedBall (hts_ball hm)))
    have hlhs_BK : ∫ᵛ x in U, ((Ω : Set _).indicator g *
          (Ω : Set _).indicator (deriv ψ ∘ d_t)) x ∂[mulRR; anzellottiPairingLip Ω F hd_Ω] =
        ∫ᵛ x in BK, (deriv ψ (frontierDist U x) * g x)
          ∂[mulRR; ballPairingPiece Ω F U K] := by
      dsimp [ballPairingPiece]
      rw [VectorMeasure.restrict_restrict _ Metric.isOpen_ball.measurableSet hU.measurableSet,
        ← VectorMeasure.integral_indicator hU.measurableSet,
        ← VectorMeasure.integral_indicator
          (Metric.isOpen_ball.measurableSet.inter hU.measurableSet)]
      refine VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change _ = (BK ∩ U).indicator _ x
      by_cases hxBK : x ∈ BK
      · by_cases hxU : x ∈ U
        · simp [hxBK, hxU, hUΩ hxU, d_t, truncBallFrontierDist_eq_of_mem_ball hxBK, mul_comm]
        · simp [hxBK, hxU]
      · simp [hxBK, hsupp_BK x hxBK]
    have hrhs_BK : ∫ᵛ x in U, deriv ψ (frontierDist U x) * g x
          ∂[mulRR; extendedFrontierDistPairing Ω F U] =
        ∫ᵛ x in BK, (deriv ψ (frontierDist U x) * g x)
          ∂[mulRR; extendedFrontierDistPairing Ω F U] := by
      have hself : (extendedFrontierDistPairing Ω F U).restrict U =
          extendedFrontierDistPairing Ω F U := by
        ext B hB
        rw [VectorMeasure.restrict_apply _ hU.measurableSet hB]
        have h0 := (VectorMeasure.variation_apply_eq_zero hU.measurableSet.compl).mp
          (isConcentratedOn_iff.mp (isConcentratedOn_extendedFrontierDistPairing Ω F hU))
          (B \ U) (fun _ hx ↦ hx.2) (hB.diff hU.measurableSet)
        have hu := (extendedFrontierDistPairing Ω F U).of_union
          (disjoint_sdiff_self_right.mono_left inter_subset_right)
          (hB.inter hU.measurableSet) (hB.diff hU.measurableSet)
        rw [Set.inter_union_sdiff, h0, add_zero] at hu
        exact hu.symm
      conv_rhs =>
        rw [← hself, VectorMeasure.restrict_restrict _ Metric.isOpen_ball.measurableSet
          hU.measurableSet]
      rw [← VectorMeasure.integral_indicator hU.measurableSet,
        ← VectorMeasure.integral_indicator
          (Metric.isOpen_ball.measurableSet.inter hU.measurableSet)]
      refine VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change _ = (BK ∩ U).indicator _ x
      by_cases hxBK : x ∈ BK <;> by_cases hxU : x ∈ U <;> simp [hxBK, hxU, hsupp_BK]
    rw [hlhs_BK, hrhs_BK, ← extendedFrontierDistPairing_restrict_ball_eq Ω hF hU hUΩ K]
  rw [hanz_val, anzellottiPairingLip_mul Ω hF (hd_Ω.comp_contDiff hψ) hg_Ω, hg_anz,
    anzellottiPairingLip_comp_contDiff Ω hF hψ hd_Ω, add_apply, ht1_eq, ht2_eq, hdiv_term] at htr0
  linarith [htr0]

/-- **Theorem 10.4(iv) singular-part vanishing (`main.tex` lines 4609–4612)**: for arbitrary open
$U \subseteq \Omega$, the disintegration parameter measure $\tau$ of
`extendedFrontierDistPairing Ω F U` satisfies `realSingularMeasurePart volume τ = 0`. -/
theorem realSingularMeasurePart_extendedFrontierDistPairing_eq_zero
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n))))
    {τ : Measure ℝ} {μSlice : ℝ → SignM n}
    (hdis : IsLevelSetDisintegration U (extendedFrontierDistPairing Ω F U) τ μSlice) :
    realSingularMeasurePart volume τ = 0 := by
  let μ := extendedFrontierDistPairing Ω F U
  let _ : IsFiniteMeasure τ := hdis.isFiniteMeasure_tau
  let τSing : Measure ℝ := realSingularMeasurePart volume τ
  have hτSing_eq : τSing = τ.singularPart volume := realSingularMeasurePart_eq_singularPart volume τ
  let _ : IsFiniteMeasure τSing :=
    hτSing_eq ▸ isFiniteMeasure_of_le τ (Measure.singularPart_le τ volume)
  rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
  · have hτ0 : τ = 0 := by
      have := hdis.tau_eq_map_variation hU
      rw [extendedFrontierDistPairing_eq_zero_of_frontier_eq_empty Ω hF hU hUΩ hfr_emp] at this
      simpa using this
    change τSing = 0; rw [hτSing_eq, hτ0, Measure.singularPart_zero]
  · have hU_ne : U.Nonempty := by rw [nonempty_iff_ne_empty]; rintro rfl; simp at hfr
    have hU_univ : U ≠ Set.univ := by rintro rfl; simp at hfr
    have hae_c1 {g : Euc (Fin n) → ℝ} (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g) :
        ∀ᵐ t ∂τSing, ∫ᵛ x, g x ∂[mulRR; μSlice t] = 0 := by
      obtain ⟨Mg, hMg⟩ := hg.continuous.norm.bddAbove_range_of_hasCompactSupport hcg.norm
      have hg_bdd (x : Euc (Fin n)) : |g x| ≤ max Mg 0 :=
        ((Real.norm_eq_abs _).symm.trans_le (hMg ⟨x, rfl⟩)).trans (le_max_left _ _)
      let fg : ℝ → ℝ := fun t ↦ ∫ᵛ x, g x ∂[mulRR; μSlice t]
      have hfg_meas : Measurable fg :=
        hdis.measurable_integral hg.continuous.measurable ⟨max Mg 0, hg_bdd⟩
      have hfg_int : Integrable fg τ := Integrable.of_bound hfg_meas.aestronglyMeasurable
        (max Mg 0) ((hdis.ae_variation_eq_one hU).mono fun t ⟨_, hv1⟩ ↦
          (Real.norm_eq_abs _).trans_le
            (abs_slice_integral_le hv1 (le_max_right _ _) (ae_of_all _ hg_bdd)))
      let τg : SignedMeasure ℝ := τ.withDensityᵥ fg
      have hτg_compl : τg.variation (Ioi (0 : ℝ))ᶜ = 0 := by
        rw [Measure.variation_withDensityᵥ hfg_int, withDensity_apply _ measurableSet_Ioi.compl,
          Measure.restrict_eq_zero.mpr (isMeasureConcentratedOn_iff.mp hdis.concentrated_tau),
          lintegral_zero_measure]
      let lam : SignM n :=
        (signedSmul g (divMeasure (Ω : Set _) F) + F.withDensity (gradient g) (innerSL ℝ)).restrict
          U
      obtain ⟨σg, lamSlice, hdis_l⟩ := exists_isLevelSetDisintegration hU hU_ne hU_univ lam
        (isConcentratedOn_restrict_self _ hU.measurableSet)
      let _ : IsFiniteMeasure σg := hdis_l.isFiniteMeasure_tau
      let fl : ℝ → ℝ := fun t ↦ ∫ᵛ _, (1 : ℝ) ∂[mulRR; lamSlice t]
      have hfl_int : Integrable fl σg := Integrable.of_bound
        (hdis_l.measurable_integral measurable_const ⟨1, fun _ ↦ by simp⟩).aestronglyMeasurable 1
        ((hdis_l.ae_variation_eq_one hU).mono fun t ⟨_, hv1⟩ ↦
          (Real.norm_eq_abs _).trans_le
            (abs_slice_integral_le hv1 zero_le_one (ae_of_all _ fun _ ↦ by simp)))
      let νg : SignedMeasure ℝ := σg.withDensityᵥ fl
      have hνg_compl : νg.variation (Ioi (0 : ℝ))ᶜ = 0 := by
        rw [Measure.variation_withDensityᵥ hfl_int, withDensity_apply _ measurableSet_Ioi.compl,
          Measure.restrict_eq_zero.mpr (isMeasureConcentratedOn_iff.mp hdis_l.concentrated_tau),
          lintegral_zero_measure]
      have hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
          -∫ᵛ t, deriv ψ t ∂[mulRR; τg] = ∫ᵛ t, ψ t ∂[mulRR; νg] := fun ψ hψ hcψ hsψ ↦ by
        have hc_dψ : HasCompactSupport (deriv ψ) :=
          hcψ.isCompact.of_isClosed_subset (isClosed_tsupport _)
          (closure_minimal (fun t ht ↦ by_contra fun h ↦
            ht ((notMem_tsupport_iff_eventuallyEq.mp h).deriv_eq.trans (by simp)))
          (isClosed_tsupport ψ))
        obtain ⟨Md, hMd⟩ :=
          (hψ.continuous_deriv le_rfl).norm.bddAbove_range_of_hasCompactSupport hc_dψ.norm
        obtain ⟨Mψ, hMψ⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hcψ.norm
        have hlhs : ∫ᵛ t, deriv ψ t ∂[mulRR; τg] =
            ∫ᵛ x in U, deriv ψ (frontierDist U x) * g x ∂[mulRR; μ] := by
          rw [VectorMeasure.integral_mul_withDensityᵥ hfg_int]
          have hd_eq := hdis.integral_eq
            (((hψ.continuous_deriv le_rfl).comp (continuous_frontierDist U)).measurable.mul
              hg.continuous.measurable) ⟨max Md 0 * max Mg 0, fun x ↦ by
              dsimp only [Pi.mul_apply, Function.comp_apply]; rw [abs_mul]
              exact mul_le_mul (((Real.norm_eq_abs _).symm.trans_le (hMd ⟨_, rfl⟩)).trans
                (le_max_left _ _)) (hg_bdd x) (abs_nonneg _) (le_max_right _ _)⟩
          rw [VectorMeasure.integral_indicator hU.measurableSet] at hd_eq
          change ∫ t, deriv ψ t * fg t ∂τ = _
          rw [show ∫ᵛ x in U, deriv ψ (frontierDist U x) * g x ∂[mulRR; μ] =
            ∫ t, ∫ᵛ x, deriv ψ (frontierDist U x) * g x ∂[mulRR; μSlice t] ∂τ from hd_eq]
          refine integral_congr_ae (hdis.ae_slice.mono fun t ⟨_, hconc, _⟩ ↦ ?_)
          have hcongr : (fun x ↦ deriv ψ (frontierDist U x) * g x) =ᵐ[(μSlice t).variation]
              fun x ↦ deriv ψ t • g x :=
            (measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc)).mono
              fun x hx ↦ by dsimp only; rw [(not_not.mp hx).2, smul_eq_mul]
          change deriv ψ t * ∫ᵛ x, g x ∂[mulRR; μSlice t] =
            ∫ᵛ x, deriv ψ (frontierDist U x) * g x ∂[mulRR; μSlice t]
          rw [VectorMeasure.integral_congr_ae hcongr, VectorMeasure.integral_fun_smul, smul_eq_mul]
        have hrhs : ∫ᵛ t, ψ t ∂[mulRR; νg] =
            ∫ᵛ x in U, ψ (frontierDist U x) * g x ∂[mulRR; divMeasure (Ω : Set _) F] +
              ∫ᵛ x in U, ψ (frontierDist U x) ∂[mulRR; F.withDensity (gradient g) (innerSL ℝ)] := by
          rw [VectorMeasure.integral_mul_withDensityᵥ hfl_int]
          have hψd_cont : Continuous (fun x ↦ ψ (frontierDist U x)) :=
            hψ.continuous.comp (continuous_frontierDist U)
          have hψd_bdd (x : Euc (Fin n)) : |ψ (frontierDist U x)| ≤ max Mψ 0 :=
            ((Real.norm_eq_abs _).symm.trans_le (hMψ ⟨_, rfl⟩)).trans (le_max_left _ _)
          have hd_eq := hdis_l.integral_eq hψd_cont.measurable ⟨max Mψ 0, hψd_bdd⟩
          rw [VectorMeasure.integral_indicator hU.measurableSet] at hd_eq
          have hlam_eq : ∫ᵛ x in U, ψ (frontierDist U x) ∂[mulRR; lam] =
              ∫ t, ψ t * fl t ∂σg := by
            rw [hd_eq]
            refine integral_congr_ae (hdis_l.ae_slice.mono fun t ⟨_, hconc, _⟩ ↦ ?_)
            have hcongr : (fun x ↦ ψ (frontierDist U x)) =ᵐ[(lamSlice t).variation]
                fun _ ↦ ψ t • (1 : ℝ) :=
              (measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc)).mono
                fun x hx ↦ by dsimp only; rw [(not_not.mp hx).2, smul_eq_mul, mul_one]
            change ∫ᵛ (x : Euc (Fin n)), ψ (frontierDist U x) ∂[mulRR; lamSlice t] =
              ψ t * ∫ᵛ _, (1 : ℝ) ∂[mulRR; lamSlice t]
            rw [VectorMeasure.integral_congr_ae hcongr, VectorMeasure.integral_fun_smul,
              smul_eq_mul]
          rw [← hlam_eq]
          change ∫ᵛ x in U, ψ (frontierDist U x) ∂[mulRR; ((signedSmul g
            (divMeasure (Ω : Set _) F) + F.withDensity (gradient g) (innerSL ℝ)).restrict U)] = _
          rw [VectorMeasure.restrict_restrict _ hU.measurableSet hU.measurableSet, inter_self,
            VectorMeasure.restrict_add, VectorMeasure.integral_add_vectorMeasure
              (Integrable.of_bound hψd_cont.aestronglyMeasurable (max Mψ 0)
                (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hψd_bdd x)))
              (Integrable.of_bound hψd_cont.aestronglyMeasurable (max Mψ 0)
                (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hψd_bdd x)))]
          congr 1
          rw [← VectorMeasure.integral_indicator hU.measurableSet,
            integral_signedSmul (hg.continuous.integrable_of_hasCompactSupport hcg),
            ← VectorMeasure.integral_indicator hU.measurableSet]
          exact VectorMeasure.integral_congr_ae
            (ae_of_all _ fun x ↦ by by_cases hx : x ∈ U <;> simp [hx])
        rw [hlhs, hrhs]
        exact weak_deriv_extendedFrontierDistPairing Ω hF hU hUΩ hfr hg hcg hψ hcψ hsψ
      have hac : τg.variation ≪ volume :=
        (exists_bv_density_of_distributional_deriv_eq τg νg hτg_compl hνg_compl hweak).1.trans
          Measure.restrict_le_self.absolutelyContinuous
      have hms := Measure.mutuallySingular_singularPart τ volume
      have hS_compl : τg.variation hms.nullSetᶜ = 0 := hac hms.measure_compl_nullSet
      rw [Measure.variation_withDensityᵥ hfg_int,
        withDensity_apply _ hms.measurableSet_nullSet.compl] at hS_compl
      have h1 : ∫⁻ t in hms.nullSetᶜ, ‖fg t‖ₑ ∂τSing = 0 :=
        nonpos_iff_eq_zero.mp <| (lintegral_mono' (Measure.restrict_mono subset_rfl
          (hτSing_eq ▸ Measure.singularPart_le τ volume)) le_rfl).trans_eq hS_compl
      have h2 : ∫⁻ t in hms.nullSet, ‖fg t‖ₑ ∂τSing = 0 := by
        rw [hτSing_eq, Measure.restrict_eq_zero.mpr hms.measure_nullSet, lintegral_zero_measure]
      have hsum := lintegral_add_compl (f := fun t ↦ ‖fg t‖ₑ) (μ := τSing)
        hms.measurableSet_nullSet
      rw [h2, h1, add_zero] at hsum
      exact ((lintegral_eq_zero_iff hfg_meas.eNorm).mp hsum.symm).mono fun _ ht ↦
        eNorm_eq_zero.mp ht
    have hμ_conc : IsConcentratedOn μ U := isConcentratedOn_extendedFrontierDistPairing Ω F hU
    obtain ⟨D₁, hD₁_meas, hD₁_abs, hD₁_ae, _⟩ := polarDecomposition_ae_ext μ
    have hD₁_polar : D₁ =ᵐ[μ.variation] signedMeasureDensity μ.variation μ :=
      hD₁_ae.trans (signedMeasureDensity_ae_eq_rnDeriv μ.variation μ).symm
    let κ₀ : Kernel ℝ (Euc (Fin n)) :=
      ⟨fun t ↦ (μSlice t).variation, Measure.measurable_of_measurable_coe _ fun _ hB ↦
        hdis.measurable_variation_apply hB⟩
    have hκ_bind : κ₀ ∘ₘ τ = μ.variation := by
      ext B hB
      rw [Measure.bind_apply hB κ₀.aemeasurable, ← measure_inter_add_sdiff B hU.measurableSet,
        inter_comm B U, measure_mono_null (fun _ (hx : _ ∈ B \ U) ↦ hx.2)
          (isConcentratedOn_iff.mp hμ_conc), add_zero, hdis.variation_apply_eq hB]; rfl
    obtain ⟨Z, hZ_sub, hZ_meas, hZ_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hD₁_polar)
    have hZ_slice : ∀ᵐ t ∂τ, D₁ =ᵐ[(μSlice t).variation] signedMeasureDensity μ.variation μ := by
      have hlint : ∫⁻ t, (μSlice t).variation Z ∂τ = 0 := by
        rw [← hκ_bind, Measure.bind_apply hZ_meas κ₀.aemeasurable] at hZ_null; exact hZ_null
      filter_upwards [(lintegral_eq_zero_iff (hdis.measurable_variation_apply hZ_meas)).mp hlint]
        with t htZ
      exact ae_iff.mpr (measure_mono_null hZ_sub htZ)
    have hae_D₁_one : ∀ᵐ t ∂τ, ∫ᵛ x, D₁ x ∂[mulRR; μSlice t] = 1 := by
      filter_upwards [hdis.ae_variation_eq_one hU, hZ_slice,
        ae_signedMeasureDensity_slice_eq hU hμ_conc hdis] with t ⟨_, hv1⟩ htZ hts
      let mt := (μSlice t).variation
      have hrn_eq : (μSlice t).rnDeriv mt =ᵐ[mt] D₁ :=
        ((signedMeasureDensity_ae_eq_rnDeriv mt (μSlice t)).symm.trans hts).trans htZ.symm
      have hprod : (fun x ↦ D₁ x * (μSlice t).rnDeriv mt x) =ᵐ[mt] fun _ ↦ (1 : ℝ) :=
        hrn_eq.mono fun x hx ↦ by
          dsimp only; rw [hx, ← abs_mul_abs_self (D₁ x), hD₁_abs x, mul_one]
      have hw_rec : mt.withDensityᵥ ((μSlice t).rnDeriv mt) = μSlice t :=
        SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation (μSlice t) mt
          Measure.AbsolutelyContinuous.rfl
      rw [← hw_rec, VectorMeasure.integral_mul_withDensityᵥ (SignedMeasure.integrable_rnDeriv _ _),
        integral_congr_ae hprod, integral_const, smul_eq_mul, mul_one, Measure.real_def,
        hv1, ENNReal.toReal_one]
    have huniv_zero : τSing univ = 0 := by
      refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
      rw [zero_add]
      have hD₁_int : Integrable D₁ μ.variation := Integrable.of_bound hD₁_meas.aestronglyMeasurable
        1 (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hD₁_abs x])
      obtain ⟨g, hcg, hg_cd, hg_err⟩ := MemLp.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl
        (memLp_one_iff_integrable.mpr hD₁_int) (NNReal.coe_pos.mpr hε)
      have hae_sing : ∀ᵐ t ∂τSing, (1 : ℝ≥0∞) ≤ ∫⁻ x, ‖D₁ x - g x‖ₑ ∂(μSlice t).variation := by
        filter_upwards [hae_D₁_one.filter_mono (ae_mono (hτSing_eq ▸ Measure.singularPart_le τ
          volume)), hae_c1 (hg_cd.of_le (by simp)) hcg] with t ht1 htg
        have hsub1 : ∫ᵛ x, (D₁ x - g x) ∂[mulRR; μSlice t] = 1 := by
          rw [VectorMeasure.integral_fun_sub (Integrable.of_bound hD₁_meas.aestronglyMeasurable 1
              (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hD₁_abs x]))
            (hg_cd.continuous.integrable_of_hasCompactSupport hcg), ht1, htg, sub_zero]
        have hop1 : ‖mulRR‖ₑ ≤ 1 := by simp [← ofReal_norm]
        calc (1 : ℝ≥0∞) = ‖∫ᵛ x, (D₁ x - g x) ∂[mulRR; μSlice t]‖ₑ := by rw [hsub1]; simp
          _ ≤ ‖mulRR‖ₑ * ∫⁻ x, ‖D₁ x - g x‖ₑ ∂(μSlice t).variation :=
              VectorMeasure.eNorm_integral_le_lintegral_eNorm
          _ ≤ 1 * ∫⁻ x, ‖D₁ x - g x‖ₑ ∂(μSlice t).variation :=
              mul_le_mul_of_nonneg_right hop1 (by positivity)
          _ = ∫⁻ x, ‖D₁ x - g x‖ₑ ∂(μSlice t).variation := one_mul _
      have hf_meas : Measurable (D₁ - g) := hD₁_meas.sub hg_cd.continuous.measurable
      have hsing_le_τ : τSing ≤ τ := hτSing_eq ▸ Measure.singularPart_le τ volume
      have hbind_eq : ∫⁻ t, (∫⁻ x, ‖(D₁ - g) x‖ₑ ∂(κ₀ t)) ∂τ =
          ∫⁻ x, ‖(D₁ - g) x‖ₑ ∂(κ₀ ∘ₘ τ) :=
        (Measure.lintegral_bind κ₀.aemeasurable hf_meas.eNorm.aemeasurable).symm
      have hl1 : τSing univ ≤ ∫⁻ t, (∫⁻ x, ‖(D₁ - g) x‖ₑ ∂(μSlice t).variation) ∂τSing := by
        simpa using lintegral_mono_ae hae_sing
      have hl2 : ∫⁻ t, (∫⁻ x, ‖(D₁ - g) x‖ₑ ∂(μSlice t).variation) ∂τSing ≤
          ∫⁻ t, (∫⁻ x, ‖(D₁ - g) x‖ₑ ∂(κ₀ t)) ∂τ := lintegral_mono' hsing_le_τ le_rfl
      have hl3 : ∫⁻ x, ‖(D₁ - g) x‖ₑ ∂μ.variation ≤ (ε : ℝ≥0∞) := by
        rw [← eLpNorm_one_eq_lintegral_eNorm hf_meas.aestronglyMeasurable]
        exact hg_err.trans_eq ENNReal.ofReal_coe_nnreal
      exact hl1.trans (hl2.trans (hbind_eq.symm ▸ (hκ_bind.symm ▸ hl3)))
    exact Measure.measure_univ_eq_zero.mp huniv_zero

theorem variation_extendedFrontierDistPairing_levelSet_eq_zero
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n))))
    {t : ℝ} (_ : 0 < t) :
    (extendedFrontierDistPairing Ω F U).variation {x ∈ U | frontierDist U x = t} = 0 := by
  obtain ⟨τ, μSlice, hdis⟩ :=
    exists_isLevelSetDisintegration_extendedFrontierDistPairing Ω hF hU hUΩ
  let _ : IsFiniteMeasure τ := hdis.isFiniteMeasure_tau
  have hac : τ ≪ volume := by
    rw [← Measure.singularPart_eq_zero τ volume, ← realSingularMeasurePart_eq_singularPart volume τ]
    exact realSingularMeasurePart_extendedFrontierDistPairing_eq_zero Ω hF hU hUΩ hdis
  have hτ0 : τ {t} = 0 := hac Real.volume_singleton
  rwa [hdis.tau_eq_map_variation hU, Measure.map_apply (continuous_frontierDist U).measurable
    (measurableSet_singleton t), Measure.restrict_apply
    ((continuous_frontierDist U).measurable (measurableSet_singleton t)), inter_comm] at hτ0

/-- Integrability on $(0, \infty)$ of `t ↦ ∫ᵛ x, φ x ∂[mulRR; extendedParallelTraceMeasure Ω F U t]`
for any Borel function `φ` bounded on `U` (Theorem 10.4(iv)). -/
theorem integrableOn_integral_extendedParallelTraceMeasure (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {φ : Euc (Fin n) → ℝ} (hφ : Measurable φ)
    (hbdd : ∃ C : ℝ, ∀ x ∈ U, |φ x| ≤ C) :
    IntegrableOn (fun t ↦ ∫ᵛ x, φ x ∂[mulRR; extendedParallelTraceMeasure Ω F U t])
      (Ioi 0) volume := by
  obtain ⟨C, hC⟩ := hbdd
  let dis := exists_isLevelSetDisintegration_extendedFrontierDistPairing Ω hF hU hUΩ
  let μSlice := dis.choose_spec.choose; have hdis := dis.choose_spec.choose_spec
  have hint := (integrable_slice_mul_rnDeriv hU hdis (hφ.indicator hU.measurableSet)
    (le_max_right C 0) fun x ↦ by
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx]; exact (hC x hx).trans (le_max_left _ _)
      · simp [hx]).integrableOn (s := Ioi 0)
  refine hint.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [extendedParallelTraceMeasure_eq_smul Ω hF hU hUΩ ht,
    VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, mul_comm]
  exact congrArg (· * (dis.choose.rnDeriv volume t).toReal) <| VectorMeasure.integral_congr_ae
    ((measure_eq_zero_iff_ae_notMem.mp
      (isConcentratedOn_iff.mp (hdis.concentrated_levelSet ht))).mono
      fun x hx ↦ indicator_of_mem (not_not.mp hx).1 φ)

/-- **Theorem 10.4(iv) (`\label{item:extended_recovery}`, `main.tex` lines 4580–4585)**: for any
open $U \subseteq \Omega$ and any Borel function $\phi$ bounded on $U$,
$\int_0^\infty (\int_{\partial U^t} \phi\,\mathrm{d}(\mathbf{F} \cdot \nu)_{\partial U^t})\,
\mathrm{d}t = \int_U \phi\,\mathrm{d}(\overline{\nabla d_U \cdot \mathbf{F}} \mathbin{\llcorner}
U)$. -/
theorem integral_Ioi_extendedParallelTraceMeasure_eq (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {φ : Euc (Fin n) → ℝ} (hφ : Measurable φ)
    (hbdd : ∃ C : ℝ, ∀ x ∈ U, |φ x| ≤ C) :
    ∫ t in Ioi (0 : ℝ), (∫ᵛ x, φ x ∂[mulRR; extendedParallelTraceMeasure Ω F U t]) ∂volume =
      ∫ᵛ x in U, φ x ∂[mulRR; extendedFrontierDistPairing Ω F U] := by
  let dis := exists_isLevelSetDisintegration_extendedFrontierDistPairing Ω hF hU hUΩ
  let τ := dis.choose; let μSlice := dis.choose_spec.choose
  have hdis := dis.choose_spec.choose_spec; let _ : IsFiniteMeasure τ := hdis.isFiniteMeasure_tau
  have hτ_ac : τ = volume.withDensity (τ.rnDeriv volume) := by
    have h0 := realSingularMeasurePart_extendedFrontierDistPairing_eq_zero Ω hF hU hUΩ hdis
    rw [realSingularMeasurePart_eq_singularPart] at h0
    conv_lhs => rw [← τ.rnDeriv_add_singularPart volume, h0, add_zero]
  rw [hdis.setIntegral_eq_setIntegral_Ioi hU hφ hbdd]
  change ∫ t in Ioi (0 : ℝ), (∫ᵛ x, φ x ∂[mulRR; extendedParallelTraceMeasure Ω F U t]) ∂volume =
    ∫ t in Ioi 0, ∫ᵛ x in {x ∈ U | frontierDist U x = t}, φ x ∂[mulRR; μSlice t] ∂τ
  conv_rhs => rw [hτ_ac]
  rw [withDensity_restrict_eq _ _ measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv τ volume)
      (ae_restrict_of_ae (Measure.rnDeriv_lt_top τ volume))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [extendedParallelTraceMeasure_eq_smul Ω hF hU hUΩ ht,
    VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
  congr 1
  exact (VectorMeasure.setIntegral_eq_integral_of_ae_compl_eq_zero (B := mulRR)
    (isClosed_levelSet_frontierDist hU ht).measurableSet
    ((measure_eq_zero_iff_ae_notMem.mp
      (isConcentratedOn_iff.mp (hdis.concentrated_levelSet ht))).mono
      fun _ h1 h2 ↦ absurd h2 h1)).symm

theorem ae_tendsto_Ioo_average_ext {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun r : ℝ ↦ (2 * r)⁻¹ * ∫ s in Ioo (t - r) (t + r), f s ∂volume)
        (𝓝[>] 0) (𝓝 (f t)) := by
  filter_upwards [Besicovitch.ae_tendsto_average_closedBall (volume : Measure ℝ)
    hf.locallyIntegrable] with t ht
  refine ht.congr' (eventually_nhdsWithin_of_forall fun r (_ : 0 < r) ↦ ?_)
  rw [Real.closedBall_eq_Icc, setAverage_eq, Measure.real_def, Real.volume_Icc,
    show t + r - (t - r) = 2 * r by ring, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    setIntegral_congr_set Ioo_ae_eq_Icc.symm]

theorem integral_trapezoidCutoff_decomp_ext {σ : SignM n} {U : Set (Euc (Fin n))}
    (hU : IsOpen U) {t s : ℝ} (ht : 0 < t) (hts : t < s) :
    ∫ᵛ x in U, trapezoidCutoff U t s x ∂[mulRR; σ] =
      (s - t) * σ (closure (parallelSet U s)) +
        ∫ᵛ x in parallelSet U t \ closure (parallelSet U s),
          (frontierDist U x - t) ∂[mulRR; σ] := by
  let E₁ := parallelSet U t; let E₂ := closure (parallelSet U s); let V := E₁ \ E₂
  have hcl_sub : E₂ ⊆ E₁ := by
    have hs : 0 < s := ht.trans hts
    have hcl : E₂ ⊆ {y : Euc (Fin n) | ENNReal.ofReal s ≤ Metric.infEDist y (frontier U)} := by
      refine closure_minimal ?_ (isClosed_Ici.preimage Metric.continuous_infEDist)
      rw [parallelSet_of_pos U hs]; exact fun _ hy ↦ hy.2.le
    intro x hx; dsimp only [E₁]; rw [parallelSet_of_pos U ht]
    exact ⟨closure_parallelSet_subset hU hs hx,
      ((ENNReal.ofReal_lt_ofReal_iff hs).mpr hts).trans_le (hcl hx)⟩
  have hE₂m : MeasurableSet E₂ := isClosed_closure.measurableSet
  have hVm : MeasurableSet V := (isOpen_parallelSet hU t).measurableSet.diff hE₂m
  have hψ_cl : ∀ x ∈ E₂, trapezoidCutoff U t s x = s - t :=
    closure_minimal (fun _ hx ↦ trapezoidCutoff_of_mem_parallelSet ht hts.le hx)
      (isClosed_eq (lipschitzWith_trapezoidCutoff hU ht hts.le).continuous continuous_const)
  have hE₂_int : (s - t) * σ E₂ = ∫ᵛ x, E₂.indicator (fun _ ↦ s - t) x ∂[mulRR; σ] := by
    rw [VectorMeasure.integral_indicator_const (s - t) hE₂m, mul_apply']
  have hfd_int : σ.Integrable (fun x ↦ V.indicator (fun y ↦ frontierDist U y - t) x) :=
    Integrable.of_bound
      (((continuous_frontierDist U).sub continuous_const).measurable.indicator
        hVm).aestronglyMeasurable (s - t) (ae_of_all _ fun x ↦ by
        by_cases hxV : x ∈ V
        · rw [indicator_of_mem hxV, ← trapezoidCutoff_of_mem_sdiff ht
            ⟨hxV.1, fun hxs ↦ hxV.2 (subset_closure hxs)⟩, Real.norm_eq_abs,
            abs_of_nonneg (trapezoidCutoff_mem_Icc hts.le x).1]
          exact (trapezoidCutoff_mem_Icc hts.le x).2
        · simp [hxV, sub_nonneg.mpr hts.le])
  rw [← VectorMeasure.integral_indicator hU.measurableSet, hE₂_int,
    ← VectorMeasure.integral_indicator hVm,
    ← VectorMeasure.integral_fun_add ((integrable_const (s - t)).integrableOn.integrable_indicator
      hE₂m) hfd_int]
  refine VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx₂ : x ∈ E₂
  · have hxV : x ∉ V := fun h ↦ h.2 hx₂
    simp [hx₂, (parallelSet_subset_self U ht.le) (hcl_sub hx₂), hxV, hψ_cl x hx₂]
  · by_cases hx₁ : x ∈ E₁
    · have hxV : x ∈ V := ⟨hx₁, hx₂⟩
      simp [hx₂, hxV, parallelSet_subset_self U ht.le hx₁,
        trapezoidCutoff_of_mem_sdiff ht ⟨hx₁, fun hxs ↦ hx₂ (subset_closure hxs)⟩]
    · have hxV : x ∉ V := fun h ↦ hx₁ h.1
      by_cases hxU : x ∈ U
      · simp [hxU, hx₂, hxV, trapezoidCutoff_of_notMem_parallelSet ht hx₁]
      · simp [hxU, hx₂, hxV]


end ExtendedTraceApprox

end Papers.arxiv_2410_09214
