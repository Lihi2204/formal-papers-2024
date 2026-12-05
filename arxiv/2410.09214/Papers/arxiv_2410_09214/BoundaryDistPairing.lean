module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2410_09214.AdaptedOpenSets
public import Papers.arxiv_2410_09214.NormalTraceSupport
public import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Boundary-Distance Anzellotti Pairing, Chain Rule, and Parallel-Set Trace Family

This module sets up the canonical truncated boundary-distance Anzellotti pairing
`anzellottiPairingFrontierDist`, the chain rule `anzellottiPairingLip_comp_contDiff`, frontier
concentration for normal trace measures, right-continuity of parallel-set normal traces, and the
level-set disintegration family `parallelTraceMeasure` used in Sections 3 and 4 of
Gui-Qiang G. Chen, Christopher Irving, and Monica Torres, *Extended Divergence-Measure Fields, the
Gauss-Green Formula and Cauchy Fluxes* (`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations

- `anzellottiPairingFrontierDist`, `anzellottiPairingFrontierDist_empty`,
  `isConcentratedOn_anzellottiPairingFrontierDist`,
  `anzellottiPairingFrontierDist_eq_restrict_of_eqOn`,
  `anzellottiPairingFrontierDist_eq_restrict_anzellottiPairingLip`,
  `variation_anzellottiPairingFrontierDist_le`, `IsBoundedLipschitzOn.comp_contDiff`,
  `anzellottiPairingLip_comp_contDiff`, `isConcentratedOn_frontier_of_hasNormalTraceMeasure`,
  `tendsto_normalTraceW1Infty_parallelSet_nhdsGT`, `tendsto_normalTraceW1Infty_parallelSet`,
  `exists_isLevelSetDisintegration_anzellottiPairingFrontierDist`, and `parallelTraceMeasure`.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology
  Papers.arxiv_2410_09214

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ


section Helpers
variable {n : ℕ}

theorem abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  have h1 := le_abs_self (a - b); have h2 := neg_le_abs (a - b)
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;> rw [abs_le] <;> constructor <;> linarith

theorem abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  have h1 := le_abs_self (a - b); have h2 := neg_le_abs (a - b)
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;> rw [abs_le] <;> constructor <;> linarith

private lemma norm_innerSL_le_one :
    ‖(innerSL ℝ : Euc (Fin n) →L[ℝ] Euc (Fin n) →L[ℝ] ℝ)‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun u ↦ ?_; rw [one_mul]
  exact opNorm_le_bound _ (norm_nonneg u) fun w ↦ by simpa using abs_real_inner_le_norm u w

theorem signedMeasure_apply_eq_zero_of_variation_eq_zero {σ : SignM n}
    {E : Set (Euc (Fin n))} (h0 : σ.variation E = 0) : σ E = 0 :=
  eNorm_eq_zero.mp <| nonpos_iff_eq_zero.mp <| (σ.eNorm_measure_le_variation E).trans_eq h0

theorem signedMeasure_apply_sdiff_add {σ : SignM n} {A B : Set (Euc (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) : σ B + σ (A \ B) = σ A := by
  have heval (S : Set (Euc (Fin n))) : σ S = ∫ᵛ _ in S, (1 : ℝ) ∂[mulRR; σ] := by
    rw [VectorMeasure.setIntegral_const, mul_apply', one_mul]
  rw [heval B, heval (A \ B), heval A, ← VectorMeasure.integral_indicator hB,
    ← VectorMeasure.integral_indicator (hA.diff hB), ← VectorMeasure.integral_indicator hA,
    ← VectorMeasure.integral_fun_add
      ((integrable_const (1 : ℝ)).integrableOn.integrable_indicator hB)
      ((integrable_const (1 : ℝ)).integrableOn.integrable_indicator (hA.diff hB))]
  exact VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ by
    by_cases hxB : x ∈ B
    · simp [hxB, hBA hxB]
    · by_cases hxA : x ∈ A <;> simp [hxA, hxB])

theorem withDensity_restrict_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) {s : Set α} (hs : MeasurableSet s) :
    (μ.withDensity f).restrict s = (μ.restrict s).withDensity f := by
  ext A hA
  rw [Measure.restrict_apply hA, withDensity_apply _ hA, withDensity_apply _ (hA.inter hs),
    Measure.restrict_restrict hA]

private lemma norm_integral_sub_le_const {E₁ E₂ : Type} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (hB : ‖B‖ ≤ 1) (μ : VectorMeasure (Euc (Fin n)) E₂)
    [IsFiniteMeasure μ.variation] {f g : Euc (Fin n) → E₁} (hf : μ.Integrable f)
    (hg : μ.Integrable g) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖f x - g x‖ ≤ C) :
    ‖∫ᵛ x, f x ∂[B; μ] - ∫ᵛ x, g x ∂[B; μ]‖ ≤ C * μ.variation.real univ := by
  rw [← VectorMeasure.integral_fun_sub hf hg]
  exact (VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ hC)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC0 hB) measureReal_nonneg)


theorem frontierDist_le_dist_of_notMem {U : Set (Euc (Fin n))} (hU : IsOpen U)
    {x y : Euc (Fin n)} (hx : x ∈ U) (hy : y ∉ U) : frontierDist U x ≤ dist x y := by
  have hed := (infEDist_frontier_eq_infEDist_compl hU hx).trans_le
    (Metric.infEDist_le_edist_of_mem (show y ∈ Uᶜ from hy))
  rw [edist_dist] at hed; rw [frontierDist_def, Metric.infDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq (ENNReal.toReal_ofReal dist_nonneg)

private lemma integrable_smul_cpt_left (F : VecM n) {a : Euc (Fin n) → ℝ}
    {b : Euc (Fin n) → Euc (Fin n)} (ha : Continuous a) (hb : Continuous b)
    (hca : HasCompactSupport a) : F.Integrable (fun x ↦ a x • b x) :=
  (ha.smul hb).integrable_of_hasCompactSupport
    (hca.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left a b))

private lemma integrable_smul_cpt_right {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    (μ : VectorMeasure (Euc (Fin n)) E₂) [IsFiniteMeasure μ.variation]
    {a : Euc (Fin n) → ℝ} {b : Euc (Fin n) → E₁} (ha : Continuous a) (hb : Continuous b)
    (hcb : HasCompactSupport b) : μ.Integrable (fun x ↦ a x • b x) :=
  (ha.smul hb).integrable_of_hasCompactSupport
    (hcb.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right a b))

theorem continuous_indicator_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {f : Euc (Fin n) → ℝ} (hf : ContinuousOn f Ω)
    {g : Euc (Fin n) → E} (hg : Continuous g) (hsg : tsupport g ⊆ Ω) :
    Continuous (fun x ↦ Ω.indicator f x • g x) :=
  continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x ∈ Ω
    · exact ((hf.congr fun _ hy ↦ indicator_of_mem hy _).continuousAt (hΩ.mem_nhds hx)).smul
        hg.continuousAt
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds fun hm ↦ hx (hsg hm)] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]


theorem integrable_of_bdd_indicator_open {σ : SignM n} {Ω : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) {f : Euc (Fin n) → ℝ} (hf : ContinuousOn f Ω) (M : ℝ)
    (hM : ∀ x ∈ Ω, |f x| ≤ M) : σ.Integrable (Ω.indicator f) :=
  Integrable.of_bound (measurable_indicator_of_continuousOn_open hΩ hf).aestronglyMeasurable
    (max M 0) (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ Ω
      · rw [Real.norm_eq_abs, indicator_of_mem hx]; exact (hM x hx).trans (le_max_left _ _)
      · simp [hx])

end Helpers


/-! ### 1. Canonical boundary-distance pairing, chain rule, and frontier concentration -/

section BoundaryDistPairing
variable {n : ℕ}

/-- Finite upper bound `sSup (frontierDist U '' closure U) + 1` (totalized to `1`) used to truncate
the boundary distance function on bounded sets `U`. -/
noncomputable def frontierDistBound (U : Set (Euc (Fin n))) : ℝ := by
  classical
  exact if U.Nonempty ∧ Bornology.IsBounded U then sSup (frontierDist U '' closure U) + 1 else 1

private lemma bddAbove_frontierDist_closure {U : Set (Euc (Fin n))} (hbdd : Bornology.IsBounded U) :
    BddAbove (frontierDist U '' closure U) :=
  ((lipschitzWith_frontierDist U).isBounded_image
    (Metric.isBounded_closure_iff.mpr hbdd)).bddAbove

theorem frontierDistBound_pos (U : Set (Euc (Fin n))) : 0 < frontierDistBound U := by
  classical
  dsimp [frontierDistBound]; split_ifs with h
  · have h0 : 0 ≤ frontierDist U h.1.some := by
      rw [frontierDist_def]; exact Metric.infDist_nonneg
    linarith [le_csSup (bddAbove_frontierDist_closure h.2)
      ⟨h.1.some, subset_closure h.1.some_mem, rfl⟩]
  · exact zero_lt_one

private lemma frontierDist_lt_frontierDistBound {U : Set (Euc (Fin n))}
    (hbdd : Bornology.IsBounded U) {x : Euc (Fin n)} (hx : x ∈ closure U) :
    frontierDist U x < frontierDistBound U := by
  classical
  have hcond : U.Nonempty ∧ Bornology.IsBounded U := ⟨closure_nonempty_iff.mp ⟨x, hx⟩, hbdd⟩
  dsimp [frontierDistBound]; rw [ite_eq_left hcond]
  linarith [le_csSup (bddAbove_frontierDist_closure hbdd) ⟨x, hx, rfl⟩]

/-- Globally bounded $1$-Lipschitz truncation `min (frontierDistBound U) (frontierDist U x)` of the
boundary distance function `frontierDist U`. -/
noncomputable def truncFrontierDist (U : Set (Euc (Fin n))) (x : Euc (Fin n)) : ℝ :=
  min (frontierDistBound U) (frontierDist U x)

theorem truncFrontierDist_mem_Icc (U : Set (Euc (Fin n))) (x : Euc (Fin n)) :
    truncFrontierDist U x ∈ Icc (0 : ℝ) (frontierDistBound U) :=
  ⟨le_min (frontierDistBound_pos U).le (by rw [frontierDist_def]; exact Metric.infDist_nonneg),
    min_le_left _ _⟩

theorem lipschitzWith_truncFrontierDist (U : Set (Euc (Fin n))) :
    LipschitzWith 1 (truncFrontierDist U) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact (abs_min_sub_min_le _ _ _).trans ((Real.dist_eq _ _).symm.trans_le
      (by simpa using (lipschitzWith_frontierDist U).dist_le_mul x y))

theorem isBoundedLipschitzOn_truncFrontierDist (S U : Set (Euc (Fin n))) :
    IsBoundedLipschitzOn S (truncFrontierDist U) :=
  isBoundedLipschitzOn_iff.mpr ⟨⟨frontierDistBound U, fun x _ ↦ by
    rw [abs_of_nonneg (truncFrontierDist_mem_Icc U x).1]
    exact (truncFrontierDist_mem_Icc U x).2⟩,
    ⟨1, (lipschitzWith_truncFrontierDist U).lipschitzOnWith⟩⟩

theorem truncFrontierDist_eq_of_mem_closure {U : Set (Euc (Fin n))}
    (hbdd : Bornology.IsBounded U) {x : Euc (Fin n)} (hx : x ∈ closure U) :
    truncFrontierDist U x = frontierDist U x :=
  min_eq_right (frontierDist_lt_frontierDistBound hbdd hx).le

/-- The Anzellotti pairing $(\overline{\nabla d_U \cdot \mathbf{F}}) \mathbin{\llcorner} U$ of a
vector measure `F` with the boundary distance $d_U = \mathrm{frontierDist}\,U$, defined without
assuming boundedness of `Ω` via truncation above $\sup_{\overline{U}} d_U$ and restriction to `U`.
-/
noncomputable def anzellottiPairingFrontierDist (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (U : Set (Euc (Fin n))) : SignM n := by
  classical
  exact if Bornology.IsBounded U then
    (anzellottiPairingLip Ω F (isBoundedLipschitzOn_truncFrontierDist Ω U)).restrict U
  else 0

theorem anzellottiPairingFrontierDist_eq_restrict_of_isBounded (Ω : Opens (Euc (Fin n)))
    (F : VecM n) {U : Set (Euc (Fin n))} (hbdd : Bornology.IsBounded U) :
    anzellottiPairingFrontierDist Ω F U =
      (anzellottiPairingLip Ω F (isBoundedLipschitzOn_truncFrontierDist Ω U)).restrict U := by
  unfold anzellottiPairingFrontierDist; rw [ite_eq_left hbdd]

@[simp] theorem anzellottiPairingFrontierDist_empty (Ω : Opens (Euc (Fin n))) (F : VecM n) :
    anzellottiPairingFrontierDist Ω F ∅ = 0 := by unfold anzellottiPairingFrontierDist; simp

/-- `anzellottiPairingFrontierDist Ω F U` is concentrated on `U` whenever `U` is Borel measurable.
-/
theorem isConcentratedOn_anzellottiPairingFrontierDist (Ω : Opens (Euc (Fin n))) (F : VecM n)
    {U : Set (Euc (Fin n))} (hU : MeasurableSet U) :
    IsConcentratedOn (anzellottiPairingFrontierDist Ω F U) U := by
  unfold anzellottiPairingFrontierDist; split_ifs
  · exact isConcentratedOn_restrict_self _ hU
  · exact isConcentratedOn_zero U

/-- Locality of `anzellottiPairingFrontierDist`: for any bounded open $U \subseteq \Omega$ and any
$u \in W^{1,\infty}(\Omega)$ whose canonical representative agrees with `frontierDist U` on $U$,
`anzellottiPairingFrontierDist Ω F U` coincides with `(anzellottiPairing Ω F u).restrict U`. -/
theorem anzellottiPairingFrontierDist_eq_restrict_of_eqOn (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n))))
    {u : TauCeti.W1p volume Ω ⊤} (heq : EqOn (w1pTopRep Ω u) (frontierDist U) U) :
    anzellottiPairingFrontierDist Ω F U = (anzellottiPairing Ω F u).restrict U := by
  unfold anzellottiPairingFrontierDist; rw [ite_eq_left hbdd, anzellottiPairingLip_def]
  refine anzellottiPairing_restrict_eq_of_eqOn Ω hF hU hUΩ fun x hx ↦ ?_
  rw [w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ (hUΩ hx),
    truncFrontierDist_eq_of_mem_closure hbdd (subset_closure hx), heq hx]

/-- When `frontierDist U` itself is bounded on `Ω` (in particular whenever `Ω` is bounded),
`anzellottiPairingFrontierDist Ω F U` equals `(anzellottiPairingLip Ω F hd).restrict U`. -/
theorem anzellottiPairingFrontierDist_eq_restrict_anzellottiPairingLip (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hbdd : Bornology.IsBounded U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n))))
    (hd : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) (frontierDist U)) :
    anzellottiPairingFrontierDist Ω F U = (anzellottiPairingLip Ω F hd).restrict U := by
  rw [anzellottiPairingLip_def]
  exact anzellottiPairingFrontierDist_eq_restrict_of_eqOn Ω hF hU hbdd hUΩ fun x hx ↦
    w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hd (hUΩ hx)

/-- Total-variation bound $|\overline{\nabla d_U \cdot \mathbf{F}} \mathbin{\llcorner} U| \le
|\mathbf{F}| \mathbin{\llcorner} U$. -/
theorem variation_anzellottiPairingFrontierDist_le (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : MeasurableSet U) :
    (anzellottiPairingFrontierDist Ω F U).variation ≤ F.variation.restrict U := by
  unfold anzellottiPairingFrontierDist; split_ifs
  · rw [VectorMeasure.variation_restrict hU]
    have hle := variation_anzellottiPairingLip_le Ω hF
      (isBoundedLipschitzOn_truncFrontierDist (Ω : Set _) U)
      (lipschitzWith_truncFrontierDist U).lipschitzOnWith
    rw [NNReal.coe_one, ENNReal.ofReal_one, one_smul] at hle
    exact Measure.restrict_mono subset_rfl hle
  · rw [VectorMeasure.variation_zero]; exact bot_le

/-- Composing a bounded Lipschitz function on `S` with a $C^1(\mathbb{R})$ function preserves
`IsBoundedLipschitzOn S`. -/
theorem IsBoundedLipschitzOn.comp_contDiff {S : Set (Euc (Fin n))} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {φ : Euc (Fin n) → ℝ} (hφ : IsBoundedLipschitzOn S φ) :
    IsBoundedLipschitzOn S (ψ ∘ φ) := by
  obtain ⟨M, _, hM⟩ := hφ.exists_nonneg_bound; obtain ⟨Kφ, hKφ⟩ := hφ.exists_lipschitzOnWith
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := -M) (b := M) |>.image hψ.continuous.norm).bddAbove
  obtain ⟨C₁, hC₁⟩ :=
    (isCompact_Icc (a := -M) (b := M) |>.image (hψ.continuous_deriv le_rfl).norm).bddAbove
  have hlip_ψ : LipschitzOnWith (Real.toNNReal C₁) ψ (Icc (-M) M) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun t _ ↦ hψ.differentiable one_ne_zero t)
      (fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
        exact (hC₁ ⟨t, ht, rfl⟩).trans (le_max_left _ _)) (convex_Icc (-M) M)
  refine isBoundedLipschitzOn_iff.mpr ⟨⟨C₀, fun x hx ↦
    (Real.norm_eq_abs _).symm.trans_le (hC₀ ⟨φ x, abs_le.mp (hM x hx), rfl⟩)⟩,
    ⟨Real.toNNReal C₁ * Kφ, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩⟩
  calc dist (ψ (φ x)) (ψ (φ y))
      ≤ Real.toNNReal C₁ * dist (φ x) (φ y) :=
        hlip_ψ.dist_le_mul (φ x) (abs_le.mp (hM x hx)) (φ y) (abs_le.mp (hM y hy))
    _ ≤ Real.toNNReal C₁ * (Kφ * dist x y) :=
        mul_le_mul_of_nonneg_left (hKφ.dist_le_mul x hx y hy) (Real.toNNReal C₁).coe_nonneg
    _ = ↑(Real.toNNReal C₁ * Kφ) * dist x y := by push_cast; ring

/-- **Chain rule for the Anzellotti pairing**: for $\psi \in C^1(\mathbb{R})$ and
$\varphi \in \mathrm{Lip}_{\mathrm{b}}(\Omega)$, $\overline{\nabla(\psi \circ \varphi) \cdot
\mathbf{F}} = (\mathbf{1}_\Omega (\psi' \circ \varphi))\,\overline{\nabla\varphi \cdot \mathbf{F}}$.
-/
private lemma tendsto_integral_smul_unif {E₁ E₂ : Type} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ)
    (hB : ‖B‖ ≤ 1) (μ : VectorMeasure (Euc (Fin n)) E₂) [IsFiniteMeasure μ.variation]
    {Ω K : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {f : ℝ → Euc (Fin n) → ℝ}
    {φ : Euc (Fin n) → ℝ} (hunif : TendstoUniformlyOn f φ (𝓝[>] 0) K)
    (hf_cont : ∀ {δ : ℝ}, 0 < δ → Continuous (f δ)) (hφ_cont : ContinuousOn φ Ω)
    {g : Euc (Fin n) → E₁} (hg_cont : Continuous g) (hcg : HasCompactSupport g)
    (hsg : tsupport g ⊆ K) :
    Tendsto (fun δ ↦ ∫ᵛ x, f δ x • g x ∂[B; μ]) (𝓝[>] 0)
      (𝓝 (∫ᵛ x, Ω.indicator φ x • g x ∂[B; μ])) := by
  obtain ⟨Mg, hMg⟩ := hg_cont.norm.bddAbove_range_of_hasCompactSupport hcg.norm
  have hf_int : μ.Integrable (fun x ↦ Ω.indicator φ x • g x) :=
    (continuous_indicator_mul hΩ hφ_cont hg_cont (hsg.trans hKΩ)).integrable_of_hasCompactSupport
      (hcg.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _))
  rw [Metric.tendsto_nhds]; intro ε hε
  let C : ℝ := (max Mg 0 + 1) * (μ.variation.real univ + 1); have hC : 0 < C := by positivity
  filter_upwards [self_mem_nhdsWithin,
    Metric.tendstoUniformlyOn_iff.mp hunif (ε / C) (div_pos hε hC)] with δ hδ hdist
  have hle := norm_integral_sub_le_const B hB μ (integrable_smul_cpt_right μ (hf_cont hδ)
    hg_cont hcg) hf_int (C := (ε / C) * (max Mg 0 + 1)) (by positivity) fun x ↦ by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport g
    · have hd := (hdist x (hsg hx)).le; rw [Real.dist_eq, abs_sub_comm] at hd
      rw [indicator_of_mem (hKΩ (hsg hx))]
      exact mul_le_mul hd ((hMg ⟨x, rfl⟩).trans ((le_max_left _ _).trans (by linarith)))
        (norm_nonneg _) (div_pos hε hC).le
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero]; positivity
  rw [dist_eq_norm]
  refine hle.trans_lt ?_
  calc (ε / C) * (max Mg 0 + 1) * μ.variation.real univ
      < (ε / C) * C := by
        dsimp [C]; rw [mul_assoc]; gcongr; linarith
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-- **Chain rule for the Anzellotti pairing**: for $\psi \in C^1(\mathbb{R})$ and
$\varphi \in \mathrm{Lip}_{\mathrm{b}}(\Omega)$, $\overline{\nabla(\psi \circ \varphi) \cdot
\mathbf{F}} = (\mathbf{1}_\Omega (\psi' \circ \varphi))\,\overline{\nabla\varphi \cdot \mathbf{F}}$.
-/
theorem anzellottiPairingLip_comp_contDiff (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {φ : Euc (Fin n) → ℝ} (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) :
    anzellottiPairingLip Ω F (hφ.comp_contDiff hψ) =
      signedSmul ((Ω : Set (Euc (Fin n))).indicator (deriv ψ ∘ φ))
        (anzellottiPairingLip Ω F hφ) := by
  let u := w1pTopOfBoundedLipschitz Ω hφ; let uψ := w1pTopOfBoundedLipschitz Ω (hφ.comp_contDiff hψ)
  let g_d : Euc (Fin n) → ℝ := (Ω : Set (Euc (Fin n))).indicator (deriv ψ ∘ φ)
  obtain ⟨M, _, hM⟩ := hφ.exists_nonneg_bound
  have hderiv_cont : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  obtain ⟨Cd, hCd⟩ := ((isCompact_Icc (a := -M) (b := M)).image hderiv_cont.norm).bddAbove
  obtain ⟨ρ, hρ⟩ := exists_isStandardMollifier (n := n)
  have hc1 : IsConcentratedOn (anzellottiPairingLip Ω F (hφ.comp_contDiff hψ)) (Ω : Set _) := by
    rw [anzellottiPairingLip_def]; exact isConcentratedOn_anzellottiPairing Ω F _
  have hc2 : IsConcentratedOn (anzellottiPairingLip Ω F hφ) (Ω : Set _) := by
    rw [anzellottiPairingLip_def]; exact isConcentratedOn_anzellottiPairing Ω F _
  refine signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq Ω.isOpen hc1
    (isConcentratedOn_signedSmul _ hc2) fun η hη hcη hsη ↦ ?_
  let K := tsupport η; have hK : IsCompact K := hcη.isCompact
  have hunif_φ : TendstoUniformlyOn (fun δ ↦ mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ) φ
      (𝓝[>] 0) K := (tendstoUniformlyOn_mollifyOn Ω.isOpen (continuousOn_w1pTopRep Ω u)
        (locallyIntegrable_w1pTopRep Ω u) hρ hK hsη).congr_right
        (fun x hx ↦ w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hφ (hsη hx))
  have hcomp_unif {f : ℝ → ℝ} (hf : Continuous f) :
      TendstoUniformlyOn (fun δ x ↦ f (mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ x))
        (f ∘ φ) (𝓝[>] 0) K := by
    have huc := (isCompact_Icc (a := -(M + 1)) (b := M + 1)).uniformContinuousOn_of_continuous
      hf.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨γ, hγ, hγ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_φ 1 zero_lt_one,
      Metric.tendstoUniformlyOn_iff.mp hunif_φ γ hγ] with δ h1 hδ x hxK
    have hd1 := (h1 x hxK).le; rw [Real.dist_eq] at hd1; have hm := abs_le.mp (hM x (hsη hxK))
    exact hγ_uc (φ x) ⟨by linarith, by linarith⟩ _ ⟨by linarith [abs_le.mp hd1],
      by linarith [abs_le.mp hd1]⟩ (hδ x hxK)
  have hts_grad : tsupport (gradient η) ⊆ K := closure_minimal
    (fun x hx ↦ by by_contra hx'; exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hx']))
    (isClosed_tsupport η)
  have hgrad_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
      ((hη.of_le (by simp)).continuous_fderiv one_ne_zero)
  have hcg_η : HasCompactSupport (gradient η) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hts_grad
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hsη
  have huδ_cd {δ : ℝ} (hδ : 0 < δ) :
      ContDiff ℝ 1 (mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ) :=
    (contDiff_mollifyOn Ω.isOpen.measurableSet (locallyIntegrable_w1pTopRep Ω u) hρ hδ).of_le
      (by simp)
  have hibp {δ : ℝ} (hδ : 0 < δ) :
      -∫ᵛ x, (ψ (mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ x)) • gradient η x ∂[innerSL ℝ; F] -
        ∫ᵛ x, η x * ψ (mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ x)
          ∂[mulRR; divMeasure (Ω : Set _) F] =
      ∫ᵛ x, (η x * deriv ψ (mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ x)) •
        gradient (mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ) x ∂[innerSL ℝ; F] := by
    let uδ := mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ
    have hdiv := integral_divMeasure_eq_neg_integral_gradient Ω.isOpen hF
      ((hη.of_le (by simp)).mul (hψ.comp (huδ_cd hδ))) hcη.mul_right
      (tsupport_mul_subset_left.trans hsη)
    have hgrad_prod : gradient (fun x ↦ η x * (ψ ∘ uδ) x) = fun x ↦
        ψ (uδ x) • gradient η x + (η x * deriv ψ (uδ x)) • gradient uδ x := funext fun x ↦ by
      have hfd := (((hη.of_le (by simp)).differentiable one_ne_zero x).hasFDerivAt.mul
        ((hψ.differentiable one_ne_zero (uδ x)).hasDerivAt.comp_hasFDerivAt x
          ((huδ_cd hδ).differentiable one_ne_zero x).hasFDerivAt)).fderiv
      change (InnerProductSpace.toDual ℝ (Euc (Fin n))).symm (fderiv ℝ (η * (ψ ∘ uδ)) x) = _
      rw [hfd, map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul,
        LinearIsometryEquiv.map_smul, smul_smul, add_comm]; rfl
    have hi1 : F.Integrable (fun x ↦ ψ (uδ x) • gradient η x) :=
      integrable_smul_cpt_right F (hψ.continuous.comp (huδ_cd hδ).continuous)
        hgrad_cont hcg_η
    have hi2 : F.Integrable (fun x ↦ (η x * deriv ψ (uδ x)) • gradient uδ x) :=
      integrable_smul_cpt_left F (hη.continuous.mul (hderiv_cont.comp (huδ_cd hδ).continuous))
        ((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
          ((huδ_cd hδ).continuous_fderiv one_ne_zero)) hcη.mul_right
    rw [hgrad_prod, VectorMeasure.integral_fun_add hi1 hi2] at hdiv
    change ∫ᵛ x, η x * ψ (uδ x) ∂[mulRR; divMeasure (Ω : Set _) F] =
      -(∫ᵛ x, ψ (uδ x) • gradient η x ∂[innerSL ℝ; F] +
        ∫ᵛ x, (η x * deriv ψ (uδ x)) • gradient uδ x ∂[innerSL ℝ; F]) at hdiv
    linarith
  have h_lhs_val : ∫ᵛ x, η x ∂[mulRR; anzellottiPairingLip Ω F (hφ.comp_contDiff hψ)] =
      -∫ᵛ x, ((Ω : Set _).indicator (ψ ∘ φ) x) • gradient η x ∂[innerSL ℝ; F] -
        ∫ᵛ x, η x * (Ω : Set _).indicator (ψ ∘ φ) x ∂[mulRR; divMeasure (Ω : Set _) F] := by
    rw [anzellottiPairingLip_def, anzellottiPairing_def,
      VectorMeasure.integral_sub_vectorMeasure (hη.continuous.integrable_of_hasCompactSupport hcη)
        (hη.continuous.integrable_of_hasCompactSupport hcη),
      integral_divMeasure_eq_neg_integral_gradient_smooth Ω.isOpen
        (isExtendedDivMeasure_w1pTop_smul Ω hF uψ) hη hcη hsη,
      integral_innerSL_smulVectorMeasure F (integrable_w1pTopRep F Ω uψ),
      integral_signedSmul (integrable_w1pTopRep _ Ω uψ),
      w1pTopRep_w1pTopOfBoundedLipschitz_eq_indicator]
  have ht1 := tendsto_integral_smul_unif (innerSL ℝ) norm_innerSL_le_one F Ω.isOpen hsη
    (hcomp_unif hψ.continuous) (fun hδ ↦ hψ.continuous.comp (huδ_cd hδ).continuous)
    (hψ.continuous.comp_continuousOn hφ.continuousOn) hgrad_cont hcg_η hts_grad
  have ht2 := tendsto_integral_smul_unif mulRR (by simp) (divMeasure (Ω : Set _) F) Ω.isOpen hsη
    (hcomp_unif hψ.continuous) (fun hδ ↦ hψ.continuous.comp (huδ_cd hδ).continuous)
    (hψ.continuous.comp_continuousOn hφ.continuousOn) hη.continuous hcη subset_rfl
  simp_rw [smul_eq_mul, mul_comm _ (η _)] at ht2
  have hηgd_cont : Continuous (fun x ↦ η x * g_d x) := by
    simpa [g_d, smul_eq_mul, mul_comm] using
      continuous_indicator_mul Ω.isOpen (hderiv_cont.comp_continuousOn hφ.continuousOn)
        hη.continuous hsη
  have ht_anz := tendsto_integral_mollified_gradient_anzellottiPairing Ω hF u hρ
    hηgd_cont hcη.mul_right (tsupport_mul_subset_left.trans hsη)
  have hg_int : (anzellottiPairingLip Ω F hφ).Integrable g_d :=
    integrable_of_bdd_indicator_open Ω.isOpen (hderiv_cont.comp_continuousOn hφ.continuousOn) Cd
      fun x hx ↦ (Real.norm_eq_abs _).symm.trans_le (hCd ⟨φ x, abs_le.mp (hM x hx), rfl⟩)
  rw [← anzellottiPairingLip_def, ← integral_signedSmul hg_int] at ht_anz
  obtain ⟨Mη, hMη⟩ := hη.continuous.norm.bddAbove_range_of_hasCompactSupport hcη.norm
  have ht_diff : Tendsto (fun δ ↦
      ∫ᵛ x, (η x * deriv ψ (mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ x)) •
          gradient (mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ) x ∂[innerSL ℝ; F] -
        ∫ᵛ x, (η x * g_d x) •
          gradient (mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ) x ∂[innerSL ℝ; F])
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let D : ℝ := (max Mη 0 + 1) * (‖TauCeti.W1p.gradient u‖ + 1) * (F.variation.real univ + 1)
    have hD : 0 < D := by positivity
    filter_upwards [Ioo_mem_nhdsGT hr, Metric.tendstoUniformlyOn_iff.mp
      (hcomp_unif hderiv_cont) (ε / D) (div_pos hε hD)] with δ hδ hdψ
    let uδ := mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ
    have hguδ : Continuous (gradient uδ) :=
      (InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
        ((huδ_cd hδ.1).continuous_fderiv one_ne_zero)
    have hle := norm_integral_sub_le_const (innerSL ℝ) norm_innerSL_le_one F
      (integrable_smul_cpt_left F (hη.continuous.mul (hderiv_cont.comp (huδ_cd hδ.1).continuous))
        hguδ hcη.mul_right)
      (integrable_smul_cpt_left F hηgd_cont hguδ hcη.mul_right)
      (C := (ε / D) * (max Mη 0 + 1) * (‖TauCeti.W1p.gradient u‖ + 1)) (by positivity) fun x ↦ by
      rw [← sub_smul]
      change ‖(η x * deriv ψ (uδ x) - η x * g_d x) • gradient uδ x‖ ≤ _
      rw [← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul]
      by_cases hxK : x ∈ K
      · have hcb : closedBall x δ ⊆ (Ω : Set _) := fun y hy ↦
          hrΩ (mem_cthickening_of_dist_le y x r K hxK ((mem_closedBall.mp hy).trans hδ.2.le))
        have hd := (hdψ x hxK).le; rw [Real.dist_eq, abs_sub_comm] at hd
        rw [show g_d x = deriv ψ (φ x) from indicator_of_mem (hsη hxK) _]
        calc |η x| * |deriv ψ (uδ x) - deriv ψ (φ x)| * ‖gradient uδ x‖
            ≤ (max Mη 0 + 1) * (ε / D) * (‖TauCeti.W1p.gradient u‖ + 1) :=
              mul_le_mul (mul_le_mul ((Real.norm_eq_abs _).symm.trans_le
                ((hMη ⟨x, rfl⟩).trans ((le_max_left _ _).trans (by linarith))))
                hd (abs_nonneg _) (by positivity))
                ((norm_gradient_mollifyOn_w1pTopRep_le Ω u hρ hδ.1 hcb).trans (by linarith))
                (norm_nonneg _) (by positivity)
          _ = (ε / D) * (max Mη 0 + 1) * (‖TauCeti.W1p.gradient u‖ + 1) := by ring
      · rw [image_eq_zero_of_notMem_tsupport hxK, abs_zero, zero_mul, zero_mul]; positivity
    rw [dist_zero_right]
    refine hle.trans_lt ?_
    calc (ε / D) * (max Mη 0 + 1) * (‖TauCeti.W1p.gradient u‖ + 1) * F.variation.real univ
        < (ε / D) * D := by dsimp [D]; rw [mul_assoc (ε / D), mul_assoc (ε / D)]; gcongr; linarith
      _ = ε := div_mul_cancel₀ ε hD.ne'
  have ht_lhs : Tendsto (fun δ ↦
      -∫ᵛ x, (ψ (mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ x)) • gradient η x ∂[innerSL ℝ; F] -
        ∫ᵛ x, η x * ψ (mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ x)
          ∂[mulRR; divMeasure (Ω : Set _) F]) (𝓝[>] 0)
      (𝓝 (∫ᵛ x, η x ∂[mulRR; anzellottiPairingLip Ω F (hφ.comp_contDiff hψ)])) := by
    rw [h_lhs_val]; exact ht1.neg.sub ht2
  have ht_sum : Tendsto (fun δ ↦ ∫ᵛ x, (η x * deriv ψ (mollifyOn (Ω : Set _) (w1pTopRep Ω u)
      ρ δ x)) • gradient (mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ) x ∂[innerSL ℝ; F])
      (𝓝[>] 0) (𝓝 (∫ᵛ x, η x ∂[mulRR; signedSmul g_d (anzellottiPairingLip Ω F hφ)])) := by
    simpa only [zero_add, sub_add_cancel] using ht_diff.add ht_anz
  exact tendsto_nhds_unique ht_lhs (ht_sum.congr' (eventually_nhdsWithin_of_forall fun _ hδ ↦
    (hibp hδ).symm))

/-- Any normal trace measure `ν` of a Borel set $E \Subset \Omega$ is concentrated on `frontier E`
(Lemma 2.14, `\label{soporte}`). -/
theorem isConcentratedOn_frontier_of_hasNormalTraceMeasure (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {E : Set (Euc (Fin n))}
    (hE : MeasurableSet E) (hEΩ : IsCompactlyContained E (Ω : Set (Euc (Fin n)))) {ν : SignM n}
    (hν : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F E ν) :
    IsConcentratedOn ν (frontier E) := by
  obtain ⟨hν_conc, hν_eq⟩ := hasNormalTraceMeasure_iff.mp hν
  let W : Set (Euc (Fin n)) := (Ω : Set (Euc (Fin n))) \ frontier E
  have hWo : IsOpen W := Ω.isOpen.sdiff isClosed_frontier
  have hres0 : ν.restrict W = 0 :=
    signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hWo
      (isConcentratedOn_restrict_self ν hWo.measurableSet) (isConcentratedOn_zero W)
      fun φ hφ hcφ hsφ ↦ by
        have hcompl : ∫ᵛ x in Wᶜ, φ x ∂[mulRR; ν] = 0 :=
          VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
            image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsφ hm)
        have hadd := VectorMeasure.setIntegral_add_compl (μ := ν) (B := mulRR) hWo.measurableSet
          (hφ.continuous.integrable_of_hasCompactSupport hcφ)
        rw [hcompl, add_zero] at hadd
        rw [hadd, VectorMeasure.integral_zero_vectorMeasure,
          ← hν_eq φ (hφ.of_le (by simp)) hcφ (hsφ.trans sdiff_subset)]
        exact normalTraceC1_eq_zero_of_disjoint_tsupport_frontier Ω hF hE hEΩ
          (hφ.of_le (by simp)) hcφ (hsφ.trans sdiff_subset)
          (disjoint_left.mpr fun _ hm hfr ↦ (hsφ hm).2 hfr)
  have hW_var : ν.variation W = 0 := by
    simpa [VectorMeasure.variation_restrict hWo.measurableSet] using
      congrArg (fun τ : SignM n ↦ τ.variation univ) hres0
  rw [isConcentratedOn_iff]
  refine measure_mono_null (fun x hx ↦ ?_)
    (measure_union_null hW_var (isConcentratedOn_iff.mp hν_conc))
  exact (em (x ∈ (Ω : Set (Euc (Fin n))))).elim (fun hxΩ ↦ Or.inl ⟨hxΩ, hx⟩) Or.inr

private lemma tendsto_signedMeasure_parallelSet_nhdsGT (σ : SignM n) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Tendsto (fun s : ℝ ↦ σ (parallelSet U s)) (𝓝[>] t₀) (𝓝 (σ (parallelSet U t₀))) := by
  rw [tendsto_iff_seq_tendsto]; intro s hs_tend
  obtain ⟨hs_lim, hs_gt_ev⟩ := tendsto_nhdsWithin_iff.mp hs_tend
  have heval (r : ℝ) : σ (parallelSet U r) =
      ∫ᵛ x, (parallelSet U r).indicator (fun _ ↦ (1 : ℝ)) x ∂[mulRR; σ] := by
    rw [VectorMeasure.integral_indicator_const (1 : ℝ) (isOpen_parallelSet hU r).measurableSet,
      mul_apply', one_mul]
  change Tendsto (fun k ↦ σ (parallelSet U (s k))) atTop (𝓝 (σ (parallelSet U t₀)))
  simp_rw [heval]
  refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ ((measurable_const : Measurable fun _ : Euc (Fin n) ↦ (1 : ℝ)).indicator
      (isOpen_parallelSet hU (s k)).measurableSet).aestronglyMeasurable) (integrable_const 1)
    (fun k ↦ ae_of_all _ fun x ↦ by by_cases hx : x ∈ parallelSet U (s k) <;> simp [hx])
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ parallelSet U t₀
  · have hex_r : ∃ r > t₀, x ∈ parallelSet U r := by
      rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
      · rw [parallelSet_zero, ← biUnion_parallelSet_pos hU, mem_iUnion₂] at hx
        obtain ⟨r, hr, hxr⟩ := hx; exact ⟨r, hr, hxr⟩
      · rw [parallelSet_of_pos U ht₀_pos] at hx
        obtain ⟨d, _, hd_lt, hd_gt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx.2
        have hd_pos : 0 < d :=
          ht₀_pos.trans ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht₀).mp hd_lt)
        refine ⟨d, (ENNReal.ofReal_lt_ofReal_iff hd_pos).mp hd_lt, ?_⟩
        rw [parallelSet_of_pos U hd_pos]; exact ⟨hx.1, hd_gt⟩
    obtain ⟨r, hr_gt, hxr⟩ := hex_r
    rw [indicator_of_mem hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp hs_lim).2 r hr_gt] with k hk
    rw [indicator_of_mem (parallelSet_antitone U hk.le hxr)]
  · rw [indicator_of_notMem hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs_gt_ev] with k (hgt : t₀ < s k)
    rw [indicator_of_notMem fun hxk ↦ hx (parallelSet_antitone U hgt.le hxk)]

/-- Right-continuity of `t ↦ normalTraceW1Infty Ω F (parallelSet U t) u` on `[0, ∞)` (`t → t₀+`).
-/
theorem tendsto_normalTraceW1Infty_parallelSet_nhdsGT (Ω : Opens (Euc (Fin n))) (F : VecM n)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (u : TauCeti.W1p volume Ω ⊤) :
    Tendsto (fun t : ℝ ↦ normalTraceW1Infty Ω F (parallelSet U t) u) (𝓝[>] t₀)
      (𝓝 (normalTraceW1Infty Ω F (parallelSet U t₀) u)) := by
  simp_rw [normalTraceW1Infty_def]; exact (tendsto_signedMeasure_parallelSet_nhdsGT _ hU ht₀).neg

/-- Right-hand limit of parallel-set normal traces at `0`: as `t → 0+`,
`normalTraceW1Infty Ω F (parallelSet U t) u` converges to `normalTraceW1Infty Ω F U u`. -/
theorem tendsto_normalTraceW1Infty_parallelSet (Ω : Opens (Euc (Fin n))) (F : VecM n)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (u : TauCeti.W1p volume Ω ⊤) :
    Tendsto (fun t : ℝ ↦ normalTraceW1Infty Ω F (parallelSet U t) u) (𝓝[>] 0)
      (𝓝 (normalTraceW1Infty Ω F U u)) := by
  simpa using tendsto_normalTraceW1Infty_parallelSet_nhdsGT Ω F hU le_rfl u



theorem anzellottiPairingFrontierDist_eq_zero_of_frontier_eq_empty
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n))))
    (hfr : frontier U = ∅) : anzellottiPairingFrontierDist Ω F U = 0 := by
  by_cases hbdd : Bornology.IsBounded U
  · have hfd := anzellottiPairingFrontierDist_eq_restrict_of_eqOn Ω hF hU hbdd hUΩ
      (u := w1pTopConst Ω 0) fun x hxU ↦ by
        rw [w1pTopRep_w1pTopConst, indicator_of_mem (hUΩ hxU), frontierDist_def, hfr]; simp
    rw [hfd, anzellottiPairing_w1pTopConst Ω hF 0, VectorMeasure.restrict_zero]
  · unfold anzellottiPairingFrontierDist; rw [ite_eq_right hbdd]

private lemma isLevelSetDisintegration_zero (U : Set (Euc (Fin n))) :
    IsLevelSetDisintegration U 0 0 (fun _ ↦ 0) :=
  isLevelSetDisintegration_iff.mpr ⟨isMeasureConcentratedOn_zero _, inferInstance,
    fun _ _ ↦ measurable_const, fun _ _ ↦ measurable_const, fun _ _ _ ↦ measurable_const,
    fun _ _ ↦ isConcentratedOn_zero _, by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Existence of a level-set disintegration of `anzellottiPairingFrontierDist Ω F U` for any open
set $U \subseteq \Omega$. -/
theorem exists_isLevelSetDisintegration_anzellottiPairingFrontierDist
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) :
    ∃ (τ : Measure ℝ) (μSlice : ℝ → SignM n),
      IsLevelSetDisintegration U (anzellottiPairingFrontierDist Ω F U) τ μSlice := by
  rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
  · rw [anzellottiPairingFrontierDist_eq_zero_of_frontier_eq_empty Ω hF hU hUΩ hfr_emp]
    exact ⟨0, fun _ ↦ 0, isLevelSetDisintegration_zero U⟩
  · have hU_ne : U.Nonempty := by rw [nonempty_iff_ne_empty]; rintro rfl; simp at hfr
    have hU_univ : U ≠ Set.univ := by rintro rfl; simp at hfr
    exact exists_isLevelSetDisintegration hU hU_ne hU_univ _
      (isConcentratedOn_anzellottiPairingFrontierDist Ω F hU.measurableSet)

/-- Canonical parallel-set normal-trace measure family $(\mathbf{F} \cdot \nu)_{\partial U^t} :=
(D_{\mathcal{L}^1}\tau)(t)\,\mu_t$ from Theorem 3.3 (`\label{eq:trace_equals_disint}`, `main.tex`
line 1503). -/
noncomputable def parallelTraceMeasure (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (U : Set (Euc (Fin n))) (t : ℝ) : SignM n := by
  classical
  exact if h : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F ∧ IsOpen U ∧
      U ⊆ (Ω : Set (Euc (Fin n))) then
    if 0 < t then
      let dis := exists_isLevelSetDisintegration_anzellottiPairingFrontierDist Ω h.1 h.2.1 h.2.2
      (dis.choose.rnDeriv volume t).toReal • dis.choose_spec.choose t
    else 0
  else 0

theorem parallelTraceMeasure_eq_smul (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {t : ℝ} (ht : 0 < t) :
    let dis := exists_isLevelSetDisintegration_anzellottiPairingFrontierDist Ω hF hU hUΩ
    parallelTraceMeasure Ω F U t =
      (dis.choose.rnDeriv volume t).toReal • dis.choose_spec.choose t := by
  have hcond : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F ∧ IsOpen U ∧
      U ⊆ (Ω : Set (Euc (Fin n))) := ⟨hF, hU, hUΩ⟩
  unfold parallelTraceMeasure; rw [dite_eq_left hcond, ite_eq_left ht]

end BoundaryDistPairing

end Papers.arxiv_2410_09214
