module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Pasupathi, "Box dimension of fractal
   functions on attractors", arXiv:2410.03144 (v1), https://arxiv.org/abs/2410.03144. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03144.FractalInterpolationCases
public import Papers.arxiv_2410_03144.UpperBoxBound
public import Papers.arxiv_2410_03144.CollinearHeightBounds

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Box-Dimension Bounds on Rectangular Grids (Theorem 4.2 and Corollary 4.1)

This module formalizes Theorem 4.2 (`\label{2301t1}`) and Corollary 4.1 (`\label{3001cor1}`) of
R. Pasupathi, *"Box dimension of fractal functions on attractors"* (`arXiv:2410.03144v1`), under
standard Lean axioms, together with a concrete joint-satisfiability instantiation on
`unitSquareGrid`.

## Main declarations

- `Papers.«arxiv-2410.03144».cubeMinCoordRatio`,
  `Papers.«arxiv-2410.03144».cubeLambdaZero`,
  `Papers.«arxiv-2410.03144».cubeIFSContractRatio`: minimum coordinate contraction ratio
  $\rho_0 = \min_{u, j} r_{u, j}$, reciprocal minimum ratio $\Lambda_0 = \rho_0^{-1}$, and branch
  Euclidean contraction ratios $r_i = \max_u r_{u, i_u}$ on rectangular grid partitions.
- `Papers.«arxiv-2410.03144».lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_affineCoord`,
  `Papers.«arxiv-2410.03144».lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_concaveCoord`,
  `Papers.«arxiv-2410.03144».lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_convexCoord`,
  `Papers.«arxiv-2410.03144».lowerBoxDim_cubeBox_fractalInterpFun_ge_of_noncollinear_affineCoord`,
  `Papers.«arxiv-2410.03144».lowerBoxDim_cubeBox_fractalInterpFun_ge_of_noncollinear_concaveCoord`,
  `Papers.«arxiv-2410.03144».lowerBoxDim_cubeBox_fractalInterpFun_ge_of_noncollinear_convexCoord`:
  Theorem 4.2 (`\label{2301t1}`) lower box-dimension bounds on $m$-dimensional boxes
  $K = \prod_{u=1}^m [x_{u,0}, x_{u,n_u}]$ via the $3^m$ sub-box overlap bound.
- `Papers.«arxiv-2410.03144».boxDimBounds_cubeBox_fifGraph_of_le`,
  `Papers.«arxiv-2410.03144».boxDimBounds_cubeBox_fifGraph_of_gt`,
  `Papers.«arxiv-2410.03144».hasBoxDim_uniformCubeGrid_fifGraph_of_gt`,
  `Papers.«arxiv-2410.03144».hasBoxDim_uniformCubeGrid_fifGraph_of_le_one`,
  `Papers.«arxiv-2410.03144».boxDimBounds_cubeBox_fractalInterpFun_of_le`,
  `Papers.«arxiv-2410.03144».boxDimBounds_cubeBox_fractalInterpFun_of_gt`,
  `Papers.«arxiv-2410.03144».hasBoxDim_uniformCubeGrid_fractalInterpFun_of_gt`,
  `Papers.«arxiv-2410.03144».hasBoxDim_uniformCubeGrid_fractalInterpFun_of_le_one`:
  Corollary 4.1 (`\label{3001cor1}`) two-sided box-dimension bounds and exact box dimension on
  equally spaced grids.
- `Papers.«arxiv-2410.03144».exists_unitSquareGrid_fif_hasBoxDim`: concrete non-degenerate
  joint-satisfiability instantiation on `unitSquareGrid`.

## Source correspondence

- `arXiv:2410.03144v1`, Section 4, Theorem 4.2 (`\label{2301t1}`, `boxdimfifa.tex`, lines 460–485):
  `cubeMinCoordRatio`, `cubeLambdaZero`,
  `lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_affineCoord`,
  `lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_concaveCoord`,
  `lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_convexCoord`,
  `lowerBoxDim_cubeBox_fractalInterpFun_ge_of_noncollinear_affineCoord`,
  `lowerBoxDim_cubeBox_fractalInterpFun_ge_of_noncollinear_concaveCoord`,
  `lowerBoxDim_cubeBox_fractalInterpFun_ge_of_noncollinear_convexCoord`.
- `arXiv:2410.03144v1`, Section 4, Corollary 4.1 (`\label{3001cor1}`, `boxdimfifa.tex`,
  lines 486–505): `cubeIFSContractRatio`, `boxDimBounds_cubeBox_fifGraph_of_le`,
  `boxDimBounds_cubeBox_fifGraph_of_gt`, `hasBoxDim_uniformCubeGrid_fifGraph_of_gt`,
  `hasBoxDim_uniformCubeGrid_fifGraph_of_le_one`, and `fractalInterpFun` specializations.

-/

public section

namespace Papers.arxiv_2410_03144

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped CubeGridScopes ENNReal NNReal Topology

/-! ### Common Analytic Lower-Bound and Exact Box-Dimension Helpers -/

section AnalyticHelpers

lemma sum_wordsOfLengthFinset_wordProd {ι : Type*} [Fintype ι] (f : ι → ℝ) (k : ℕ) :
    ∑ w ∈ Dynamics.wordsOfLengthFinset ι k, Dynamics.wordProd f w = (∑ i : ι, f i) ^ k := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    induction k with
    | zero => simp [Dynamics.wordsOfLengthFinset_zero]
    | succ k ih =>
      have hsucc : ∑ w ∈ Dynamics.wordsOfLengthFinset ι (k + 1), Dynamics.wordProd f w =
          ∑ i : ι, ∑ u ∈ Dynamics.wordsOfLengthFinset ι k, Dynamics.wordProd f (i :: u) := by
        rw [show (∑ i : ι, ∑ u ∈ Dynamics.wordsOfLengthFinset ι k, Dynamics.wordProd f (i :: u)) =
            ∑ p ∈ (Finset.univ : Finset ι) ×ˢ Dynamics.wordsOfLengthFinset ι k,
              Dynamics.wordProd f (p.1 :: p.2) from (Finset.sum_product' _ _ _).symm]
        refine Finset.sum_nbij'
          (fun w ↦ match w with | [] => (i₀, []) | i :: u => (i, u))
          (fun p ↦ p.1 :: p.2) ?_ ?_ ?_ ?_ ?_
        · rintro (_ | ⟨i, u⟩) hw
          · simp at hw
          · simp only [Finset.mem_product, Finset.mem_univ, true_and,
              Dynamics.mem_wordsOfLengthFinset_iff] at hw ⊢
            exact Nat.succ.inj hw
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_univ, true_and,
            Dynamics.mem_wordsOfLengthFinset_iff] at hp ⊢
          simp [hp]
        · rintro (_ | ⟨i, u⟩) hw; · simp at hw
          rfl
        · rintro ⟨i, u⟩ _; rfl
        · rintro (_ | ⟨i, u⟩) hw; · simp at hw
          rfl
      rw [hsucc, pow_succ']
      simp only [Dynamics.wordProd_cons, ← Finset.mul_sum, ih, ← Finset.sum_mul]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    cases k with
    | zero => simp [Dynamics.wordsOfLengthFinset_zero]
    | succ k =>
      have hemp : Dynamics.wordsOfLengthFinset ι (k + 1) = ∅ := by
        ext (_ | ⟨i, _⟩)
        · simp
        · exact isEmptyElim i
      simp [hemp]

private lemma tendsto_affine_ratio_atTop (a b c d : ℝ) (hd : 0 < d) :
    Tendsto (fun k : ℕ ↦ (a + (k : ℝ) * b) / (c + (k : ℝ) * d)) atTop (𝓝 (b / d)) := by
  have hnum : Tendsto (fun k : ℕ ↦ a * ((k : ℝ))⁻¹ + b) atTop (𝓝 b) := by
    simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul a).add
      tendsto_const_nhds
  have hden : Tendsto (fun k : ℕ ↦ c * ((k : ℝ))⁻¹ + d) atTop (𝓝 d) := by
    simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c).add
      tendsto_const_nhds
  refine (hnum.div hden hd.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  calc (a * (k : ℝ)⁻¹ + b) / (c * (k : ℝ)⁻¹ + d)
      = ((a * (k : ℝ)⁻¹ + b) * (k : ℝ)) / ((c * (k : ℝ)⁻¹ + d) * (k : ℝ)) :=
          (mul_div_mul_right _ _ hk_ne).symm
    _ = (a + (k : ℝ) * b) / (c + (k : ℝ) * d) := by
          congr 1 <;> [rw [add_mul, mul_assoc, inv_mul_cancel₀ hk_ne, mul_one, mul_comm];
            rw [add_mul, mul_assoc, inv_mul_cancel₀ hk_ne, mul_one, mul_comm]]

lemma ofReal_one_add_logb_le_lowerBoxDim_of_pow_bound {d : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF_ne : F.Nonempty) (hF_bdd : Bornology.IsBounded F)
    {c Λ₀ γ C₁ : ℝ} (hc : 0 < c) (hΛ₀ : 1 < Λ₀) (hγ : 0 < γ) (hC₁ : 0 < C₁)
    (hbound : ∀ k : ℕ, C₁ * Λ₀ ^ k * γ ^ k ≤
      (axisBoxCoverNumber (c * (Λ₀⁻¹) ^ k) F : ℝ)) :
    ENNReal.ofReal (1 + Real.logb Λ₀ γ) ≤ Metric.lowerBoxDim F := by
  have hΛ₀_pos : 0 < Λ₀ := zero_lt_one.trans hΛ₀
  have hρ₀ : 0 < Λ₀⁻¹ := inv_pos.mpr hΛ₀_pos
  have hρ₁ : Λ₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hΛ₀
  have hlogΛ₀ : 0 < Real.log Λ₀ := Real.log_pos hΛ₀
  rw [lowerBoxDim_eq_liminf_axisBoxCoverNumber_pow hF_ne hF_bdd hc hρ₀ hρ₁]
  let h : ℕ → ℝ := fun k ↦
    (Real.log C₁ + (k : ℝ) * (Real.log Λ₀ + Real.log γ)) / (-Real.log c + (k : ℝ) * Real.log Λ₀)
  have hh_lim : Tendsto h atTop (𝓝 (1 + Real.logb Λ₀ γ)) := by
    have hlim := tendsto_affine_ratio_atTop (Real.log C₁) (Real.log Λ₀ + Real.log γ)
      (-Real.log c) (Real.log Λ₀) hlogΛ₀
    have heq : (Real.log Λ₀ + Real.log γ) / Real.log Λ₀ = 1 + Real.logb Λ₀ γ := by
      rw [add_div, div_self hlogΛ₀.ne', Real.logb]
    rwa [heq] at hlim
  have hh_enn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (h k)) atTop
      (𝓝 (ENNReal.ofReal (1 + Real.logb Λ₀ γ))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hh_lim
  have hev : (fun k : ℕ ↦ ENNReal.ofReal (h k)) ≤ᶠ[atTop]
      fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (axisBoxCoverNumber (c * (Λ₀⁻¹) ^ k) F : ℝ) /
          Real.log (1 / (c * (Λ₀⁻¹) ^ k))) := by
    have htend0 : Tendsto (fun k : ℕ ↦ c * (Λ₀⁻¹) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁).const_mul c
    filter_upwards [htend0.eventually (gt_mem_nhds zero_lt_one)] with k hlt1
    have hδk : 0 < c * (Λ₀⁻¹) ^ k := mul_pos hc (pow_pos hρ₀ k)
    have hden_pos : 0 < Real.log (1 / (c * (Λ₀⁻¹) ^ k)) := by
      rw [one_div, Real.log_inv]
      exact neg_pos.mpr (Real.log_neg hδk hlt1)
    have hden_eq : Real.log (1 / (c * (Λ₀⁻¹) ^ k)) = -Real.log c + (k : ℝ) * Real.log Λ₀ := by
      rw [one_div, Real.log_inv, Real.log_mul hc.ne' (pow_ne_zero k hρ₀.ne'), Real.log_pow,
        Real.log_inv]
      ring
    have hNk_pos : (0 : ℝ) < (axisBoxCoverNumber (c * (Λ₀⁻¹) ^ k) F : ℝ) := by
      exact_mod_cast axisBoxCoverNumber_pos hδk hF_ne hF_bdd
    have hnum_le : Real.log C₁ + (k : ℝ) * (Real.log Λ₀ + Real.log γ) ≤
        Real.log (axisBoxCoverNumber (c * (Λ₀⁻¹) ^ k) F : ℝ) := by
      have hlog := Real.log_le_log (by positivity) (hbound k)
      rw [Real.log_mul (mul_pos hC₁ (pow_pos hΛ₀_pos k)).ne' (pow_pos hγ k).ne',
        Real.log_mul hC₁.ne' (pow_pos hΛ₀_pos k).ne', Real.log_pow, Real.log_pow] at hlog
      linarith
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [h]
    rw [← hden_eq]
    exact div_le_div_of_nonneg_right hnum_le hden_pos.le
  exact hh_enn.liminf_eq ▸ liminf_le_liminf hev

lemma oscOnPiece_le_card_mul_of_axisBoxCover {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hK_conn : IsConnected K)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, MapsTo (l i) K K)
    {fStar : C(K, ℝ)} {δ : ℝ} (hδ : 0 < δ)
    {C : Finset (Fin (m + 1) → ℝ)}
    (hC_cov : graphSpaceIsometryEquiv m '' graphOf fStar ⊆ ⋃ a ∈ C, axisBox a δ)
    (w : Dynamics.Word ι) :
    oscOnPiece K l w fStar ≤
      ((@Finset.filter (Fin (m + 1) → ℝ)
        (fun a ↦ ∃ x ∈ ifsCellSub K l w,
          ∀ j : Fin m, x.1 j ∈ Icc (a j.castSucc) (a j.castSucc + δ))
        (Classical.decPred _) C).card : ℝ) * δ := by
  classical
  let Cw := @Finset.filter (Fin (m + 1) → ℝ)
    (fun a ↦ ∃ x ∈ ifsCellSub K l w,
      ∀ j : Fin m, x.1 j ∈ Icc (a j.castSucc) (a j.castSucc + δ))
    (Classical.decPred _) C
  rcases exists_mem_ifsCellSub_oscOnPiece_eq hK hK_ne hlc hlK w fStar.continuous with
    ⟨xmin, hxmin, xmax, hxmax, _, _, hosc⟩
  have hcell_eq : ifsCellSub K l w = Set.range (wordMapSub hlK w) := by
    ext x
    rw [mem_ifsCellSub_iff_exists_wordMap, Set.mem_range]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext hy.symm⟩,
      fun ⟨y, hy⟩ ↦ ⟨y, congr_arg Subtype.val hy.symm⟩⟩
  have hconn_slice : IsConnected (ifsCellSub K l w) := by
    have : Nonempty K := hK_ne.to_subtype
    have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK_conn
    rw [hcell_eq]
    exact isConnected_range (((Dynamics.continuous_wordMap hlc w).comp
      continuous_subtype_val).subtype_mk _)
  have hconn_img : IsConnected (fStar '' ifsCellSub K l w) :=
    hconn_slice.image fStar fStar.continuous.continuousOn
  have hIcc_sub : Icc (fStar xmin) (fStar xmax) ⊆
      ⋃ a ∈ Cw, Icc (a (Fin.last m)) (a (Fin.last m) + δ) := by
    intro z hz
    have hz_img : z ∈ fStar '' ifsCellSub K l w :=
      hconn_img.Icc_subset (mem_image_of_mem fStar hxmin) (mem_image_of_mem fStar hxmax) hz
    rcases hz_img with ⟨x, hxw, rfl⟩
    have hgx : graphSpaceIsometryEquiv m (WithLp.toLp 2 (x.1, fStar x)) ∈
        graphSpaceIsometryEquiv m '' graphOf fStar :=
      mem_image_of_mem _ (toLp_mem_graphOf fStar x)
    rcases mem_iUnion₂.mp (hC_cov hgx) with ⟨a, haC, hbox⟩
    have haCw : a ∈ Cw := by
      refine Finset.mem_filter.mpr ⟨haC, x, hxw, fun j ↦ ?_⟩
      have hb := (mem_axisBox_iff (a := a)).mp hbox j.castSucc
      simpa using hb
    refine mem_iUnion₂.mpr ⟨a, haCw, ?_⟩
    have hb := (mem_axisBox_iff (a := a)).mp hbox (Fin.last m)
    simpa using hb
  have hvol : MeasureTheory.volume (Icc (fStar xmin) (fStar xmax)) ≤
      MeasureTheory.volume (⋃ a ∈ Cw, Icc (a (Fin.last m)) (a (Fin.last m) + δ)) :=
    measure_mono hIcc_sub
  have hvol_rhs : MeasureTheory.volume (⋃ a ∈ Cw, Icc (a (Fin.last m)) (a (Fin.last m) + δ)) ≤
      ENNReal.ofReal ((Cw.card : ℝ) * δ) := by
    calc MeasureTheory.volume (⋃ a ∈ Cw, Icc (a (Fin.last m)) (a (Fin.last m) + δ))
        ≤ ∑ a ∈ Cw, MeasureTheory.volume (Icc (a (Fin.last m)) (a (Fin.last m) + δ)) :=
          measure_biUnion_finset_le Cw _
      _ = ∑ _a ∈ Cw, ENNReal.ofReal δ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Real.volume_Icc]
          ring_nf
      _ = (Cw.card : ℝ≥0∞) * ENNReal.ofReal δ := by simp
      _ = ENNReal.ofReal ((Cw.card : ℝ) * δ) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [Real.volume_Icc] at hvol
  have hle_enn : ENNReal.ofReal (fStar xmax - fStar xmin) ≤ ENNReal.ofReal ((Cw.card : ℝ) * δ) :=
    hvol.trans hvol_rhs
  rw [hosc]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hδ.le)).mp hle_enn

lemma hasBoxDim_of_lower_le_upper {X : Type*} [PseudoMetricSpace X] {F : Set X} {d : ℝ}
    (hd : 0 ≤ d) (hlow : ENNReal.ofReal d ≤ Metric.lowerBoxDim F)
    (hlu : Metric.lowerBoxDim F ≤ Metric.upperBoxDim F)
    (hup : Metric.upperBoxDim F ≤ ENNReal.ofReal d) :
    HasBoxDim F d ∧ boxDim F = d := by
  have hbd : HasBoxDim F d :=
    ⟨hd, le_antisymm (hlu.trans hup) hlow, le_antisymm hup (hlow.trans hlu)⟩
  exact ⟨hbd, hbd.boxDim_eq⟩

lemma norm_eq_abs_of_const {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K]
    (hK_ne : K.Nonempty) {g : C(K, ℝ)} {c : ℝ} (hg : ∀ x : K, g x = c) : ‖g‖ = |c| := by
  obtain ⟨x₀, hx₀⟩ := hK_ne
  refine le_antisymm ?_ ?_
  · exact (ContinuousMap.norm_le _ (abs_nonneg c)).mpr fun x ↦ by simp [hg x]
  · simpa [hg ⟨x₀, hx₀⟩] using g.norm_coe_le_norm ⟨x₀, hx₀⟩

end AnalyticHelpers

/-! ### Section 1: Contraction Ratios $\rho_0$, $\Lambda_0$, and $r_i$ on Rectangular Grids -/

section CubeContractionRatios

/-- Minimum coordinate contraction ratio $\rho_0 = \min_{u, j} r_{u, j}$ across all axes and
subintervals of a rectangular grid `G : CubeGrid m`. -/
@[expose] noncomputable def cubeMinCoordRatio {m : ℕ} (G : CubeGrid m) : ℝ := by
  classical
  exact if _ : Nonempty (Σ u : Fin m, Fin (G.subdiv u)) then
    Finset.univ.inf' Finset.univ_nonempty fun p : Σ u : Fin m, Fin (G.subdiv u) ↦
      cubeCoordRatio G p.1 p.2
  else 0

lemma cubeMinCoordRatio_eq_inf' {m : ℕ} (G : CubeGrid m)
    (h : Nonempty (Σ u : Fin m, Fin (G.subdiv u))) :
    cubeMinCoordRatio G =
      Finset.univ.inf' Finset.univ_nonempty fun p : Σ u : Fin m, Fin (G.subdiv u) ↦
        cubeCoordRatio G p.1 p.2 := by
  classical
  unfold cubeMinCoordRatio
  split_ifs
  rfl

lemma cubeMinCoordRatio_le {m : ℕ} (G : CubeGrid m) (u : Fin m) (j : Fin (G.subdiv u)) :
    cubeMinCoordRatio G ≤ cubeCoordRatio G u j := by
  rw [cubeMinCoordRatio_eq_inf' G ⟨⟨u, j⟩⟩]
  exact Finset.inf'_le (fun p : Σ v : Fin m, Fin (G.subdiv v) ↦ cubeCoordRatio G p.1 p.2)
    (Finset.mem_univ ⟨u, j⟩)

/-- Strict positivity $0 < \rho_0$ of `cubeMinCoordRatio G` when $1 \le m$. -/
theorem cubeMinCoordRatio_pos {m : ℕ} (G : CubeGrid m) (hm : 1 ≤ m) :
    0 < cubeMinCoordRatio G := by
  have hne : Nonempty (Σ v : Fin m, Fin (G.subdiv v)) :=
    ⟨⟨⟨0, hm⟩, ⟨0, (Nat.one_le_iff_ne_zero.mp (G.one_le_subdiv ⟨0, hm⟩)).bot_lt⟩⟩⟩
  rw [cubeMinCoordRatio_eq_inf' G hne]
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ cubeCoordRatio_pos G p.1 p.2

/-- Strict bound $\rho_0 < 1$ when $1 \le m$ and $2 \le G.\mathrm{subdiv}\,u$ along all axes
$u$. -/
theorem cubeMinCoordRatio_lt_one {m : ℕ} (G : CubeGrid m) (hm : 1 ≤ m)
    (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u) : cubeMinCoordRatio G < 1 := by
  let u₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin (G.subdiv u₀) := ⟨0, by have := h2 u₀; omega⟩
  exact (cubeMinCoordRatio_le G u₀ j₀).trans_lt ((cubeCoordRatio_lt_one_iff G u₀ j₀).mpr (h2 u₀))

@[simp, grind =]
theorem cubeMinCoordRatio_uniformCubeGrid (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a b : Fin m → ℝ) (hab : ∀ u, a u < b u) :
    cubeMinCoordRatio (uniformCubeGrid m n hn a b hab) = 1 / (n : ℝ) := by
  let G := uniformCubeGrid m n hn a b hab
  have hne : Nonempty (Σ v : Fin m, Fin (G.subdiv v)) :=
    ⟨⟨⟨0, hm⟩, ⟨0, (Nat.one_le_iff_ne_zero.mp hn).bot_lt⟩⟩⟩
  refine le_antisymm ?_ ?_
  · exact (cubeMinCoordRatio_le G ⟨0, hm⟩ ⟨0, (Nat.one_le_iff_ne_zero.mp hn).bot_lt⟩).trans_eq
      (cubeCoordRatio_uniformCubeGrid m n hn a b hab _ _)
  · rw [cubeMinCoordRatio_eq_inf' G hne, Finset.le_inf'_iff]
    intro p _
    exact (cubeCoordRatio_uniformCubeGrid m n hn a b hab p.1 p.2).ge

/-- Reciprocal minimum coordinate contraction ratio $\Lambda_0 = \rho_0^{-1}$ for a rectangular
grid partition `G : CubeGrid m`. -/
@[expose] noncomputable def cubeLambdaZero {m : ℕ} (G : CubeGrid m) : ℝ :=
  (cubeMinCoordRatio G)⁻¹

lemma cubeLambdaZero_def {m : ℕ} (G : CubeGrid m) :
    cubeLambdaZero G = (cubeMinCoordRatio G)⁻¹ := rfl

@[simp, grind =]
lemma inv_cubeLambdaZero {m : ℕ} (G : CubeGrid m) : (cubeLambdaZero G)⁻¹ = cubeMinCoordRatio G := by
  rw [cubeLambdaZero_def, inv_inv]

/-- Strict positivity $0 < \Lambda_0$ of `cubeLambdaZero G` when $1 \le m$. -/
theorem cubeLambdaZero_pos {m : ℕ} (G : CubeGrid m) (hm : 1 ≤ m) : 0 < cubeLambdaZero G :=
  inv_pos.mpr (cubeMinCoordRatio_pos G hm)

/-- Strict inequality $1 < \Lambda_0$ when $1 \le m$ and $2 \le G.\mathrm{subdiv}\,u$ along
all axes $u$. -/
theorem one_lt_cubeLambdaZero {m : ℕ} (G : CubeGrid m) (hm : 1 ≤ m)
    (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u) : 1 < cubeLambdaZero G :=
  one_lt_inv_iff₀.mpr ⟨cubeMinCoordRatio_pos G hm, cubeMinCoordRatio_lt_one G hm h2⟩

@[simp, grind =]
theorem cubeLambdaZero_uniformCubeGrid (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a b : Fin m → ℝ) (hab : ∀ u, a u < b u) :
    cubeLambdaZero (uniformCubeGrid m n hn a b hab) = (n : ℝ) := by
  rw [cubeLambdaZero_def, cubeMinCoordRatio_uniformCubeGrid m n hm hn a b hab, one_div, inv_inv]

/-- Branch contraction ratio $r_i = \max_{u \in \mathrm{Fin}\,m} r_{u, i_u}$ of `cubeIFSMap G ε i`
on $(\mathbb{R}^m, \|\cdot\|_2)$. -/
@[expose] noncomputable def cubeIFSContractRatio {m : ℕ} (G : CubeGrid m)
    (i : CubeIndex G) : ℝ := by
  classical
  exact if _ : Nonempty (Fin m) then
    Finset.univ.sup' Finset.univ_nonempty fun u : Fin m ↦ cubeCoordRatio G u (i u)
  else 0

lemma cubeIFSContractRatio_eq_sup' {m : ℕ} (G : CubeGrid m) (i : CubeIndex G)
    (h : Nonempty (Fin m)) :
    cubeIFSContractRatio G i =
      Finset.univ.sup' Finset.univ_nonempty fun u : Fin m ↦ cubeCoordRatio G u (i u) := by
  classical
  unfold cubeIFSContractRatio
  split_ifs
  rfl

lemma cubeCoordRatio_le_cubeIFSContractRatio {m : ℕ} (G : CubeGrid m) (i : CubeIndex G)
    (u : Fin m) : cubeCoordRatio G u (i u) ≤ cubeIFSContractRatio G i := by
  rw [cubeIFSContractRatio_eq_sup' G i ⟨u⟩]
  exact Finset.le_sup' (fun v : Fin m ↦ cubeCoordRatio G v (i v)) (Finset.mem_univ u)

/-- Strict positivity $0 < r_i$ of `cubeIFSContractRatio G i` when $1 \le m$. -/
theorem cubeIFSContractRatio_pos {m : ℕ} (G : CubeGrid m) (hm : 1 ≤ m) (i : CubeIndex G) :
    0 < cubeIFSContractRatio G i :=
  (cubeCoordRatio_pos G ⟨0, hm⟩ (i ⟨0, hm⟩)).trans_le
    (cubeCoordRatio_le_cubeIFSContractRatio G i ⟨0, hm⟩)

/-- Strict bound $r_i < 1$ when $2 \le G.\mathrm{subdiv}\,u$ along every axis $u$. -/
theorem cubeIFSContractRatio_lt_one {m : ℕ} (G : CubeGrid m) (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u)
    (i : CubeIndex G) : cubeIFSContractRatio G i < 1 := by
  classical
  change (if _ : Nonempty (Fin m) then
    Finset.univ.sup' Finset.univ_nonempty fun u : Fin m ↦ cubeCoordRatio G u (i u)
    else 0) < 1
  split_ifs with h
  · exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun u _ ↦
      (cubeCoordRatio_lt_one_iff G u (i u)).mpr (h2 u)
  · exact zero_lt_one

/-- When $1 \le m$ and $2 \le G.\mathrm{subdiv}\,u$ for all $u$, each branch
`cubeIFSMap G ε i` is a contraction with ratio `cubeIFSContractRatio G i`. -/
theorem isContractionWith_cubeIFSMap {m : ℕ} (G : CubeGrid m) (hm : 1 ≤ m)
    (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u) (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    (i : CubeIndex G) :
    IsContractionWith (cubeIFSContractRatio G i) (cubeIFSMap G ε i) := by
  refine ⟨(cubeIFSContractRatio_pos G hm i).le, cubeIFSContractRatio_lt_one G h2 i, fun x y ↦ ?_⟩
  have hsq : dist (cubeIFSMap G ε i x) (cubeIFSMap G ε i y) ^ 2 ≤
      (cubeIFSContractRatio G i * dist x y) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, mul_pow, EuclideanSpace.dist_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [cubeIFSMap_apply, cubeIFSMap_apply, dist_cubeCoordMap, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (cubeCoordRatio_pos G u (i u)).le
        (cubeCoordRatio_le_cubeIFSContractRatio G i u) 2)
      (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg (cubeIFSContractRatio_pos G hm i).le dist_nonneg)

@[simp, grind =]
theorem cubeIFSContractRatio_uniformCubeGrid (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a b : Fin m → ℝ) (hab : ∀ u, a u < b u)
    (i : CubeIndex (uniformCubeGrid m n hn a b hab)) :
    cubeIFSContractRatio (uniformCubeGrid m n hn a b hab) i = 1 / (n : ℝ) := by
  let G := uniformCubeGrid m n hn a b hab
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine le_antisymm ?_ ?_
  · rw [cubeIFSContractRatio_eq_sup' G i ⟨⟨0, hm⟩⟩, Finset.sup'_le_iff]
    intro u _
    exact (cubeCoordRatio_uniformCubeGrid m n hn a b hab u (i u)).le
  · exact (cubeCoordRatio_uniformCubeGrid m n hn a b hab ⟨0, hm⟩ (i ⟨0, hm⟩)).symm.le.trans
      (cubeCoordRatio_le_cubeIFSContractRatio G i ⟨0, hm⟩)

@[simp, grind =]
theorem ifsLambda_cubeIFSContractRatio_uniformCubeGrid (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a b : Fin m → ℝ) (hab : ∀ u, a u < b u) :
    ifsLambda (cubeIFSContractRatio (uniformCubeGrid m n hn a b hab)) = (n : ℝ) := by
  let G := uniformCubeGrid m n hn a b hab
  have hmax : ifsMaxRatio (cubeIFSContractRatio G) = 1 / (n : ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [ifsMaxRatio_def, Finset.sup'_le_iff]
      intro i _
      exact (cubeIFSContractRatio_uniformCubeGrid m n hm hn a b hab i).le
    · let ⟨i₀⟩ := (inferInstance : Nonempty (CubeIndex G))
      exact (cubeIFSContractRatio_uniformCubeGrid m n hm hn a b hab i₀).symm.le.trans
        (le_ifsMaxRatio (cubeIFSContractRatio G) i₀)
  rw [ifsLambda_def, hmax, one_div, inv_inv]

end CubeContractionRatios

/-! ### Section 2: Lower Box-Dimension Bounds on Rectangular Grids (Theorem 4.2) -/

section Theorem42

private lemma lowerBoxDim_cubeBox_fifGraph_ge_of_wordProd_osc {m : ℕ} (hm : 1 ≤ m)
    (G : CubeGrid m) (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) {fStar : C(cubeBox G, ℝ)}
    {wt : CubeIndex G → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hγ_ne : (∑ i : CubeIndex G, wt i) ≠ 0) (hwt_nn : ∀ i : CubeIndex G, 0 ≤ wt i)
    (hosc : ∀ w : Dynamics.Word (CubeIndex G),
      Dynamics.wordProd wt w * |L| ≤ oscOnPiece (cubeBox G) (cubeIFSMap G ε) w fStar) :
    ENNReal.ofReal (1 + Real.logb (cubeLambdaZero G) (∑ i : CubeIndex G, wt i)) ≤
      Metric.lowerBoxDim (graphOf fStar) := by
  classical
  let F : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    graphSpaceIsometryEquiv m '' graphOf fStar
  have hF_ne : F.Nonempty := (nonempty_graphOf fStar (cubeBox_nonempty G)).image _
  have hF_bdd : Bornology.IsBounded F :=
    ((isCompact_graphOf (isCompact_cubeBox G) fStar.continuous).image
      (graphSpaceIsometryEquiv m).continuous).isBounded
  let ρ₀ : ℝ := cubeMinCoordRatio G
  let Λ₀ : ℝ := cubeLambdaZero G
  have hρ₀_pos : 0 < ρ₀ := cubeMinCoordRatio_pos G hm
  have hΛ₀_gt1 : 1 < Λ₀ := one_lt_cubeLambdaZero G hm h2
  have hΛ₀_pos : 0 < Λ₀ := zero_lt_one.trans hΛ₀_gt1
  have hside_pos : 0 < cubeMinSide G := cubeMinSide_pos G hm
  have hγ_pos : 0 < ∑ i : CubeIndex G, wt i :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hwt_nn i) hγ_ne.symm
  have hC₁_pos : 0 < |L| / ((3 : ℝ) ^ m * cubeMinSide G) := by positivity
  rw [← lowerBoxDim_image_graphSpaceIsometryEquiv m (graphOf fStar)]
  refine ofReal_one_add_logb_le_lowerBoxDim_of_pow_bound hF_ne hF_bdd hside_pos hΛ₀_gt1 hγ_pos
    hC₁_pos fun k ↦ ?_
  have hρ_eq : Λ₀⁻¹ = ρ₀ := inv_cubeLambdaZero G
  let δ : ℝ := cubeMinSide G * (Λ₀⁻¹) ^ k
  have hδ : 0 < δ := mul_pos hside_pos (pow_pos (inv_pos.mpr hΛ₀_pos) k)
  obtain ⟨C, hC_card, hC_cov⟩ := exists_finset_card_eq_axisBoxCoverNumber hδ hF_bdd
  let Wk := Dynamics.wordsOfLengthFinset (CubeIndex G) k
  let Cw : Dynamics.Word (CubeIndex G) → Finset (Fin (m + 1) → ℝ) := fun w ↦
    C.filter fun a ↦ ∃ x ∈ ifsCellSub (cubeBox G) (cubeIFSMap G ε) w,
      ∀ j : Fin m, x.1 j ∈ Icc (a j.castSucc) (a j.castSucc + δ)
  let Sw : (Fin (m + 1) → ℝ) → Finset (Dynamics.Word (CubeIndex G)) := fun a ↦
    Wk.filter fun w ↦ ∃ x ∈ ifsCellSub (cubeBox G) (cubeIFSMap G ε) w,
      ∀ j : Fin m, x.1 j ∈ Icc (a j.castSucc) (a j.castSucc + δ)
  have hdouble : ∑ w ∈ Wk, (Cw w).card = ∑ a ∈ C, (Sw a).card := by
    dsimp only [Cw, Sw]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hSw_le : ∀ a ∈ C, (Sw a).card ≤ 3 ^ m := fun a _ ↦ by
    refine card_words_inter_cubeBox_le_three_pow G ε hρ₀_pos
      (fun i u ↦ cubeMinCoordRatio_le G u (i u)) k (fun j : Fin m ↦ a j.castSucc) (Sw a)
      (Finset.filter_subset _ Wk) fun w hw ↦ ?_
    rcases (Finset.mem_filter.mp hw).2 with ⟨x, hxw, hx_box⟩
    refine ⟨x.1, fun j ↦ ?_, mem_ifsCellSub_iff.mp hxw⟩
    simpa [δ, hρ_eq, ρ₀] using hx_box j
  have hsum_osc : (∑ i : CubeIndex G, wt i) ^ k * |L| ≤
      ∑ w ∈ Wk, oscOnPiece (cubeBox G) (cubeIFSMap G ε) w fStar := by
    rw [← sum_wordsOfLengthFinset_wordProd wt k, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ ↦ hosc w
  have hsum_Cw : ∑ w ∈ Wk, oscOnPiece (cubeBox G) (cubeIFSMap G ε) w fStar ≤
      ((3 : ℝ) ^ m * (axisBoxCoverNumber δ F : ℝ)) * δ := by
    calc ∑ w ∈ Wk, oscOnPiece (cubeBox G) (cubeIFSMap G ε) w fStar
        ≤ ∑ w ∈ Wk, ((Cw w).card : ℝ) * δ := Finset.sum_le_sum fun w _ ↦
            oscOnPiece_le_card_mul_of_axisBoxCover (isCompact_cubeBox G) (cubeBox_nonempty G)
              (isConnected_cubeBox G) (continuous_cubeIFSMap G ε)
              (mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε)) hδ hC_cov w
      _ = ((∑ w ∈ Wk, (Cw w).card : ℕ) : ℝ) * δ := by
          rw [← Finset.sum_mul]; norm_cast
      _ = ((∑ a ∈ C, (Sw a).card : ℕ) : ℝ) * δ := by rw [hdouble]
      _ ≤ ((∑ _a ∈ C, 3 ^ m : ℕ) : ℝ) * δ := by
          gcongr with a ha
          exact hSw_le a ha
      _ = ((3 : ℝ) ^ m * (axisBoxCoverNumber δ F : ℝ)) * δ := by
          simp [hC_card, mul_comm]
  have hmain : (∑ i : CubeIndex G, wt i) ^ k * |L| ≤
      ((3 : ℝ) ^ m * (axisBoxCoverNumber δ F : ℝ)) * (cubeMinSide G * (Λ₀⁻¹) ^ k) :=
    hsum_osc.trans hsum_Cw
  have hpos_den : 0 < (3 : ℝ) ^ m * cubeMinSide G := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hpos_den]
  have hpow_inv : (Λ₀⁻¹) ^ k * Λ₀ ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hΛ₀_pos.ne', one_pow]
  calc |L| * Λ₀ ^ k * (∑ i : CubeIndex G, wt i) ^ k
      = ((∑ i : CubeIndex G, wt i) ^ k * |L|) * Λ₀ ^ k := by ring
    _ ≤ (((3 : ℝ) ^ m * (axisBoxCoverNumber δ F : ℝ)) * (cubeMinSide G * (Λ₀⁻¹) ^ k)) * Λ₀ ^ k :=
        mul_le_mul_of_nonneg_right hmain (pow_nonneg hΛ₀_pos.le k)
    _ = (axisBoxCoverNumber δ F : ℝ) * ((3 : ℝ) ^ m * cubeMinSide G) * ((Λ₀⁻¹) ^ k * Λ₀ ^ k) := by
        ring
    _ = (axisBoxCoverNumber δ F : ℝ) * ((3 : ℝ) ^ m * cubeMinSide G) := by rw [hpow_inv, mul_one]

/-- **Theorem 4.2 (Case (i))**: lower box-dimension bound
$1 + \log_{\Lambda_0} \gamma_{1, u} \le \underline{\dim}_{\mathrm{B}}(G_{f^*})$ on a rectangular
box $K = \prod_{u=1}^m [x_{u,0}, x_{u,n_u}]$ when $\gamma_{1, u} \ne 0$. -/
theorem lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_affineCoord {m : ℕ} (hm : 1 ≤ m)
    (G : CubeGrid m) (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    {s q : CubeIndex G → C(cubeBox G, ℝ)} {fStar : C(cubeBox G, ℝ)}
    (hf : ∀ (i : CubeIndex G) (x : cubeBox G),
      fStar ⟨cubeIFSMap G ε i x.1,
        mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε) i x.2⟩ =
        s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : cubeBox G} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (hL : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hγ : scaleWeightSumAffineCoord s q u ≠ 0) :
    ENNReal.ofReal (1 + Real.logb (cubeLambdaZero G) (scaleWeightSumAffineCoord s q u)) ≤
      Metric.lowerBoxDim (graphOf fStar) :=
  lowerBoxDim_cubeBox_fifGraph_ge_of_wordProd_osc hm G h2 ε hL hγ
    (scaleWeightAffineCoord_nonneg s q u)
    (oscOnPiece_cubeIFSMap_fif_ge_of_noncollinear_affineCoord G ε hf u hagree hμ0 hμ1 hy₃
      hp₁ hp₂ hp₃)

/-- **Theorem 4.2 (Case (ii))**: lower box-dimension bound
$1 + \log_{\Lambda_0} \gamma_{2, u} \le \underline{\dim}_{\mathrm{B}}(G_{f^*})$ on a rectangular
box $K = \prod_{u=1}^m [x_{u,0}, x_{u,n_u}]$ when $L > 0$ and $\gamma_{2, u} \ne 0$. -/
theorem lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_concaveCoord {m : ℕ} (hm : 1 ≤ m)
    (G : CubeGrid m) (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    {s q : CubeIndex G → C(cubeBox G, ℝ)} {fStar : C(cubeBox G, ℝ)}
    (hf : ∀ (i : CubeIndex G) (x : cubeBox G),
      fStar ⟨cubeIFSMap G ε i x.1,
        mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε) i x.2⟩ =
        s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : cubeBox G} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (hL : 0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1))
    (hγ : scaleWeightSumConcaveCoord s q u ≠ 0) :
    ENNReal.ofReal (1 + Real.logb (cubeLambdaZero G) (scaleWeightSumConcaveCoord s q u)) ≤
      Metric.lowerBoxDim (graphOf fStar) :=
  lowerBoxDim_cubeBox_fifGraph_ge_of_wordProd_osc hm G h2 ε hL.ne' hγ
    (scaleWeightConcaveCoord_nonneg s q u) fun w ↦ by
      have h := oscOnPiece_cubeIFSMap_fif_ge_of_noncollinear_concaveCoord G ε hf u hagree
        hμ0 hμ1 hy₃ hp₁ hp₂ hp₃ w
      rwa [abs_of_pos hL]

/-- **Theorem 4.2 (Case (iii))**: lower box-dimension bound
$1 + \log_{\Lambda_0} \gamma_{3, u} \le \underline{\dim}_{\mathrm{B}}(G_{f^*})$ on a rectangular
box $K = \prod_{u=1}^m [x_{u,0}, x_{u,n_u}]$ when $L < 0$ and $\gamma_{3, u} \ne 0$. -/
theorem lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_convexCoord {m : ℕ} (hm : 1 ≤ m)
    (G : CubeGrid m) (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    {s q : CubeIndex G → C(cubeBox G, ℝ)} {fStar : C(cubeBox G, ℝ)}
    (hf : ∀ (i : CubeIndex G) (x : cubeBox G),
      fStar ⟨cubeIFSMap G ε i x.1,
        mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε) i x.2⟩ =
        s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : cubeBox G} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (hL : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0)
    (hγ : scaleWeightSumConvexCoord s q u ≠ 0) :
    ENNReal.ofReal (1 + Real.logb (cubeLambdaZero G) (scaleWeightSumConvexCoord s q u)) ≤
      Metric.lowerBoxDim (graphOf fStar) :=
  lowerBoxDim_cubeBox_fifGraph_ge_of_wordProd_osc hm G h2 ε hL.ne hγ
    (scaleWeightConvexCoord_nonneg s q u)
    (oscOnPiece_cubeIFSMap_fif_ge_of_noncollinear_convexCoord G ε hf u hagree hμ0 hμ1 hy₃
      hp₁ hp₂ hp₃ hL)

/-- The unique continuous fractal interpolation function $f^* \in C(K, \mathbb{R})$ on the
rectangular box `cubeBox G` associated to grid `G`, signature `ε`, data `p`, scaling maps `s`,
and offsets `q`. -/
noncomputable abbrev cubeBoxFIF {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) {p : EuclideanSpace ℝ (Fin m) → ℝ}
    {s q : CubeIndex G → C(cubeBox G, ℝ)}
    (hjoin : IsJoinUp (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hwd : IsRBWellDefined (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hs : maxScaleNorm s < 1) : C(cubeBox G, ℝ) :=
  fractalInterpFun (iUnion_cubeIFSMap_cubeBox G ε) (continuous_cubeIFSMap G ε)
    (fun i ↦ (injective_cubeIFSMap G ε i).injOn) (finite_cubeCorners G)
    (cubeCorners_subset_cubeBox G)
    (by rw [interpNodes_cubeIFSMap_cubeCorners]; exact cubeCorners_subset_cubeGridSet G)
    hjoin hwd hs

private lemma cubeBox_fractalInterpFun_eq_on_grid {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) {p : EuclideanSpace ℝ (Fin m) → ℝ}
    {s q : CubeIndex G → C(cubeBox G, ℝ)}
    (hjoin : IsJoinUp (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hwd : IsRBWellDefined (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hs : maxScaleNorm s < 1) (y : cubeBox G) (hy : y.1 ∈ cubeGridSet G) :
    cubeBoxFIF G ε hjoin hwd hs y = p y.1 :=
  fractalInterpFun_eq_on_interpNodes _ _ _ _ _ _ hjoin hwd hs y
    (by rwa [interpNodes_cubeIFSMap_cubeCorners])

/-- **Theorem 4.2 (Case (i)) specialized to `fractalInterpFun`**. -/
theorem lowerBoxDim_cubeBox_fractalInterpFun_ge_of_noncollinear_affineCoord {m : ℕ} (hm : 1 ≤ m)
    (G : CubeGrid m) (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) {p : EuclideanSpace ℝ (Fin m) → ℝ}
    {s q : CubeIndex G → C(cubeBox G, ℝ)}
    (hjoin : IsJoinUp (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hwd : IsRBWellDefined (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hs : maxScaleNorm s < 1) (u : Fin m) {y₁ y₂ y₃ : cubeBox G}
    (hy₁ : y₁.1 ∈ cubeGridSet G) (hy₂ : y₂.1 ∈ cubeGridSet G) (hy₃V : y₃.1 ∈ cubeGridSet G)
    {μ : ℝ} (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hγ : scaleWeightSumAffineCoord s q u ≠ 0) :
    let fStar := cubeBoxFIF G ε hjoin hwd hs
    ENNReal.ofReal (1 + Real.logb (cubeLambdaZero G) (scaleWeightSumAffineCoord s q u)) ≤
      Metric.lowerBoxDim (graphOf fStar) :=
  lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_affineCoord hm G h2 ε
    (fun i x ↦ fractalInterpFun_functional_eq _ _ _ _ _ _ hjoin hwd hs i x _) u hagree hμ0 hμ1
    hy₃ (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₁ hy₁)
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₂ hy₂)
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₃ hy₃V) hL hγ

/-- **Theorem 4.2 (Case (ii)) specialized to `fractalInterpFun`**. -/
theorem lowerBoxDim_cubeBox_fractalInterpFun_ge_of_noncollinear_concaveCoord {m : ℕ} (hm : 1 ≤ m)
    (G : CubeGrid m) (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) {p : EuclideanSpace ℝ (Fin m) → ℝ}
    {s q : CubeIndex G → C(cubeBox G, ℝ)}
    (hjoin : IsJoinUp (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hwd : IsRBWellDefined (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hs : maxScaleNorm s < 1) (u : Fin m) {y₁ y₂ y₃ : cubeBox G}
    (hy₁ : y₁.1 ∈ cubeGridSet G) (hy₂ : y₂.1 ∈ cubeGridSet G) (hy₃V : y₃.1 ∈ cubeGridSet G)
    {μ : ℝ} (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL : 0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1))
    (hγ : scaleWeightSumConcaveCoord s q u ≠ 0) :
    let fStar := cubeBoxFIF G ε hjoin hwd hs
    ENNReal.ofReal (1 + Real.logb (cubeLambdaZero G) (scaleWeightSumConcaveCoord s q u)) ≤
      Metric.lowerBoxDim (graphOf fStar) :=
  lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_concaveCoord hm G h2 ε
    (fun i x ↦ fractalInterpFun_functional_eq _ _ _ _ _ _ hjoin hwd hs i x _) u hagree hμ0 hμ1
    hy₃ (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₁ hy₁)
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₂ hy₂)
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₃ hy₃V) hL hγ

/-- **Theorem 4.2 (Case (iii)) specialized to `fractalInterpFun`**. -/
theorem lowerBoxDim_cubeBox_fractalInterpFun_ge_of_noncollinear_convexCoord {m : ℕ} (hm : 1 ≤ m)
    (G : CubeGrid m) (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) {p : EuclideanSpace ℝ (Fin m) → ℝ}
    {s q : CubeIndex G → C(cubeBox G, ℝ)}
    (hjoin : IsJoinUp (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hwd : IsRBWellDefined (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hs : maxScaleNorm s < 1) (u : Fin m) {y₁ y₂ y₃ : cubeBox G}
    (hy₁ : y₁.1 ∈ cubeGridSet G) (hy₂ : y₂.1 ∈ cubeGridSet G) (hy₃V : y₃.1 ∈ cubeGridSet G)
    {μ : ℝ} (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0)
    (hγ : scaleWeightSumConvexCoord s q u ≠ 0) :
    let fStar := cubeBoxFIF G ε hjoin hwd hs
    ENNReal.ofReal (1 + Real.logb (cubeLambdaZero G) (scaleWeightSumConvexCoord s q u)) ≤
      Metric.lowerBoxDim (graphOf fStar) :=
  lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_convexCoord hm G h2 ε
    (fun i x ↦ fractalInterpFun_functional_eq _ _ _ _ _ _ hjoin hwd hs i x _) u hagree hμ0 hμ1
    hy₃ (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₁ hy₁)
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₂ hy₂)
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₃ hy₃V) hL hγ

end Theorem42

/-! ### Section 3: Two-Sided Bounds and Exact Box Dimension on Rectangular Grids (Corollary 4.1) -/

section Corollary41

private lemma lowerBoxDim_cubeBox_ge_of_coord_regimes {m : ℕ} (hm : 1 ≤ m)
    (G : CubeGrid m) (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    {s q : CubeIndex G → C(cubeBox G, ℝ)} (hs_const : ∀ i : CubeIndex G, IsConstMap (s i))
    {fStar : C(cubeBox G, ℝ)}
    (hf : ∀ (i : CubeIndex G) (x : cubeBox G),
      fStar ⟨cubeIFSMap G ε i x.1,
        mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε) i x.2⟩ =
        s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : cubeBox G} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (hL_ne : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hregime : (∀ i : CubeIndex G, IsCoordAffineOnK (cubeBox G) u (q i)) ∨
      (0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ∧
        (∀ i : CubeIndex G, IsCoordConcaveOnK (cubeBox G) u (q i)) ∧
        (∀ i : CubeIndex G, ∀ x : cubeBox G, 0 ≤ s i x)) ∨
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0 ∧
        (∀ i : CubeIndex G, IsCoordConvexOnK (cubeBox G) u (q i)) ∧
        (∀ i : CubeIndex G, ∀ x : cubeBox G, 0 ≤ s i x)))
    (hγ_pos : 0 < scaleNormSum s) :
    ENNReal.ofReal (1 + Real.logb (cubeLambdaZero G) (scaleNormSum s)) ≤
      Metric.lowerBoxDim (graphOf fStar) := by
  have : Nonempty (cubeBox G) := (cubeBox_nonempty G).to_subtype
  rcases hregime with haff | ⟨hL_pos, hconc, hs_nn⟩ | ⟨hL_neg, hconv, hs_nn⟩
  · have hsum_eq : scaleWeightSumAffineCoord s q u = scaleNormSum s := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hs_const i with ⟨c, hc⟩
      rw [scaleWeightAffineCoord_eq_abs_of_const hc (haff i),
        norm_eq_abs_of_const (cubeBox_nonempty G) hc]
    rw [← hsum_eq] at hγ_pos ⊢
    exact lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_affineCoord hm G h2 ε hf u hagree
      hμ0 hμ1 hy₃ hp₁ hp₂ hp₃ hL_ne hγ_pos.ne'
  · have hsum_eq : scaleWeightSumConcaveCoord s q u = scaleNormSum s := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hs_const i with ⟨c, hc⟩
      have hc0 : 0 ≤ c := hc ⟨_, (cubeBox_nonempty G).some_mem⟩ ▸
        hs_nn i ⟨_, (cubeBox_nonempty G).some_mem⟩
      rw [scaleWeightConcaveCoord_eq_of_const hc0 hc (hconc i),
        norm_eq_abs_of_const (cubeBox_nonempty G) hc, abs_of_nonneg hc0]
    rw [← hsum_eq] at hγ_pos ⊢
    exact lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_concaveCoord hm G h2 ε hf u hagree
      hμ0 hμ1 hy₃ hp₁ hp₂ hp₃ hL_pos hγ_pos.ne'
  · have hsum_eq : scaleWeightSumConvexCoord s q u = scaleNormSum s := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hs_const i with ⟨c, hc⟩
      have hc0 : 0 ≤ c := hc ⟨_, (cubeBox_nonempty G).some_mem⟩ ▸
        hs_nn i ⟨_, (cubeBox_nonempty G).some_mem⟩
      rw [scaleWeightConvexCoord_eq_of_const hc0 hc (hconv i),
        norm_eq_abs_of_const (cubeBox_nonempty G) hc, abs_of_nonneg hc0]
    rw [← hsum_eq] at hγ_pos ⊢
    exact lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_convexCoord hm G h2 ε hf u hagree
      hμ0 hμ1 hy₃ hp₁ hp₂ hp₃ hL_neg hγ_pos.ne'

/-- **Corollary 4.1 (Case (i))**: two-sided box-dimension bounds on a rectangular box $K$ when
$0 < \gamma \le N / \Lambda^{\eta'}$. -/
theorem boxDimBounds_cubeBox_fifGraph_of_le {m : ℕ} (hm : 1 ≤ m) (G : CubeGrid m)
    (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u) (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    {η : ℝ} {s q : CubeIndex G → C(cubeBox G, ℝ)}
    (hs_const : ∀ i : CubeIndex G, IsConstMap (s i))
    (hq_osc : ∀ i : CubeIndex G,
      MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η (q i))
    {fStar : C(cubeBox G, ℝ)}
    (hf : ∀ (i : CubeIndex G) (x : cubeBox G),
      fStar ⟨cubeIFSMap G ε i x.1,
        mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε) i x.2⟩ =
        s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : cubeBox G} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (hL_ne : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hregime : (∀ i : CubeIndex G, IsCoordAffineOnK (cubeBox G) u (q i)) ∨
      (0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ∧
        (∀ i : CubeIndex G, IsCoordConcaveOnK (cubeBox G) u (q i)) ∧
        (∀ i : CubeIndex G, ∀ x : cubeBox G, 0 ≤ s i x)) ∨
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0 ∧
        (∀ i : CubeIndex G, IsCoordConvexOnK (cubeBox G) u (q i)) ∧
        (∀ i : CubeIndex G, ∀ x : cubeBox G, 0 ≤ s i x)))
    (hγ_pos : 0 < scaleNormSum s)
    (hγ_le : scaleNormSum s ≤
      (Fintype.card (CubeIndex G) : ℝ) /
        (ifsLambda (cubeIFSContractRatio G)) ^ (effectiveHolderExp η)) :
    ENNReal.ofReal (1 + Real.logb (cubeLambdaZero G) (scaleNormSum s)) ≤
      Metric.lowerBoxDim (graphOf fStar) ∧
    Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
    Metric.upperBoxDim (graphOf fStar) ≤
      ENNReal.ofReal (1 - effectiveHolderExp η +
        Real.logb (ifsLambda (cubeIFSContractRatio G)) (Fintype.card (CubeIndex G) : ℝ)) := by
  have hs_osc : ∀ i : CubeIndex G,
      MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η (s i) := fun i ↦ by
    rcases hs_const i with ⟨c, hc⟩
    have hfun : (s i : cubeBox G → ℝ) = fun _ ↦ c := funext hc
    rw [memOscSpace_def, hfun]
    exact memOscSpace_const (cubeBox_nonempty G)
      (mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε)) _ η c
  have hup := upperBoxDim_fifGraph_le_of_le (isCompact_cubeBox G) (cubeBox_nonempty G)
    (cubeIFSContractRatio_pos G hm) (cubeIFSContractRatio_lt_one G h2)
    (isContractionWith_cubeIFSMap G hm h2 ε) (iUnion_cubeIFSMap_cubeBox G ε)
    hs_osc hq_osc hf hγ_le
  exact ⟨lowerBoxDim_cubeBox_ge_of_coord_regimes hm G h2 ε hs_const hf u hagree hμ0 hμ1 hy₃
    hp₁ hp₂ hp₃ hL_ne hregime hγ_pos, hup.2.2.1, hup.2.2.2⟩

/-- **Corollary 4.1 (Case (ii))**: two-sided box-dimension bounds on a rectangular box $K$ when
$\gamma > N / \Lambda^{\eta'}$. -/
theorem boxDimBounds_cubeBox_fifGraph_of_gt {m : ℕ} (hm : 1 ≤ m) (G : CubeGrid m)
    (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u) (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    {η : ℝ} {s q : CubeIndex G → C(cubeBox G, ℝ)}
    (hs_const : ∀ i : CubeIndex G, IsConstMap (s i))
    (hq_osc : ∀ i : CubeIndex G,
      MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η (q i))
    {fStar : C(cubeBox G, ℝ)}
    (hf : ∀ (i : CubeIndex G) (x : cubeBox G),
      fStar ⟨cubeIFSMap G ε i x.1,
        mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε) i x.2⟩ =
        s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : cubeBox G} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (hL_ne : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hregime : (∀ i : CubeIndex G, IsCoordAffineOnK (cubeBox G) u (q i)) ∨
      (0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ∧
        (∀ i : CubeIndex G, IsCoordConcaveOnK (cubeBox G) u (q i)) ∧
        (∀ i : CubeIndex G, ∀ x : cubeBox G, 0 ≤ s i x)) ∨
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0 ∧
        (∀ i : CubeIndex G, IsCoordConvexOnK (cubeBox G) u (q i)) ∧
        (∀ i : CubeIndex G, ∀ x : cubeBox G, 0 ≤ s i x)))
    (hγ_gt : (Fintype.card (CubeIndex G) : ℝ) /
      (ifsLambda (cubeIFSContractRatio G)) ^ (effectiveHolderExp η) < scaleNormSum s) :
    ENNReal.ofReal (1 + Real.logb (cubeLambdaZero G) (scaleNormSum s)) ≤
      Metric.lowerBoxDim (graphOf fStar) ∧
    Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
    Metric.upperBoxDim (graphOf fStar) ≤
      ENNReal.ofReal (1 + Real.logb (ifsLambda (cubeIFSContractRatio G)) (scaleNormSum s)) := by
  have hs_osc : ∀ i : CubeIndex G,
      MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η (s i) := fun i ↦ by
    rcases hs_const i with ⟨c, hc⟩
    have hfun : (s i : cubeBox G → ℝ) = fun _ ↦ c := funext hc
    rw [memOscSpace_def, hfun]
    exact memOscSpace_const (cubeBox_nonempty G)
      (mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε)) _ η c
  have hΛ0 : 0 < ifsLambda (cubeIFSContractRatio G) :=
    ifsLambda_pos (cubeIFSContractRatio_pos G hm)
  have hγ_pos : 0 < scaleNormSum s :=
    lt_of_lt_of_le (div_pos (by positivity) (Real.rpow_pos_of_pos hΛ0 _)) hγ_gt.le
  have hup := upperBoxDim_fifGraph_le_of_gt (isCompact_cubeBox G) (cubeBox_nonempty G)
    (cubeIFSContractRatio_pos G hm) (cubeIFSContractRatio_lt_one G h2)
    (isContractionWith_cubeIFSMap G hm h2 ε) (iUnion_cubeIFSMap_cubeBox G ε)
    hs_osc hq_osc hf hγ_gt
  exact ⟨lowerBoxDim_cubeBox_ge_of_coord_regimes hm G h2 ε hs_const hf u hagree hμ0 hμ1 hy₃
    hp₁ hp₂ hp₃ hL_ne hregime hγ_pos, hup.2.2.1, hup.2.2.2⟩

/-- **Corollary 4.1 (Case (iii), supercritical branch)**: on an equally spaced grid
`uniformCubeGrid m n hn a b hab` with $m \ge 1$ and $n \ge 2$, when $\gamma > n^{m - \eta'}$,
$\dim_{\mathrm{B}}(G_{f^*}) = 1 + \frac{\log \gamma}{\log n}$. -/
theorem hasBoxDim_uniformCubeGrid_fifGraph_of_gt {m n : ℕ} (hm : 1 ≤ m) (h2 : 2 ≤ n)
    (a b : Fin m → ℝ) (hab : ∀ u, a u < b u)
    (ε : ∀ u : Fin m, Fin ((uniformCubeGrid m n (by omega) a b hab).subdiv u) → Bool)
    {η : ℝ} {s q : CubeIndex (uniformCubeGrid m n (by omega) a b hab) →
      C(cubeBox (uniformCubeGrid m n (by omega) a b hab), ℝ)}
    (hs_const : ∀ i, IsConstMap (s i))
    (hq_osc : ∀ i, MemOscSpace (cubeBox (uniformCubeGrid m n (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid m n (by omega) a b hab) ε)
      (cubeIFSContractRatio (uniformCubeGrid m n (by omega) a b hab)) η (q i))
    {fStar : C(cubeBox (uniformCubeGrid m n (by omega) a b hab), ℝ)}
    (hf : ∀ i (x : cubeBox (uniformCubeGrid m n (by omega) a b hab)),
      fStar ⟨cubeIFSMap (uniformCubeGrid m n (by omega) a b hab) ε i x.1,
        mapsTo_of_iUnion_image_eq
          (iUnion_cubeIFSMap_cubeBox (uniformCubeGrid m n (by omega) a b hab) ε) i x.2⟩ =
        s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m)
    {y₁ y₂ y₃ : cubeBox (uniformCubeGrid m n (by omega) a b hab)} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (hL_ne : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hregime : (∀ i, IsCoordAffineOnK _ u (q i)) ∨
      (0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ∧
        (∀ i, IsCoordConcaveOnK _ u (q i)) ∧ (∀ i, ∀ x, 0 ≤ s i x)) ∨
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0 ∧
        (∀ i, IsCoordConvexOnK _ u (q i)) ∧ (∀ i, ∀ x, 0 ≤ s i x)))
    (hγ_gt : (n : ℝ) ^ ((m : ℝ) - effectiveHolderExp η) < scaleNormSum s) :
    HasBoxDim (graphOf fStar) (1 + Real.log (scaleNormSum s) / Real.log n) ∧
      boxDim (graphOf fStar) = 1 + Real.log (scaleNormSum s) / Real.log n := by
  let hn : 1 ≤ n := by omega
  let G := uniformCubeGrid m n hn a b hab
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast h2
  have hcard : (Fintype.card (CubeIndex G) : ℝ) = (n : ℝ) ^ m := by
    rw [card_cubeIndex]; simp [G, uniformCubeGrid_subdiv]
  have hΛ : ifsLambda (cubeIFSContractRatio G) = (n : ℝ) :=
    ifsLambda_cubeIFSContractRatio_uniformCubeGrid m n hm hn a b hab
  have hΛ₀ : cubeLambdaZero G = (n : ℝ) :=
    cubeLambdaZero_uniformCubeGrid m n hm hn a b hab
  have hdiv : (Fintype.card (CubeIndex G) : ℝ) /
      (ifsLambda (cubeIFSContractRatio G)) ^ (effectiveHolderExp η) =
      (n : ℝ) ^ ((m : ℝ) - effectiveHolderExp η) := by
    rw [hcard, hΛ, ← Real.rpow_natCast, Real.rpow_sub hn_pos]
  have hγ_gt' : (Fintype.card (CubeIndex G) : ℝ) /
      (ifsLambda (cubeIFSContractRatio G)) ^ (effectiveHolderExp η) < scaleNormSum s := by
    rwa [hdiv]
  have hb := boxDimBounds_cubeBox_fifGraph_of_gt hm G (fun _ ↦ h2) ε hs_const hq_osc hf
    u hagree hμ0 hμ1 hy₃ hp₁ hp₂ hp₃ hL_ne hregime hγ_gt'
  rw [hΛ₀, hΛ, Real.logb] at hb
  have hm_ge : (0 : ℝ) ≤ (m : ℝ) - effectiveHolderExp η := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [effectiveHolderExp_le_one η]
  have hγ1 : 1 < scaleNormSum s :=
    (Real.one_le_rpow hn_gt1.le hm_ge).trans_lt hγ_gt
  have hd_nn : 0 ≤ 1 + Real.log (scaleNormSum s) / Real.log n := by
    have := div_nonneg (Real.log_pos hγ1).le (Real.log_pos hn_gt1).le
    linarith
  exact hasBoxDim_of_lower_le_upper hd_nn hb.1 hb.2.1 hb.2.2

/-- **Corollary 4.1 (Case (iii), subcritical branch)**: on an equally spaced grid
`uniformCubeGrid m n hn a b hab` with $m \ge 1$ and $n \ge 2$, when $\gamma \le n^{m - 1}$ and
$\eta' = 1$, $\dim_{\mathrm{B}}(G_{f^*}) = m$. -/
theorem hasBoxDim_uniformCubeGrid_fifGraph_of_le_one {m n : ℕ} (hm : 1 ≤ m) (h2 : 2 ≤ n)
    (a b : Fin m → ℝ) (hab : ∀ u, a u < b u)
    (ε : ∀ u : Fin m, Fin ((uniformCubeGrid m n (by omega) a b hab).subdiv u) → Bool)
    {η : ℝ} {s q : CubeIndex (uniformCubeGrid m n (by omega) a b hab) →
      C(cubeBox (uniformCubeGrid m n (by omega) a b hab), ℝ)}
    (hs_osc : ∀ i, MemOscSpace (cubeBox (uniformCubeGrid m n (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid m n (by omega) a b hab) ε)
      (cubeIFSContractRatio (uniformCubeGrid m n (by omega) a b hab)) η (q i))
    (hs_osc_s : ∀ i, MemOscSpace (cubeBox (uniformCubeGrid m n (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid m n (by omega) a b hab) ε)
      (cubeIFSContractRatio (uniformCubeGrid m n (by omega) a b hab)) η (s i))
    {fStar : C(cubeBox (uniformCubeGrid m n (by omega) a b hab), ℝ)}
    (hf : ∀ i (x : cubeBox (uniformCubeGrid m n (by omega) a b hab)),
      fStar ⟨cubeIFSMap (uniformCubeGrid m n (by omega) a b hab) ε i x.1,
        mapsTo_of_iUnion_image_eq
          (iUnion_cubeIFSMap_cubeBox (uniformCubeGrid m n (by omega) a b hab) ε) i x.2⟩ =
        s i x * fStar x + q i x)
    (hη' : effectiveHolderExp η = 1)
    (hγ_le : scaleNormSum s ≤ (n : ℝ) ^ (m - 1)) :
    HasBoxDim (graphOf fStar) (m : ℝ) ∧ boxDim (graphOf fStar) = (m : ℝ) := by
  let hn : 1 ≤ n := by omega
  let G := uniformCubeGrid m n hn a b hab
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast h2
  have hcard : (Fintype.card (CubeIndex G) : ℝ) = (n : ℝ) ^ m := by
    rw [card_cubeIndex]; simp [G, uniformCubeGrid_subdiv]
  have hΛ : ifsLambda (cubeIFSContractRatio G) = (n : ℝ) :=
    ifsLambda_cubeIFSContractRatio_uniformCubeGrid m n hm hn a b hab
  have hγ_le' : scaleNormSum s ≤
      (Fintype.card (CubeIndex G) : ℝ) /
        (ifsLambda (cubeIFSContractRatio G)) ^ (effectiveHolderExp η) := by
    rw [hcard, hΛ, hη', Real.rpow_one]
    have hpow : (n : ℝ) ^ m = (n : ℝ) ^ (m - 1) * (n : ℝ) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [hpow, mul_div_cancel_right₀ _ hn_pos.ne']
    exact hγ_le
  have hup := upperBoxDim_fifGraph_le_of_le (isCompact_cubeBox G) (cubeBox_nonempty G)
    (cubeIFSContractRatio_pos G hm) (cubeIFSContractRatio_lt_one G (fun _ ↦ h2))
    (isContractionWith_cubeIFSMap G hm (fun _ ↦ h2) ε) (iUnion_cubeIFSMap_cubeBox G ε)
    hs_osc_s hs_osc hf hγ_le'
  have hdim_eq : (1 - effectiveHolderExp η +
      Real.logb (ifsLambda (cubeIFSContractRatio G)) (Fintype.card (CubeIndex G) : ℝ)) =
      (m : ℝ) := by
    rw [hη', hΛ, hcard, sub_self, zero_add, Real.logb, Real.log_pow,
      mul_div_cancel_right₀ _ (Real.log_pos hn_gt1).ne']
  rw [hdim_eq] at hup
  have hlow : ENNReal.ofReal (m : ℝ) ≤ Metric.lowerBoxDim (graphOf fStar) := by
    have hbox : ENNReal.ofReal (m : ℝ) = dimH (cubeBox G) := by
      rw [dimH_cubeBox G, ENNReal.ofReal_natCast]
    exact hbox.trans_le (hup.1.trans hup.2.1)
  exact hasBoxDim_of_lower_le_upper (Nat.cast_nonneg m) hlow hup.2.2.1 hup.2.2.2

/-- **Corollary 4.1 (Case (i)) specialized to `fractalInterpFun`**. -/
theorem boxDimBounds_cubeBox_fractalInterpFun_of_le {m : ℕ} (hm : 1 ≤ m) (G : CubeGrid m)
    (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u) (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} {η : ℝ} {s q : CubeIndex G → C(cubeBox G, ℝ)}
    (hjoin : IsJoinUp (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hwd : IsRBWellDefined (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hs : maxScaleNorm s < 1) (hs_const : ∀ i : CubeIndex G, IsConstMap (s i))
    (hq_osc : ∀ i : CubeIndex G,
      MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η (q i))
    (u : Fin m) {y₁ y₂ y₃ : cubeBox G}
    (hy₁ : y₁.1 ∈ cubeGridSet G) (hy₂ : y₂.1 ∈ cubeGridSet G) (hy₃V : y₃.1 ∈ cubeGridSet G)
    {μ : ℝ} (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL_ne : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hregime : (∀ i : CubeIndex G, IsCoordAffineOnK (cubeBox G) u (q i)) ∨
      (0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ∧
        (∀ i : CubeIndex G, IsCoordConcaveOnK (cubeBox G) u (q i)) ∧
        (∀ i : CubeIndex G, ∀ x : cubeBox G, 0 ≤ s i x)) ∨
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0 ∧
        (∀ i : CubeIndex G, IsCoordConvexOnK (cubeBox G) u (q i)) ∧
        (∀ i : CubeIndex G, ∀ x : cubeBox G, 0 ≤ s i x)))
    (hγ_pos : 0 < scaleNormSum s)
    (hγ_le : scaleNormSum s ≤
      (Fintype.card (CubeIndex G) : ℝ) /
        (ifsLambda (cubeIFSContractRatio G)) ^ (effectiveHolderExp η)) :
    let fStar := fractalInterpFun (iUnion_cubeIFSMap_cubeBox G ε) (continuous_cubeIFSMap G ε)
      (fun i ↦ (injective_cubeIFSMap G ε i).injOn) (finite_cubeCorners G)
      (cubeCorners_subset_cubeBox G)
      (by rw [interpNodes_cubeIFSMap_cubeCorners]; exact cubeCorners_subset_cubeGridSet G)
      hjoin hwd hs
    ENNReal.ofReal (1 + Real.logb (cubeLambdaZero G) (scaleNormSum s)) ≤
      Metric.lowerBoxDim (graphOf fStar) ∧
    Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
    Metric.upperBoxDim (graphOf fStar) ≤
      ENNReal.ofReal (1 - effectiveHolderExp η +
        Real.logb (ifsLambda (cubeIFSContractRatio G)) (Fintype.card (CubeIndex G) : ℝ)) :=
  boxDimBounds_cubeBox_fifGraph_of_le hm G h2 ε hs_const hq_osc
    (fun i x ↦ fractalInterpFun_functional_eq _ _ _ _ _ _ hjoin hwd hs i x _)
    u hagree hμ0 hμ1 hy₃
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₁ hy₁)
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₂ hy₂)
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₃ hy₃V) hL_ne hregime hγ_pos hγ_le

/-- **Corollary 4.1 (Case (ii)) specialized to `fractalInterpFun`**. -/
theorem boxDimBounds_cubeBox_fractalInterpFun_of_gt {m : ℕ} (hm : 1 ≤ m) (G : CubeGrid m)
    (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u) (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} {η : ℝ} {s q : CubeIndex G → C(cubeBox G, ℝ)}
    (hjoin : IsJoinUp (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hwd : IsRBWellDefined (cubeBox G) (cubeIFSMap G ε) (cubeCorners G) p s q)
    (hs : maxScaleNorm s < 1) (hs_const : ∀ i : CubeIndex G, IsConstMap (s i))
    (hq_osc : ∀ i : CubeIndex G,
      MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η (q i))
    (u : Fin m) {y₁ y₂ y₃ : cubeBox G}
    (hy₁ : y₁.1 ∈ cubeGridSet G) (hy₂ : y₂.1 ∈ cubeGridSet G) (hy₃V : y₃.1 ∈ cubeGridSet G)
    {μ : ℝ} (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL_ne : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hregime : (∀ i : CubeIndex G, IsCoordAffineOnK (cubeBox G) u (q i)) ∨
      (0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ∧
        (∀ i : CubeIndex G, IsCoordConcaveOnK (cubeBox G) u (q i)) ∧
        (∀ i : CubeIndex G, ∀ x : cubeBox G, 0 ≤ s i x)) ∨
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0 ∧
        (∀ i : CubeIndex G, IsCoordConvexOnK (cubeBox G) u (q i)) ∧
        (∀ i : CubeIndex G, ∀ x : cubeBox G, 0 ≤ s i x)))
    (hγ_gt : (Fintype.card (CubeIndex G) : ℝ) /
      (ifsLambda (cubeIFSContractRatio G)) ^ (effectiveHolderExp η) < scaleNormSum s) :
    let fStar := cubeBoxFIF G ε hjoin hwd hs
    ENNReal.ofReal (1 + Real.logb (cubeLambdaZero G) (scaleNormSum s)) ≤
      Metric.lowerBoxDim (graphOf fStar) ∧
    Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
    Metric.upperBoxDim (graphOf fStar) ≤
      ENNReal.ofReal (1 + Real.logb (ifsLambda (cubeIFSContractRatio G)) (scaleNormSum s)) :=
  boxDimBounds_cubeBox_fifGraph_of_gt hm G h2 ε hs_const hq_osc
    (fun i x ↦ fractalInterpFun_functional_eq _ _ _ _ _ _ hjoin hwd hs i x _)
    u hagree hμ0 hμ1 hy₃
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₁ hy₁)
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₂ hy₂)
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₃ hy₃V) hL_ne hregime hγ_gt

/-- **Corollary 4.1 (Case (iii), supercritical branch) specialized to `fractalInterpFun`**. -/
theorem hasBoxDim_uniformCubeGrid_fractalInterpFun_of_gt {m n : ℕ} (hm : 1 ≤ m) (h2 : 2 ≤ n)
    (a b : Fin m → ℝ) (hab : ∀ u, a u < b u)
    (ε : ∀ u : Fin m, Fin ((uniformCubeGrid m n (by omega) a b hab).subdiv u) → Bool)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} {η : ℝ}
    {s q : CubeIndex (uniformCubeGrid m n (by omega) a b hab) →
      C(cubeBox (uniformCubeGrid m n (by omega) a b hab), ℝ)}
    (hjoin : IsJoinUp (cubeBox (uniformCubeGrid m n (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid m n (by omega) a b hab) ε)
      (cubeCorners (uniformCubeGrid m n (by omega) a b hab)) p s q)
    (hwd : IsRBWellDefined (cubeBox (uniformCubeGrid m n (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid m n (by omega) a b hab) ε)
      (cubeCorners (uniformCubeGrid m n (by omega) a b hab)) p s q)
    (hs : maxScaleNorm s < 1) (hs_const : ∀ i, IsConstMap (s i))
    (hq_osc : ∀ i, MemOscSpace (cubeBox (uniformCubeGrid m n (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid m n (by omega) a b hab) ε)
      (cubeIFSContractRatio (uniformCubeGrid m n (by omega) a b hab)) η (q i))
    (u : Fin m) {y₁ y₂ y₃ : cubeBox (uniformCubeGrid m n (by omega) a b hab)}
    (hy₁ : y₁.1 ∈ cubeGridSet (uniformCubeGrid m n (by omega) a b hab))
    (hy₂ : y₂.1 ∈ cubeGridSet (uniformCubeGrid m n (by omega) a b hab))
    (hy₃V : y₃.1 ∈ cubeGridSet (uniformCubeGrid m n (by omega) a b hab))
    {μ : ℝ} (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL_ne : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hregime : (∀ i, IsCoordAffineOnK _ u (q i)) ∨
      (0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ∧
        (∀ i, IsCoordConcaveOnK _ u (q i)) ∧ (∀ i, ∀ x, 0 ≤ s i x)) ∨
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0 ∧
        (∀ i, IsCoordConvexOnK _ u (q i)) ∧ (∀ i, ∀ x, 0 ≤ s i x)))
    (hγ_gt : (n : ℝ) ^ ((m : ℝ) - effectiveHolderExp η) < scaleNormSum s) :
    let G := uniformCubeGrid m n (by omega) a b hab
    let fStar := cubeBoxFIF G ε hjoin hwd hs
    HasBoxDim (graphOf fStar) (1 + Real.log (scaleNormSum s) / Real.log n) ∧
      boxDim (graphOf fStar) = 1 + Real.log (scaleNormSum s) / Real.log n := by
  let G := uniformCubeGrid m n (by omega) a b hab
  exact hasBoxDim_uniformCubeGrid_fifGraph_of_gt hm h2 a b hab ε hs_const hq_osc
    (fun i x ↦ fractalInterpFun_functional_eq _ _ _ _ _ _ hjoin hwd hs i x _)
    u hagree hμ0 hμ1 hy₃
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₁ hy₁)
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₂ hy₂)
    (cubeBox_fractalInterpFun_eq_on_grid G ε hjoin hwd hs y₃ hy₃V) hL_ne hregime hγ_gt

/-- **Corollary 4.1 (Case (iii), subcritical branch) specialized to `fractalInterpFun`**. -/
theorem hasBoxDim_uniformCubeGrid_fractalInterpFun_of_le_one {m n : ℕ} (hm : 1 ≤ m) (h2 : 2 ≤ n)
    (a b : Fin m → ℝ) (hab : ∀ u, a u < b u)
    (ε : ∀ u : Fin m, Fin ((uniformCubeGrid m n (by omega) a b hab).subdiv u) → Bool)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} {η : ℝ}
    {s q : CubeIndex (uniformCubeGrid m n (by omega) a b hab) →
      C(cubeBox (uniformCubeGrid m n (by omega) a b hab), ℝ)}
    (hjoin : IsJoinUp (cubeBox (uniformCubeGrid m n (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid m n (by omega) a b hab) ε)
      (cubeCorners (uniformCubeGrid m n (by omega) a b hab)) p s q)
    (hwd : IsRBWellDefined (cubeBox (uniformCubeGrid m n (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid m n (by omega) a b hab) ε)
      (cubeCorners (uniformCubeGrid m n (by omega) a b hab)) p s q)
    (hs : maxScaleNorm s < 1)
    (hq_osc : ∀ i, MemOscSpace (cubeBox (uniformCubeGrid m n (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid m n (by omega) a b hab) ε)
      (cubeIFSContractRatio (uniformCubeGrid m n (by omega) a b hab)) η (q i))
    (hs_osc : ∀ i, MemOscSpace (cubeBox (uniformCubeGrid m n (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid m n (by omega) a b hab) ε)
      (cubeIFSContractRatio (uniformCubeGrid m n (by omega) a b hab)) η (s i))
    (hη' : effectiveHolderExp η = 1)
    (hγ_le : scaleNormSum s ≤ (n : ℝ) ^ (m - 1)) :
    let G := uniformCubeGrid m n (by omega) a b hab
    let fStar := cubeBoxFIF G ε hjoin hwd hs
    HasBoxDim (graphOf fStar) (m : ℝ) ∧ boxDim (graphOf fStar) = (m : ℝ) :=
  hasBoxDim_uniformCubeGrid_fifGraph_of_le_one hm h2 a b hab ε hq_osc hs_osc
    (fun i x ↦ fractalInterpFun_functional_eq _ _ _ _ _ _ hjoin hwd hs i x _)
    hη' hγ_le

end Corollary41

/-! ### Section 4: Concrete Joint-Satisfiability Instantiation on `unitSquareGrid` -/

section ConcreteCubeInstantiation

/-- **Intended-domain instantiation on `unitSquareGrid` ($m = 2$, $n = 2$, $s_i \equiv 3/4$)**:
constructing a bilinear multivariate FIF on $[0, 1]^2$ interpolating $p(x_0, x_1) = x_0(1 - x_0)$
with alternating signature, $\gamma = 3 > 2$, and exact fractal box dimension
$\dim_{\mathrm{B}}(G_{f^*}) = 1 + \frac{\log 3}{\log 2}$. -/
theorem exists_unitSquareGrid_fif_hasBoxDim :
    ∃ fStar : C(cubeBox unitSquareGrid, ℝ),
      HasBoxDim (graphOf fStar) (1 + Real.log 3 / Real.log 2) ∧
        boxDim (graphOf fStar) = 1 + Real.log 3 / Real.log 2 := by
  let a : Fin 2 → ℝ := fun _ ↦ 0
  let b : Fin 2 → ℝ := fun _ ↦ 1
  have hab : ∀ u : Fin 2, a u < b u := fun _ ↦ by norm_num
  let G := uniformCubeGrid 2 2 (by omega) a b hab
  let ε := evenAlternatingSignature G
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 * (1 - x 0)
  rcases existsUnique_multilinearFIF G (isAlternatingSignature_even G) p (s₀ := 3 / 4)
    (by norm_num) with ⟨fStar, ⟨hfV, hfe⟩, _⟩
  let s : CubeIndex G → C(cubeBox G, ℝ) := fun _ ↦ ContinuousMap.const _ (3 / 4 : ℝ)
  let q : CubeIndex G → C(cubeBox G, ℝ) := fun i ↦ cubeMultilinearOffset G
    (multilinearInterpCoeffs G fun x ↦ p (cubeIFSMap G ε i x) - (3 / 4) * p x)
  have h1lt : 1 < G.subdiv 0 + 1 := by simp [G, uniformCubeGrid_subdiv]
  have h2lt : 2 < G.subdiv 0 + 1 := by simp [G, uniformCubeGrid_subdiv]
  have h2sub : ∀ u : Fin 2, 2 ≤ G.subdiv u := fun u ↦ by simp [G, uniformCubeGrid_subdiv]
  have hnode0 : ∀ u : Fin 2, G.nodes u 0 = 0 := fun u ↦ by
    change a u + ((0 : Fin (G.subdiv u + 1)) : ℝ) * (b u - a u) / (2 : ℝ) = 0; simp [a]
  have hnode1 : G.nodes 0 ⟨1, h1lt⟩ = 1 / 2 := by
    change a 0 + ((⟨1, h1lt⟩ : Fin (G.subdiv 0 + 1)) : ℝ) * (b 0 - a 0) / (2 : ℝ) = 1 / 2
    simp [a, b]
  have hnode2 : G.nodes 0 ⟨2, h2lt⟩ = 1 := by
    change a 0 + ((⟨2, h2lt⟩ : Fin (G.subdiv 0 + 1)) : ℝ) * (b 0 - a 0) / (2 : ℝ) = 1
    simp [a, b]
  let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let z₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hz₁V : z₁ ∈ cubeGridSet G := fun u ↦ by
    fin_cases u <;> exact ⟨0, by simp [z₁, hnode0]⟩
  have hz₂V : z₂ ∈ cubeGridSet G := fun u ↦ by
    fin_cases u
    · exact ⟨⟨2, h2lt⟩, by simp [z₂, hnode2]⟩
    · exact ⟨0, by simp [z₂, hnode0]⟩
  have hz₃V : z₃ ∈ cubeGridSet G := fun u ↦ by
    fin_cases u
    · exact ⟨⟨1, h1lt⟩, by simp [z₃, hnode1]⟩
    · exact ⟨0, by simp [z₃, hnode0]⟩
  let y₁ : cubeBox G := ⟨z₁, cubeGridSet_subset_cubeBox G hz₁V⟩
  let y₂ : cubeBox G := ⟨z₂, cubeGridSet_subset_cubeBox G hz₂V⟩
  let y₃ : cubeBox G := ⟨z₃, cubeGridSet_subset_cubeBox G hz₃V⟩
  have hy₃_comb : y₃.1 = (1 - (1 / 2 : ℝ)) • y₁.1 + (1 / 2 : ℝ) • y₂.1 := by
    ext u; fin_cases u <;> simp [z₁, z₂, z₃, y₁, y₂, y₃]
  have hL_val : p y₃.1 - ((1 - (1 / 2 : ℝ)) * p y₁.1 + (1 / 2 : ℝ) * p y₂.1) = 1 / 4 := by
    simp [p, y₁, y₂, y₃, z₁, z₂, z₃]; norm_num
  have hγ : scaleNormSum s = 3 := by
    have hnorm : ∀ i : CubeIndex G, ‖s i‖ = 3 / 4 := fun i ↦ by
      rw [norm_eq_abs_of_const (cubeBox_nonempty G) (c := 3 / 4) (fun _ ↦ rfl)]; norm_num
    have hcard : Fintype.card (CubeIndex G) = 4 := by
      rw [card_cubeIndex]; simp [G, uniformCubeGrid_subdiv]
    simp [scaleNormSum_def, hnorm, hcard]; norm_num
  have hη1 : effectiveHolderExp 1 = 1 := min_self 1
  have hres := hasBoxDim_uniformCubeGrid_fifGraph_of_gt (by omega : 1 ≤ 2) (by omega : 2 ≤ 2)
    a b hab ε (η := 1) (s := s) (q := q)
    (fun _ ↦ ⟨3 / 4, fun _ ↦ rfl⟩)
    (fun i ↦ memOscSpace_multilinearFun (isCompact_cubeBox G) (cubeBox_nonempty G)
      (cubeIFSContractRatio_pos G (by omega)) (isContractionWith_cubeIFSMap G (by omega)
        h2sub ε) (mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε)) _
      ⟨zero_le_one, le_rfl⟩)
    (fun i x ↦ (hfe i x).trans (by dsimp [s, q]; rfl))
    (0 : Fin 2) (y₁ := y₁) (y₂ := y₂) (y₃ := y₃) (μ := 1 / 2)
    (fun v hv ↦ by
      fin_cases v
      · exact absurd rfl hv
      · simp [y₁, y₂, z₁, z₂])
    (by norm_num) (by norm_num) hy₃_comb (hfV y₁ hz₁V) (hfV y₂ hz₂V) (hfV y₃ hz₃V)
    (by linarith) (Or.inl fun i ↦ isCoordAffineOnK_multilinearFun (cubeBox G) _ 0)
    (by rw [hγ, hη1]; norm_num)
  rw [hγ] at hres
  exact ⟨fStar, hres⟩

end ConcreteCubeInstantiation

end Papers.arxiv_2410_03144
