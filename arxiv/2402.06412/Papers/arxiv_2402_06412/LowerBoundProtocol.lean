module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Alexander Tyurin, Peter
   Richtárik, "Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex
   Distributed Optimization under Function Similarity", arXiv:2402.06412,
   https://arxiv.org/abs/2402.06412. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_06412/README.md.
-/

public import PaperLib.Optimization.FirstOrder.ZeroChain
public import PaperLib.Optimization.FirstOrder.DistributedZeroChain
public import Papers.arxiv_2402_06412.StochasticExecution

/-!
# Zero-Chain Scaling and Compressed Communication Protocols for Lower Bounds

This module formalizes the worst-case zero-chain properties, function class `𝓕_{δ^0, L}`,
dimension-embedded scaled zero-chain objectives, and server-to-worker compressed communication
protocols (`𝒜_{zr}`) of Gruntkowska, Tyurin, and Richtárik (`arXiv:2402.06412`, Section 3 and
Appendix G) on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms, building on
`Optimization.arjevaniHardChain` and `Optimization.arjevaniHardChainWorker`.

## Main declarations

* `Papers.arxiv_2402_06412.lemma_worst_function`, `Papers.arxiv_2402_06412.InFuncClass`,
  `Papers.arxiv_2402_06412.scaledZeroChain`, `Papers.arxiv_2402_06412.scaledZeroChainWorker`,
  `Papers.arxiv_2402_06412.scaledZeroChainEmbed`,
  `Papers.arxiv_2402_06412.scaledZeroChainWorkerEmbed` — zero-chain properties (`Δ^0 = 12`,
  `l_1 = 152`, `γ_∞ = 23`), class `𝓕_{δ^0, L}`, and dimension-embedded scaling.
* `Papers.arxiv_2402_06412.vecSupp`, `Papers.arxiv_2402_06412.maskVec`,
  `Papers.arxiv_2402_06412.ProtocolAlg`, `Papers.arxiv_2402_06412.protocolComprRun`,
  `Papers.arxiv_2402_06412.protocolRun`, `Papers.arxiv_2402_06412.IsZeroRespecting`,
  `Papers.arxiv_2402_06412.IsZeroRespectingLiteralUniversal`,
  `Papers.arxiv_2402_06412.literalUniversal_zeroRespecting_forces_zero` — downlink protocols,
  zero-respecting class `𝒜_{zr}`, algorithmic witnesses, and universal-quantifier counterexample.

## Source correspondence

* `arXiv:2402.06412` (`neurips_2024.tex`): `\label{sec:lower_bound}`,
  `\label{alg:protocol_compr}`.

## Formalization notes

* In `\label{def:alg_class}` (`neurips_2024.tex` lines 2525–2541), item 4 quantifies universally
  over internal query sequences `\hat{g}_{i,1}^{k+1}, \hat{g}_{i,2}^{k+1}, \dots`. Setting
  `\hat{g}_{i,j}^{k+1} = 0` satisfies every support premise and forces `g_i^{k+1} = 0` and
  `x^k = 0` (`literalUniversal_zeroRespecting_forces_zero`), excluding distributed gradient
  descent whenever `∇f_i(0) ≠ 0`. `IsZeroRespecting` uses existential query quantification.
-/

public section

open MeasureTheory ProbabilityTheory BigOperators
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2402_06412

/-! ### 1. Worst-case zero-chain properties, function class `𝓕_{δ^0, L}`, and scaling -/

/-- Explicit optimality-gap constant `Δ^0 = 12` for `Optimization.arjevaniHardChain`. -/
def worstFuncDelta0 : ℝ := 12
theorem worstFuncDelta0_def : worstFuncDelta0 = 12 := by unfold worstFuncDelta0; rfl
/-- Explicit smoothness constant `l_1 = 152` for `Optimization.arjevaniHardChain`. -/
def worstFuncSmooth : ℝ := 152
theorem worstFuncSmooth_def : worstFuncSmooth = 152 := by unfold worstFuncSmooth; rfl
/-- Explicit `ℓ_∞` gradient bound `γ_∞ = 23` for `Optimization.arjevaniHardChain`. -/
def worstFuncGradInf : ℝ := 23
theorem worstFuncGradInf_def : worstFuncGradInf = 23 := by unfold worstFuncGradInf; rfl

/-- Packaged properties of `Optimization.arjevaniHardChain T`: bounded global gap `12 * T`,
`152`-smoothness, `ℓ_∞` gradient bound `23`, single-coordinate progress increment, and unit
gradient norm lower bound whenever `Optimization.progressIndex 0 x < T`. -/
theorem lemma_worst_function (T : ℕ) : BddBelow (Set.range (Optimization.arjevaniHardChain T)) ∧
      Optimization.arjevaniHardChain T 0 -
        sInf (Set.range (Optimization.arjevaniHardChain T)) ≤ worstFuncDelta0 * (T : ℝ) ∧
      IsSmooth worstFuncSmooth (Optimization.arjevaniHardChain T) ∧
      (∀ x, ‖(gradient (Optimization.arjevaniHardChain T) x).ofLp‖ ≤ worstFuncGradInf) ∧
      (∀ x, Optimization.progressIndex 0 (gradient (Optimization.arjevaniHardChain T) x) ≤
        Optimization.progressIndex 0 x + 1) ∧
      (∀ x, Optimization.progressIndex 0 x < T →
        1 < ‖gradient (Optimization.arjevaniHardChain T) x‖) :=
  ⟨Optimization.bddBelow_range_arjevaniHardChain T,
    by simpa [worstFuncDelta0_def] using Optimization.arjevaniHardChain_zero_sub_sInf_le T,
    isSmooth_iff.mpr ⟨by norm_num [worstFuncSmooth_def],
      Optimization.differentiable_arjevaniHardChain T, fun x y ↦
        worstFuncSmooth_def.symm ▸ Optimization.norm_gradient_arjevaniHardChain_sub_le T x y⟩,
    fun x ↦ (pi_norm_le_iff_of_nonneg (by norm_num [worstFuncGradInf_def])).mpr fun j ↦ by
      simpa [Real.norm_eq_abs, Optimization.gradient_arjevaniHardChain, worstFuncGradInf_def] using
        Optimization.norm_arjevaniHardChainGrad_apply_le T x j,
    fun x ↦ (Optimization.gradient_arjevaniHardChain T x ▸
      Optimization.progressIndex_arjevaniHardChainGrad_le T x).trans (Nat.add_le_add_right
        (Optimization.progressIndex_antitone x (by norm_num)) 1),
    fun _ hx ↦ Optimization.one_lt_norm_gradient_arjevaniHardChain_of_progressIndex_lt hx⟩

/-- Smooth bounded-gap function class `𝓕_{δ^0, L}`: `f : ℝ^d → ℝ` is `L`-smooth, bounded below on
`ℝ^d`, and satisfies `f(0) - inf_x f(x) ≤ δ^0`. -/
def InFuncClass {d : ℕ} (δ0 L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsSmooth L f ∧ HasLowerBound f ∧ f 0 - sInf (Set.range f) ≤ δ0
theorem inFuncClass_def {d : ℕ} (δ0 L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    InFuncClass δ0 L f = (IsSmooth L f ∧ HasLowerBound f ∧ f 0 - sInf (Set.range f) ≤ δ0) := by
  unfold InFuncClass; rfl
@[simp] theorem inFuncClass_iff {d : ℕ} {δ0 L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    InFuncClass δ0 L f ↔ IsSmooth L f ∧ HasLowerBound f ∧ f 0 - sInf (Set.range f) ≤ δ0 := by
  unfold InFuncClass; rfl
theorem InFuncClass.isSmooth {d : ℕ} {δ0 L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : InFuncClass δ0 L f) : IsSmooth L f := (inFuncClass_iff.mp hf).1
theorem InFuncClass.hasLowerBound {d : ℕ} {δ0 L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : InFuncClass δ0 L f) : HasLowerBound f := (inFuncClass_iff.mp hf).2.1
theorem InFuncClass.zero_sub_sInf_le {d : ℕ} {δ0 L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : InFuncClass δ0 L f) : f 0 - sInf (Set.range f) ≤ δ0 := (inFuncClass_iff.mp hf).2.2

/-- `HasLowerBound f` is equivalent to `BddBelow (Set.range f)`. -/
theorem hasLowerBound_iff_bddBelow_range {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasLowerBound f ↔ BddBelow (Set.range f) := by
  rw [hasLowerBound_iff]; exact ⟨fun ⟨fStar, hb⟩ ↦ ⟨fStar, by rintro _ ⟨x, rfl⟩; exact hb.le x⟩,
    fun ⟨fStar, hb⟩ ↦ ⟨fStar, isBoundedBelowBy_iff.mpr fun x ↦ hb ⟨x, rfl⟩⟩⟩

/-- Every `f ∈ 𝓕_{δ^0, L}` is bounded below by `sInf (Set.range f)` with `initGap` `≤ δ^0`. -/
theorem InFuncClass.isBoundedBelowBy_sInf {d : ℕ} {δ0 L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : InFuncClass δ0 L f) :
    IsBoundedBelowBy (sInf (Set.range f)) f ∧ initGap f (sInf (Set.range f)) 0 ≤ δ0 :=
  have hbdd := hasLowerBound_iff_bddBelow_range.mp hf.hasLowerBound
  ⟨isBoundedBelowBy_iff.mpr fun x ↦ csInf_le hbdd ⟨x, rfl⟩,
    by simpa [initGap_apply] using hf.zero_sub_sInf_le⟩

/-- Truncation of a vector `x ∈ ℝ^d` to its first `T` coordinates (`T ≤ d`). -/
def truncVec {T d : ℕ} (hTd : T ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 fun j : Fin T ↦ x (Fin.castLE hTd j)
@[simp] private lemma truncVec_apply {T d : ℕ} (hTd : T ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin T) : truncVec hTd x j = x (Fin.castLE hTd j) := rfl
@[simp] private lemma truncVec_zero {T d : ℕ} (hTd : T ≤ d) :
    truncVec hTd (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext j; simp
@[simp] private lemma truncVec_refl {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) :
    truncVec le_rfl x = x := by ext j; simp

/-- Zero-padding of a vector `y ∈ ℝ^T` into `ℝ^d`. -/
def padVec {T d : ℕ} (y : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦ if hk : k.val < T then y ⟨k.val, hk⟩ else 0
@[simp] private lemma padVec_apply {T d : ℕ} (y : EuclideanSpace ℝ (Fin T)) (k : Fin d) :
    (padVec y : EuclideanSpace ℝ (Fin d)) k = if hk : k.val < T then y ⟨k.val, hk⟩ else 0 := rfl
@[simp] private lemma truncVec_padVec {T d : ℕ} (hTd : T ≤ d) (y : EuclideanSpace ℝ (Fin T)) :
    truncVec hTd (padVec y) = y := by ext j; simp [j.isLt]
private lemma norm_truncVec_le {T d : ℕ} (hTd : T ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖truncVec hTd x‖ ≤ ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (truncVec hTd x)), ← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_le_sqrt ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, show (∑ j : Fin T, ‖truncVec hTd x j‖ ^ 2) =
    ∑ k ∈ Finset.univ.map (Fin.castLEEmb hTd), ‖x k‖ ^ 2 by rw [Finset.sum_map]; rfl]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
private lemma inner_padVec_left {T d : ℕ} (hTd : T ≤ d) (y : EuclideanSpace ℝ (Fin T))
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪(padVec y : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = ⟪y, truncVec hTd v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [padVec_apply, truncVec_apply, RCLike.inner_apply, conj_trivial]
  rw [show (∑ j : Fin T, v (Fin.castLE hTd j) * y j) = ∑ k ∈ Finset.univ.map (Fin.castLEEmb hTd),
      v k * (if hk : k.val < T then y ⟨k.val, hk⟩ else 0) by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
  simp [show ¬ k.val < T from fun hlt ↦
    hk (Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)]
private lemma norm_padVec {T d : ℕ} (hTd : T ≤ d) (y : EuclideanSpace ℝ (Fin T)) :
    ‖(padVec y : EuclideanSpace ℝ (Fin d))‖ = ‖y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (padVec y : EuclideanSpace ℝ (Fin d))),
    ← Real.sqrt_sq (norm_nonneg y), ← real_inner_self_eq_norm_sq, inner_padVec_left hTd,
    truncVec_padVec, real_inner_self_eq_norm_sq]

/-- Zero-padding preserves the zero-threshold coordinate progress index when `T ≤ d`. -/
theorem progressIndex_padVec {T d : ℕ} (hTd : T ≤ d) (y : EuclideanSpace ℝ (Fin T)) :
    Optimization.progressIndex 0 (padVec y : EuclideanSpace ℝ (Fin d)) =
      Optimization.progressIndex 0 y := by
  refine le_antisymm (Optimization.progressIndex_zero_le_iff.mpr fun k hk ↦ ?_)
    (Optimization.progressIndex_zero_le_iff.mpr fun j hj ↦ ?_)
  · rw [padVec_apply]; split_ifs with hlt
    · exact Optimization.apply_eq_zero_of_progressIndex_zero_le (i := ⟨k.val, hlt⟩) hk
    · rfl
  · simpa [j.isLt] using Optimization.apply_eq_zero_of_progressIndex_zero_le
      (x := (padVec y : EuclideanSpace ℝ (Fin d))) (i := Fin.castLE hTd j) hj

/-- Truncating to the first `T` coordinates does not increase the zero-threshold progress index. -/
theorem progressIndex_truncVec_le {T d : ℕ} (hTd : T ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    Optimization.progressIndex 0 (truncVec hTd x) ≤ Optimization.progressIndex 0 x :=
  Optimization.progressIndex_zero_le_iff.mpr fun j hj ↦
    Optimization.apply_eq_zero_of_progressIndex_zero_le (i := Fin.castLE hTd j) hj

private noncomputable def truncCLM {T d : ℕ} (hTd : T ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin T) :=
  LinearMap.toContinuousLinearMap
    { toFun := truncVec hTd, map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
private lemma hasGradientAt_comp_scale_trunc {T d : ℕ} (hTd : T ≤ d) (c a : ℝ)
    {G : EuclideanSpace ℝ (Fin T) → ℝ} (hG : Differentiable ℝ G) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z ↦ c * G (a • truncVec hTd z))
      ((c * a) • (padVec (gradient G (a • truncVec hTd x)) : EuclideanSpace ℝ (Fin d))) x := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin T) := a • truncCLM hTd
  have hf := ((hG (L x)).hasGradientAt.hasFDerivAt.comp x (L.hasFDerivAt (x := x))).const_mul c
  refine hasGradientAt_iff_hasFDerivAt.mpr (hf.congr_fderiv ?_)
  ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply,
    show ∀ z, L z = a • truncVec hTd z from fun _ ↦ rfl, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, real_inner_smul_right, real_inner_smul_left, inner_padVec_left hTd]; ring

/-- Scaled worst-case zero-chain objective `f(x) = (L λ^2 / 152) F_T(x / λ)` on `ℝ^T`. -/
noncomputable def scaledZeroChain (L lam : ℝ) (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) : ℝ :=
  (L * lam ^ 2 / 152) * Optimization.arjevaniHardChain T (lam⁻¹ • x)
@[simp] theorem scaledZeroChain_apply (L lam : ℝ) (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    scaledZeroChain L lam T x =
      (L * lam ^ 2 / 152) * Optimization.arjevaniHardChain T (lam⁻¹ • x) := by
  unfold scaledZeroChain; rfl

/-- Scaled cyclic worker component `f_i(x) = (n L λ^2 / 152) F_{n, T, i}(x / λ)` on `ℝ^T`. -/
noncomputable def scaledZeroChainWorker (n : ℕ) (L lam : ℝ) (T : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ((n : ℝ) * L * lam ^ 2 / 152) * Optimization.arjevaniHardChainWorker n T i (lam⁻¹ • x)
@[simp] theorem scaledZeroChainWorker_apply (n : ℕ) (L lam : ℝ) (T : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin T)) : scaledZeroChainWorker n L lam T i x =
      ((n : ℝ) * L * lam ^ 2 / 152) * Optimization.arjevaniHardChainWorker n T i (lam⁻¹ • x) := by
  unfold scaledZeroChainWorker; rfl

/-- Ambient-dimension (`d ≥ T`) scaled zero-chain objective acting on the first `T` coordinates. -/
noncomputable def scaledZeroChainEmbed {T d : ℕ} (hTd : T ≤ d) (L lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := scaledZeroChain L lam T (truncVec hTd x)
@[simp] private lemma scaledZeroChainEmbed_apply {T d : ℕ} (hTd : T ≤ d) (L lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scaledZeroChainEmbed hTd L lam x = scaledZeroChain L lam T (truncVec hTd x) := rfl
@[simp] theorem scaledZeroChainEmbed_refl {T : ℕ} (L lam : ℝ) :
    scaledZeroChainEmbed (le_rfl : T ≤ T) L lam = scaledZeroChain L lam T := by ext x; simp

/-- Ambient-dimension (`d ≥ T`) scaled worker zero-chain objectives on the first `T` coordinates. -/
noncomputable def scaledZeroChainWorkerEmbed {T d : ℕ} (hTd : T ≤ d) (n : ℕ) (L lam : ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  scaledZeroChainWorker n L lam T i (truncVec hTd x)
@[simp] private lemma scaledZeroChainWorkerEmbed_apply {T d : ℕ} (hTd : T ≤ d) (n : ℕ) (L lam : ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) : scaledZeroChainWorkerEmbed hTd n L lam i x =
      scaledZeroChainWorker n L lam T i (truncVec hTd x) := rfl
@[simp] theorem scaledZeroChainWorkerEmbed_refl {T : ℕ} (n : ℕ) (L lam : ℝ) :
    scaledZeroChainWorkerEmbed (le_rfl : T ≤ T) n L lam = scaledZeroChainWorker n L lam T := by
  ext i x; simp

/-- Averaging `scaledZeroChainWorkerEmbed` across `n > 0` workers gives `scaledZeroChainEmbed`. -/
theorem avgObj_scaledZeroChainWorkerEmbed {T d n : ℕ} (hTd : T ≤ d) (hn : 0 < n) (L lam : ℝ) :
    avgObj (scaledZeroChainWorkerEmbed hTd n L lam) = scaledZeroChainEmbed hTd L lam := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext x; rw [avgObj_apply]
  simp only [scaledZeroChainWorkerEmbed_apply, scaledZeroChainWorker_apply,
    scaledZeroChainEmbed_apply, scaledZeroChain_apply, ← Finset.mul_sum,
    Optimization.sum_arjevaniHardChainWorker hn T]
  field_simp [hn']
private lemma gradient_scaledZeroChainEmbed {T d : ℕ} (hTd : T ≤ d) {L lam : ℝ} (hlam : lam ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) : gradient (scaledZeroChainEmbed hTd L lam) x = (L * lam / 152) •
        padVec (gradient (Optimization.arjevaniHardChain T) (lam⁻¹ • truncVec hTd x)) := by
  have hg := (hasGradientAt_comp_scale_trunc hTd (L * lam ^ 2 / 152) lam⁻¹
    (Optimization.differentiable_arjevaniHardChain T) x).gradient
  have hfn : (fun z ↦ (L * lam ^ 2 / 152) *
      Optimization.arjevaniHardChain T (lam⁻¹ • truncVec hTd z)) =
      scaledZeroChainEmbed hTd L lam := by ext z; simp
  simpa [hfn, show (L * lam ^ 2 / 152) * lam⁻¹ = L * lam / 152 by field_simp [hlam]] using hg

/-- Explicit gradient formula for the embedded scaled worker zero-chain objective
`scaledZeroChainWorkerEmbed`. -/
theorem gradient_scaledZeroChainWorkerEmbed {T d n : ℕ} (hTd : T ≤ d) {L lam : ℝ}
    (hlam : lam ≠ 0) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (scaledZeroChainWorkerEmbed hTd n L lam i) x = ((n : ℝ) * L * lam / 152) •
        padVec (gradient (Optimization.arjevaniHardChainWorker n T i)
          (lam⁻¹ • truncVec hTd x)) := by
  have hg := (hasGradientAt_comp_scale_trunc hTd ((n : ℝ) * L * lam ^ 2 / 152) lam⁻¹
    (Optimization.differentiable_arjevaniHardChainWorker n T i) x).gradient
  have hfn : (fun z ↦ ((n : ℝ) * L * lam ^ 2 / 152) *
      Optimization.arjevaniHardChainWorker n T i (lam⁻¹ • truncVec hTd z)) =
      scaledZeroChainWorkerEmbed hTd n L lam i := by ext z; simp
  simpa [hfn, show ((n : ℝ) * L * lam ^ 2 / 152) * lam⁻¹ = (n : ℝ) * L * lam / 152 by
    field_simp [hlam]] using hg

/-- Function-class membership `𝓕_{δ^0, L}`, quadratic gradient upper bound, and strict
pre-discovery gradient lower bound for the embedded scaled zero-chain objective. -/
theorem scaledZeroChainEmbed_inFuncClass_and_bounds {T d : ℕ} (hTd : T ≤ d) {δ0 L lam : ℝ}
    (hL : 0 < L) (hlam : 0 < lam) (hT_le : (T : ℝ) ≤ δ0 * 152 / (L * lam ^ 2 * 12)) :
    InFuncClass δ0 L (scaledZeroChainEmbed hTd L lam) ∧
      (∀ x, ‖gradient (scaledZeroChainEmbed hTd L lam) x‖ ^ 2 ≤
        (L * lam / 152) ^ 2 * ((T : ℝ) * 23 ^ 2)) ∧
      (∀ x, Optimization.progressIndex 0 (truncVec hTd x) < T →
        L ^ 2 * lam ^ 2 / 152 ^ 2 < ‖gradient (scaledZeroChainEmbed hTd L lam) x‖ ^ 2) := by
  set f := scaledZeroChainEmbed hTd L lam
  have hdiff : Differentiable ℝ f := fun x ↦ by
    have hf_eq : f = fun z ↦ (L * lam ^ 2 / 152) *
        Optimization.arjevaniHardChain T (lam⁻¹ • truncVec hTd z) := by ext z; simp [f]
    rw [hf_eq]; exact (hasGradientAt_comp_scale_trunc hTd (L * lam ^ 2 / 152) lam⁻¹
      (Optimization.differentiable_arjevaniHardChain T) x).differentiableAt
  have hsmooth : IsSmooth L f := isSmooth_iff.mpr ⟨hL.le, hdiff, fun x y ↦ by
    rw [gradient_scaledZeroChainEmbed hTd hlam.ne' x, gradient_scaledZeroChainEmbed hTd hlam.ne' y,
      ← smul_sub]
    have hpad : (padVec (gradient (Optimization.arjevaniHardChain T) (lam⁻¹ • truncVec hTd x)) :
          EuclideanSpace ℝ (Fin d)) -
        padVec (gradient (Optimization.arjevaniHardChain T) (lam⁻¹ • truncVec hTd y)) =
        padVec (gradient (Optimization.arjevaniHardChain T) (lam⁻¹ • truncVec hTd x) -
          gradient (Optimization.arjevaniHardChain T) (lam⁻¹ • truncVec hTd y)) := by
      ext k; simp only [PiLp.sub_apply, padVec_apply]; split_ifs <;> simp
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hpad, norm_padVec hTd]
    have hsub_tr : lam⁻¹ • truncVec hTd x - lam⁻¹ • truncVec hTd y =
        lam⁻¹ • truncVec hTd (x - y) := by ext j; simp [mul_sub]
    calc (L * lam / 152) *
          ‖gradient (Optimization.arjevaniHardChain T) (lam⁻¹ • truncVec hTd x) -
            gradient (Optimization.arjevaniHardChain T) (lam⁻¹ • truncVec hTd y)‖
        ≤ (L * lam / 152) * (152 * ‖lam⁻¹ • truncVec hTd x - lam⁻¹ • truncVec hTd y‖) :=
          mul_le_mul_of_nonneg_left (Optimization.norm_gradient_arjevaniHardChain_sub_le T _ _)
            (by positivity)
      _ = L * ‖truncVec hTd (x - y)‖ := by
          rw [hsub_tr, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
          field_simp [hlam.ne']
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_left (norm_truncVec_le hTd (x - y)) hL.le⟩
  have hc_pos : 0 < L * lam ^ 2 / 152 := by positivity
  have hgap_x : ∀ x, f 0 - (L * lam ^ 2 / 152) * (12 * (T : ℝ)) ≤ f x := fun x ↦ by
    have h0 : f 0 - f x = (L * lam ^ 2 / 152) * (Optimization.arjevaniHardChain T 0 -
        Optimization.arjevaniHardChain T (lam⁻¹ • truncVec hTd x)) := by simp [f, mul_sub]
    linarith [mul_le_mul_of_nonneg_left
      (Optimization.arjevaniHardChain_zero_sub_le T (lam⁻¹ • truncVec hTd x)) hc_pos.le]
  have hsInf_ge : f 0 - (L * lam ^ 2 / 152) * (12 * (T : ℝ)) ≤ sInf (Set.range f) :=
    le_csInf (Set.range_nonempty f) (by rintro _ ⟨x, rfl⟩; exact hgap_x x)
  have hgap_δ0 : f 0 - sInf (Set.range f) ≤ δ0 := by
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hT_le (by norm_num : (0 : ℝ) ≤ 12)) hc_pos.le
    have h2 : (L * lam ^ 2 / 152) * (12 * (δ0 * 152 / (L * lam ^ 2 * 12))) = δ0 := by
      field_simp [hL.ne', hlam.ne']
    linarith
  refine ⟨inFuncClass_iff.mpr ⟨hsmooth,
    hasLowerBound_iff.mpr ⟨_, isBoundedBelowBy_iff.mpr hgap_x⟩, hgap_δ0⟩, fun x ↦ ?_,
    fun x hprog ↦ ?_⟩
  · rw [gradient_scaledZeroChainEmbed hTd hlam.ne' x, norm_smul,
      Real.norm_of_nonneg (by positivity), norm_padVec hTd, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _); rw [PiLp.norm_sq_eq_of_L2]
    exact (Finset.sum_le_sum (g := fun _ : Fin T ↦ (23 : ℝ) ^ 2) fun k _ ↦ by
      rw [Real.norm_eq_abs, Optimization.gradient_arjevaniHardChain]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (Optimization.norm_arjevaniHardChainGrad_apply_le T _ k) 2).trans_eq (by simp)
  · rw [gradient_scaledZeroChainEmbed hTd hlam.ne' x, norm_smul,
      Real.norm_of_nonneg (by positivity), norm_padVec hTd, mul_pow]
    have hprog' : Optimization.progressIndex 0 (lam⁻¹ • truncVec hTd x) < T := by
      rwa [Optimization.progressIndex_zero_smul_of_ne_zero (inv_ne_zero hlam.ne')]
    have hgt1 := Optimization.one_lt_norm_gradient_arjevaniHardChain_of_progressIndex_lt hprog'
    calc L ^ 2 * lam ^ 2 / 152 ^ 2 = (L * lam / 152) ^ 2 * 1 := by ring
      _ < (L * lam / 152) ^ 2 *
          ‖gradient (Optimization.arjevaniHardChain T) (lam⁻¹ • truncVec hTd x)‖ ^ 2 :=
        mul_lt_mul_of_pos_left (by nlinarith) (by positivity)

/-- Membership in `𝓕_{δ^0, L}`, worker averaging identity, and pre-discovery gradient lower bound
for `scaledZeroChain` at `T = ⌊δ^0 * 152 / (L * λ^2 * 12)⌋₊`. -/
theorem scaledZeroChain_inFuncClass {n : ℕ} (hn : 0 < n) {δ0 L lam : ℝ} (hδ0 : 0 < δ0)
    (hL : 0 < L) (hlam : 0 < lam) : let T := ⌊δ0 * 152 / (L * lam ^ 2 * 12)⌋₊
    InFuncClass δ0 L (scaledZeroChain L lam T) ∧
      avgObj (scaledZeroChainWorker n L lam T) = scaledZeroChain L lam T ∧
      (∀ x : EuclideanSpace ℝ (Fin T), Optimization.progressIndex 0 x < T →
        L ^ 2 * lam ^ 2 / 152 ^ 2 < ‖gradient (scaledZeroChain L lam T) x‖ ^ 2) := by
  intro T; obtain ⟨hfc, _, hgrad⟩ := scaledZeroChainEmbed_inFuncClass_and_bounds (le_rfl : T ≤ T)
    hL hlam (Nat.floor_le (by positivity))
  exact ⟨by simpa using hfc, by simpa using avgObj_scaledZeroChainWorkerEmbed le_rfl hn L lam,
    fun x hx ↦ by simpa using hgrad x (by simpa using hx)⟩

/-! ### 2. Server-to-worker communication protocols, `𝒜_{zr}`, and quantifier counterexample -/

/-- Coordinate support `{j ∈ Fin d | x_j ≠ 0}` of a vector `x ∈ ℝ^d`. -/
def vecSupp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Set (Fin d) := {j : Fin d | x j ≠ 0}
theorem vecSupp_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    vecSupp x = {j : Fin d | x j ≠ 0} := by unfold vecSupp; rfl
@[simp] theorem mem_vecSupp_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {j : Fin d} :
    j ∈ vecSupp x ↔ x j ≠ 0 := by unfold vecSupp; rfl
@[simp] theorem vecSupp_zero (d : ℕ) : vecSupp (0 : EuclideanSpace ℝ (Fin d)) = ∅ := by ext j; simp
theorem vecSupp_eq_empty_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} : vecSupp x = ∅ ↔ x = 0 := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h ↦ by ext j; by_contra hne; exact h j (mem_vecSupp_iff.mpr hne),
    fun hx j ↦ by simp [hx]⟩
theorem coordProgress_le_iff_vecSupp_subset {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {q : ℕ} :
    Optimization.progressIndex 0 x ≤ q ↔ vecSupp x ⊆ {j : Fin d | j.val < q} := by
  rw [Optimization.progressIndex_zero_le_iff]
  exact ⟨fun h j hj ↦ by by_contra hge; exact (mem_vecSupp_iff.mp hj) (h j (Nat.le_of_not_lt hge)),
    fun h j hj ↦ by by_contra hne; exact Nat.not_lt.mpr hj (h (mem_vecSupp_iff.mpr hne))⟩
theorem vecSupp_smul_subset {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vecSupp (c • x) ⊆ vecSupp x := fun _ hj ↦
  mem_vecSupp_iff.mpr (right_ne_zero_of_mul (by simpa using mem_vecSupp_iff.mp hj))
theorem vecSupp_sum_subset {ι : Type*} {d : ℕ} (s : Finset ι) (v : ι → EuclideanSpace ℝ (Fin d)) :
    vecSupp (∑ a ∈ s, v a) ⊆ ⋃ a ∈ s, vecSupp (v a) := fun j hj ↦ by
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by simpa using mem_vecSupp_iff.mp hj : (∑ a ∈ s, v a j) ≠ 0)
  exact Set.mem_biUnion ha (mem_vecSupp_iff.mpr hne)

/-- Coordinatewise multiplicative sparsification `(maskVec s η)_j = s_j * η_j`. -/
def maskVec {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (η : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ s j * η j
theorem maskVec_def {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (η : Fin d → ℝ) :
    maskVec s η = WithLp.toLp 2 fun j : Fin d ↦ s j * η j := by unfold maskVec; rfl
@[simp] theorem maskVec_apply {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (η : Fin d → ℝ) (j : Fin d) :
    maskVec s η j = s j * η j := by unfold maskVec; rfl
@[simp] theorem maskVec_zero_left {d : ℕ} (η : Fin d → ℝ) :
    maskVec (0 : EuclideanSpace ℝ (Fin d)) η = 0 := by ext j; simp
theorem vecSupp_maskVec_subset {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (η : Fin d → ℝ) :
    vecSupp (maskVec s η) ⊆ vecSupp s := fun _ hj ↦
  mem_vecSupp_iff.mpr (left_ne_zero_of_mul (by simpa using mem_vecSupp_iff.mp hj))

/-- Measurability of coordinatewise multiplicative sparsification `maskVec (s a) (η a)`. -/
theorem measurable_maskVec {d : ℕ} {α : Type*} [MeasurableSpace α]
    {s : α → EuclideanSpace ℝ (Fin d)} {η : α → Fin d → ℝ} (hs : Measurable s)
    (hη : Measurable η) : Measurable (fun a ↦ maskVec (s a) (η a)) := by
  rw [funext fun a ↦ maskVec_def (s a) (η a)]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply j).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hs)).mul
      ((measurable_pi_apply j).comp hη))

/-- Algorithmic mappings `(B_1^k, B_{2,i}^k, L_i^k)_{k ≥ 0}` of the server-to-worker
communication protocol on `n` workers and ambient dimension `d`. -/
structure ProtocolAlg (n d : ℕ) where
  /-- Server iterate mapping `B_1^k : (ℝ^d)^{k × n} → ℝ^d`. -/
  B1 : ∀ k : ℕ, (Fin k → Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)
  /-- Server worker-message mapping `B_{2,i}^k : (ℝ^d)^{k × n} → ℝ^d`. -/
  B2 : ∀ k : ℕ, Fin n → (Fin k → Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)
  /-- Worker local gradient-oracle mapping `L_i^k(∇f_i, \bar{s}_i^0, …, \bar{s}_i^k)`. -/
  L : ∀ k : ℕ, Fin n → (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
    (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)

/-- Prefix restriction of a `k`-round history `h : Fin k → α` to `r ≤ k` rounds. -/
@[expose] def histPrefix {α : Type*} {k : ℕ} (h : Fin k → α) (r : ℕ) (hr : r ≤ k) : Fin r → α :=
  fun t ↦ h (Fin.castLE hr t)

@[simp] theorem histPrefix_apply {α : Type*} {k : ℕ} (h : Fin k → α) (r : ℕ) (hr : r ≤ k)
    (t : Fin r) : histPrefix h r hr t = h (Fin.castLE hr t) := by
  unfold histPrefix; rfl

/-- Accumulated worker message history `(g_i^1, …, g_i^k)` across `k` rounds of the server-to-worker
compressed communication protocol with compressors `C`. -/
noncomputable def protocolComprG {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ProtocolAlg n d) (C : ℕ → Fin n → Compressor Ω d) :
    ∀ k : ℕ, Ω → Fin k → Fin n → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ t ↦ Fin.elim0 t
  | k + 1 => fun ω ↦ Fin.snoc (protocolComprG f A C k ω) fun i ↦ A.L k i (gradient (f i))
      fun r : Fin (k + 1) ↦ C r.val i ω (A.B2 r.val i
        (histPrefix (protocolComprG f A C k ω) r.val (Nat.le_of_lt_succ r.isLt)))

/-- Server model iterate `x^k = B_1^k(g^1, …, g^k)` of the protocol with compressors `C`. -/
noncomputable def protocolComprRun {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ProtocolAlg n d) (C : ℕ → Fin n → Compressor Ω d) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) := A.B1 k (protocolComprG f A C k ω)
theorem protocolComprRun_eq {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ProtocolAlg n d) (C : ℕ → Fin n → Compressor Ω d) (k : ℕ) (ω : Ω) :
    protocolComprRun f A C k ω = A.B1 k (protocolComprG f A C k ω) := by
  unfold protocolComprRun; rfl
@[simp] theorem protocolComprG_castSucc {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (A : ProtocolAlg n d)
    (C : ℕ → Fin n → Compressor Ω d) (k : ℕ) (ω : Ω) (r : Fin k) (i : Fin n) :
    protocolComprG f A C (k + 1) ω r.castSucc i = protocolComprG f A C k ω r i := by
  simp [protocolComprG]
private lemma histPrefix_protocolComprG {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (A : ProtocolAlg n d)
    (C : ℕ → Fin n → Compressor Ω d) {r k : ℕ} (hr : r ≤ k) (ω : Ω) :
    histPrefix (protocolComprG f A C k ω) r hr = protocolComprG f A C r ω := by
  induction k with
  | zero => obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr; ext t; exact Fin.elim0 t
  | succ m ih =>
    rcases eq_or_lt_of_le hr with rfl | hlt
    · rfl
    · have hrm := Nat.lt_succ_iff.mp hlt
      rw [← ih hrm]; funext t i; exact protocolComprG_castSucc f A C m ω (Fin.castLE hrm t) i
@[simp] theorem protocolComprG_last {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (A : ProtocolAlg n d)
    (C : ℕ → Fin n → Compressor Ω d) (k : ℕ) (ω : Ω) (i : Fin n) :
    protocolComprG f A C (k + 1) ω (Fin.last k) i = A.L k i (gradient (f i)) fun r : Fin (k + 1) ↦
      C r.val i ω (A.B2 r.val i (protocolComprG f A C r.val ω)) := by
  dsimp only [protocolComprG]; rw [Fin.snoc_last]; congr 1; ext r j
  rw [histPrefix_protocolComprG f A C (Nat.le_of_lt_succ r.isLt) ω]

/-- Accumulated worker message history `(g_i^1, …, g_i^k)` of the coordinate-sparsification
protocol with multiplicative masks `η`. -/
noncomputable def protocolG {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ProtocolAlg n d) (η : ℕ → Ω → Fin n → Fin d → ℝ) :
    ∀ k : ℕ, Ω → Fin k → Fin n → EuclideanSpace ℝ (Fin d) :=
  protocolComprG f A fun k i ω s ↦ maskVec s (η k ω i)

/-- Server model iterate `x^k = B_1^k(g^1, …, g^k)` of the sparsification protocol. -/
noncomputable def protocolRun {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ProtocolAlg n d) (η : ℕ → Ω → Fin n → Fin d → ℝ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) := protocolComprRun f A (fun k' i ω' s ↦ maskVec s (η k' ω' i)) k ω

/-- Sparsified vector `\bar{s}_i^k` (`[\bar{s}_i^k]_j = [s_i^k]_j * η_{i,j}^k`) sent to `i`. -/
noncomputable def protocolSparsifiedMsg {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (A : ProtocolAlg n d)
    (η : ℕ → Ω → Fin n → Fin d → ℝ) (k : ℕ) (i : Fin n) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  maskVec (A.B2 k i (protocolG f A η k ω)) (η k ω i)
theorem protocolRun_eq {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ProtocolAlg n d) (η : ℕ → Ω → Fin n → Fin d → ℝ) (k : ℕ) (ω : Ω) :
    protocolRun f A η k ω = A.B1 k (protocolG f A η k ω) := by
  unfold protocolRun protocolG protocolComprRun; rfl
theorem protocolSparsifiedMsg_eq {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ProtocolAlg n d) (η : ℕ → Ω → Fin n → Fin d → ℝ) (k : ℕ) (i : Fin n) (ω : Ω) :
    protocolSparsifiedMsg f A η k i ω = maskVec (A.B2 k i (protocolG f A η k ω)) (η k ω i) := by
  unfold protocolSparsifiedMsg; rfl
@[simp] theorem protocolSparsifiedMsg_apply {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (A : ProtocolAlg n d)
    (η : ℕ → Ω → Fin n → Fin d → ℝ) (k : ℕ) (i : Fin n) (ω : Ω) (j : Fin d) :
    protocolSparsifiedMsg f A η k i ω j = A.B2 k i (protocolG f A η k ω) j * η k ω i j := by
  rw [protocolSparsifiedMsg_eq, maskVec_apply]
@[simp] theorem protocolG_zero {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ProtocolAlg n d) (η : ℕ → Ω → Fin n → Fin d → ℝ) :
    protocolG f A η 0 = fun _ t ↦ Fin.elim0 t := by
  unfold protocolG protocolComprG; rfl
@[simp] theorem protocolG_castSucc {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ProtocolAlg n d) (η : ℕ → Ω → Fin n → Fin d → ℝ) (k : ℕ) (ω : Ω) (r : Fin k)
    (i : Fin n) : protocolG f A η (k + 1) ω r.castSucc i = protocolG f A η k ω r i := by
  unfold protocolG; exact protocolComprG_castSucc f A _ k ω r i
@[simp] theorem protocolG_last {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ProtocolAlg n d) (η : ℕ → Ω → Fin n → Fin d → ℝ) (k : ℕ) (ω : Ω) (i : Fin n) :
    protocolG f A η (k + 1) ω (Fin.last k) i =
      A.L k i (gradient (f i)) fun r : Fin (k + 1) ↦ protocolSparsifiedMsg f A η r.val i ω := by
  unfold protocolG protocolSparsifiedMsg; exact protocolComprG_last f A _ k ω i

/-- Prefix restriction of the sparsified protocol message history `protocolG` to `r ≤ k`
rounds agrees with `protocolG` at round `r`. -/
theorem histPrefix_protocolG {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ProtocolAlg n d) (η : ℕ → Ω → Fin n → Fin d → ℝ) {r k : ℕ} (hr : r ≤ k) (ω : Ω) :
    histPrefix (protocolG f A η k ω) r hr = protocolG f A η r ω :=
  histPrefix_protocolComprG f A (fun k' i ω' s ↦ maskVec s (η k' ω' i)) hr ω

/-- Any compressor family `C` admitting a multiplicative coordinate-mask representation
`C k i ω s = maskVec s (η k ω i)` produces the exact same iterates as `protocolRun`. -/
theorem protocolComprRun_eq_protocolRun {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (A : ProtocolAlg n d)
    (C : ℕ → Fin n → Compressor Ω d) (η : ℕ → Ω → Fin n → Fin d → ℝ)
    (hmask : ∀ k i ω s, C k i ω s = maskVec s (η k ω i)) (k : ℕ) (ω : Ω) :
    protocolComprRun f A C k ω = protocolRun f A η k ω := by
  have hC : C = fun k' i ω' s ↦ maskVec s (η k' ω' i) := by ext k' i ω' s c; rw [hmask]
  unfold protocolRun; rw [hC]

/-- Zero-respecting distributed first-order algorithm class `𝒜_{zr}` with Borel-measurable protocol
maps and existential internal worker gradient-oracle query sequences `(\hat{g}_{i,m}^{k+1})_{m}`. -/
def IsZeroRespecting {n d : ℕ} (A : ProtocolAlg n d) : Prop :=
  (∀ k, Measurable (A.B1 k)) ∧ (∀ k i, Measurable (A.B2 k i)) ∧
    (∀ k i G, Measurable G → Measurable (A.L k i G)) ∧
    (∀ k g, vecSupp (A.B1 k g) ⊆ ⋃ (r : Fin k) (i : Fin n), vecSupp (g r i)) ∧
    (∀ k i g, vecSupp (A.B2 k i g) ⊆ ⋃ (r : Fin k) (j : Fin n), vecSupp (g r j)) ∧
    ∀ k i G sBar, ∃ gHat : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ m, vecSupp (gHat m) ⊆
        (⋃ r : Fin (k + 1), vecSupp (sBar r)) ∪ ⋃ r < m, vecSupp (G (gHat r))) ∧
      vecSupp (A.L k i G sBar) ⊆ ⋃ m : ℕ, vecSupp (gHat m)
theorem isZeroRespecting_def {n d : ℕ} (A : ProtocolAlg n d) :
    IsZeroRespecting A = ((∀ k, Measurable (A.B1 k)) ∧ (∀ k i, Measurable (A.B2 k i)) ∧
      (∀ k i G, Measurable G → Measurable (A.L k i G)) ∧
      (∀ k g, vecSupp (A.B1 k g) ⊆ ⋃ (r : Fin k) (i : Fin n), vecSupp (g r i)) ∧
      (∀ k i g, vecSupp (A.B2 k i g) ⊆ ⋃ (r : Fin k) (j : Fin n), vecSupp (g r j)) ∧
      ∀ k i G sBar, ∃ gHat : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ m, vecSupp (gHat m) ⊆
          (⋃ r : Fin (k + 1), vecSupp (sBar r)) ∪ ⋃ r < m, vecSupp (G (gHat r))) ∧
        vecSupp (A.L k i G sBar) ⊆ ⋃ m : ℕ, vecSupp (gHat m)) := by
  unfold IsZeroRespecting; rfl
@[simp] theorem isZeroRespecting_iff {n d : ℕ} {A : ProtocolAlg n d} :
    IsZeroRespecting A ↔ (∀ k, Measurable (A.B1 k)) ∧ (∀ k i, Measurable (A.B2 k i)) ∧
      (∀ k i G, Measurable G → Measurable (A.L k i G)) ∧
      (∀ k g, vecSupp (A.B1 k g) ⊆ ⋃ (r : Fin k) (i : Fin n), vecSupp (g r i)) ∧
      (∀ k i g, vecSupp (A.B2 k i g) ⊆ ⋃ (r : Fin k) (j : Fin n), vecSupp (g r j)) ∧
      ∀ k i G sBar, ∃ gHat : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ m, vecSupp (gHat m) ⊆
          (⋃ r : Fin (k + 1), vecSupp (sBar r)) ∪ ⋃ r < m, vecSupp (G (gHat r))) ∧
        vecSupp (A.L k i G sBar) ⊆ ⋃ m : ℕ, vecSupp (gHat m) := by
  unfold IsZeroRespecting; rfl
private lemma exists_one_query_gHat {d k : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sBar : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    (hw : vecSupp w ⊆ ⋃ r : Fin (k + 1), vecSupp (sBar r)) : ∃ gHat : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ m, vecSupp (gHat m) ⊆
        (⋃ r : Fin (k + 1), vecSupp (sBar r)) ∪ ⋃ r < m, vecSupp (G (gHat r))) ∧
      vecSupp (G w) ⊆ ⋃ m : ℕ, vecSupp (gHat m) := by
  refine ⟨fun m ↦ if m = 0 then w else G w, fun m ↦ ?_,
    Set.subset_iUnion (fun m : ℕ ↦ vecSupp (if m = 0 then w else G w)) 1⟩
  by_cases hm : m = 0
  · simp only [hm, ↓reduceIte]; exact hw.trans Set.subset_union_left
  · simp only [hm, ↓reduceIte]; intro j hj
    exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨0, Nat.pos_of_ne_zero hm, by simpa using hj⟩)

/-- Distributed gradient descent `x^k = -γ ∑_{r < k} avgVec (g^r)`, `s_i^k = x^k`,
`g_i^{k+1} = ∇f_i(\bar{s}_i^k)` realized as a `ProtocolAlg`. -/
noncomputable def distGDProtocolAlg (n d : ℕ) (γ : ℝ) : ProtocolAlg n d where
  B1 k g := -γ • ∑ r : Fin k, avgVec (g r)
  B2 k _ g := -γ • ∑ r : Fin k, avgVec (g r)
  L k _ G sBar := G (sBar (Fin.last k))

/-- Distributed gradient descent belongs to the zero-respecting algorithm class `𝒜_{zr}`. -/
theorem isZeroRespecting_distGDProtocolAlg (n d : ℕ) (γ : ℝ) :
    IsZeroRespecting (distGDProtocolAlg n d γ) := by
  have hB_meas : ∀ k : ℕ, Measurable (fun g : Fin k → Fin n → EuclideanSpace ℝ (Fin d) ↦
      -γ • ∑ r : Fin k, avgVec (g r)) := fun k ↦ by
    refine (Finset.measurable_sum Finset.univ fun r _ ↦ ?_).const_smul (-γ)
    simp only [avgVec_apply]; exact (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).comp (measurable_pi_apply r)).const_smul (n : ℝ)⁻¹
  have hB_supp : ∀ (k : ℕ) (g : Fin k → Fin n → EuclideanSpace ℝ (Fin d)),
      vecSupp (-γ • ∑ r : Fin k, avgVec (g r)) ⊆ ⋃ (r : Fin k) (i : Fin n), vecSupp (g r i) :=
    fun k g ↦ (vecSupp_smul_subset (-γ) _).trans ((vecSupp_sum_subset Finset.univ _).trans
      (Set.iUnion₂_subset fun r _ ↦ by
        rw [avgVec_apply]; exact (vecSupp_smul_subset (n : ℝ)⁻¹ _).trans
          ((vecSupp_sum_subset Finset.univ _).trans (Set.iUnion₂_subset fun i _ ↦
            Set.subset_iUnion₂ (s := fun r i ↦ vecSupp (g r i)) r i))))
  exact isZeroRespecting_iff.mpr ⟨hB_meas, fun k _ ↦ hB_meas k,
    fun k _ G hG ↦ hG.comp (measurable_pi_apply (Fin.last k)), hB_supp, fun k _ g ↦ hB_supp k g,
    fun k _ G sBar ↦ exists_one_query_gHat G sBar (sBar (Fin.last k))
      (Set.subset_iUnion (fun r : Fin (k + 1) ↦ vecSupp (sBar r)) (Fin.last k))⟩

/-- Difference-accumulating downlink protocol (`s_i^0 = 0`, `s_i^{k+1} = x^{k+1} - x^k`,
`w_i^k = ∑_{r ≤ k} \bar{s}_i^r`, `g_i^{k+1} = ∇f_i(w_i^k)`). -/
noncomputable def diffStateProtocolAlg (n d : ℕ) (γ : ℝ) : ProtocolAlg n d where
  B1 k g := -γ • ∑ r : Fin k, avgVec (g r)
  B2 k _ g := match k with | 0 => 0 | m + 1 => -γ • avgVec (g (Fin.last m))
  L k _ G sBar := G (∑ r : Fin (k + 1), sBar r)

/-- The difference-accumulating downlink protocol belongs to `𝒜_{zr}`. -/
theorem isZeroRespecting_diffStateProtocolAlg (n d : ℕ) (γ : ℝ) :
    IsZeroRespecting (diffStateProtocolAlg n d γ) := by
  have hB1 := isZeroRespecting_iff.mp (isZeroRespecting_distGDProtocolAlg n d γ)
  refine isZeroRespecting_iff.mpr ⟨hB1.1, fun k _ ↦ ?_,
    fun _ _ G hG ↦ hG.comp (Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r),
    hB1.2.2.2.1, fun k _ g ↦ ?_, fun k _ G sBar ↦
      exists_one_query_gHat G sBar (∑ r : Fin (k + 1), sBar r)
        ((vecSupp_sum_subset Finset.univ sBar).trans (Set.iUnion₂_subset fun r _ ↦
          Set.subset_iUnion (fun u : Fin (k + 1) ↦ vecSupp (sBar u)) r))⟩
  · cases k with
    | zero => exact measurable_const
    | succ m =>
      simp only [diffStateProtocolAlg, avgVec_apply]
      exact ((Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).comp
        (measurable_pi_apply (Fin.last m))).const_smul (n : ℝ)⁻¹).const_smul (-γ)
  · cases k with
    | zero => simp [diffStateProtocolAlg]
    | succ m =>
      simp only [diffStateProtocolAlg, avgVec_apply]
      exact (vecSupp_smul_subset (-γ) _).trans ((vecSupp_smul_subset (n : ℝ)⁻¹ _).trans
        ((vecSupp_sum_subset Finset.univ _).trans (Set.iUnion₂_subset fun j _ ↦
          Set.subset_iUnion₂ (s := fun (r : Fin (m + 1)) (j : Fin n) ↦ vecSupp (g r j))
            (Fin.last m) j)))

/-- Literal universal-quantifier reading of item 4 in the source's algorithm-class definition,
formalized to demonstrate its degeneracy on nonzero gradient oracles. -/
def IsZeroRespectingLiteralUniversal {n d : ℕ} (A : ProtocolAlg n d) : Prop :=
  (∀ k g, vecSupp (A.B1 k g) ⊆ ⋃ (r : Fin k) (i : Fin n), vecSupp (g r i)) ∧
    (∀ k i g, vecSupp (A.B2 k i g) ⊆ ⋃ (r : Fin k) (j : Fin n), vecSupp (g r j)) ∧
    ∀ k i G sBar (gHat : ℕ → EuclideanSpace ℝ (Fin d)),
      (∀ m, vecSupp (gHat m) ⊆
        (⋃ r : Fin (k + 1), vecSupp (sBar r)) ∪ ⋃ r < m, vecSupp (G (gHat r))) →
      vecSupp (A.L k i G sBar) ⊆ ⋃ m : ℕ, vecSupp (gHat m)

/-- Under `IsZeroRespectingLiteralUniversal`, choosing `gHat m = 0` forces every worker output
`L_i^k = 0` and `x^k = 0`, excluding distributed gradient descent when `0 < n` and `0 < d`. -/
theorem literalUniversal_zeroRespecting_forces_zero :
    (∀ {n d : ℕ} {A : ProtocolAlg n d}, IsZeroRespectingLiteralUniversal A →
      (∀ k i G sBar, A.L k i G sBar = 0) ∧ ∀ {Ω : Type*} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
        (η : ℕ → Ω → Fin n → Fin d → ℝ) (k : ℕ) (ω : Ω), protocolRun f A η k ω = 0) ∧
    ∀ {n d : ℕ}, 0 < n → 0 < d → ∀ γ : ℝ,
      ¬ IsZeroRespectingLiteralUniversal (distGDProtocolAlg n d γ) := by
  have hL_zero : ∀ {n d : ℕ} {A : ProtocolAlg n d}, IsZeroRespectingLiteralUniversal A →
      ∀ k i G sBar, A.L k i G sBar = 0 := fun hA k i G sBar ↦ by
    have hsub := hA.2.2 k i G sBar (fun _ ↦ 0) (fun _ ↦ by simp)
    simp only [vecSupp_zero, Set.iUnion_empty, Set.subset_empty_iff] at hsub
    exact vecSupp_eq_empty_iff.mp hsub
  refine ⟨fun {n d A} hA ↦ ⟨hL_zero hA, fun f η k ω ↦ ?_⟩, fun {n d} hn hd γ hgd ↦ ?_⟩
  · have hg0 : ∀ m : ℕ, protocolG f A η m ω = 0 := fun m ↦ by
      induction m with
      | zero => ext r; exact Fin.elim0 r
      | succ r ih => ext t i; refine Fin.lastCases ?_ (fun u ↦ ?_) t <;> simp [hL_zero hA, ih]
    have hx := hA.1 k (protocolG f A η k ω); rw [hg0 k] at hx
    simp only [Pi.zero_apply, vecSupp_zero, Set.iUnion_empty, Set.subset_empty_iff] at hx
    rw [protocolRun_eq, hg0 k]; exact vecSupp_eq_empty_iff.mp hx
  · let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hnorm : ‖e0‖ = 1 := by simp [e0]
    exact (fun h0 : e0 = 0 ↦ by simp [h0] at hnorm) (hL_zero hgd 0 ⟨0, hn⟩ (fun _ ↦ e0) (fun _ ↦ 0))

end Papers.arxiv_2402_06412
