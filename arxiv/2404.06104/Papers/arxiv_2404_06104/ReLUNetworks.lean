module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable
   Layers and Random Walks on $n$-dimensional Classes", arXiv:2404.06104,
   https://arxiv.org/abs/2404.06104v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06104.MonotoneNonSmooth
public import PaperLib.Geometry.HyperplaneArrangement.Regions
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Hausdorff
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# ReLU Layers, `3 × 2` Chambers, and Activation Hyperplanes

This module formalizes generic-dimension ReLU and half-zero monotone layers and the `3 × 2` ReLU
chamber example (`subsec:relu_layers`, `fig:regions`, and `prop:relu_equivalence_classes`) of
Alessandro Benfenati and Alessio Marta, "A singular Riemannian Geometry Approach to Deep Neural
Networks III. Piecewise Differentiable Layers and Random Walks on $n$-dimensional Classes"
(`arXiv:2404.06104`), directly on `Manifold.SingularRiemannianMetric`.

## Main declarations

- Affine and pullback fiber helpers: `affineEuclidLinear`, `affineEuclidMap`,
  `nullCurveEquiv_pullbackFromAmbient_of_eqOn_affine`,
  `nullCurveEquiv_pullbackFromAmbient_iff_of_eqOn_affine`.
- `3 × 2` ReLU chamber example (`fig:regions`): `relu32Map`, `relu32Chamber`,
  `relu32ChamberOpens`, `relu32Region1`..`relu32Region7`, `relu32Pullback`,
  `relu32Map_fderiv_regions`, `relu32Pullback_toMatrix`, `relu32Pullback_toMatrix_regions`,
  `relu32Witness_all_regions_nonempty`, `relu32_metric_jump_V3_V4`.
- Generic-dimension half-zero and ReLU layers (`prop:relu_equivalence_classes`):
  `layerArrangement`, `layerMap`, `card_faceOfDim_layerArrangement_le`, `layerNonDiffLocus`,
  `volume_layerNonDiffLocus`, `contDiffOn_layerMap_compl`, `layerChamberOpens`,
  `layerChamberPullback`, `finrank_ker_pullback_chamber_le`,
  `finrank_ker_pullback_chamber_eq_of_isPosDef`, `finrank_ker_pullback_relu_allActive`,
  `layerMap_ne_of_signVector_ne`, `eq_of_coordwise_isAdmissibleNullCurveOn`,
  `layerMap_eq_of_nullCurveEquiv_chamber`, `layerMap_relu_eq_iff_nullCurveEquiv_chamber`,
  `relu_adjacent_chambers_pullback_ne_of_constDiag`,
  `relu_adjacent_chambers_pullback_ne_ofEuclidean`, `relu_inactive_active_chambers_pullback_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2404_06104

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal BigOperators Finset Pointwise

noncomputable section

/-! ### Affine Euclidean Maps and Pullback Equivalence Helpers -/

section Helpers

/-- Continuous linear map on `EuclideanSpace ℝ` induced by `W : Matrix (Fin n) (Fin m) ℝ`. -/
def affineEuclidLinear {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
    (W.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap)).toContinuousLinearMap

lemma affineEuclidLinear_apply {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    affineEuclidLinear W v j = ∑ i : Fin m, W j i * v i := by
  simp [affineEuclidLinear, Matrix.mulVec, dotProduct]

/-- Affine map `x ↦ W x + b` on `EuclideanSpace ℝ`. -/
def affineEuclidMap {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  affineEuclidLinear W x + WithLp.toLp 2 b

lemma affineEuclidMap_apply {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    affineEuclidMap W b x = affineEuclidLinear W x + WithLp.toLp 2 b :=
  rfl

lemma affineEuclidMap_eq_toLp {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    affineEuclidMap W b x = WithLp.toLp 2 (W.mulVec x.ofLp + b) := by
  ext j; simp [affineEuclidMap, affineEuclidLinear_apply, Matrix.mulVec, dotProduct]

lemma contDiff_affineEuclidMap {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    {k : ℕ∞ω} : ContDiff ℝ k (affineEuclidMap W b) :=
  (affineEuclidLinear W).contDiff.add contDiff_const

lemma fderiv_affineEuclidMap {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (affineEuclidMap W b) p = affineEuclidLinear W :=
  ((affineEuclidLinear W).hasFDerivAt.add_const (WithLp.toLp 2 b)).fderiv

lemma finrank_range_affineEuclidLinear {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    Module.finrank ℝ (LinearMap.range (affineEuclidLinear W).toLinearMap) = W.rank := by
  let e₂ := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hmap : LinearMap.range (affineEuclidLinear W).toLinearMap =
      (LinearMap.range W.mulVecLin).map e₂.toLinearMap := by
    ext y; simp only [e₂, affineEuclidLinear, ContinuousLinearMap.coe_coe,
      LinearMap.coe_toContinuousLinearMap', Submodule.mem_map, LinearMap.mem_range,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, ⟨_, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦
      ⟨(WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm x, by simpa using hx⟩⟩
  rw [hmap, LinearEquiv.finrank_map_eq]; rfl

/-- On an open convex subset `U` where `F` is affine, any two points with `F x.1 = F y.1` are
connected by the straight-line segment `lineCurveOpens`, which is a null curve for the pullback
of any singular metric `g`. -/
theorem nullCurveEquiv_pullbackFromAmbient_of_eqOn_affine {m n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (hconv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin m))))
    {k : ℕ∞ω} (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hF : ContDiffOn ℝ (k + 1) F U)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    (heqOn : EqOn F (affineEuclidMap W b) U)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k
      (EuclideanSpace ℝ (Fin n)))
    {x y : U} (hxy : F x.1 = F y.1) :
    NullCurveEquiv (pullbackFromAmbient U F hF g) x y := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, lineCurve x.1 y.1 t ∈ U := fun t ht ↦ by
    have hcomb : lineCurve x.1 y.1 t = (1 - t) • x.1 + t • y.1 := by
      rw [lineCurve_def, sub_smul, one_smul, smul_sub]
      abel
    rw [hcomb]
    exact hconv x.2 y.2 (by linarith [ht.2]) ht.1 (by ring)
  let γ : ℝ → U := lineCurveOpens U hseg
  have hγ_pc : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 γ 0 1 :=
    isPiecewiseContMDiffOn_lineCurveOpens U hseg
  obtain ⟨r, τ, hτ0, hτlast, hτstrict, hpieces⟩ := hγ_pc.exists_partition
  have hmono : Monotone τ := Fin.strictMono_iff_lt_succ.mpr hτstrict |>.monotone
  have hker_lin : affineEuclidLinear W (y.1 - x.1) = 0 := by
    have haff_eq : affineEuclidMap W b x.1 = affineEuclidMap W b y.1 :=
      (heqOn x.2).symm.trans (hxy.trans (heqOn y.2))
    rw [map_sub, sub_eq_zero]
    have hsub := congrArg (· - WithLp.toLp 2 b) haff_eq.symm
    simpa [affineEuclidMap] using hsub
  rw [nullCurveEquiv_def]
  refine ⟨γ, (isNullCurve_def _ _ _ _).2 ⟨hγ_pc, r, τ, hτ0, hτlast, hτstrict, fun i ↦
    ⟨hpieces i, fun s hs ↦ ?_⟩⟩,
    Subtype.ext (congrArg Subtype.val (lineCurveOpens_zero U hseg)),
    Subtype.ext (congrArg Subtype.val (lineCurveOpens_one U hseg))⟩
  have hs01 : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hτ0 ▸ hmono (Fin.zero_le i.castSucc)).trans_lt hs.1,
      hs.2.trans_le (hτlast ▸ hmono (Fin.le_last i.succ))⟩
  rw [(pullbackFromAmbient U F hF g).mem_nullSubspace_iff, pullbackFromAmbient_form]
  have hev_line : (Subtype.val ∘ γ) =ᶠ[𝓝 s] lineCurve x.1 y.1 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs01) fun t ht ↦
      lineCurveOpens_coe_of_mem U hseg (Ioo_subset_Icc_self ht)
  have hvel : tangentToAmbient (γ s)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) γ s 1) = y.1 - x.1 := by
    rw [tangentToAmbient_apply, ← TauCeti.Manifold.mfderiv_subtype_val_comp_apply,
      mfderiv_eq_fderiv, hev_line.fderiv_eq]
    change fderiv ℝ (lineCurve x.1 y.1) s 1 = y.1 - x.1
    rw [(hasDerivAt_lineCurve x.1 y.1 s).hasFDerivAt.fderiv]
    simp
  have hnhds_F : F =ᶠ[𝓝 (γ s).1] affineEuclidMap W b :=
    Filter.eventually_of_mem (U.isOpen.mem_nhds (γ s).2) heqOn
  have hfd_zero : fderiv ℝ F (γ s).1
      (tangentToAmbient (γ s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) γ s 1)) = 0 := by
    rw [hvel, hnhds_F.fderiv_eq, fderiv_affineEuclidMap, hker_lin]
  rw [hfd_zero, map_zero]
  simp

/-- Bidirectional fiber characterization on an open convex subset `U` where `F` is affine and `g` is
positive definite: `F x.1 = F y.1 ↔ NullCurveEquiv (pullbackFromAmbient U F hF g) x y`. -/
theorem nullCurveEquiv_pullbackFromAmbient_iff_of_eqOn_affine {m n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (hconv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin m))))
    {k : ℕ∞ω} (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hF : ContDiffOn ℝ (k + 1) F U)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    (heqOn : EqOn F (affineEuclidMap W b) U)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k
      (EuclideanSpace ℝ (Fin n))) (hg : g.IsPosDef)
    (x y : U) :
    F x.1 = F y.1 ↔ NullCurveEquiv (pullbackFromAmbient U F hF g) x y :=
  ⟨nullCurveEquiv_pullbackFromAmbient_of_eqOn_affine U hconv F hF W b heqOn g,
    fun h ↦ eq_of_nullCurveEquiv_pullbackFromAmbient U F hF g hg h⟩

end Helpers

/-! ### Low-Dimensional `3 × 2` ReLU Layer Example (`fig:regions`) -/

section Relu32Example

/-- Three-neuron ReLU layer `Λ(x, y) = relu(A(x, y) + b)` from `ℝ^2` to `ℝ^3`. -/
def relu32Map (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j ↦ NeuralNetwork.relu ((A.mulVec p.ofLp + b) j))

/-- Sign-pattern open chamber of `relu32Map A b` indexed by `s : Fin 3 → Bool`. -/
def relu32Chamber (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (s : Fin 3 → Bool) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∀ j : Fin 3, if s j then 0 < (A.mulVec p.ofLp + b) j else (A.mulVec p.ofLp + b) j < 0}

/-- Chamber `V₁` (`(+, +, +)`). -/
def relu32Region1 (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  relu32Chamber A b ![true, true, true]
/-- Chamber `V₂` (`(-, +, +)`). -/
def relu32Region2 (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  relu32Chamber A b ![false, true, true]
/-- Chamber `V₃` (`(-, +, -)`). -/
def relu32Region3 (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  relu32Chamber A b ![false, true, false]
/-- Chamber `V₄` (`(-, -, -)`). -/
def relu32Region4 (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  relu32Chamber A b ![false, false, false]
/-- Chamber `V₅` (`(+, -, -)`). -/
def relu32Region5 (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  relu32Chamber A b ![true, false, false]
/-- Chamber `V₆` (`(+, +, -)`). -/
def relu32Region6 (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  relu32Chamber A b ![true, true, false]
/-- Chamber `V₇` (`(-, -, +)`). -/
def relu32Region7 (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  relu32Chamber A b ![false, false, true]

/-- Every chamber `relu32Chamber A b s` (and hence `V₁..V₇`) is open in `ℝ^2`. -/
theorem isOpen_relu32Chamber (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ)
    (s : Fin 3 → Bool) : IsOpen (relu32Chamber A b s) := by
  rw [show relu32Chamber A b s = ⋂ j : Fin 3, {p : EuclideanSpace ℝ (Fin 2) |
      if s j then 0 < (A.mulVec p.ofLp + b) j else (A.mulVec p.ofLp + b) j < 0} by
    ext; simp [relu32Chamber]]
  refine isOpen_iInter_of_finite fun j ↦ ?_
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ (A.mulVec p.ofLp + b) j := by
    have h : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
        EuclideanSpace.proj (𝕜 := ℝ) j (affineEuclidMap A b p) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (contDiff_affineEuclidMap (k := 0) A b).continuous
    have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ (A.mulVec p.ofLp + b) j) =
        fun p ↦ EuclideanSpace.proj (𝕜 := ℝ) j (affineEuclidMap A b p) :=
      funext fun p ↦ by simp [affineEuclidMap_eq_toLp]
    exact heq ▸ h
  cases h : s j <;> simp only [Bool.false_eq_true, ↓reduceIte]
  exacts [isOpen_lt hcont continuous_const, isOpen_lt continuous_const hcont]

/-- Matrix obtained by keeping rows of `A` selected by `s : Fin 3 → Bool`. -/
def relu32ActiveMatrix (A : Matrix (Fin 3) (Fin 2) ℝ) (s : Fin 3 → Bool) :
    Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun j i ↦ if s j then A j i else 0

/-- Bias vector obtained by keeping entries of `b` selected by `s : Fin 3 → Bool`. -/
def relu32ActiveBias (b : Fin 3 → ℝ) (s : Fin 3 → Bool) : Fin 3 → ℝ :=
  fun j ↦ if s j then b j else 0

private lemma eqOn_relu32Map_chamber (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ)
    (s : Fin 3 → Bool) :
    EqOn (relu32Map A b) (affineEuclidMap (relu32ActiveMatrix A s) (relu32ActiveBias b s))
      (relu32Chamber A b s) := by
  intro p hp; rw [affineEuclidMap_eq_toLp]; ext j; simp only [relu32Map]
  have hpj := hp j; cases h : s j <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hpj
  · rw [show NeuralNetwork.relu ((A.mulVec p.ofLp + b) j) = 0 from
      NeuralNetwork.relu_eq_zero_of_nonpos hpj.le]
    simp [relu32ActiveMatrix, relu32ActiveBias, h, Matrix.mulVec, dotProduct]
  · rw [show NeuralNetwork.relu ((A.mulVec p.ofLp + b) j) = (A.mulVec p.ofLp + b) j from
      NeuralNetwork.relu_eq_self_of_nonneg hpj.le]
    simp [relu32ActiveMatrix, relu32ActiveBias, h, Matrix.mulVec, dotProduct]

/-- On every open chamber `relu32Chamber A b s`, `relu32Map A b` is `C^∞`. -/
theorem contDiffOn_relu32Map_chamber (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ)
    (s : Fin 3 → Bool) : ContDiffOn ℝ (⊤ + 1) (relu32Map A b) (relu32Chamber A b s) :=
  (contDiff_affineEuclidMap (relu32ActiveMatrix A s) (relu32ActiveBias b s)).contDiffOn.congr
    (eqOn_relu32Map_chamber A b s)

/-- Open `3 × 2` ReLU chamber `relu32Chamber A b s` as a `TopologicalSpace.Opens`. -/
def relu32ChamberOpens (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (s : Fin 3 → Bool) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨relu32Chamber A b s, isOpen_relu32Chamber A b s⟩

@[simp]
lemma mem_relu32ChamberOpens_iff (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ)
    (s : Fin 3 → Bool) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ relu32ChamberOpens A b s ↔ p ∈ relu32Chamber A b s := Iff.rfl

/-- Pullback of the Euclidean metric on `ℝ^3` to the open chamber `relu32ChamberOpens A b s`. -/
def relu32Pullback (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (s : Fin 3 → Bool) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ⊤
      (relu32ChamberOpens A b s) :=
  pullbackFromAmbient (relu32ChamberOpens A b s) (relu32Map A b)
    (show ContDiffOn ℝ (⊤ + 1) (relu32Map A b) (relu32ChamberOpens A b s) from
      contDiffOn_relu32Map_chamber A b s)
    (ofEuclidean (EuclideanSpace ℝ (Fin 3)) ⊤)

/-- Exact Fréchet derivative of `relu32Map A b` at `p ∈ relu32Chamber A b s`. -/
theorem fderiv_relu32Map_chamber {A : Matrix (Fin 3) (Fin 2) ℝ} {b : Fin 3 → ℝ}
    {s : Fin 3 → Bool} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ relu32Chamber A b s) :
    fderiv ℝ (relu32Map A b) p = affineEuclidLinear (relu32ActiveMatrix A s) := by
  have hnhds : relu32Map A b =ᶠ[𝓝 p]
      affineEuclidMap (relu32ActiveMatrix A s) (relu32ActiveBias b s) :=
    Filter.eventually_of_mem ((isOpen_relu32Chamber A b s).mem_nhds hp)
      (eqOn_relu32Map_chamber A b s)
  rw [hnhds.fderiv_eq, fderiv_affineEuclidMap]

/-- Exact Jacobian formulas `JΛ(V₁)..JΛ(V₇)` on the seven open regions. -/
theorem relu32Map_fderiv_regions (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (p ∈ relu32Region1 A b → fderiv ℝ (relu32Map A b) p = affineEuclidLinear A) ∧
    (p ∈ relu32Region2 A b → fderiv ℝ (relu32Map A b) p =
      affineEuclidLinear !![0, 0; A 1 0, A 1 1; A 2 0, A 2 1]) ∧
    (p ∈ relu32Region3 A b → fderiv ℝ (relu32Map A b) p =
      affineEuclidLinear !![0, 0; A 1 0, A 1 1; 0, 0]) ∧
    (p ∈ relu32Region4 A b → fderiv ℝ (relu32Map A b) p = 0) ∧
    (p ∈ relu32Region5 A b → fderiv ℝ (relu32Map A b) p =
      affineEuclidLinear !![A 0 0, A 0 1; 0, 0; 0, 0]) ∧
    (p ∈ relu32Region6 A b → fderiv ℝ (relu32Map A b) p =
      affineEuclidLinear !![A 0 0, A 0 1; A 1 0, A 1 1; 0, 0]) ∧
    (p ∈ relu32Region7 A b → fderiv ℝ (relu32Map A b) p =
      affineEuclidLinear !![0, 0; 0, 0; A 2 0, A 2 1]) := by
  have hc : ∀ {W₁ W₂ : Matrix (Fin 3) (Fin 2) ℝ}, W₁ = W₂ →
      affineEuclidLinear W₁ = affineEuclidLinear W₂ := fun h ↦ h ▸ rfl
  refine ⟨fun hp ↦ (fderiv_relu32Map_chamber hp).trans (hc ?_),
    fun hp ↦ (fderiv_relu32Map_chamber hp).trans (hc ?_),
    fun hp ↦ (fderiv_relu32Map_chamber hp).trans (hc ?_),
    fun hp ↦ (fderiv_relu32Map_chamber hp).trans ?_,
    fun hp ↦ (fderiv_relu32Map_chamber hp).trans (hc ?_),
    fun hp ↦ (fderiv_relu32Map_chamber hp).trans (hc ?_),
    fun hp ↦ (fderiv_relu32Map_chamber hp).trans (hc ?_)⟩ <;>
  first | (ext j i; fin_cases j <;> fin_cases i <;> simp [relu32ActiveMatrix]) |
    (ext v j; fin_cases j <;> simp [affineEuclidLinear_apply, relu32ActiveMatrix])

/-- Pullback metric matrix entry formula on `relu32ChamberOpens A b s`. -/
theorem relu32Pullback_toMatrix {A : Matrix (Fin 3) (Fin 2) ℝ} {b : Fin 3 → ℝ}
    {s : Fin 3 → Bool} (p : relu32ChamberOpens A b s) (r c : Fin 2) :
    toMatrix (relu32Pullback A b s) p r c =
      ∑ j : Fin 3, if s j then A j r * A j c else 0 := by
  rw [relu32Pullback, toMatrix_apply, pullbackFromAmbient_ofEuclidean_form,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  change inner ℝ (fderiv ℝ (relu32Map A b) p.1 (EuclideanSpace.single r 1))
      (fderiv ℝ (relu32Map A b) p.1 (EuclideanSpace.single c 1)) = _
  rw [fderiv_relu32Map_chamber p.2, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, affineEuclidLinear_apply, relu32ActiveMatrix,
    Matrix.of_apply, PiLp.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  cases s j <;> simp [mul_comm]

/-- Exact pullback matrices `h(V₁)..h(V₇)` (including the corrected matrices on `V₂` and `V₆`). -/
theorem relu32Pullback_toMatrix_regions (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (∀ hp : p ∈ relu32Region1 A b,
      toMatrix (relu32Pullback A b ![true, true, true]) ⟨p, hp⟩ =
        !![A 0 0 ^ 2 + A 1 0 ^ 2 + A 2 0 ^ 2,
            A 0 0 * A 0 1 + A 1 0 * A 1 1 + A 2 0 * A 2 1;
           A 0 0 * A 0 1 + A 1 0 * A 1 1 + A 2 0 * A 2 1,
            A 0 1 ^ 2 + A 1 1 ^ 2 + A 2 1 ^ 2]) ∧
    (∀ hp : p ∈ relu32Region2 A b,
      toMatrix (relu32Pullback A b ![false, true, true]) ⟨p, hp⟩ =
        !![A 1 0 ^ 2 + A 2 0 ^ 2, A 1 0 * A 1 1 + A 2 0 * A 2 1;
           A 1 0 * A 1 1 + A 2 0 * A 2 1, A 1 1 ^ 2 + A 2 1 ^ 2]) ∧
    (∀ hp : p ∈ relu32Region3 A b,
      toMatrix (relu32Pullback A b ![false, true, false]) ⟨p, hp⟩ =
        !![A 1 0 ^ 2, A 1 0 * A 1 1; A 1 0 * A 1 1, A 1 1 ^ 2]) ∧
    (∀ hp : p ∈ relu32Region4 A b,
      toMatrix (relu32Pullback A b ![false, false, false]) ⟨p, hp⟩ = 0) ∧
    (∀ hp : p ∈ relu32Region5 A b,
      toMatrix (relu32Pullback A b ![true, false, false]) ⟨p, hp⟩ =
        !![A 0 0 ^ 2, A 0 0 * A 0 1; A 0 0 * A 0 1, A 0 1 ^ 2]) ∧
    (∀ hp : p ∈ relu32Region6 A b,
      toMatrix (relu32Pullback A b ![true, true, false]) ⟨p, hp⟩ =
        !![A 0 0 ^ 2 + A 1 0 ^ 2, A 0 0 * A 0 1 + A 1 0 * A 1 1;
           A 0 0 * A 0 1 + A 1 0 * A 1 1, A 0 1 ^ 2 + A 1 1 ^ 2]) ∧
    (∀ hp : p ∈ relu32Region7 A b,
      toMatrix (relu32Pullback A b ![false, false, true]) ⟨p, hp⟩ =
        !![A 2 0 ^ 2, A 2 0 * A 2 1; A 2 0 * A 2 1, A 2 1 ^ 2]) := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_, fun hp ↦ ?_, fun hp ↦ ?_, fun hp ↦ ?_, fun hp ↦ ?_,
    fun hp ↦ ?_⟩ <;>
  · ext r c; rw [relu32Pullback_toMatrix ⟨p, hp⟩]; fin_cases r <;> fin_cases c <;>
      simp [Fin.sum_univ_three] <;> ring

/-- Concrete full-rank weight matrix `A₀ ∈ ℝ^{3 × 2}` witnessing all seven chambers `V₁..V₇`. -/
def relu32WitnessA : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; -1, 1]

lemma relu32WitnessA_def : relu32WitnessA = !![1, 0; 0, 1; -1, 1] := rfl

/-- Concrete bias vector `b₀ ∈ ℝ^3` witnessing all seven chambers `V₁..V₇`. -/
def relu32WitnessB : Fin 3 → ℝ := ![0, 0, -3]

/-- `relu32WitnessA` is full rank (`Function.Injective relu32WitnessA.mulVec`). -/
theorem relu32WitnessA_injective : Function.Injective relu32WitnessA.mulVec := by
  intro u v huv
  have h0 := congrFun huv 0; have h1 := congrFun huv 1
  simp only [relu32WitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add] at h0 h1
  ext i; fin_cases i <;> assumption

/-- All seven chambers `V₁..V₇` are nonempty for `(relu32WitnessA, relu32WitnessB)`. -/
theorem relu32Witness_all_regions_nonempty :
    (relu32Region1 relu32WitnessA relu32WitnessB).Nonempty ∧
    (relu32Region2 relu32WitnessA relu32WitnessB).Nonempty ∧
    (relu32Region3 relu32WitnessA relu32WitnessB).Nonempty ∧
    (relu32Region4 relu32WitnessA relu32WitnessB).Nonempty ∧
    (relu32Region5 relu32WitnessA relu32WitnessB).Nonempty ∧
    (relu32Region6 relu32WitnessA relu32WitnessB).Nonempty ∧
    (relu32Region7 relu32WitnessA relu32WitnessB).Nonempty := by
  let mkpt : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun x y ↦ WithLp.toLp 2 ![x, y]
  refine ⟨⟨mkpt 1 5, ?_⟩, ⟨mkpt (-3) 1, ?_⟩, ⟨mkpt (-1) 1, ?_⟩, ⟨mkpt (-1) (-1), ?_⟩,
    ⟨mkpt 1 (-1), ?_⟩, ⟨mkpt 1 1, ?_⟩, ⟨mkpt (-5) (-1), ?_⟩⟩ <;>
    (intro j; fin_cases j <;> simp [mkpt, relu32WitnessA, relu32WitnessB])
  all_goals norm_num

/-- Metric jump between `V₃` and `V₄`: if `A 1 0 ≠ 0`, `(0, 0)` jumps from `A 1 0 ^ 2` to `0`. -/
theorem relu32_metric_jump_V3_V4 {A : Matrix (Fin 3) (Fin 2) ℝ} {b : Fin 3 → ℝ}
    {p₃ p₄ : EuclideanSpace ℝ (Fin 2)} (hp₃ : p₃ ∈ relu32Region3 A b)
    (hp₄ : p₄ ∈ relu32Region4 A b) (hA : A 1 0 ≠ 0) :
    toMatrix (relu32Pullback A b ![false, true, false]) ⟨p₃, hp₃⟩ 0 0 = A 1 0 ^ 2 ∧
    toMatrix (relu32Pullback A b ![false, false, false]) ⟨p₄, hp₄⟩ 0 0 = 0 ∧
    toMatrix (relu32Pullback A b ![false, true, false]) ⟨p₃, hp₃⟩ 0 0 ≠
      toMatrix (relu32Pullback A b ![false, false, false]) ⟨p₄, hp₄⟩ 0 0 := by
  rw [(relu32Pullback_toMatrix_regions A b p₃).2.2.1 hp₃,
    (relu32Pullback_toMatrix_regions A b p₄).2.2.2.1 hp₄]
  exact ⟨by simp, by simp, by simpa using pow_ne_zero 2 hA⟩

end Relu32Example

/-! ### Generic-Dimension Half-Zero and ReLU Layers (`prop:relu_equivalence_classes`) -/

section GenericReluLayers

/-- Linear functional `x ↦ ∑ i, L.weight j i * x i` for row `j` of an `AffineLayer m n`. -/
def layerRowFun {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin m, L.weight j i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

@[simp]
lemma layerRowFun_apply {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin m)) :
    layerRowFun L j x = ∑ i : Fin m, L.weight j i * x i := rfl

lemma layerRowFun_ne_zero_iff {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (j : Fin n) :
    layerRowFun L j ≠ 0 ↔ ∃ i : Fin m, L.weight j i ≠ 0 := by
  refine ⟨fun hne ↦ ?_, fun ⟨i, hi⟩ h0 ↦ ?_⟩
  · by_contra h; push Not at h; exact hne (LinearMap.ext fun x ↦ by simp [h])
  · exact hi (by simpa [PiLp.single_apply] using LinearMap.congr_fun h0 (EuclideanSpace.single i 1))

/-- Hyperplane arrangement `(layerRowFun L j, a - L.bias j)` for `L` and threshold `a`. -/
def layerArrangement {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a : ℝ) :
    Fin n → (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ) × ℝ :=
  fun j ↦ (layerRowFun L j, a - L.bias j)

@[simp]
lemma eval_layerArrangement {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a : ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin m)) :
    HyperplaneArrangement.eval (layerArrangement L a j) x = L.eval x.ofLp j - a := by
  simp only [layerArrangement, HyperplaneArrangement.eval_mk, layerRowFun_apply,
    NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  change (∑ i : Fin m, L.weight j i * x i) - (a - L.bias j) =
    (∑ i : Fin m, L.weight j i * x i) + L.bias j - a
  ring

/-- Euclidean realization `x ↦ multidimAct σ (L.eval x)` of `L` with activation `σ`. -/
def layerMap {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (NeuralNetwork.multidimAct σ (L.eval x.ofLp))

@[simp]
lemma layerMap_apply {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    layerMap L σ x j = σ (L.eval x.ofLp j) := rfl

lemma relu_eq_halfZeroAct : NeuralNetwork.relu = halfZeroAct 0 id := by
  ext x; rcases le_or_gt x 0 with hx | hx
  · simp [NeuralNetwork.relu_eq_zero_of_nonpos hx, halfZeroAct_of_le hx]
  · simp [NeuralNetwork.relu_eq_self_of_nonneg hx.le, halfZeroAct_of_gt hx]

/-- Repaired Buck upper bound on the `m`-dimensional chambers of `layerArrangement L a` in `ℝ^m`. -/
theorem card_faceOfDim_layerArrangement_le {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (a : ℝ) :
    Fintype.card (HyperplaneArrangement.FaceOfDim (layerArrangement L a)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) ≤ ∑ k ∈ Finset.range (m + 1), n.choose k := by
  have h := HyperplaneArrangement.card_faceOfDim_top_le (layerArrangement L a)
  simp_rw [finrank_euclideanSpace_fin, Fintype.card_eq_nat_card, Nat.card_fin] at h ⊢
  exact h

/-- Locus of proper activation hyperplanes `{x ∈ ℝ^m | L.eval x j = a}` with nonzero row `j`. -/
def layerNonDiffLocus {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  ⋃ j ∈ {j : Fin n | ∃ i, L.weight j i ≠ 0},
    {x | HyperplaneArrangement.eval (layerArrangement L a j) x = 0}

lemma mem_layerNonDiffLocus_iff {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    x ∈ layerNonDiffLocus L a ↔
      ∃ j : Fin n, (∃ i, L.weight j i ≠ 0) ∧
        HyperplaneArrangement.eval (layerArrangement L a j) x = 0 := by
  simp [layerNonDiffLocus]

lemma isClosed_layerNonDiffLocus {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a : ℝ) :
    IsClosed (layerNonDiffLocus L a) :=
  (Set.toFinite _).isClosed_biUnion fun j _ ↦ isClosed_singleton.preimage
    ((layerRowFun L j).toContinuousLinearMap.continuous.sub continuous_const)

/-- The proper hyperplane locus `layerNonDiffLocus L a` has Lebesgue measure zero in `ℝ^m`. -/
theorem volume_layerNonDiffLocus {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a : ℝ) :
    volume (layerNonDiffLocus L a) = 0 := by
  refine (MeasureTheory.measure_biUnion_null_iff (Set.toFinite _).countable).2 fun j hj ↦ ?_
  simpa [HyperplaneArrangement.eval_mk, layerArrangement, sub_eq_add_neg] using
    volume_affineHyperplane_eq_zero ((layerRowFun_ne_zero_iff L j).2 hj) (L.bias j - a)

/-- `layerNonDiffLocus L a` has chartwise `m`-dimensional Hausdorff measure zero in `ℝ^m`. -/
theorem isChartHausdorffMeasureZero_layerNonDiffLocus {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) (a : ℝ) :
    Manifold.IsChartHausdorffMeasureZero 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) m
      (layerNonDiffLocus L a) :=
  (Manifold.isChartHausdorffMeasureZero_euclideanSpace_iff_volume _).2
    (volume_layerNonDiffLocus L a)

/-- Every full-dimensional face `F` of `layerArrangement L a` is open and avoids the locus. -/
theorem faceOfDim_layerArrangement_isOpen_and_subset {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) (a : ℝ)
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L a)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    IsOpen F.1.1 ∧ F.1.1 ⊆ (layerNonDiffLocus L a)ᶜ := by
  have hspan : vectorSpan ℝ F.1.1 = ⊤ := Submodule.eq_top_of_finrank_eq F.2
  let σ := HyperplaneArrangement.signOfFace (layerArrangement L a) F.1
  have hF_eq : F.1.1 = ⋂ j : Fin n,
      {x | SignType.sign (HyperplaneArrangement.eval (layerArrangement L a j) x) = σ j} := by
    rw [← HyperplaneArrangement.faceOfSign_signOfFace (layerArrangement L a) F.1]; ext x
    simp only [HyperplaneArrangement.mem_faceOfSign_iff, funext_iff,
      HyperplaneArrangement.signVector_apply, Set.mem_iInter, Set.mem_ofPred_eq, σ]
  have hzero_row : ∀ j : Fin n, σ j = 0 → layerRowFun L j = 0 := fun j hj ↦
    LinearMap.ext fun v ↦
      HyperplaneArrangement.map_eq_zero_of_mem_vectorSpan_faceOfSign (layerArrangement L a) σ hj
        (by rw [HyperplaneArrangement.faceOfSign_signOfFace]; exact hspan ▸ Submodule.mem_top)
  refine ⟨?_, fun x hx hmem ↦ ?_⟩
  · rw [hF_eq]; refine isOpen_iInter_of_finite fun j ↦ ?_
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
        HyperplaneArrangement.eval (layerArrangement L a j) x :=
      (layerRowFun L j).toContinuousLinearMap.continuous.sub continuous_const
    cases hσ : σ j
    · obtain ⟨x₀, hx₀⟩ := F.1.2.1
      have hx₀_0 : HyperplaneArrangement.eval (layerArrangement L a j) x₀ = 0 :=
        sign_eq_zero_iff.1
          ((congrFun (HyperplaneArrangement.signOfFace_eq_signVector hx₀) j).symm.trans hσ)
      have huniv : {x : EuclideanSpace ℝ (Fin m) |
          SignType.sign (HyperplaneArrangement.eval (layerArrangement L a j) x) = SignType.zero} =
          Set.univ :=
        Set.eq_univ_iff_forall.2 fun x ↦ by
          change SignType.sign (HyperplaneArrangement.eval (layerArrangement L a j) x) = 0
          rw [sign_eq_zero_iff]
          have hsub : HyperplaneArrangement.eval (layerArrangement L a j) x -
              HyperplaneArrangement.eval (layerArrangement L a j) x₀ = 0 :=
            (HyperplaneArrangement.eval_sub_eq _ _ _).trans
              (LinearMap.congr_fun (hzero_row j hσ) (x - x₀))
          linarith
      rw [huniv]; exact isOpen_univ
    · simp_rw [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]; exact isOpen_lt hcont continuous_const
    · simp_rw [SignType.pos_eq_one, sign_eq_one_iff]; exact isOpen_lt continuous_const hcont
  · simp only [layerNonDiffLocus, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hmem
    obtain ⟨j, hj, hev⟩ := hmem
    exact (layerRowFun_ne_zero_iff L j).2 hj (hzero_row j <| by
      simpa [σ, HyperplaneArrangement.signVector_apply, hev] using
        congrFun (HyperplaneArrangement.signOfFace_eq_signVector hx) j)

private lemma coord_eventually_eq_halfZeroAct {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    {a : ℝ} {h : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ∉ layerNonDiffLocus L a)
    (j : Fin n) :
    (∀ y : EuclideanSpace ℝ (Fin m), halfZeroAct a h (L.eval y.ofLp j) =
        halfZeroAct a h (L.bias j)) ∨
      ((fun y : EuclideanSpace ℝ (Fin m) ↦ halfZeroAct a h (L.eval y.ofLp j)) =ᶠ[𝓝 x]
        fun _ ↦ (0 : ℝ)) ∨
      (a < L.eval x.ofLp j ∧
        ((fun y : EuclideanSpace ℝ (Fin m) ↦ halfZeroAct a h (L.eval y.ofLp j)) =ᶠ[𝓝 x]
          fun y ↦ h (L.eval y.ofLp j))) := by
  have haff : Continuous fun y : EuclideanSpace ℝ (Fin m) ↦ L.eval y.ofLp j :=
    (layerRowFun L j).toContinuousLinearMap.continuous.add continuous_const
  by_cases hj : ∃ i, L.weight j i ≠ 0
  · have hne : L.eval x.ofLp j ≠ a := fun heq ↦
      hx (Set.mem_biUnion hj (by simpa [eval_layerArrangement] using sub_eq_zero.2 heq))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr (Or.inl (Filter.eventually_of_mem
        ((isOpen_lt haff continuous_const).mem_nhds hlt) fun y hy ↦ halfZeroAct_of_le hy.le))
    · exact Or.inr (Or.inr ⟨hgt, Filter.eventually_of_mem
        ((isOpen_lt continuous_const haff).mem_nhds hgt) fun y hy ↦ halfZeroAct_of_gt hy⟩)
  · push Not at hj
    exact Or.inl fun y ↦ by
      simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, hj]

/-- When `h` is `C^1` on `(a, ∞)`, `layerMap L (halfZeroAct a h)` is `C^1` off the locus. -/
theorem contDiffOn_layerMap_compl {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) {a : ℝ}
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Ioi a)) :
    ContDiffOn ℝ 1 (layerMap L (halfZeroAct a h)) (layerNonDiffLocus L a)ᶜ := by
  intro x hx
  have hpi : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin m) ↦
      fun j : Fin n ↦ halfZeroAct a h (L.eval y.ofLp j)) x := contDiffAt_pi.2 fun j ↦ by
    have hcd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin m) ↦ L.eval y.ofLp j) :=
      (layerRowFun L j).toContinuousLinearMap.contDiff.add contDiff_const
    rcases coord_eventually_eq_halfZeroAct L hx j with hc | hc | ⟨hgt, hc⟩
    · rw [show (fun y : EuclideanSpace ℝ (Fin m) ↦ halfZeroAct a h (L.eval y.ofLp j)) =
          fun _ ↦ halfZeroAct a h (L.bias j) from funext hc]; exact contDiffAt_const
    · exact contDiffAt_const.congr_of_eventuallyEq hc
    · exact ((hh.contDiffAt (Ioi_mem_nhds hgt)).comp x hcd.contDiffAt).congr_of_eventuallyEq hc
  exact ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.contDiff.contDiffAt.comp
    x hpi).contDiffWithinAt

/-- Differentiability of `layerMap L (halfZeroAct a h)` on `(layerNonDiffLocus L a)ᶜ`. -/
theorem differentiableOn_layerMap_compl {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) {a : ℝ}
    {h : ℝ → ℝ} (hh : DifferentiableOn ℝ h (Ioi a)) :
    DifferentiableOn ℝ (layerMap L (halfZeroAct a h)) (layerNonDiffLocus L a)ᶜ := by
  intro x hx
  have hpi : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin m) ↦
      fun j : Fin n ↦ halfZeroAct a h (L.eval y.ofLp j)) x := differentiableAt_pi.2 fun j ↦ by
    have haff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin m) ↦ L.eval y.ofLp j) :=
      (layerRowFun L j).toContinuousLinearMap.differentiable.add_const _
    rcases coord_eventually_eq_halfZeroAct L hx j with hc | hc | ⟨hgt, hc⟩
    · rw [show (fun y : EuclideanSpace ℝ (Fin m) ↦ halfZeroAct a h (L.eval y.ofLp j)) =
          fun _ ↦ halfZeroAct a h (L.bias j) from funext hc]; exact differentiableAt_const _
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hc
    · exact ((hh.differentiableAt (Ioi_mem_nhds hgt)).comp x (haff x)).congr_of_eventuallyEq hc
  exact ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.differentiableAt.comp
    x hpi).differentiableWithinAt

/-- Full-dimensional open chamber `F` of `layerArrangement L a` as a `TopologicalSpace.Opens`. -/
def layerChamberOpens {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a : ℝ)
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L a)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)) :=
  ⟨F.1.1, (faceOfDim_layerArrangement_isOpen_and_subset L a F).1⟩

@[simp]
lemma mem_layerChamberOpens_iff {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a : ℝ)
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L a)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    (x : EuclideanSpace ℝ (Fin m)) :
    x ∈ layerChamberOpens L a F ↔ x ∈ F.1.1 := Iff.rfl

lemma contDiffOn_layerMap_chamber {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (a : ℝ) (h : ℝ → ℝ) (hh : ContDiffOn ℝ 1 h (Ioi a))
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L a)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    ContDiffOn ℝ (0 + 1) (layerMap L (halfZeroAct a h)) (layerChamberOpens L a F) := by
  change ContDiffOn ℝ (0 + 1) (layerMap L (halfZeroAct a h)) F.1.1
  rw [zero_add]
  exact (contDiffOn_layerMap_compl L hh).mono
    (faceOfDim_layerArrangement_isOpen_and_subset L a F).2

/-- Pullback of a singular metric `g` to an open chamber `F` of `layerArrangement L a`. -/
def layerChamberPullback {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a : ℝ) (h : ℝ → ℝ)
    (hh : ContDiffOn ℝ 1 h (Ioi a))
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace ℝ (Fin n)))
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L a)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 0
      (layerChamberOpens L a F) :=
  pullbackFromAmbient (layerChamberOpens L a F) (layerMap L (halfZeroAct a h))
    (contDiffOn_layerMap_chamber L a h hh F) g

lemma layerChamberPullback_def {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a : ℝ) (h : ℝ → ℝ)
    (hh : ContDiffOn ℝ 1 h (Ioi a))
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace ℝ (Fin n)))
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L a)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    layerChamberPullback L a h hh g F =
      pullbackFromAmbient (layerChamberOpens L a F) (layerMap L (halfZeroAct a h))
        (contDiffOn_layerMap_chamber L a h hh F) g :=
  rfl

@[simp]
lemma layerChamberPullback_form {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a : ℝ) (h : ℝ → ℝ)
    (hh : ContDiffOn ℝ 1 h (Ioi a))
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace ℝ (Fin n)))
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L a)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    (p : layerChamberOpens L a F)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) p) :
    (layerChamberPullback L a h hh g F).form p v w =
      g.form (layerMap L (halfZeroAct a h) p.1)
        ((tangentToAmbient (layerMap L (halfZeroAct a h) p.1)).symm
          (fderiv ℝ (layerMap L (halfZeroAct a h)) p.1 (tangentToAmbient p v)))
        ((tangentToAmbient (layerMap L (halfZeroAct a h) p.1)).symm
          (fderiv ℝ (layerMap L (halfZeroAct a h)) p.1 (tangentToAmbient p w))) := by
  have hpf := pullbackFromAmbient_form (layerChamberOpens L a F) (layerMap L (halfZeroAct a h))
    (contDiffOn_layerMap_chamber L a h hh F) g p v w
  have hr : restrictToAmbient (layerChamberOpens L a F) (layerMap L (halfZeroAct a h)) p =
      layerMap L (halfZeroAct a h) p.1 := restrictToAmbient_apply _ _ _
  change (pullbackFromAmbient (layerChamberOpens L a F) (layerMap L (halfZeroAct a h))
    (contDiffOn_layerMap_chamber L a h hh F) g).form p v w = _
  rw [hpf]
  generalize restrictToAmbient (layerChamberOpens L a F) (layerMap L (halfZeroAct a h)) p =
    y at hr ⊢
  subst hr
  rfl

/-- The pullback metric null subspace in any open chamber `F` has dimension at most `m`. -/
theorem finrank_ker_pullback_chamber_le {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a : ℝ)
    (h : ℝ → ℝ) (hh : ContDiffOn ℝ 1 h (Ioi a))
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace ℝ (Fin n)))
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L a)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    (p : layerChamberOpens L a F) :
    Module.finrank ℝ ((layerChamberPullback L a h hh g F).nullSubspace p) ≤ m :=
  (Submodule.finrank_le _).trans_eq
    ((tangentToAmbient p).toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin)

/-- Rank-nullity identity for the pullback metric null subspace in `F` when `g` is positive
definite. -/
theorem finrank_ker_pullback_chamber_eq_of_isPosDef {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) (a : ℝ) (h : ℝ → ℝ) (hh : ContDiffOn ℝ 1 h (Ioi a))
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace ℝ (Fin n))) (hg : g.IsPosDef)
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L a)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    (p : layerChamberOpens L a F) :
    Module.finrank ℝ ((layerChamberPullback L a h hh g F).nullSubspace p) +
        Module.finrank ℝ
          (LinearMap.range (fderiv ℝ (layerMap L (halfZeroAct a h)) p.1).toLinearMap) = m := by
  have hker := nullSubspace_pullbackFromAmbient_eq_ker_fderiv (layerChamberOpens L a F)
    (layerMap L (halfZeroAct a h)) (contDiffOn_layerMap_chamber L a h hh F) g hg p
  change Submodule.map (tangentToAmbient p).toLinearMap
      ((layerChamberPullback L a h hh g F).nullSubspace p) =
    (fderiv ℝ (layerMap L (halfZeroAct a h)) p.1).ker at hker
  have hdim : Module.finrank ℝ ((layerChamberPullback L a h hh g F).nullSubspace p) =
      Module.finrank ℝ (fderiv ℝ (layerMap L (halfZeroAct a h)) p.1).toLinearMap.ker := by
    rw [← LinearEquiv.finrank_map_eq (tangentToAmbient p).toLinearEquiv]
    exact congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin m)) ↦ Module.finrank ℝ S) hker
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ (layerMap L (halfZeroAct a h)) p.1).toLinearMap
  rw [hdim, add_comm]
  exact hrn.trans finrank_euclideanSpace_fin

private lemma fderiv_layerMap_relu_active {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    {p : EuclideanSpace ℝ (Fin m)} (hp : ∀ j : Fin n, 0 < L.eval p.ofLp j) :
    fderiv ℝ (layerMap L (halfZeroAct 0 id)) p = affineEuclidLinear L.weight := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin m) | ∀ j : Fin n, 0 < L.eval y.ofLp j} := by
    rw [show {y : EuclideanSpace ℝ (Fin m) | ∀ j : Fin n, 0 < L.eval y.ofLp j} =
        ⋂ j : Fin n, {y | 0 < L.eval y.ofLp j} by ext; simp]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
      ((continuous_apply j).comp (L.continuous_eval.comp (PiLp.continuous_ofLp 2 _)))
  have hnhds : layerMap L (halfZeroAct 0 id) =ᶠ[𝓝 p] affineEuclidMap L.weight L.bias := by
    filter_upwards [hopen.mem_nhds hp] with y hy
    rw [affineEuclidMap_eq_toLp]; ext j; rw [layerMap_apply, halfZeroAct_of_gt (hy j)]; rfl
  rw [hnhds.fderiv_eq, fderiv_affineEuclidMap]

/-- On `{p | ∀ j, 0 < L.eval p j}` with positive definite `g`, kernel dim is `m - L.weight.rank`. -/
theorem finrank_ker_pullback_relu_allActive {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace ℝ (Fin n))) (hg : g.IsPosDef)
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L 0)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    (p : layerChamberOpens L 0 F) (hact : ∀ j : Fin n, 0 < L.eval p.1.ofLp j) :
    Module.finrank ℝ ((layerChamberPullback L 0 id contDiffOn_id g F).nullSubspace p) +
        L.weight.rank = m := by
  have h1 := finrank_ker_pullback_chamber_eq_of_isPosDef L 0 id contDiffOn_id g hg F p
  rwa [fderiv_layerMap_relu_active L hact, finrank_range_affineEuclidLinear] at h1

private lemma halfZeroAct_ne_zero_of_gt {a : ℝ} {h : ℝ → ℝ}
    (hcont_a : ContinuousAt (halfZeroAct a h) a)
    (hmono : StrictMonoOn h (Ioi a) ∨ StrictAntiOn h (Ioi a))
    {z : ℝ} (hz : a < z) : halfZeroAct a h z ≠ 0 := by
  rw [halfZeroAct_of_gt hz]; obtain ⟨z', haz', hz'z⟩ := exists_between hz
  have hlim : Tendsto h (𝓝[>] a) (𝓝 0) :=
    (by simpa only [ContinuousWithinAt, halfZeroAct_of_le le_rfl] using
      hcont_a.continuousWithinAt (s := Ioi a) : Tendsto (halfZeroAct a h) (𝓝[>] a) (𝓝 0)).congr'
      (by filter_upwards [self_mem_nhdsWithin] with x hx; exact halfZeroAct_of_gt hx)
  rcases hmono with hs | hs
  · have hnn : 0 ≤ h z' := le_of_tendsto hlim <| by
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds haz'))]
        with y hy; exact hs.monotoneOn hy.1 haz' hy.2.le
    exact (lt_of_le_of_lt hnn (hs haz' hz hz'z)).ne'
  · have hnp : h z' ≤ 0 := ge_of_tendsto hlim <| by
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds haz'))]
        with y hy; exact hs.antitoneOn hy.1 haz' hy.2.le
    exact (lt_of_lt_of_le (hs haz' hz hz'z) hnp).ne

/-- Points in `(layerNonDiffLocus L a)ᶜ` in distinct open chambers of `layerArrangement L a`
have distinct `layerMap L (halfZeroAct a h)` outputs. -/
theorem layerMap_ne_of_signVector_ne {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) {a : ℝ}
    {h : ℝ → ℝ} (hcont_a : ContinuousAt (halfZeroAct a h) a)
    (hmono : StrictMonoOn h (Ioi a) ∨ StrictAntiOn h (Ioi a))
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∉ layerNonDiffLocus L a)
    (hy : y ∉ layerNonDiffLocus L a)
    (hsig : HyperplaneArrangement.signVector (layerArrangement L a) x ≠
      HyperplaneArrangement.signVector (layerArrangement L a) y) :
    layerMap L (halfZeroAct a h) x ≠ layerMap L (halfZeroAct a h) y := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, HyperplaneArrangement.signVector (layerArrangement L a) x j ≠
      HyperplaneArrangement.signVector (layerArrangement L a) y j := by
    by_contra hc; push Not at hc; exact hsig (funext hc)
  have hj_row : ∃ i, L.weight j i ≠ 0 := by_contra fun h0 ↦ by
    push Not at h0
    exact hj (by simp [HyperplaneArrangement.signVector_apply, eval_layerArrangement,
      NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, h0])
  have hnx : L.eval x.ofLp j ≠ a :=
    sub_ne_zero.1 fun h0 ↦ hx (Set.mem_biUnion hj_row (by simpa [eval_layerArrangement] using h0))
  have hny : L.eval y.ofLp j ≠ a :=
    sub_ne_zero.1 fun h0 ↦ hy (Set.mem_biUnion hj_row (by simpa [eval_layerArrangement] using h0))
  intro hmap
  have hcomp : halfZeroAct a h (L.eval x.ofLp j) = halfZeroAct a h (L.eval y.ofLp j) := by
    simpa [layerMap_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hmap
  rcases lt_or_gt_of_ne hnx with hxl | hxg <;> rcases lt_or_gt_of_ne hny with hyl | hyg
  · exact hj (by rw [HyperplaneArrangement.signVector_apply, HyperplaneArrangement.signVector_apply,
      eval_layerArrangement, eval_layerArrangement, sign_neg (sub_neg.2 hxl),
      sign_neg (sub_neg.2 hyl)])
  · rw [halfZeroAct_of_le hxl.le] at hcomp
    exact halfZeroAct_ne_zero_of_gt hcont_a hmono hyg hcomp.symm
  · rw [halfZeroAct_of_le hyl.le] at hcomp
    exact halfZeroAct_ne_zero_of_gt hcont_a hmono hxg hcomp
  · exact hj (by rw [HyperplaneArrangement.signVector_apply, HyperplaneArrangement.signVector_apply,
      eval_layerArrangement, eval_layerArrangement, sign_pos (sub_pos.2 hxg),
      sign_pos (sub_pos.2 hyg)])

private lemma halfZeroAct_add_eq (a b : ℝ) (h : ℝ → ℝ) :
    (fun t : ℝ ↦ halfZeroAct a h (t + b)) = halfZeroAct (a - b) (fun t ↦ h (t + b)) := by
  ext t; by_cases ht : t + b ≤ a
  · rw [halfZeroAct_of_le ht, halfZeroAct_of_le (by linarith)]
  · push Not at ht; rw [halfZeroAct_of_gt ht, halfZeroAct_of_gt (by linarith)]

/-- Coordinatewise admissible null curves fix `layerMap L (halfZeroAct a h)` on `[u₀, u₁]`. -/
theorem eq_of_coordwise_isAdmissibleNullCurveOn {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    {a : ℝ} {h : ℝ → ℝ} (hh : DifferentiableOn ℝ h (Ioi a))
    (hmono : StrictMonoOn h (Ioi a) ∨ StrictAntiOn h (Ioi a))
    {γ : ℝ → EuclideanSpace ℝ (Fin m)} {u₀ u₁ : ℝ}
    (hγ : ∀ j : Fin n,
      IsAdmissibleNullCurveOn (layerRowFun L j) (fun t ↦ halfZeroAct a h (t + L.bias j)) γ u₀ u₁) :
    ∀ s ∈ Icc u₀ u₁, layerMap L (halfZeroAct a h) (γ s) = layerMap L (halfZeroAct a h) (γ u₀) := by
  intro s hs; ext j
  simp only [layerMap_apply, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  change halfZeroAct a h (layerRowFun L j (γ s) + L.bias j) =
    halfZeroAct a h (layerRowFun L j (γ u₀) + L.bias j)
  have hh' : DifferentiableOn ℝ (fun t ↦ h (t + L.bias j)) (Ioi (a - L.bias j)) :=
    hh.comp (differentiable_id.add_const (L.bias j)).differentiableOn
      fun t ht ↦ by simp only [mem_Ioi] at ht ⊢; linarith
  have hmono' : StrictMonoOn (fun t ↦ h (t + L.bias j)) (Ioi (a - L.bias j)) ∨
      StrictAntiOn (fun t ↦ h (t + L.bias j)) (Ioi (a - L.bias j)) := by
    rcases hmono with hm | hm
    · exact Or.inl fun x hx y hy hxy ↦ hm (mem_Ioi.2 (by linarith [mem_Ioi.1 hx]))
        (mem_Ioi.2 (by linarith [mem_Ioi.1 hy])) (by linarith)
    · exact Or.inr fun x hx y hy hxy ↦ hm (mem_Ioi.2 (by linarith [mem_Ioi.1 hx]))
        (mem_Ioi.2 (by linarith [mem_Ioi.1 hy])) (by linarith)
  have hγ' : IsAdmissibleNullCurveOn (layerRowFun L j)
      (halfZeroAct (a - L.bias j) (fun t ↦ h (t + L.bias j))) γ u₀ u₁ := by
    rw [← halfZeroAct_add_eq]; exact hγ j
  simpa only [← halfZeroAct_add_eq] using
    eq_of_isAdmissibleNullCurveOn_halfZeroAct (layerRowFun L j) hh' hmono' hγ' s hs

/-- No coordinatewise admissible null curve crosses between open chambers of `layerArrangement`. -/
theorem not_coordwise_isAdmissibleNullCurveOn_of_signVector_ne {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) {a : ℝ} {h : ℝ → ℝ}
    (hcont_a : ContinuousAt (halfZeroAct a h) a) (hh : DifferentiableOn ℝ h (Ioi a))
    (hmono : StrictMonoOn h (Ioi a) ∨ StrictAntiOn h (Ioi a))
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∉ layerNonDiffLocus L a)
    (hy : y ∉ layerNonDiffLocus L a)
    (hsig : HyperplaneArrangement.signVector (layerArrangement L a) x ≠
      HyperplaneArrangement.signVector (layerArrangement L a) y) :
    ¬ ∃ (γ : ℝ → EuclideanSpace ℝ (Fin m)) (u₀ u₁ : ℝ), γ u₀ = x ∧ γ u₁ = y ∧
      ∀ j : Fin n, IsAdmissibleNullCurveOn (layerRowFun L j)
        (fun t ↦ halfZeroAct a h (t + L.bias j)) γ u₀ u₁ := by
  rintro ⟨γ, u₀, u₁, rfl, rfl, hγ⟩
  have hlt := (hγ ⟨0, by_contra fun h0 ↦ hsig (funext fun j ↦
    Fin.elim0 (Nat.eq_zero_of_not_pos h0 ▸ j))⟩).1.lt
  exact layerMap_ne_of_signVector_ne L hcont_a hmono hx hy hsig
    (eq_of_coordwise_isAdmissibleNullCurveOn L hh hmono hγ u₁ (right_mem_Icc.2 hlt.le)).symm

/-- Within any chamber `F`, null-curve equivalence for positive-definite pullback fixes output. -/
theorem layerMap_eq_of_nullCurveEquiv_chamber {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    {a : ℝ} {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Ioi a))
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace ℝ (Fin n))) (hg : g.IsPosDef)
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L a)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    {x y : layerChamberOpens L a F}
    (heq : NullCurveEquiv (layerChamberPullback L a h hh g F) x y) :
    layerMap L (halfZeroAct a h) x.1 = layerMap L (halfZeroAct a h) y.1 :=
  eq_of_nullCurveEquiv_pullbackFromAmbient (layerChamberOpens L a F)
    (layerMap L (halfZeroAct a h)) (contDiffOn_layerMap_chamber L a h hh F) g hg heq

lemma eqOn_layerMap_relu_chamber {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L 0)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    EqOn (layerMap L (halfZeroAct 0 id))
      (affineEuclidMap
        (Matrix.of fun j i ↦
          if HyperplaneArrangement.signOfFace (layerArrangement L 0) F.1 j = 1
          then L.weight j i else 0)
        (fun j ↦
          if HyperplaneArrangement.signOfFace (layerArrangement L 0) F.1 j = 1
          then L.bias j else 0))
      F.1.1 := by
  intro y hy
  rw [affineEuclidMap_eq_toLp]; ext j
  have hsj : HyperplaneArrangement.signOfFace (layerArrangement L 0) F.1 j =
      SignType.sign (L.eval y.ofLp j) := by
    simpa [HyperplaneArrangement.signVector_apply, eval_layerArrangement] using
      congrFun (HyperplaneArrangement.signOfFace_eq_signVector hy) j
  by_cases hpos : HyperplaneArrangement.signOfFace (layerArrangement L 0) F.1 j = 1
  · rw [layerMap_apply, halfZeroAct_of_gt (by rw [← sign_eq_one_iff, ← hsj]; exact hpos)]
    simp [hpos, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  · have hyl : L.eval y.ofLp j ≤ 0 := by
      rcases lt_or_ge 0 (L.eval y.ofLp j) with hgt | hle
      exacts [absurd (hsj.trans (sign_pos hgt)) hpos, hle]
    rw [layerMap_apply, halfZeroAct_of_le hyl]
    simp [hpos, Matrix.mulVec, dotProduct]

lemma fderiv_layerMap_relu_chamber {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L 0)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ F.1.1) :
    fderiv ℝ (layerMap L (halfZeroAct 0 id)) p =
      affineEuclidLinear (Matrix.of fun j i ↦
        if HyperplaneArrangement.signOfFace (layerArrangement L 0) F.1 j = 1
        then L.weight j i else 0) := by
  have hnhds : layerMap L (halfZeroAct 0 id) =ᶠ[𝓝 p] affineEuclidMap
      (Matrix.of fun j i ↦
        if HyperplaneArrangement.signOfFace (layerArrangement L 0) F.1 j = 1
        then L.weight j i else 0)
      (fun j ↦
        if HyperplaneArrangement.signOfFace (layerArrangement L 0) F.1 j = 1
        then L.bias j else 0) :=
    Filter.eventually_of_mem ((faceOfDim_layerArrangement_isOpen_and_subset L 0 F).1.mem_nhds hp)
      (eqOn_layerMap_relu_chamber L F)
  rw [hnhds.fderiv_eq, fderiv_affineEuclidMap]

/-- Bidirectional single-layer ReLU chamber fiber characterization: for positive-definite `g`,
two points in an open chamber `F` have equal `ReLU`-layer output if and only if they are
connected by a piecewise `C^1` null curve inside `F`. -/
theorem layerMap_relu_eq_iff_nullCurveEquiv_chamber {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace ℝ (Fin n))) (hg : g.IsPosDef)
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L 0)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    (x y : layerChamberOpens L 0 F) :
    layerMap L (halfZeroAct 0 id) x.1 = layerMap L (halfZeroAct 0 id) y.1 ↔
      NullCurveEquiv (layerChamberPullback L 0 id contDiffOn_id g F) x y :=
  nullCurveEquiv_pullbackFromAmbient_iff_of_eqOn_affine (layerChamberOpens L 0 F)
    F.1.2.convex (layerMap L (halfZeroAct 0 id))
    (contDiffOn_layerMap_chamber L 0 id contDiffOn_id F)
    _ _ (eqOn_layerMap_relu_chamber L F) g hg x y

lemma signOfFace_ne_zero_of_row_ne {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L 0)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    {j₀ : Fin n} (hj₀ : ∃ i, L.weight j₀ i ≠ 0) {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ F.1.1) :
    HyperplaneArrangement.signOfFace (layerArrangement L 0) F.1 j₀ ≠ 0 := fun h0 ↦
  (faceOfDim_layerArrangement_isOpen_and_subset L 0 F).2 hp (Set.mem_biUnion hj₀
    (sign_eq_zero_iff.1
      ((congrFun (HyperplaneArrangement.signOfFace_eq_signVector hp) j₀).symm.trans h0)))

/-- For a constant-diagonal positive-definite metric `g`, adjacent full-dimensional open ReLU
chambers differing at a nonzero-row hyperplane `j₀` have distinct pullback metric matrices. -/
theorem relu_adjacent_chambers_pullback_ne_of_constDiag {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace ℝ (Fin n))) (hg : g.IsPosDef)
    (hdiag : ∀ y : EuclideanSpace ℝ (Fin n), ∀ i j : Fin n, i ≠ j → toMatrixAmbient g y i j = 0)
    (hconst : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ∀ k : Fin n,
      toMatrixAmbient g y₁ k k = toMatrixAmbient g y₂ k k)
    (F₁ F₂ : HyperplaneArrangement.FaceOfDim (layerArrangement L 0)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    (j₀ : Fin n) (hj₀_row : ∃ i, L.weight j₀ i ≠ 0)
    (hadj : ∀ k : Fin n, k ≠ j₀ →
      HyperplaneArrangement.signOfFace (layerArrangement L 0) F₁.1 k =
        HyperplaneArrangement.signOfFace (layerArrangement L 0) F₂.1 k)
    (hdiff : HyperplaneArrangement.signOfFace (layerArrangement L 0) F₁.1 j₀ ≠
      HyperplaneArrangement.signOfFace (layerArrangement L 0) F₂.1 j₀)
    (p₁ : layerChamberOpens L 0 F₁) (p₂ : layerChamberOpens L 0 F₂) :
    toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₁) p₁ ≠
      toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₂) p₂ := by
  let σ₁ := HyperplaneArrangement.signOfFace (layerArrangement L 0) F₁.1
  let σ₂ := HyperplaneArrangement.signOfFace (layerArrangement L 0) F₂.1
  have hnz₁ := signOfFace_ne_zero_of_row_ne L F₁ hj₀_row p₁.2
  have hnz₂ := signOfFace_ne_zero_of_row_ne L F₂ hj₀_row p₂.2
  let v₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (L.weight j₀)
  have hv_sq : 0 < (∑ i : Fin m, L.weight j₀ i * v₀ i) ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := hj₀_row
    exact sq_pos_of_pos (Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.2 hi₀⟩)
  let T : (Fin n → SignType) → Fin n → ℝ := fun σ k ↦
    if σ k = 1 then toMatrixAmbient g 0 k k * (∑ i : Fin m, L.weight k i * v₀ i) ^ 2 else 0
  have hquad : ∀ (F : HyperplaneArrangement.FaceOfDim (layerArrangement L 0)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) (p : layerChamberOpens L 0 F),
      (layerChamberPullback L 0 id contDiffOn_id g F).form p
          ((tangentToAmbient p).symm v₀) ((tangentToAmbient p).symm v₀) =
        ∑ k : Fin n, T (HyperplaneArrangement.signOfFace (layerArrangement L 0) F.1) k := by
    intro F p
    rw [layerChamberPullback_form, form_eq_sum_toMatrixAmbient,
      fderiv_layerMap_relu_chamber L F p.2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k
        (fun r _ hr ↦ by rw [hdiag _ k r hr.symm, mul_zero, zero_mul])
        (fun hk ↦ absurd (Finset.mem_univ k) hk),
      hconst (layerMap L (halfZeroAct 0 id) p.1) 0 k]
    have hft : ∀ (z : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)),
        NormedSpace.fromTangentSpace (𝕜 := ℝ) z ((tangentToAmbient z).symm w) = w :=
      fun _ _ ↦ rfl
    rw [hft, ContinuousLinearEquiv.apply_symm_apply, affineEuclidLinear_apply]
    simp_rw [Matrix.of_apply]
    dsimp only [T]
    by_cases hk1 : HyperplaneArrangement.signOfFace (layerArrangement L 0) F.1 k = 1
    · simp only [hk1, ↓reduceIte]
      ring
    · simp only [hk1, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  intro hmat
  have hform : ∑ k : Fin n, T σ₁ k = ∑ k : Fin n, T σ₂ k := by
    rw [← hquad F₁ p₁, ← hquad F₂ p₂, form_eq_sum_toMatrix, form_eq_sum_toMatrix, hmat]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hform
  have hrest : ∑ k ∈ Finset.univ.erase j₀, T σ₁ k = ∑ k ∈ Finset.univ.erase j₀, T σ₂ k :=
    Finset.sum_congr rfl fun k hk ↦ by simp only [T, σ₁, σ₂, hadj k (Finset.mem_erase.1 hk).1]
  have hj₀_eq : T σ₁ j₀ = T σ₂ j₀ := by linarith
  have hg0 : 0 < toMatrixAmbient g 0 j₀ j₀ := by
    rw [toMatrixAmbient_apply]
    exact (g.isPosDef_iff.mp hg) 0 _ fun h0 ↦ by
      have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin n) ↦ f j₀)
        (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin n))) h0)
      simp at h1
  have hC : 0 < toMatrixAmbient g 0 j₀ j₀ * (∑ i : Fin m, L.weight j₀ i * v₀ i) ^ 2 :=
    mul_pos hg0 hv_sq
  by_cases h1 : σ₁ j₀ = 1
  · have h2 : σ₂ j₀ ≠ 1 := fun h2 ↦ hdiff (h1.trans h2.symm)
    dsimp only [T] at hj₀_eq
    rw [ite_eq_left_iff.2 fun h ↦ absurd h1 h, ite_eq_right_iff.2 fun h ↦ absurd h h2] at hj₀_eq
    linarith
  · have h2 : σ₂ j₀ = 1 := by
      cases hs1 : σ₁ j₀ <;> cases hs2 : σ₂ j₀ <;>
        first | exact absurd hs1 hnz₁ | exact absurd hs2 hnz₂ |
          exact absurd (hs1.trans hs2.symm) hdiff | exact absurd hs1 h1 | rfl
    dsimp only [T] at hj₀_eq
    rw [ite_eq_right_iff.2 fun h ↦ absurd h h1, ite_eq_left_iff.2 fun h ↦ absurd h2 h] at hj₀_eq
    linarith

/-- Euclidean specialization of `relu_adjacent_chambers_pullback_ne_of_constDiag`. -/
theorem relu_adjacent_chambers_pullback_ne_ofEuclidean {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n)
    (F₁ F₂ : HyperplaneArrangement.FaceOfDim (layerArrangement L 0)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    (j₀ : Fin n) (hj₀_row : ∃ i, L.weight j₀ i ≠ 0)
    (hadj : ∀ k : Fin n, k ≠ j₀ →
      HyperplaneArrangement.signOfFace (layerArrangement L 0) F₁.1 k =
        HyperplaneArrangement.signOfFace (layerArrangement L 0) F₂.1 k)
    (hdiff : HyperplaneArrangement.signOfFace (layerArrangement L 0) F₁.1 j₀ ≠
      HyperplaneArrangement.signOfFace (layerArrangement L 0) F₂.1 j₀)
    (p₁ : layerChamberOpens L 0 F₁) (p₂ : layerChamberOpens L 0 F₂) :
    toMatrix (layerChamberPullback L 0 id contDiffOn_id
      (ofEuclidean (EuclideanSpace ℝ (Fin n)) 0) F₁) p₁ ≠
      toMatrix (layerChamberPullback L 0 id contDiffOn_id
        (ofEuclidean (EuclideanSpace ℝ (Fin n)) 0) F₂) p₂ :=
  relu_adjacent_chambers_pullback_ne_of_constDiag L
    (ofEuclidean (EuclideanSpace ℝ (Fin n)) 0)
    (isPosDef_ofEuclidean 0)
    (fun _ i j hij ↦ by
      simp [toMatrixAmbient_apply, ofEuclidean_form, PiLp.inner_apply, PiLp.single_apply, hij])
    (fun _ _ k ↦ by
      simp [toMatrixAmbient_apply, ofEuclidean_form])
    F₁ F₂ j₀ hj₀_row hadj hdiff p₁ p₂

/-- An all-inactive ReLU chamber and an active nonzero-row chamber have distinct pullbacks. -/
theorem relu_inactive_active_chambers_pullback_ne {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace ℝ (Fin n))) (hg : g.IsPosDef)
    (F₁ F₂ : HyperplaneArrangement.FaceOfDim (layerArrangement L 0)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    (hinact : ∀ k : Fin n, HyperplaneArrangement.signOfFace (layerArrangement L 0) F₁.1 k ≠ 1)
    {j₀ : Fin n} (hact : HyperplaneArrangement.signOfFace (layerArrangement L 0) F₂.1 j₀ = 1)
    {i₀ : Fin m} (hi₀ : L.weight j₀ i₀ ≠ 0)
    (p₁ : layerChamberOpens L 0 F₁) (p₂ : layerChamberOpens L 0 F₂) :
    toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₁) p₁ ≠
      toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₂) p₂ := by
  let v₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ 1
  have hf1 : fderiv ℝ (layerMap L (halfZeroAct 0 id)) p₁.1 v₀ = 0 := by
    rw [fderiv_layerMap_relu_chamber L F₁ p₁.2]; ext k; simp [affineEuclidLinear_apply, hinact k]
  have hf2_ne : fderiv ℝ (layerMap L (halfZeroAct 0 id)) p₂.1 v₀ ≠ 0 := by
    intro h0; have hk := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w j₀) h0
    rw [fderiv_layerMap_relu_chamber L F₂ p₂.2, affineEuclidLinear_apply] at hk
    suffices L.weight j₀ i₀ = 0 from hi₀ this
    simpa [v₀, PiLp.single_apply, hact] using hk
  intro hmat
  have h1 : (layerChamberPullback L 0 id contDiffOn_id g F₁).form p₁
      ((tangentToAmbient p₁).symm v₀) ((tangentToAmbient p₁).symm v₀) = 0 := by
    rw [layerChamberPullback_form, ContinuousLinearEquiv.apply_symm_apply, hf1, map_zero]
    simp
  have h2 : 0 < (layerChamberPullback L 0 id contDiffOn_id g F₂).form p₂
      ((tangentToAmbient p₂).symm v₀) ((tangentToAmbient p₂).symm v₀) := by
    rw [layerChamberPullback_form, ContinuousLinearEquiv.apply_symm_apply]
    refine (g.isPosDef_iff.mp hg) _ _ fun h0 ↦ hf2_ne ?_
    have := congrArg (tangentToAmbient (layerMap L (halfZeroAct 0 id) p₂.1)) h0
    simpa using this
  rw [form_eq_sum_toMatrix] at h1 h2
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h1 h2
  rw [hmat] at h1
  linarith

end GenericReluLayers

end

end Papers.arxiv_2404_06104

