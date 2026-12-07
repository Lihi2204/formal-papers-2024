module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v2), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import Papers.arxiv_2403_12270.ObserverBundleProjection

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Concrete Hyperbolic Mass-Shell Measure `σ^m_x` & Spatial Momentum Charts

This module constructs the intrinsic hyperbolic fiber measure `σ^m_x` on `U^m_x M` (Lemma 10,
Section 3.1 of Basquens, Lasanta, Mompó, Varo, and Villaseñor, `arXiv:2403.12270v2`):

1. **Orthochronous Lorentzian frames at every spacetime point**:
   `IsOrthochronousFrame`, `finrank_tangentSpace_of_isLorentzianMetric`, recursive positive-definite
   Gram–Schmidt on `τ_or(x)^⊥`, `exists_orthochronousFrame`, and `canonicalOrthochronousFrame`.
2. **One-particle phase space `𝒫` and mass-shell bundles `U^m M`**:
   `IsOneParticlePhaseSpace`, `OneParticlePhaseSpace`, `IsMassShellObserver`, `MassShellBundle`,
   and `MassShellFiber`.
3. **Spatial momentum chart & concrete hyperbolic measure `σ^m_x` (Lemma 10, `main.tex:586`)**:
   `massShellTimeCoord` (`v⁰(w) = √(m² + ∑_i w_i²)`), `massShellCoordMeasurableEquiv`,
   `massShellCoordHomeomorph`, `massShellHyperbolicMeasure`, Lorentz-frame invariance
   `massShellHyperbolicMeasure_eq_of_frame` via `lintegral_image_eq_lintegral_abs_det_fderiv_mul`,
   Bochner evaluation `integral_massShellHyperbolicMeasure_eq`, and Lemma 10's general coordinate
   density identity `(m / v⁰) |det(∂w/∂u)| = m √|det G_e| / |g_x(e_0, v)|`
   (`massShellHyperbolicMeasure_coord_jacobian`).

## Main declarations

* `Papers.«arxiv-2403.12270».IsOneParticlePhaseSpace`,
  `Papers.«arxiv-2403.12270».OneParticlePhaseSpace`,
  `Papers.«arxiv-2403.12270».IsMassShellObserver`,
  `Papers.«arxiv-2403.12270».MassShellBundle`,
  `Papers.«arxiv-2403.12270».MassShellFiber`
* `Papers.«arxiv-2403.12270».IsOrthochronousFrame`,
  `Papers.«arxiv-2403.12270».exists_orthochronousFrame`,
  `Papers.«arxiv-2403.12270».canonicalOrthochronousFrame`
* `Papers.«arxiv-2403.12270».massShellTimeCoord`,
  `Papers.«arxiv-2403.12270».massShellCoordMeasurableEquiv`,
  `Papers.«arxiv-2403.12270».massShellCoordHomeomorph`,
  `Papers.«arxiv-2403.12270».massShellHyperbolicMeasure`,
  `Papers.«arxiv-2403.12270».massShellHyperbolicMeasure_eq_of_frame`,
  `Papers.«arxiv-2403.12270».integral_massShellHyperbolicMeasure_eq`,
  `Papers.«arxiv-2403.12270».massShellHyperbolicMeasure_coord_jacobian`

## Source correspondence

* `main.tex` (`arXiv:2403.12270v2`, Section 3.1):
  - One-particle phase space `𝒫` and mass-shell bundles `U^m M` (lines 553–565):
    `OneParticlePhaseSpace`, `MassShellBundle`, `MassShellFiber`.
  - Lemma 10 (`σ^m_x(v) = (m √(-det g_x) / |g_{0μ} v^μ|) dv^1 ⋯ dv^n`, line 586):
    `massShellHyperbolicMeasure`, `massShellHyperbolicMeasure_eq_of_frame`,
    `massShellHyperbolicMeasure_coord_jacobian`.

-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set Topology
open TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix

namespace Papers.arxiv_2403_12270

/-! ### 1. Coordinate Split `Fin (1 + n) ≃ Fin 1 ⊕ Fin n` & Determinant Block Lemmas -/

section CoordHelpers

/-- Split `Fin (1 + n)` into index `0` and spatial indices `Fin.natAdd 1 i` (`i : Fin n`). -/
@[expose] def prependCoord {n : ℕ} (c0 : ℝ) (w : Fin n → ℝ) : Fin (1 + n) → ℝ :=
  fun K ↦ if h : K.1 = 0 then c0 else w ⟨K.1 - 1, by omega⟩

theorem prependCoord_apply {n : ℕ} (c0 : ℝ) (w : Fin n → ℝ) (K : Fin (1 + n)) :
    prependCoord c0 w K = if h : K.1 = 0 then c0 else w ⟨K.1 - 1, by omega⟩ :=
  rfl

@[simp]
theorem prependCoord_zero {n : ℕ} (c0 : ℝ) (w : Fin n → ℝ) :
    prependCoord c0 w 0 = c0 := by
  simp [prependCoord]

@[simp]
theorem prependCoord_natAdd {n : ℕ} (c0 : ℝ) (w : Fin n → ℝ) (i : Fin n) :
    prependCoord c0 w (Fin.natAdd 1 i) = w i := by
  simp [prependCoord, Fin.natAdd]

theorem prependCoord_eta {n : ℕ} (c : Fin (1 + n) → ℝ) :
    prependCoord (c 0) (fun i ↦ c (Fin.natAdd 1 i)) = c := by
  ext ⟨k, hk⟩
  rcases k with _ | i
  · rfl
  · simp only [prependCoord, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]
    congr 1
    ext
    simp [Fin.natAdd, Nat.add_comm]

theorem sum_fin_one_add {n : ℕ} {α : Type*} [AddCommMonoid α] (F : Fin (1 + n) → α) :
    (∑ K : Fin (1 + n), F K) = F 0 + ∑ i : Fin n, F (Fin.natAdd 1 i) := by
  let e : Fin (n + 1) ≃ Fin (1 + n) := finCongr (Nat.add_comm n 1)
  have hsum : (∑ K : Fin (1 + n), F K) = ∑ K : Fin (n + 1), F (e K) :=
    (Equiv.sum_comp e F).symm
  rw [hsum, Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ congrArg F ?_
  ext
  simp [e, Fin.natAdd, Nat.add_comm]

/-- Canonical equivalence `(Fin 1 ⊕ Fin n) ≃ Fin (1 + n)` mapping `Sum.inl 0 ↦ 0` and
`Sum.inr i ↦ Fin.natAdd 1 i`. -/
@[expose] def finOneSumEquiv (n : ℕ) : (Fin 1 ⊕ Fin n) ≃ Fin (1 + n) :=
  finSumFinEquiv

theorem finOneSumEquiv_inl_zero (n : ℕ) :
    finOneSumEquiv n (Sum.inl 0) = 0 := by
  ext; simp [finOneSumEquiv]

theorem finOneSumEquiv_inr (n : ℕ) (i : Fin n) :
    finOneSumEquiv n (Sum.inr i) = Fin.natAdd 1 i := by
  ext; simp [finOneSumEquiv, Fin.natAdd]

/-- Block shear determinant identity for `(1 + n) × (1 + n)` tangent-Jacobian matrices:
if row `0` is `c0` followed by `rᵀ` and the lower `(n × (1 + n))` block is `col` followed by `A`,
and `d0 * r_j + ∑_i d_i A_{ij} = 0` for all `j`, then
`d0 * det M = (d0 * c0 + ∑_i d_i * col_i) * det A`. -/
theorem det_bordered_matrix_row_elim {n : ℕ}
    (c0 : ℝ) (r col : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (d0 : ℝ) (d : Fin n → ℝ)
    (hortho : ∀ j : Fin n, d0 * r j + ∑ i : Fin n, d i * A i j = 0) :
    (d0 *
      (Matrix.reindex (finOneSumEquiv n) (finOneSumEquiv n)
        (Matrix.fromBlocks (Matrix.of fun _ _ ↦ c0) (Matrix.of fun _ j ↦ r j)
          (Matrix.of fun i _ ↦ col i) A)).det) =
      (d0 * c0 + ∑ i : Fin n, d i * col i) * A.det := by
  let MB : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ c0) (Matrix.of fun _ j ↦ r j)
      (Matrix.of fun i _ ↦ col i) A
  let SB : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ d0) (Matrix.of fun _ i ↦ d i) 0 1
  have hM_det : (Matrix.reindex (finOneSumEquiv n) (finOneSumEquiv n) MB).det = MB.det :=
    Matrix.det_reindex_self (finOneSumEquiv n) MB
  have hSB_det : SB.det = d0 := by
    dsimp only [SB]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one, Matrix.det_one, mul_one]
    rfl
  have hprod : SB * MB =
      Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ d0 * c0 + ∑ i : Fin n, d i * col i)
        0
        (Matrix.of fun i _ ↦ col i)
        A := by
    dsimp only [SB, MB]
    rw [Matrix.fromBlocks_multiply]
    ext (a | i) (b | j)
    · rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
      simp [Matrix.mul_apply]
    · rw [Subsingleton.elim a 0]
      simpa [Matrix.mul_apply] using hortho j
    · rw [Subsingleton.elim b 0]
      simp
    · simp
  have hprod_det : (SB * MB).det = (d0 * c0 + ∑ i : Fin n, d i * col i) * A.det := by
    rw [hprod, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]
    rfl
  calc d0 * (Matrix.reindex (finOneSumEquiv n) (finOneSumEquiv n) MB).det
      = SB.det * MB.det := by rw [hSB_det, hM_det]
    _ = (SB * MB).det := (Matrix.det_mul SB MB).symm
    _ = (d0 * c0 + ∑ i : Fin n, d i * col i) * A.det := hprod_det

theorem abs_det_of_lorentz_orthog {n : ℕ} (Λ : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)
    (hΛ : Λᵀ * minkowskiMetricMatrix n * Λ = minkowskiMetricMatrix n) :
    |Λ.det| = 1 := by
  have hd := congrArg Matrix.det hΛ
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_minkowskiMetricMatrix] at hd
  have hsq : Λ.det ^ 2 = 1 := by nlinarith
  rcases sq_eq_one_iff.mp hsq with h | h
  · rw [h, abs_one]
  · rw [h, abs_neg, abs_one]

end CoordHelpers

/-! ### 2. Orthochronous Lorentzian Frames at Every Spacetime Point -/

section OrthochronousFrames

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- An orthochronous Lorentzian orthonormal frame at `x ∈ M`: a linear equivalence
`b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] T_x M` sending `Pi.single I 1` to a Minkowski-orthonormal basis whose
timelike leg `b(e_0)` is future-directed with respect to `τ_or`. -/
@[expose] def IsOrthochronousFrame (τ_or : TimeOrientation g) (n : ℕ) (x : M)
    (b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x) : Prop :=
  (∀ I₁ J₁ : Fin (1 + n),
    g x (b (Pi.single I₁ 1)) (b (Pi.single J₁ 1)) = minkowskiMetricMatrix n I₁ J₁) ∧
    IsFutureTimelikeVector τ_or x (b (Pi.single 0 1))

theorem RestrictedFrameFiber.isOrthochronousFrame
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))} {x : M}
    (u : RestrictedFrameFiber hg τ_or o x) :
    IsOrthochronousFrame τ_or n x u.1 :=
  ⟨fun I₁ J₁ ↦ g_frameBasisVec ⟨x, u⟩ I₁ J₁, futureTimelike_frameBasisVec_zero ⟨x, u⟩⟩

omit [FiniteDimensional ℝ E] in
theorem g_orthochronousFrame_sum {τ_or : TimeOrientation g} {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b) (c₁ c₂ : Fin (1 + n) → ℝ) :
    g x (b c₁) (b c₂) = ∑ K : Fin (1 + n), minkowskiSign n K * c₁ K * c₂ K := by
  have hexp : ∀ c : Fin (1 + n) → ℝ, b c = ∑ K : Fin (1 + n), c K • b (Pi.single K 1) := by
    intro c
    have hc : c = ∑ K : Fin (1 + n), c K • Pi.single K 1 := by
      ext K; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun K _ ↦ map_smul b _ _
  rw [hexp c₁, hexp c₂, map_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [g.apply_comm, map_sum, Finset.sum_eq_single K]
  · simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hb.1, minkowskiMetricMatrix_def, Matrix.diagonal_apply, ite_true]
    ring
  · intro L _ hLK
    simp [map_smul, smul_eq_mul, hb.1, minkowskiMetricMatrix_def, hLK.symm]
  · intro h; exact absurd (Finset.mem_univ K) h

omit [FiniteDimensional ℝ E] in
/-- On a Lorentzian manifold of spatial dimension `n`, every tangent space has dimension `1 + n`. -/
theorem finrank_tangentSpace_of_isLorentzianMetric
    (hg : IsLorentzianMetric n g) (x : M) :
    Module.finrank ℝ (TangentSpace I x) = 1 + n := by
  let Q := (g x).toBilinForm.toQuadraticMap
  have hrad : Q.radical = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    refine (g.nondegenerate x).1 v fun w ↦ ?_
    change g x v w = 0
    have hv1 : g x v v = 0 := (QuadraticMap.mem_radical_iff'.mp hv).1
    have hv2 : g x (v + w) (v + w) = g x w w := (QuadraticMap.mem_radical_iff'.mp hv).2 w
    simp only [map_add, add_apply, g.apply_comm x w v] at hv2
    linarith
  have hnd : Q.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hrad
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hnd
  have hsig : g.signature x = (n, 1) := (isLorentzianMetric_iff n g).mp hg x
  have hpos : sigPos Q = n := by
    rw [← ContMDiffNondegenerateMetric.signature_fst g x, hsig]
  have hneg : sigNeg Q = 1 := by
    rw [← ContMDiffNondegenerateMetric.signature_snd g x, hsig]
  omega

/-- Inductive Gram–Schmidt orthonormalization for a symmetric positive-definite bilinear form `B`
on a finite-dimensional real vector space `W`. -/
private theorem exists_orthonormal_tuple_of_posDef
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hB_symm : ∀ u v : W, B u v = B v u)
    (hB_pos : ∀ u : W, u ≠ 0 → 0 < B u u) :
    ∀ k : ℕ, k ≤ Module.finrank ℝ W →
      ∃ e : Fin k → W, ∀ i j : Fin k, B (e i) (e j) = if i = j then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    obtain ⟨e₀, he₀⟩ := ih (Nat.le_of_succ_le hk)
    have hli : LinearIndependent ℝ e₀ := by
      refine linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_
      have hpair : B (∑ j ∈ s, c j • e₀ j) (e₀ i) = 0 := by
        rw [hc, map_zero, LinearMap.zero_apply]
      rw [map_sum, LinearMap.sum_apply] at hpair
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, he₀] at hpair
      rw [Finset.sum_eq_single i] at hpair
      · simpa using hpair
      · intro j _ hji; simp [hji]
      · intro hni; exact absurd hi hni
    have hlt_top : Submodule.span ℝ (Set.range e₀) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      have hfr := finrank_span_eq_card hli
      rw [htop, finrank_top, Fintype.card_fin] at hfr
      omega
    obtain ⟨v_raw, -, hv_not_mem⟩ := IsConcreteLE.exists_of_lt hlt_top
    let w : W := v_raw - ∑ j : Fin k, B (e₀ j) v_raw • e₀ j
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv_not_mem
      have hv_eq : v_raw = ∑ j : Fin k, B (e₀ j) v_raw • e₀ j := sub_eq_zero.mp hw0
      rw [hv_eq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hw_ortho : ∀ j : Fin k, B (e₀ j) w = 0 := by
      intro j
      simp only [w, map_sub, map_sum, map_smul, smul_eq_mul, he₀]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [hlj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hw_pos : 0 < B w w := hB_pos w hw_ne
    let u_new : W := (Real.sqrt (B w w))⁻¹ • w
    have hu_norm : B u_new u_new = 1 := by
      simp only [u_new, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hsq : Real.sqrt (B w w) * Real.sqrt (B w w) = B w w := Real.mul_self_sqrt hw_pos.le
      have hne : Real.sqrt (B w w) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
      field_simp [hne]
      linarith
    refine ⟨Fin.snoc e₀ u_new, fun i j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [Fin.snoc_last, hu_norm]
    · have hne : Fin.last k ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
      simp only [Fin.snoc_last, Fin.snoc_castSucc, hne, ite_false]
      rw [hB_symm, map_smul, smul_eq_mul, hw_ortho j', mul_zero]
    · have hne : i'.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last i').ne
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hne, ite_false, u_new, map_smul, smul_eq_mul,
        hw_ortho i', mul_zero]
    · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
      exact he₀ i' j'

/-- Every point `x` of a time-oriented Lorentzian manifold `(M, g, τ_or)` of spatial dimension `n`
admits an orthochronous Lorentzian orthonormal frame `b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] T_x M`. -/
theorem exists_orthochronousFrame
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g) (x : M) :
    ∃ b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x, IsOrthochronousFrame τ_or n x b := by
  have hT_neg : g x (τ_or x) (τ_or x) < 0 := τ_or.timelike x
  have hneg_pos : 0 < -g x (τ_or x) (τ_or x) := neg_pos.mpr hT_neg
  let cT : ℝ := (Real.sqrt (-g x (τ_or x) (τ_or x)))⁻¹
  have hcT_pos : 0 < cT := inv_pos.mpr (Real.sqrt_pos.mpr hneg_pos)
  let T₀ : TangentSpace I x := cT • τ_or x
  have hT₀_fut : IsFutureTimelikeVector τ_or x T₀ :=
    (τ_or.isFutureTimelikeVector_self x).smul hcT_pos
  have hT₀_norm : g x T₀ T₀ = -1 := by
    simp only [T₀, map_smul, smul_apply, smul_eq_mul]
    have hsq : Real.sqrt (-g x (τ_or x) (τ_or x)) * Real.sqrt (-g x (τ_or x) (τ_or x)) =
        -g x (τ_or x) (τ_or x) := Real.mul_self_sqrt hneg_pos.le
    have hs_ne : Real.sqrt (-g x (τ_or x) (τ_or x)) ≠ 0 := (Real.sqrt_pos.mpr hneg_pos).ne'
    dsimp only [cT]
    field_simp [hs_ne]
    linarith
  let φT : TangentSpace I x →ₗ[ℝ] ℝ := (g x T₀).toLinearMap
  let W : Submodule ℝ (TangentSpace I x) := LinearMap.ker φT
  have hφT_surj : Function.Surjective φT := fun r ↦
    ⟨(-r) • T₀, by simp [φT, hT₀_norm]⟩
  have hrank_range : Module.finrank ℝ (LinearMap.range φT) = 1 := by
    rw [LinearMap.range_eq_top.mpr hφT_surj, finrank_top, Module.finrank_self]
  have hrank_W : Module.finrank ℝ W = n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φT
    rw [hrank_range, finrank_tangentSpace_of_isLorentzianMetric hg x] at hrn
    dsimp only [W]
    omega
  let BW : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ g x u.1 v.1
          map_add' := fun v₁ v₂ ↦ map_add (g x u.1) v₁.1 v₂.1
          map_smul' := fun r v ↦ map_smul (g x u.1) r v.1 }
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun r u ↦ by ext v; simp }
  have hBW_symm : ∀ u v : W, BW u v = BW v u := fun u v ↦ g.apply_comm x u.1 v.1
  have hBW_pos : ∀ u : W, u ≠ 0 → 0 < BW u u := fun u hu ↦
    hg.pos_of_ortho_timelike (by linarith [hT₀_norm]) u.2 (Subtype.coe_ne_coe.mpr hu)
  obtain ⟨eW, heW⟩ := exists_orthonormal_tuple_of_posDef BW hBW_symm hBW_pos n (by omega)
  let vec : Fin (1 + n) → TangentSpace I x :=
    fun K ↦ if h : K.1 = 0 then T₀ else (eW ⟨K.1 - 1, by omega⟩).1
  have hmetric : ∀ I₁ J₁ : Fin (1 + n),
      g x (vec I₁) (vec J₁) = minkowskiMetricMatrix n I₁ J₁ := by
    rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩
    · simp [vec, hT₀_norm, minkowskiMetricMatrix_def, minkowskiSign_zero]
    · have hmem : g x T₀ (eW ⟨j, by omega⟩).1 = 0 := (eW ⟨j, by omega⟩).2
      change g x T₀ (eW ⟨j, by omega⟩).1 = _
      rw [hmem]
      simp [minkowskiMetricMatrix_def]
    · have hmem : g x T₀ (eW ⟨i, by omega⟩).1 = 0 := (eW ⟨i, by omega⟩).2
      change g x (eW ⟨i, by omega⟩).1 T₀ = _
      rw [g.apply_comm, hmem]
      simp [minkowskiMetricMatrix_def]
    · have hval := heW ⟨i, by omega⟩ ⟨j, by omega⟩
      dsimp only [BW, LinearMap.coe_mk, AddHom.coe_mk] at hval
      change g x (eW ⟨i, by omega⟩).1 (eW ⟨j, by omega⟩).1 = _
      rw [hval, minkowskiMetricMatrix_def, Matrix.diagonal_apply]
      have hsign : minkowskiSign n ⟨i + 1, hi⟩ = 1 := rfl
      rw [hsign]
      by_cases hij : i = j
      · subst hij; simp
      · have h1 : (⟨i, by omega⟩ : Fin n) ≠ ⟨j, by omega⟩ := fun h ↦ hij (congrArg Fin.val h)
        have h2 : (⟨i + 1, hi⟩ : Fin (1 + n)) ≠ ⟨j + 1, hj⟩ := by
          intro h; apply hij; have := congrArg Fin.val h; dsimp at this; omega
        simp [h1, h2]
  have hli : LinearIndependent ℝ vec := by
    refine linearIndependent_iff'.mpr fun s c hc K hKs ↦ ?_
    have hpair : g x (∑ L ∈ s, c L • vec L) (vec K) = 0 := by
      rw [hc, map_zero, zero_apply]
    rw [map_sum] at hpair
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hmetric, minkowskiMetricMatrix_def, Matrix.diagonal_apply] at hpair
    rw [Finset.sum_eq_single K] at hpair
    · simp only [ite_true] at hpair
      rcases K with ⟨_ | k, hk⟩
      · have h0 : c ⟨0, hk⟩ * (-1 : ℝ) = 0 := hpair
        linarith
      · change c ⟨k + 1, hk⟩ * 1 = 0 at hpair
        linarith
    · intro L _ hLK; simp [hLK]
    · intro hnK; exact absurd hKs hnK
  let bas : Module.Basis (Fin (1 + n)) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank hli
      (by rw [Fintype.card_fin, finrank_tangentSpace_of_isLorentzianMetric hg x])
  have hbas_single : ∀ K : Fin (1 + n), bas.equivFun.symm (Pi.single K 1) = vec K := by
    intro K
    rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single K]
    · simp [bas]
    · intro L _ hLK
      rw [Pi.single_eq_of_ne hLK, zero_smul]
    · intro h; exact absurd (Finset.mem_univ K) h
  refine ⟨bas.equivFun.symm, fun I₁ J₁ ↦ ?_, ?_⟩
  · rw [hbas_single I₁, hbas_single J₁, hmetric]
  · rw [hbas_single 0]
    exact hT₀_fut

/-- Canonical choice of orthochronous Lorentzian orthonormal frame at `x ∈ M`. -/
@[expose] def canonicalOrthochronousFrame
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g) (x : M) :
    (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x :=
  Classical.choose (exists_orthochronousFrame hg τ_or x)

theorem isOrthochronousFrame_canonical
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g) (x : M) :
    IsOrthochronousFrame τ_or n x (canonicalOrthochronousFrame hg τ_or x) :=
  Classical.choose_spec (exists_orthochronousFrame hg τ_or x)

end OrthochronousFrames

/-! ### 3. Spatial Momentum Chart & Concrete Hyperbolic Measure `σ^m_x` (Lemma 10) -/

section HyperbolicMeasure

/-- Mass-shell temporal coordinate `v⁰(w) = √(m² + ∑_{i=1}^n (w_i)²)` for `w ∈ ℝ^n`. -/
@[expose] def massShellTimeCoord {n : ℕ} (m : ℝ) (w : Fin n → ℝ) : ℝ :=
  Real.sqrt (m ^ 2 + ∑ i : Fin n, (w i) ^ 2)

theorem massShellTimeCoord_def {n : ℕ} (m : ℝ) (w : Fin n → ℝ) :
    massShellTimeCoord m w = Real.sqrt (m ^ 2 + ∑ i : Fin n, (w i) ^ 2) :=
  rfl

theorem massShellTimeCoord_sq_arg_pos {n : ℕ} {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ) :
    0 < m ^ 2 + ∑ i : Fin n, (w i) ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i))

theorem massShellTimeCoord_pos {n : ℕ} {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ) :
    0 < massShellTimeCoord m w :=
  Real.sqrt_pos.mpr (massShellTimeCoord_sq_arg_pos hm w)

theorem le_massShellTimeCoord {n : ℕ} {m : ℝ} (hm : 0 ≤ m) (w : Fin n → ℝ) :
    m ≤ massShellTimeCoord m w := by
  have hnn : 0 ≤ ∑ i : Fin n, (w i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)
  conv_lhs => rw [← Real.sqrt_sq hm]
  rw [massShellTimeCoord]
  exact Real.sqrt_le_sqrt (by linarith)

@[simp]
theorem massShellTimeCoord_sq {n : ℕ} {m : ℝ} (w : Fin n → ℝ) :
    (massShellTimeCoord m w) ^ 2 = m ^ 2 + ∑ i : Fin n, (w i) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg m) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)))

theorem contDiff_massShellTimeCoord {n : ℕ} {m : ℝ} (hm : 0 < m) :
    ContDiff ℝ ∞ (massShellTimeCoord (n := n) m) := by
  let proj_i : Fin n → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hpoly : ContDiff ℝ ∞ (fun w : Fin n → ℝ ↦ m ^ 2 + ∑ i : Fin n, (w i) ^ 2) := by
    refine contDiff_const.add (ContDiff.sum fun i _ ↦ ?_)
    exact (proj_i i).contDiff.pow 2
  rw [contDiff_iff_contDiffAt]
  intro w
  exact (Real.contDiffAt_sqrt (massShellTimeCoord_sq_arg_pos hm w).ne').comp w hpoly.contDiffAt

theorem hasFDerivAt_massShellTimeCoord {n : ℕ} {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ) :
    HasFDerivAt (massShellTimeCoord m)
      (∑ i : Fin n, (w i / massShellTimeCoord m w) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)) w := by
  let proj_i : Fin n → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have h1 : HasFDerivAt (fun u : Fin n → ℝ ↦ ∑ i : Fin n, (u i) ^ 2)
      (∑ i : Fin n, (2 * w i) • proj_i i) w := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hp := ((proj_i i).hasFDerivAt (x := w)).mul ((proj_i i).hasFDerivAt (x := w))
    refine (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ sq (u i))).congr_fderiv ?_
    ext u
    simp only [add_apply, smul_apply, proj_i, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt (fun u : Fin n → ℝ ↦ m ^ 2 + ∑ i : Fin n, (u i) ^ 2)
      (0 + ∑ i : Fin n, (2 * w i) • proj_i i) w :=
    (hasFDerivAt_const (m ^ 2) w).add h1
  rw [zero_add] at hsum
  have hsqrt := (Real.hasDerivAt_sqrt (massShellTimeCoord_sq_arg_pos hm w).ne').comp_hasFDerivAt
    w hsum
  refine hsqrt.congr_fderiv ?_
  ext u
  simp only [smul_apply, sum_apply, proj_i,
    ContinuousLinearMap.proj_apply, smul_eq_mul, massShellTimeCoord]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv0 : Real.sqrt (m ^ 2 + ∑ j : Fin n, (w j) ^ 2) ≠ 0 :=
    (massShellTimeCoord_pos hm w).ne'
  field_simp [hv0]

section ManifoldFiber

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {τ_or : TimeOrientation g}

section PhaseSpaceDefs

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- Predicate characterizing the one-particle phase space
`𝒫 := {v ∈ TM | g(v, v) < 0, v is future directed}` (Section 3.1, line 553). -/
@[expose] def IsOneParticlePhaseSpace (τ_or : TimeOrientation g)
    (v : TotalSpace E (TangentSpace I (M := M))) : Prop :=
  g v.1 v.2 v.2 < 0 ∧ IsFutureTimelikeVector τ_or v.1 v.2

/-- The one-particle phase space `𝒫 ⊂ TM`. -/
@[expose] def OneParticlePhaseSpace (τ_or : TimeOrientation g) : Type _ :=
  Subtype (IsOneParticlePhaseSpace τ_or)

/-- Predicate characterizing the `m`-mass-shell bundle
`U^m M := {v ∈ TM | g(v, v) = -m², v is future directed}` (`m > 0`, line 561). -/
@[expose] def IsMassShellObserver (τ_or : TimeOrientation g) (m : ℝ)
    (v : TotalSpace E (TangentSpace I (M := M))) : Prop :=
  g v.1 v.2 v.2 = -(m ^ 2) ∧ IsFutureTimelikeVector τ_or v.1 v.2

/-- The mass-shell bundle `U^m M` over `M` for mass `m > 0`. -/
@[expose] def MassShellBundle (τ_or : TimeOrientation g) (m : ℝ) : Type _ :=
  Subtype (IsMassShellObserver τ_or m)

/-- The hyperbolic fiber `U^m_x M = {v ∈ T_x M | g_x(v, v) = -m², v future directed}` over
`x ∈ M`. -/
@[expose] def MassShellFiber (τ_or : TimeOrientation g) (m : ℝ) (x : M) : Set (TangentSpace I x) :=
  {v : TangentSpace I x | g x v v = -(m ^ 2) ∧ IsFutureTimelikeVector τ_or x v}

/-- Induced measurable space on the mass-shell fiber `U^m_x M ⊂ T_x M`. -/
scoped instance instMeasurableSpaceMassShellFiber
    (τ_or : TimeOrientation g) (m : ℝ) (x : M) [inst : MeasurableSpace E] :
    MeasurableSpace (MassShellFiber τ_or m x) :=
  @Subtype.instMeasurableSpace (TangentSpace I x) _ inst

end PhaseSpaceDefs

omit [FiniteDimensional ℝ E] in
theorem isMassShellObserver_def (τ_or : TimeOrientation g) (m : ℝ)
    (v : TotalSpace E (TangentSpace I (M := M))) :
    IsMassShellObserver τ_or m v ↔
      g v.1 v.2 v.2 = -(m ^ 2) ∧ IsFutureTimelikeVector τ_or v.1 v.2 :=
  Iff.rfl

open scoped Papers.arxiv_2403_12270

/-- Spatial momentum parameterization `w ↦ √(m² + ‖w‖²) b(e_0) + ∑_i w_i b(e_{1+i})` of the
mass-shell hyperboloid `U^m_x M` in an orthochronous frame `b` at `x`. -/
@[expose] def massShellCoordHomeomorph
    (hg : IsLorentzianMetric n g) {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b) {m : ℝ} (hm : 0 < m) :
    (Fin n → ℝ) ≃ₜ MassShellFiber τ_or m x where
  toFun w :=
    ⟨b (prependCoord (massShellTimeCoord m w) w), by
      have hnorm : g x (b (prependCoord (massShellTimeCoord m w) w))
          (b (prependCoord (massShellTimeCoord m w) w)) = -(m ^ 2) := by
        rw [g_orthochronousFrame_sum hb, sum_fin_one_add]
        simp only [minkowskiSign_zero, prependCoord_zero, minkowskiSign_natAdd, prependCoord_natAdd,
          one_mul, neg_one_mul, ← sq]
        linarith [massShellTimeCoord_sq (m := m) w]
      have htl : IsTimelikeVector g x (b (prependCoord (massShellTimeCoord m w) w)) := by
        rw [isTimelikeVector_iff, hnorm]
        exact neg_lt_zero.mpr (sq_pos_of_pos hm)
      have hpair : g x (b (Pi.single 0 1)) (b (prependCoord (massShellTimeCoord m w) w)) =
          -massShellTimeCoord m w := by
        have hs0 : b (Pi.single 0 1) = b (prependCoord 1 0) := by
          congr 1; ext ⟨_ | i, _⟩ <;> simp [prependCoord]
        rw [hs0, g_orthochronousFrame_sum hb, sum_fin_one_add]
        simp [minkowskiSign_zero]
      refine ⟨hnorm, ?_⟩
      rcases hg.isFutureCausalVector_or_neg τ_or htl.isCausalVector with hfut | hpast
      · rw [isFutureTimelikeVector_iff]
        exact ⟨hnorm ▸ neg_lt_zero.mpr (sq_pos_of_pos hm),
          ((isFutureCausalVector_iff _ _ _).mp hfut.1).2⟩
      · exfalso
        have hle := hg.apply_nonpos_of_isFutureCausalVector hb.2.isFutureCausalVector hpast.1
        rw [map_neg, hpair, neg_neg] at hle
        linarith [massShellTimeCoord_pos hm w]⟩
  invFun v := fun i : Fin n ↦ b.symm v.1 (Fin.natAdd 1 i)
  left_inv w := by
    ext i
    simp
  right_inv v := by
    apply Subtype.ext
    let c : Fin (1 + n) → ℝ := b.symm v.1
    have hnorm : g x (b c) (b c) = -(m ^ 2) := by simpa [c] using v.2.1
    rw [g_orthochronousFrame_sum hb, sum_fin_one_add] at hnorm
    simp only [minkowskiSign_zero, minkowskiSign_natAdd, one_mul, neg_one_mul, ← sq] at hnorm
    have hc0_sq : (c 0) ^ 2 = m ^ 2 + ∑ i : Fin n, (c (Fin.natAdd 1 i)) ^ 2 := by linarith
    have hpair_neg : g x (b (Pi.single 0 1)) v.1 < 0 :=
      hg.apply_neg_of_isFutureTimelikeVector hb.2 v.2.2.isFutureCausalVector
    have hpair_val : g x (b (Pi.single 0 1)) v.1 = -c 0 := by
      have hv_eq : v.1 = b c := (b.apply_symm_apply v.1).symm
      have hs0 : b (Pi.single 0 1) = b (prependCoord 1 0) := by
        congr 1; ext ⟨_ | i, _⟩ <;> simp [prependCoord]
      rw [hv_eq, hs0, g_orthochronousFrame_sum hb, sum_fin_one_add]
      simp [minkowskiSign_zero]
    have hc0_pos : 0 < c 0 := by linarith
    have hc0_eq : massShellTimeCoord m (fun i ↦ c (Fin.natAdd 1 i)) = c 0 := by
      rw [massShellTimeCoord, ← hc0_sq, Real.sqrt_sq hc0_pos.le]
    change b (prependCoord (massShellTimeCoord m (fun i ↦ c (Fin.natAdd 1 i)))
        (fun i ↦ c (Fin.natAdd 1 i))) = v.1
    rw [hc0_eq, prependCoord_eta c]
    exact b.apply_symm_apply v.1
  continuous_toFun := by
    have hbase : Continuous (fun w : Fin n → ℝ ↦ b (prependCoord (massShellTimeCoord m w) w)) := by
      refine b.toLinearMap.continuous_of_finiteDimensional.comp ?_
      rw [continuous_pi_iff]
      rintro ⟨_ | i, hi⟩
      · exact (contDiff_massShellTimeCoord hm).continuous
      · exact continuous_apply (⟨i, by omega⟩ : Fin n)
    exact hbase.subtype_mk _
  continuous_invFun := by
    rw [continuous_pi_iff]
    intro i
    exact (continuous_apply (Fin.natAdd 1 i)).comp
      (b.symm.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val)

@[simp]
theorem massShellCoordHomeomorph_apply_coe
    (hg : IsLorentzianMetric n g) {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b) {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ) :
    (massShellCoordHomeomorph hg hb hm w).1 =
      b (prependCoord (massShellTimeCoord m w) w) := by
  simp [massShellCoordHomeomorph]

@[simp]
theorem massShellCoordHomeomorph_symm_apply
    (hg : IsLorentzianMetric n g) {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b) {m : ℝ} (hm : 0 < m)
    (v : MassShellFiber τ_or m x) (i : Fin n) :
    (massShellCoordHomeomorph hg hb hm).symm v i = b.symm v.1 (Fin.natAdd 1 i) := by
  simp [massShellCoordHomeomorph]

/-- Measurable equivalence `MeasurableEquiv (Fin n → ℝ) (MassShellFiber τ_or m x)` induced by
`massShellCoordHomeomorph`. -/
@[expose] def massShellCoordMeasurableEquiv [MeasurableSpace E] [BorelSpace E]
    (hg : IsLorentzianMetric n g) {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b) {m : ℝ} (hm : 0 < m) :
    MeasurableEquiv (Fin n → ℝ) (MassShellFiber τ_or m x) where
  toEquiv := (massShellCoordHomeomorph hg hb hm).toEquiv
  measurable_toFun := by
    refine Measurable.subtype_mk ?_
    let b_E : (Fin (1 + n) → ℝ) →ₗ[ℝ] E := b.toLinearMap
    have hb_cont : Continuous b_E := b_E.continuous_of_finiteDimensional
    have hprep_cont : Continuous (fun w : Fin n → ℝ ↦ prependCoord (massShellTimeCoord m w) w) := by
      rw [continuous_pi_iff]
      rintro ⟨_ | i, hi⟩
      · exact (contDiff_massShellTimeCoord hm).continuous
      · exact continuous_apply (⟨i, by omega⟩ : Fin n)
    exact (hb_cont.comp hprep_cont).measurable
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro i
    let b_inv_E : E →ₗ[ℝ] (Fin (1 + n) → ℝ) := b.symm.toLinearMap
    have hlin_meas : Measurable (fun v_E : E ↦ b_inv_E v_E (Fin.natAdd 1 i)) :=
      ((continuous_apply (Fin.natAdd 1 i)).comp b_inv_E.continuous_of_finiteDimensional).measurable
    exact fun s hs ↦ ⟨_, hlin_meas hs, rfl⟩

/-- Hyperbolic fiber measure on `U^m_x M` constructed in an orthochronous frame `b` via Lemma 10
(`σ^m_x = (m / v⁰(w)) dw^1 ⋯ dw^n`, `main.tex:586`). -/
@[expose] def massShellHyperbolicMeasureOfFrame [MeasurableSpace E] [BorelSpace E]
    (hg : IsLorentzianMetric n g) {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b) {m : ℝ} (hm : 0 < m) :
    Measure (MassShellFiber τ_or m x) :=
  (volume.withDensity fun w : Fin n → ℝ ↦ ENNReal.ofReal (m / massShellTimeCoord m w)).map
    (massShellCoordMeasurableEquiv hg hb hm)

theorem massShellHyperbolicMeasureOfFrame_def [MeasurableSpace E] [BorelSpace E]
    (hg : IsLorentzianMetric n g) {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b) {m : ℝ} (hm : 0 < m) :
    massShellHyperbolicMeasureOfFrame hg hb hm =
      (volume.withDensity fun w : Fin n → ℝ ↦ ENNReal.ofReal (m / massShellTimeCoord m w)).map
        (massShellCoordMeasurableEquiv hg hb hm) :=
  rfl

private lemma measurable_massShellDensity {n : ℕ} {m : ℝ} (hm : 0 < m) :
    Measurable (fun w : Fin n → ℝ ↦ ENNReal.ofReal (m / massShellTimeCoord m w)) :=
  ENNReal.continuous_ofReal.measurable.comp
    (continuous_const.div (contDiff_massShellTimeCoord hm).continuous
      fun w ↦ (massShellTimeCoord_pos hm w).ne').measurable

/-- **Lemma 10 general coordinate-chart Jacobian identity (`main.tex:586`)**:
Let `b` be an orthochronous Lorentzian frame at `x`, let `e : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] T_x M` be
any linear frame at `x` with Gram matrix `G_{IJ} = g_x(e_I, e_J)`, and suppose `u ↦ u0(u)`
parameterizes a region of `U^m_x M` in `e`-coordinates via
`V(u) := e (prependCoord (u0 u) u) ∈ U^m_x M` with `g_x(e_0, V(u)) ≠ 0`. Writing
`φ(u) := fun i ↦ b.symm (V u) (Fin.natAdd 1 i)` for the transition to `b`-spatial coordinates, the
Jacobian determinant satisfies
`(m / v⁰(φ(u))) * |(fderiv ℝ φ u).det| = m * √|det G| / |g_x(e_0, V(u))|`. -/
theorem massShellHyperbolicMeasure_coord_jacobian
    (hg : IsLorentzianMetric n g) {x : M}
    {b e : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b)
    {m : ℝ} (hm : 0 < m)
    {u0 : (Fin n → ℝ) → ℝ} {u : Fin n → ℝ}
    (hu0_diff : DifferentiableAt ℝ u0 u)
    (hV_shell : ∀ u' : Fin n → ℝ,
      e (prependCoord (u0 u') u') ∈ MassShellFiber τ_or m x)
    (htrans : g x (e (Pi.single 0 1)) (e (prependCoord (u0 u) u)) ≠ 0) :
    let G : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ :=
      Matrix.of fun I₁ J₁ ↦ g x (e (Pi.single I₁ 1)) (e (Pi.single J₁ 1))
    let φ : (Fin n → ℝ) → (Fin n → ℝ) :=
      fun u' i ↦ b.symm (e (prependCoord (u0 u') u')) (Fin.natAdd 1 i)
    (m / massShellTimeCoord m (φ u)) * |(fderiv ℝ φ u).det| =
      m * Real.sqrt |G.det| / |g x (e (Pi.single 0 1)) (e (prependCoord (u0 u) u))| := by
  intro G φ
  let Q_lin : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] (Fin (1 + n) → ℝ) := e.trans b.symm
  let Q : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ := LinearMap.toMatrix' Q_lin.toLinearMap
  have hQ_apply : ∀ c : Fin (1 + n) → ℝ, b.symm (e c) = Q *ᵥ c := by
    intro c
    change Q_lin.toLinearMap c = Q *ᵥ c
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have hG_symm : ∀ I₁ J₁, G I₁ J₁ = G J₁ I₁ := fun I₁ J₁ ↦ g.apply_comm x _ _
  have hG_quad : ∀ c₁ c₂ : Fin (1 + n) → ℝ,
      g x (e c₁) (e c₂) = ∑ I₁ : Fin (1 + n), ∑ J₁ : Fin (1 + n), G I₁ J₁ * c₁ I₁ * c₂ J₁ := by
    intro c₁ c₂
    have hexp : ∀ c : Fin (1 + n) → ℝ, e c = ∑ K : Fin (1 + n), c K • e (Pi.single K 1) := by
      intro c
      have hc : c = ∑ K : Fin (1 + n), c K • Pi.single K 1 := by
        ext K; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hc]
      rw [map_sum]
      exact Finset.sum_congr rfl fun K _ ↦ map_smul e _ _
    rw [hexp c₂, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun J₁ _ ↦ ?_
    rw [g.apply_comm, hexp c₁, map_sum]
    refine Finset.sum_congr rfl fun I₁ _ ↦ ?_
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [g.apply_comm]
    dsimp only [G, Matrix.of_apply]
    ring
  have hG_eq : G = Qᵀ * minkowskiMetricMatrix n * Q := by
    ext I₁ J₁
    dsimp only [G, Matrix.of_apply]
    have heI : e (Pi.single I₁ 1) = b (Q *ᵥ Pi.single I₁ 1) := by
      rw [← hQ_apply]; exact (b.apply_symm_apply _).symm
    have heJ : e (Pi.single J₁ 1) = b (Q *ᵥ Pi.single J₁ 1) := by
      rw [← hQ_apply]; exact (b.apply_symm_apply _).symm
    rw [heI, heJ, g_orthochronousFrame_sum hb]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec_single, Pi.smul_apply,
      Matrix.col_apply, MulOpposite.op_one, one_smul, minkowskiMetricMatrix_def,
      Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Finset.sum_eq_single K]
    · simp only [ite_true]; ring
    · intro L _ hLK; simp [hLK]
    · intro h; exact absurd (Finset.mem_univ K) h
  have hG_det_abs : |G.det| = Q.det ^ 2 := by
    rw [hG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_minkowskiMetricMatrix]
    have hval : Q.det * -1 * Q.det = -(Q.det ^ 2) := by ring
    rw [hval, abs_neg, abs_of_nonneg (sq_nonneg Q.det)]
  have hsqrt_G : Real.sqrt |G.det| = |Q.det| := by
    rw [hG_det_abs, Real.sqrt_sq_eq_abs]
  let c_in : (Fin n → ℝ) → (Fin (1 + n) → ℝ) := fun u' ↦ prependCoord (u0 u') u'
  let c_out : (Fin n → ℝ) → (Fin (1 + n) → ℝ) := fun u' ↦ Q *ᵥ c_in u'
  have hc_out_eq : ∀ u' : Fin n → ℝ,
      c_out u' = prependCoord (massShellTimeCoord m (φ u')) (φ u') := by
    intro u'
    let v_pt : MassShellFiber τ_or m x := ⟨e (c_in u'), hV_shell u'⟩
    have hsymm : (massShellCoordHomeomorph hg hb hm).symm v_pt = φ u' := by
      ext i
      rw [massShellCoordHomeomorph_symm_apply]
    have happ := congrArg (fun z : MassShellFiber τ_or m x ↦ b.symm z.1)
      ((massShellCoordHomeomorph hg hb hm).apply_symm_apply v_pt)
    rw [hsymm, massShellCoordHomeomorph_apply_coe, b.symm_apply_apply] at happ
    exact (hQ_apply (c_in u')).symm.trans happ.symm
  have hc_in_diff : DifferentiableAt ℝ c_in u := by
    rw [differentiableAt_pi]
    rintro ⟨_ | i, hi⟩
    · exact hu0_diff
    · exact (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n ↦ ℝ) (⟨i, by omega⟩ : Fin n)).differentiableAt
  let Q_clm : (Fin (1 + n) → ℝ) →L[ℝ] (Fin (1 + n) → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' Q)
  have hc_out_diff : DifferentiableAt ℝ c_out u :=
    Q_clm.differentiableAt.comp u hc_in_diff
  have hφ_diff : DifferentiableAt ℝ φ u := by
    rw [differentiableAt_pi]
    intro i
    have hi : (fun u' ↦ φ u' i) = fun u' ↦ c_out u' (Fin.natAdd 1 i) := by
      ext u'; rw [hc_out_eq u', prependCoord_natAdd]
    rw [hi]
    exact differentiableAt_pi.mp hc_out_diff (Fin.natAdd 1 i)
  let Dφ : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (fderiv ℝ φ u).toLinearMap
  have hDφ_det : (fderiv ℝ φ u).det = Dφ.det := by
    change LinearMap.det (fderiv ℝ φ u).toLinearMap = Dφ.det
    rw [← LinearMap.det_toMatrix']
  let du0 : Fin n → ℝ := fun j ↦ fderiv ℝ u0 u (Pi.single j 1)
  let M_in : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ :=
    Matrix.reindex (finOneSumEquiv n) (finOneSumEquiv n)
      (Matrix.fromBlocks (Matrix.of fun _ _ ↦ u0 u) (Matrix.of fun _ j ↦ du0 j)
        (Matrix.of fun i _ ↦ u i) 1)
  let w_u : Fin n → ℝ := φ u
  let v0_w : ℝ := massShellTimeCoord m w_u
  let M_out : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ :=
    Matrix.reindex (finOneSumEquiv n) (finOneSumEquiv n)
      (Matrix.fromBlocks (Matrix.of fun _ _ ↦ v0_w)
        (Matrix.of fun _ j ↦ ∑ i : Fin n, (w_u i / v0_w) * Dφ i j)
        (Matrix.of fun i _ ↦ w_u i) Dφ)
  have hcin_deriv_val : ∀ (j : Fin n) (I₀ : Fin (1 + n)),
      fderiv ℝ (fun u' ↦ c_in u' I₀) u (Pi.single j 1) =
        M_in I₀ (finOneSumEquiv n (Sum.inr j)) := by
    intro j I₀
    obtain ⟨sI, rfl⟩ := (finOneSumEquiv n).surjective I₀
    rcases sI with l0 | i
    · rw [Subsingleton.elim l0 0]
      have h0 : (fun u' ↦ c_in u' (finOneSumEquiv n (Sum.inl 0))) = u0 := by
        ext u'; rw [finOneSumEquiv_inl_zero]; simp [c_in]
      rw [h0]
      dsimp only [M_in, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [(finOneSumEquiv n).symm_apply_apply, (finOneSumEquiv n).symm_apply_apply]
      rfl
    · have hi : (fun u' ↦ c_in u' (finOneSumEquiv n (Sum.inr i))) =
          ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) := by
        ext u'; rw [finOneSumEquiv_inr]; simp [c_in]
      rw [hi, ContinuousLinearMap.fderiv]
      dsimp only [M_in, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [(finOneSumEquiv n).symm_apply_apply, (finOneSumEquiv n).symm_apply_apply]
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have hM_rel : M_out = Q * M_in := by
    ext K L
    obtain ⟨sL, rfl⟩ := (finOneSumEquiv n).surjective L
    rcases sL with l0 | j
    · rw [Subsingleton.elim l0 0]
      have hcol_in : (fun I₀ ↦ M_in I₀ (finOneSumEquiv n (Sum.inl 0))) = c_in u := by
        ext I₀
        obtain ⟨sI, rfl⟩ := (finOneSumEquiv n).surjective I₀
        rcases sI with i0 | i
        · rw [Subsingleton.elim i0 0]
          dsimp only [M_in, Matrix.reindex_apply, Matrix.submatrix_apply]
          rw [(finOneSumEquiv n).symm_apply_apply, finOneSumEquiv_inl_zero]
          simp [c_in]
        · dsimp only [M_in, Matrix.reindex_apply, Matrix.submatrix_apply]
          rw [(finOneSumEquiv n).symm_apply_apply, (finOneSumEquiv n).symm_apply_apply,
            finOneSumEquiv_inr]
          simp [c_in]
      have hcol_out : M_out K (finOneSumEquiv n (Sum.inl 0)) = c_out u K := by
        rw [hc_out_eq u]
        obtain ⟨sK, rfl⟩ := (finOneSumEquiv n).surjective K
        rcases sK with k0 | k
        · rw [Subsingleton.elim k0 0]
          dsimp only [M_out, Matrix.reindex_apply, Matrix.submatrix_apply]
          rw [(finOneSumEquiv n).symm_apply_apply, finOneSumEquiv_inl_zero]
          simp [v0_w, w_u]
        · dsimp only [M_out, Matrix.reindex_apply, Matrix.submatrix_apply]
          rw [(finOneSumEquiv n).symm_apply_apply, (finOneSumEquiv n).symm_apply_apply,
            finOneSumEquiv_inr]
          simp [w_u]
      rw [hcol_out, Matrix.mul_apply]
      change (Q *ᵥ c_in u) K = _
      rw [← hcol_in]; rfl
    · have hcin_deriv : fderiv ℝ c_in u (Pi.single j 1) =
          fun I₀ ↦ M_in I₀ (finOneSumEquiv n (Sum.inr j)) := by
        ext I₀
        rw [fderiv_pi (fun K₀ ↦ differentiableAt_pi.mp hc_in_diff K₀),
          ContinuousLinearMap.pi_apply, hcin_deriv_val j I₀]
      have hcout_deriv1 : fderiv ℝ c_out u (Pi.single j 1) =
          Q *ᵥ fderiv ℝ c_in u (Pi.single j 1) := by
        have hclm := (Q_clm.hasFDerivAt.comp u hc_in_diff.hasFDerivAt).fderiv
        change fderiv ℝ (Q_clm ∘ c_in) u (Pi.single j 1) = _
        rw [hclm, ContinuousLinearMap.comp_apply]
        rfl
      have hcout_deriv2 : fderiv ℝ c_out u (Pi.single j 1) K =
          M_out K (finOneSumEquiv n (Sum.inr j)) := by
        rw [fderiv_pi (fun K₀ ↦ differentiableAt_pi.mp hc_out_diff K₀),
          ContinuousLinearMap.pi_apply]
        obtain ⟨sK, rfl⟩ := (finOneSumEquiv n).surjective K
        rcases sK with k0 | k
        · rw [Subsingleton.elim k0 0]
          have h0 : (fun u' ↦ c_out u' (finOneSumEquiv n (Sum.inl 0))) =
              massShellTimeCoord m ∘ φ := by
            ext u'; rw [hc_out_eq u', finOneSumEquiv_inl_zero]; simp
          rw [h0, ((hasFDerivAt_massShellTimeCoord hm w_u).comp u hφ_diff.hasFDerivAt).fderiv]
          dsimp only [M_out, Matrix.reindex_apply, Matrix.submatrix_apply]
          rw [(finOneSumEquiv n).symm_apply_apply, (finOneSumEquiv n).symm_apply_apply]
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, ContinuousLinearMap.comp_apply,
            sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, w_u, v0_w]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
        · have hk : (fun u' ↦ c_out u' (finOneSumEquiv n (Sum.inr k))) = fun u' ↦ φ u' k := by
            ext u'; rw [hc_out_eq u', finOneSumEquiv_inr]; simp
          rw [hk]
          have hφk : fderiv ℝ (fun u' ↦ φ u' k) u (Pi.single j 1) =
              fderiv ℝ φ u (Pi.single j 1) k := by
            rw [fderiv_pi (fun i ↦ differentiableAt_pi.mp hφ_diff i),
              ContinuousLinearMap.pi_apply]
          rw [hφk]
          dsimp only [M_out, Matrix.reindex_apply, Matrix.submatrix_apply]
          rw [(finOneSumEquiv n).symm_apply_apply, (finOneSumEquiv n).symm_apply_apply]
          rfl
      rw [← hcout_deriv2, hcout_deriv1, hcin_deriv, Matrix.mul_apply]
      rfl
  have hv0_pos : 0 < v0_w := massShellTimeCoord_pos hm w_u
  have hM_out_det : v0_w * M_out.det = m ^ 2 * Dφ.det := by
    have hrow := det_bordered_matrix_row_elim v0_w
      (fun j ↦ ∑ i : Fin n, (w_u i / v0_w) * Dφ i j) w_u Dφ
      v0_w (fun i ↦ -w_u i) (fun j ↦ by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hv0_ne : v0_w ≠ 0 := hv0_pos.ne'
        field_simp [hv0_ne]
        ring)
    have hdiag : v0_w * v0_w + ∑ i : Fin n, -w_u i * w_u i = m ^ 2 := by
      have hsq : v0_w * v0_w = m ^ 2 + ∑ i : Fin n, (w_u i) ^ 2 := by
        rw [← sq, massShellTimeCoord_sq]
      have hsum_neg : (∑ i : Fin n, -w_u i * w_u i) = -∑ i : Fin n, (w_u i) ^ 2 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    rw [hdiag] at hrow
    exact hrow
  let V_u : TangentSpace I x := e (c_in u)
  let d0_in : ℝ := g x (e (Pi.single 0 1)) V_u
  let d_in : Fin n → ℝ := fun i ↦ g x (e (Pi.single (Fin.natAdd 1 i) 1)) V_u
  have hd_val : ∀ I₁ : Fin (1 + n),
      g x (e (Pi.single I₁ 1)) V_u = ∑ J₁ : Fin (1 + n), G I₁ J₁ * c_in u J₁ := by
    intro I₁
    rw [hG_quad, Finset.sum_eq_single I₁]
    · simp only [Pi.single_eq_same]
      exact Finset.sum_congr rfl fun J₁ _ ↦ by ring
    · intro K _ hKI
      simp [Pi.single_eq_of_ne hKI]
    · intro h; exact absurd (Finset.mem_univ I₁) h
  have hM_in_det : d0_in * M_in.det = -(m ^ 2) := by
    have hshell_quad : ∀ u' : Fin n → ℝ,
        (∑ I₁ : Fin (1 + n), ∑ J₁ : Fin (1 + n), G I₁ J₁ * c_in u' I₁ * c_in u' J₁) =
          -(m ^ 2) := by
      intro u'
      rw [← hG_quad]
      exact (hV_shell u').1
    have hortho_in : ∀ j : Fin n,
        d0_in * du0 j + ∑ i : Fin n, d_in i * (1 : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
      intro j
      let dc : Fin (1 + n) → ℝ := fun I₀ ↦ fderiv ℝ (fun u' ↦ c_in u' I₀) u (Pi.single j 1)
      have hq_hd : HasFDerivAt
          (fun u' : Fin n → ℝ ↦
            ∑ I₁ : Fin (1 + n), ∑ J₁ : Fin (1 + n), G I₁ J₁ * c_in u' I₁ * c_in u' J₁)
          (∑ I₁ : Fin (1 + n), ∑ J₁ : Fin (1 + n),
            G I₁ J₁ • ((c_in u J₁) • fderiv ℝ (fun u' ↦ c_in u' I₁) u +
              (c_in u I₁) • fderiv ℝ (fun u' ↦ c_in u' J₁) u)) u := by
        have hinner : ∀ I₁ : Fin (1 + n), HasFDerivAt
            (fun u' : Fin n → ℝ ↦ ∑ J₁ : Fin (1 + n), G I₁ J₁ * c_in u' I₁ * c_in u' J₁)
            (∑ J₁ : Fin (1 + n),
              G I₁ J₁ • ((c_in u J₁) • fderiv ℝ (fun u' ↦ c_in u' I₁) u +
                (c_in u I₁) • fderiv ℝ (fun u' ↦ c_in u' J₁) u)) u := by
          intro I₁
          refine HasFDerivAt.fun_sum fun J₁ _ ↦ ?_
          have hdI := (differentiableAt_pi.mp hc_in_diff I₁).hasFDerivAt
          have hdJ := (differentiableAt_pi.mp hc_in_diff J₁).hasFDerivAt
          have hmul : HasFDerivAt
              (fun u' : Fin n → ℝ ↦ G I₁ J₁ * (c_in u' I₁ * c_in u' J₁))
              (G I₁ J₁ • ((c_in u I₁) • fderiv ℝ (fun u' ↦ c_in u' J₁) u +
                (c_in u J₁) • fderiv ℝ (fun u' ↦ c_in u' I₁) u)) u :=
            (hdI.mul hdJ).const_mul (G I₁ J₁)
          refine (hmul.congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun u' ↦ by ring)).congr_fderiv ?_
          ext w_dir
          simp only [smul_apply, add_apply, smul_eq_mul]
          ring
        exact HasFDerivAt.fun_sum fun I₁ _ ↦ hinner I₁
      have hzero : fderiv ℝ
          (fun u' ↦ ∑ I₁ : Fin (1 + n), ∑ J₁ : Fin (1 + n), G I₁ J₁ * c_in u' I₁ * c_in u' J₁)
          u (Pi.single j 1) = 0 := by
        rw [funext hshell_quad]
        simp
      rw [hq_hd.fderiv] at hzero
      simp only [sum_apply, smul_apply, add_apply, smul_eq_mul] at hzero
      have hdouble :
          (∑ I₁ : Fin (1 + n), ∑ J₁ : Fin (1 + n),
            G I₁ J₁ * (c_in u J₁ * dc I₁ + c_in u I₁ * dc J₁)) =
          2 * ∑ I₁ : Fin (1 + n), (∑ J₁ : Fin (1 + n), G I₁ J₁ * c_in u J₁) * dc I₁ := by
        have hsplit :
            (∑ I₁ : Fin (1 + n), ∑ J₁ : Fin (1 + n),
              G I₁ J₁ * (c_in u J₁ * dc I₁ + c_in u I₁ * dc J₁)) =
            (∑ I₁ : Fin (1 + n), ∑ J₁ : Fin (1 + n), G I₁ J₁ * c_in u J₁ * dc I₁) +
              (∑ I₁ : Fin (1 + n), ∑ J₁ : Fin (1 + n), G I₁ J₁ * c_in u I₁ * dc J₁) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc]
        have hswap :
            (∑ I₁ : Fin (1 + n), ∑ J₁ : Fin (1 + n), G I₁ J₁ * c_in u I₁ * dc J₁) =
            ∑ I₁ : Fin (1 + n), ∑ J₁ : Fin (1 + n), G I₁ J₁ * c_in u J₁ * dc I₁ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun J₁ _ ↦ Finset.sum_congr rfl fun I₁ _ ↦ ?_
          rw [hG_symm I₁ J₁]
        rw [hsplit, hswap, ← two_mul]
        congr 1
        refine Finset.sum_congr rfl fun I₁ _ ↦ ?_
        rw [Finset.sum_mul]
      have hzero_dc : (∑ I₁ : Fin (1 + n), ∑ J₁ : Fin (1 + n),
          G I₁ J₁ * (c_in u J₁ * dc I₁ + c_in u I₁ * dc J₁)) = 0 := hzero
      rw [hdouble] at hzero_dc
      have hsum_dc :
          (∑ I₁ : Fin (1 + n), (∑ J₁ : Fin (1 + n), G I₁ J₁ * c_in u J₁) * dc I₁) = 0 :=
        by linarith
      simp_rw [← hd_val] at hsum_dc
      rw [sum_fin_one_add] at hsum_dc
      have hdc0 : dc 0 = du0 j := by
        dsimp only [dc]
        have hfn : (fun u' ↦ c_in u' 0) = u0 := by
          ext u'; simp [c_in]
        rw [hfn]
      have hdci : ∀ i : Fin n, dc (Fin.natAdd 1 i) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
        intro i
        dsimp only [dc]
        have hi : Fin.natAdd 1 i = finOneSumEquiv n (Sum.inr i) :=
          (finOneSumEquiv_inr n i).symm
        rw [hi, hcin_deriv_val j (finOneSumEquiv n (Sum.inr i))]
        dsimp only [M_in, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [(finOneSumEquiv n).symm_apply_apply, (finOneSumEquiv n).symm_apply_apply]
        rfl
      simp_rw [hdc0, hdci] at hsum_dc
      exact hsum_dc
    have hrow := det_bordered_matrix_row_elim (u0 u) du0 u 1 d0_in d_in hortho_in
    have hdiag_in : d0_in * u0 u + ∑ i : Fin n, d_in i * u i = -(m ^ 2) := by
      have hval := hshell_quad u
      rw [sum_fin_one_add] at hval
      have h0_eq : (∑ J₁ : Fin (1 + n), G 0 J₁ * c_in u 0 * c_in u J₁) = d0_in * u0 u := by
        dsimp only [d0_in]
        rw [hd_val 0, Finset.sum_mul]
        refine Finset.sum_congr rfl fun J₁ _ ↦ ?_
        simp only [c_in, prependCoord_zero]
        ring
      have hi_eq : ∀ i : Fin n,
          (∑ J₁ : Fin (1 + n), G (Fin.natAdd 1 i) J₁ * c_in u (Fin.natAdd 1 i) * c_in u J₁) =
            d_in i * u i := by
        intro i
        dsimp only [d_in]
        rw [hd_val (Fin.natAdd 1 i), Finset.sum_mul]
        refine Finset.sum_congr rfl fun J₁ _ ↦ ?_
        simp only [c_in, prependCoord_natAdd]
        ring
      rw [h0_eq] at hval
      have hsum_i :
          (∑ i : Fin n, ∑ J₁ : Fin (1 + n),
            G (Fin.natAdd 1 i) J₁ * c_in u (Fin.natAdd 1 i) * c_in u J₁) =
          ∑ i : Fin n, d_in i * u i :=
        Finset.sum_congr rfl fun i _ ↦ hi_eq i
      rw [hsum_i] at hval
      exact hval
    rw [hdiag_in, Matrix.det_one, mul_one] at hrow
    exact hrow
  have hdet_eq : v0_w * (d0_in * (Q.det * M_in.det)) = d0_in * (m ^ 2 * Dφ.det) := by
    have h1 : Q.det * M_in.det = M_out.det := by rw [hM_rel, Matrix.det_mul]
    calc v0_w * (d0_in * (Q.det * M_in.det))
        = d0_in * (v0_w * M_out.det) := by rw [h1]; ring
      _ = d0_in * (m ^ 2 * Dφ.det) := by rw [hM_out_det]
  have hdet_eq2 : v0_w * (Q.det * -(m ^ 2)) = d0_in * (m ^ 2 * Dφ.det) := by
    calc v0_w * (Q.det * -(m ^ 2))
        = v0_w * (Q.det * (d0_in * M_in.det)) := by rw [hM_in_det]
      _ = v0_w * (d0_in * (Q.det * M_in.det)) := by ring
      _ = d0_in * (m ^ 2 * Dφ.det) := hdet_eq
  have hm_ne : m ≠ 0 := hm.ne'
  have hv0_ne : v0_w ≠ 0 := hv0_pos.ne'
  have hd0_ne : d0_in ≠ 0 := htrans
  have hscalar : (m / v0_w) * Dφ.det = -(m * Q.det / d0_in) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm_ne)
    apply mul_left_cancel₀ hv0_ne
    apply mul_left_cancel₀ hd0_ne
    have hcalc1 : d0_in * (v0_w * (m ^ 2 * (m / v0_w * Dφ.det))) =
        m * (d0_in * (m ^ 2 * Dφ.det)) := by
      field_simp [hv0_ne]
    have hcalc2 : d0_in * (v0_w * (m ^ 2 * -(m * Q.det / d0_in))) =
        m * (v0_w * (Q.det * -(m ^ 2))) := by
      field_simp [hd0_ne]
    rw [hcalc1, hcalc2, hdet_eq2]
  have habs := congrArg abs hscalar
  rw [abs_mul, abs_of_pos (div_pos hm hv0_pos), abs_neg, abs_div, abs_mul, abs_of_pos hm,
    ← hsqrt_G, ← hDφ_det] at habs
  exact habs

/-- **Frame-independence of the hyperbolic mass-shell measure `σ^m_x`**:
any two orthochronous Lorentzian orthonormal frames `b, b'` at `x` induce the exact same Borel
measure on `MassShellFiber τ_or m x`. -/
theorem massShellHyperbolicMeasureOfFrame_eq [MeasurableSpace E] [BorelSpace E]
    (hg : IsLorentzianMetric n g) {x : M}
    {b b' : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b)
    (hb' : IsOrthochronousFrame τ_or n x b')
    {m : ℝ} (hm : 0 < m) :
    massShellHyperbolicMeasureOfFrame hg hb hm =
      massShellHyperbolicMeasureOfFrame hg hb' hm := by
  let e_b := massShellCoordMeasurableEquiv hg hb hm
  let e_b' := massShellCoordMeasurableEquiv hg hb' hm
  let hφ_equiv : MeasurableEquiv (Fin n → ℝ) (Fin n → ℝ) := e_b'.trans e_b.symm
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := ⇑hφ_equiv
  have hφ_inj : InjOn φ Set.univ := hφ_equiv.injective.injOn
  have hφ_surj : φ '' Set.univ = Set.univ := Set.image_univ_of_surjective hφ_equiv.surjective
  have hφ_eq : φ = fun u' i ↦
      b.symm (b' (prependCoord (massShellTimeCoord m u') u')) (Fin.natAdd 1 i) := by
    ext u' i
    simp [φ, hφ_equiv, e_b, e_b', massShellCoordMeasurableEquiv, massShellCoordHomeomorph]
  let L_lin : (Fin (1 + n) → ℝ) →L[ℝ] (Fin (1 + n) → ℝ) :=
    LinearMap.toContinuousLinearMap (b.symm.toLinearMap.comp b'.toLinearMap)
  have hφ_diff : ∀ u : Fin n → ℝ, DifferentiableAt ℝ φ u := by
    intro u
    rw [hφ_eq, differentiableAt_pi]
    intro i
    have h1 : DifferentiableAt ℝ
        (fun u' : Fin n → ℝ ↦ prependCoord (massShellTimeCoord m u') u') u := by
      rw [differentiableAt_pi]
      rintro ⟨_ | k, hk⟩
      · exact (contDiff_massShellTimeCoord hm).contDiffAt.differentiableAt (by simp)
      · exact (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n ↦ ℝ) (⟨k, by omega⟩ : Fin n)).differentiableAt
    let proj_1i : (Fin (1 + n) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + n) ↦ ℝ) (Fin.natAdd 1 i)
    exact (proj_1i.comp L_lin).differentiableAt.comp u h1
  have hjac : ∀ u : Fin n → ℝ,
      (m / massShellTimeCoord m (φ u)) * |(fderiv ℝ φ u).det| = m / massShellTimeCoord m u := by
    intro u
    have hshell : ∀ u' : Fin n → ℝ,
        b' (prependCoord (massShellTimeCoord m u') u') ∈ MassShellFiber τ_or m x :=
      fun u' ↦ (massShellCoordHomeomorph hg hb' hm u').2
    have hpair : g x (b' (Pi.single 0 1)) (b' (prependCoord (massShellTimeCoord m u) u)) =
        -massShellTimeCoord m u := by
      have hs0 : b' (Pi.single 0 1) = b' (prependCoord 1 0) := by
        congr 1; ext ⟨_ | k, _⟩ <;> simp [prependCoord]
      rw [hs0, g_orthochronousFrame_sum hb', sum_fin_one_add]
      simp [minkowskiSign_zero]
    have htrans : g x (b' (Pi.single 0 1)) (b' (prependCoord (massShellTimeCoord m u) u)) ≠ 0 := by
      rw [hpair]; exact neg_ne_zero.mpr (massShellTimeCoord_pos hm u).ne'
    have hj := massShellHyperbolicMeasure_coord_jacobian hg hb hm
      ((contDiff_massShellTimeCoord hm).contDiffAt.differentiableAt (by simp)) hshell htrans
    dsimp only at hj
    have hG_eq : (Matrix.of fun I₁ J₁ ↦ g x (b' (Pi.single I₁ 1)) (b' (Pi.single J₁ 1))) =
        minkowskiMetricMatrix n := by
      ext I₁ J₁; exact hb'.1 I₁ J₁
    rw [hG_eq, det_minkowskiMetricMatrix, abs_neg, abs_one, Real.sqrt_one, mul_one,
      hpair, abs_neg, abs_of_pos (massShellTimeCoord_pos hm u), ← hφ_eq] at hj
    exact hj
  apply Measure.ext
  intro s hs
  have hmeas_eb : Measurable e_b := e_b.measurable
  have hmeas_eb' : Measurable e_b' := e_b'.measurable
  have hmeas_dens := measurable_massShellDensity (n := n) hm
  rw [massShellHyperbolicMeasureOfFrame, massShellHyperbolicMeasureOfFrame,
    Measure.map_apply hmeas_eb hs, Measure.map_apply hmeas_eb' hs,
    withDensity_apply _ (hmeas_eb hs), withDensity_apply _ (hmeas_eb' hs),
    ← lintegral_indicator (hmeas_eb hs), ← lintegral_indicator (hmeas_eb' hs)]
  let g_ind : (Fin n → ℝ) → ℝ≥0∞ :=
    (e_b ⁻¹' s).indicator fun w ↦ ENNReal.ofReal (m / massShellTimeCoord m w)
  change ∫⁻ w, g_ind w ∂volume = _
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Fin n → ℝ)))
    MeasurableSet.univ (fun u _ ↦ (hφ_diff u).hasFDerivAt.hasFDerivWithinAt) hφ_inj g_ind
  simp only [hφ_surj, Measure.restrict_univ] at hcov
  rw [hcov]
  refine lintegral_congr fun u ↦ ?_
  have hmem_iff : φ u ∈ e_b ⁻¹' s ↔ u ∈ e_b' ⁻¹' s := by
    simp [φ, hφ_equiv, e_b.apply_symm_apply]
  by_cases hu : u ∈ e_b' ⁻¹' s
  · have hφu : φ u ∈ e_b ⁻¹' s := hmem_iff.mpr hu
    simp only [g_ind, Set.indicator_of_mem hφu, Set.indicator_of_mem hu]
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm |(fderiv ℝ φ u).det|, hjac u]
  · have hφu : φ u ∉ e_b ⁻¹' s := fun h ↦ hu (hmem_iff.mp h)
    simp [g_ind, Set.indicator_of_notMem hφu, Set.indicator_of_notMem hu]

/-- **Intrinsic hyperbolic mass-shell fiber measure `σ^m_x` on `U^m_x M`** (Lemma 10,
`main.tex:586`), independent of the choice of orthochronous Lorentzian frame at `x`. -/
@[expose] def massShellHyperbolicMeasure [MeasurableSpace E] [BorelSpace E]
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g)
    {m : ℝ} (hm : 0 < m) (x : M) : Measure (MassShellFiber τ_or m x) :=
  massShellHyperbolicMeasureOfFrame hg (isOrthochronousFrame_canonical hg τ_or x) hm

theorem massShellHyperbolicMeasure_eq_of_frame [MeasurableSpace E] [BorelSpace E]
    (hg : IsLorentzianMetric n g) {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b) {m : ℝ} (hm : 0 < m) :
    massShellHyperbolicMeasure hg τ_or hm x =
      massShellHyperbolicMeasureOfFrame hg hb hm :=
  massShellHyperbolicMeasureOfFrame_eq hg (isOrthochronousFrame_canonical hg τ_or x) hb hm

/-- Bochner integral over `(U^m_x M, σ^m_x)` in any orthochronous Lorentzian frame `b` at `x`:
`∫_{U^m_x M} φ(v) dσ^m_x(v) = ∫_{ℝ^n} (m / √(m² + ‖w‖²)) • φ(v(w)) dw`. -/
theorem integral_massShellHyperbolicMeasure_eq [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hg : IsLorentzianMetric n g) {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b) {m : ℝ} (hm : 0 < m)
    (φ : MassShellFiber τ_or m x → F) :
    ∫ v : MassShellFiber τ_or m x, φ v ∂(massShellHyperbolicMeasure hg τ_or hm x) =
      ∫ w : Fin n → ℝ,
        (m / massShellTimeCoord m w) • φ (massShellCoordHomeomorph hg hb hm w) := by
  rw [massShellHyperbolicMeasure_eq_of_frame hg hb hm, massShellHyperbolicMeasureOfFrame]
  have hme : MeasurableEmbedding (massShellCoordMeasurableEquiv hg hb hm) :=
    (massShellCoordMeasurableEquiv hg hb hm).measurableEmbedding
  have hmeas_dens := measurable_massShellDensity (n := n) hm
  rw [hme.integral_map, integral_withDensity_eq_integral_toReal_smul hmeas_dens
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg hm.le (massShellTimeCoord_pos hm w).le)]
  rfl

theorem integrable_massShellHyperbolicMeasure_iff [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hg : IsLorentzianMetric n g) {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b) {m : ℝ} (hm : 0 < m)
    (φ : MassShellFiber τ_or m x → F) :
    Integrable φ (massShellHyperbolicMeasure hg τ_or hm x) ↔
      Integrable (fun w : Fin n → ℝ ↦
        (m / massShellTimeCoord m w) • φ (massShellCoordHomeomorph hg hb hm w)) volume := by
  rw [massShellHyperbolicMeasure_eq_of_frame hg hb hm, massShellHyperbolicMeasureOfFrame]
  have hme : MeasurableEmbedding (massShellCoordMeasurableEquiv hg hb hm) :=
    (massShellCoordMeasurableEquiv hg hb hm).measurableEmbedding
  have hmeas_dens := measurable_massShellDensity (n := n) hm
  rw [hme.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul₀' hmeas_dens.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg hm.le (massShellTimeCoord_pos hm w).le)]
  rfl

end ManifoldFiber

end HyperbolicMeasure

end Papers.arxiv_2403_12270
