module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyes Aberaouze, Mohamed Boucetta,
   "Left-invariant Codazzi tensors and harmonic curvature on Lie groups endowed with a left
   invariant Lorentzian metric", arXiv:2402.16381, https://arxiv.org/abs/2402.16381. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Subalgebra
public import Papers.arxiv_2402_16381.LorentzianAlgebra
public import Papers.arxiv_2402_16381.NormalFormsDefs
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Euclidean Bilinear Forms, Metric Lie Equivalences, and Orthogonal Products

Euclidean bilinear forms and orthonormal bases, Einstein metric Lie algebras and unimodularity
for positive Einstein constant, isometric Lie algebra equivalences and curvature invariance,
orthogonal products of metric Lie algebras, and Lie subalgebra metric restrictions.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16381

/-! ### 1. Euclidean Bilinear Forms, Orthonormal Bases, and Skew-Adjoint Operators -/

section EuclideanBilin
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A bilinear form `g` on a real vector space `V` is **Euclidean** if it is symmetric and
strictly positive on nonzero vectors. -/
def IsEuclideanBilin (g : LinearMap.BilinForm ℝ V) : Prop :=
  g.IsSymm ∧ ∀ u : V, u ≠ 0 → 0 < g u u
theorem isEuclideanBilin_def (g : LinearMap.BilinForm ℝ V) :
    IsEuclideanBilin g ↔ g.IsSymm ∧ ∀ u : V, u ≠ 0 → 0 < g u u := by rfl
@[simp, grind =] theorem isEuclideanBilin_iff (g : LinearMap.BilinForm ℝ V) :
    IsEuclideanBilin g ↔ g.IsSymm ∧ ∀ u : V, u ≠ 0 → 0 < g u u := by rfl

private theorem exists_orthonormal_basis_of_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      ∀ i j, inner ℝ (b i) (b j) = if i = j then 1 else 0 :=
  ⟨(stdOrthonormalBasis ℝ E).toBasis, fun i j ↦ by
    simpa using orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ E).orthonormal i j⟩

namespace IsEuclideanBilin
variable {g : LinearMap.BilinForm ℝ V}
theorem symm (hg : IsEuclideanBilin g) : g.IsSymm := hg.1
theorem pos (hg : IsEuclideanBilin g) {u : V} (hu : u ≠ 0) : 0 < g u u := hg.2 u hu
theorem nonneg (hg : IsEuclideanBilin g) (u : V) : 0 ≤ g u u := by
  by_cases hu : u = 0 <;> [simp [hu]; exact (hg.pos hu).le]
theorem eq_zero_iff (hg : IsEuclideanBilin g) {u : V} : g u u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by_contra fun hu ↦ (hg.pos hu).ne' h, fun h ↦ by simp [h]⟩
theorem nondegenerate (hg : IsEuclideanBilin g) : g.Nondegenerate :=
  ⟨fun u hu ↦ hg.eq_zero_iff.mp (hu u), fun u hu ↦ hg.eq_zero_iff.mp (hu u)⟩
theorem congr (hg : IsEuclideanBilin g) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) : IsEuclideanBilin (g.congr e) :=
  ⟨⟨fun u v ↦ by simp only [LinearMap.BilinForm.congr_apply, hg.symm.eq]⟩,
    fun u hu ↦ hg.pos (e.symm.map_ne_zero_iff.mpr hu)⟩
theorem sigNeg_eq_zero [FiniteDimensional ℝ V] (hg : IsEuclideanBilin g) :
    sigNeg g.toQuadraticMap = 0 :=
  (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero g.toQuadraticMap).mp hg.nonneg
@[instance_reducible]
private def toInnerProductCore (hg : IsEuclideanBilin g) : InnerProductSpace.Core ℝ V where
  inner u v := g u v
  conj_inner_symm u v := by simpa using hg.symm.eq v u
  re_inner_nonneg u := hg.nonneg u
  definite u hu := hg.eq_zero_iff.mp hu
  add_left u v w := by simp
  smul_left u v r := by simp
theorem exists_orthonormal_basis [FiniteDimensional ℝ V] (hg : IsEuclideanBilin g) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ i j, g (b i) (b j) = if i = j then 1 else 0 :=
  let c := hg.toInnerProductCore
  @exists_orthonormal_basis_of_inner V c.toNormedAddCommGroup (InnerProductSpace.ofCore c.toCore) _
end IsEuclideanBilin

theorem isEuclideanBilin_iff_of_isometry {W : Type*} [AddCommGroup W] [Module ℝ W]
    {g : LinearMap.BilinForm ℝ V} {g' : LinearMap.BilinForm ℝ W}
    (e : V ≃ₗ[ℝ] W) (he : ∀ u v : V, g' (e u) (e v) = g u v) :
    IsEuclideanBilin g' ↔ IsEuclideanBilin g := by
  refine ⟨fun h ↦ ⟨⟨fun u v ↦ by rw [← he u v, ← he v u, h.symm.eq]⟩,
    fun u hu ↦ by rw [← he u u]; exact h.pos (e.map_ne_zero_iff.mpr hu)⟩, fun h ↦ ?_⟩
  rw [show g' = g.congr e by ext u v; simp [← he (e.symm u) (e.symm v)]]; exact h.congr e

section EuclideanOperators
variable [FiniteDimensional ℝ V] {g : LinearMap.BilinForm ℝ V}
private theorem trace_eq_sum_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hg : IsEuclideanBilin g) (b : Module.Basis ι ℝ V)
    (hb : ∀ i j, g (b i) (b j) = if i = j then 1 else 0) (T : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V T = ∑ i, g (T (b i)) (b i) := by
  rw [← LinearMap.BilinForm.metricTrace_compLeft g hg.nondegenerate T,
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal g hg.nondegenerate _ b
      (fun _ ↦ 1) (fun _ ↦ one_pow 2) hb]; simp
theorem trace_comp_self_nonneg_of_isGSelfAdjoint (hg : IsEuclideanBilin g) {S : V →ₗ[ℝ] V}
    (hS : IsGSelfAdjoint g S) : 0 ≤ LinearMap.trace ℝ V (S.comp S) := by
  obtain ⟨b, hb⟩ := hg.exists_orthonormal_basis
  rw [trace_eq_sum_orthonormal hg b hb (S.comp S)]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [LinearMap.comp_apply, hS (S (b i)) (b i)]; exact hg.nonneg (S (b i))
theorem trace_comp_self_eq_zero_iff_of_isGSelfAdjoint (hg : IsEuclideanBilin g) {S : V →ₗ[ℝ] V}
    (hS : IsGSelfAdjoint g S) : LinearMap.trace ℝ V (S.comp S) = 0 ↔ S = 0 := by
  refine ⟨fun htr ↦ ?_, fun h0 ↦ by simp [h0]⟩
  obtain ⟨b, hb⟩ := hg.exists_orthonormal_basis
  rw [trace_eq_sum_orthonormal hg b hb (S.comp S)] at htr
  simp_rw [LinearMap.comp_apply, hS (S _) _] at htr
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hg.nonneg (S (b i))).mp htr
  exact b.ext fun i ↦ by simpa using hg.eq_zero_iff.mp (hzero i (Finset.mem_univ i))
theorem trace_comp_self_nonpos_of_isGSkewAdjoint (hg : IsEuclideanBilin g) {A : V →ₗ[ℝ] V}
    (hA : IsGSkewAdjoint g A) : LinearMap.trace ℝ V (A.comp A) ≤ 0 :=
  let c := hg.toInnerProductCore
  @trace_comp_self_nonpos_of_skewAdjoint V c.toNormedAddCommGroup
    (InnerProductSpace.ofCore c.toCore) _ A hA
theorem eq_zero_of_isGSkewAdjoint_of_trace_comp_self_eq_zero (hg : IsEuclideanBilin g)
    {A : V →ₗ[ℝ] V} (hA : IsGSkewAdjoint g A) (htr : LinearMap.trace ℝ V (A.comp A) = 0) :
    A = 0 :=
  let c := hg.toInnerProductCore
  @eq_zero_of_skewAdjoint_of_trace_comp_self_eq_zero V c.toNormedAddCommGroup
    (InnerProductSpace.ofCore c.toCore) _ A hA htr
theorem trace_comp_self_eq_zero_iff_of_isGSkewAdjoint (hg : IsEuclideanBilin g) {A : V →ₗ[ℝ] V}
    (hA : IsGSkewAdjoint g A) : LinearMap.trace ℝ V (A.comp A) = 0 ↔ A = 0 :=
  ⟨eq_zero_of_isGSkewAdjoint_of_trace_comp_self_eq_zero hg hA, fun h0 ↦ by simp [h0]⟩
theorem eq_zero_of_isGSkewAdjoint_comm_eq_smul (hg : IsEuclideanBilin g) (A K : V →ₗ[ℝ] V)
    (hA : IsGSkewAdjoint g A) {c : ℝ} (hc : c ≠ 0) (hcomm : A.comp K - K.comp A = c • A) :
    A = 0 :=
  let core := hg.toInnerProductCore
  @eq_zero_of_skewAdjoint_comm_eq_smul V core.toNormedAddCommGroup
    (InnerProductSpace.ofCore core.toCore) _ A K hA c hc hcomm
theorem eq_zero_of_isGSkewAdjoint_sl2_relations (hg : IsEuclideanBilin g) (A B C : V →ₗ[ℝ] V)
    (hA : IsGSkewAdjoint g A) (hB : IsGSkewAdjoint g B) (hC : IsGSkewAdjoint g C)
    {p q : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0) (hAB : A.comp B - B.comp A = C)
    (hCA : C.comp A - A.comp C = p • A + q • B)
    (hCB : C.comp B - B.comp C = q • A - p • B) : A = 0 ∧ B = 0 ∧ C = 0 :=
  let core := hg.toInnerProductCore
  @eq_zero_of_skewAdjoint_sl2_relations V core.toNormedAddCommGroup
    (InnerProductSpace.ofCore core.toCore) _ A B C hA hB hC p q hpq hAB hCA hCB
end EuclideanOperators
end EuclideanBilin

/-! ### 2. Einstein Metric Lie Algebras and Unimodularity -/

section EinsteinLieAlgebra
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- A nondegenerate metric Lie algebra `(L, g)` is **Einstein** with constant `α` if
`ricciOp g hnd = α • id`. -/
def IsEinsteinLieAlgebra (g : LinearMap.BilinForm ℝ L) (hnd : g.Nondegenerate) (α : ℝ) : Prop :=
  ricciOp g hnd = α • LinearMap.id
theorem isEinsteinLieAlgebra_def (g : LinearMap.BilinForm ℝ L) (hnd : g.Nondegenerate) (α : ℝ) :
    IsEinsteinLieAlgebra g hnd α ↔ ricciOp g hnd = α • LinearMap.id := by rfl
@[simp, grind =] theorem isEinsteinLieAlgebra_iff (g : LinearMap.BilinForm ℝ L)
    (hnd : g.Nondegenerate) (α : ℝ) :
    IsEinsteinLieAlgebra g hnd α ↔ ricciOp g hnd = α • LinearMap.id := by rfl
theorem isEinsteinLieAlgebra_iff_ricciBilin (g : LinearMap.BilinForm ℝ L)
    (hnd : g.Nondegenerate) (α : ℝ) :
    IsEinsteinLieAlgebra g hnd α ↔ ∀ u v : L, ricciBilin g hnd u v = α * g u v := by
  rw [isEinsteinLieAlgebra_iff]; refine ⟨fun h u v ↦ ?_, fun h ↦ ?_⟩
  · rw [← apply_ricciOp g hnd u v, h, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
  · ext u; refine sub_eq_zero.mp (hnd.1 _ fun v ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, apply_ricciOp, h u v, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, sub_self]
theorem isEinsteinLieAlgebra_iff_ricciBilin_self {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (α : ℝ) :
    IsEinsteinLieAlgebra g hnd α ↔ ∀ u : L, ricciBilin g hnd u u = α * g u u := by
  rw [isEinsteinLieAlgebra_iff_ricciBilin]; refine ⟨fun h u ↦ h u u, fun h u v ↦ ?_⟩
  have huv := h (u + v); have hu := h u; have hv := h v
  simp only [map_add, LinearMap.add_apply, ricciBilin_comm hg hnd v u, hg.eq v u] at huv; linarith
theorem IsEinsteinLieAlgebra.isRicciParallel {g : LinearMap.BilinForm ℝ L} {hnd : g.Nondegenerate}
    {α : ℝ} (hE : IsEinsteinLieAlgebra g hnd α) : IsRicciParallel g hnd := by
  rw [isRicciParallel_iff, hE]; intro u v; simp
theorem IsEinsteinLieAlgebra.hasHarmonicCurvature {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    {hnd : g.Nondegenerate} {α : ℝ} (hE : IsEinsteinLieAlgebra g hnd α) :
    HasHarmonicCurvature g hnd :=
  hE.isRicciParallel.hasHarmonicCurvature hg hnd

/-- Every Euclidean Einstein Lie algebra with strictly positive Einstein constant `α > 0` has
vanishing mean curvature vector. -/
theorem meanCurvVec_eq_zero_of_isEuclideanBilin_of_isEinstein_pos {g : LinearMap.BilinForm ℝ L}
    {hnd : g.Nondegenerate} {α : ℝ} (hg : IsEuclideanBilin g)
    (hE : IsEinsteinLieAlgebra g hnd α) (hα : 0 < α) : meanCurvVec g hnd = 0 := by
  let H₀ := meanCurvVec g hnd
  have hadJ : adJ g hnd H₀ = 0 := by
    ext v; refine sub_eq_zero.mp (hnd.1 _ fun w ↦ ?_)
    rw [LinearMap.zero_apply, sub_zero, apply_adJ, hg.symm.eq H₀ ⁅v, w⁆,
      apply_lie_meanCurvVec hg.symm hnd v w]
  let M : L →ₗ[ℝ] L := (LieAlgebra.ad ℝ L H₀ : L →ₗ[ℝ] L)
  let Mstar : L →ₗ[ℝ] L := gAdjoint g hnd M
  let S : L →ₗ[ℝ] L := (1 / 2 : ℝ) • (M + Mstar)
  have hS : IsGSelfAdjoint g S := fun u v ↦ by
    simp only [S, Mstar, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, smul_eq_mul,
      apply_gAdjoint, apply_apply_gAdjoint hg.symm hnd]; ring
  have hric := ricciBilin_eq_trace_formula hg.symm hnd H₀ H₀
  rw [(isEinsteinLieAlgebra_iff_ricciBilin g hnd α).mp hE H₀ H₀, hadJ] at hric
  simp only [H₀, lie_self, map_zero, LinearMap.zero_apply, LinearMap.zero_comp,
    add_zero, mul_zero, sub_zero] at hric
  have hSS : S.comp S = (1 / 4 : ℝ) •
      (M.comp M + M.comp Mstar + Mstar.comp M + Mstar.comp Mstar) := by
    ext x; simp only [S, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      map_smul, map_add]; module
  have htr1 : LinearMap.trace ℝ L (M.comp Mstar) = LinearMap.trace ℝ L (Mstar.comp M) := by
    rw [show M.comp Mstar = M * Mstar from rfl, LinearMap.trace_mul_comm]; rfl
  have htr2 : LinearMap.trace ℝ L (Mstar.comp Mstar) = LinearMap.trace ℝ L (M.comp M) := by
    rw [show Mstar.comp Mstar = gAdjoint g hnd (M.comp M) from (gAdjoint_comp g hnd M M).symm,
      trace_gAdjoint hg.symm hnd]
  have htrS : LinearMap.trace ℝ L (S.comp S) =
      (1 / 2 : ℝ) * (LinearMap.trace ℝ L (M.comp M) + LinearMap.trace ℝ L (Mstar.comp M)) := by
    rw [hSS, map_smul, map_add, map_add, map_add, smul_eq_mul, htr1, htr2]; ring
  have hS_nonneg := trace_comp_self_nonneg_of_isGSelfAdjoint hg hS
  have hprod_nonneg : 0 ≤ α * g H₀ H₀ := mul_nonneg hα.le (hg.nonneg H₀)
  exact hg.eq_zero_iff.mp ((mul_eq_zero.mp (show α * g H₀ H₀ = 0 by linarith)).resolve_left hα.ne')

/-- Every Euclidean Einstein Lie algebra with strictly positive Einstein constant `α > 0` is
unimodular (`tr(ad u) = 0` for all `u`). -/
theorem trace_ad_eq_zero_of_isEuclideanBilin_of_isEinstein_pos {g : LinearMap.BilinForm ℝ L}
    {hnd : g.Nondegenerate} {α : ℝ} (hg : IsEuclideanBilin g)
    (hE : IsEinsteinLieAlgebra g hnd α) (hα : 0 < α) (u : L) :
    LinearMap.trace ℝ L (LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L) = 0 := by
  rw [← apply_meanCurvVec g hnd u,
    meanCurvVec_eq_zero_of_isEuclideanBilin_of_isEinstein_pos hg hE hα,
    map_zero, LinearMap.zero_apply]
end EinsteinLieAlgebra

/-! ### 3. Metric Lie Algebra Equivalences -/

section MetricLieEquiv
variable {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]

/-- A Lie algebra equivalence `φ : L₁ ≃ₗ⁅ℝ⁆ L₂` is a **metric Lie equivalence** from `(L₁, g₁)`
to `(L₂, g₂)` if it preserves the bilinear form: `g₂ (φ u) (φ v) = g₁ u v`. -/
def IsMetricLieEquiv (g₁ : LinearMap.BilinForm ℝ L₁) (g₂ : LinearMap.BilinForm ℝ L₂)
    (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) : Prop := ∀ u v : L₁, g₂ (φ u) (φ v) = g₁ u v
theorem isMetricLieEquiv_def (g₁ : LinearMap.BilinForm ℝ L₁) (g₂ : LinearMap.BilinForm ℝ L₂)
    (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) : IsMetricLieEquiv g₁ g₂ φ ↔ ∀ u v : L₁, g₂ (φ u) (φ v) = g₁ u v := by rfl
@[simp, grind =] theorem isMetricLieEquiv_iff (g₁ : LinearMap.BilinForm ℝ L₁)
    (g₂ : LinearMap.BilinForm ℝ L₂) (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) :
    IsMetricLieEquiv g₁ g₂ φ ↔ ∀ u v : L₁, g₂ (φ u) (φ v) = g₁ u v := by rfl

namespace IsMetricLieEquiv
theorem apply {g₁ : LinearMap.BilinForm ℝ L₁} {g₂ : LinearMap.BilinForm ℝ L₂}
    {φ : L₁ ≃ₗ⁅ℝ⁆ L₂} (hφ : IsMetricLieEquiv g₁ g₂ φ) (u v : L₁) :
    g₂ (φ u) (φ v) = g₁ u v := hφ u v
theorem refl (g : LinearMap.BilinForm ℝ L₁) :
    IsMetricLieEquiv g g (LieEquiv.refl : L₁ ≃ₗ⁅ℝ⁆ L₁) := fun _ _ ↦ rfl
theorem symm {g₁ : LinearMap.BilinForm ℝ L₁} {g₂ : LinearMap.BilinForm ℝ L₂}
    {φ : L₁ ≃ₗ⁅ℝ⁆ L₂} (hφ : IsMetricLieEquiv g₁ g₂ φ) : IsMetricLieEquiv g₂ g₁ φ.symm :=
  fun u v ↦ by simpa using (hφ (φ.symm u) (φ.symm v)).symm
theorem trans {L₃ : Type*} [LieRing L₃] [LieAlgebra ℝ L₃]
    {g₁ : LinearMap.BilinForm ℝ L₁} {g₂ : LinearMap.BilinForm ℝ L₂}
    {g₃ : LinearMap.BilinForm ℝ L₃} {φ : L₁ ≃ₗ⁅ℝ⁆ L₂} {ψ : L₂ ≃ₗ⁅ℝ⁆ L₃}
    (hφ : IsMetricLieEquiv g₁ g₂ φ) (hψ : IsMetricLieEquiv g₂ g₃ ψ) :
    IsMetricLieEquiv g₁ g₃ (φ.trans ψ) :=
  fun u v ↦ (hψ (φ u) (φ v)).trans (hφ u v)

section InvarianceNoFinDim
variable {g₁ : LinearMap.BilinForm ℝ L₁} {g₂ : LinearMap.BilinForm ℝ L₂} {φ : L₁ ≃ₗ⁅ℝ⁆ L₂}
private theorem isSymm_imp (hφ : IsMetricLieEquiv g₁ g₂ φ) (hg₁ : g₁.IsSymm) : g₂.IsSymm :=
  ⟨fun u v ↦ by rw [← φ.apply_symm_apply u, ← φ.apply_symm_apply v, hφ.apply, hφ.apply, hg₁.eq]⟩
theorem isSymm_iff (hφ : IsMetricLieEquiv g₁ g₂ φ) : g₁.IsSymm ↔ g₂.IsSymm :=
  ⟨hφ.isSymm_imp, hφ.symm.isSymm_imp⟩
private theorem nondegenerate_imp (hφ : IsMetricLieEquiv g₁ g₂ φ) (hnd₁ : g₁.Nondegenerate) :
    g₂.Nondegenerate :=
  ⟨fun u hu ↦ by
    rw [← φ.apply_symm_apply u]; exact (map_eq_zero_iff φ φ.injective).mpr
      (hnd₁.1 (φ.symm u) fun y ↦ by rw [← hφ.apply, φ.apply_symm_apply]; exact hu (φ y)),
   fun u hu ↦ by
    rw [← φ.apply_symm_apply u]; exact (map_eq_zero_iff φ φ.injective).mpr
      (hnd₁.2 (φ.symm u) fun y ↦ by rw [← hφ.apply, φ.apply_symm_apply]; exact hu (φ y))⟩
theorem nondegenerate_iff (hφ : IsMetricLieEquiv g₁ g₂ φ) :
    g₁.Nondegenerate ↔ g₂.Nondegenerate :=
  ⟨hφ.nondegenerate_imp, hφ.symm.nondegenerate_imp⟩
theorem isLorentzianBilin_iff (hφ : IsMetricLieEquiv g₁ g₂ φ) :
    IsLorentzianBilin g₁ ↔ IsLorentzianBilin g₂ :=
  (isLorentzianBilin_iff_of_isometry φ.toLinearEquiv hφ).symm
theorem isEuclideanBilin_iff (hφ : IsMetricLieEquiv g₁ g₂ φ) :
    IsEuclideanBilin g₁ ↔ IsEuclideanBilin g₂ :=
  (isEuclideanBilin_iff_of_isometry φ.toLinearEquiv hφ).symm
private theorem conj_apply_eq (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) (A : L₁ →ₗ[ℝ] L₁) (x : L₁) :
    (φ.toLinearEquiv.conj A) (φ x) = φ (A x) := by
  change φ (A (φ.symm (φ x))) = φ (A x); rw [φ.symm_apply_apply]
end InvarianceNoFinDim

section CurvatureInvariance
variable [FiniteDimensional ℝ L₁] [FiniteDimensional ℝ L₂]
  {g₁ : LinearMap.BilinForm ℝ L₁} {g₂ : LinearMap.BilinForm ℝ L₂} {φ : L₁ ≃ₗ⁅ℝ⁆ L₂}
theorem map_leviCivita (hφ : IsMetricLieEquiv g₁ g₂ φ)
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate) (u v : L₁) :
    φ (leviCivita g₁ hnd₁ u v) = leviCivita g₂ hnd₂ (φ u) (φ v) := by
  refine (eq_leviCivita_iff g₂ hnd₂ (φ u) (φ v) (φ (leviCivita g₁ hnd₁ u v))).mpr fun z ↦ ?_
  rw [← φ.apply_symm_apply z]; simp only [← φ.map_lie, hφ.apply]
  exact two_mul_apply_leviCivita g₁ hnd₁ u v (φ.symm z)
theorem map_curvOp (hφ : IsMetricLieEquiv g₁ g₂ φ)
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate) (u v w : L₁) :
    φ (curvOp g₁ hnd₁ u v w) = curvOp g₂ hnd₂ (φ u) (φ v) (φ w) := by
  simp only [curvOp_apply, map_sub, φ.map_lie, hφ.map_leviCivita hnd₁ hnd₂]
theorem ricciBilin_eq (hφ : IsMetricLieEquiv g₁ g₂ φ)
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate) (u v : L₁) :
    ricciBilin g₂ hnd₂ (φ u) (φ v) = ricciBilin g₁ hnd₁ u v := by
  rw [ricciBilin_def, ricciBilin_def, show (curvOp g₂ hnd₂ (φ u)).flip (φ v) =
      φ.toLinearEquiv.conj ((curvOp g₁ hnd₁ u).flip v) from LinearMap.ext fun z ↦ by
    rw [← φ.apply_symm_apply z]
    change curvOp g₂ hnd₂ (φ u) (φ (φ.symm z)) (φ v) =
      φ (curvOp g₁ hnd₁ u (φ.symm (φ (φ.symm z))) v)
    rw [φ.symm_apply_apply, hφ.map_curvOp hnd₁ hnd₂], LinearMap.trace_conj']
theorem map_ricciOp (hφ : IsMetricLieEquiv g₁ g₂ φ)
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate) (u : L₁) :
    φ (ricciOp g₁ hnd₁ u) = ricciOp g₂ hnd₂ (φ u) := by
  refine sub_eq_zero.mp (hnd₂.1 _ fun z ↦ ?_)
  rw [← φ.apply_symm_apply z, map_sub, LinearMap.sub_apply, hφ.apply, apply_ricciOp,
    apply_ricciOp, hφ.ricciBilin_eq hnd₁ hnd₂, sub_self]
private theorem isCodazziOp_imp (hφ : IsMetricLieEquiv g₁ g₂ φ)
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate) {A : L₁ →ₗ[ℝ] L₁}
    (hA : IsCodazziOp g₁ hnd₁ A) : IsCodazziOp g₂ hnd₂ (φ.toLinearEquiv.conj A) :=
  ⟨fun u' v' ↦ by
    rw [← φ.apply_symm_apply u', ← φ.apply_symm_apply v', conj_apply_eq, conj_apply_eq,
      hφ.apply, hφ.apply, hA.1],
   fun u' v' w' ↦ by
    rw [← φ.apply_symm_apply u', ← φ.apply_symm_apply v', ← φ.apply_symm_apply w']
    simp only [conj_apply_eq, ← hφ.map_leviCivita hnd₁ hnd₂, hφ.apply]; exact hA.2 _ _ _⟩
theorem isCodazziOp_iff (hφ : IsMetricLieEquiv g₁ g₂ φ)
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate) (A : L₁ →ₗ[ℝ] L₁) :
    IsCodazziOp g₁ hnd₁ A ↔ IsCodazziOp g₂ hnd₂ (φ.toLinearEquiv.conj A) :=
  ⟨hφ.isCodazziOp_imp hnd₁ hnd₂, fun h ↦ by
    have h' := hφ.symm.isCodazziOp_imp hnd₂ hnd₁ h
    rwa [show φ.symm.toLinearEquiv.conj (φ.toLinearEquiv.conj A) = A from LinearMap.ext fun x ↦ by
      change φ.symm (φ (A (φ.symm (φ x)))) = A x
      rw [φ.symm_apply_apply, φ.symm_apply_apply]] at h'⟩
theorem hasHarmonicCurvature_iff (hφ : IsMetricLieEquiv g₁ g₂ φ)
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate) :
    HasHarmonicCurvature g₁ hnd₁ ↔ HasHarmonicCurvature g₂ hnd₂ := by
  rw [Papers.arxiv_2402_16381.hasHarmonicCurvature_iff,
    Papers.arxiv_2402_16381.hasHarmonicCurvature_iff, hφ.isCodazziOp_iff hnd₁ hnd₂,
    show φ.toLinearEquiv.conj (ricciOp g₁ hnd₁) = ricciOp g₂ hnd₂ from LinearMap.ext fun z ↦ by
      rw [← φ.apply_symm_apply z, conj_apply_eq, hφ.map_ricciOp hnd₁ hnd₂]]
private theorem isRicciParallel_imp (hφ : IsMetricLieEquiv g₁ g₂ φ)
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate) (hp : IsRicciParallel g₁ hnd₁) :
    IsRicciParallel g₂ hnd₂ := fun u' v' ↦ by
  rw [← φ.apply_symm_apply u', ← φ.apply_symm_apply v', ← hφ.map_ricciOp hnd₁ hnd₂,
    ← hφ.map_leviCivita hnd₁ hnd₂, ← hφ.map_leviCivita hnd₁ hnd₂, ← hφ.map_ricciOp hnd₁ hnd₂, hp]
theorem isRicciParallel_iff (hφ : IsMetricLieEquiv g₁ g₂ φ)
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate) :
    IsRicciParallel g₁ hnd₁ ↔ IsRicciParallel g₂ hnd₂ :=
  ⟨hφ.isRicciParallel_imp hnd₁ hnd₂, hφ.symm.isRicciParallel_imp hnd₂ hnd₁⟩
private theorem isEinsteinLieAlgebra_imp (hφ : IsMetricLieEquiv g₁ g₂ φ)
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate) {α : ℝ}
    (hE : IsEinsteinLieAlgebra g₁ hnd₁ α) : IsEinsteinLieAlgebra g₂ hnd₂ α := by
  rw [Papers.arxiv_2402_16381.isEinsteinLieAlgebra_iff] at hE ⊢
  refine LinearMap.ext fun z ↦ ?_
  rw [← φ.apply_symm_apply z, ← hφ.map_ricciOp hnd₁ hnd₂, hE, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, LinearMap.smul_apply, LinearMap.id_apply]
theorem isEinsteinLieAlgebra_iff (hφ : IsMetricLieEquiv g₁ g₂ φ)
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate) (α : ℝ) :
    IsEinsteinLieAlgebra g₁ hnd₁ α ↔ IsEinsteinLieAlgebra g₂ hnd₂ α :=
  ⟨hφ.isEinsteinLieAlgebra_imp hnd₁ hnd₂, hφ.symm.isEinsteinLieAlgebra_imp hnd₂ hnd₁⟩

/-- Transports a `{n-2, z\bar{z}}` normal-form basis of `ricciOp g₁ hnd₁` along `φ`, preserving
the diagonal eigenvalue sequence `α` (up to index cast) and `(a, b)`. -/
theorem map_zzNormalForm_ricciOp (hφ : IsMetricLieEquiv g₁ g₂ φ)
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate)
    (u : Fin (Module.finrank ℝ L₁ - 2) → L₁) (e eb : L₁)
    (α : Fin (Module.finrank ℝ L₁ - 2) → ℝ) (a b : ℝ)
    (hli : LinearIndependent ℝ (Sum.elim u ![e, eb]))
    (hsp : Submodule.span ℝ (Set.range (Sum.elim u ![e, eb])) = ⊤)
    (huu : ∀ i j, g₁ (u i) (u j) = if i = j then 1 else 0)
    (hue : ∀ i, g₁ (u i) e = 0 ∧ g₁ (u i) eb = 0)
    (hee : g₁ e e = 0) (heb : g₁ eb eb = 0) (heeb : g₁ e eb = 1)
    (hfu : ∀ i, ricciOp g₁ hnd₁ (u i) = α i • u i)
    (hfe : ricciOp g₁ hnd₁ e = a • e - b • eb) (hfeb : ricciOp g₁ hnd₁ eb = b • e + a • eb) :
    ∃ (u' : Fin (Module.finrank ℝ L₂ - 2) → L₂) (e' eb' : L₂),
      LinearIndependent ℝ (Sum.elim u' ![e', eb']) ∧
      Submodule.span ℝ (Set.range (Sum.elim u' ![e', eb'])) = ⊤ ∧
      (∀ i j, g₂ (u' i) (u' j) = if i = j then 1 else 0) ∧
      (∀ i, g₂ (u' i) e' = 0 ∧ g₂ (u' i) eb' = 0) ∧
      g₂ e' e' = 0 ∧ g₂ eb' eb' = 0 ∧ g₂ e' eb' = 1 ∧
      (∀ i, ricciOp g₂ hnd₂ (u' i) =
        α (i.cast (congrArg (· - 2) φ.toLinearEquiv.finrank_eq.symm)) • u' i) ∧
      ricciOp g₂ hnd₂ e' = a • e' - b • eb' ∧ ricciOp g₂ hnd₂ eb' = b • e' + a • eb' := by
  let hdim : Module.finrank ℝ L₂ - 2 = Module.finrank ℝ L₁ - 2 :=
    congrArg (· - 2) φ.toLinearEquiv.finrank_eq.symm
  let B₁ : Module.Basis (Fin (Module.finrank ℝ L₁ - 2) ⊕ Fin 2) ℝ L₁ := Module.Basis.mk hli hsp.ge
  let B₂ : Module.Basis (Fin (Module.finrank ℝ L₂ - 2) ⊕ Fin 2) ℝ L₂ :=
    (B₁.map φ.toLinearEquiv).reindex (Equiv.sumCongr (finCongr hdim.symm) (Equiv.refl (Fin 2)))
  let u' : Fin (Module.finrank ℝ L₂ - 2) → L₂ := fun i ↦ φ (u (i.cast hdim))
  have hB₂ : (B₂ : _ → L₂) = Sum.elim u' ![φ e, φ eb] := by
    ext x; rcases x with i | j; · simp [B₂, B₁, u', finCongr_symm]
    fin_cases j <;> simp [B₂, B₁]
  refine ⟨u', φ e, φ eb, hB₂ ▸ B₂.linearIndependent, hB₂ ▸ B₂.span_eq,
    fun i j ↦ ?_, fun i ↦ ?_, by rw [hφ.apply, hee], by rw [hφ.apply, heb],
    by rw [hφ.apply, heeb], fun i ↦ by simp only [u', ← hφ.map_ricciOp hnd₁ hnd₂, hfu, map_smul],
    by rw [← hφ.map_ricciOp hnd₁ hnd₂, hfe, map_sub, map_smul, map_smul],
    by rw [← hφ.map_ricciOp hnd₁ hnd₂, hfeb, map_add, map_smul, map_smul]⟩
  · change g₂ (φ (u (i.cast hdim))) (φ (u (j.cast hdim))) = if i = j then 1 else 0
    rw [hφ.apply, huu]; simp [Fin.ext_iff]
  · change g₂ (φ (u (i.cast hdim))) (φ e) = 0 ∧ g₂ (φ (u (i.cast hdim))) (φ eb) = 0
    rw [hφ.apply, hφ.apply]; exact hue (i.cast hdim)

private theorem isZZNormalForm_ricciOp_imp (hφ : IsMetricLieEquiv g₁ g₂ φ)
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate)
    (hz : IsZZNormalForm g₁ (ricciOp g₁ hnd₁)) : IsZZNormalForm g₂ (ricciOp g₂ hnd₂) := by
  rcases hz with ⟨hn, u, e, eb, α, a, b, hb, hli, hsp, huu, hue, hee, heb, heeb, hfu, hfe, hfeb⟩
  obtain ⟨u', e', eb', hli', hsp', huu', hue', hee', heb', heeb', hfu', hfe', hfeb'⟩ :=
    hφ.map_zzNormalForm_ricciOp hnd₁ hnd₂ u e eb α a b hli hsp huu hue hee heb heeb hfu hfe hfeb
  exact ⟨φ.toLinearEquiv.finrank_eq ▸ hn, u', e', eb',
    fun i ↦ α (i.cast (congrArg (· - 2) φ.toLinearEquiv.finrank_eq.symm)),
    a, b, hb, hli', hsp', huu', hue', hee', heb', heeb', hfu', hfe', hfeb'⟩
theorem isZZNormalForm_ricciOp_iff (hφ : IsMetricLieEquiv g₁ g₂ φ)
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate) :
    IsZZNormalForm g₁ (ricciOp g₁ hnd₁) ↔ IsZZNormalForm g₂ (ricciOp g₂ hnd₂) :=
  ⟨hφ.isZZNormalForm_ricciOp_imp hnd₁ hnd₂, hφ.symm.isZZNormalForm_ricciOp_imp hnd₂ hnd₁⟩
end CurvatureInvariance
end IsMetricLieEquiv
end MetricLieEquiv

/-! ### 4. Orthogonal Product of Metric Lie Algebras and Subalgebra Restriction -/

section ProductAndSubalgebra
section BilinProd
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]

/-- Orthogonal direct-sum bilinear form `(x, y) ↦ g₁ x.1 y.1 + g₂ x.2 y.2` on `V₁ × V₂`. -/
def prodBilin (g₁ : LinearMap.BilinForm ℝ V₁) (g₂ : LinearMap.BilinForm ℝ V₂) :
    LinearMap.BilinForm ℝ (V₁ × V₂) :=
  g₁.compl₁₂ (LinearMap.fst ℝ V₁ V₂) (LinearMap.fst ℝ V₁ V₂) +
    g₂.compl₁₂ (LinearMap.snd ℝ V₁ V₂) (LinearMap.snd ℝ V₁ V₂)
theorem prodBilin_def (g₁ : LinearMap.BilinForm ℝ V₁) (g₂ : LinearMap.BilinForm ℝ V₂) :
    prodBilin g₁ g₂ = g₁.compl₁₂ (LinearMap.fst ℝ V₁ V₂) (LinearMap.fst ℝ V₁ V₂) +
      g₂.compl₁₂ (LinearMap.snd ℝ V₁ V₂) (LinearMap.snd ℝ V₁ V₂) := by rfl
@[simp, grind =] theorem prodBilin_apply (g₁ : LinearMap.BilinForm ℝ V₁)
    (g₂ : LinearMap.BilinForm ℝ V₂) (x y : V₁ × V₂) :
    prodBilin g₁ g₂ x y = g₁ x.1 y.1 + g₂ x.2 y.2 := by rfl
theorem prodBilin_isSymm {g₁ : LinearMap.BilinForm ℝ V₁} {g₂ : LinearMap.BilinForm ℝ V₂}
    (hg₁ : g₁.IsSymm) (hg₂ : g₂.IsSymm) : (prodBilin g₁ g₂).IsSymm :=
  ⟨fun x y ↦ by simp only [prodBilin_apply, hg₁.eq, hg₂.eq]⟩
theorem prodBilin_nondegenerate {g₁ : LinearMap.BilinForm ℝ V₁} {g₂ : LinearMap.BilinForm ℝ V₂}
    (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate) : (prodBilin g₁ g₂).Nondegenerate :=
  ⟨fun x hx ↦ Prod.ext (hnd₁.1 x.1 fun y₁ ↦ by simpa using hx (y₁, 0))
      (hnd₂.1 x.2 fun y₂ ↦ by simpa using hx (0, y₂)),
   fun x hx ↦ Prod.ext (hnd₁.2 x.1 fun y₁ ↦ by simpa using hx (y₁, 0))
      (hnd₂.2 x.2 fun y₂ ↦ by simpa using hx (0, y₂))⟩
theorem isEuclideanBilin_prodBilin {g₁ : LinearMap.BilinForm ℝ V₁} {g₂ : LinearMap.BilinForm ℝ V₂}
    (hg₁ : IsEuclideanBilin g₁) (hg₂ : IsEuclideanBilin g₂) :
    IsEuclideanBilin (prodBilin g₁ g₂) :=
  ⟨prodBilin_isSymm hg₁.symm hg₂.symm, fun x hx ↦ by
    rw [prodBilin_apply]; by_cases hx₁ : x.1 = 0
    · linarith [hg₁.nonneg x.1, hg₂.pos (show x.2 ≠ 0 from fun h ↦ hx (Prod.ext hx₁ h))]
    · linarith [hg₁.pos hx₁, hg₂.nonneg x.2]⟩
theorem isLorentzianBilin_prodBilin [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
    {g₁ : LinearMap.BilinForm ℝ V₁} {g₂ : LinearMap.BilinForm ℝ V₂}
    (hg₁ : IsLorentzianBilin g₁) (hg₂ : IsEuclideanBilin g₂) :
    IsLorentzianBilin (prodBilin g₁ g₂) := by
  refine ⟨prodBilin_isSymm hg₁.symm hg₂.symm,
    prodBilin_nondegenerate hg₁.nondegenerate hg₂.nondegenerate, ?_⟩
  rw [show (prodBilin g₁ g₂).toQuadraticMap = g₁.toQuadraticMap.prod g₂.toQuadraticMap by
      ext ⟨x₁, x₂⟩; simp,
    QuadraticForm.sigNeg_prod, hg₁.sigNeg_eq, hg₂.sigNeg_eq_zero, add_zero]
end BilinProd

section LieProdCurvature
variable {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [FiniteDimensional ℝ L₁]
  [LieRing L₂] [LieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
  {g₁ : LinearMap.BilinForm ℝ L₁} {g₂ : LinearMap.BilinForm ℝ L₂}
theorem leviCivita_prodBilin (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate)
    {hnd : (prodBilin g₁ g₂).Nondegenerate} (x y : L₁ × L₂) :
    leviCivita (prodBilin g₁ g₂) hnd x y =
      (leviCivita g₁ hnd₁ x.1 y.1, leviCivita g₂ hnd₂ x.2 y.2) := by
  symm; refine (eq_leviCivita_iff (prodBilin g₁ g₂) hnd x y _).mpr fun z ↦ ?_
  have h₁ := two_mul_apply_leviCivita g₁ hnd₁ x.1 y.1 z.1
  have h₂ := two_mul_apply_leviCivita g₂ hnd₂ x.2 y.2 z.2
  simp only [prodBilin_apply]
  change 2 * (g₁ (leviCivita g₁ hnd₁ x.1 y.1) z.1 + g₂ (leviCivita g₂ hnd₂ x.2 y.2) z.2) =
    (g₁ ⁅x.1, y.1⁆ z.1 + g₂ ⁅x.2, y.2⁆ z.2) - (g₁ ⁅y.1, z.1⁆ x.1 + g₂ ⁅y.2, z.2⁆ x.2) +
      (g₁ ⁅z.1, x.1⁆ y.1 + g₂ ⁅z.2, x.2⁆ y.2)
  linarith
theorem curvOp_prodBilin (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate)
    {hnd : (prodBilin g₁ g₂).Nondegenerate} (x y z : L₁ × L₂) :
    curvOp (prodBilin g₁ g₂) hnd x y z =
      (curvOp g₁ hnd₁ x.1 y.1 z.1, curvOp g₂ hnd₂ x.2 y.2 z.2) := by
  simp only [curvOp_apply, leviCivita_prodBilin hnd₁ hnd₂]; rfl
theorem ricciBilin_prodBilin (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate)
    {hnd : (prodBilin g₁ g₂).Nondegenerate} (x y : L₁ × L₂) :
    ricciBilin (prodBilin g₁ g₂) hnd x y =
      ricciBilin g₁ hnd₁ x.1 y.1 + ricciBilin g₂ hnd₂ x.2 y.2 := by
  rw [ricciBilin_def, ricciBilin_def, ricciBilin_def,
    show (curvOp (prodBilin g₁ g₂) hnd x).flip y =
      ((curvOp g₁ hnd₁ x.1).flip y.1).prodMap ((curvOp g₂ hnd₂ x.2).flip y.2) from
      LinearMap.ext fun z ↦ curvOp_prodBilin hnd₁ hnd₂ x z y,
    LinearMap.trace_prodMap']
theorem ricciOp_prodBilin (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate)
    {hnd : (prodBilin g₁ g₂).Nondegenerate} (x : L₁ × L₂) :
    ricciOp (prodBilin g₁ g₂) hnd x = (ricciOp g₁ hnd₁ x.1, ricciOp g₂ hnd₂ x.2) := by
  refine sub_eq_zero.mp (hnd.1 _ fun y ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, apply_ricciOp, ricciBilin_prodBilin hnd₁ hnd₂,
    prodBilin_apply, apply_ricciOp, apply_ricciOp, sub_self]
theorem isCodazziOp_prodMap_iff (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate)
    {hnd : (prodBilin g₁ g₂).Nondegenerate} (A₁ : L₁ →ₗ[ℝ] L₁) (A₂ : L₂ →ₗ[ℝ] L₂) :
    IsCodazziOp (prodBilin g₁ g₂) hnd (A₁.prodMap A₂) ↔
      IsCodazziOp g₁ hnd₁ A₁ ∧ IsCodazziOp g₂ hnd₂ A₂ :=
  ⟨fun ⟨hSA, hC⟩ ↦ ⟨⟨fun u₁ v₁ ↦ by simpa using hSA (u₁, 0) (v₁, 0),
      fun u₁ v₁ w₁ ↦ by simpa [leviCivita_prodBilin hnd₁ hnd₂] using hC (u₁, 0) (v₁, 0) (w₁, 0)⟩,
      ⟨fun u₂ v₂ ↦ by simpa using hSA (0, u₂) (0, v₂),
       fun u₂ v₂ w₂ ↦ by simpa [leviCivita_prodBilin hnd₁ hnd₂] using hC (0, u₂) (0, v₂) (0, w₂)⟩⟩,
   fun ⟨⟨hSA₁, hC₁⟩, ⟨hSA₂, hC₂⟩⟩ ↦ ⟨fun x y ↦ by
      simp only [prodBilin_apply, LinearMap.prodMap_apply, hSA₁ x.1 y.1, hSA₂ x.2 y.2],
    fun x y z ↦ by
      simp only [leviCivita_prodBilin hnd₁ hnd₂, prodBilin_apply, LinearMap.prodMap_apply]
      linarith [hC₁ x.1 y.1 z.1, hC₂ x.2 y.2 z.2]⟩⟩
theorem hasHarmonicCurvature_prodBilin_iff (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate)
    {hnd : (prodBilin g₁ g₂).Nondegenerate} :
    HasHarmonicCurvature (prodBilin g₁ g₂) hnd ↔
      HasHarmonicCurvature g₁ hnd₁ ∧ HasHarmonicCurvature g₂ hnd₂ := by
  rw [hasHarmonicCurvature_iff, hasHarmonicCurvature_iff, hasHarmonicCurvature_iff,
    show ricciOp (prodBilin g₁ g₂) hnd = (ricciOp g₁ hnd₁).prodMap (ricciOp g₂ hnd₂) from
      LinearMap.ext (ricciOp_prodBilin hnd₁ hnd₂), isCodazziOp_prodMap_iff hnd₁ hnd₂]
theorem isRicciParallel_prodBilin_iff (hnd₁ : g₁.Nondegenerate) (hnd₂ : g₂.Nondegenerate)
    {hnd : (prodBilin g₁ g₂).Nondegenerate} :
    IsRicciParallel (prodBilin g₁ g₂) hnd ↔
      IsRicciParallel g₁ hnd₁ ∧ IsRicciParallel g₂ hnd₂ :=
  ⟨fun hp ↦ ⟨fun u₁ v₁ ↦ by
      simpa [leviCivita_prodBilin hnd₁ hnd₂, ricciOp_prodBilin hnd₁ hnd₂] using
        congrArg Prod.fst (hp (u₁, 0) (v₁, 0)),
    fun u₂ v₂ ↦ by
      simpa [leviCivita_prodBilin hnd₁ hnd₂, ricciOp_prodBilin hnd₁ hnd₂] using
        congrArg Prod.snd (hp (0, u₂) (0, v₂))⟩,
   fun ⟨hp₁, hp₂⟩ x y ↦ by
    simp only [ricciOp_prodBilin hnd₁ hnd₂, leviCivita_prodBilin hnd₁ hnd₂,
      hp₁ x.1 y.1, hp₂ x.2 y.2]⟩
end LieProdCurvature

section SubalgebraRestriction
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Restriction of a bilinear form `g` on `L` to a Lie subalgebra `H : LieSubalgebra ℝ L`. -/
def subalgebraBilin (g : LinearMap.BilinForm ℝ L) (H : LieSubalgebra ℝ L) :
    LinearMap.BilinForm ℝ H := g.restrict H.toSubmodule
theorem subalgebraBilin_def (g : LinearMap.BilinForm ℝ L) (H : LieSubalgebra ℝ L) :
    subalgebraBilin g H = g.restrict H.toSubmodule := by rfl
@[simp, grind =] theorem subalgebraBilin_apply (g : LinearMap.BilinForm ℝ L)
    (H : LieSubalgebra ℝ L) (u v : H) : subalgebraBilin g H u v = g u v := by rfl
theorem subalgebraBilin_isSymm {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (H : LieSubalgebra ℝ L) : (subalgebraBilin g H).IsSymm :=
  ⟨fun u v ↦ by simp only [subalgebraBilin_apply, hg.eq]⟩
theorem isEuclideanBilin_subalgebraBilin {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (H : LieSubalgebra ℝ L) (hpos : ∀ u ∈ H, u ≠ 0 → 0 < g u u) :
    IsEuclideanBilin (subalgebraBilin g H) :=
  ⟨subalgebraBilin_isSymm hg H, fun u hu ↦ hpos u u.2 (fun h0 ↦ hu (Subtype.ext h0))⟩

/-- Canonical Lie algebra equivalence `(H₁ × H₂) ≃ₗ⁅ℝ⁆ L` for complementary commuting Lie
subalgebras `H₁, H₂` of `L`. -/
def orthogonalProdLieEquiv {H₁ H₂ : LieSubalgebra ℝ L}
    (hcompl : IsCompl H₁.toSubmodule H₂.toSubmodule)
    (hcomm : ∀ u ∈ H₁, ∀ v ∈ H₂, ⁅u, v⁆ = 0) : (H₁ × H₂) ≃ₗ⁅ℝ⁆ L :=
  { Submodule.prodEquivOfIsCompl H₁.toSubmodule H₂.toSubmodule hcompl with
    map_lie' := fun {x y} ↦ by
      have h12 : ⁅(x.1 : L), (y.2 : L)⁆ = 0 := hcomm x.1 x.1.2 y.2 y.2.2
      have h21 : ⁅(x.2 : L), (y.1 : L)⁆ = 0 := by
        rw [← lie_skew, hcomm y.1 y.1.2 x.2 x.2.2, neg_zero]
      change (Submodule.prodEquivOfIsCompl H₁.toSubmodule H₂.toSubmodule hcompl)
          (⁅x.1, y.1⁆, ⁅x.2, y.2⁆) =
        ⁅(Submodule.prodEquivOfIsCompl H₁.toSubmodule H₂.toSubmodule hcompl) x,
          (Submodule.prodEquivOfIsCompl H₁.toSubmodule H₂.toSubmodule hcompl) y⁆
      simp only [Submodule.coe_prodEquivOfIsCompl', add_lie, lie_add, h12, h21, add_zero, zero_add]
      rfl }
theorem orthogonalProdLieEquiv_def {H₁ H₂ : LieSubalgebra ℝ L}
    (hcompl : IsCompl H₁.toSubmodule H₂.toSubmodule)
    (hcomm : ∀ u ∈ H₁, ∀ v ∈ H₂, ⁅u, v⁆ = 0) (x : H₁ × H₂) :
    orthogonalProdLieEquiv hcompl hcomm x = (x.1 : L) + (x.2 : L) :=
  Submodule.coe_prodEquivOfIsCompl' H₁.toSubmodule H₂.toSubmodule hcompl x
@[simp, grind =] theorem orthogonalProdLieEquiv_apply {H₁ H₂ : LieSubalgebra ℝ L}
    (hcompl : IsCompl H₁.toSubmodule H₂.toSubmodule)
    (hcomm : ∀ u ∈ H₁, ∀ v ∈ H₂, ⁅u, v⁆ = 0) (x : H₁ × H₂) :
    orthogonalProdLieEquiv hcompl hcomm x = (x.1 : L) + (x.2 : L) :=
  orthogonalProdLieEquiv_def hcompl hcomm x
theorem isMetricLieEquiv_orthogonalProdLieEquiv {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    {H₁ H₂ : LieSubalgebra ℝ L} (hcompl : IsCompl H₁.toSubmodule H₂.toSubmodule)
    (hcomm : ∀ u ∈ H₁, ∀ v ∈ H₂, ⁅u, v⁆ = 0) (horth : ∀ u ∈ H₁, ∀ v ∈ H₂, g u v = 0) :
    IsMetricLieEquiv (prodBilin (subalgebraBilin g H₁) (subalgebraBilin g H₂)) g
      (orthogonalProdLieEquiv hcompl hcomm) := fun x y ↦ by
  simp only [orthogonalProdLieEquiv_apply, prodBilin_apply, subalgebraBilin_apply,
    map_add, LinearMap.add_apply, horth x.1 x.1.2 y.2 y.2.2,
    hg.eq (x.2 : L) (y.1 : L), horth y.1 y.1.2 x.2 x.2.2, add_zero, zero_add]
end SubalgebraRestriction
end ProductAndSubalgebra

end Papers.arxiv_2402_16381
