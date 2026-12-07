module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Philip K.
   Schwartz, "On gauge transformations in twistless-torsional Newton--Cartan geometry",
   arXiv:2402.05105 (v3), https://arxiv.org/abs/2402.05105v3, DOI:
   https://doi.org/10.1088/1361-6382/ae1801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05105.Defs

/-!
# Homogeneous Galilei Group, Bargmann Representation, and Local Galilei Frames

This module establishes the algebraic properties of the homogeneous Galilei group `Gal = O(n) ⋉ ℝ^n`
and its Bargmann representation (Section 2, Eq. 2.6), together with the linear-algebraic and
transformation properties of local Galilei frames `(v, e_a)` under spatial rotations and Milne
boosts (Eqs. 2.2–2.4) in `arXiv:2402.05105v3`.

## Main results

- `Papers.arxiv_2402_05105.GalileiGroup.mul_assoc`, `GalileiGroup.one_mul`,
  `GalileiGroup.mul_one`, `GalileiGroup.bargmannRep_one`, `GalileiGroup.bargmannRep_mul`:
  group laws of `Gal = O(n) ⋉ ℝ^n` and homomorphism property of the Bargmann representation
  (Eq. 2.6).
- `Papers.arxiv_2402_05105.LocalGalileiFrame.clockForm_spacelike`,
  `LocalGalileiFrame.linearIndependent`, `LocalGalileiFrame.frameBasis`,
  `LocalGalileiFrame.dualCovectorAt`, `LocalGalileiFrame.rotate`,
  `LocalGalileiFrame.milneBoost`, `LocalGalileiFrame.milneBoost_dualCovectorAt`: frame
  orthogonality, basis and dual coframe `(τ, e^a)`, spatial rotations, and Milne boost
  transformations (Eqs. 2.2–2.4).
-/

@[expose] public section

noncomputable section

open Bundle Filter Function Module Set TauCeti
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

section GalileiGroupLaws

variable {n : ℕ}

namespace GalileiGroup

/-- Multiplication in `Gal = O(n) ⋉ ℝ^n` is associative. -/
theorem mul_assoc (g₁ g₂ g₃ : GalileiGroup n) : g₁ * g₂ * g₃ = g₁ * (g₂ * g₃) := by
  apply GalileiGroup.ext
  · exact _root_.mul_assoc g₁.rot g₂.rot g₃.rot
  · simp only [mul_boost, mul_rot, Submonoid.coe_mul, WithLp.ofLp_add, Matrix.mulVec_add,
      WithLp.toLp_add, ← Matrix.mulVec_mulVec]
    exact _root_.add_assoc _ _ _

/-- Left identity in `Gal = O(n) ⋉ ℝ^n`. -/
theorem one_mul (g : GalileiGroup n) : 1 * g = g := by
  apply GalileiGroup.ext
  · exact _root_.one_mul g.rot
  · simp [mul_boost]

/-- Right identity in `Gal = O(n) ⋉ ℝ^n`. -/
theorem mul_one (g : GalileiGroup n) : g * 1 = g := by
  apply GalileiGroup.ext
  · exact _root_.mul_one g.rot
  · simp [mul_boost]

/-- The Bargmann representation maps the identity element to the identity operator. -/
@[simp]
theorem bargmannRep_one : bargmannRep (1 : GalileiGroup n) = LinearMap.id := by
  apply LinearMap.ext; rintro ⟨t, u, φ⟩; simp

private lemma rot_mulVec_inner (R : Matrix.orthogonalGroup (Fin n) ℝ)
    (u w : EuclideanSpace ℝ (Fin n)) : inner ℝ (WithLp.toLp 2 (R.1.mulVec (WithLp.ofLp u)))
      (WithLp.toLp 2 (R.1.mulVec (WithLp.ofLp w))) = inner ℝ u w := by
  have hR : R.1.transpose * R.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self R
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hR,
    Matrix.one_mulVec]

private lemma rot_mulVec_norm_sq (R : Matrix.orthogonalGroup (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (R.1.mulVec (WithLp.ofLp u))‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; exact rot_mulVec_inner R u u

/-- The Bargmann representation `ρ̇ : Gal → End(ℝ^{n+1} ⊕ u(1))` (Eq. 2.6) preserves group
multiplication. -/
theorem bargmannRep_mul (g₁ g₂ : GalileiGroup n) :
    bargmannRep (g₁ * g₂) = (bargmannRep g₁).comp (bargmannRep g₂) := by
  apply LinearMap.ext; rintro ⟨t, u, φ⟩; apply Prod.ext
  · simp
  · apply Prod.ext
    · simp only [LinearMap.comp_apply, bargmannRep_apply, mul_rot, mul_boost, Submonoid.coe_mul,
        WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, WithLp.toLp_add,
        WithLp.toLp_smul, ← Matrix.mulVec_mulVec, smul_add]; abel
    · simp only [LinearMap.comp_apply, bargmannRep_apply, mul_rot, mul_boost, Submonoid.coe_mul]
      have hmul : WithLp.toLp 2 ((g₁.rot.1 * g₂.rot.1).mulVec (WithLp.ofLp u)) =
          WithLp.toLp 2 (g₁.rot.1.mulVec (WithLp.ofLp
            (WithLp.toLp 2 (g₂.rot.1.mulVec (WithLp.ofLp u))))) := by simp [Matrix.mulVec_mulVec]
      rw [hmul]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        WithLp.toLp_add, WithLp.toLp_smul]
      rw [norm_add_sq_real, rot_mulVec_norm_sq g₁.rot g₂.boost,
        inner_add_left, inner_add_right, inner_smul_right,
        rot_mulVec_inner g₁.rot g₂.boost (WithLp.toLp 2 (g₂.rot.1.mulVec (WithLp.ofLp u)))]; ring

end GalileiGroup

end GalileiGroupLaws

section FrameProperties

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {r : ℕ∞} {n : ℕ} {G : GalileiManifold I M r n} {U : Set M}

namespace LocalGalileiFrame

omit [FiniteDimensional ℝ E] in
/-- Every spatial frame vector `e_a` of a local Galilei frame is spacelike (`τ(e_a) = 0`). -/
theorem clockForm_spacelike (F : LocalGalileiFrame G U) {x : M} (hx : x ∈ U) (a : Fin n) :
    G.clockForm x ![F.spacelike a x] = 0 := by
  have h0 := G.spaceMetric_clockForm x (covectorAt G.clockForm x); rw [F.spaceMetric_eq x hx] at h0
  simpa only [covectorAt_apply, mul_self_eq_zero] using
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_self_nonneg _).mp h0 a (Finset.mem_univ a)

/-- The frame vectors `(v(x), e_1(x), ..., e_n(x))` are linearly independent at each `x ∈ U`. -/
theorem linearIndependent (F : LocalGalileiFrame G U) {x : M} (hx : x ∈ U) :
    LinearIndependent ℝ (fun i : Option (Fin n) ↦
      Option.elim i (F.timelike x) (fun a ↦ F.spacelike a x)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; have hc0 : c none = 0 := by
    have hτ := congrArg (covectorAt G.clockForm x) hc; rw [map_sum, Fintype.sum_option] at hτ
    simpa [F.timelike_unit x hx, F.clockForm_spacelike hx, covectorAt_apply, map_zero] using hτ
  have hsp : ∑ a : Fin n, c (some a) • F.spacelike a x = 0 := by
    simpa [Fintype.sum_option, hc0] using hc
  let Φ : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun α a ↦ α (F.spacelike a x)
      map_add' := fun α β ↦ by ext a; simp
      map_smul' := fun s α ↦ by ext a; simp }
  have hker : LinearMap.ker Φ ≤ Submodule.span ℝ {covectorAt G.clockForm x} := by
    intro α hα; apply G.spaceMetric_ker_eq_span_clockForm x α; rw [F.spaceMetric_eq x hx]
    exact Finset.sum_eq_zero fun a _ ↦ by simp [show α (F.spacelike a x) = 0 from congrFun hα a]
  have hker_dim : Module.finrank ℝ (LinearMap.ker Φ) ≤ 1 := (Submodule.finrank_mono hker).trans
      ((finrank_span_le_card ({covectorAt G.clockForm x} : Set _)).trans (by simp))
  have hdim_dom : Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ) = n + 1 := by
    rw [← (LinearMap.toContinuousLinearMap :
      (TangentSpace I x →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)).finrank_eq,
      Subspace.dual_finrank_eq]; exact G.dim_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ; rw [hdim_dom] at hrk
  have hrng_eq : Module.finrank ℝ (LinearMap.range Φ) = n := by
    have hle : Module.finrank ℝ (LinearMap.range Φ) ≤ n := by
      simpa using Submodule.finrank_le (LinearMap.range Φ)
    omega
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (hrng_eq.trans (Module.finrank_fin_fun ℝ).symm)
  intro i; cases i with
  | none => exact hc0
  | some a =>
    obtain ⟨α, hα⟩ := hsurj (Pi.single a (1 : ℝ))
    have hsum := congrArg α hsp; simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hsum
    have hαb : ∀ b : Fin n, α (F.spacelike b x) = (Pi.single a (1 : ℝ) : Fin n → ℝ) b := fun b ↦ by
      change Φ α b = (Pi.single a (1 : ℝ) : Fin n → ℝ) b; exact congrFun hα b
    simp only [hαb, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hsum
    exact hsum

/-- The basis of `TangentSpace I x` formed by a local Galilei frame `(v(x), e_a(x))` at `x ∈ U`. -/
def frameBasis (F : LocalGalileiFrame G U) {x : M} (hx : x ∈ U) :
    Module.Basis (Option (Fin n)) ℝ (TangentSpace I x) :=
  Module.Basis.mk (F.linearIndependent hx)
    (le_of_eq ((F.linearIndependent hx).span_eq_top_of_card_eq_finrank (by
      rw [Fintype.card_option, Fintype.card_fin]; exact G.dim_eq.symm)).symm)

@[simp] theorem frameBasis_none (F : LocalGalileiFrame G U) {x : M} (hx : x ∈ U) :
    F.frameBasis hx none = F.timelike x := by rw [frameBasis, Module.Basis.mk_apply]; rfl

@[simp] theorem frameBasis_some (F : LocalGalileiFrame G U) {x : M} (hx : x ∈ U) (a : Fin n) :
    F.frameBasis hx (some a) = F.spacelike a x := by rw [frameBasis, Module.Basis.mk_apply]; rfl

/-- The spatial dual coframe covector `e^a(x) : T*_x M` dual to `(v(x), e_a(x))` at `x ∈ U`. -/
def dualCovectorAt (F : LocalGalileiFrame G U) {x : M} (hx : x ∈ U) (a : Fin n) :
    TangentSpace I x →L[ℝ] ℝ := ((F.frameBasis hx).coord (some a)).toContinuousLinearMap

@[simp] theorem dualCovectorAt_timelike (F : LocalGalileiFrame G U) {x : M} (hx : x ∈ U)
    (a : Fin n) : F.dualCovectorAt hx a (F.timelike x) = 0 := by
  rw [← F.frameBasis_none hx]; change (F.frameBasis hx).coord (some a) ((F.frameBasis hx) none) = 0
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]; simp

@[simp] theorem dualCovectorAt_spacelike (F : LocalGalileiFrame G U) {x : M} (hx : x ∈ U)
    (a b : Fin n) : F.dualCovectorAt hx a (F.spacelike b x) = if b = a then 1 else 0 := by
  rw [← F.frameBasis_some hx b]
  change (F.frameBasis hx).coord (some a) ((F.frameBasis hx) (some b)) = if b = a then 1 else 0
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]; simp [eq_comm]

/-- Uniqueness of the spatial dual coframe covectors `e^a(x)`. -/
theorem dualCovectorAt_unique (F : LocalGalileiFrame G U) {x : M} (hx : x ∈ U) (a : Fin n)
    {η : TangentSpace I x →L[ℝ] ℝ} (hηv : η (F.timelike x) = 0)
    (hηe : ∀ b : Fin n, η (F.spacelike b x) = if b = a then 1 else 0) :
    η = F.dualCovectorAt hx a := by
  suffices hlin : η.toLinearMap = (F.dualCovectorAt hx a).toLinearMap from
    ContinuousLinearMap.ext fun w ↦ LinearMap.congr_fun hlin w
  refine Module.Basis.ext (F.frameBasis hx) fun i ↦ ?_; cases i with
  | none => simp [hηv]
  | some b => simp [hηe b]

@[simp] theorem sharp_dualCovectorAt (F : LocalGalileiFrame G U) {x : M} (hx : x ∈ U) (a : Fin n) :
    G.sharp x (F.dualCovectorAt hx a) = F.spacelike a x := by
  apply (Module.evalEquiv ℝ (TangentSpace I x)).injective; ext γ
  simp only [Module.evalEquiv_apply, Dual.eval_apply]
  change γ.toContinuousLinearMap (G.sharp x (F.dualCovectorAt hx a)) =
    γ.toContinuousLinearMap (F.spacelike a x)
  rw [G.apply_sharp, F.spaceMetric_eq x hx]; simp

/-- Spatial rotation of a local Galilei frame by `R ∈ O(n)`. -/
def rotate (F : LocalGalileiFrame G U) (R : Matrix.orthogonalGroup (Fin n) ℝ) :
    LocalGalileiFrame G U where
  isOpen := F.isOpen; timelike := F.timelike; timelike_smooth := F.timelike_smooth
  spacelike a x := ∑ b : Fin n, R.1 b a • F.spacelike b x
  spacelike_smooth a :=
    ContMDiffOn.sum_section fun b _ ↦ contMDiffOn_const.smul_section (F.spacelike_smooth b)
  timelike_unit := F.timelike_unit
  spaceMetric_eq x hx α β := by
    rw [F.spaceMetric_eq x hx]; have hR : R.1 * R.1.transpose = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self R
    have hcoeff : ∀ b c : Fin n, ∑ a : Fin n, R.1 b a * R.1 c a = if b = c then 1 else 0 :=
      fun b c ↦ by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hR b) c
    change ∑ b : Fin n, α (F.spacelike b x) * β (F.spacelike b x) =
      ∑ a : Fin n, α (∑ c : Fin n, R.1 c a • F.spacelike c x) *
        β (∑ b : Fin n, R.1 b a • F.spacelike b x)
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_; symm
    rw [Finset.sum_comm]
    have hsum_b : (∑ y : Fin n, ∑ a : Fin n,
        (R.1 y a * α (F.spacelike y x)) * (R.1 c a * β (F.spacelike c x))) =
        ∑ y : Fin n, (if y = c then (1 : ℝ) else 0) *
          (α (F.spacelike y x) * β (F.spacelike c x)) :=
      Finset.sum_congr rfl fun y _ ↦ by
        rw [← hcoeff y c, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsum_b]
    simp

/-- Milne boost of a local Galilei frame `(v, e_a)` by a `C^r` boost velocity `k : Fin n → M → ℝ`
on `U` (Eq. 2.3): `v' = v - ∑ a, k^a e_a`. -/
def milneBoost (F : LocalGalileiFrame G U) (k : Fin n → M → ℝ)
    (hk : ∀ a, ContMDiffOn I 𝓘(ℝ) r (k a) U) : LocalGalileiFrame G U where
  isOpen := F.isOpen; timelike x := F.timelike x - ∑ a : Fin n, k a x • F.spacelike a x
  timelike_smooth := F.timelike_smooth.sub_section
    (ContMDiffOn.sum_section fun a _ ↦ (hk a).smul_section (F.spacelike_smooth a))
  spacelike := F.spacelike; spacelike_smooth := F.spacelike_smooth
  timelike_unit x hx := by
    rw [← covectorAt_apply, map_sub, map_sum, covectorAt_apply, F.timelike_unit x hx]
    simp [F.clockForm_spacelike hx]
  spaceMetric_eq := F.spaceMetric_eq

omit [FiniteDimensional ℝ E] in
@[simp]
theorem milneBoost_timelike (F : LocalGalileiFrame G U) (k : Fin n → M → ℝ)
    (hk : ∀ a, ContMDiffOn I 𝓘(ℝ) r (k a) U) (x : M) :
    (F.milneBoost k hk).timelike x = F.timelike x - ∑ a : Fin n, k a x • F.spacelike a x := rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem milneBoost_spacelike (F : LocalGalileiFrame G U) (k : Fin n → M → ℝ)
    (hk : ∀ a, ContMDiffOn I 𝓘(ℝ) r (k a) U) (a : Fin n) :
    (F.milneBoost k hk).spacelike a = F.spacelike a := rfl

/-- Under a Milne boost `v ↦ v - ∑ a, k^a e_a` (Eq. 2.3), the spatial dual coframe transforms by
`e'^a = e^a + k^a τ` (Eq. 2.4). -/
theorem milneBoost_dualCovectorAt (F : LocalGalileiFrame G U) (k : Fin n → M → ℝ)
    (hk : ∀ a, ContMDiffOn I 𝓘(ℝ) r (k a) U) {x : M} (hx : x ∈ U) (a : Fin n) :
    (F.milneBoost k hk).dualCovectorAt hx a =
      F.dualCovectorAt hx a + k a x • covectorAt G.clockForm x := by
  refine ((F.milneBoost k hk).dualCovectorAt_unique hx a ?_ ?_).symm
  · simp only [milneBoost_timelike, map_sub, map_sum, map_smul, add_apply, smul_apply,
      smul_eq_mul, F.dualCovectorAt_timelike hx, F.dualCovectorAt_spacelike hx, covectorAt_apply,
      F.timelike_unit x hx, F.clockForm_spacelike hx, mul_zero, add_zero, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add, sub_self]
  · intro b
    simp only [milneBoost_spacelike, add_apply, smul_apply, smul_eq_mul,
      F.dualCovectorAt_spacelike hx, covectorAt_apply, F.clockForm_spacelike hx, mul_zero,
      add_zero]

end LocalGalileiFrame

end FrameProperties

end Papers.arxiv_2402_05105
