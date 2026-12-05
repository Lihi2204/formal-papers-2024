module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Rane, "Joint spectrum of matrix and
   operator tuples on spaces over bi complex numbers", arXiv:2409.09038 (v1),
   https://arxiv.org/abs/2409.09038v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Complex Koszul Complex, Vasilescu's 2×2 Block Equivalence, and Complex Joint Spectra

Formalization of the complex Hilbert-space Koszul/Vasilescu spectral framework underlying Section 3
of Akshay Rane, *Joint spectrum of matrix and operator tuples on spaces over bi complex numbers*
(`arXiv:2409.09038v1`), establishing Vasilescu's `2 × 2` block invertibility characterization
(Corollary 2.2 of Vasilescu 1978), boundedness of complex Taylor and approximate point joint
spectra, and Dash's (1973) residual spectrum equivalence.

## Main declarations

- `koszulD0`, `koszulD1`, `vasilescuBlock`, `IsKoszulExact`, `isUnit_vasilescuBlock_iff`:
  complex Koszul complex `0 → K → K ⊕₂ K → K → 0`, Vasilescu's `2 × 2` block operator
  `[[S₁, S₂], [-S₂*, S₁*]]`, and the Hilbert-space invertibility equivalence.
- `isUnit_iff_exact_single`, `isKoszulExact_of_isUnit_left`, `isKoszulExact_of_isUnit_right`:
  single-operator resolvent exactness and sufficient invertibility criteria for Koszul exactness.
- `complexJointSpectrum`, `complexJointSpectrum_subset_spectrum_prod`,
  `isBounded_complexJointSpectrum`: Taylor joint spectrum for commuting complex operator pairs and
  its boundedness inside `spectrum ℂ T₁ ×ˢ spectrum ℂ T₂`.
- `complexJointApproxPointSpectrum`, `isBounded_complexJointApproxPointSpectrum`,
  `complexJointPointSpectrum`, `complexJointResidualSpectrum`,
  `mem_complexJointResidualSpectrum_iff_not_dense_range`: complex joint approximate point, point,
  and residual spectra.

## Source correspondence

- Section 3 (`arXiv:2409.09038v1`): complex Koszul/Vasilescu framework (`vasilescuBlock`,
  `isUnit_vasilescuBlock_iff`, `complexJointSpectrum`, `isBounded_complexJointSpectrum`,
  `complexJointApproxPointSpectrum`, `complexJointPointSpectrum`, `complexJointResidualSpectrum`).

## Formalization Notes

None in this complex baseline module.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2409_09038

open ContinuousLinearMap

/-! ### Complex Koszul Complex and Vasilescu's 2×2 Block Equivalence -/

section VasilescuComplex

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- First Koszul differential `d₀(x) = (-S₂ x, S₁ x) : K →L[ℂ] WithLp 2 (K × K)`. -/
def koszulD0 (S₁ S₂ : K →L[ℂ] K) : K →L[ℂ] WithLp 2 (K × K) :=
  WithLp.inrL 2 ℂ K K ∘L S₁ - WithLp.inlL 2 ℂ K K ∘L S₂

/-- Second Koszul differential `d₁(x, y) = S₁ x + S₂ y : WithLp 2 (K × K) →L[ℂ] K`. -/
def koszulD1 (S₁ S₂ : K →L[ℂ] K) : WithLp 2 (K × K) →L[ℂ] K :=
  S₁ ∘L WithLp.fstL 2 ℂ K K + S₂ ∘L WithLp.sndL 2 ℂ K K

/-- Vasilescu's `2 × 2` block operator `[[S₁, S₂], [-S₂*, S₁*]]` on `WithLp 2 (K × K)`. -/
def vasilescuBlock (S₁ S₂ : K →L[ℂ] K) : WithLp 2 (K × K) →L[ℂ] WithLp 2 (K × K) :=
  blockOp S₁ S₂ (-S₂.adjoint) S₁.adjoint

/-- Exactness of the two-operator Koszul complex `0 → K → K ⊕₂ K → K → 0`. -/
def IsKoszulExact (S₁ S₂ : K →L[ℂ] K) : Prop :=
  Function.Injective (koszulD0 S₁ S₂) ∧
    LinearMap.range (koszulD0 S₁ S₂ : K →ₗ[ℂ] WithLp 2 (K × K)) =
      LinearMap.ker (koszulD1 S₁ S₂ : WithLp 2 (K × K) →ₗ[ℂ] K) ∧
    Function.Surjective (koszulD1 S₁ S₂)

omit [CompleteSpace K] in
@[simp, grind =] theorem koszulD0_apply (S₁ S₂ : K →L[ℂ] K) (x : K) :
    koszulD0 S₁ S₂ x = WithLp.toLp 2 (-S₂ x, S₁ x) := by
  apply WithLp.ofLp_injective 2
  ext <;> simp [koszulD0, sub_eq_add_neg]

omit [CompleteSpace K] in
@[simp, grind =] theorem koszulD1_apply (S₁ S₂ : K →L[ℂ] K) (p : WithLp 2 (K × K)) :
    koszulD1 S₁ S₂ p = S₁ p.fst + S₂ p.snd := rfl

omit [CompleteSpace K] in
/-- For commuting operators `S₁ ∘L S₂ = S₂ ∘L S₁`, `d₁ ∘L d₀ = 0`. -/
theorem koszulD1_comp_koszulD0 (S₁ S₂ : K →L[ℂ] K) (hcomm : S₁ ∘L S₂ = S₂ ∘L S₁) :
    koszulD1 S₁ S₂ ∘L koszulD0 S₁ S₂ = 0 := by
  ext x
  have h : S₁ (S₂ x) = S₂ (S₁ x) := DFunLike.congr_fun hcomm x
  simp only [comp_apply, koszulD1_apply, koszulD0_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    map_neg, zero_apply, h, neg_add_cancel]

/-- Adjoint of `koszulD0 S₁ S₂`: `(u, v) ↦ S₁* v - S₂* u`. -/
theorem adjoint_koszulD0 (S₁ S₂ : K →L[ℂ] K) :
    (koszulD0 S₁ S₂).adjoint =
      S₁.adjoint ∘L WithLp.sndL 2 ℂ K K - S₂.adjoint ∘L WithLp.fstL 2 ℂ K K := by
  simp only [koszulD0, map_sub, adjoint_comp, WithLp.adjoint_inrL, WithLp.adjoint_inlL]

/-- Adjoint of `koszulD1 S₁ S₂`: `z ↦ (S₁* z, S₂* z)`. -/
theorem adjoint_koszulD1 (S₁ S₂ : K →L[ℂ] K) :
    (koszulD1 S₁ S₂).adjoint =
      WithLp.inlL 2 ℂ K K ∘L S₁.adjoint + WithLp.inrL 2 ℂ K K ∘L S₂.adjoint := by
  simp only [koszulD1, map_add, adjoint_comp, WithLp.adjoint_fstL, WithLp.adjoint_sndL]

/-- Decomposition `vasilescuBlock S₁ S₂ = inlL ∘L d₁ + inrL ∘L d₀*`. -/
theorem vasilescuBlock_eq (S₁ S₂ : K →L[ℂ] K) :
    vasilescuBlock S₁ S₂ =
      WithLp.inlL 2 ℂ K K ∘L koszulD1 S₁ S₂ +
        WithLp.inrL 2 ℂ K K ∘L (koszulD0 S₁ S₂).adjoint := by
  rw [adjoint_koszulD0]
  ext p
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [vasilescuBlock, add_apply, comp_apply]
  · simp [vasilescuBlock, add_apply, comp_apply, sub_eq_add_neg, add_comm]

/-- Hodge Laplacian block identity
`α ∘L α* = blockOp (d₁ ∘L d₁*) 0 0 (d₀* ∘L d₀)` for commuting `S₁, S₂`. -/
theorem vasilescuBlock_comp_adjoint (S₁ S₂ : K →L[ℂ] K) (hcomm : S₁ ∘L S₂ = S₂ ∘L S₁) :
    vasilescuBlock S₁ S₂ ∘L (vasilescuBlock S₁ S₂).adjoint =
      blockOp (koszulD1 S₁ S₂ ∘L (koszulD1 S₁ S₂).adjoint) 0 0
        ((koszulD0 S₁ S₂).adjoint ∘L koszulD0 S₁ S₂) := by
  have hadj_comm : S₁.adjoint ∘L S₂.adjoint = S₂.adjoint ∘L S₁.adjoint := by
    rw [← adjoint_comp, ← adjoint_comp, hcomm]
  rw [vasilescuBlock, adjoint_blockOp, blockOp_comp_blockOp, map_neg]
  simp only [adjoint_adjoint]
  rw [adjoint_koszulD0, adjoint_koszulD1, blockOp_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; simp [koszulD1, comp_add, add_comp, comp_assoc]
  · ext x
    have h := DFunLike.congr_fun hcomm x
    simp only [comp_apply, add_apply, neg_apply, zero_apply]
    rw [S₁.map_neg]
    change -(S₁ (S₂ x)) + S₂ (S₁ x) = 0
    change S₁ (S₂ x) = S₂ (S₁ x) at h
    rw [h]; abel
  · ext x
    have h := DFunLike.congr_fun hadj_comm x
    simp only [comp_apply, add_apply, neg_apply, zero_apply]
    change -(S₂.adjoint (S₁.adjoint x)) + S₁.adjoint (S₂.adjoint x) = 0
    change S₁.adjoint (S₂.adjoint x) = S₂.adjoint (S₁.adjoint x) at h
    rw [h]; abel
  · ext x
    simp only [comp_apply, add_apply, sub_apply, WithLp.fstL_apply, WithLp.sndL_apply,
      koszulD0_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_neg, neg_apply, neg_neg]
    abel

/-- Characterization of invertibility of `T* ∘L T` via injectivity and closed range of `T`. -/
theorem isUnit_adjoint_comp_self_iff {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) :
    IsUnit (T.adjoint ∘L T) ↔
      Function.Injective T ∧ IsClosed (LinearMap.range (T : E →ₗ[ℂ] F) : Set F) := by
  constructor
  · rintro ⟨u, hu⟩
    let L : F →L[ℂ] E := (↑u⁻¹ : E →L[ℂ] E) ∘L T.adjoint
    have hLT : L ∘L T = 1 := by
      rw [comp_assoc, ← hu, ← mul_def, u.inv_mul]
    have hbound : ∀ x : E, ‖x‖ ≤ ‖L‖ * ‖T x‖ := fun x ↦ by
      have hx : L (T x) = x := DFunLike.congr_fun hLT x
      calc ‖x‖ = ‖L (T x)‖ := by rw [hx]
        _ ≤ ‖L‖ * ‖T x‖ := L.le_opNorm _
    have hanti : AntilipschitzWith (Real.toNNReal ‖L‖) T :=
      AddMonoidHomClass.antilipschitz_of_bound T fun x ↦ by
        simpa [Real.coe_toNNReal _ (norm_nonneg L)] using hbound x
    refine ⟨injective_of_forall_norm_le hbound, ?_⟩
    rw [LinearMap.coe_range]
    exact hanti.isClosed_range T.uniformContinuous
  · rintro ⟨hinj, hclosed⟩
    rcases subsingleton_or_nontrivial E with _ | _
    · have h1 : T.adjoint ∘L T = 1 := Subsingleton.elim _ _
      rw [h1]; exact isUnit_one
    obtain ⟨c, hc⟩ := T.antilipschitz_of_injective_of_isClosed_range hinj hclosed
    have hcp : 0 < (c : ℝ) := by
      by_contra hle
      have hc0 : c = 0 := NNReal.eq (le_antisymm (not_lt.mp hle) c.2)
      subst hc0
      obtain ⟨x, hx⟩ := exists_ne (0 : E)
      have h0 := hc.le_mul_dist x 0
      simp only [NNReal.coe_zero, zero_mul, dist_zero_right] at h0
      exact hx (norm_le_zero_iff.mp h0)
    refine isUnit_of_coercive _ (pow_pos (inv_pos.mpr hcp) 2) fun x ↦ ?_
    have hlow : (c : ℝ)⁻¹ * ‖x‖ ≤ ‖T x‖ := by
      have h0 := hc.le_mul_dist x 0
      simp only [dist_zero_right, map_zero] at h0
      rw [inv_mul_le_iff₀ hcp]
      simpa [mul_comm] using h0
    have hsq : ((c : ℝ)⁻¹) ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hlow 2
      simpa [mul_pow] using h
    rw [apply_norm_sq_eq_inner_adjoint_left] at hsq
    simpa [RCLike.re_to_complex, inner_re_symm] using hsq

/-- **Vasilescu's theorem (Corollary 2.2 of Vasilescu 1978)**: for commuting operators `S₁, S₂`
on a complex Hilbert space, the `2 × 2` block operator `[[S₁, S₂], [-S₂*, S₁*]]` is invertible if
and only if the Koszul complex `0 → K → K ⊕₂ K → K → 0` is exact. -/
theorem isUnit_vasilescuBlock_iff (S₁ S₂ : K →L[ℂ] K) (hcomm : S₁ ∘L S₂ = S₂ ∘L S₁) :
    IsUnit (vasilescuBlock S₁ S₂) ↔ IsKoszulExact S₁ S₂ := by
  let α := vasilescuBlock S₁ S₂
  let d₀ := koszulD0 S₁ S₂
  let d₁ := koszulD1 S₁ S₂
  have hprod : α ∘L α.adjoint = blockOp (d₁ ∘L d₁.adjoint) 0 0 (d₀.adjoint ∘L d₀) :=
    vasilescuBlock_comp_adjoint S₁ S₂ hcomm
  have haeq : α = WithLp.inlL 2 ℂ K K ∘L d₁ + WithLp.inrL 2 ℂ K K ∘L d₀.adjoint :=
    vasilescuBlock_eq S₁ S₂
  have hinj_iff : Function.Injective α ↔
      LinearMap.ker (d₁ : WithLp 2 (K × K) →ₗ[ℂ] K) ⊓
        LinearMap.ker (d₀.adjoint : WithLp 2 (K × K) →ₗ[ℂ] K) = ⊥ := by
    rw [injective_iff_map_eq_zero, Submodule.eq_bot_iff]
    constructor
    · intro h p hp
      apply h
      have h1 : d₁ p = 0 := LinearMap.mem_ker.mp hp.1
      have h2 : d₀.adjoint p = 0 := LinearMap.mem_ker.mp hp.2
      rw [haeq, add_apply, comp_apply, comp_apply, h1, h2, map_zero, map_zero, add_zero]
    · intro h p hp
      apply h
      have hp' := congrArg (WithLp.ofLp (p := 2)) (haeq ▸ hp)
      rw [add_apply, comp_apply, comp_apply, WithLp.inlL_apply, WithLp.inrL_apply] at hp'
      have hfst := congrArg Prod.fst hp'
      have hsnd := congrArg Prod.snd hp'
      simp only [WithLp.ofLp_add, WithLp.ofLp_zero, Prod.fst_add,
        Prod.snd_add, Prod.fst_zero, Prod.snd_zero, add_zero, zero_add] at hfst hsnd
      exact ⟨LinearMap.mem_ker.mpr hfst, LinearMap.mem_ker.mpr hsnd⟩
  constructor
  · intro hα
    have hα_adj : IsUnit α.adjoint := isUnit_adjoint_iff.mpr hα
    have hprod_unit : IsUnit (α ∘L α.adjoint) := by
      rw [← mul_def]
      exact hα.mul hα_adj
    rw [hprod, isUnit_blockOp_diag_iff] at hprod_unit
    have hd1_unit : IsUnit (d₁ ∘L d₁.adjoint) := hprod_unit.1
    have hd0_unit : IsUnit (d₀.adjoint ∘L d₀) := hprod_unit.2
    have hd0_props := (isUnit_adjoint_comp_self_iff d₀).mp hd0_unit
    have hd1_surj : Function.Surjective d₁ := by
      obtain ⟨v, hv⟩ := hd1_unit
      intro y
      refine ⟨d₁.adjoint ((↑v⁻¹ : K →L[ℂ] K) y), ?_⟩
      have h1 := DFunLike.congr_fun v.mul_inv y
      rw [mul_def, hv, comp_apply, comp_apply] at h1
      simpa using h1
    have hrk : LinearMap.range (d₀ : K →ₗ[ℂ] WithLp 2 (K × K)) =
        LinearMap.ker (d₁ : WithLp 2 (K × K) →ₗ[ℂ] K) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        exact DFunLike.congr_fun (koszulD1_comp_koszulD0 S₁ S₂ hcomm) x
      · intro p hp
        let R := LinearMap.range (d₀ : K →ₗ[ℂ] WithLp 2 (K × K))
        have : CompleteSpace R := hd0_props.2.completeSpace_coe
        let q : WithLp 2 (K × K) := R.starProjection p
        let r : WithLp 2 (K × K) := p - q
        have hqR : q ∈ R := R.starProjection_apply_mem p
        have hr_orth : r ∈ Rᗮ := R.sub_starProjection_mem_orthogonal p
        have hq_ker : q ∈ LinearMap.ker (d₁ : WithLp 2 (K × K) →ₗ[ℂ] K) := by
          rcases hqR with ⟨x, hx⟩
          rw [← hx]
          exact LinearMap.mem_ker.mpr (DFunLike.congr_fun (koszulD1_comp_koszulD0 S₁ S₂ hcomm) x)
        have hr_ker1 : r ∈ LinearMap.ker (d₁ : WithLp 2 (K × K) →ₗ[ℂ] K) :=
          Submodule.sub_mem _ hp hq_ker
        have hr_ker0 : r ∈ LinearMap.ker (d₀.adjoint : WithLp 2 (K × K) →ₗ[ℂ] K) := by
          rwa [← orthogonal_range]
        have hbot : LinearMap.ker (d₁ : WithLp 2 (K × K) →ₗ[ℂ] K) ⊓
            LinearMap.ker (d₀.adjoint : WithLp 2 (K × K) →ₗ[ℂ] K) = ⊥ :=
          hinj_iff.mp (isUnit_iff_bijective.mp hα).1
        have hr0 : r = 0 := (Submodule.eq_bot_iff _).mp hbot r ⟨hr_ker1, hr_ker0⟩
        have hpq : p = q := sub_eq_zero.mp hr0
        rwa [hpq]
    exact ⟨hd0_props.1, hrk, hd1_surj⟩
  · rintro ⟨hd0_inj, hrk, hd1_surj⟩
    have hd0_closed : IsClosed (LinearMap.range (d₀ : K →ₗ[ℂ] WithLp 2 (K × K)) :
        Set (WithLp 2 (K × K))) := by
      rw [hrk]
      exact isClosed_ker d₁
    have hd0_unit : IsUnit (d₀.adjoint ∘L d₀) :=
      (isUnit_adjoint_comp_self_iff d₀).mpr ⟨hd0_inj, hd0_closed⟩
    have hd1_adj_inj : Function.Injective d₁.adjoint := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      change (d₁.adjoint : K →ₗ[ℂ] WithLp 2 (K × K)) y = 0 at hy
      rw [← LinearMap.mem_ker, ← orthogonal_range, LinearMap.range_eq_top.mpr hd1_surj,
        Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hy
      exact hy
    have hd1_adj_closed : IsClosed (LinearMap.range (d₁.adjoint : K →ₗ[ℂ] WithLp 2 (K × K)) :
        Set (WithLp 2 (K × K))) := by
      rw [isClosed_range_adjoint_iff, LinearMap.range_eq_top.mpr hd1_surj]
      exact isClosed_univ
    have hd1_unit : IsUnit (d₁ ∘L d₁.adjoint) := by
      have h := (isUnit_adjoint_comp_self_iff d₁.adjoint).mpr ⟨hd1_adj_inj, hd1_adj_closed⟩
      rwa [adjoint_adjoint] at h
    have hprod_unit : IsUnit (α ∘L α.adjoint) := by
      rw [hprod, isUnit_blockOp_diag_iff]
      exact ⟨hd1_unit, hd0_unit⟩
    have hα_inj : Function.Injective α := by
      rw [hinj_iff, ← hrk, ← orthogonal_range, Submodule.inf_orthogonal_eq_bot]
    obtain ⟨v, hv⟩ := hprod_unit
    let R : WithLp 2 (K × K) →L[ℂ] WithLp 2 (K × K) := α.adjoint ∘L (↑v⁻¹ : _)
    have hR_right : α ∘L R = 1 := by
      rw [← comp_assoc, ← hv, ← mul_def, v.mul_inv]
    have hR_left : R ∘L α = 1 := by
      ext x
      apply hα_inj
      calc α (R (α x)) = (α ∘L R) (α x) := rfl
        _ = α x := by rw [hR_right, one_apply_eq_self]
        _ = α ((1 : _ →L[ℂ] _) x) := rfl
    exact isUnit_iff_exists.mpr
      ⟨R, by simpa [mul_def] using hR_right, by simpa [mul_def] using hR_left⟩

/-- Single-operator resolvent exactness `0 → K → K → 0`: `T - zI` is invertible iff it is
injective and surjective. -/
theorem isUnit_iff_exact_single (T : K →L[ℂ] K) (z : ℂ) :
    IsUnit (T - z • (1 : K →L[ℂ] K)) ↔
      Function.Injective (T - z • (1 : K →L[ℂ] K)) ∧
        Function.Surjective (T - z • (1 : K →L[ℂ] K)) :=
  isUnit_iff_bijective

omit [CompleteSpace K] in
/-- Exactness of the Koszul complex when the first operator `S₁` is a unit commuting with `S₂`. -/
theorem isKoszulExact_of_isUnit_left (S₁ S₂ : K →L[ℂ] K) (hcomm : S₁ ∘L S₂ = S₂ ∘L S₁)
    (hS₁ : IsUnit S₁) : IsKoszulExact S₁ S₂ := by
  obtain ⟨u, rfl⟩ := hS₁
  have hinv_apply : ∀ y : K, (↑u⁻¹ : K →L[ℂ] K) ((u : K →L[ℂ] K) y) = y := fun y ↦ by
    have h := DFunLike.congr_fun u.inv_mul y
    change (↑u⁻¹ : K →L[ℂ] K) ((u : K →L[ℂ] K) y) = y at h
    exact h
  have hmul_apply : ∀ y : K, (u : K →L[ℂ] K) ((↑u⁻¹ : K →L[ℂ] K) y) = y := fun y ↦ by
    have h := DFunLike.congr_fun u.mul_inv y
    change (u : K →L[ℂ] K) ((↑u⁻¹ : K →L[ℂ] K) y) = y at h
    exact h
  have hS₂u : S₂ ∘L (↑u⁻¹ : K →L[ℂ] K) = (↑u⁻¹ : K →L[ℂ] K) ∘L S₂ := by
    ext x
    have hc : (u : K →L[ℂ] K) (S₂ ((↑u⁻¹ : K →L[ℂ] K) x)) = S₂ x := by
      simpa [comp_apply, hmul_apply x] using DFunLike.congr_fun hcomm ((↑u⁻¹ : K →L[ℂ] K) x)
    exact (hinv_apply _).symm.trans (congrArg (↑u⁻¹ : K →L[ℂ] K) hc)
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have hsnd := congrArg (fun p : WithLp 2 (K × K) ↦ p.snd) hxy
    simp only [koszulD0_apply, WithLp.toLp_snd] at hsnd
    have h1 := congrArg (↑u⁻¹ : K →L[ℂ] K) hsnd
    simpa [hinv_apply] using h1
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (DFunLike.congr_fun (koszulD1_comp_koszulD0 (u : K →L[ℂ] K) S₂
        hcomm) x)
    · intro p hp
      have hp' : (u : K →L[ℂ] K) p.fst + S₂ p.snd = 0 := LinearMap.mem_ker.mp hp
      refine ⟨(↑u⁻¹ : K →L[ℂ] K) p.snd, ?_⟩
      change koszulD0 (u : K →L[ℂ] K) S₂ ((↑u⁻¹ : K →L[ℂ] K) p.snd) = p
      rw [koszulD0_apply]
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · have hfst : p.fst = -((↑u⁻¹ : K →L[ℂ] K) (S₂ p.snd)) := by
          have h1 := congrArg (↑u⁻¹ : K →L[ℂ] K) hp'
          rw [map_add, map_zero, hinv_apply, add_eq_zero_iff_eq_neg] at h1
          exact h1
        have hS2u_apply : S₂ ((↑u⁻¹ : K →L[ℂ] K) p.snd) = (↑u⁻¹ : K →L[ℂ] K) (S₂ p.snd) :=
          DFunLike.congr_fun hS₂u p.snd
        change -(S₂ ((↑u⁻¹ : K →L[ℂ] K) p.snd)) = p.fst
        rw [hfst, hS2u_apply]
      · change (u : K →L[ℂ] K) ((↑u⁻¹ : K →L[ℂ] K) p.snd) = p.snd
        exact hmul_apply p.snd
  · intro y
    refine ⟨WithLp.toLp 2 ((↑u⁻¹ : K →L[ℂ] K) y, 0), ?_⟩
    change koszulD1 (u : K →L[ℂ] K) S₂ (WithLp.toLp 2 ((↑u⁻¹ : K →L[ℂ] K) y, 0)) = y
    simp [koszulD1_apply, hmul_apply]

omit [CompleteSpace K] in
/-- Exactness of the Koszul complex when the second operator `S₂` is a unit commuting with `S₁`. -/
theorem isKoszulExact_of_isUnit_right (S₁ S₂ : K →L[ℂ] K) (hcomm : S₁ ∘L S₂ = S₂ ∘L S₁)
    (hS₂ : IsUnit S₂) : IsKoszulExact S₁ S₂ := by
  obtain ⟨u, rfl⟩ := hS₂
  have hinv_apply : ∀ y : K, (↑u⁻¹ : K →L[ℂ] K) ((u : K →L[ℂ] K) y) = y := fun y ↦ by
    have h := DFunLike.congr_fun u.inv_mul y
    change (↑u⁻¹ : K →L[ℂ] K) ((u : K →L[ℂ] K) y) = y at h
    exact h
  have hmul_apply : ∀ y : K, (u : K →L[ℂ] K) ((↑u⁻¹ : K →L[ℂ] K) y) = y := fun y ↦ by
    have h := DFunLike.congr_fun u.mul_inv y
    change (u : K →L[ℂ] K) ((↑u⁻¹ : K →L[ℂ] K) y) = y at h
    exact h
  have hS₁u : S₁ ∘L (↑u⁻¹ : K →L[ℂ] K) = (↑u⁻¹ : K →L[ℂ] K) ∘L S₁ := by
    ext x
    have hc : (u : K →L[ℂ] K) (S₁ ((↑u⁻¹ : K →L[ℂ] K) x)) = S₁ x := by
      simpa [comp_apply, hmul_apply x] using (DFunLike.congr_fun hcomm ((↑u⁻¹ : K →L[ℂ] K) x)).symm
    exact (hinv_apply _).symm.trans (congrArg (↑u⁻¹ : K →L[ℂ] K) hc)
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have hfst := congrArg (fun p : WithLp 2 (K × K) ↦ p.fst) hxy
    simp only [koszulD0_apply, WithLp.toLp_fst, neg_inj] at hfst
    have h1 := congrArg (↑u⁻¹ : K →L[ℂ] K) hfst
    simpa [hinv_apply] using h1
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (DFunLike.congr_fun (koszulD1_comp_koszulD0 S₁ (u : K →L[ℂ] K)
        hcomm) x)
    · intro p hp
      have hp' : S₁ p.fst + (u : K →L[ℂ] K) p.snd = 0 := LinearMap.mem_ker.mp hp
      refine ⟨-((↑u⁻¹ : K →L[ℂ] K) p.fst), ?_⟩
      change koszulD0 S₁ (u : K →L[ℂ] K) (-((↑u⁻¹ : K →L[ℂ] K) p.fst)) = p
      rw [map_neg, koszulD0_apply]
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · change -(-((u : K →L[ℂ] K) ((↑u⁻¹ : K →L[ℂ] K) p.fst))) = p.fst
        rw [neg_neg, hmul_apply p.fst]
      · have hsnd : p.snd = -((↑u⁻¹ : K →L[ℂ] K) (S₁ p.fst)) := by
          have h1 := congrArg (↑u⁻¹ : K →L[ℂ] K) hp'
          rw [map_add, map_zero, hinv_apply, add_comm, add_eq_zero_iff_eq_neg] at h1
          exact h1
        have hS1u_apply : S₁ ((↑u⁻¹ : K →L[ℂ] K) p.fst) = (↑u⁻¹ : K →L[ℂ] K) (S₁ p.fst) :=
          DFunLike.congr_fun hS₁u p.fst
        change -(S₁ ((↑u⁻¹ : K →L[ℂ] K) p.fst)) = p.snd
        rw [hS1u_apply, hsnd]
  · intro y
    refine ⟨WithLp.toLp 2 (0, (↑u⁻¹ : K →L[ℂ] K) y), ?_⟩
    change koszulD1 S₁ (u : K →L[ℂ] K) (WithLp.toLp 2 (0, (↑u⁻¹ : K →L[ℂ] K) y)) = y
    simp [koszulD1_apply, hmul_apply]

omit [CompleteSpace K] in
/-- Injectivity of the first Koszul differential `d₀` rules out common nontrivial kernel vectors.
-/
theorem eq_zero_of_koszulD0_injective (S₁ S₂ : K →L[ℂ] K)
    (hinj : Function.Injective (koszulD0 S₁ S₂)) {x : K} (h₁ : S₁ x = 0) (h₂ : S₂ x = 0) :
    x = 0 := by
  apply hinj
  rw [koszulD0_apply, koszulD0_apply, h₁, h₂, map_zero, map_zero, neg_zero]

end VasilescuComplex

/-! ### Taylor Joint Spectrum for Complex Pairs and Its Boundedness -/

section ComplexJointSpectrum

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
private lemma commute_sub_smul (T₁ T₂ : K →L[ℂ] K) (hcomm : T₁ ∘L T₂ = T₂ ∘L T₁) (μ₁ μ₂ : ℂ) :
    (μ₁ • (1 : K →L[ℂ] K) - T₁) ∘L (μ₂ • (1 : K →L[ℂ] K) - T₂) =
      (μ₂ • (1 : K →L[ℂ] K) - T₂) ∘L (μ₁ • (1 : K →L[ℂ] K) - T₁) := by
  ext x
  have hc := DFunLike.congr_fun hcomm x
  simp only [comp_apply, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
    smul_sub, smul_comm μ₁ μ₂ x] at hc ⊢
  rw [hc]; abel

/-- Taylor joint spectrum `σ(T₁, T₂)` of a complex operator pair `(T₁, T₂)` on `K`:
`μ = (μ₁, μ₂) ∈ σ(T₁, T₂)` iff the Vasilescu block `[[μ₁ I - T₁, μ₂ I - T₂], ...]` is not
invertible. -/
def complexJointSpectrum (T₁ T₂ : K →L[ℂ] K) : Set (ℂ × ℂ) :=
  { μ | ¬IsUnit (vasilescuBlock (μ.1 • 1 - T₁) (μ.2 • 1 - T₂)) }

/-- Membership characterization of `complexJointSpectrum`. -/
theorem mem_complexJointSpectrum_iff (T₁ T₂ : K →L[ℂ] K) (μ : ℂ × ℂ) :
    μ ∈ complexJointSpectrum T₁ T₂ ↔
      ¬IsUnit (vasilescuBlock (μ.1 • 1 - T₁) (μ.2 • 1 - T₂)) := Iff.rfl

/-- Characterization of `complexJointSpectrum` via Koszul exactness for commuting pairs. -/
theorem mem_complexJointSpectrum_iff_not_isKoszulExact (T₁ T₂ : K →L[ℂ] K)
    (hcomm : T₁ ∘L T₂ = T₂ ∘L T₁) (μ : ℂ × ℂ) :
    μ ∈ complexJointSpectrum T₁ T₂ ↔ ¬IsKoszulExact (μ.1 • 1 - T₁) (μ.2 • 1 - T₂) := by
  rw [mem_complexJointSpectrum_iff,
    isUnit_vasilescuBlock_iff _ _ (commute_sub_smul T₁ T₂ hcomm _ _)]

/-- For commuting `T₁, T₂`, `σ(T₁, T₂) ⊆ σ(T₁) ×ˢ σ(T₂)`. -/
theorem complexJointSpectrum_subset_spectrum_prod (T₁ T₂ : K →L[ℂ] K)
    (hcomm : T₁ ∘L T₂ = T₂ ∘L T₁) :
    complexJointSpectrum T₁ T₂ ⊆ spectrum ℂ T₁ ×ˢ spectrum ℂ T₂ := by
  intro μ hμ
  rw [mem_complexJointSpectrum_iff_not_isKoszulExact T₁ T₂ hcomm] at hμ
  have hshift := commute_sub_smul T₁ T₂ hcomm μ.1 μ.2
  refine ⟨?_, ?_⟩
  · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro h1
    exact hμ (isKoszulExact_of_isUnit_left _ _ hshift h1)
  · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro h2
    exact hμ (isKoszulExact_of_isUnit_right _ _ hshift h2)

/-- Boundedness of the complex Taylor joint spectrum `σ(T₁, T₂)` for any commuting pair. -/
theorem isBounded_complexJointSpectrum (T₁ T₂ : K →L[ℂ] K) (hcomm : T₁ ∘L T₂ = T₂ ∘L T₁) :
    Bornology.IsBounded (complexJointSpectrum T₁ T₂) :=
  ((spectrum.isCompact T₁).isBounded.prod (spectrum.isCompact T₂).isBounded).subset
    (complexJointSpectrum_subset_spectrum_prod T₁ T₂ hcomm)

/-- Complex joint approximate point spectrum `σ_ap(T₁, T₂)` (`∃ x_n, ‖x_n‖ = 1` with
`‖(T₁ - μ₁ I) x_n‖ → 0` and `‖(T₂ - μ₂ I) x_n‖ → 0`). -/
def complexJointApproxPointSpectrum (T₁ T₂ : K →L[ℂ] K) : Set (ℂ × ℂ) :=
  { μ | ∃ x : ℕ → K, (∀ n, ‖x n‖ = 1) ∧
    Filter.Tendsto (fun n ↦ ‖(T₁ - μ.1 • (1 : K →L[ℂ] K)) (x n)‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n ↦ ‖(T₂ - μ.2 • (1 : K →L[ℂ] K)) (x n)‖) Filter.atTop (nhds 0) }

omit [CompleteSpace K] in
/-- Membership characterization of `complexJointApproxPointSpectrum`. -/
theorem mem_complexJointApproxPointSpectrum_iff (T₁ T₂ : K →L[ℂ] K) (μ : ℂ × ℂ) :
    μ ∈ complexJointApproxPointSpectrum T₁ T₂ ↔
      ∃ x : ℕ → K, (∀ n, ‖x n‖ = 1) ∧
        Filter.Tendsto (fun n ↦ ‖(T₁ - μ.1 • (1 : K →L[ℂ] K)) (x n)‖) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n ↦ ‖(T₂ - μ.2 • (1 : K →L[ℂ] K)) (x n)‖) Filter.atTop (nhds 0) :=
  Iff.rfl

omit [CompleteSpace K] in
/-- Every element of `σ_ap(T₁, T₂)` satisfies `‖μ₁‖ ≤ ‖T₁‖` and `‖μ₂‖ ≤ ‖T₂‖`. -/
theorem complexJointApproxPointSpectrum_subset_closedBall (T₁ T₂ : K →L[ℂ] K) :
    complexJointApproxPointSpectrum T₁ T₂ ⊆
      Metric.closedBall (0 : ℂ) ‖T₁‖ ×ˢ Metric.closedBall (0 : ℂ) ‖T₂‖ := by
  rintro ⟨μ₁, μ₂⟩ ⟨x, hxnorm, ht1, ht2⟩
  have hle : ∀ (T : K →L[ℂ] K) (z : ℂ),
      Filter.Tendsto (fun n ↦ ‖(T - z • (1 : K →L[ℂ] K)) (x n)‖) Filter.atTop (nhds 0) →
      ‖z‖ ≤ ‖T‖ := by
    intro T z ht
    by_contra hgt
    push Not at hgt
    have hgap : 0 < ‖z‖ - ‖T‖ := sub_pos.mpr hgt
    have hev : ∀ᶠ n in Filter.atTop, ‖(T - z • (1 : K →L[ℂ] K)) (x n)‖ < ‖z‖ - ‖T‖ :=
      ht.eventually (gt_mem_nhds hgap)
    obtain ⟨n, hn⟩ := hev.exists
    have hlow : ‖z‖ - ‖T‖ ≤ ‖(T - z • (1 : K →L[ℂ] K)) (x n)‖ := by
      have h1 : ‖z‖ = ‖z • (x n)‖ := by rw [norm_smul, hxnorm n, mul_one]
      have h2 : ‖T (x n)‖ ≤ ‖T‖ := by simpa [hxnorm n] using T.le_opNorm (x n)
      have h3 : ‖z • (x n)‖ - ‖T (x n)‖ ≤ ‖(T - z • (1 : K →L[ℂ] K)) (x n)‖ := by
        calc ‖z • (x n)‖ - ‖T (x n)‖
            ≤ ‖z • (x n) - T (x n)‖ := norm_sub_norm_le _ _
          _ = ‖-(z • (x n) - T (x n))‖ := (norm_neg _).symm
          _ = ‖(T - z • (1 : K →L[ℂ] K)) (x n)‖ := by
              congr 1; simp only [sub_apply, smul_apply, one_apply_eq_self]; abel
      linarith
    linarith
  exact ⟨mem_closedBall_zero_iff.mpr (hle T₁ μ₁ ht1),
    mem_closedBall_zero_iff.mpr (hle T₂ μ₂ ht2)⟩

omit [CompleteSpace K] in
/-- Boundedness of the complex joint approximate point spectrum `σ_ap(T₁, T₂)`. -/
theorem isBounded_complexJointApproxPointSpectrum (T₁ T₂ : K →L[ℂ] K) :
    Bornology.IsBounded (complexJointApproxPointSpectrum T₁ T₂) :=
  (Metric.isBounded_closedBall.prod Metric.isBounded_closedBall).subset
    (complexJointApproxPointSpectrum_subset_closedBall T₁ T₂)

/-- Complex joint point spectrum `σ_p(T₁, T₂)` (`∃ x ≠ 0, T₁ x = μ₁ x ∧ T₂ x = μ₂ x`). -/
def complexJointPointSpectrum (T₁ T₂ : K →L[ℂ] K) : Set (ℂ × ℂ) :=
  { μ | ∃ x : K, x ≠ 0 ∧ T₁ x = μ.1 • x ∧ T₂ x = μ.2 • x }

omit [CompleteSpace K] in
/-- Membership characterization of `complexJointPointSpectrum`. -/
theorem mem_complexJointPointSpectrum_iff (T₁ T₂ : K →L[ℂ] K) (μ : ℂ × ℂ) :
    μ ∈ complexJointPointSpectrum T₁ T₂ ↔
      ∃ x : K, x ≠ 0 ∧ T₁ x = μ.1 • x ∧ T₂ x = μ.2 • x := Iff.rfl

omit [CompleteSpace K] in
/-- Inclusion `σ_p(T₁, T₂) ⊆ σ_ap(T₁, T₂)`. -/
theorem complexJointPointSpectrum_subset_approx (T₁ T₂ : K →L[ℂ] K) :
    complexJointPointSpectrum T₁ T₂ ⊆ complexJointApproxPointSpectrum T₁ T₂ := by
  rintro ⟨μ₁, μ₂⟩ ⟨x, hx0, h1, h2⟩
  let u : K := (‖x‖⁻¹ : ℂ) • x
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hx0
  have hu1 : (T₁ - μ₁ • (1 : K →L[ℂ] K)) u = 0 := by
    simp only [u, sub_apply, smul_apply, one_apply_eq_self, map_smul, h1, sub_self, smul_zero]
  have hu2 : (T₂ - μ₂ • (1 : K →L[ℂ] K)) u = 0 := by
    simp only [u, sub_apply, smul_apply, one_apply_eq_self, map_smul, h2, sub_self, smul_zero]
  exact ⟨fun _ ↦ u, fun _ ↦ hu, by simp [hu1], by simp [hu2]⟩

/-- Complex joint residual spectrum `σ_r(T₁, T₂)` under Dash's (1973) convention:
`{ μ | (star μ.1, star μ.2) ∈ σ_p(T₁*, T₂*) } \ σ_p(T₁, T₂)`. -/
def complexJointResidualSpectrum (T₁ T₂ : K →L[ℂ] K) : Set (ℂ × ℂ) :=
  { μ | (star μ.1, star μ.2) ∈ complexJointPointSpectrum T₁.adjoint T₂.adjoint } \
    complexJointPointSpectrum T₁ T₂

/-- Membership characterization of `complexJointResidualSpectrum`. -/
theorem mem_complexJointResidualSpectrum_iff (T₁ T₂ : K →L[ℂ] K) (μ : ℂ × ℂ) :
    μ ∈ complexJointResidualSpectrum T₁ T₂ ↔
      (star μ.1, star μ.2) ∈ complexJointPointSpectrum T₁.adjoint T₂.adjoint ∧
        μ ∉ complexJointPointSpectrum T₁ T₂ := Iff.rfl

private lemma orthogonal_topologicalClosure_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (M : Submodule ℂ E) :
    M.topologicalClosureᗮ = Mᗮ := by
  apply le_antisymm
  · intro y hy x hx
    exact (Submodule.mem_orthogonal _ _).mp hy x (M.le_topologicalClosure hx)
  · intro y hy x hx
    have hclosed : IsClosed { z : E | ⟪z, y⟫_ℂ = 0 } :=
      isClosed_singleton.preimage (continuous_id.inner continuous_const)
    have hsub : (M : Set E) ⊆ { z : E | ⟪z, y⟫_ℂ = 0 } := fun z hz ↦
      (Submodule.mem_orthogonal M y).mp hy z hz
    have hcl : closure (M : Set E) ⊆ { z : E | ⟪z, y⟫_ℂ = 0 } := closure_minimal hsub hclosed
    exact hcl (show x ∈ closure (M : Set E) from hx)

/-- On any complex Hilbert space, the joint range `A₁(K) + A₂(K)` fails to be dense iff
`A₁*` and `A₂*` share a nonzero common kernel vector. -/
theorem not_topologicalClosure_range_sup_eq_top_iff (A₁ A₂ : K →L[ℂ] K) :
    (LinearMap.range A₁.toLinearMap ⊔ LinearMap.range A₂.toLinearMap).topologicalClosure ≠ ⊤ ↔
      ∃ y : K, y ≠ 0 ∧ A₁.adjoint y = 0 ∧ A₂.adjoint y = 0 := by
  let M : Submodule ℂ K := LinearMap.range A₁.toLinearMap ⊔ LinearMap.range A₂.toLinearMap
  have hMorth : Mᗮ =
      LinearMap.ker A₁.adjoint.toLinearMap ⊓ LinearMap.ker A₂.adjoint.toLinearMap := by
    ext y
    simp only [M, Submodule.mem_orthogonal, Submodule.mem_sup, Submodule.mem_inf,
      LinearMap.mem_ker]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rw [← LinearMap.mem_ker, ← orthogonal_range]
        intro u hu; exact h u ⟨u, hu, 0, Submodule.zero_mem _, add_zero u⟩
      · rw [← LinearMap.mem_ker, ← orthogonal_range]
        intro v hv; exact h v ⟨0, Submodule.zero_mem _, v, hv, zero_add v⟩
    · rintro ⟨h1, h2⟩ z ⟨u, hu, v, hv, rfl⟩
      rw [← LinearMap.mem_ker, ← orthogonal_range] at h1 h2
      rw [inner_add_left, h1 u hu, h2 v hv, add_zero]
  have htop_iff : M.topologicalClosure = ⊤ ↔ Mᗮ = ⊥ := by
    constructor
    · intro h
      rw [← orthogonal_topologicalClosure_eq M, h, Submodule.top_orthogonal_eq_bot]
    · intro h
      have : CompleteSpace M.topologicalClosure := M.isClosed_topologicalClosure.completeSpace_coe
      have h1 : M.topologicalClosureᗮ = ⊥ := by rwa [orthogonal_topologicalClosure_eq]
      rw [← M.topologicalClosure.orthogonal_orthogonal, h1, Submodule.bot_orthogonal_eq_top]
  change M.topologicalClosure ≠ ⊤ ↔ _
  rw [ne_eq, not_iff_not.mpr htop_iff, hMorth, Submodule.eq_bot_iff, not_forall]
  simp only [Submodule.mem_inf, LinearMap.mem_ker, not_imp]
  exact ⟨fun ⟨y, ⟨h1, h2⟩, hy0⟩ ↦ ⟨y, hy0, h1, h2⟩, fun ⟨y, hy0, h1, h2⟩ ↦ ⟨y, ⟨h1, h2⟩, hy0⟩⟩

/-- Dash's (1973) residual spectrum equivalence on a complex Hilbert space:
`μ ∈ σ_r(T₁, T₂)` iff the joint range `(T₁ - μ₁ I)(K) + (T₂ - μ₂ I)(K)` is not dense in `K` and
`μ ∉ σ_p(T₁, T₂)`. -/
theorem mem_complexJointResidualSpectrum_iff_not_dense_range (T₁ T₂ : K →L[ℂ] K) (μ : ℂ × ℂ) :
    μ ∈ complexJointResidualSpectrum T₁ T₂ ↔
      (LinearMap.range (T₁ - μ.1 • (1 : K →L[ℂ] K)).toLinearMap ⊔
        LinearMap.range (T₂ - μ.2 • (1 : K →L[ℂ] K)).toLinearMap).topologicalClosure ≠ ⊤ ∧
      μ ∉ complexJointPointSpectrum T₁ T₂ := by
  have hadj : ∀ (T : K →L[ℂ] K) (z : ℂ),
      (T - z • (1 : K →L[ℂ] K)).adjoint = T.adjoint - star z • (1 : K →L[ℂ] K) := by
    intro T z
    ext x
    apply ext_inner_left ℂ
    intro u
    simp only [adjoint_inner_right, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, starRingEnd_apply]
  rw [mem_complexJointResidualSpectrum_iff, not_topologicalClosure_range_sup_eq_top_iff,
    mem_complexJointPointSpectrum_iff]
  refine and_congr_left fun _ ↦ ?_
  simp only [hadj, sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero]

end ComplexJointSpectrum

end Papers.arxiv_2409_09038

end
