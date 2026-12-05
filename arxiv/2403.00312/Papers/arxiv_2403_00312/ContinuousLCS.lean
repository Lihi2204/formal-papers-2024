module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğul Esen, Ayten Gezici, Hasan Gümral,
   "Discrete Dynamics on Locally Conformal Framework", arXiv:2403.00312 (v1),
   https://arxiv.org/abs/2403.00312. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_00312/README.md.
-/

public import PaperLib.Geometry.Manifold.CartanCalculus
public import PaperLib.Geometry.Symplectic.LocallyConformal
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Geometry.Manifold.DeRham.Witten
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Volume

import PaperLib.Geometry.HamiltonianCircle.CartanCohomology
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Symplectic.Cotangent.Liouville
import TauCeti.Geometry.Symplectic.Manifold.Opens

/-!
# Locally Conformally Symplectic Geometry and Continuous LCS Hamiltonian Dynamics

Formalization of Section 2.1 of Oğul Esen, Ayten Gezici, and Hasan Gümral,
*Discrete Dynamics on Locally Conformal Framework* (`arXiv:2403.00312v1`), built on canonical
`TauCeti` and `PaperLib` smooth differential forms, cotangent bundles, and locally conformal
symplectic (LCS) geometry under standard Lean axioms.

## Main results

1. **LCS volume form**: `lcsVolumeForm`, wedge-power formula, and
   nondegeneracy characterization.
2. **Local-to-global conformal gluing**: exact local
   characterization, open-cover gluing (`isLocallyConformalSymplectic_of_openCover`), and overlap
   compatibility (`conformalGluing_overlap_eq`).
3. **Cotangent bundle LCS structures, momentum rescaling & Darboux coordinates**
   (`\label{varphi}`, and Section 2.1 diagram): `cotangentLeeForm`, `cotangentTwistedForm`,
   `conformalCotangentRescale`, `localCotangentLCSDiagram_commutes`, `lcsTwistCoeff`, and
   `eval₂_darbouxTwistedForm` / `eval₂_darbouxTwistedForm_half`.
4. **LCS Hamiltonian dynamics & repaired divergence** (`\label{geohamalpha}`, repaired
   `\label{div-xi-H}`): `IsLCSHamiltonianVectorField`, conformal gluing, Darboux coordinate and
   curve ODEs, intrinsic Lie derivative (`lieDeriv_lcsVolumeForm_of_isLCSHamiltonian`) with
   repaired factor `n`, Euclidean divergence (`darbouxLCSHamiltonianField_div_eq`), and concrete
   counterexample (`counterexample_div_ne_half`) refuting the factor `n / 2` in `\label{div-xi-H}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00312

open Bundle TauCeti TopologicalSpace
open scoped ContDiff Manifold

/-! ### Section 1: LCS Volume Form -/

section LCSVolumeForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The **LCS volume form** of a smooth two-form `σ` in dimension `2n`:
`((-1)^(n(n-1)/2) / n!) • σ ∧ ⋯ ∧ σ`. -/
def lcsVolumeForm (σ : SmoothTwoForm I M) (n : ℕ) : SmoothForm I M ℝ (2 * n) :=
  ((-1 : ℝ) ^ (n * (n - 1) / 2)) • σ.volumeForm n

/-- Defining formula for `lcsVolumeForm`. -/
theorem lcsVolumeForm_def (σ : SmoothTwoForm I M) (n : ℕ) :
    lcsVolumeForm σ n = ((-1 : ℝ) ^ (n * (n - 1) / 2)) • σ.volumeForm n := by
  rfl

private theorem volumeForm_eq_smul_wedgePow (σ : SmoothTwoForm I M) (n : ℕ) :
    σ.volumeForm n = ((n.factorial : ℝ)⁻¹) • σ.wedgePow n := by
  apply Subtype.ext; funext x
  rw [SmoothTwoForm.volumeForm_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    SmoothForm.wedgePow_apply]

/-- Expressing `lcsVolumeForm` directly as a scalar multiple of the `n`-th wedge power. -/
theorem lcsVolumeForm_eq_smul_wedgePow (σ : SmoothTwoForm I M) (n : ℕ) :
    lcsVolumeForm σ n =
      (((-1 : ℝ) ^ (n * (n - 1) / 2)) / (n.factorial : ℝ)) • σ.wedgePow n := by
  rw [lcsVolumeForm_def, volumeForm_eq_smul_wedgePow, smul_smul, div_eq_mul_inv]

/-- Pointwise evaluation of `lcsVolumeForm`. -/
@[simp]
theorem lcsVolumeForm_apply (σ : SmoothTwoForm I M) (n : ℕ) (x : M) :
    (lcsVolumeForm σ n).1 x =
      (((-1 : ℝ) ^ (n * (n - 1) / 2)) / (n.factorial : ℝ)) • (σ.1 x).wedgePow n := by
  rw [lcsVolumeForm_eq_smul_wedgePow, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    SmoothForm.wedgePow_apply]

/-- On a `2n`-dimensional manifold, `σ` is nondegenerate iff `lcsVolumeForm σ n` never vanishes. -/
theorem isNondegenerate_iff_lcsVolumeForm_apply_ne_zero [FiniteDimensional ℝ E]
    (σ : SmoothTwoForm I M) {n : ℕ} (hn : Module.finrank ℝ E = 2 * n) :
    σ.IsNondegenerate ↔ ∀ x, (lcsVolumeForm σ n).1 x ≠ 0 := by
  rw [SmoothTwoForm.isNondegenerate_iff_volumeForm_apply_ne_zero hn]
  refine forall_congr' fun x ↦ ?_
  rw [lcsVolumeForm_def, SmoothForm.smul_toRoughForm, Pi.smul_apply, smul_ne_zero_iff]
  simp [pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)]

end LCSVolumeForm

/-! ### Section 2: Local-to-Global Conformal Gluing of LCS Structures -/

section LocalGlobalGluing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- If `Ω_α` is closed, then `e^{σ_α} Ω_α` is `d_{dσ_α}`-closed. -/
theorem lichnerowiczDeriv_expSMulEquiv_eq_zero_of_isClosed (σ_α : C^∞⟮I, M; ℝ⟯)
    {Ω_α : SmoothTwoForm I M} (hΩ : Ω_α.IsClosed) :
    SmoothForm.lichnerowiczDerivₗ (mextDerivₗ I 0 (SmoothForm.ofFunction σ_α)) 2
        (expSMulEquiv 2 σ_α 1 Ω_α) = 0 := by
  rw [SmoothForm.lichnerowiczDerivₗ_mextDeriv_eq_zero_iff_isClosed, ← expSMulEquiv_symm (t := 1),
    LinearEquiv.symm_apply_apply]
  exact hΩ

/-- Exterior derivative identity `d(e^{σ_α} Ω_α) = dσ_α ∧ (e^{σ_α} Ω_α)` for closed `Ω_α`. -/
theorem mextDeriv_expSMulEquiv_eq_wedge_of_isClosed (σ_α : C^∞⟮I, M; ℝ⟯)
    {Ω_α : SmoothTwoForm I M} (hΩ : Ω_α.IsClosed) :
    mextDerivₗ I 2 (expSMulEquiv 2 σ_α 1 Ω_α) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 1 + 2 = 2 + 1 by omega)
        (SmoothForm.wedge (mextDerivₗ I 0 (SmoothForm.ofFunction σ_α))
          (expSMulEquiv 2 σ_α 1 Ω_α)) := by
  have h0 := lichnerowiczDeriv_expSMulEquiv_eq_zero_of_isClosed σ_α hΩ
  rwa [SmoothForm.lichnerowiczDerivₗ_def, sub_eq_zero] at h0

/-- Local conformal characterization: `(dσ_α, e^{σ_α} Ω_α)` is LCS iff `Ω_α` is symplectic. -/
theorem isLocallyConformalSymplectic_expSMulEquiv_iff (σ_α : C^∞⟮I, M; ℝ⟯)
    (Ω_α : SmoothTwoForm I M) :
    SmoothTwoForm.IsLocallyConformalSymplectic
        (mextDerivₗ I 0 (SmoothForm.ofFunction σ_α)) (expSMulEquiv 2 σ_α 1 Ω_α) ↔
      Ω_α.IsSymplectic := by
  rw [SmoothTwoForm.isLocallyConformalSymplectic_mextDeriv_iff, ← expSMulEquiv_symm (t := 1),
    LinearEquiv.symm_apply_apply]

private theorem mpullback_lichnerowiczDerivₗ {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] (f : N → M) (hf : ContMDiff J I ∞ f)
    (η : SmoothForm I M ℝ 1) {k : ℕ} (α : SmoothForm I M ℝ k) :
    SmoothForm.mpullback f hf (SmoothForm.lichnerowiczDerivₗ η k α) =
      SmoothForm.lichnerowiczDerivₗ (SmoothForm.mpullback f hf η) k
        (SmoothForm.mpullback f hf α) := by
  rw [SmoothForm.lichnerowiczDerivₗ_def, SmoothForm.lichnerowiczDerivₗ_def, map_sub,
    ← SmoothForm.mextDerivₗ_mpullback, SmoothForm.mpullback_cast, SmoothForm.mpullback_wedge]

private theorem eq_zero_at_of_mpullback_subtype_val_eq_zero {k : ℕ}
    {φ : SmoothForm I M ℝ k} {U : Opens M} {x : M} (hx : x ∈ U)
    (h : (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val φ).1 ⟨x, hx⟩ = 0) :
    φ.1 x = 0 := by
  ext v
  let y : U := ⟨x, hx⟩
  let e := Manifold.tangentSpaceOpenEquiv (I := I) y
  have hv := congrArg
    (fun (α : TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) ↦ α fun i ↦ e.symm (v i)) h
  rw [SmoothForm.mpullback_apply] at hv
  have hmf (i : Fin k) : mfderiv I I (Subtype.val : U → M) y (e.symm (v i)) = v i := by
    rw [Manifold.mfderiv_subtype_val]; exact e.apply_symm_apply (v i)
  change (φ.1 x) (fun i ↦ mfderiv I I (Subtype.val : U → M) y (e.symm (v i))) = 0 at hv
  simp_rw [hmf] at hv
  exact hv

/-- **Open-cover conformal gluing of LCS structures**: if `Ω` restricts to `e^{σ α} Ωloc α` and
`φ` restricts to `d(σ α)` on every chart `U α` of an open cover with symplectic `Ωloc α`, then
`(φ, Ω)` is a global LCS structure on `M`. -/
theorem isLocallyConformalSymplectic_of_openCover {ι : Type*}
    (U : ι → Opens M) (hcover : ∀ x : M, ∃ α, x ∈ U α)
    (σ : (α : ι) → C^∞⟮I, U α; ℝ⟯) (Ωloc : (α : ι) → SmoothTwoForm I (U α))
    (hSymp : ∀ α, (Ωloc α).IsSymplectic)
    (Ω : SmoothTwoForm I M) (φ : SmoothForm I M ℝ 1)
    (hΩ : ∀ α, SmoothForm.mpullback (Subtype.val : U α → M) contMDiff_subtype_val Ω =
      expSMulEquiv 2 (σ α) 1 (Ωloc α))
    (hφ : ∀ α, SmoothForm.mpullback (Subtype.val : U α → M) contMDiff_subtype_val φ =
      mextDerivₗ I 0 (SmoothForm.ofFunction (σ α))) :
    SmoothTwoForm.IsLocallyConformalSymplectic φ Ω := by
  have hloc (α : ι) :
      SmoothTwoForm.IsLocallyConformalSymplectic
        (SmoothForm.mpullback (Subtype.val : U α → M) contMDiff_subtype_val φ)
        (SmoothForm.mpullback (Subtype.val : U α → M) contMDiff_subtype_val Ω) := by
    rw [hφ α, hΩ α, isLocallyConformalSymplectic_expSMulEquiv_iff]; exact hSymp α
  refine ⟨?_, ?_, ?_⟩
  · rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
    apply Subtype.ext; funext x; obtain ⟨α, hx⟩ := hcover x
    refine eq_zero_at_of_mpullback_subtype_val_eq_zero hx ?_
    rw [← SmoothForm.mextDerivₗ_mpullback,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp (hloc α).isClosed_leeForm]; rfl
  · rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro x v hv; obtain ⟨α, hx⟩ := hcover x
    let y : U α := ⟨x, hx⟩; let e := Manifold.tangentSpaceOpenEquiv (I := I) y
    have hev : e.symm v = 0 :=
      (SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp (hloc α).isNondegenerate) y (e.symm v)
        fun w ↦ by
          rw [SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val,
            ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
          exact hv (e w)
    simpa [hev] using (e.apply_symm_apply v).symm
  · apply Subtype.ext; funext x; obtain ⟨α, hx⟩ := hcover x
    refine eq_zero_at_of_mpullback_subtype_val_eq_zero hx ?_
    rw [mpullback_lichnerowiczDerivₗ, (hloc α).lichnerowiczDeriv_eq_zero]; rfl

/-- **Overlap compatibility on chart intersections**: whenever `Ω` restricts to `e^{σ α} Ωloc α`
on every `U α`, the local rescalings agree on every intersection `U α ⊓ U β`. -/
theorem conformalGluing_overlap_eq {ι : Type*}
    (U : ι → Opens M) (σ : (α : ι) → C^∞⟮I, U α; ℝ⟯)
    (Ωloc : (α : ι) → SmoothTwoForm I (U α)) (Ω : SmoothTwoForm I M)
    (hΩ : ∀ α, SmoothForm.mpullback (Subtype.val : U α → M) contMDiff_subtype_val Ω =
      expSMulEquiv 2 (σ α) 1 (Ωloc α))
    (α β : ι) :
    SmoothForm.mpullback (Opens.inclusion (inf_le_left : U α ⊓ U β ≤ U α))
        (contMDiff_inclusion inf_le_left) (expSMulEquiv 2 (σ α) 1 (Ωloc α)) =
      SmoothForm.mpullback (Opens.inclusion (inf_le_right : U α ⊓ U β ≤ U β))
        (contMDiff_inclusion inf_le_right) (expSMulEquiv 2 (σ β) 1 (Ωloc β)) := by
  rw [← hΩ α, ← hΩ β, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  apply Subtype.ext; funext x; ext v; rfl

end LocalGlobalGluing

/-! ### Section 3: Cotangent Bundle LCS Structure, Momentum Rescaling & Darboux Coordinates -/

section GlobalCotangentLCS

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold I ∞ Q]

/-- The semi-basic Lee one-form `φ = π_Q^* ϑ` on `T*Q` pulled back from `ϑ` on `Q`. -/
def cotangentLeeForm (ϑ : SmoothForm I Q ℝ 1) :
    SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1 :=
  SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I Q → Q) (Bundle.contMDiff_proj _) ϑ

/-- Defining formula for `cotangentLeeForm`. -/
theorem cotangentLeeForm_def (ϑ : SmoothForm I Q ℝ 1) :
    cotangentLeeForm ϑ =
      SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I Q → Q)
        (Bundle.contMDiff_proj _) ϑ := by
  rfl

/-- Pointwise evaluation of `cotangentLeeForm`. -/
@[simp]
theorem cotangentLeeForm_apply (ϑ : SmoothForm I Q ℝ 1) (z : CotangentBundle I Q)
    (v : Fin 1 → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    (cotangentLeeForm ϑ).1 z v = ϑ.1 z.proj ![(v 0).1] := by
  rw [cotangentLeeForm_def, SmoothForm.mpullback_apply]
  congr 1; funext i; rw [Fin.fin_one_eq_zero i, Bundle.mfderiv_proj]; rfl

/-- The twisted LCS two-form `Ω_φ = -d_φ Θ_Q` on `T*Q`. -/
def cotangentTwistedForm (ϑ : SmoothForm I Q ℝ 1) :
    SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) :=
  CotangentBundle.twistedSymplecticForm (cotangentLeeForm ϑ)

/-- Defining formula for `cotangentTwistedForm`. -/
theorem cotangentTwistedForm_def (ϑ : SmoothForm I Q ℝ 1) :
    cotangentTwistedForm ϑ = CotangentBundle.twistedSymplecticForm (cotangentLeeForm ϑ) := by
  rfl

/-- Splitting `Ω_φ = Ω_Q + φ ∧ Θ_Q` on `T*Q`. -/
theorem cotangentTwistedForm_eq_symplecticForm_add_wedge (ϑ : SmoothForm I Q ℝ 1) :
    cotangentTwistedForm ϑ =
      CotangentBundle.symplecticForm I Q +
        SmoothForm.wedge (cotangentLeeForm ϑ) (CotangentBundle.liouvilleForm I Q) :=
  CotangentBundle.twistedSymplecticForm_eq_symplecticForm_add_wedge (cotangentLeeForm ϑ)

/-- **Global LCS structure on `T*Q`**: for any closed base one-form `ϑ`, `(φ, Ω_φ)` is an LCS
structure on `T*Q`. -/
theorem isLocallyConformalSymplectic_cotangentTwistedForm {ϑ : SmoothForm I Q ℝ 1}
    (hϑ : ϑ.IsClosed) :
    SmoothTwoForm.IsLocallyConformalSymplectic (cotangentLeeForm ϑ) (cotangentTwistedForm ϑ) :=
  CotangentBundle.isLocallyConformalSymplectic_twistedSymplecticForm_mpullback_proj hϑ

end GlobalCotangentLCS

section LocalCotangentRescaling

/-- The canonical Liouville one-form `Θ_Q = p_i dq^i` on `E × StrongDual ℝ E`. -/
def localLiouvilleForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SmoothForm 𝓘(ℝ, E × StrongDual ℝ E) (E × StrongDual ℝ E) ℝ 1 :=
  ⟨cotangentLiouvilleForm (V := E),
    (isSmoothForm_modelSpace_iff.mpr contDiff_cotangentLiouvilleForm).mem_smoothBundleForms⟩

/-- Pointwise evaluation of `localLiouvilleForm`. -/
@[simp]
theorem localLiouvilleForm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E × StrongDual ℝ E) (v : Fin 1 → TangentSpace 𝓘(ℝ, E × StrongDual ℝ E) z) :
    (localLiouvilleForm E).1 z v = z.2 (v 0).1 := by
  exact cotangentLiouvilleForm_apply z v

/-- The canonical symplectic two-form `Ω_Q = -dΘ_Q` on `E × StrongDual ℝ E`. -/
def localSymplecticForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SmoothTwoForm 𝓘(ℝ, E × StrongDual ℝ E) (E × StrongDual ℝ E) :=
  -mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 1 (localLiouvilleForm E)

/-- Defining formula `Ω_Q = -dΘ_Q` for `localSymplecticForm`. -/
theorem localSymplecticForm_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    localSymplecticForm E = -mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 1 (localLiouvilleForm E) := by
  rfl

/-- Pointwise evaluation of `localSymplecticForm`: `Ω_Q(u, v) = v_p(u_q) - u_p(v_q)`. -/
theorem eval₂_localSymplecticForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E × StrongDual ℝ E) (u v : TangentSpace 𝓘(ℝ, E × StrongDual ℝ E) z) :
    SmoothBundleForm.eval₂ (localSymplecticForm E) z u v =
      (NormedSpace.fromTangentSpace z v).2 (NormedSpace.fromTangentSpace z u).1 -
        (NormedSpace.fromTangentSpace z u).2 (NormedSpace.fromTangentSpace z v).1 := by
  rw [SmoothBundleForm.eval₂_apply, localSymplecticForm_def]
  have h1 : (-(mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 1 (localLiouvilleForm E))).1 z ![u, v] =
      -extDeriv (cotangentLiouvilleForm (V := E)) z ![u, v] := by
    rw [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      mextDerivₗ_apply, mextDeriv_eq_extDeriv]
    rfl
  rw [h1, neg_extDeriv_cotangentLiouvilleForm_apply, strongDualCotangentSymplecticForm_apply]
  rfl

/-- `localSymplecticForm E` is symplectic on any real normed space `E`. -/
theorem isSymplectic_localSymplecticForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (localSymplecticForm E).IsSymplectic := by
  refine ⟨?_, ?_⟩
  · rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, localSymplecticForm_def, map_neg]
    exact neg_eq_zero.mpr (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ _ 1) _)
  · rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro z u hu
    let u₀ : E × StrongDual ℝ E := NormedSpace.fromTangentSpace z u
    have hu1 : u₀.1 = 0 := SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun β ↦ by
      have h := hu ((NormedSpace.fromTangentSpace z).symm ((0 : E), β))
      rw [eval₂_localSymplecticForm, ContinuousLinearEquiv.apply_symm_apply] at h
      simpa [u₀] using h
    have hu2 : u₀.2 = 0 := ContinuousLinearMap.ext fun δq ↦ by
      have h := hu ((NormedSpace.fromTangentSpace z).symm (δq, (0 : StrongDual ℝ E)))
      rw [eval₂_localSymplecticForm, ContinuousLinearEquiv.apply_symm_apply] at h
      simpa [u₀] using h
    exact (NormedSpace.fromTangentSpace z).injective <| by
      rw [map_zero]; exact Prod.ext hu1 hu2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lifting a smooth base conformal factor `σ : E → ℝ` to `E × StrongDual ℝ E`. -/
def localBaseFactor (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    C^∞⟮𝓘(ℝ, E × StrongDual ℝ E), E × StrongDual ℝ E; ℝ⟯ :=
  σ.comp ⟨Prod.fst, contDiff_fst.contMDiff⟩

/-- Defining formula for `localBaseFactor`. -/
theorem localBaseFactor_def (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    localBaseFactor σ = σ.comp ⟨Prod.fst, contDiff_fst.contMDiff⟩ := by
  rfl

/-- Pointwise evaluation of `localBaseFactor`. -/
@[simp]
theorem localBaseFactor_apply (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (z : E × StrongDual ℝ E) :
    localBaseFactor σ z = σ z.1 := by
  rfl

/-- The semi-basic exact Lee one-form `φ = d(σ ∘ fst)` on `E × StrongDual ℝ E`. -/
def localLeeForm (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    SmoothForm 𝓘(ℝ, E × StrongDual ℝ E) (E × StrongDual ℝ E) ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 0 (SmoothForm.ofFunction (localBaseFactor σ))

/-- Defining formula for `localLeeForm`. -/
theorem localLeeForm_def (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    localLeeForm σ =
      mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 0 (SmoothForm.ofFunction (localBaseFactor σ)) := by
  rfl

/-- Pointwise evaluation of `localLeeForm`: `φ_{(q, p)}(u_q, u_p) = Dσ(q)(u_q)`. -/
@[simp]
theorem localLeeForm_apply (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (z : E × StrongDual ℝ E)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, E × StrongDual ℝ E) z) :
    (localLeeForm σ).1 z v = fderiv ℝ σ z.1 (NormedSpace.fromTangentSpace z (v 0)).1 := by
  have hv : v = ![v 0] := funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
  rw [hv, localLeeForm_def, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply]
  have hcomp : (localBaseFactor σ : E × StrongDual ℝ E → ℝ) = σ ∘ Prod.fst := rfl
  have hσ : DifferentiableAt ℝ (σ : E → ℝ) z.1 :=
    (σ.contMDiff.contDiff.differentiable (by simp)) z.1
  rw [hcomp, fderiv_comp z hσ differentiableAt_fst, ContinuousLinearMap.comp_apply, fderiv_fst]
  rfl

/-- The local twisted LCS two-form `Ω_φ = -d_φ Θ_Q` on `E × StrongDual ℝ E`. -/
def localTwistedForm (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    SmoothTwoForm 𝓘(ℝ, E × StrongDual ℝ E) (E × StrongDual ℝ E) :=
  -SmoothForm.lichnerowiczDerivₗ (localLeeForm σ) 1 (localLiouvilleForm E)

/-- Defining formula for `localTwistedForm`. -/
theorem localTwistedForm_def (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    localTwistedForm σ =
      -SmoothForm.lichnerowiczDerivₗ (localLeeForm σ) 1 (localLiouvilleForm E) := by
  rfl

/-- Splitting `Ω_φ = Ω_Q + φ ∧ Θ_Q` on `E × StrongDual ℝ E`. -/
theorem localTwistedForm_eq_symplecticForm_add_wedge (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    localTwistedForm σ =
      localSymplecticForm E + SmoothForm.wedge (localLeeForm σ) (localLiouvilleForm E) := by
  apply Subtype.ext; funext z; ext v
  rw [localTwistedForm_def, SmoothForm.lichnerowiczDerivₗ_def, localSymplecticForm_def]
  change -((mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 1 (localLiouvilleForm E)).1 z v -
      (SmoothForm.wedge (localLeeForm σ) (localLiouvilleForm E)).1 z v) =
    -(mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 1 (localLiouvilleForm E)).1 z v +
      (SmoothForm.wedge (localLeeForm σ) (localLiouvilleForm E)).1 z v
  ring

/-- Pointwise bilinear evaluation of `localTwistedForm`. -/
theorem eval₂_localTwistedForm (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (z : E × StrongDual ℝ E)
    (u v : TangentSpace 𝓘(ℝ, E × StrongDual ℝ E) z) :
    SmoothBundleForm.eval₂ (localTwistedForm σ) z u v =
      ((NormedSpace.fromTangentSpace z v).2 (NormedSpace.fromTangentSpace z u).1 -
        (NormedSpace.fromTangentSpace z u).2 (NormedSpace.fromTangentSpace z v).1) +
      (fderiv ℝ σ z.1 (NormedSpace.fromTangentSpace z u).1 *
          z.2 (NormedSpace.fromTangentSpace z v).1 -
        fderiv ℝ σ z.1 (NormedSpace.fromTangentSpace z v).1 *
          z.2 (NormedSpace.fromTangentSpace z u).1) := by
  rw [localTwistedForm_eq_symplecticForm_add_wedge, SmoothBundleForm.eval₂_apply,
    SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ← SmoothBundleForm.eval₂_apply, eval₂_localSymplecticForm, SmoothForm.wedge_apply_one_one,
    localLeeForm_apply, localLeeForm_apply, localLiouvilleForm_apply, localLiouvilleForm_apply]
  rfl

/-- Local conformal momentum rescaling `(q, p) ↦ (q, e^{-σ(q)} p)` on `E × StrongDual ℝ E`. -/
def conformalCotangentRescale (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    E × StrongDual ℝ E → E × StrongDual ℝ E :=
  fun z ↦ (z.1, Real.exp (-σ z.1) • z.2)

/-- Defining formula for `conformalCotangentRescale`. -/
theorem conformalCotangentRescale_def (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    conformalCotangentRescale σ = fun z ↦ (z.1, Real.exp (-σ z.1) • z.2) := by
  rfl

/-- Pointwise evaluation of `conformalCotangentRescale`. -/
@[simp]
theorem conformalCotangentRescale_apply (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (z : E × StrongDual ℝ E) :
    conformalCotangentRescale σ z = (z.1, Real.exp (-σ z.1) • z.2) := by
  rfl

/-- Smoothness of `conformalCotangentRescale`. -/
theorem contMDiff_conformalCotangentRescale (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    ContMDiff 𝓘(ℝ, E × StrongDual ℝ E) 𝓘(ℝ, E × StrongDual ℝ E) ∞
      (conformalCotangentRescale σ) := by
  have hexp : ContDiff ℝ ∞ (fun z : E × StrongDual ℝ E ↦ Real.exp (-σ z.1)) :=
    Real.contDiff_exp.comp (σ.contMDiff.contDiff.comp contDiff_fst).neg
  exact (contDiff_fst.prodMk (hexp.smul contDiff_snd)).contMDiff

/-- `conformalCotangentRescale σ` as a smooth diffeomorphism with inverse given by `-σ`. -/
def conformalCotangentRescaleDiffeo (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    (E × StrongDual ℝ E) ≃ₘ⟮𝓘(ℝ, E × StrongDual ℝ E), 𝓘(ℝ, E × StrongDual ℝ E)⟯
      (E × StrongDual ℝ E) where
  toFun := conformalCotangentRescale σ
  invFun := conformalCotangentRescale (-σ)
  left_inv z := Prod.ext rfl <| by simp [smul_smul, ← Real.exp_add]
  right_inv z := Prod.ext rfl <| by simp [smul_smul, ← Real.exp_add]
  contMDiff_toFun := contMDiff_conformalCotangentRescale σ
  contMDiff_invFun := contMDiff_conformalCotangentRescale (-σ)

/-- The local rescaled Liouville form `Θ_α = r_i dq^i`, pulled back via momentum rescaling. -/
def localRescaledLiouvilleForm (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    SmoothForm 𝓘(ℝ, E × StrongDual ℝ E) (E × StrongDual ℝ E) ℝ 1 :=
  SmoothForm.mpullback (conformalCotangentRescale σ) (contMDiff_conformalCotangentRescale σ)
    (localLiouvilleForm E)

/-- Defining formula for `localRescaledLiouvilleForm`. -/
theorem localRescaledLiouvilleForm_def (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    localRescaledLiouvilleForm σ =
      SmoothForm.mpullback (conformalCotangentRescale σ) (contMDiff_conformalCotangentRescale σ)
        (localLiouvilleForm E) := by
  rfl

/-- The local rescaled symplectic two-form `Ω_α = -dΘ_α`. -/
def localRescaledSymplecticForm (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    SmoothTwoForm 𝓘(ℝ, E × StrongDual ℝ E) (E × StrongDual ℝ E) :=
  -mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 1 (localRescaledLiouvilleForm σ)

/-- Defining formula for `localRescaledSymplecticForm`. -/
theorem localRescaledSymplecticForm_def (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    localRescaledSymplecticForm σ =
      -mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 1 (localRescaledLiouvilleForm σ) := by
  rfl

/-- Pullback of the canonical Liouville form under conformal rescaling: `Θ_α = e^{-σ} Θ_Q`. -/
theorem localRescaledLiouvilleForm_eq_expSMul (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    localRescaledLiouvilleForm σ =
      expSMulEquiv 1 (localBaseFactor σ) (-1) (localLiouvilleForm E) := by
  apply Subtype.ext; funext z; ext v
  rw [localRescaledLiouvilleForm_def, SmoothForm.mpullback_apply, localLiouvilleForm_apply,
    coe_expSMulEquiv, ContinuousAlternatingMap.smul_apply, localLiouvilleForm_apply, smul_eq_mul]
  have hdiff : DifferentiableAt ℝ (conformalCotangentRescale σ) z :=
    ((contMDiff_conformalCotangentRescale σ).contDiff.differentiable (by simp)) z
  have hfst : (NormedSpace.fromTangentSpace (conformalCotangentRescale σ z)
      (mfderiv 𝓘(ℝ, E × StrongDual ℝ E) 𝓘(ℝ, E × StrongDual ℝ E)
        (conformalCotangentRescale σ) z (v 0))).1 =
      (NormedSpace.fromTangentSpace z (v 0)).1 := by
    have h2 : fderiv ℝ (Prod.fst ∘ conformalCotangentRescale σ) z
        (NormedSpace.fromTangentSpace z (v 0)) = (NormedSpace.fromTangentSpace z (v 0)).1 := by
      change fderiv ℝ Prod.fst z (NormedSpace.fromTangentSpace z (v 0)) = _
      rw [fderiv_fst]; rfl
    rw [fderiv_comp z differentiableAt_fst hdiff, ContinuousLinearMap.comp_apply, fderiv_fst] at h2
    rw [mfderiv_eq_fderiv]
    simpa [NormedSpace.fromTangentSpace_apply] using h2
  rw [NormedSpace.fromTangentSpace_apply] at hfst
  rw [hfst, conformalCotangentRescale_apply, smul_apply, smul_eq_mul,
    localBaseFactor_apply, neg_one_mul]; rfl

/-- `Ω_α = -dΘ_α` equals the pullback of `Ω_Q` along `conformalCotangentRescale σ`. -/
theorem localRescaledSymplecticForm_eq_mpullback (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    localRescaledSymplecticForm σ =
      SmoothForm.mpullback (conformalCotangentRescale σ) (contMDiff_conformalCotangentRescale σ)
        (localSymplecticForm E) := by
  rw [localRescaledSymplecticForm_def, localRescaledLiouvilleForm_def,
    localSymplecticForm_def, map_neg, SmoothForm.mextDerivₗ_mpullback]

/-- Conformal relation `Ω_α = e^{-σ} Ω_φ`. -/
theorem localRescaledSymplecticForm_eq_expSMul (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    localRescaledSymplecticForm σ =
      expSMulEquiv 2 (localBaseFactor σ) (-1) (localTwistedForm σ) := by
  have hgauge := SmoothForm.lichnerowiczDerivₗ_add_mextDeriv
    (localBaseFactor σ) (0 : SmoothForm 𝓘(ℝ, E × StrongDual ℝ E) (E × StrongDual ℝ E) ℝ 1)
    (localLiouvilleForm E)
  rw [zero_add, SmoothForm.lichnerowiczDerivₗ_zero_oneForm] at hgauge
  rw [localRescaledSymplecticForm_def, localRescaledLiouvilleForm_eq_expSMul,
    localTwistedForm_def, localLeeForm_def, hgauge, map_neg]
  congr 1
  change (mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 1)
      ((expSMulEquiv 1 (localBaseFactor σ) (-1)) (localLiouvilleForm E)) =
    (expSMulEquiv (1 + 1) (localBaseFactor σ) (-1))
      ((expSMulEquiv (1 + 1) (localBaseFactor σ) 1)
        ((mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 1)
          ((expSMulEquiv 1 (localBaseFactor σ) (-1)) (localLiouvilleForm E))))
  rw [← expSMulEquiv_symm (k := 1 + 1) (f := localBaseFactor σ) (t := 1),
    LinearEquiv.symm_apply_apply]

/-- `(localLeeForm σ, localTwistedForm σ)` is an LCS structure on `E × StrongDual ℝ E`. -/
theorem isLocallyConformalSymplectic_localTwistedForm (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    SmoothTwoForm.IsLocallyConformalSymplectic (localLeeForm σ) (localTwistedForm σ) := by
  rw [localLeeForm_def, SmoothTwoForm.isLocallyConformalSymplectic_mextDeriv_iff,
    ← localRescaledSymplecticForm_eq_expSMul, localRescaledSymplecticForm_eq_mpullback]
  exact ((conformalCotangentRescaleDiffeo σ).isLocalDiffeomorph.isSymplectic_mpullback_iff
    (conformalCotangentRescaleDiffeo σ).surjective).2 (isSymplectic_localSymplecticForm E)

/-- **Commutativity of the local cotangent LCS diagram**: relates `Θ_α`, `Θ_Q`, `Ω_α`, `Ω_Q`,
and `Ω_φ` via `-d`, `-d_φ`, `e^{σ_α}`, and the twist `Ω_Q + φ ∧ Θ_Q`. -/
theorem localCotangentLCSDiagram_commutes (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    expSMulEquiv 1 (localBaseFactor σ) 1 (localRescaledLiouvilleForm σ) = localLiouvilleForm E ∧
    -mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 1 (localRescaledLiouvilleForm σ) =
      localRescaledSymplecticForm σ ∧
    expSMulEquiv 2 (localBaseFactor σ) 1 (localRescaledSymplecticForm σ) = localTwistedForm σ ∧
    -SmoothForm.lichnerowiczDerivₗ (localLeeForm σ) 1 (localLiouvilleForm E) =
      localTwistedForm σ ∧
    -mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 1 (localLiouvilleForm E) = localSymplecticForm E ∧
    localSymplecticForm E + SmoothForm.wedge (localLeeForm σ) (localLiouvilleForm E) =
      localTwistedForm σ := by
  refine ⟨?_, rfl, ?_, rfl, rfl, (localTwistedForm_eq_symplecticForm_add_wedge σ).symm⟩
  · rw [localRescaledLiouvilleForm_eq_expSMul, ← expSMulEquiv_symm (t := 1),
      LinearEquiv.apply_symm_apply]
  · rw [localRescaledSymplecticForm_eq_expSMul, ← expSMulEquiv_symm (t := 1),
      LinearEquiv.apply_symm_apply]

end LocalCotangentRescaling

section DarbouxCoordinates

/-- The antisymmetric twist tensor `A_{ij} = φ_i p_j - φ_j p_i` in Darboux coordinates. -/
def lcsTwistCoeff {n : ℕ} (φ p : Fin n → ℝ) (i j : Fin n) : ℝ :=
  φ i * p j - φ j * p i

/-- Defining formula for `lcsTwistCoeff`. -/
theorem lcsTwistCoeff_def {n : ℕ} (φ p : Fin n → ℝ) :
    lcsTwistCoeff φ p = fun i j ↦ φ i * p j - φ j * p i := by
  rfl

/-- Pointwise evaluation of `lcsTwistCoeff`. -/
@[simp]
theorem lcsTwistCoeff_apply {n : ℕ} (φ p : Fin n → ℝ) (i j : Fin n) :
    lcsTwistCoeff φ p i j = φ i * p j - φ j * p i := by
  rfl

/-- Antisymmetry `A_{ji} = -A_{ij}`. -/
theorem lcsTwistCoeff_antisymm {n : ℕ} (φ p : Fin n → ℝ) (i j : Fin n) :
    lcsTwistCoeff φ p j i = -lcsTwistCoeff φ p i j := by
  simp only [lcsTwistCoeff_apply]; ring

/-- Diagonal vanishing `A_{ii} = 0`. -/
theorem lcsTwistCoeff_self {n : ℕ} (φ p : Fin n → ℝ) (i : Fin n) :
    lcsTwistCoeff φ p i i = 0 := by
  simp only [lcsTwistCoeff_apply, sub_self]

private def finDualEquiv (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] StrongDual ℝ (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ ∑ i : Fin n, p i * v i
          map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by simp [mul_left_comm, Finset.mul_sum] }
      invFun := fun α i ↦ α (Pi.single i 1)
      left_inv := fun p ↦ funext fun i ↦ by simp [Pi.single_apply]
      right_inv := fun α ↦ ContinuousLinearMap.ext fun v ↦ by
        have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) :=
          funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv]
        simp [map_sum, map_smul, mul_comm]
      map_add' := fun p q ↦ ContinuousLinearMap.ext fun v ↦ by
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c p ↦ ContinuousLinearMap.ext fun v ↦ by
        simp [mul_assoc, Finset.mul_sum] }

/-- Linear identification of Darboux coordinates `(Fin n → ℝ) × (Fin n → ℝ)` with
`(Fin n → ℝ) × StrongDual ℝ (Fin n → ℝ)`. -/
def darbouxPhaseEquiv (n : ℕ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) ≃L[ℝ] ((Fin n → ℝ) × StrongDual ℝ (Fin n → ℝ)) :=
  ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)) (finDualEquiv n)

/-- First component of `darbouxPhaseEquiv`. -/
@[simp]
theorem darbouxPhaseEquiv_apply_fst {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    (darbouxPhaseEquiv n z).1 = z.1 := by
  rfl

/-- Second component of `darbouxPhaseEquiv` evaluated on a vector. -/
@[simp]
theorem darbouxPhaseEquiv_apply_snd_apply {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ))
    (v : Fin n → ℝ) :
    (darbouxPhaseEquiv n z).2 v = ∑ i : Fin n, z.2 i * v i := by
  rfl

/-- Semi-basic Lee one-form `φ = (∂σ/∂q^i) dq^i` in Darboux coordinates. -/
def darbouxLeeForm {n : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯) :
    SmoothForm 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℝ) × (Fin n → ℝ)) ℝ 1 :=
  SmoothForm.mpullback (darbouxPhaseEquiv n) (darbouxPhaseEquiv n).contDiff.contMDiff
    (localLeeForm σ)

/-- Defining formula for `darbouxLeeForm`. -/
theorem darbouxLeeForm_def {n : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯) :
    darbouxLeeForm σ =
      SmoothForm.mpullback (darbouxPhaseEquiv n) (darbouxPhaseEquiv n).contDiff.contMDiff
        (localLeeForm σ) := by
  rfl

private theorem mfderiv_darbouxPhaseEquiv {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ))
    (w : TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) z) :
    NormedSpace.fromTangentSpace (darbouxPhaseEquiv n z)
        (mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
          𝓘(ℝ, (Fin n → ℝ) × StrongDual ℝ (Fin n → ℝ)) (darbouxPhaseEquiv n) z w) =
      darbouxPhaseEquiv n (NormedSpace.fromTangentSpace z w) := by
  rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, (darbouxPhaseEquiv n).hasFDerivAt.fderiv]
  rfl

private theorem fderiv_fin_eq_sum {n : ℕ} (f : (Fin n → ℝ) → ℝ) (q w : Fin n → ℝ) :
    fderiv ℝ f q w = ∑ i : Fin n, fderiv ℝ f q (Pi.single i 1) * w i := by
  have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) :=
    funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp [map_sum, map_smul, mul_comm]

/-- Pointwise evaluation of `darbouxLeeForm`. -/
@[simp]
theorem darbouxLeeForm_apply {n : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯)
    (z : (Fin n → ℝ) × (Fin n → ℝ))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) z) :
    (darbouxLeeForm σ).1 z v =
      ∑ i : Fin n, fderiv ℝ σ z.1 (Pi.single i 1) * (NormedSpace.fromTangentSpace z (v 0)).1 i := by
  rw [darbouxLeeForm_def, SmoothForm.mpullback_apply, localLeeForm_apply,
    mfderiv_darbouxPhaseEquiv, darbouxPhaseEquiv_apply_fst, darbouxPhaseEquiv_apply_fst,
    fderiv_fin_eq_sum]

/-- The twisted LCS two-form `Ω_φ` in Darboux coordinates `(Fin n → ℝ) × (Fin n → ℝ)`. -/
def darbouxTwistedForm {n : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯) :
    SmoothTwoForm 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℝ) × (Fin n → ℝ)) :=
  SmoothForm.mpullback (darbouxPhaseEquiv n) (darbouxPhaseEquiv n).contDiff.contMDiff
    (localTwistedForm σ)

/-- Defining formula for `darbouxTwistedForm`. -/
theorem darbouxTwistedForm_def {n : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯) :
    darbouxTwistedForm σ =
      SmoothForm.mpullback (darbouxPhaseEquiv n) (darbouxPhaseEquiv n).contDiff.contMDiff
        (localTwistedForm σ) := by
  rfl

/-- Darboux coordinate formula for `Ω_φ`:
`Ω_φ(u, v) = ∑ i (u_q^i v_{p,i} - v_q^i u_{p,i}) + ∑_{i,j} A_{ij} u_q^i v_q^j`. -/
theorem eval₂_darbouxTwistedForm {n : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯)
    (z : (Fin n → ℝ) × (Fin n → ℝ))
    (u v : TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) z) :
    SmoothBundleForm.eval₂ (darbouxTwistedForm σ) z u v =
      ∑ i : Fin n, ((NormedSpace.fromTangentSpace z u).1 i *
          (NormedSpace.fromTangentSpace z v).2 i -
        (NormedSpace.fromTangentSpace z v).1 i * (NormedSpace.fromTangentSpace z u).2 i) +
      ∑ i : Fin n, ∑ j : Fin n,
        lcsTwistCoeff (fun k ↦ fderiv ℝ σ z.1 (Pi.single k 1)) z.2 i j *
          (NormedSpace.fromTangentSpace z u).1 i * (NormedSpace.fromTangentSpace z v).1 j := by
  rw [darbouxTwistedForm_def, SmoothForm.eval₂_mpullback, eval₂_localTwistedForm,
    mfderiv_darbouxPhaseEquiv, mfderiv_darbouxPhaseEquiv]
  simp only [darbouxPhaseEquiv_apply_fst, darbouxPhaseEquiv_apply_snd_apply]
  rw [fderiv_fin_eq_sum _ z.1, fderiv_fin_eq_sum _ z.1]
  congr 1
  · rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [lcsTwistCoeff_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Antisymmetrized Darboux formula: `Ω_φ = dq^i ∧ dp_i + (1/2) A_{ij} dq^i ∧ dq^j`. -/
theorem eval₂_darbouxTwistedForm_half {n : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯)
    (z : (Fin n → ℝ) × (Fin n → ℝ))
    (u v : TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) z) :
    SmoothBundleForm.eval₂ (darbouxTwistedForm σ) z u v =
      ∑ i : Fin n, ((NormedSpace.fromTangentSpace z u).1 i *
          (NormedSpace.fromTangentSpace z v).2 i -
        (NormedSpace.fromTangentSpace z v).1 i * (NormedSpace.fromTangentSpace z u).2 i) +
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        lcsTwistCoeff (fun k ↦ fderiv ℝ σ z.1 (Pi.single k 1)) z.2 i j *
          ((NormedSpace.fromTangentSpace z u).1 i * (NormedSpace.fromTangentSpace z v).1 j -
            (NormedSpace.fromTangentSpace z v).1 i * (NormedSpace.fromTangentSpace z u).1 j) := by
  rw [eval₂_darbouxTwistedForm]; congr 1
  set φ : Fin n → ℝ := fun k ↦ fderiv ℝ σ z.1 (Pi.single k 1)
  set u₀ := NormedSpace.fromTangentSpace z u
  set v₀ := NormedSpace.fromTangentSpace z v
  have hswap : ∑ i : Fin n, ∑ j : Fin n, lcsTwistCoeff φ z.2 i j * (v₀.1 i * u₀.1 j) =
      -(∑ i : Fin n, ∑ j : Fin n, lcsTwistCoeff φ z.2 i j * u₀.1 i * v₀.1 j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [lcsTwistCoeff_antisymm]; ring
  have hsplit : ∑ i : Fin n, ∑ j : Fin n,
      lcsTwistCoeff φ z.2 i j * (u₀.1 i * v₀.1 j - v₀.1 i * u₀.1 j) =
      (∑ i : Fin n, ∑ j : Fin n, lcsTwistCoeff φ z.2 i j * u₀.1 i * v₀.1 j) -
        (∑ i : Fin n, ∑ j : Fin n, lcsTwistCoeff φ z.2 i j * (v₀.1 i * u₀.1 j)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  rw [hsplit, hswap]; ring

/-- `(darbouxLeeForm σ, darbouxTwistedForm σ)` is an LCS structure on
`(Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem isLocallyConformalSymplectic_darbouxTwistedForm {n : ℕ}
    (σ : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯) :
    SmoothTwoForm.IsLocallyConformalSymplectic (darbouxLeeForm σ) (darbouxTwistedForm σ) := by
  have hLCS := isLocallyConformalSymplectic_localTwistedForm σ
  let d : ((Fin n → ℝ) × (Fin n → ℝ)) ≃ₘ⟮𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)),
      𝓘(ℝ, (Fin n → ℝ) × StrongDual ℝ (Fin n → ℝ))⟯
      ((Fin n → ℝ) × StrongDual ℝ (Fin n → ℝ)) :=
    { toEquiv := (darbouxPhaseEquiv n).toEquiv
      contMDiff_toFun := (darbouxPhaseEquiv n).contDiff.contMDiff
      contMDiff_invFun := (darbouxPhaseEquiv n).symm.contDiff.contMDiff }
  refine ⟨by rw [darbouxLeeForm_def]; exact hLCS.isClosed_leeForm.mpullback _ _,
    by rw [darbouxTwistedForm_def]
       exact (d.isLocalDiffeomorph.isNondegenerate_mpullback_iff d.surjective).2
         hLCS.isNondegenerate,
    by rw [darbouxLeeForm_def, darbouxTwistedForm_def, ← mpullback_lichnerowiczDerivₗ,
         hLCS.lichnerowiczDeriv_eq_zero, map_zero]⟩

end DarbouxCoordinates

/-! ### Section 4: LCS Hamiltonian Vector Fields, Coordinate Equations & Repaired Divergence -/

section LCSHamiltonian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The smooth exponential `x ↦ exp (σ x)` of a smooth real function `σ`. -/
def expContMDiffMap (σ : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ Real.exp (σ x), (Real.contDiff_exp.contMDiff).comp σ.contMDiff⟩

/-- Defining formula for `expContMDiffMap`. -/
theorem expContMDiffMap_def (σ : C^∞⟮I, M; ℝ⟯) :
    (expContMDiffMap σ : M → ℝ) = fun x ↦ Real.exp (σ x) := by
  rfl

/-- Pointwise evaluation of `expContMDiffMap`. -/
@[simp]
theorem expContMDiffMap_apply (σ : C^∞⟮I, M; ℝ⟯) (x : M) :
    expContMDiffMap σ x = Real.exp (σ x) := by
  rfl

variable [IsManifold I ∞ M]

/-- A smooth vector field `X` is an **LCS Hamiltonian vector field** for `(η, σ)` with
Hamiltonian `H` if `ι_X σ = d_η H`. -/
def IsLCSHamiltonianVectorField (η : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (H : C^∞⟮I, M; ℝ⟯) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop :=
  σ.interior X = SmoothForm.lichnerowiczDerivₗ η 0 (SmoothForm.ofFunction H)

/-- Unfolding characterization of `IsLCSHamiltonianVectorField`. -/
@[simp]
theorem isLCSHamiltonianVectorField_iff (η : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (H : C^∞⟮I, M; ℝ⟯) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsLCSHamiltonianVectorField η σ H X ↔
      σ.interior X = SmoothForm.lichnerowiczDerivₗ η 0 (SmoothForm.ofFunction H) := by
  rfl

/-- Pointwise characterization: `σ_x(X_x, v) = (dH)_x(v) - H(x) η_x(v)`. -/
theorem isLCSHamiltonianVectorField_iff_eval₂ (η : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (H : C^∞⟮I, M; ℝ⟯) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsLCSHamiltonianVectorField η σ H X ↔
      ∀ (x : M) (v : TangentSpace I x),
        SmoothBundleForm.eval₂ σ x (X x) v = mvfderiv I H x v - H x * η.1 x ![v] := by
  rw [isLCSHamiltonianVectorField_iff]
  constructor
  · intro h x v
    have hx := congrArg (fun α : SmoothForm I M ℝ 1 ↦ α.1 x ![v]) h
    rw [SmoothForm.interior_apply, SmoothForm.lichnerowiczDerivₗ_ofFunction_apply,
      ← SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothForm.degreeOneEquiv_mextDeriv_ofFunction] at hx
    simpa [SmoothBundleForm.eval₂_apply] using hx
  · intro h
    apply Subtype.ext; funext x; ext v
    have hv : v = ![v 0] := funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
    rw [hv, SmoothForm.interior_apply, SmoothForm.lichnerowiczDerivₗ_ofFunction_apply,
      ← SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
    simpa [SmoothBundleForm.eval₂_apply] using h x (v 0)

/-- At vanishing Lee form `η = 0`, LCS Hamiltonian vector fields reduce to symplectic ones. -/
theorem isLCSHamiltonianVectorField_zero_iff (σ : SmoothTwoForm I M)
    (H : C^∞⟮I, M; ℝ⟯) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsLCSHamiltonianVectorField (0 : SmoothForm I M ℝ 1) σ H X ↔
      σ.IsHamiltonianVectorField H X := by
  rw [isLCSHamiltonianVectorField_iff_eval₂, SmoothTwoForm.isHamiltonianVectorField_iff]
  refine forall_congr' fun x ↦ forall_congr' fun v ↦ ?_
  change (SmoothBundleForm.eval₂ σ x (X x) v = mvfderiv I H x v - H x * 0) ↔ _
  rw [mul_zero, sub_zero, SmoothBundleForm.eval₂_apply]

/-- **Local-to-global conformal gluing of Hamiltonian equations**: for `Ω = e^{σ_α} Ω_α`,
`H = e^{σ_α} H_α`, and `φ = dσ_α`, `ι_X Ω = d_φ H` iff `ι_X Ω_α = dH_α`. -/
theorem isLCSHamiltonianVectorField_expSMul_iff (σ_α H_α : C^∞⟮I, M; ℝ⟯)
    (Ω_α : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsLCSHamiltonianVectorField
        (mextDerivₗ I 0 (SmoothForm.ofFunction σ_α))
        (expSMulEquiv 2 σ_α 1 Ω_α)
        (expContMDiffMap σ_α * H_α) X ↔
      Ω_α.IsHamiltonianVectorField H_α X := by
  have hint : (expSMulEquiv 2 σ_α 1 Ω_α).interior X = expSMulEquiv 1 σ_α 1 (Ω_α.interior X) := by
    apply Subtype.ext; funext x; ext v
    rw [SmoothForm.interior_apply, coe_expSMulEquiv, coe_expSMulEquiv,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      SmoothForm.interior_apply]
  have hH : expSMulEquiv 0 σ_α (-1) (SmoothForm.ofFunction (expContMDiffMap σ_α * H_α)) =
      SmoothForm.ofFunction H_α := by
    apply Subtype.ext; funext x; ext u
    rw [coe_expSMulEquiv, ContinuousAlternatingMap.smul_apply, SmoothForm.coe_ofFunction,
      SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, RoughForm.ofFunction_apply,
      smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply, expContMDiffMap_apply, neg_one_mul,
      ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hgauge := SmoothForm.lichnerowiczDerivₗ_add_mextDeriv
    σ_α (0 : SmoothForm I M ℝ 1) (SmoothForm.ofFunction (expContMDiffMap σ_α * H_α))
  rw [zero_add (mextDerivₗ I 0 (SmoothForm.ofFunction σ_α)),
    SmoothForm.lichnerowiczDerivₗ_zero_oneForm, hH] at hgauge
  rw [isLCSHamiltonianVectorField_iff, hint, hgauge, (expSMulEquiv 1 σ_α 1).injective.eq_iff,
    SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq, ← Subtype.val_inj,
    SmoothForm.coe_interior, mextDerivₗ_apply, SmoothForm.coe_ofFunction]

end LCSHamiltonian

section CoordinateHamiltonEquations

/-- Coordinate form of the LCS Hamiltonian equation on `E × StrongDual ℝ E`. -/
theorem isLCSHamiltonianVectorField_localTwistedForm_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯)
    (H : C^∞⟮𝓘(ℝ, E × StrongDual ℝ E), E × StrongDual ℝ E; ℝ⟯)
    (X : Cₛ^∞⟮𝓘(ℝ, E × StrongDual ℝ E); E × StrongDual ℝ E,
      (TangentSpace 𝓘(ℝ, E × StrongDual ℝ E) : E × StrongDual ℝ E → Type _)⟯) :
    IsLCSHamiltonianVectorField (localLeeForm σ) (localTwistedForm σ) H X ↔
      ∀ z : E × StrongDual ℝ E,
        (∀ δp : StrongDual ℝ E, δp (X z).1 = fderiv ℝ H z (0, δp)) ∧
        (∀ δq : E, (X z).2 δq =
          -fderiv ℝ H z (δq, 0) + fderiv ℝ σ z.1 (X z).1 * z.2 δq -
            fderiv ℝ σ z.1 δq * z.2 (X z).1 + H z * fderiv ℝ σ z.1 δq) := by
  rw [isLCSHamiltonianVectorField_iff_eval₂]
  refine forall_congr' fun z ↦ ⟨fun h ↦ ⟨fun δp ↦ ?_, fun δq ↦ ?_⟩, fun ⟨hp, hq⟩ v ↦ ?_⟩
  · have h0 := h ((NormedSpace.fromTangentSpace z).symm ((0 : E), δp))
    rw [eval₂_localTwistedForm, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      localLeeForm_apply, ContinuousLinearEquiv.apply_symm_apply] at h0
    simpa [NormedSpace.fromTangentSpace_apply] using h0
  · have h0 := h ((NormedSpace.fromTangentSpace z).symm (δq, (0 : StrongDual ℝ E)))
    rw [eval₂_localTwistedForm, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      localLeeForm_apply, ContinuousLinearEquiv.apply_symm_apply] at h0
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      Matrix.cons_val_zero, NormedSpace.fromTangentSpace_apply, zero_apply, zero_sub] at h0
    linarith
  · rw [eval₂_localTwistedForm, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      localLeeForm_apply]
    set v₀ : E × StrongDual ℝ E := NormedSpace.fromTangentSpace z v
    have hsplit : v₀ = (v₀.1, (0 : StrongDual ℝ E)) + ((0 : E), v₀.2) :=
      Prod.ext (by simp) (by simp)
    have h1 := hp v₀.2; have h2 := hq v₀.1
    have hHsplit : fderiv ℝ H z v₀ = fderiv ℝ H z (v₀.1, 0) + fderiv ℝ H z (0, v₀.2) := by
      conv_lhs => rw [hsplit]
      exact map_add _ _ _
    change (v₀.2 (X z).1 - (X z).2 v₀.1) +
        (fderiv ℝ σ z.1 (X z).1 * z.2 v₀.1 - fderiv ℝ σ z.1 v₀.1 * z.2 (X z).1) =
      fderiv ℝ H z v₀ - H z * fderiv ℝ σ z.1 v₀.1
    rw [hHsplit]; linarith

/-- **Darboux coordinate form of LCS Hamilton's equations**: on `(Fin n → ℝ) × (Fin n → ℝ)`,
`X` is LCS Hamiltonian iff
`X_q^i = ∂H/∂p_i` and `X_{p,i} = -∂H/∂q^i - ∑ j, A_{ij} (∂H/∂p_j) + H φ_i`. -/
theorem isLCSHamiltonianVectorField_darbouxTwistedForm_iff {n : ℕ}
    (σ : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯)
    (H : C^∞⟮𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)), (Fin n → ℝ) × (Fin n → ℝ); ℝ⟯)
    (X : Cₛ^∞⟮𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)); (Fin n → ℝ) × (Fin n → ℝ),
      (TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) :
        (Fin n → ℝ) × (Fin n → ℝ) → Type _)⟯) :
    IsLCSHamiltonianVectorField (darbouxLeeForm σ) (darbouxTwistedForm σ) H X ↔
      ∀ (q p : Fin n → ℝ) (i : Fin n),
        (X (q, p)).1 i = fderiv ℝ H (q, p) (0, Pi.single i 1) ∧
        (X (q, p)).2 i =
          -fderiv ℝ H (q, p) (Pi.single i 1, 0) -
            ∑ j : Fin n,
              lcsTwistCoeff (fun k ↦ fderiv ℝ σ q (Pi.single k 1)) p i j *
                fderiv ℝ H (q, p) (0, Pi.single j 1) +
            H (q, p) * fderiv ℝ σ q (Pi.single i 1) := by
  rw [isLCSHamiltonianVectorField_iff_eval₂]
  constructor
  · intro h q p
    have hpall (j : Fin n) : (X (q, p)).1 j = fderiv ℝ H (q, p) (0, Pi.single j 1) := by
      have hj := h (q, p) ((NormedSpace.fromTangentSpace (q, p)).symm
        ((0 : Fin n → ℝ), Pi.single j 1))
      rw [eval₂_darbouxTwistedForm, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
        darbouxLeeForm_apply, ContinuousLinearEquiv.apply_symm_apply] at hj
      simpa [NormedSpace.fromTangentSpace_apply, Pi.single_apply, mul_ite] using hj
    intro i; refine ⟨hpall i, ?_⟩
    have hqi := h (q, p) ((NormedSpace.fromTangentSpace (q, p)).symm
      (Pi.single i 1, (0 : Fin n → ℝ)))
    rw [eval₂_darbouxTwistedForm, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      darbouxLeeForm_apply, ContinuousLinearEquiv.apply_symm_apply] at hqi
    have ht1 : ∑ j : Fin n, ((NormedSpace.fromTangentSpace (q, p) (X (q, p))).1 j *
          (0 : Fin n → ℝ) j -
        (Pi.single i (1 : ℝ) : Fin n → ℝ) j *
          (NormedSpace.fromTangentSpace (q, p) (X (q, p))).2 j) =
        -(X (q, p)).2 i := by
      simp [NormedSpace.fromTangentSpace_apply, Pi.single_apply]
    have ht2 : ∑ j : Fin n, ∑ k : Fin n,
        lcsTwistCoeff (fun l ↦ fderiv ℝ σ q (Pi.single l 1)) p j k *
          (NormedSpace.fromTangentSpace (q, p) (X (q, p))).1 j *
          (Pi.single i (1 : ℝ) : Fin n → ℝ) k =
        -(∑ j : Fin n, lcsTwistCoeff (fun l ↦ fderiv ℝ σ q (Pi.single l 1)) p i j *
          fderiv ℝ H (q, p) (0, Pi.single j 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have hj1 : (NormedSpace.fromTangentSpace (q, p) (X (q, p))).1 j =
          fderiv ℝ H (q, p) (0, Pi.single j 1) := hpall j
      rw [hj1, lcsTwistCoeff_antisymm _ p j i]; ring
    have ht3 : ∑ j : Fin n, fderiv ℝ σ q (Pi.single j 1) *
          (Pi.single i (1 : ℝ) : Fin n → ℝ) j =
        fderiv ℝ σ q (Pi.single i 1) := by simp [Pi.single_apply]
    simp only [Matrix.cons_val_zero, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hqi
    rw [ht1, ht2, ht3] at hqi; linarith
  · intro h ⟨q, p⟩ v
    rw [eval₂_darbouxTwistedForm, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      darbouxLeeForm_apply]
    set v₀ : (Fin n → ℝ) × (Fin n → ℝ) := NormedSpace.fromTangentSpace (q, p) v
    have hdecomp : v₀ =
        ∑ i : Fin n, (v₀.1 i • (Pi.single i (1 : ℝ), (0 : Fin n → ℝ)) +
          v₀.2 i • ((0 : Fin n → ℝ), Pi.single i (1 : ℝ))) := by
      apply Prod.ext
      · funext j
        rw [Prod.fst_sum, Finset.sum_apply]
        simp [Pi.single_apply]
      · funext j
        rw [Prod.snd_sum, Finset.sum_apply]
        simp [Pi.single_apply]
    have hH : fderiv ℝ H (q, p) v₀ =
        ∑ i : Fin n, (v₀.1 i * fderiv ℝ H (q, p) (Pi.single i 1, 0) +
          v₀.2 i * fderiv ℝ H (q, p) (0, Pi.single i 1)) := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    set φ : Fin n → ℝ := fun k ↦ fderiv ℝ σ q (Pi.single k 1)
    have hsum1 : ∑ i : Fin n,
        ((NormedSpace.fromTangentSpace (q, p) (X (q, p))).1 i * v₀.2 i -
          v₀.1 i * (NormedSpace.fromTangentSpace (q, p) (X (q, p))).2 i) =
        (∑ i : Fin n, (v₀.1 i * fderiv ℝ H (q, p) (Pi.single i 1, 0) +
          v₀.2 i * fderiv ℝ H (q, p) (0, Pi.single i 1))) -
        H (q, p) * ∑ i : Fin n, φ i * v₀.1 i +
        ∑ i : Fin n, ∑ j : Fin n,
          lcsTwistCoeff φ p i j * fderiv ℝ H (q, p) (0, Pi.single j 1) * v₀.1 i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : (NormedSpace.fromTangentSpace (q, p) (X (q, p))).1 i =
          fderiv ℝ H (q, p) (0, Pi.single i 1) := (h q p i).1
      have h2 : (NormedSpace.fromTangentSpace (q, p) (X (q, p))).2 i =
          -fderiv ℝ H (q, p) (Pi.single i 1, 0) -
            ∑ j : Fin n, lcsTwistCoeff φ p i j * fderiv ℝ H (q, p) (0, Pi.single j 1) +
            H (q, p) * φ i := (h q p i).2
      rw [h1, h2]
      simp only [mul_add, mul_sub, Finset.mul_sum]
      have hre : ∑ j : Fin n, v₀.1 i * (lcsTwistCoeff φ p i j *
            fderiv ℝ H (q, p) (0, Pi.single j 1)) =
          ∑ j : Fin n, lcsTwistCoeff φ p i j * fderiv ℝ H (q, p) (0, Pi.single j 1) * v₀.1 i :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [hre]
    have hsum2 : ∑ i : Fin n, ∑ j : Fin n,
        lcsTwistCoeff φ p i j * (NormedSpace.fromTangentSpace (q, p) (X (q, p))).1 i * v₀.1 j =
        -(∑ i : Fin n, ∑ j : Fin n,
          lcsTwistCoeff φ p i j * fderiv ℝ H (q, p) (0, Pi.single j 1) * v₀.1 i) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        have hj1 : (NormedSpace.fromTangentSpace (q, p) (X (q, p))).1 j =
            fderiv ℝ H (q, p) (0, Pi.single j 1) := (h q p j).1
        rw [hj1, lcsTwistCoeff_antisymm φ p j i]; ring
    change (∑ i : Fin n,
        ((NormedSpace.fromTangentSpace (q, p) (X (q, p))).1 i * v₀.2 i -
          v₀.1 i * (NormedSpace.fromTangentSpace (q, p) (X (q, p))).2 i)) +
      (∑ i : Fin n, ∑ j : Fin n,
        lcsTwistCoeff φ p i j * (NormedSpace.fromTangentSpace (q, p) (X (q, p))).1 i * v₀.1 j) =
      fderiv ℝ H (q, p) v₀ - H (q, p) * ∑ i : Fin n, φ i * v₀.1 i
    rw [hsum1, hsum2, hH]; ring

/-- Integral-curve form of LCS Hamilton's equations in Darboux coordinates. -/
theorem hasDerivAt_darbouxLCSHamiltonian {n : ℕ}
    (σ : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯)
    (H : C^∞⟮𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)), (Fin n → ℝ) × (Fin n → ℝ); ℝ⟯)
    (X : Cₛ^∞⟮𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)); (Fin n → ℝ) × (Fin n → ℝ),
      (TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) :
        (Fin n → ℝ) × (Fin n → ℝ) → Type _)⟯)
    (hX : IsLCSHamiltonianVectorField (darbouxLeeForm σ) (darbouxTwistedForm σ) H X)
    {γ : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} {t : ℝ}
    (hγ : HasDerivAt γ (NormedSpace.fromTangentSpace (γ t) (X (γ t))) t) (i : Fin n) :
    HasDerivAt (fun s ↦ (γ s).1 i) (fderiv ℝ H (γ t) (0, Pi.single i 1)) t ∧
    HasDerivAt (fun s ↦ (γ s).2 i)
      (-fderiv ℝ H (γ t) (Pi.single i 1, 0) -
        ∑ j : Fin n,
          lcsTwistCoeff (fun k ↦ fderiv ℝ σ (γ t).1 (Pi.single k 1)) (γ t).2 i j *
            fderiv ℝ H (γ t) (0, Pi.single j 1) +
        H (γ t) * fderiv ℝ σ (γ t).1 (Pi.single i 1)) t := by
  obtain ⟨hq, hp⟩ := (isLCSHamiltonianVectorField_darbouxTwistedForm_iff σ H X).mp hX
    (γ t).1 (γ t).2 i
  rw [NormedSpace.fromTangentSpace_apply] at hγ
  exact ⟨hq ▸ (hasDerivAt_pi.mp hγ.fst) i, hp ▸ (hasDerivAt_pi.mp hγ.snd) i⟩

/-- At `σ = 0`, LCS Hamilton's equations reduce to canonical Hamilton's equations. -/
theorem isLCSHamiltonianVectorField_darbouxTwistedForm_zero_iff {n : ℕ}
    (H : C^∞⟮𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)), (Fin n → ℝ) × (Fin n → ℝ); ℝ⟯)
    (X : Cₛ^∞⟮𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)); (Fin n → ℝ) × (Fin n → ℝ),
      (TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) :
        (Fin n → ℝ) × (Fin n → ℝ) → Type _)⟯) :
    IsLCSHamiltonianVectorField
        (darbouxLeeForm (ContMDiffMap.const (0 : ℝ) : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯))
        (darbouxTwistedForm (ContMDiffMap.const (0 : ℝ) : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯))
        H X ↔
      ∀ (q p : Fin n → ℝ) (i : Fin n),
        (X (q, p)).1 i = fderiv ℝ H (q, p) (0, Pi.single i 1) ∧
        (X (q, p)).2 i = -fderiv ℝ H (q, p) (Pi.single i 1, 0) := by
  rw [isLCSHamiltonianVectorField_darbouxTwistedForm_iff]
  have hf0 (q : Fin n → ℝ) (k : Fin n) :
      fderiv ℝ (ContMDiffMap.const (0 : ℝ) : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯) q
        (Pi.single k 1) = 0 := by
    change fderiv ℝ (fun _ : Fin n → ℝ ↦ (0 : ℝ)) q (Pi.single k 1) = 0; simp
  simp [hf0]

end CoordinateHamiltonEquations

section RepairedDivergence

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private theorem wedge_smul_contMDiffMap_left {p q : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I M ℝ p) (ψ : SmoothForm I M ℝ q) :
    (f • φ).wedge ψ = f • (φ.wedge ψ) := by
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.smul_contMDiffMap_apply, SmoothForm.coe_wedge, SmoothForm.coe_wedge,
    RoughForm.wedge_def, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    RoughForm.wedgeWith_apply', SmoothForm.coe_smul_contMDiffMap,
    ContinuousAlternatingMap.pairedWedge_smul_left, ContinuousAlternatingMap.smul_apply]

private theorem wedge_smul_contMDiffMap_right {p q : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I M ℝ p) (ψ : SmoothForm I M ℝ q) :
    φ.wedge (f • ψ) = f • (φ.wedge ψ) := by
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.smul_contMDiffMap_apply, SmoothForm.coe_wedge, SmoothForm.coe_wedge,
    RoughForm.wedge_def, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    RoughForm.wedgeWith_apply', SmoothForm.coe_smul_contMDiffMap,
    ContinuousAlternatingMap.pairedWedge_smul_right, ContinuousAlternatingMap.smul_apply]

/-- **Conformal evolution of the LCS two-form along an LCS Hamiltonian flow**:
`L_X σ = η(X) • σ`. -/
theorem lieDeriv_eq_evalVectorField_smul_of_isLCSHamiltonian
    {η : SmoothForm I M ℝ 1} {σ : SmoothTwoForm I M}
    (hLCS : SmoothTwoForm.IsLocallyConformalSymplectic η σ)
    {Hfun : C^∞⟮I, M; ℝ⟯} {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : IsLCSHamiltonianVectorField η σ Hfun X) :
    SmoothForm.lieDeriv X σ = SmoothForm.evalVectorField η X • σ := by
  rw [SmoothForm.lieDeriv_eq_lichnerowiczDeriv_interior_add η X σ,
    hLCS.lichnerowiczDeriv_eq_zero, SmoothForm.interior_zero, add_zero,
    (isLCSHamiltonianVectorField_iff η σ Hfun X).mp hX]
  have hd2 := LinearMap.congr_fun
    (SmoothForm.lichnerowiczDerivₗ_comp_lichnerowiczDerivₗ_of_isClosed hLCS.isClosed_leeForm 0)
    (SmoothForm.ofFunction Hfun)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at hd2
  rw [hd2, zero_add]

/-- **Lie derivative of wedge powers**: `L_X (σ^n) = (n • η(X)) • σ^n`. -/
theorem lieDeriv_wedgePow_of_isLCSHamiltonian
    {η : SmoothForm I M ℝ 1} {σ : SmoothTwoForm I M}
    (hLCS : SmoothTwoForm.IsLocallyConformalSymplectic η σ)
    {Hfun : C^∞⟮I, M; ℝ⟯} {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : IsLCSHamiltonianVectorField η σ Hfun X) (n : ℕ) :
    SmoothForm.lieDeriv X (σ.wedgePow n) =
      ((n : ℝ) • SmoothForm.evalVectorField η X) • σ.wedgePow n := by
  induction n with
  | zero =>
    have h0 : σ.wedgePow 0 = SmoothForm.ofFunction (ContMDiffMap.const (1 : ℝ) : C^∞⟮I, M; ℝ⟯) := by
      apply Subtype.ext; funext x; ext u
      rw [SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_zero_apply,
        SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]; rfl
    rw [h0, Nat.cast_zero, zero_smul, zero_smul, SmoothForm.lieDeriv_zero_eq_interior_mextDeriv]
    have hd1 : mextDerivₗ I 0
        (SmoothForm.ofFunction (ContMDiffMap.const (1 : ℝ) : C^∞⟮I, M; ℝ⟯)) = 0 := by
      apply Subtype.ext; funext x; ext v
      have hv : v = ![v 0] := funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
      rw [hv, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
        SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
      change mvfderiv I (fun _ : M ↦ (1 : ℝ)) x (v 0) = 0; rw [mvfderiv_const]; rfl
    rw [hd1, SmoothForm.interior_zero]
  | succ n ih =>
    rw [SmoothForm.wedgePow_succ, SmoothForm.lieDeriv_wedge, ih,
      lieDeriv_eq_evalVectorField_smul_of_isLCSHamiltonian hLCS hX,
      wedge_smul_contMDiffMap_left, wedge_smul_contMDiffMap_right, Nat.cast_succ,
      add_smul, one_smul, add_smul]

/-- **Lie derivative of the symplectic volume form**: `L_X (σ^n / n!) = (n • η(X)) • (σ^n / n!)`.
-/
theorem lieDeriv_volumeForm_of_isLCSHamiltonian
    {η : SmoothForm I M ℝ 1} {σ : SmoothTwoForm I M}
    (hLCS : SmoothTwoForm.IsLocallyConformalSymplectic η σ)
    {Hfun : C^∞⟮I, M; ℝ⟯} {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : IsLCSHamiltonianVectorField η σ Hfun X) (n : ℕ) :
    SmoothForm.lieDeriv X (σ.volumeForm n) =
      ((n : ℝ) • SmoothForm.evalVectorField η X) • σ.volumeForm n := by
  rw [volumeForm_eq_smul_wedgePow, map_smul,
    lieDeriv_wedgePow_of_isLCSHamiltonian hLCS hX n, smul_comm]

/-- **Repaired intrinsic LCS divergence theorem**: `L_X (dμ) = (n • η(X)) • dμ`. -/
theorem lieDeriv_lcsVolumeForm_of_isLCSHamiltonian
    {η : SmoothForm I M ℝ 1} {σ : SmoothTwoForm I M}
    (hLCS : SmoothTwoForm.IsLocallyConformalSymplectic η σ)
    {Hfun : C^∞⟮I, M; ℝ⟯} {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : IsLCSHamiltonianVectorField η σ Hfun X) (n : ℕ) :
    SmoothForm.lieDeriv X (lcsVolumeForm σ n) =
      ((n : ℝ) • SmoothForm.evalVectorField η X) • lcsVolumeForm σ n := by
  rw [lcsVolumeForm_def, map_smul, lieDeriv_volumeForm_of_isLCSHamiltonian hLCS hX n, smul_comm]

/-- Darboux-coordinate LCS Hamiltonian vector field associated to `φ(q)` and `H(q, p)`. -/
def darbouxLCSHamiltonianField {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ))
    (H : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ) (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i ↦ fderiv ℝ H z (0, Pi.single i 1),
   fun i ↦ -fderiv ℝ H z (Pi.single i 1, 0) -
     ∑ j : Fin n, lcsTwistCoeff (φ z.1) z.2 i j * fderiv ℝ H z (0, Pi.single j 1) +
     H z * φ z.1 i)

/-- First component of `darbouxLCSHamiltonianField`. -/
@[simp]
theorem darbouxLCSHamiltonianField_fst {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ))
    (H : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ) (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    (darbouxLCSHamiltonianField φ H z).1 i = fderiv ℝ H z (0, Pi.single i 1) := by
  rfl

/-- Second component of `darbouxLCSHamiltonianField`. -/
@[simp]
theorem darbouxLCSHamiltonianField_snd {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ))
    (H : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ) (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    (darbouxLCSHamiltonianField φ H z).2 i =
      -fderiv ℝ H z (Pi.single i 1, 0) -
        ∑ j : Fin n, lcsTwistCoeff (φ z.1) z.2 i j * fderiv ℝ H z (0, Pi.single j 1) +
        H z * φ z.1 i := by
  rfl

/-- **Repaired Euclidean divergence identity in Darboux coordinates**: for a `C²` Hamiltonian `H`
and differentiable semi-basic covector field `φ`,
`∑ i (∂q̇_i/∂q^i + ∂ṗ_i/∂p_i) = n * ∑ i φ_i(q) q̇_i`. -/
theorem darbouxLCSHamiltonianField_div_eq {n : ℕ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} {H : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ}
    {q p : Fin n → ℝ} (hH : ContDiffAt ℝ 2 H (q, p)) (hφ : DifferentiableAt ℝ φ q) :
    ∑ i : Fin n,
        (fderiv ℝ (fun z ↦ (darbouxLCSHamiltonianField φ H z).1 i) (q, p) (Pi.single i 1, 0) +
          fderiv ℝ (fun z ↦ (darbouxLCSHamiltonianField φ H z).2 i) (q, p) (0, Pi.single i 1)) =
      (n : ℝ) * ∑ i : Fin n, φ q i * (darbouxLCSHamiltonianField φ H (q, p)).1 i := by
  let z₀ : (Fin n → ℝ) × (Fin n → ℝ) := (q, p)
  have hH1 : DifferentiableAt ℝ H z₀ := hH.differentiableAt (by simp)
  have hHf : DifferentiableAt ℝ (fderiv ℝ H) z₀ :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hsymm : IsSymmSndFDerivAt ℝ H z₀ := hH.isSymmSndFDerivAt (by simp)
  have hφc (k : Fin n) : DifferentiableAt ℝ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ φ z.1 k) z₀ :=
    DifferentiableAt.comp (g := fun x ↦ φ x k) z₀ (differentiableAt_pi.mp hφ k)
      (differentiableAt_fst (𝕜 := ℝ) (E := Fin n → ℝ) (F := Fin n → ℝ))
  have hφd (k i : Fin n) :
      fderiv ℝ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ φ z.1 k) z₀ (0, Pi.single i 1) = 0 := by
    have hc := fderiv_comp (g := fun x ↦ φ x k) z₀ (differentiableAt_pi.mp hφ k)
      (differentiableAt_fst (𝕜 := ℝ) (E := Fin n → ℝ) (F := Fin n → ℝ))
    change fderiv ℝ ((fun x ↦ φ x k) ∘ Prod.fst) z₀ (0, Pi.single i 1) = 0
    rw [hc, ContinuousLinearMap.comp_apply, fderiv_fst, ContinuousLinearMap.coe_fst', map_zero]
  have hpc (k : Fin n) : DifferentiableAt ℝ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.2 k) z₀ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))).differentiableAt
  have hpd (k i : Fin n) :
      fderiv ℝ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.2 k) z₀ (0, Pi.single i 1) =
        (Pi.single i (1 : ℝ) : Fin n → ℝ) k := by
    change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))) z₀ (0, Pi.single i 1) = _
    rw [ContinuousLinearMap.fderiv]; rfl
  have hEv (w : (Fin n → ℝ) × (Fin n → ℝ)) : DifferentiableAt ℝ (fun z ↦ fderiv ℝ H z w) z₀ :=
    (ContinuousLinearMap.apply ℝ ℝ w).differentiableAt.comp z₀ hHf
  have hEvD (w v : (Fin n → ℝ) × (Fin n → ℝ)) :
      fderiv ℝ (fun z ↦ fderiv ℝ H z w) z₀ v = fderiv ℝ (fderiv ℝ H) z₀ v w := by
    have h := fderiv_comp z₀ (ContinuousLinearMap.apply ℝ ℝ w).differentiableAt hHf
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ H) z₀ v = _
    rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]; rfl
  have hterm (i : Fin n) :
      fderiv ℝ (fun z ↦ (darbouxLCSHamiltonianField φ H z).1 i) z₀ (Pi.single i 1, 0) +
        fderiv ℝ (fun z ↦ (darbouxLCSHamiltonianField φ H z).2 i) z₀ (0, Pi.single i 1) =
      -(∑ j : Fin n,
          ((φ q i * (Pi.single i (1 : ℝ) : Fin n → ℝ) j -
              φ q j * (Pi.single i (1 : ℝ) : Fin n → ℝ) i) *
              fderiv ℝ H z₀ (0, Pi.single j 1) +
            lcsTwistCoeff (φ q) p i j *
              fderiv ℝ (fderiv ℝ H) z₀ (0, Pi.single i 1) (0, Pi.single j 1))) +
        fderiv ℝ H z₀ (0, Pi.single i 1) * φ q i := by
    have hAd (j : Fin n) : HasFDerivAt
        (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ lcsTwistCoeff (φ z.1) z.2 i j)
        ((φ q i • fderiv ℝ (fun z ↦ z.2 j) z₀ + p j • fderiv ℝ (fun z ↦ φ z.1 i) z₀) -
          (φ q j • fderiv ℝ (fun z ↦ z.2 i) z₀ + p i • fderiv ℝ (fun z ↦ φ z.1 j) z₀)) z₀ :=
      ((hφc i).hasFDerivAt.fun_mul (hpc j).hasFDerivAt).fun_sub
        ((hφc j).hasFDerivAt.fun_mul (hpc i).hasFDerivAt)
    have hsum : HasFDerivAt
        (fun z ↦ ∑ j : Fin n, lcsTwistCoeff (φ z.1) z.2 i j * fderiv ℝ H z (0, Pi.single j 1))
        (∑ j : Fin n,
          (lcsTwistCoeff (φ q) p i j • fderiv ℝ (fun z ↦ fderiv ℝ H z (0, Pi.single j 1)) z₀ +
            fderiv ℝ H z₀ (0, Pi.single j 1) •
              ((φ q i • fderiv ℝ (fun z ↦ z.2 j) z₀ + p j • fderiv ℝ (fun z ↦ φ z.1 i) z₀) -
                (φ q j • fderiv ℝ (fun z ↦ z.2 i) z₀ +
                  p i • fderiv ℝ (fun z ↦ φ z.1 j) z₀)))) z₀ :=
      HasFDerivAt.fun_sum fun j _ ↦ (hAd j).fun_mul (hEv (0, Pi.single j 1)).hasFDerivAt
    have hall := (((hEv (Pi.single i 1, 0)).hasFDerivAt.fun_neg.fun_sub hsum).fun_add
      (hH1.hasFDerivAt.fun_mul (hφc i).hasFDerivAt)).fderiv
    have hq1 : fderiv ℝ (fun z ↦ (darbouxLCSHamiltonianField φ H z).1 i) z₀ (Pi.single i 1, 0) =
        fderiv ℝ (fderiv ℝ H) z₀ (Pi.single i 1, 0) (0, Pi.single i 1) :=
      hEvD (0, Pi.single i 1) (Pi.single i 1, 0)
    have hp2 : fderiv ℝ (fun z ↦ (darbouxLCSHamiltonianField φ H z).2 i) z₀ (0, Pi.single i 1) =
        -fderiv ℝ (fderiv ℝ H) z₀ (0, Pi.single i 1) (Pi.single i 1, 0) -
          (∑ j : Fin n,
            ((φ q i * (Pi.single i (1 : ℝ) : Fin n → ℝ) j -
                φ q j * (Pi.single i (1 : ℝ) : Fin n → ℝ) i) *
                fderiv ℝ H z₀ (0, Pi.single j 1) +
              lcsTwistCoeff (φ q) p i j *
                fderiv ℝ (fderiv ℝ H) z₀ (0, Pi.single i 1) (0, Pi.single j 1))) +
          fderiv ℝ H z₀ (0, Pi.single i 1) * φ q i := by
      have heq : (fun z ↦ (darbouxLCSHamiltonianField φ H z).2 i) =
          (fun z ↦ (-fderiv ℝ H z (Pi.single i 1, 0) -
            ∑ j : Fin n, lcsTwistCoeff (φ z.1) z.2 i j * fderiv ℝ H z (0, Pi.single j 1)) +
            H z * φ z.1 i) := rfl
      rw [heq, hall]
      simp only [add_apply, sub_apply, neg_apply, sum_apply,
        smul_apply, smul_eq_mul, hEvD, hφd, hpd]
      have hre : ∑ j : Fin n,
          (lcsTwistCoeff (φ q) p i j *
              fderiv ℝ (fderiv ℝ H) z₀ (0, Pi.single i 1) (0, Pi.single j 1) +
            fderiv ℝ H z₀ (0, Pi.single j 1) *
              (φ q i * (Pi.single i (1 : ℝ) : Fin n → ℝ) j + p j * 0 -
                (φ q j * (Pi.single i (1 : ℝ) : Fin n → ℝ) i + p i * 0))) =
          ∑ j : Fin n,
            ((φ q i * (Pi.single i (1 : ℝ) : Fin n → ℝ) j -
                φ q j * (Pi.single i (1 : ℝ) : Fin n → ℝ) i) *
                fderiv ℝ H z₀ (0, Pi.single j 1) +
              lcsTwistCoeff (φ q) p i j *
                fderiv ℝ (fderiv ℝ H) z₀ (0, Pi.single i 1) (0, Pi.single j 1)) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [hre]
    rw [hq1, hp2, hsymm.eq (Pi.single i 1, 0) (0, Pi.single i 1)]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hanti : ∑ i : Fin n, ∑ j : Fin n,
      lcsTwistCoeff (φ q) p i j *
        fderiv ℝ (fderiv ℝ H) z₀ (0, Pi.single i 1) (0, Pi.single j 1) = 0 := by
    have hneg : ∑ i : Fin n, ∑ j : Fin n,
        lcsTwistCoeff (φ q) p i j *
          fderiv ℝ (fderiv ℝ H) z₀ (0, Pi.single i 1) (0, Pi.single j 1) =
        -(∑ i : Fin n, ∑ j : Fin n,
          lcsTwistCoeff (φ q) p i j *
            fderiv ℝ (fderiv ℝ H) z₀ (0, Pi.single i 1) (0, Pi.single j 1)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [lcsTwistCoeff_antisymm _ _ j i, hsymm.eq (0, Pi.single j 1) (0, Pi.single i 1)]; ring
    linarith
  have hlin : ∑ i : Fin n, ∑ j : Fin n,
      (φ q i * (Pi.single i (1 : ℝ) : Fin n → ℝ) j -
          φ q j * (Pi.single i (1 : ℝ) : Fin n → ℝ) i) *
        fderiv ℝ H z₀ (0, Pi.single j 1) =
      (1 - (n : ℝ)) * ∑ i : Fin n, φ q i * fderiv ℝ H z₀ (0, Pi.single i 1) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    have ha : ∑ i : Fin n, ∑ j : Fin n,
        φ q i * (Pi.single i (1 : ℝ) : Fin n → ℝ) j * fderiv ℝ H z₀ (0, Pi.single j 1) =
        ∑ i : Fin n, φ q i * fderiv ℝ H z₀ (0, Pi.single i 1) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Pi.single_apply, mul_ite]
    have hb : ∑ i : Fin n, ∑ j : Fin n,
        φ q j * (Pi.single i (1 : ℝ) : Fin n → ℝ) i * fderiv ℝ H z₀ (0, Pi.single j 1) =
        (n : ℝ) * ∑ j : Fin n, φ q j * fderiv ℝ H z₀ (0, Pi.single j 1) := by
      simp only [Pi.single_eq_same, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_fin]
    rw [ha, hb]; ring
  simp only [Finset.sum_add_distrib, hanti, add_zero, hlin, darbouxLCSHamiltonianField_fst]
  have htail : ∑ i : Fin n, fderiv ℝ H z₀ (0, Pi.single i 1) * φ q i =
      ∑ i : Fin n, φ q i * fderiv ℝ H z₀ (0, Pi.single i 1) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [htail]; ring

end RepairedDivergence

/-! ### Section 5: Counterexample to the Factor `n / 2` in the Divergence Formula -/

section DivergenceCounterexample

/-- Conformal factor `σ(q) = q₀` on `ℝ¹` for the divergence counterexample on `T*ℝ`. -/
def counterexampleSigma : C^∞⟮𝓘(ℝ, Fin 1 → ℝ), Fin 1 → ℝ; ℝ⟯ :=
  ⟨fun q ↦ q 0,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).contDiff.contMDiff⟩

/-- Pointwise evaluation of `counterexampleSigma`. -/
@[simp]
theorem counterexampleSigma_apply (q : Fin 1 → ℝ) : counterexampleSigma q = q 0 := by
  rfl

/-- Hamiltonian `H(q, p) = p₀` on `T*ℝ` for the divergence counterexample. -/
def counterexampleH :
    C^∞⟮𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)), (Fin 1 → ℝ) × (Fin 1 → ℝ); ℝ⟯ :=
  ⟨fun z ↦ z.2 0,
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).contDiff.contMDiff⟩

/-- Pointwise evaluation of `counterexampleH`. -/
@[simp]
theorem counterexampleH_apply (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : counterexampleH z = z.2 0 := by
  rfl

/-- Smooth LCS Hamiltonian vector field `ξ_H(q, p) = (1, p)` on `T*ℝ`. -/
def counterexampleField :
    Cₛ^∞⟮𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)); (Fin 1 → ℝ) × (Fin 1 → ℝ),
      (TangentSpace 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
        (Fin 1 → ℝ) × (Fin 1 → ℝ) → Type _)⟯ :=
  ⟨fun z ↦ (NormedSpace.fromTangentSpace z).symm (fun _ ↦ (1 : ℝ), z.2), by
    have hmap : ContDiff ℝ ∞ (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        ((fun _ : Fin 1 ↦ (1 : ℝ)), z.2)) :=
      contDiff_const.prodMk contDiff_snd
    have hpair : ContMDiff 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ))
        𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)).tangent ∞
        (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (z, ((fun _ : Fin 1 ↦ (1 : ℝ)), z.2))) :=
      contMDiff_id.prodMk hmap.contMDiff
    rw [chartedSpaceSelf_prod] at hpair
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hpair⟩

/-- Pointwise evaluation of `counterexampleField`. -/
@[simp]
theorem counterexampleField_apply (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    counterexampleField z = (NormedSpace.fromTangentSpace z).symm (fun _ ↦ (1 : ℝ), z.2) := by
  rfl

private theorem fderiv_counterexampleSigma (q : Fin 1 → ℝ) :
    fderiv ℝ counterexampleSigma q (Pi.single 0 1) = 1 := by
  have hL : (counterexampleSigma : (Fin 1 → ℝ) → ℝ) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) :=
    funext counterexampleSigma_apply
  rw [hL, ContinuousLinearMap.fderiv]; simp

private theorem fderiv_counterexampleH (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    fderiv ℝ counterexampleH z (0, Pi.single 0 1) = 1 ∧
      fderiv ℝ counterexampleH z (Pi.single 0 1, 0) = 0 := by
  have hL : (counterexampleH : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) :=
    funext counterexampleH_apply
  rw [hL, ContinuousLinearMap.fderiv]; simp

/-- `counterexampleField` is LCS Hamiltonian for `counterexampleH` on `T*ℝ`. -/
theorem counterexample_isLCSHamiltonian :
    IsLCSHamiltonianVectorField
      (darbouxLeeForm counterexampleSigma)
      (darbouxTwistedForm counterexampleSigma)
      counterexampleH counterexampleField := by
  rw [isLCSHamiltonianVectorField_darbouxTwistedForm_iff]
  intro q p i; fin_cases i
  simp [fderiv_counterexampleSigma, fderiv_counterexampleH, NormedSpace.fromTangentSpace_symm_apply]

/-- **Counterexample refuting the factor `n / 2` in the divergence formula**: on `T*ℝ` (`n = 1`)
with `σ(q) = q`, `φ = dq`, `H(q, p) = p`, and `ξ_H(q, p) = (1, p)`, we have `⟨φ, ξ_H⟩ = 1`,
`L_{ξ_H}(dμ) = 1 • dμ ≠ ((1/2) * 1 • ⟨φ, ξ_H⟩) • dμ`, and coordinate divergence `1 ≠ 1/2`. -/
theorem counterexample_div_ne_half :
    let η := darbouxLeeForm counterexampleSigma
    let Ω := darbouxTwistedForm counterexampleSigma
    let X := counterexampleField
    (∀ z, SmoothForm.evalVectorField η X z = 1) ∧
    SmoothForm.lieDeriv X (lcsVolumeForm Ω 1) = (1 : ℝ) • lcsVolumeForm Ω 1 ∧
    SmoothForm.lieDeriv X (lcsVolumeForm Ω 1) ≠
      (((1 / 2 : ℝ) * (1 : ℕ)) • SmoothForm.evalVectorField η X) • lcsVolumeForm Ω 1 ∧
    (∑ i : Fin 1,
        (fderiv ℝ (fun z ↦ (darbouxLCSHamiltonianField (fun _ _ ↦ 1) counterexampleH z).1 i)
            (0, 0) (Pi.single i 1, 0) +
          fderiv ℝ (fun z ↦ (darbouxLCSHamiltonianField (fun _ _ ↦ 1) counterexampleH z).2 i)
            (0, 0) (0, Pi.single i 1))) = 1 ∧
    ((1 / 2 : ℝ) * (1 : ℕ) * 1 ≠ 1) := by
  intro η Ω X
  have hLCS : SmoothTwoForm.IsLocallyConformalSymplectic η Ω :=
    isLocallyConformalSymplectic_darbouxTwistedForm counterexampleSigma
  have heval : ∀ z, SmoothForm.evalVectorField η X z = 1 := fun ⟨q, p⟩ ↦ by
    dsimp only [η, X]
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply,
      darbouxLeeForm_apply]
    simp [fderiv_counterexampleSigma]
  have heval_one : SmoothForm.evalVectorField η X = 1 := by ext z; exact heval z
  have hlie : SmoothForm.lieDeriv X (lcsVolumeForm Ω 1) = (1 : ℝ) • lcsVolumeForm Ω 1 := by
    rw [lieDeriv_lcsVolumeForm_of_isLCSHamiltonian hLCS counterexample_isLCSHamiltonian 1,
      Nat.cast_one, one_smul, heval_one, one_smul, one_smul]
  have hne : SmoothForm.lieDeriv X (lcsVolumeForm Ω 1) ≠
      (((1 / 2 : ℝ) * (1 : ℕ)) • SmoothForm.evalVectorField η X) • lcsVolumeForm Ω 1 := by
    intro heq
    have hfin : Module.finrank ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) = 2 * 1 := by
      simp [Module.finrank_prod]
    have hvol_ne := (isNondegenerate_iff_lcsVolumeForm_apply_ne_zero Ω hfin).mp
      hLCS.isNondegenerate (0, 0)
    have hpt := congrArg (fun (α : SmoothForm _ _ ℝ (2 * 1)) ↦ α.1 (0, 0)) (hlie.symm.trans heq)
    rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, one_smul, SmoothForm.coe_smul_contMDiffMap,
      heval_one] at hpt
    dsimp only at hpt
    have hc : (((1 / 2 : ℝ) * (1 : ℕ)) •
        (1 : C^∞⟮𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)), (Fin 1 → ℝ) × (Fin 1 → ℝ); ℝ⟯)) (0, 0) =
        1 / 2 := by
      change ((1 / 2 : ℝ) * (1 : ℕ)) * 1 = 1 / 2; norm_num
    rw [hc] at hpt
    have hsub : ((1 : ℝ) - 1 / 2) • (lcsVolumeForm Ω 1).1 (0, 0) = 0 := by
      rw [sub_smul, one_smul, ← hpt, sub_self]
    exact hvol_ne ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  have hdiv : (∑ i : Fin 1,
      (fderiv ℝ (fun z ↦ (darbouxLCSHamiltonianField (fun _ _ ↦ 1) counterexampleH z).1 i)
          (0, 0) (Pi.single i 1, 0) +
        fderiv ℝ (fun z ↦ (darbouxLCSHamiltonianField (fun _ _ ↦ 1) counterexampleH z).2 i)
          (0, 0) (0, Pi.single i 1))) = 1 := by
    have hH2 : ContDiffAt ℝ 2 (counterexampleH : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ) (0, 0) :=
      (counterexampleH.contMDiff.contDiff.contDiffAt).of_le (by simp)
    rw [darbouxLCSHamiltonianField_div_eq hH2
      (differentiableAt_const (c := fun _ : Fin 1 ↦ (1 : ℝ)))]
    simp [(fderiv_counterexampleH (0, 0)).1]
  exact ⟨heval, hlie, hne, hdiv, by norm_num⟩

end DivergenceCounterexample

end Papers.arxiv_2403_00312
