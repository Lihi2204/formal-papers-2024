module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermina Fongi, María Celeste Gonzalez,
   "Proper splittings of Hilbert space operators", arXiv:2403.10247 (v1),
   https://arxiv.org/abs/2403.10247, DOI: https://doi.org/10.1016/j.jmaa.2024.129093.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2403_10247.Defs
public import Papers.arxiv_2403_10247.GeneralSplitting
public import Papers.arxiv_2403_10247.Preliminaries
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal

/-!
# Proper Splittings Applied to Symmetric Approximations of Frames

Application of proper operator splittings to iterative computation of the synthesis operator of
the symmetric approximation of a Hilbert-space frame in *Proper splittings of Hilbert space
operators* by Guillermina Fongi and María Celeste Gonzalez (`arXiv:2403.10247v1`), proved under
standard Lean axioms:

## Main declarations

- `polarSplitting_isCompactOperator_tfae`: four-way equivalence of compactness of
  `U_T* ∘L V`, `|T|⁺ - P_{T*}`, `|T| - P_{T*}`, and `U_T - T` for the polar proper splitting
  `T = U_T - V` of a closed-range Hilbert-space operator `T`.
- `IsSubspaceFrame`, `IsTightSubspaceFrame`, `IsNormalizedTightSubspaceFrame`,
  `FramesWeaklySimilar`, `IsSymmetricFrameApproximation`: canonical definitions and equivalences
  for subspace frames, tight and normalized tight frames, weak similarity, and symmetric frame
  approximations on closed subspaces of a Hilbert space, bridged to
  `InnerProductSpace.IsHilbertFrame`.
- `lp2NatBasis`, `subspaceSynthesisCLM`, `polarFrame_isSymmetricFrameApproximation`: the standard
  orthonormal basis of `ℓ²(ℕ, ℂ)`, the synthesis operator `F : ℓ²(ℕ, ℂ) →L[ℂ] H` with closed
  range `S`, and the Frank–Paulsen–Tiballi theorem showing that when `P_{F*} - |F|` has finite
  Hilbert–Schmidt energy, `v_i = U_F e_i` is a normalized tight frame for `S` weakly similar to
  `f` with synthesis operator `U_F` that minimizes `∑' i, ‖u_i - f_i‖ ^ 2` over all weakly
  similar normalized tight frames.
- `rightFactorThru_modulus_eq_adjoint_polarFactor`, `polarFactor_modulus_eq_rangeProj_adjoint`,
  `projSplittingConverges_modulus_iff_norm_lt_one`, `frameSymmApproxIter`,
  `frameSymmApproxIter_tendsto_adjoint_synthesis`,
  `splittingIter_modulus_tendsto_adjoint_synthesis`: identification of `U_F*` as the Douglas
  reduced solution of `|F| ∘L X = F*`, coincidence of the projection and polar proper splittings
  of `|F|`, norm characterization of convergence, and operator-norm convergence of the affine
  iteration `X_{k+1} = (P_{F*} - |F|) ∘L X_k + F*` to the adjoint synthesis operator of the
  symmetric approximation.
- `projSplittingConverges_modulus_of_nonneg_of_hilbertSchmidt`,
  `exists_subspaceFrame_norm_lt_one_not_nonneg`: sufficiency of positivity plus Hilbert–Schmidt
  membership of `P_{F*} - |F|` for convergence, together with an explicit infinite-dimensional
  frame on `ℓ²(ℕ, ℂ)` satisfying `P_{F*} - |F| ∈ ℒ²` and `‖P_{F*} - |F|‖ = 1 / 2 < 1` while
  failing `0 ≤ P_{F*} - |F|`.

## Source correspondence

- `main.tex`, Subsection 6.1 (`An application to symmetric
  approximations of frames`, lines 882–936): four-way compactness proposition for the polar
  proper splitting (lines 886–903), subspace frames, weak similarity, symmetric approximations,
  synthesis operator, and Frank–Paulsen–Tiballi optimality (lines 906–920), iterative convergence
  proposition for `X^{i+1} = (P_{F*} - |F|) X^i + F*` (lines 922–932), and positivity comparison
  remark (lines 934–936).
-/

public section

open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2403_10247

private lemma starProjection_congr_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V : Submodule ℂ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h; rfl

/-! ### 1. Compactness equivalences for the polar proper splitting -/

section PolarCompactness

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private lemma adjoint_polarFactor_comp_polarSplittingRest_aux (T : H →L[ℂ] H) :
    T.polarFactor.adjoint ∘L polarSplittingRest T = rangeProj T.adjoint - T.modulus := by
  rw [polarSplittingRest_def, ContinuousLinearMap.comp_sub, T.adjoint_polarFactor_comp_polarFactor,
    T.adjoint_polarFactor_comp, rangeProj_adjoint_eq_starProjection_ker_orthogonal]

private lemma rangeProj_modulus_eq_rangeProj_adjoint (T : H₁ →L[ℂ] H₂) :
    rangeProj T.modulus = rangeProj T.adjoint := by
  rw [← rangeProj_eq_of_isSelfAdjoint T.isSelfAdjoint_modulus,
    rangeProj_adjoint_eq_starProjection_ker_orthogonal,
    rangeProj_adjoint_eq_starProjection_ker_orthogonal]
  exact starProjection_congr_aux (congrArg Submodule.orthogonal T.ker_modulus)

private lemma polarFactor_comp_rangeProj_adjoint (T : H₁ →L[ℂ] H₂) :
    T.polarFactor ∘L rangeProj T.adjoint = T.polarFactor := by
  have hproj : rangeProj T.adjoint = rangeProj T.polarFactor.adjoint := by
    rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal,
      rangeProj_adjoint_eq_starProjection_ker_orthogonal]
    exact starProjection_congr_aux (congrArg Submodule.orthogonal T.ker_polarFactor.symm)
  rw [hproj, self_comp_rangeProj_adjoint]

private lemma rangeProj_adjoint_comp_modulus (T : H₁ →L[ℂ] H₂) :
    rangeProj T.adjoint ∘L T.modulus = T.modulus := by
  rw [← rangeProj_modulus_eq_rangeProj_adjoint, rangeProj_comp_self]

private lemma modulus_comp_rangeProj_adjoint (T : H₁ →L[ℂ] H₂) :
    T.modulus ∘L rangeProj T.adjoint = T.modulus := by
  rw [← rangeProj_modulus_eq_rangeProj_adjoint,
    ← rangeProj_eq_of_isSelfAdjoint T.isSelfAdjoint_modulus, self_comp_rangeProj_adjoint]

omit [CompleteSpace H] in
private lemma isCompactOperator_sub_comm {A B : H →L[ℂ] H} :
    IsCompactOperator (A - B) ↔ IsCompactOperator (B - A) := by
  have h1 : (-1 : H →L[ℂ] H) ∘L (A - B) = B - A := by ext x; simp; abel
  have h2 : (-1 : H →L[ℂ] H) ∘L (B - A) = A - B := by ext x; simp; abel
  exact ⟨fun h ↦ h1 ▸ h.clm_comp (-1 : H →L[ℂ] H), fun h ↦ h2 ▸ h.clm_comp (-1 : H →L[ℂ] H)⟩

/-- Four-way compactness characterization for the polar proper splitting
`T = T.polarFactor - polarSplittingRest T` of a closed-range operator `T : H →L[ℂ] H`:
compactness of `T.polarFactor.adjoint ∘L polarSplittingRest T`,
`T.modulus.moorePenrose _ - rangeProj T.adjoint`, `T.modulus - rangeProj T.adjoint`, and
`T.polarFactor - T` are all equivalent. -/
theorem polarSplitting_isCompactOperator_tfae {T : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) :
    [IsCompactOperator (T.polarFactor.adjoint ∘L polarSplittingRest T),
      IsCompactOperator
        (T.modulus.moorePenrose (T.isClosed_range_modulus_of_isClosed_range hT) -
          rangeProj T.adjoint),
      IsCompactOperator (T.modulus - rangeProj T.adjoint),
      IsCompactOperator (T.polarFactor - T)].TFAE := by
  let hM := T.isClosed_range_modulus_of_isClosed_range hT
  have hgen := properSplitting_isCompactOperator_tfae hT (isProperSplitting_polar hT)
  dsimp only at hgen
  tfae_have 1 ↔ 4 := by
    conv_rhs => rw [← polarSplittingRest_def]
    rw [← moorePenrose_polarFactor T ((isProperSplitting_polar hT).isClosed_range hT)]
    exact hgen.out 2 3
  tfae_have 2 → 3
  | hcomp => by
    have hneg : IsCompactOperator (rangeProj T.adjoint - T.modulus.moorePenrose hM) :=
      isCompactOperator_sub_comm.mp hcomp
    have hid : T.modulus ∘L (rangeProj T.adjoint - T.modulus.moorePenrose hM) =
        T.modulus - rangeProj T.adjoint := by
      rw [ContinuousLinearMap.comp_sub, modulus_comp_rangeProj_adjoint,
        comp_moorePenrose_eq_rangeProj hM, rangeProj_modulus_eq_rangeProj_adjoint]
    rw [← hid]
    exact hneg.clm_comp T.modulus
  tfae_have 3 → 2
  | hcomp => by
    have hneg : IsCompactOperator (rangeProj T.adjoint - T.modulus) :=
      isCompactOperator_sub_comm.mp hcomp
    have hmp_proj : T.modulus.moorePenrose hM ∘L rangeProj T.adjoint =
        T.modulus.moorePenrose hM := by
      calc T.modulus.moorePenrose hM ∘L rangeProj T.adjoint
          = T.modulus.moorePenrose hM ∘L (T.modulus ∘L T.modulus.moorePenrose hM) := by
              rw [comp_moorePenrose_eq_rangeProj hM, rangeProj_modulus_eq_rangeProj_adjoint]
        _ = (T.modulus.moorePenrose hM ∘L T.modulus) ∘L T.modulus.moorePenrose hM :=
              (ContinuousLinearMap.comp_assoc _ _ _).symm
        _ = T.modulus.moorePenrose hM :=
              ContinuousLinearMap.coe_injective
                (T.modulus.isMoorePenroseInverse_moorePenrose hM).comp_comp_self'
    have hid : T.modulus.moorePenrose hM ∘L (rangeProj T.adjoint - T.modulus) =
        T.modulus.moorePenrose hM - rangeProj T.adjoint := by
      rw [ContinuousLinearMap.comp_sub, hmp_proj, moorePenrose_comp_eq_rangeProj_adjoint hM,
        rangeProj_eq_of_isSelfAdjoint T.isSelfAdjoint_modulus,
        rangeProj_modulus_eq_rangeProj_adjoint]
    rw [← hid]
    exact hneg.clm_comp (T.modulus.moorePenrose hM)
  tfae_have 3 → 4
  | hcomp => by
    have hneg : IsCompactOperator (rangeProj T.adjoint - T.modulus) :=
      isCompactOperator_sub_comm.mp hcomp
    have hid : T.polarFactor ∘L (rangeProj T.adjoint - T.modulus) = T.polarFactor - T := by
      rw [ContinuousLinearMap.comp_sub, polarFactor_comp_rangeProj_adjoint,
        T.polarFactor_comp_modulus]
    rw [← hid]
    exact hneg.clm_comp T.polarFactor
  tfae_have 4 → 3
  | hcomp => by
    rw [isCompactOperator_sub_comm, ← adjoint_polarFactor_comp_polarSplittingRest_aux,
      polarSplittingRest_def]
    exact hcomp.clm_comp T.polarFactor.adjoint
  tfae_finish

end PolarCompactness

/-! ### 2. Subspace frames, weak similarity, symmetric approximations, and synthesis operator -/

section SubspaceFramesDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A sequence `f : ℕ → H` is a frame with bounds `A, B` for a subspace `S : Submodule ℂ H` if
every `f i` lies in `S`, `0 < A ≤ B`, and every `x ∈ S` satisfies
`A * ‖x‖ ^ 2 ≤ ∑' i, ‖⟪x, f i⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2` with summable analysis squares. -/
def IsSubspaceFrame (S : Submodule ℂ H) (f : ℕ → H) (A B : ℝ) : Prop :=
  (∀ i, f i ∈ S) ∧ 0 < A ∧ A ≤ B ∧
    ∀ x ∈ S, Summable (fun i ↦ ‖⟪x, f i⟫_ℂ‖ ^ 2) ∧
      A * ‖x‖ ^ 2 ≤ (∑' i, ‖⟪x, f i⟫_ℂ‖ ^ 2) ∧
      (∑' i, ‖⟪x, f i⟫_ℂ‖ ^ 2) ≤ B * ‖x‖ ^ 2

/-- Definitional equality for `IsSubspaceFrame`. -/
theorem isSubspaceFrame_def (S : Submodule ℂ H) (f : ℕ → H) (A B : ℝ) :
    IsSubspaceFrame S f A B =
      ((∀ i, f i ∈ S) ∧ 0 < A ∧ A ≤ B ∧
        ∀ x ∈ S, Summable (fun i ↦ ‖⟪x, f i⟫_ℂ‖ ^ 2) ∧
          A * ‖x‖ ^ 2 ≤ (∑' i, ‖⟪x, f i⟫_ℂ‖ ^ 2) ∧
          (∑' i, ‖⟪x, f i⟫_ℂ‖ ^ 2) ≤ B * ‖x‖ ^ 2) := by rfl

@[simp, grind =] theorem isSubspaceFrame_iff {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ} :
    IsSubspaceFrame S f A B ↔
      (∀ i, f i ∈ S) ∧ 0 < A ∧ A ≤ B ∧
        ∀ x ∈ S, Summable (fun i ↦ ‖⟪x, f i⟫_ℂ‖ ^ 2) ∧
          A * ‖x‖ ^ 2 ≤ (∑' i, ‖⟪x, f i⟫_ℂ‖ ^ 2) ∧
          (∑' i, ‖⟪x, f i⟫_ℂ‖ ^ 2) ≤ B * ‖x‖ ^ 2 := by rfl

/-- Every vector of a subspace frame `hf : IsSubspaceFrame S f A B` belongs to `S`. -/
theorem IsSubspaceFrame.mem {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ}
    (hf : IsSubspaceFrame S f A B) (i : ℕ) : f i ∈ S :=
  (isSubspaceFrame_iff.mp hf).1 i

/-- Equivalence between `IsSubspaceFrame S f A B` and `InnerProductSpace.IsHilbertFrame` on the
submodule `S` equipped with its induced inner product. -/
theorem isSubspaceFrame_iff_isHilbertFrame_subtype {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ} :
    IsSubspaceFrame S f A B ↔
      ∃ hfS : ∀ i, f i ∈ S,
        InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ (⟨f i, hfS i⟩ : S)) A B := by
  rw [isSubspaceFrame_iff]
  constructor
  · rintro ⟨hfS, hA, hAB, hbounds⟩
    refine ⟨hfS, ?_⟩
    rw [InnerProductSpace.isHilbertFrame_iff]
    refine ⟨hA, hAB, fun x ↦ ?_⟩
    have hnorm_eq : (fun i : ℕ ↦ ‖⟪(⟨f i, hfS i⟩ : S), x⟫_ℂ‖ ^ 2) =
        fun i : ℕ ↦ ‖⟪(x : H), f i⟫_ℂ‖ ^ 2 := by
      ext i
      rw [Submodule.coe_inner, norm_inner_symm]
    rw [hnorm_eq, ← Submodule.norm_coe x]
    exact hbounds x.1 x.2
  · rintro ⟨hfS, hf⟩
    rw [InnerProductSpace.isHilbertFrame_iff] at hf
    rcases hf with ⟨hA, hAB, hbounds⟩
    refine ⟨hfS, hA, hAB, fun x hx ↦ ?_⟩
    have h := hbounds ⟨x, hx⟩
    have hnorm_eq : (fun i : ℕ ↦ ‖⟪(⟨f i, hfS i⟩ : S), (⟨x, hx⟩ : S)⟫_ℂ‖ ^ 2) =
        fun i : ℕ ↦ ‖⟪x, f i⟫_ℂ‖ ^ 2 := by
      ext i
      rw [Submodule.coe_inner, norm_inner_symm]
    rw [hnorm_eq] at h
    exact h

/-- Underlying `InnerProductSpace.IsHilbertFrame` on `S` induced by `hf : IsSubspaceFrame S f A B`.
-/
theorem IsSubspaceFrame.isHilbertFrame_subtype {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ}
    (hf : IsSubspaceFrame S f A B) :
    InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ (⟨f i, hf.mem i⟩ : S)) A B := by
  obtain ⟨_, h⟩ := isSubspaceFrame_iff_isHilbertFrame_subtype.mp hf
  exact h

/-- A sequence `f : ℕ → H` is a tight frame with bound `A` for `S` if `IsSubspaceFrame S f A A`. -/
def IsTightSubspaceFrame (S : Submodule ℂ H) (f : ℕ → H) (A : ℝ) : Prop :=
  IsSubspaceFrame S f A A

/-- Definitional equality for `IsTightSubspaceFrame`. -/
theorem isTightSubspaceFrame_def (S : Submodule ℂ H) (f : ℕ → H) (A : ℝ) :
    IsTightSubspaceFrame S f A = IsSubspaceFrame S f A A := by rfl

@[simp, grind =] theorem isTightSubspaceFrame_iff {S : Submodule ℂ H} {f : ℕ → H} {A : ℝ} :
    IsTightSubspaceFrame S f A ↔ IsSubspaceFrame S f A A := by rfl

/-- Every `IsTightSubspaceFrame S f A` is an `(A, A)`-subspace frame. -/
theorem IsTightSubspaceFrame.isSubspaceFrame {S : Submodule ℂ H} {f : ℕ → H} {A : ℝ}
    (hf : IsTightSubspaceFrame S f A) : IsSubspaceFrame S f A A := hf

/-- Equivalence between `IsTightSubspaceFrame` and `InnerProductSpace.IsTightFrame` on `S`. -/
theorem isTightSubspaceFrame_iff_isTightFrame_subtype {S : Submodule ℂ H} {f : ℕ → H} {A : ℝ} :
    IsTightSubspaceFrame S f A ↔
      ∃ hfS : ∀ i, f i ∈ S,
        InnerProductSpace.IsTightFrame ℂ (fun i ↦ (⟨f i, hfS i⟩ : S)) A := by
  simp only [isTightSubspaceFrame_iff, InnerProductSpace.isTightFrame_iff,
    isSubspaceFrame_iff_isHilbertFrame_subtype]

/-- A sequence `f : ℕ → H` is a normalized tight (Parseval) frame for `S` if
`IsSubspaceFrame S f 1 1`. -/
def IsNormalizedTightSubspaceFrame (S : Submodule ℂ H) (f : ℕ → H) : Prop :=
  IsSubspaceFrame S f 1 1

/-- Definitional equality for `IsNormalizedTightSubspaceFrame`. -/
theorem isNormalizedTightSubspaceFrame_def (S : Submodule ℂ H) (f : ℕ → H) :
    IsNormalizedTightSubspaceFrame S f = IsSubspaceFrame S f 1 1 := by rfl

@[simp, grind =] theorem isNormalizedTightSubspaceFrame_iff {S : Submodule ℂ H} {f : ℕ → H} :
    IsNormalizedTightSubspaceFrame S f ↔ IsSubspaceFrame S f 1 1 := by rfl

/-- Every `IsNormalizedTightSubspaceFrame S f` is a `(1, 1)`-subspace frame. -/
theorem IsNormalizedTightSubspaceFrame.isSubspaceFrame {S : Submodule ℂ H} {f : ℕ → H}
    (hf : IsNormalizedTightSubspaceFrame S f) : IsSubspaceFrame S f 1 1 := hf

/-- Equivalence between `IsNormalizedTightSubspaceFrame` and `InnerProductSpace.IsParsevalFrame`
on `S`. -/
theorem isNormalizedTightSubspaceFrame_iff_isParsevalFrame_subtype {S : Submodule ℂ H}
    {f : ℕ → H} :
    IsNormalizedTightSubspaceFrame S f ↔
      ∃ hfS : ∀ i, f i ∈ S,
        InnerProductSpace.IsParsevalFrame ℂ (fun i ↦ (⟨f i, hfS i⟩ : S)) := by
  simp only [isNormalizedTightSubspaceFrame_iff, InnerProductSpace.isParsevalFrame_iff,
    isSubspaceFrame_iff_isHilbertFrame_subtype]

/-- Two sequences `f, g : ℕ → H` in subspaces `S, T : Submodule ℂ H` are weakly similar if there
exists a bounded linear isomorphism `e : S ≃L[ℂ] T` mapping `f i` to `g i` for every `i : ℕ`. -/
def FramesWeaklySimilar (S T : Submodule ℂ H) (f g : ℕ → H) : Prop :=
  (∀ i, f i ∈ S) ∧ (∀ i, g i ∈ T) ∧
    ∃ e : S ≃L[ℂ] T, ∀ (i : ℕ) (hfi : f i ∈ S), (e ⟨f i, hfi⟩ : H) = g i

/-- Definitional equality for `FramesWeaklySimilar`. -/
theorem framesWeaklySimilar_def (S T : Submodule ℂ H) (f g : ℕ → H) :
    FramesWeaklySimilar S T f g =
      ((∀ i, f i ∈ S) ∧ (∀ i, g i ∈ T) ∧
        ∃ e : S ≃L[ℂ] T, ∀ (i : ℕ) (hfi : f i ∈ S), (e ⟨f i, hfi⟩ : H) = g i) := by rfl

@[simp, grind =] theorem framesWeaklySimilar_iff {S T : Submodule ℂ H} {f g : ℕ → H} :
    FramesWeaklySimilar S T f g ↔
      (∀ i, f i ∈ S) ∧ (∀ i, g i ∈ T) ∧
        ∃ e : S ≃L[ℂ] T, ∀ (i : ℕ) (hfi : f i ∈ S), (e ⟨f i, hfi⟩ : H) = g i := by rfl

/-- Symmetry of weak similarity of subspace sequences. -/
theorem FramesWeaklySimilar.symm {S T : Submodule ℂ H} {f g : ℕ → H}
    (h : FramesWeaklySimilar S T f g) :
    FramesWeaklySimilar T S g f := by
  rcases h with ⟨hf, hg, e, he⟩
  refine ⟨hg, hf, e.symm, fun i hgi ↦ ?_⟩
  have hsub : e ⟨f i, hf i⟩ = ⟨g i, hgi⟩ := Subtype.ext (he i (hf i))
  exact congrArg Subtype.val ((e.symm_apply_eq).mpr hsub.symm)

/-- A sequence `v : ℕ → H` in a closed subspace `T` is a symmetric approximation of a frame `f` in
`S` if `v` is a normalized tight frame for `T` weakly similar to `f` with
`Summable (fun i ↦ ‖v i - f i‖ ^ 2)` and minimizing `∑' i, ‖u i - f i‖ₑ ^ 2` among all normalized
tight frames `u` on closed subspaces `T'` weakly similar to `f`. -/
def IsSymmetricFrameApproximation (S T : Submodule ℂ H) (f v : ℕ → H) : Prop :=
  IsClosed (T : Set H) ∧
    IsNormalizedTightSubspaceFrame T v ∧
    FramesWeaklySimilar S T f v ∧
    Summable (fun i : ℕ ↦ ‖v i - f i‖ ^ 2) ∧
    ∀ (T' : Submodule ℂ H), IsClosed (T' : Set H) → ∀ u : ℕ → H,
      IsNormalizedTightSubspaceFrame T' u → FramesWeaklySimilar S T' f u →
        (∑' i : ℕ, ‖v i - f i‖ₑ ^ 2) ≤ ∑' i : ℕ, ‖u i - f i‖ₑ ^ 2

/-- Definitional equality for `IsSymmetricFrameApproximation`. -/
theorem isSymmetricFrameApproximation_def (S T : Submodule ℂ H) (f v : ℕ → H) :
    IsSymmetricFrameApproximation S T f v =
      (IsClosed (T : Set H) ∧
        IsNormalizedTightSubspaceFrame T v ∧
        FramesWeaklySimilar S T f v ∧
        Summable (fun i : ℕ ↦ ‖v i - f i‖ ^ 2) ∧
        ∀ (T' : Submodule ℂ H), IsClosed (T' : Set H) → ∀ u : ℕ → H,
          IsNormalizedTightSubspaceFrame T' u → FramesWeaklySimilar S T' f u →
            (∑' i : ℕ, ‖v i - f i‖ₑ ^ 2) ≤ ∑' i : ℕ, ‖u i - f i‖ₑ ^ 2) := by rfl

@[simp, grind =] theorem isSymmetricFrameApproximation_iff {S T : Submodule ℂ H}
    {f v : ℕ → H} :
    IsSymmetricFrameApproximation S T f v ↔
      IsClosed (T : Set H) ∧
        IsNormalizedTightSubspaceFrame T v ∧
        FramesWeaklySimilar S T f v ∧
        Summable (fun i : ℕ ↦ ‖v i - f i‖ ^ 2) ∧
        ∀ (T' : Submodule ℂ H), IsClosed (T' : Set H) → ∀ u : ℕ → H,
          IsNormalizedTightSubspaceFrame T' u → FramesWeaklySimilar S T' f u →
            (∑' i : ℕ, ‖v i - f i‖ₑ ^ 2) ≤ ∑' i : ℕ, ‖u i - f i‖ₑ ^ 2 := by rfl

private lemma enorm_sq_eq_ofReal_norm_sq {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg x), ofReal_norm]

private lemma tsum_enorm_sq_eq_ofReal_tsum {E : Type*} [SeminormedAddCommGroup E] {g : ℕ → E}
    (hg : Summable (fun i : ℕ ↦ ‖g i‖ ^ 2)) :
    (∑' i : ℕ, ‖g i‖ₑ ^ 2) = ENNReal.ofReal (∑' i : ℕ, ‖g i‖ ^ 2) := by
  simp_rw [enorm_sq_eq_ofReal_norm_sq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hg).symm

/-- Guarded real-series characterization of `IsSymmetricFrameApproximation`: minimizing
`∑' i, ‖u i - f i‖ₑ ^ 2` in `ℝ≥0∞` is equivalent to
`(∑' i, ‖v i - f i‖ ^ 2) ≤ ∑' i, ‖u i - f i‖ ^ 2` for every weakly similar normalized tight frame
`u` with `Summable (fun i ↦ ‖u i - f i‖ ^ 2)`. -/
theorem isSymmetricFrameApproximation_iff_real_tsum {S T : Submodule ℂ H} {f v : ℕ → H} :
    IsSymmetricFrameApproximation S T f v ↔
      IsClosed (T : Set H) ∧
        IsNormalizedTightSubspaceFrame T v ∧
        FramesWeaklySimilar S T f v ∧
        Summable (fun i : ℕ ↦ ‖v i - f i‖ ^ 2) ∧
        ∀ (T' : Submodule ℂ H), IsClosed (T' : Set H) → ∀ u : ℕ → H,
          IsNormalizedTightSubspaceFrame T' u → FramesWeaklySimilar S T' f u →
            Summable (fun i : ℕ ↦ ‖u i - f i‖ ^ 2) →
              (∑' i : ℕ, ‖v i - f i‖ ^ 2) ≤ ∑' i : ℕ, ‖u i - f i‖ ^ 2 := by
  rw [isSymmetricFrameApproximation_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun hv_sum ↦ ⟨fun h T' hT' u hu hsim hu_sum ↦ ?_,
      fun h T' hT' u hu hsim ↦ ?_⟩
  · have hle := h T' hT' u hu hsim
    rw [tsum_enorm_sq_eq_ofReal_tsum hv_sum, tsum_enorm_sq_eq_ofReal_tsum hu_sum] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _)).mp hle
  · by_cases hu_sum : Summable (fun i : ℕ ↦ ‖u i - f i‖ ^ 2)
    · rw [tsum_enorm_sq_eq_ofReal_tsum hv_sum, tsum_enorm_sq_eq_ofReal_tsum hu_sum]
      exact ENNReal.ofReal_le_ofReal (h T' hT' u hu hsim hu_sum)
    · have htop : (∑' i : ℕ, ‖u i - f i‖ₑ ^ 2) = ⊤ := by
        have hcoe : (fun i : ℕ ↦ ‖u i - f i‖ₑ ^ 2) =
            fun i : ℕ ↦ ((‖u i - f i‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
          ext i
          rw [eNorm_eq_nnNorm, ENNReal.coe_pow]
        rw [hcoe, ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
        simpa only [NNReal.coe_pow, coe_nnNorm] using hu_sum
      rw [htop]
      exact le_top

end SubspaceFramesDefs

section SubspaceFramesComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The canonical orthonormal basis `e_i = lp.single 2 i 1` of `ℓ²(ℕ, ℂ)`. -/
noncomputable def lp2NatBasis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  ⟨LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)⟩

/-- Coordinate isomorphism of `lp2NatBasis`. -/
theorem lp2NatBasis_repr :
    lp2NatBasis.repr = LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by rfl

/-- Evaluation of `lp2NatBasis` at `i : ℕ` yields the standard unit vector `lp.single 2 i 1`. -/
@[simp] theorem lp2NatBasis_apply (i : ℕ) : lp2NatBasis i = lp.single 2 i 1 :=
  (lp2NatBasis.repr_symm_single i).symm

/-- The synthesis operator `F : ℓ²(ℕ, ℂ) →L[ℂ] H` associated to a subspace frame
`hf : IsSubspaceFrame S f A B` on a closed subspace `S`, mapping `lp.single 2 i 1` to `f i`. -/
noncomputable def subspaceSynthesisCLM {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ}
    (hS : IsClosed (S : Set H)) (hf : IsSubspaceFrame S f A B) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H :=
  let _ : CompleteSpace S := hS.completeSpace_coe
  S.subtypeL ∘L hf.isHilbertFrame_subtype.isBesselFamily.synthesisCLM

/-- Definitional formula for `subspaceSynthesisCLM` via `S.subtypeL` and `synthesisCLM`. -/
theorem subspaceSynthesisCLM_def {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ}
    (hS : IsClosed (S : Set H)) (hf : IsSubspaceFrame S f A B) :
    let _ : CompleteSpace S := hS.completeSpace_coe
    subspaceSynthesisCLM hS hf =
      S.subtypeL ∘L hf.isHilbertFrame_subtype.isBesselFamily.synthesisCLM := by rfl

/-- Evaluation of `subspaceSynthesisCLM` on `lp.single 2 i c` gives `c • f i`. -/
@[simp] theorem subspaceSynthesisCLM_single {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ}
    (hS : IsClosed (S : Set H)) (hf : IsSubspaceFrame S f A B) (i : ℕ) (c : ℂ) :
    subspaceSynthesisCLM hS hf (lp.single 2 i c) = c • f i := by
  let _ : CompleteSpace S := hS.completeSpace_coe
  rw [subspaceSynthesisCLM_def, ContinuousLinearMap.comp_apply,
    InnerProductSpace.IsBesselFamily.synthesisCLM_single]
  rfl

/-- Evaluation of `subspaceSynthesisCLM` on the canonical basis vector `lp2NatBasis i` gives `f i`.
-/
theorem subspaceSynthesisCLM_lp2NatBasis {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ}
    (hS : IsClosed (S : Set H)) (hf : IsSubspaceFrame S f A B) (i : ℕ) :
    subspaceSynthesisCLM hS hf (lp2NatBasis i) = f i := by
  rw [lp2NatBasis_apply, subspaceSynthesisCLM_single, one_smul]

/-- Uniqueness characterization of `subspaceSynthesisCLM` by its values on standard unit vectors.
-/
theorem eq_subspaceSynthesisCLM_iff {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ}
    (hS : IsClosed (S : Set H)) (hf : IsSubspaceFrame S f A B)
    {G : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H} :
    G = subspaceSynthesisCLM hS hf ↔ ∀ i : ℕ, G (lp.single 2 i 1) = f i := by
  constructor
  · rintro rfl i
    rw [subspaceSynthesisCLM_single, one_smul]
  · intro hG
    refine lp.ext_continuousLinearMap (by norm_num) fun i ↦ ?_
    refine ContinuousLinearMap.ext fun c ↦ ?_
    change G (lp.single 2 i c) = subspaceSynthesisCLM hS hf (lp.single 2 i c)
    have hsingle : lp.single 2 i c = c • lp2NatBasis i := by
      rw [lp2NatBasis_apply]
      ext j
      simp [lp.single_apply, Pi.single_apply]
    rw [hsingle, map_smul, map_smul, lp2NatBasis_apply, hG i, subspaceSynthesisCLM_single, one_smul]

/-- Coordinate evaluation of `(subspaceSynthesisCLM hS hf).adjoint x` at `i : ℕ` equals
`⟪f i, x⟫_ℂ`. -/
@[simp] theorem adjoint_subspaceSynthesisCLM_apply {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ}
    (hS : IsClosed (S : Set H)) (hf : IsSubspaceFrame S f A B) (x : H) (i : ℕ) :
    (subspaceSynthesisCLM hS hf).adjoint x i = ⟪f i, x⟫_ℂ := by
  have h1 : ⟪lp2NatBasis i, (subspaceSynthesisCLM hS hf).adjoint x⟫_ℂ =
      (subspaceSynthesisCLM hS hf).adjoint x i := by
    rw [lp2NatBasis_apply, lp.inner_single_left]
    simp
  rw [← h1, ContinuousLinearMap.adjoint_inner_right, subspaceSynthesisCLM_lp2NatBasis]

/-- The range of the synthesis operator `subspaceSynthesisCLM hS hf` equals `S`. -/
@[simp] theorem range_subspaceSynthesisCLM {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ}
    (hS : IsClosed (S : Set H)) (hf : IsSubspaceFrame S f A B) :
    (subspaceSynthesisCLM hS hf).range = S := by
  let _ : CompleteSpace S := hS.completeSpace_coe
  let hf_sub := hf.isHilbertFrame_subtype
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact (hf_sub.isBesselFamily.synthesisCLM c).2
  · intro x hx
    let y : S := ⟨x, hx⟩
    let c := hf_sub.isBesselFamily.analysisCLM (hf_sub.frameEquiv.symm y)
    refine ⟨c, ?_⟩
    change (hf_sub.isBesselFamily.synthesisCLM c : H) = x
    have hy : hf_sub.isBesselFamily.synthesisCLM c = y := by
      rw [← hf_sub.isBesselFamily.frameCLM_apply]
      exact hf_sub.frameCLM_frameEquiv_symm y
    exact congrArg Subtype.val hy

/-- The synthesis operator `subspaceSynthesisCLM hS hf` has closed range. -/
theorem isClosed_range_subspaceSynthesisCLM {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ}
    (hS : IsClosed (S : Set H)) (hf : IsSubspaceFrame S f A B) :
    IsClosed ((subspaceSynthesisCLM hS hf).range : Set H) := by
  rw [range_subspaceSynthesisCLM]
  exact hS

private lemma isPartialIsometry_subspaceSynthesisCLM_of_normalizedTight
    {S : Submodule ℂ H} {v : ℕ → H} (hS : IsClosed (S : Set H))
    (hv : IsNormalizedTightSubspaceFrame S v) :
    (subspaceSynthesisCLM hS hv.isSubspaceFrame).IsPartialIsometry := by
  let _ : CompleteSpace S := hS.completeSpace_coe
  let W := subspaceSynthesisCLM hS hv.isSubspaceFrame
  have hnorm_sq : ∀ x : H, ‖W.adjoint x‖ ^ 2 = ‖S.starProjection x‖ ^ 2 := fun x ↦ by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hlp := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (W.adjoint x)
    rw [h2, Real.rpow_two] at hlp
    have htsum_adj : ‖W.adjoint x‖ ^ 2 = ∑' i : ℕ, ‖⟪x, v i⟫_ℂ‖ ^ 2 := by
      rw [hlp]
      refine tsum_congr fun i ↦ ?_
      rw [Real.rpow_two]
      change ‖W.adjoint x i‖ ^ 2 = ‖⟪x, v i⟫_ℂ‖ ^ 2
      rw [adjoint_subspaceSynthesisCLM_apply hS hv.isSubspaceFrame x i, norm_inner_symm]
    let y := S.starProjection x
    have hz_orth : x - y ∈ Sᗮ := S.sub_starProjection_mem_orthogonal x
    have hinner_eq : ∀ i : ℕ, ⟪x, v i⟫_ℂ = ⟪y, v i⟫_ℂ := fun i ↦ by
      have h0 : ⟪x - y, v i⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' S (x - y)).mp hz_orth (v i) (hv.isSubspaceFrame.mem i)
      rw [inner_sub_left, sub_eq_zero] at h0
      exact h0
    simp_rw [hinner_eq] at htsum_adj
    have hv_iff := (isSubspaceFrame_iff.mp hv.isSubspaceFrame).2.2.2 y
      (S.starProjection_apply_mem x)
    linarith [hv_iff.2.1, hv_iff.2.2]
  have hcomp : W ∘L W.adjoint = S.starProjection := by
    have hsaL : IsSelfAdjoint (W ∘L W.adjoint) := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint]
    have hsaR : IsSelfAdjoint (S.starProjection : H →L[ℂ] H) :=
      (isStarProjection_starProjection (U := S)).isSelfAdjoint
    have hre_eq : ∀ x : H,
        RCLike.re ⟪(W ∘L W.adjoint) x, x⟫_ℂ = RCLike.re ⟪S.starProjection x, x⟫_ℂ := fun x ↦ by
      have hL : RCLike.re ⟪(W ∘L W.adjoint) x, x⟫_ℂ = ‖W.adjoint x‖ ^ 2 := by
        rw [ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_right W (W.adjoint x) x,
          inner_self_eq_norm_sq]
      have hR : RCLike.re ⟪S.starProjection x, x⟫_ℂ = ‖S.starProjection x‖ ^ 2 := by
        have hidem : S.starProjection (S.starProjection x) = S.starProjection x := by
          simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
            DFunLike.congr_fun S.isIdempotentElem_starProjection x
        calc RCLike.re ⟪S.starProjection x, x⟫_ℂ
            = RCLike.re ⟪S.starProjection (S.starProjection x), x⟫_ℂ := by rw [hidem]
          _ = RCLike.re ⟪S.starProjection x, S.starProjection x⟫_ℂ :=
                congrArg RCLike.re (S.starProjection_isSymmetric (S.starProjection x) x)
          _ = ‖S.starProjection x‖ ^ 2 := inner_self_eq_norm_sq _
      rw [hL, hR, hnorm_sq x]
    refine le_antisymm ?_ ?_
    · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
      refine ⟨hsaR.sub hsaL, fun x ↦ ?_⟩
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub,
        hre_eq x, sub_self]
    · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
      refine ⟨hsaL.sub hsaR, fun x ↦ ?_⟩
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub,
        hre_eq x, sub_self]
  rw [← W.isPartialIsometry_adjoint_iff,
    ContinuousLinearMap.isPartialIsometry_iff_isStarProjection_adjoint_comp_self,
    ContinuousLinearMap.adjoint_adjoint, hcomp]
  exact isStarProjection_starProjection

private lemma isNormalizedTightSubspaceFrame_of_isPartialIsometry
    {S : Submodule ℂ H} {U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H}
    (hS : IsClosed (S : Set H)) (hU : U.IsPartialIsometry) (hrange : U.range = S) :
    IsNormalizedTightSubspaceFrame S (fun i : ℕ ↦ U (lp.single 2 i 1)) := by
  let _ : CompleteSpace S := hS.completeSpace_coe
  rw [isNormalizedTightSubspaceFrame_iff, isSubspaceFrame_iff]
  refine ⟨fun i ↦ by rw [← hrange]; exact LinearMap.mem_range_self _ (lp.single 2 i 1),
    zero_lt_one, le_rfl, fun x hx ↦ ?_⟩
  have hUUadj : U ∘L U.adjoint = S.starProjection := by
    rw [hU.comp_adjoint_eq_starProjection]
    exact starProjection_congr_aux
      ((congrArg Submodule.topologicalClosure hrange).trans hS.submodule_topologicalClosure_eq)
  have hUx : U (U.adjoint x) = x := by
    simpa only [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr hx]
      using DFunLike.congr_fun hUUadj x
  have hnorm_adj : ‖U.adjoint x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 : ⟪U.adjoint x, U.adjoint x⟫_ℂ = ⟪x, x⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left, hUx]
    simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re h1
  have hcoord : ∀ i : ℕ, ‖⟪x, U (lp.single 2 i 1)⟫_ℂ‖ ^ 2 = ‖U.adjoint x i‖ ^ 2 := by
    intro i
    have h1 : U.adjoint x i = ⟪U (lp.single 2 i 1), x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, lp.inner_single_left]
      simp
    rw [h1, norm_inner_symm]
  simp_rw [hcoord]
  have hmem : Memℓp (U.adjoint x) 2 := (U.adjoint x).2
  have hsum : Summable (fun i : ℕ ↦ ‖U.adjoint x i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hmem.summable (by norm_num)
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hlp := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (U.adjoint x)
  rw [h2] at hlp
  have htsum : (∑' i : ℕ, ‖U.adjoint x i‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [← hnorm_adj]
    simpa only [Real.rpow_two] using hlp.symm
  exact ⟨hsum, by linarith, by linarith⟩

private lemma ker_subspaceSynthesisCLM_eq_of_framesWeaklySimilar
    {S T : Submodule ℂ H} {f u : ℕ → H} {A B C D : ℝ}
    (hS : IsClosed (S : Set H)) (hT : IsClosed (T : Set H))
    (hf : IsSubspaceFrame S f A B) (hu : IsSubspaceFrame T u C D)
    (hsim : FramesWeaklySimilar S T f u) :
    (subspaceSynthesisCLM hT hu).ker = (subspaceSynthesisCLM hS hf).ker := by
  let _ : CompleteSpace S := hS.completeSpace_coe
  let _ : CompleteSpace T := hT.completeSpace_coe
  rcases (framesWeaklySimilar_iff.mp hsim) with ⟨hfS, _, e, he⟩
  let F₀ := hf.isHilbertFrame_subtype.isBesselFamily.synthesisCLM
  have hW_eq : subspaceSynthesisCLM hT hu =
      T.subtypeL ∘L e.toContinuousLinearMap ∘L F₀ := by
    symm
    rw [eq_subspaceSynthesisCLM_iff]
    intro i
    simp only [ContinuousLinearMap.comp_apply, F₀,
      InnerProductSpace.IsBesselFamily.synthesisCLM_single, one_smul]
    exact he i (hfS i)
  ext c
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [hW_eq, subspaceSynthesisCLM_def]
  change (e (F₀ c) : H) = 0 ↔ (F₀ c : H) = 0
  rw [Submodule.coe_eq_zero, Submodule.coe_eq_zero]
  exact ⟨fun hc ↦ e.injective (by simpa only [map_zero] using hc),
    fun hc ↦ by rw [hc, map_zero]⟩

/-! ### 3. Frank–Paulsen–Tiballi symmetric frame approximation theorem -/

/-- Frank–Paulsen–Tiballi symmetric frame approximation theorem: if `f` is a frame for a closed
subspace `S` of `H` with synthesis operator `F = subspaceSynthesisCLM hS hf` such that
`rangeProj F.adjoint - F.modulus` has finite Hilbert–Schmidt energy on `ℓ²(ℕ, ℂ)`, then
`v i := F.polarFactor (lp.single 2 i 1)` is a normalized tight frame for `S`, weakly similar to
`f`, with synthesis operator `F.polarFactor`, and is a symmetric approximation of `f`. -/
theorem polarFrame_isSymmetricFrameApproximation {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ}
    (hS : IsClosed (S : Set H)) (hf : IsSubspaceFrame S f A B)
    (hHS : (rangeProj (subspaceSynthesisCLM hS hf).adjoint -
      (subspaceSynthesisCLM hS hf).modulus).hilbertSchmidtEnergy lp2NatBasis ≠ ⊤) :
    let F := subspaceSynthesisCLM hS hf
    let v : ℕ → H := fun i ↦ F.polarFactor (lp.single 2 i 1)
    ∃ hv : IsNormalizedTightSubspaceFrame S v,
      FramesWeaklySimilar S S f v ∧
      subspaceSynthesisCLM hS hv.isSubspaceFrame = F.polarFactor ∧
      IsSymmetricFrameApproximation S S f v := by
  dsimp only
  let _ : CompleteSpace S := hS.completeSpace_coe
  let F := subspaceSynthesisCLM hS hf
  let hFcl : IsClosed (F.range : Set H) := isClosed_range_subspaceSynthesisCLM hS hf
  let U := F.polarFactor
  let v : ℕ → H := fun i ↦ U (lp.single 2 i 1)
  have hU_range : U.range = S := by
    rw [F.range_polarFactor, range_subspaceSynthesisCLM hS hf, hS.submodule_topologicalClosure_eq]
  have hv : IsNormalizedTightSubspaceFrame S v :=
    isNormalizedTightSubspaceFrame_of_isPartialIsometry hS F.isPartialIsometry_polarFactor hU_range
  have hsynth_v : subspaceSynthesisCLM hS hv.isSubspaceFrame = U := by
    symm
    exact (eq_subspaceSynthesisCLM_iff hS hv.isSubspaceFrame).mpr fun _ ↦ rfl
  have hsim_fv : FramesWeaklySimilar S S f v := by
    let P_op : H →L[ℂ] H := U ∘L F.moorePenrose hFcl
    let Q_op : H →L[ℂ] H := F ∘L U.adjoint
    have hP_all : ∀ z : H, P_op z ∈ S := fun z ↦ by
      rw [← hU_range]
      exact LinearMap.mem_range_self _ (F.moorePenrose hFcl z)
    have hQ_all : ∀ z : H, Q_op z ∈ S := fun z ↦ by
      rw [← range_subspaceSynthesisCLM hS hf]
      exact LinearMap.mem_range_self _ (U.adjoint z)
    have hP_mem : ∀ y : S, (P_op.comp S.subtypeL) y ∈ S := fun y ↦ hP_all y.1
    have hQ_mem : ∀ y : S, (Q_op.comp S.subtypeL) y ∈ S := fun y ↦ hQ_all y.1
    let P_S : S →L[ℂ] S := (P_op.comp S.subtypeL).codRestrict S hP_mem
    let Q_S : S →L[ℂ] S := (Q_op.comp S.subtypeL).codRestrict S hQ_mem
    have hPQ : P_op ∘L Q_op = S.starProjection := by
      calc (U ∘L F.moorePenrose hFcl) ∘L (F ∘L U.adjoint)
          = U ∘L (F.moorePenrose hFcl ∘L F) ∘L U.adjoint := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = (U ∘L rangeProj F.adjoint) ∘L U.adjoint := by
              rw [moorePenrose_comp_eq_rangeProj_adjoint hFcl, ContinuousLinearMap.comp_assoc]
        _ = U ∘L U.adjoint := by rw [polarFactor_comp_rangeProj_adjoint]
        _ = S.starProjection := by
              rw [F.polarFactor_comp_adjoint_polarFactor,
                starProjection_congr_aux
                  ((congrArg Submodule.topologicalClosure (range_subspaceSynthesisCLM hS hf)).trans
                    hS.submodule_topologicalClosure_eq)]
    have hQP : Q_op ∘L P_op = S.starProjection := by
      calc (F ∘L U.adjoint) ∘L (U ∘L F.moorePenrose hFcl)
          = F ∘L (U.adjoint ∘L U) ∘L F.moorePenrose hFcl := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = (F ∘L rangeProj F.adjoint) ∘L F.moorePenrose hFcl := by
              rw [F.adjoint_polarFactor_comp_polarFactor,
                ← rangeProj_adjoint_eq_starProjection_ker_orthogonal,
                ContinuousLinearMap.comp_assoc]
        _ = F ∘L F.moorePenrose hFcl := by rw [self_comp_rangeProj_adjoint]
        _ = S.starProjection := by
              rw [comp_moorePenrose_eq_rangeProj hFcl, rangeProj_def,
                starProjection_congr_aux
                  ((congrArg Submodule.topologicalClosure (range_subspaceSynthesisCLM hS hf)).trans
                    hS.submodule_topologicalClosure_eq)]
    let e : S ≃L[ℂ] S := ContinuousLinearEquiv.equivOfInverse P_S Q_S
      (fun y ↦ Subtype.ext <| by
        change Q_op (P_op y.1) = y.1
        simpa only [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr y.2]
          using DFunLike.congr_fun hQP y.1)
      (fun y ↦ Subtype.ext <| by
        change P_op (Q_op y.1) = y.1
        simpa only [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr y.2]
          using DFunLike.congr_fun hPQ y.1)
    rw [framesWeaklySimilar_iff]
    refine ⟨hf.mem, hv.isSubspaceFrame.mem, e, fun i hfi ↦ ?_⟩
    change P_op (f i) = v i
    have hfi_eq : f i = F (lp.single 2 i 1) := by
      dsimp only [F]
      rw [subspaceSynthesisCLM_single hS hf, one_smul]
    calc (U ∘L F.moorePenrose hFcl) (f i)
        = U ((F.moorePenrose hFcl ∘L F) (lp.single 2 i 1)) := by
            rw [hfi_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      _ = (U ∘L rangeProj F.adjoint) (lp.single 2 i 1) := by
            rw [moorePenrose_comp_eq_rangeProj_adjoint hFcl, ContinuousLinearMap.comp_apply]
      _ = v i := by rw [polarFactor_comp_rangeProj_adjoint]
  let K := rangeProj F.adjoint - F.modulus
  have hUF_eq : U - F = U ∘L K := by
    dsimp only [K, U]
    rw [ContinuousLinearMap.comp_sub, polarFactor_comp_rangeProj_adjoint,
      F.polarFactor_comp_modulus]
  have hUF_norm : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, ‖(U - F) x‖ = ‖K x‖ := fun x ↦ by
    have hmem : K x ∈ F.kerᗮ := by
      dsimp only [K]
      rw [sub_apply, rangeProj_adjoint_eq_starProjection_ker_orthogonal]
      refine F.kerᗮ.sub_mem (F.kerᗮ.starProjection_apply_mem x) ?_
      rw [← F.topologicalClosure_range_modulus]
      exact F.modulus.range.le_topologicalClosure (LinearMap.mem_range_self _ x)
    rw [hUF_eq, ContinuousLinearMap.comp_apply, F.norm_polarFactor_apply hmem]
  have hUF_hs : (U - F).hilbertSchmidtEnergy lp2NatBasis ≠ ⊤ := by
    have heq : (U - F).hilbertSchmidtEnergy lp2NatBasis = K.hilbertSchmidtEnergy lp2NatBasis := by
      simp_rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, enorm_sq_eq_ofReal_norm_sq, hUF_norm]
    rwa [heq]
  have hv_sum : Summable (fun i : ℕ ↦ ‖v i - f i‖ ^ 2) := by
    have h := (ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable (U - F)
      lp2NatBasis).mp hUF_hs
    refine h.congr fun i ↦ ?_
    simp only [sub_apply, lp2NatBasis_apply, subspaceSynthesisCLM_single, one_smul, v, F]
  refine ⟨hv, hsim_fv, hsynth_v, isSymmetricFrameApproximation_iff.mpr
    ⟨hS, hv, hsim_fv, hv_sum, ?_⟩⟩
  intro T' hT' u hu hsim_fu
  let W := subspaceSynthesisCLM hT' hu.isSubspaceFrame
  have hW_pi : W.IsPartialIsometry :=
    isPartialIsometry_subspaceSynthesisCLM_of_normalizedTight hT' hu
  have hW_ker : W.ker = F.ker :=
    ker_subspaceSynthesisCLM_eq_of_framesWeaklySimilar hS hT' hf hu.isSubspaceFrame hsim_fu
  have hK_sa : IsSelfAdjoint K :=
    (isSelfAdjoint_rangeProj F.adjoint).sub F.isSelfAdjoint_modulus
  have hK_norm : IsStarNormal K := hK_sa.isStarNormal
  have hK_comp : IsCompactOperator K :=
    ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top hHS
  obtain ⟨s, b, nu, hb_coe, heig⟩ := hK_norm.exists_hilbertBasis_forall_hasEigenvector hK_comp
  have htsum_UF : (∑' i : ℕ, ‖v i - f i‖ₑ ^ 2) = ∑' j : s, ‖(U - F) (b j)‖ₑ ^ 2 := by
    calc (∑' i : ℕ, ‖v i - f i‖ₑ ^ 2)
        = (U - F).hilbertSchmidtEnergy lp2NatBasis := by
            rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
            refine tsum_congr fun i ↦ ?_
            simp only [sub_apply, lp2NatBasis_apply, subspaceSynthesisCLM_single, one_smul, v, F]
      _ = (U - F).hilbertSchmidtEnergy b :=
            ContinuousLinearMap.hilbertSchmidtEnergy_indep (U - F) lp2NatBasis b
      _ = ∑' j : s, ‖(U - F) (b j)‖ₑ ^ 2 :=
            ContinuousLinearMap.hilbertSchmidtEnergy_def (U - F) b
  have htsum_WF : (∑' i : ℕ, ‖u i - f i‖ₑ ^ 2) = ∑' j : s, ‖(W - F) (b j)‖ₑ ^ 2 := by
    calc (∑' i : ℕ, ‖u i - f i‖ₑ ^ 2)
        = (W - F).hilbertSchmidtEnergy lp2NatBasis := by
            rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
            refine tsum_congr fun i ↦ ?_
            dsimp only [W, F]
            rw [sub_apply, lp2NatBasis_apply, subspaceSynthesisCLM_single,
              subspaceSynthesisCLM_single, one_smul, one_smul]
      _ = (W - F).hilbertSchmidtEnergy b :=
            ContinuousLinearMap.hilbertSchmidtEnergy_indep (W - F) lp2NatBasis b
      _ = ∑' j : s, ‖(W - F) (b j)‖ₑ ^ 2 :=
            ContinuousLinearMap.hilbertSchmidtEnergy_def (W - F) b
  rw [htsum_UF, htsum_WF]
  refine tsum_le_tsum fun j ↦ ?_
  rw [enorm_sq_eq_ofReal_norm_sq, enorm_sq_eq_ofReal_norm_sq]
  refine ENNReal.ofReal_le_ofReal ?_
  let y := rangeProj F.adjoint (b j)
  have hy_mem : y ∈ F.kerᗮ := by
    dsimp only [y]; rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal]
    exact F.kerᗮ.starProjection_apply_mem (b j)
  have hz_ker : b j - y ∈ F.ker := by
    have : CompleteSpace F.ker := F.isClosed_ker.completeSpace_coe
    have horth : b j - y ∈ F.kerᗮᗮ := by
      dsimp only [y]; rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal]
      exact F.kerᗮ.sub_starProjection_mem_orthogonal (b j)
    rwa [Submodule.orthogonal_orthogonal] at horth
  have hFz : F (b j - y) = 0 := hz_ker
  have hUF_bj : (U - F) (b j) = (U - F) y := by
    have h0 : (U - F) (b j - y) = 0 := by
      rw [sub_apply, F.polarFactor_apply_of_mem_ker hz_ker, hFz, sub_self]
    rwa [map_sub, sub_eq_zero] at h0
  have hWF_bj : (W - F) (b j) = (W - F) y := by
    have hzW_mem : b j - y ∈ W.ker := hW_ker.symm ▸ hz_ker
    have hzW : W (b j - y) = 0 := hzW_mem
    have h0 : (W - F) (b j - y) = 0 := by rw [sub_apply, hzW, hFz, sub_self]
    rwa [map_sub, sub_eq_zero] at h0
  rw [hUF_bj, hWF_bj]
  rcases eq_or_ne y 0 with hy0 | hy_ne
  · simp [hy0]
  · have hKbj : K (b j) = nu j • b j := by
      rw [congrFun hb_coe j]; exact (heig j).apply_eq_smul
    have hKy : K y = nu j • y := by
      have hcomm : K y = rangeProj F.adjoint (K (b j)) := by
        dsimp only [y, K]
        have h1 : (rangeProj F.adjoint - F.modulus) ∘L rangeProj F.adjoint =
            rangeProj F.adjoint ∘L (rangeProj F.adjoint - F.modulus) := by
          rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
            rangeProj_comp_rangeProj, modulus_comp_rangeProj_adjoint,
            rangeProj_adjoint_comp_modulus]
        exact DFunLike.congr_fun h1 (b j)
      rw [hcomm, hKbj, map_smul]
    have hPy : rangeProj F.adjoint y = y := by
      rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal]
      exact Submodule.starProjection_eq_self_iff.mpr hy_mem
    have hMod_y : F.modulus y = (1 - nu j) • y := by
      have hsub : y - F.modulus y = nu j • y := by simpa only [K, sub_apply, hPy] using hKy
      calc F.modulus y = y - (y - F.modulus y) := by abel
        _ = y - nu j • y := by rw [hsub]
        _ = (1 - nu j) • y := by rw [sub_smul, one_smul]
    let mu : ℝ := RCLike.re ⟪F.modulus y, y⟫_ℂ / ‖y‖ ^ 2
    have hmu_nonneg : 0 ≤ mu :=
      div_nonneg (F.isPositive_modulus.re_inner_nonneg_left y) (sq_nonneg ‖y‖)
    have hmu_eq : (1 - nu j : ℂ) = (mu : ℂ) := by
      have hconj : starRingEnd ℂ ⟪F.modulus y, y⟫_ℂ = ⟪F.modulus y, y⟫_ℂ :=
        (inner_conj_symm _ _).trans
          ((ContinuousLinearMap.adjoint_inner_left _ y y).symm.trans (by rw [F.adjoint_modulus]))
      have hre_self : ⟪F.modulus y, y⟫_ℂ = (RCLike.re ⟪F.modulus y, y⟫_ℂ : ℂ) :=
        (Complex.conj_eq_iff_re.mp hconj).symm
      have hy_sq_ne : (‖y‖ ^ 2 : ℂ) ≠ 0 :=
        by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hy_ne)
      have hmul : (1 - nu j) * (‖y‖ ^ 2 : ℂ) = (mu : ℂ) * (‖y‖ ^ 2 : ℂ) := calc
        (1 - nu j) * (‖y‖ ^ 2 : ℂ) = ⟪y, (1 - nu j) • y⟫_ℂ := by
            rw [inner_smul_right, inner_self_eq_norm_sq_to_K]; rfl
        _ = ⟪y, F.modulus.adjoint y⟫_ℂ := by rw [F.adjoint_modulus, hMod_y]
        _ = ⟪F.modulus y, y⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ y y
        _ = (mu : ℂ) * (‖y‖ ^ 2 : ℂ) := by
            rw [hre_self]; push_cast [mu]; rw [div_mul_cancel₀ _ hy_sq_ne]
      exact mul_right_cancel₀ hy_sq_ne hmul
    have hFy : F y = (mu : ℂ) • U y := by
      rw [← F.polarFactor_modulus_apply y, hMod_y, hmu_eq, map_smul]
    have hUy_norm : ‖U y‖ = ‖y‖ := F.norm_polarFactor_apply hy_mem
    have hWy_norm : ‖W y‖ = ‖y‖ := hW_pi.norm_map (hW_ker.symm ▸ hy_mem)
    have hUF_sq : ‖(U - F) y‖ ^ 2 = (1 - mu) ^ 2 * ‖y‖ ^ 2 := by
      have hsub : (U - F) y = ((1 - mu : ℝ) : ℂ) • U y := by
        rw [sub_apply, hFy, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hUy_norm]
    have hWF_sq : (1 - mu) ^ 2 * ‖y‖ ^ 2 ≤ ‖(W - F) y‖ ^ 2 := by
      rw [sub_apply, hFy, norm_sub_sq (𝕜 := ℂ), hWy_norm, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hmu_nonneg, hUy_norm]
      have hcs : RCLike.re ⟪W y, (mu : ℂ) • U y⟫_ℂ ≤ mu * ‖y‖ ^ 2 := by
        rw [inner_smul_right, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_to_complex]
        refine mul_le_mul_of_nonneg_left ?_ hmu_nonneg
        exact (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
          (by rw [hWy_norm, hUy_norm, sq]))
      nlinarith
    linarith

/-! ### 4. Iterative convergence of the projection proper splitting of `|F|` -/

/-- For any bounded operator `F : E →L[ℂ] H` between Hilbert spaces, `F.polarFactor.adjoint` is the
unique Douglas reduced solution of `F.modulus ∘L X = F.adjoint` with `X.range ≤ F.modulus.kerᗮ`. -/
theorem rightFactorThru_modulus_eq_adjoint_polarFactor {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (F : E →L[ℂ] H) :
    F.adjoint.rightFactorThru F.modulus = F.polarFactor.adjoint ∧
      ∃! X : H →L[ℂ] E, F.modulus ∘L X = F.adjoint ∧ X.range ≤ F.modulus.kerᗮ := by
  have hrange : F.adjoint.range ≤ F.modulus.range :=
    (F.adjoint.range_le_iff_exists_comp_eq F.modulus).mpr
      ⟨F.polarFactor.adjoint, F.modulus_comp_adjoint_polarFactor⟩
  have hker_le : F.polarFactor.adjoint.range ≤ F.modulus.kerᗮ := by
    rintro _ ⟨y, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal']
    intro z hz
    have hzF : F.polarFactor z = 0 :=
      LinearMap.mem_ker.mp (F.ker_polarFactor.symm ▸ (F.ker_modulus ▸ hz))
    rw [ContinuousLinearMap.adjoint_inner_left, hzF, inner_zero_right]
  exact ⟨((ContinuousLinearMap.eq_rightFactorThru_iff hrange).mpr
    ⟨F.modulus_comp_adjoint_polarFactor, hker_le⟩).symm,
    F.adjoint.existsUnique_comp_eq_and_range_le_orthogonal_ker hrange⟩

/-- For any bounded operator `F : E →L[ℂ] H`, the polar factor of `F.modulus` equals
`rangeProj F.modulus = rangeProj F.adjoint`, so the projection proper splitting of `F.modulus`
coincides with the polar proper splitting of `F.modulus`. -/
theorem polarFactor_modulus_eq_rangeProj_adjoint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (F : E →L[ℂ] H) :
    F.modulus.polarFactor = rangeProj F.adjoint ∧
      polarSplittingRest F.modulus = projSplittingRest F.modulus := by
  have hpolar : F.modulus.polarFactor = rangeProj F.adjoint := by
    symm; refine F.modulus.eq_polarFactor ?_ fun x hx ↦ ?_
    · rw [F.modulus_modulus, rangeProj_adjoint_comp_modulus]
    · rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal]
      exact LinearMap.mem_ker.mp ((Submodule.ker_starProjection F.kerᗮ).symm ▸
        Submodule.le_orthogonal_orthogonal F.ker (F.ker_modulus ▸ hx))
  refine ⟨hpolar, ?_⟩
  rw [polarSplittingRest_def, projSplittingRest_def, hpolar, rangeProj_modulus_eq_rangeProj_adjoint]

/-- For any closed-range operator `F : E →L[ℂ] H`, the projection proper splitting of `F.modulus`
converges if and only if `‖rangeProj F.adjoint - F.modulus‖ < 1`. -/
theorem projSplittingConverges_modulus_iff_norm_lt_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : E →L[ℂ] H} (hF : IsClosed (F.range : Set H)) :
    ProjSplittingConverges F.modulus F.isSelfAdjoint_modulus
        (F.isClosed_range_modulus_of_isClosed_range hF) ↔
      ‖rangeProj F.adjoint - F.modulus‖ < 1 := by
  rw [projSplittingConverges_iff, projSplittingRest_def,
    rangeProj_modulus_eq_rangeProj_adjoint, ContinuousLinearMap.comp_sub,
    rangeProj_comp_rangeProj, rangeProj_adjoint_comp_modulus,
    opSpectralRadius_eq_opNorm_of_isSelfAdjoint
      ((isSelfAdjoint_rangeProj F.adjoint).sub F.isSelfAdjoint_modulus)]

/-- The affine operator iteration
`X_{k+1} = (rangeProj F.adjoint - F.modulus) ∘L X_k + F.adjoint` associated to the projection
proper splitting of `F.modulus` for solving `F.modulus ∘L X = F.adjoint`. -/
noncomputable def frameSymmApproxIter {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : E →L[ℂ] H) (X₀ : H →L[ℂ] E) : ℕ → (H →L[ℂ] E)
  | 0 => X₀
  | k + 1 => (rangeProj F.adjoint - F.modulus) ∘L frameSymmApproxIter F X₀ k + F.adjoint

/-- Initial value of `frameSymmApproxIter`. -/
@[simp] theorem frameSymmApproxIter_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : E →L[ℂ] H) (X₀ : H →L[ℂ] E) :
    frameSymmApproxIter F X₀ 0 = X₀ := by rfl

/-- Step recurrence of `frameSymmApproxIter`. -/
@[simp] theorem frameSymmApproxIter_succ {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : E →L[ℂ] H) (X₀ : H →L[ℂ] E) (k : ℕ) :
    frameSymmApproxIter F X₀ (k + 1) =
      (rangeProj F.adjoint - F.modulus) ∘L frameSymmApproxIter F X₀ k + F.adjoint := by rfl

private lemma frameSymmApproxIter_sub_adjoint_polarFactor {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : E →L[ℂ] H) (X₀ : H →L[ℂ] E) (k : ℕ) :
    frameSymmApproxIter F X₀ k - F.polarFactor.adjoint =
      ((rangeProj F.adjoint - F.modulus) ^ k) ∘L (X₀ - F.polarFactor.adjoint) := by
  have hfp : (rangeProj F.adjoint - F.modulus) ∘L F.polarFactor.adjoint + F.adjoint =
      F.polarFactor.adjoint := by
    have h1 : rangeProj F.adjoint ∘L F.polarFactor.adjoint = F.polarFactor.adjoint := by
      simpa only [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj] using
        congrArg ContinuousLinearMap.adjoint (polarFactor_comp_rangeProj_adjoint F)
    rw [ContinuousLinearMap.sub_comp, h1, F.modulus_comp_adjoint_polarFactor, sub_add_cancel]
  induction k with
  | zero =>
    rw [frameSymmApproxIter_zero, pow_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp]
  | succ k ih =>
    calc frameSymmApproxIter F X₀ (k + 1) - F.polarFactor.adjoint
        = ((rangeProj F.adjoint - F.modulus) ∘L frameSymmApproxIter F X₀ k + F.adjoint) -
            ((rangeProj F.adjoint - F.modulus) ∘L F.polarFactor.adjoint + F.adjoint) := by
            rw [frameSymmApproxIter_succ, hfp]
      _ = (rangeProj F.adjoint - F.modulus) ∘L
            (frameSymmApproxIter F X₀ k - F.polarFactor.adjoint) := by
            ext x; simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
      _ = ((rangeProj F.adjoint - F.modulus) ^ (k + 1)) ∘L (X₀ - F.polarFactor.adjoint) := by
            rw [ih, ← ContinuousLinearMap.comp_assoc, pow_succ', ContinuousLinearMap.mul_def]

/-- Iterative computation of the symmetric frame approximation: if `f` is a frame for a closed
subspace `S` of `H` with synthesis operator `F = subspaceSynthesisCLM hS hf` satisfying
`(rangeProj F.adjoint - F.modulus).hilbertSchmidtEnergy lp2NatBasis ≠ ⊤` and
`‖rangeProj F.adjoint - F.modulus‖ < 1`, then for every initial operator
`X₀ : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2`, the iterative sequence
`X_{k+1} = (rangeProj F.adjoint - F.modulus) ∘L X_k + F.adjoint` converges in operator norm to the
adjoint `(subspaceSynthesisCLM hS hv.isSubspaceFrame).adjoint = F.polarFactor.adjoint` of the
synthesis operator of the symmetric approximation `v` of `f`. -/
theorem frameSymmApproxIter_tendsto_adjoint_synthesis {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ}
    (hS : IsClosed (S : Set H)) (hf : IsSubspaceFrame S f A B)
    (hHS : (rangeProj (subspaceSynthesisCLM hS hf).adjoint -
      (subspaceSynthesisCLM hS hf).modulus).hilbertSchmidtEnergy lp2NatBasis ≠ ⊤)
    (hnorm : ‖rangeProj (subspaceSynthesisCLM hS hf).adjoint -
      (subspaceSynthesisCLM hS hf).modulus‖ < 1) :
    let F := subspaceSynthesisCLM hS hf
    let v : ℕ → H := fun i ↦ F.polarFactor (lp.single 2 i 1)
    ∃ hv : IsNormalizedTightSubspaceFrame S v,
      IsSymmetricFrameApproximation S S f v ∧
      (subspaceSynthesisCLM hS hv.isSubspaceFrame).adjoint = F.polarFactor.adjoint ∧
      ∀ X₀ : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        Filter.Tendsto (frameSymmApproxIter F X₀) Filter.atTop
          (nhds (subspaceSynthesisCLM hS hv.isSubspaceFrame).adjoint) := by
  dsimp only
  let F := subspaceSynthesisCLM hS hf
  obtain ⟨hv, _, hsynth, hsymm⟩ := polarFrame_isSymmetricFrameApproximation hS hf hHS
  have hadj_eq : (subspaceSynthesisCLM hS hv.isSubspaceFrame).adjoint = F.polarFactor.adjoint :=
    congrArg ContinuousLinearMap.adjoint hsynth
  refine ⟨hv, hsymm, hadj_eq, fun X₀ ↦ ?_⟩
  rw [hadj_eq]
  let B := rangeProj F.adjoint - F.modulus
  have hrho : opSpectralRadius B < 1 := by
    rwa [opSpectralRadius_eq_opNorm_of_isSelfAdjoint
      ((isSelfAdjoint_rangeProj F.adjoint).sub F.isSelfAdjoint_modulus)]
  have hpow : Filter.Tendsto (fun k : ℕ ↦ B ^ k) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_iff_opSpectralRadius_lt_one B).mpr hrho
  have hprod : Filter.Tendsto (fun k : ℕ ↦ ‖B ^ k‖ * ‖X₀ - F.polarFactor.adjoint‖)
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_zero_iff_norm_tendsto_zero.mp hpow).mul_const ‖X₀ - F.polarFactor.adjoint‖
  have hdiff : Filter.Tendsto (fun k : ℕ ↦ frameSymmApproxIter F X₀ k - F.polarFactor.adjoint)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [frameSymmApproxIter_sub_adjoint_polarFactor]
    exact ContinuousLinearMap.opNorm_comp_le (B ^ k) (X₀ - F.polarFactor.adjoint)
  simpa only [zero_add, sub_add_cancel] using
    hdiff.add (tendsto_const_nhds (x := F.polarFactor.adjoint))

/-- Endomorphism specialization on `ℓ²(ℕ, ℂ)`: for a frame `f` in a closed subspace `S` of
`ℓ²(ℕ, ℂ)` with synthesis operator `F = subspaceSynthesisCLM hS hf`, the `splittingIter` sequence
of the projection proper splitting of `F.modulus` on `F.modulus.kerᗮ` with right-hand side
`F.adjoint` agrees with `frameSymmApproxIter F X₀` and converges in operator norm to
`(subspaceSynthesisCLM hS hv.isSubspaceFrame).adjoint = F.polarFactor.adjoint`. -/
theorem splittingIter_modulus_tendsto_adjoint_synthesis
    {S : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)} {f : ℕ → lp (fun _ : ℕ ↦ ℂ) 2} {A B : ℝ}
    (hS : IsClosed (S : Set (lp (fun _ : ℕ ↦ ℂ) 2))) (hf : IsSubspaceFrame S f A B)
    (hHS : (rangeProj (subspaceSynthesisCLM hS hf).adjoint -
      (subspaceSynthesisCLM hS hf).modulus).hilbertSchmidtEnergy lp2NatBasis ≠ ⊤)
    (hnorm : ‖rangeProj (subspaceSynthesisCLM hS hf).adjoint -
      (subspaceSynthesisCLM hS hf).modulus‖ < 1) :
    let F := subspaceSynthesisCLM hS hf
    let hMcl := F.isClosed_range_modulus_of_isClosed_range
      (isClosed_range_subspaceSynthesisCLM hS hf)
    let hsplit := isProperSplitting_proj F.isSelfAdjoint_modulus hMcl
    let _ : CompleteSpace F.modulus.ker := F.modulus.isClosed_ker.completeSpace_coe
    let v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun i ↦ F.polarFactor (lp.single 2 i 1)
    ∃ hv : IsNormalizedTightSubspaceFrame S v,
      IsSymmetricFrameApproximation S S f v ∧
      ∀ X₀ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        (∀ k : ℕ, splittingIter F.modulus (rangeProj F.modulus) (projSplittingRest F.modulus)
            F.adjoint F.modulus.kerᗮ F.modulus.ker.isClosed_orthogonal
            F.modulus.ker.isCompl_orthogonal.symm hsplit X₀ k = frameSymmApproxIter F X₀ k) ∧
          Filter.Tendsto
            (splittingIter F.modulus (rangeProj F.modulus) (projSplittingRest F.modulus)
              F.adjoint F.modulus.kerᗮ F.modulus.ker.isClosed_orthogonal
              F.modulus.ker.isCompl_orthogonal.symm hsplit X₀)
            Filter.atTop (nhds (subspaceSynthesisCLM hS hv.isSubspaceFrame).adjoint) := by
  dsimp only
  let F := subspaceSynthesisCLM hS hf
  let hFcl := isClosed_range_subspaceSynthesisCLM hS hf
  let hMcl := F.isClosed_range_modulus_of_isClosed_range hFcl
  let hsplit := isProperSplitting_proj F.isSelfAdjoint_modulus hMcl
  let _ : CompleteSpace F.modulus.ker := F.modulus.isClosed_ker.completeSpace_coe
  obtain ⟨hv, hsymm, hadj_eq, _⟩ := frameSymmApproxIter_tendsto_adjoint_synthesis hS hf hHS hnorm
  have hred_orth : ∀ W' : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      reducedSolution W' (rangeProj F.modulus) F.modulus.kerᗮ
        F.modulus.ker.isClosed_orthogonal
        (hsplit.ker_eq.symm ▸ F.modulus.ker.isCompl_orthogonal.symm) =
        W'.rightFactorThru (rangeProj F.modulus) := fun W' ↦ by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [reducedSolution_def, ContinuousLinearMap.comp_apply]
    let htc := isTopCompl_of_isClosed_isCompl (rangeProj F.modulus)
      F.modulus.ker.isClosed_orthogonal
      (hsplit.ker_eq.symm ▸ F.modulus.ker.isCompl_orthogonal.symm)
    refine (Submodule.projectionL_eq_self_iff htc _).mpr ?_
    rw [← hsplit.ker_eq]
    exact W'.rightFactorThru_apply_mem_orthogonal_ker (rangeProj F.modulus) x
  have hYM : reducedSolution (projSplittingRest F.modulus) (rangeProj F.modulus) F.modulus.kerᗮ
      F.modulus.ker.isClosed_orthogonal
      (hsplit.ker_eq.symm ▸ F.modulus.ker.isCompl_orthogonal.symm) =
      rangeProj F.adjoint - F.modulus := by
    rw [hred_orth]
    symm
    refine (ContinuousLinearMap.eq_rightFactorThru_iff hsplit.range_sub_le).mpr ⟨?_, ?_⟩
    · rw [projSplittingRest_def, rangeProj_modulus_eq_rangeProj_adjoint,
        ContinuousLinearMap.comp_sub, rangeProj_comp_rangeProj, rangeProj_adjoint_comp_modulus]
    · rintro _ ⟨x, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, hsplit.ker_eq, F.ker_modulus, sub_apply]
      rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal]
      refine F.kerᗮ.sub_mem (F.kerᗮ.starProjection_apply_mem x) ?_
      rw [← F.topologicalClosure_range_modulus]
      exact F.modulus.range.le_topologicalClosure (LinearMap.mem_range_self _ x)
  have hZM : reducedSolution F.adjoint (rangeProj F.modulus) F.modulus.kerᗮ
      F.modulus.ker.isClosed_orthogonal
      (hsplit.ker_eq.symm ▸ F.modulus.ker.isCompl_orthogonal.symm) = F.adjoint := by
    have hW_le : F.adjoint.range ≤ (rangeProj F.modulus).range := by
      rw [hsplit.range_eq]
      exact (F.adjoint.range_le_iff_exists_comp_eq F.modulus).mpr
        ⟨F.polarFactor.adjoint, F.modulus_comp_adjoint_polarFactor⟩
    rw [hred_orth]
    symm
    refine (ContinuousLinearMap.eq_rightFactorThru_iff hW_le).mpr ⟨?_, ?_⟩
    · rw [rangeProj_modulus_eq_rangeProj_adjoint, rangeProj_comp_self]
    · rintro _ ⟨x, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, hsplit.ker_eq, F.ker_modulus,
        Submodule.mem_orthogonal']
      intro z hz
      have hFz : F z = 0 := hz
      rw [ContinuousLinearMap.adjoint_inner_left, hFz, inner_zero_right]
  have hiter_eq : ∀ X₀ k, splittingIter F.modulus (rangeProj F.modulus)
      (projSplittingRest F.modulus) F.adjoint F.modulus.kerᗮ F.modulus.ker.isClosed_orthogonal
      F.modulus.ker.isCompl_orthogonal.symm hsplit X₀ k = frameSymmApproxIter F X₀ k := by
    intro X₀ k
    induction k with
    | zero => rw [splittingIter_zero, frameSymmApproxIter_zero]
    | succ k ih => rw [splittingIter_succ, hYM, hZM, ih, frameSymmApproxIter_succ]
  have hpsc : ProperSplittingConverges F.modulus (rangeProj F.modulus)
      (projSplittingRest F.modulus) hMcl hsplit := by
    rw [← projSplittingConverges_def]
    exact (projSplittingConverges_modulus_iff_norm_lt_one hFcl).mpr hnorm
  have hW_range : F.adjoint.range ≤ F.modulus.range :=
    (F.adjoint.range_le_iff_exists_comp_eq F.modulus).mpr
      ⟨F.polarFactor.adjoint, F.modulus_comp_adjoint_polarFactor⟩
  have hconv := (splittingIter_tendsto_iff_properSplittingConverges hMcl hW_range
    F.modulus.ker.isClosed_orthogonal F.modulus.ker.isCompl_orthogonal.symm hsplit).mpr hpsc
  have hlim : reducedSolution F.adjoint F.modulus F.modulus.kerᗮ
      F.modulus.ker.isClosed_orthogonal F.modulus.ker.isCompl_orthogonal.symm =
      (subspaceSynthesisCLM hS hv.isSubspaceFrame).adjoint := by
    rw [reducedSolution_orthogonal_ker, (rightFactorThru_modulus_eq_adjoint_polarFactor F).1,
      hadj_eq]
  refine ⟨hv, hsymm, fun X₀ ↦ ⟨hiter_eq X₀, ?_⟩⟩
  rw [← hlim]
  exact hconv X₀

/-! ### 5. Comparison with the positivity sufficient condition and infinite-dimensional witness -/

/-- If `f` is a frame for a closed subspace `S` with synthesis operator
`F = subspaceSynthesisCLM hS hf` such that `0 ≤ rangeProj F.adjoint - F.modulus` and
`(rangeProj F.adjoint - F.modulus).hilbertSchmidtEnergy lp2NatBasis ≠ ⊤`, then the projection
proper splitting of `F.modulus` converges and `‖rangeProj F.adjoint - F.modulus‖ < 1`. -/
theorem projSplittingConverges_modulus_of_nonneg_of_hilbertSchmidt
    {S : Submodule ℂ H} {f : ℕ → H} {A B : ℝ}
    (hS : IsClosed (S : Set H)) (hf : IsSubspaceFrame S f A B)
    (hpos : 0 ≤ rangeProj (subspaceSynthesisCLM hS hf).adjoint -
      (subspaceSynthesisCLM hS hf).modulus)
    (hHS : (rangeProj (subspaceSynthesisCLM hS hf).adjoint -
      (subspaceSynthesisCLM hS hf).modulus).hilbertSchmidtEnergy lp2NatBasis ≠ ⊤) :
    let F := subspaceSynthesisCLM hS hf
    let hMcl := F.isClosed_range_modulus_of_isClosed_range
      (isClosed_range_subspaceSynthesisCLM hS hf)
    ProjSplittingConverges F.modulus F.isSelfAdjoint_modulus hMcl ∧
      ‖rangeProj F.adjoint - F.modulus‖ < 1 := by
  dsimp only
  let F := subspaceSynthesisCLM hS hf
  let hFcl := isClosed_range_subspaceSynthesisCLM hS hf
  let hMcl := F.isClosed_range_modulus_of_isClosed_range hFcl
  let hsplit := isProperSplitting_proj F.isSelfAdjoint_modulus hMcl
  have hUM : 0 ≤ (rangeProj F.modulus).moorePenrose (hsplit.isClosed_range hMcl) ∘L F.modulus := by
    rw [moorePenrose_rangeProj, rangeProj_modulus_eq_rangeProj_adjoint,
      rangeProj_adjoint_comp_modulus]
    exact F.modulus_nonneg
  have hUV_eq : (rangeProj F.modulus).moorePenrose (hsplit.isClosed_range hMcl) ∘L
      projSplittingRest F.modulus = rangeProj F.adjoint - F.modulus := by
    rw [moorePenrose_rangeProj, projSplittingRest_def, rangeProj_modulus_eq_rangeProj_adjoint,
      ContinuousLinearMap.comp_sub, rangeProj_comp_rangeProj, rangeProj_adjoint_comp_modulus]
  have hUV_pos : 0 ≤ (rangeProj F.modulus).moorePenrose (hsplit.isClosed_range hMcl) ∘L
      projSplittingRest F.modulus := hUV_eq ▸ hpos
  have hUV_comp : IsCompactOperator
      ((rangeProj F.modulus).moorePenrose (hsplit.isClosed_range hMcl) ∘L
        projSplittingRest F.modulus) :=
    hUV_eq ▸ ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top hHS
  have hconv : ProjSplittingConverges F.modulus F.isSelfAdjoint_modulus hMcl := by
    rw [projSplittingConverges_def]
    exact (properSplittingConverges_of_nonneg_of_isCompactOperator hMcl hsplit hUM
      hUV_pos hUV_comp).1
  exact ⟨hconv, (projSplittingConverges_modulus_iff_norm_lt_one hFcl).mp hconv⟩

/-- Infinite-dimensional subspace frame witness on `ℓ²(ℕ, ℂ)` showing that the convergence
condition `(rangeProj F.adjoint - F.modulus).hilbertSchmidtEnergy lp2NatBasis ≠ ⊤` together with
`‖rangeProj F.adjoint - F.modulus‖ < 1` is strictly weaker than requiring
`0 ≤ rangeProj F.adjoint - F.modulus`: for `f 0 = (3 / 2) • e_0` and `f (i + 1) = e_{i+1}`, `f` is
a `(1, 9 / 4)`-frame for `⊤` with `rangeProj F.adjoint - F.modulus` of rank one, finite
Hilbert–Schmidt energy, and operator norm `1 / 2 < 1`, while
`¬ (0 ≤ rangeProj F.adjoint - F.modulus)`. -/
theorem exists_subspaceFrame_norm_lt_one_not_nonneg :
    let E := lp (fun _ : ℕ ↦ ℂ) 2
    let f : ℕ → E := fun i ↦ match i with
      | 0 => (3 / 2 : ℂ) • lp.single 2 0 1
      | i + 1 => lp.single 2 (i + 1) 1
    ∃ hf : IsSubspaceFrame (⊤ : Submodule ℂ E) f 1 (9 / 4),
      let F := subspaceSynthesisCLM isClosed_univ hf
      (rangeProj F.adjoint - F.modulus).hilbertSchmidtEnergy lp2NatBasis ≠ ⊤ ∧
        ‖rangeProj F.adjoint - F.modulus‖ = 1 / 2 ∧
        ‖rangeProj F.adjoint - F.modulus‖ < 1 ∧
        ProjSplittingConverges F.modulus F.isSelfAdjoint_modulus
          (F.isClosed_range_modulus_of_isClosed_range
            (isClosed_range_subspaceSynthesisCLM isClosed_univ hf)) ∧
        ¬ (0 ≤ rangeProj F.adjoint - F.modulus) := by
  dsimp only
  let E := lp (fun _ : ℕ ↦ ℂ) 2
  let e₀ : E := lp.single 2 (0 : ℕ) (1 : ℂ)
  let f : ℕ → E := fun i ↦ match i with
    | 0 => (3 / 2 : ℂ) • lp.single 2 0 1
    | i + 1 => lp.single 2 (i + 1) 1
  have hinner_single : ∀ (x : E) (i : ℕ), ‖⟪x, lp2NatBasis i⟫_ℂ‖ = ‖x i‖ := fun x i ↦ by
    rw [lp2NatBasis_apply, lp.inner_single_right]; simp
  let g₀ : E → ℕ → ℝ := fun x i ↦ if i = 0 then (5 / 4 : ℝ) * ‖x 0‖ ^ 2 else 0
  have hf_term : ∀ (x : E) (i : ℕ), ‖⟪x, f i⟫_ℂ‖ ^ 2 = ‖x i‖ ^ 2 + g₀ x i := fun x i ↦ by
    cases i with
    | zero =>
      dsimp only [f, g₀]
      rw [← lp2NatBasis_apply 0, inner_smul_right, norm_mul, hinner_single,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
      rw [h32]; ring
    | succ j =>
      dsimp only [f, g₀]
      rw [← lp2NatBasis_apply (j + 1), hinner_single,
        ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero j h).elim, add_zero]
  have hf : IsSubspaceFrame (⊤ : Submodule ℂ E) f 1 (9 / 4) := by
    rw [isSubspaceFrame_iff]
    refine ⟨fun _ ↦ Submodule.mem_top, zero_lt_one, by norm_num, fun x _ ↦ ?_⟩
    have hsum_x : Summable (fun i : ℕ ↦ ‖x i‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using x.2.summable (by norm_num)
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hlp := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
    have htsum_x : (∑' i : ℕ, ‖x i‖ ^ 2) = ‖x‖ ^ 2 := by
      rw [h2] at hlp; simpa only [Real.rpow_two] using hlp.symm
    have hsum_single : Summable (g₀ x) :=
      summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by
        dsimp only [g₀]; exact ite_eq_right_iff.mpr fun h0 ↦ (hi (Finset.mem_singleton.mpr h0)).elim
    simp_rw [hf_term x]
    have hsum : Summable (fun i : ℕ ↦ ‖x i‖ ^ 2 + g₀ x i) := hsum_x.add hsum_single
    have htsum_g0 : (∑' i : ℕ, g₀ x i) = (5 / 4 : ℝ) * ‖x 0‖ ^ 2 := by
      rw [tsum_eq_single 0 fun i hi ↦ by
        dsimp only [g₀]; exact ite_eq_right_iff.mpr fun h0 ↦ (hi h0).elim]
      dsimp only [g₀]; simp
    have htsum : (∑' i : ℕ, (‖x i‖ ^ 2 + g₀ x i)) = ‖x‖ ^ 2 + (5 / 4 : ℝ) * ‖x 0‖ ^ 2 := by
      rw [hsum_x.tsum_add hsum_single, htsum_x, htsum_g0]
    have hx0_le : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num) x 0) 2
    rw [htsum]
    exact ⟨hsum, by nlinarith [sq_nonneg ‖x 0‖], by nlinarith⟩
  let F := subspaceSynthesisCLM isClosed_univ hf
  let P₀ : E →L[ℂ] E := (innerSL ℂ e₀).smulRight e₀
  have hP₀_apply : ∀ x : E, P₀ x = (x 0) • e₀ := fun x ↦ by
    change ⟪e₀, x⟫_ℂ • e₀ = (x 0) • e₀; rw [lp.inner_single_left]; simp
  have hP₀_e0 : P₀ e₀ = e₀ := by rw [hP₀_apply]; simp [e₀]
  have hP₀_succ : ∀ j : ℕ, P₀ (lp.single 2 (j + 1) (1 : ℂ)) = 0 := fun j ↦ by
    rw [hP₀_apply, lp.single_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero j).symm, zero_smul]
  have hF_eq : F = (1 : E →L[ℂ] E) + (1 / 2 : ℂ) • P₀ := by
    symm; rw [eq_subspaceSynthesisCLM_iff]; intro i
    cases i with
    | zero =>
      rw [add_apply, one_apply_eq_self, smul_apply, hP₀_e0]
      change e₀ + (1 / 2 : ℂ) • e₀ = (3 / 2 : ℂ) • e₀
      conv_lhs => arg 1; rw [← one_smul ℂ e₀]
      rw [← add_smul]; norm_num
    | succ j =>
      rw [add_apply, one_apply_eq_self, smul_apply, hP₀_succ j, smul_zero, add_zero]
  have hP₀_sa : IsSelfAdjoint P₀ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
    change ⟪P₀ x, y⟫_ℂ = ⟪x, P₀ y⟫_ℂ
    rw [hP₀_apply, hP₀_apply, inner_smul_left, inner_smul_right, lp.inner_single_left,
      lp.inner_single_right]
    simp [mul_comm]
  have he₀_norm : ‖e₀‖ = 1 := by dsimp only [e₀]; rw [lp.norm_single (by norm_num), norm_one]
  have hP₀_inner : ∀ x : E, RCLike.re ⟪P₀ x, x⟫_ℂ = ‖x 0‖ ^ 2 := fun x ↦ by
    have hidem : P₀ (P₀ x) = P₀ x := by rw [hP₀_apply x, map_smul, hP₀_e0]
    have h1 : ⟪P₀ x, x⟫_ℂ = ⟪P₀ x, P₀ x⟫_ℂ := by
      calc ⟪P₀ x, x⟫_ℂ = ⟪P₀ (P₀ x), x⟫_ℂ := by rw [hidem]
        _ = ⟪P₀ x, P₀.adjoint x⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right P₀ (P₀ x) x).symm
        _ = ⟪P₀ x, P₀ x⟫_ℂ := by rw [hP₀_sa.adjoint_eq]
    rw [h1, inner_self_eq_norm_sq, hP₀_apply, norm_smul, he₀_norm, mul_one]
  have hF_sa : IsSelfAdjoint F := by
    rw [hF_eq]
    have h12 : IsSelfAdjoint (1 / 2 : ℂ) := by simp [IsSelfAdjoint]
    exact (IsSelfAdjoint.one (E →L[ℂ] E)).add (h12.smul hP₀_sa)
  have hF_re : ∀ x : E, RCLike.re ⟪F x, x⟫_ℂ = ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖x 0‖ ^ 2 := fun x ↦ by
    rw [hF_eq, add_apply, one_apply_eq_self, smul_apply, inner_add_left, inner_smul_left, map_add,
      inner_self_eq_norm_sq]
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h12, Complex.conj_ofReal, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_to_complex, hP₀_inner]
  have hF_pos : F.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def']
    refine ⟨hF_sa, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hF_re x]; positivity
  have hF_mod : F.modulus = F := hF_pos.modulus_eq
  have hF_ker : F.ker = ⊥ := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
    have h0 : RCLike.re ⟪F x, x⟫_ℂ = 0 := by rw [hx, inner_zero_left, map_zero]
    rw [hF_re x] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖x 0‖]))
  have hPFadj : rangeProj F.adjoint = 1 := by
    rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal,
      starProjection_congr_aux
        ((congrArg Submodule.orthogonal hF_ker).trans Submodule.bot_orthogonal_eq_top),
      Submodule.starProjection_top, ContinuousLinearMap.one_def]
  have hdiff_eq : rangeProj F.adjoint - F.modulus = -((1 / 2 : ℂ) • P₀) := by
    rw [hPFadj, hF_mod, hF_eq]; abel
  have hP₀_norm : ‖P₀‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, hP₀_apply, norm_smul, he₀_norm, mul_one]
      exact lp.norm_apply_le_norm (by norm_num) x 0
    · have h := P₀.le_opNorm e₀; rwa [hP₀_e0, he₀_norm, mul_one] at h
  have hnorm_eq : ‖rangeProj F.adjoint - F.modulus‖ = 1 / 2 := by
    rw [hdiff_eq, norm_neg, norm_smul, hP₀_norm, mul_one]; norm_num
  have hHS : (rangeProj F.adjoint - F.modulus).hilbertSchmidtEnergy lp2NatBasis ≠ ⊤ := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
    refine summable_of_ne_finset_zero (s := {0}) fun i hi ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ hi (Finset.mem_singleton.mpr h0)
    rw [lp2NatBasis_apply, hdiff_eq, neg_apply, smul_apply, hP₀_succ j, smul_zero, neg_zero,
      norm_zero]
    norm_num
  have hnot_pos : ¬ (0 ≤ rangeProj F.adjoint - F.modulus) := by
    intro hle
    have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp hle).re_inner_nonneg_left e₀
    rw [hdiff_eq, neg_apply, smul_apply, hP₀_e0, inner_neg_left, inner_smul_left,
      inner_self_eq_norm_sq_to_K, he₀_norm] at h
    norm_num at h
  have hlt : ‖rangeProj F.adjoint - F.modulus‖ < 1 := by rw [hnorm_eq]; norm_num
  exact ⟨hf, hHS, hnorm_eq, hlt, (projSplittingConverges_modulus_iff_norm_lt_one
    (isClosed_range_subspaceSynthesisCLM isClosed_univ hf)).mpr hlt, hnot_pos⟩

end SubspaceFramesComplete

end Papers.arxiv_2403_10247
