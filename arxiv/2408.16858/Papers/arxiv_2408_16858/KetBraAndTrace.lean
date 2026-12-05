module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Paupa, Piotr M. Sołtan,
   "Invariants of the quantum graph of the partial trace", arXiv:2408.16858 (v1),
   https://arxiv.org/abs/2408.16858v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

/-!
# Dirac Rank-One Operators, Operator Trace, and Hilbert–Schmidt Orthogonality

This module formalizes the finite-dimensional Hilbert-space operator preliminaries from Section 1.1
of Wojciech Paupa and Piotr M. Sołtan, *Invariants of the quantum graph of the partial trace*
(`arXiv:2408.16858v1`), under standard Lean axioms:

- Dirac rank-one operators `ketBra` ($|\xi\rangle\langle\eta| \in B(\mathscr{K}, \mathscr{H})$),
- the canonical operator trace `opTrace` ($\mathrm{Tr}$) and its rectangular cyclicity, tensor
  multiplicativity, and norm bound for positive operators,
- the Hilbert–Schmidt scalar product `hilbertSchmidtInner` ($\langle A \mid B \rangle =
  \mathrm{Tr}(A^* B)$) and orthogonal complement `hsOrthogonal` ($S^\perp$).

## Main declarations

- `Papers.arxiv_2408_16858.ketBra`
- `Papers.arxiv_2408_16858.opTrace`
- `Papers.arxiv_2408_16858.hilbertSchmidtInner`
- `Papers.arxiv_2408_16858.hsOrthogonal`

## Source correspondence

- `main.tex`, Section 1.1 (`\label{sect:not}`, lines 140–159).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16858

open scoped InnerProductSpace TensorProduct

/-- Every finite-dimensional complex inner product space is a proper metric space (and hence
complete), enabling `CStarAlgebra (H →L[ℂ] H)` on tensor products of finite-dimensional complex
Hilbert spaces. -/
scoped instance instProperSpaceOfFiniteDimensionalComplex (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    ProperSpace E :=
  FiniteDimensional.proper_rclike ℂ E

/-! ### Rank-one ket-bra operators -/

section KetBra

variable {H K L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The rank-one operator $|\xi\rangle\langle\eta| : \mathscr{K} \to \mathscr{H}$ sending
$\varphi \in \mathscr{K}$ to $\langle \eta \mid \varphi \rangle \xi$. -/
noncomputable def ketBra (ξ : H) (η : K) : K →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ ξ η

/-- Unfolding identity for `ketBra`. -/
theorem ketBra_def (ξ : H) (η : K) : ketBra ξ η = InnerProductSpace.rankOne ℂ ξ η := by rfl

@[simp, grind =]
theorem ketBra_apply (ξ : H) (η φ : K) : ketBra ξ η φ = ⟪η, φ⟫_ℂ • ξ :=
  InnerProductSpace.rankOne_apply ξ η φ

@[simp]
theorem ketBra_zero_left (η : K) : ketBra (0 : H) η = 0 := by
  ext φ; simp

@[simp]
theorem ketBra_zero_right (ξ : H) : ketBra ξ (0 : K) = 0 := by
  ext φ; simp

theorem ketBra_add_left (ξ₁ ξ₂ : H) (η : K) :
    ketBra (ξ₁ + ξ₂) η = ketBra ξ₁ η + ketBra ξ₂ η := by
  ext φ; simp [smul_add]

theorem ketBra_add_right (ξ : H) (η₁ η₂ : K) :
    ketBra ξ (η₁ + η₂) = ketBra ξ η₁ + ketBra ξ η₂ := by
  ext φ; simp [inner_add_left, add_smul]

theorem ketBra_smul_left (c : ℂ) (ξ : H) (η : K) :
    ketBra (c • ξ) η = c • ketBra ξ η := by
  ext φ
  simp only [ketBra_apply, smul_apply]
  exact smul_comm _ _ _

theorem ketBra_smul_right (c : ℂ) (ξ : H) (η : K) :
    ketBra ξ (c • η) = star c • ketBra ξ η := by
  ext φ
  simp only [ketBra_apply, smul_apply, inner_smul_left]
  change (star c * ⟪η, φ⟫_ℂ) • ξ = star c • ⟪η, φ⟫_ℂ • ξ
  rw [mul_smul]

@[simp]
theorem comp_ketBra (A : H →L[ℂ] L) (ξ : H) (η : K) :
    A ∘L ketBra ξ η = ketBra (A ξ) η := by
  ext φ; simp

theorem ketBra_comp_ketBra (ξ : H) (η ζ : K) (ω : L) :
    ketBra ξ η ∘L ketBra ζ ω = ⟪η, ζ⟫_ℂ • ketBra ξ ω := by
  ext φ
  simp only [ContinuousLinearMap.comp_apply, ketBra_apply, inner_smul_right, smul_apply]
  rw [← mul_smul, mul_comm, mul_smul]

@[simp]
theorem ketBra_mul_ketBra (ξ η ζ ω : H) :
    ketBra ξ η * ketBra ζ ω = ⟪η, ζ⟫_ℂ • ketBra ξ ω :=
  ketBra_comp_ketBra ξ η ζ ω

@[simp]
theorem adjoint_ketBra [CompleteSpace H] [CompleteSpace K] (ξ : H) (η : K) :
    (ketBra ξ η).adjoint = ketBra η ξ := by
  ext φ
  refine ext_inner_left ℂ fun ψ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ketBra_apply, ketBra_apply,
    inner_smul_right, inner_smul_left, inner_conj_symm]
  simp [mul_comm]

@[simp]
theorem star_ketBra [CompleteSpace H] (ξ η : H) :
    star (ketBra ξ η) = ketBra η ξ :=
  adjoint_ketBra ξ η

@[simp]
theorem ketBra_comp [CompleteSpace K] [CompleteSpace L] (ξ : H) (η : K) (B : L →L[ℂ] K) :
    ketBra ξ η ∘L B = ketBra ξ (B.adjoint η) := by
  ext φ
  simp [ContinuousLinearMap.adjoint_inner_left]

@[simp]
theorem mapL_ketBra {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (ξ₁ : H) (η₁ : K) (ξ₂ : L) (η₂ : M) :
    TensorProduct.mapL (ketBra ξ₁ η₁) (ketBra ξ₂ η₂) =
      ketBra (ξ₁ ⊗ₜ[ℂ] ξ₂) (η₁ ⊗ₜ[ℂ] η₂) := by
  apply ContinuousLinearMap.ext
  intro z
  refine TensorProduct.inductionOn z (fun x y ↦ ?_)
    (fun u v hu hv ↦ by simp [map_add, hu, hv])
  simp [TensorProduct.inner_tmul, TensorProduct.smul_tmul, smul_smul, mul_comm]

/-- For every vector $\xi \in \mathscr{H}$, the rank-one operator $|\xi\rangle\langle\xi|$ is
positive in $B(\mathscr{H})$. -/
theorem ketBra_self_nonneg [CompleteSpace H] (ξ : H) : 0 ≤ ketBra ξ ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · let u : H := ((‖ξ‖ : ℂ)⁻¹) • ξ
    have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
    have hu : ⟪u, u⟫_ℂ = 1 := by
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
      change star ((‖ξ‖ : ℂ)⁻¹) * ((‖ξ‖ : ℂ)⁻¹ * (‖ξ‖ : ℂ) ^ 2) = 1
      have hstar : star ((‖ξ‖ : ℂ)⁻¹) = (‖ξ‖ : ℂ)⁻¹ := by
        rw [star_inv₀]; exact congrArg Inv.inv (Complex.conj_ofReal ‖ξ‖)
      rw [hstar]
      field_simp [hn]
    have hsq : star (ketBra u ξ) * ketBra u ξ = ketBra ξ ξ := by
      rw [star_ketBra, ketBra_mul_ketBra, hu, one_smul]
    rw [← hsq]
    exact star_mul_self_nonneg (ketBra u ξ)

/-- The operator norm of $|\xi\rangle\langle\eta|$ equals $\|\xi\| \|\eta\|$. -/
theorem norm_ketBra (ξ : H) (η : K) : ‖ketBra ξ η‖ = ‖ξ‖ * ‖η‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
    rw [ketBra_apply, norm_smul]
    calc ‖⟪η, φ⟫_ℂ‖ * ‖ξ‖
        ≤ (‖η‖ * ‖φ‖) * ‖ξ‖ := by gcongr; exact norm_inner_le_norm η φ
      _ = ‖ξ‖ * ‖η‖ * ‖φ‖ := by ring
  · by_cases hη : η = 0
    · simp [hη]
    · have hpos : 0 < ‖η‖ := norm_pos_iff.mpr hη
      refine le_of_mul_le_mul_right ?_ hpos
      calc ‖ξ‖ * ‖η‖ * ‖η‖
          = ‖(‖η‖ ^ 2 : ℂ) • ξ‖ := by
            rw [norm_smul, Complex.norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (norm_nonneg η)]
            ring
        _ = ‖ketBra ξ η η‖ := by rw [ketBra_apply, inner_self_eq_norm_sq_to_K]; rfl
        _ ≤ ‖ketBra ξ η‖ * ‖η‖ := ContinuousLinearMap.le_opNorm (ketBra ξ η) η

/-- Completeness of an orthonormal basis expressed via rank-one ket-bra projections:
$\sum_i |b_i\rangle\langle b_i| = \mathds{1}$. -/
theorem sum_ketBra_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) :
    (∑ i : ι, ketBra (b i) (b i)) = ContinuousLinearMap.id ℂ H := by
  ext φ
  simp only [sum_apply, ketBra_apply, ContinuousLinearMap.id_apply]
  exact b.sum_repr' φ

/-- Decomposition of any bounded operator between finite-dimensional Hilbert spaces into
matrix units of two orthonormal bases. -/
theorem eq_sum_ketBra_orthonormalBasis {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bH : OrthonormalBasis ι ℂ H) (bK : OrthonormalBasis κ ℂ K) (M : K →L[ℂ] H) :
    M = ∑ i : ι, ∑ j : κ, ⟪bH i, M (bK j)⟫_ℂ • ketBra (bH i) (bK j) := by
  have h1 : M = (∑ i : ι, ketBra (bH i) (bH i)) ∘L M ∘L (∑ j : κ, ketBra (bK j) (bK j)) := by
    rw [sum_ketBra_orthonormalBasis bH, sum_ketBra_orthonormalBasis bK]
    ext φ; simp
  conv_lhs => rw [h1]
  ext φ
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    ketBra_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

end KetBra

/-! ### Canonical trace and Hilbert–Schmidt inner product -/

section TraceAndHilbertSchmidt

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The canonical operator trace $\mathrm{Tr} : B(\mathscr{H}) \to \mathbb{C}$ on a
finite-dimensional complex Hilbert space. -/
noncomputable def opTrace (A : H →L[ℂ] H) : ℂ :=
  TauCeti.traceCLM ℂ H A

/-- Unfolding identity for `opTrace`. -/
theorem opTrace_def (A : H →L[ℂ] H) : opTrace A = LinearMap.trace ℂ H A.toLinearMap := by
  rw [opTrace, TauCeti.traceCLM_apply]

@[simp]
theorem opTrace_zero : opTrace (0 : H →L[ℂ] H) = 0 := by
  simp [opTrace_def]

@[simp]
theorem opTrace_add (A B : H →L[ℂ] H) : opTrace (A + B) = opTrace A + opTrace B := by
  simp [opTrace_def]

@[simp]
theorem opTrace_sub (A B : H →L[ℂ] H) : opTrace (A - B) = opTrace A - opTrace B := by
  simp [opTrace_def]

@[simp]
theorem opTrace_neg (A : H →L[ℂ] H) : opTrace (-A) = -opTrace A := by
  simp [opTrace_def]

@[simp]
theorem opTrace_smul (c : ℂ) (A : H →L[ℂ] H) : opTrace (c • A) = c * opTrace A := by
  simp [opTrace_def]

theorem opTrace_sum {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) :
    opTrace (∑ i ∈ s, f i) = ∑ i ∈ s, opTrace (f i) := by
  simp [opTrace_def, map_sum]

@[simp]
theorem opTrace_one : opTrace (1 : H →L[ℂ] H) = (Module.finrank ℂ H : ℂ) := by
  rw [opTrace_def]
  exact LinearMap.trace_one ℂ H

@[simp]
theorem opTrace_id : opTrace (ContinuousLinearMap.id ℂ H) = (Module.finrank ℂ H : ℂ) :=
  opTrace_one

/-- Cyclicity of the canonical trace for rectangular operators $A \in B(\mathscr{K}, \mathscr{H})$
and $B \in B(\mathscr{H}, \mathscr{K})$: $\mathrm{Tr}(AB) = \mathrm{Tr}(BA)$. -/
theorem opTrace_comp_comm (A : K →L[ℂ] H) (B : H →L[ℂ] K) :
    opTrace (A ∘L B) = opTrace (B ∘L A) := by
  rw [opTrace_def, opTrace_def]
  exact LinearMap.trace_comp_comm' B.toLinearMap A.toLinearMap

theorem opTrace_mul_comm (A B : H →L[ℂ] H) :
    opTrace (A * B) = opTrace (B * A) :=
  opTrace_comp_comm A B

/-- Trace formula in any finite orthonormal basis:
$\mathrm{Tr}(A) = \sum_i \langle b_i \mid A b_i \rangle$. -/
theorem opTrace_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] H) :
    opTrace A = ∑ i : ι, ⟪b i, A (b i)⟫_ℂ := by
  classical
  rw [opTrace_def, LinearMap.trace_eq_matrix_trace ℂ b.toBasis A.toLinearMap]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
    b.coe_toBasis, b.repr_apply_apply, ContinuousLinearMap.coe_coe]

@[simp]
theorem opTrace_ketBra (ξ η : H) : opTrace (ketBra ξ η) = ⟪η, ξ⟫_ℂ := by
  have hlin : (ketBra ξ η).toLinearMap = (innerSL ℂ η).toLinearMap.smulRight ξ := by
    ext φ; simp
  rw [opTrace_def, hlin, LinearMap.trace_smulRight]
  rfl

@[simp]
theorem opTrace_star (A : H →L[ℂ] H) : opTrace (star A) = star (opTrace A) := by
  let b := stdOrthonormalBasis ℂ H
  rw [opTrace_eq_sum_orthonormalBasis b, opTrace_eq_sum_orthonormalBasis b, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪b i, A.adjoint (b i)⟫_ℂ = star ⟪b i, A (b i)⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, Complex.star_def]
  exact (inner_conj_symm (A (b i)) (b i)).symm

@[simp]
theorem opTrace_mapL (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    opTrace (TensorProduct.mapL A B) = opTrace A * opTrace B := by
  rw [opTrace_def, opTrace_def, opTrace_def, TensorProduct.toLinearMap_mapL,
    LinearMap.trace_tensorProduct']

/-- Conjugation by a linear isometric equivalence preserves `opTrace`. -/
theorem opTrace_conj_linearIsometryEquiv (U : H ≃ₗᵢ[ℂ] K) (A : H →L[ℂ] H) :
    opTrace ((U.toContinuousLinearMap ∘L A) ∘L U.symm.toContinuousLinearMap) = opTrace A := by
  rw [opTrace_comp_comm]
  have h : U.symm.toContinuousLinearMap ∘L (U.toContinuousLinearMap ∘L A) = A := by
    ext φ; simp
  rw [h]

theorem opTrace_re_nonneg_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    0 ≤ (opTrace A).re := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  rw [hR]
  let b := stdOrthonormalBasis ℂ H
  rw [opTrace_eq_sum_orthonormalBasis b, Complex.re_sum]
  have hterm (i : Fin (Module.finrank ℂ H)) :
      (⟪b i, (star R * R) (b i)⟫_ℂ).re = ‖R (b i)‖ ^ 2 := by
    change (⟪b i, R.adjoint (R (b i))⟫_ℂ).re = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [hterm]
  positivity

/-- For any positive operator $A \ge 0$ on a finite-dimensional complex Hilbert space, the
operator norm is bounded above by the trace: $\|A\| \le \mathrm{Re}\,\mathrm{Tr}(A)$. -/
theorem norm_le_re_opTrace_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    ‖A‖ ≤ (opTrace A).re := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  rw [hR]
  let b₀ := stdOrthonormalBasis ℂ H
  let b := b₀.toHilbertBasis
  have hfin : R.hilbertSchmidtEnergy b ≠ ⊤ := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    exact ne_of_lt (ENNReal.tsum_coe_ne_top_iff_summable.2 Summable.of_finite |>.lt_top)
  have hle := ContinuousLinearMap.norm_le_hilbertSchmidtNorm R b hfin
  have hsq : ‖R‖ ^ 2 ≤ R.hilbertSchmidtNorm ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg R) hle 2
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm R b] at hsq
  have henergy : (R.hilbertSchmidtEnergy b).toReal = (opTrace (star R * R)).re := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype, ENNReal.toReal_sum
      (fun _ _ ↦ by simp)]
    rw [opTrace_eq_sum_orthonormalBasis b₀, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : b i = b₀ i := OrthonormalBasis.coe_toHilbertBasis b₀ ▸ rfl
    have hmul : (star R * R) (b₀ i) = R.adjoint (R (b₀ i)) := rfl
    rw [hbi, hmul, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      ENNReal.toReal_pow, toReal_eNorm]
    norm_cast
  rw [CStarRing.norm_star_mul_self, ← sq, ← henergy]
  exact hsq

/-- The Hilbert–Schmidt scalar product $\langle A \mid B \rangle = \mathrm{Tr}(A^* B)$ on
$B(\mathscr{H})$, conjugate-linear in the first variable and linear in the second variable. -/
noncomputable def hilbertSchmidtInner (A B : H →L[ℂ] H) : ℂ :=
  opTrace (star A * B)

/-- Unfolding identity for `hilbertSchmidtInner`. -/
theorem hilbertSchmidtInner_def (A B : H →L[ℂ] H) :
    hilbertSchmidtInner A B = opTrace (star A * B) := by rfl

@[simp]
theorem hilbertSchmidtInner_zero_left (B : H →L[ℂ] H) :
    hilbertSchmidtInner (0 : H →L[ℂ] H) B = 0 := by
  simp [hilbertSchmidtInner_def]

@[simp]
theorem hilbertSchmidtInner_zero_right (A : H →L[ℂ] H) :
    hilbertSchmidtInner A (0 : H →L[ℂ] H) = 0 := by
  simp [hilbertSchmidtInner_def]

theorem hilbertSchmidtInner_add_left (A₁ A₂ B : H →L[ℂ] H) :
    hilbertSchmidtInner (A₁ + A₂) B = hilbertSchmidtInner A₁ B + hilbertSchmidtInner A₂ B := by
  simp [hilbertSchmidtInner_def, add_mul]

theorem hilbertSchmidtInner_add_right (A B₁ B₂ : H →L[ℂ] H) :
    hilbertSchmidtInner A (B₁ + B₂) = hilbertSchmidtInner A B₁ + hilbertSchmidtInner A B₂ := by
  simp [hilbertSchmidtInner_def, mul_add]

theorem hilbertSchmidtInner_smul_left (c : ℂ) (A B : H →L[ℂ] H) :
    hilbertSchmidtInner (c • A) B = star c * hilbertSchmidtInner A B := by
  simp [hilbertSchmidtInner_def]

theorem hilbertSchmidtInner_smul_right (c : ℂ) (A B : H →L[ℂ] H) :
    hilbertSchmidtInner A (c • B) = c * hilbertSchmidtInner A B := by
  simp [hilbertSchmidtInner_def]

theorem hilbertSchmidtInner_conj_symm (A B : H →L[ℂ] H) :
    star (hilbertSchmidtInner A B) = hilbertSchmidtInner B A := by
  rw [hilbertSchmidtInner_def, hilbertSchmidtInner_def, ← opTrace_star]
  simp

@[simp]
theorem hilbertSchmidtInner_ketBra_left (ξ η : H) (B : H →L[ℂ] H) :
    hilbertSchmidtInner (ketBra ξ η) B = ⟪ξ, B η⟫_ℂ := by
  rw [hilbertSchmidtInner_def, star_ketBra]
  change opTrace (ketBra η ξ ∘L B) = ⟪ξ, B η⟫_ℂ
  rw [ketBra_comp, opTrace_ketBra, ContinuousLinearMap.adjoint_inner_left]

@[simp]
theorem hilbertSchmidtInner_ketBra_right (A : H →L[ℂ] H) (ξ η : H) :
    hilbertSchmidtInner A (ketBra ξ η) = ⟪A η, ξ⟫_ℂ := by
  rw [← hilbertSchmidtInner_conj_symm, hilbertSchmidtInner_ketBra_left]
  exact inner_conj_symm (A η) ξ

@[simp]
theorem hilbertSchmidtInner_mapL (A₁ A₂ : H →L[ℂ] H) (B₁ B₂ : K →L[ℂ] K) :
    hilbertSchmidtInner (TensorProduct.mapL A₁ B₁) (TensorProduct.mapL A₂ B₂) =
      hilbertSchmidtInner A₁ A₂ * hilbertSchmidtInner B₁ B₂ := by
  rw [hilbertSchmidtInner_def, hilbertSchmidtInner_def, hilbertSchmidtInner_def]
  change opTrace ((TensorProduct.mapL A₁ B₁).adjoint * TensorProduct.mapL A₂ B₂) = _
  rw [TensorProduct.adjoint_mapL, ← TensorProduct.mapL_mul, opTrace_mapL]
  rfl

/-- Non-degeneracy of the Hilbert–Schmidt scalar product:
$\langle A \mid A \rangle = 0$ if and only if $A = 0$. -/
theorem hilbertSchmidtInner_self_eq_zero_iff (A : H →L[ℂ] H) :
    hilbertSchmidtInner A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hre : (hilbertSchmidtInner A A).re = 0 := by rw [h]; rfl
    let b := stdOrthonormalBasis ℂ H
    rw [hilbertSchmidtInner_def, opTrace_eq_sum_orthonormalBasis b, Complex.re_sum] at hre
    have hterm (i : Fin (Module.finrank ℂ H)) :
        (⟪b i, (star A * A) (b i)⟫_ℂ).re = ‖A (b i)‖ ^ 2 := by
      change (⟪b i, A.adjoint (A (b i))⟫_ℂ).re = _
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      norm_cast
    simp_rw [hterm] at hre
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖A (b i)‖)).mp hre
    ext φ
    rw [← b.sum_repr' φ, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [map_smul, norm_eq_zero.mp (sq_eq_zero_iff.mp (hall i hi)), smul_zero]
  · rintro rfl
    simp

/-- Extensionality with respect to `hilbertSchmidtInner`: if $\langle A \mid X \rangle = 0$ for all
$A \in B(\mathscr{H})$, then $X = 0$. -/
theorem eq_zero_of_forall_hilbertSchmidtInner_eq_zero {X : H →L[ℂ] H}
    (h : ∀ A : H →L[ℂ] H, hilbertSchmidtInner A X = 0) : X = 0 :=
  (hilbertSchmidtInner_self_eq_zero_iff X).mp (h X)

/-- The Hilbert–Schmidt orthogonal complement $S^\perp \subset B(\mathscr{H})$ of a complex linear
subspace $S \subset B(\mathscr{H})$. -/
noncomputable def hsOrthogonal (S : Submodule ℂ (H →L[ℂ] H)) : Submodule ℂ (H →L[ℂ] H) where
  carrier := { X : H →L[ℂ] H | ∀ A ∈ S, hilbertSchmidtInner A X = 0 }
  add_mem' {X Y} hX hY A hA := by rw [hilbertSchmidtInner_add_right, hX A hA, hY A hA, add_zero]
  zero_mem' A _ := hilbertSchmidtInner_zero_right A
  smul_mem' c {X} hX A hA := by rw [hilbertSchmidtInner_smul_right, hX A hA, mul_zero]

@[simp, grind =]
theorem mem_hsOrthogonal_iff {S : Submodule ℂ (H →L[ℂ] H)} {X : H →L[ℂ] H} :
    X ∈ hsOrthogonal S ↔ ∀ A ∈ S, hilbertSchmidtInner A X = 0 :=
  Iff.rfl

theorem hsOrthogonal_span_iff {G : Set (H →L[ℂ] H)} {X : H →L[ℂ] H} :
    X ∈ hsOrthogonal (Submodule.span ℂ G) ↔ ∀ A ∈ G, hilbertSchmidtInner A X = 0 := by
  rw [mem_hsOrthogonal_iff]
  constructor
  · exact fun h A hA ↦ h A (Submodule.subset_span hA)
  · intro h A hA
    refine Submodule.span_induction (fun B hB ↦ h B hB) (by simp)
      (fun B₁ B₂ _ _ h₁ h₂ ↦ by rw [hilbertSchmidtInner_add_left, h₁, h₂, add_zero])
      (fun c B _ hB ↦ by rw [hilbertSchmidtInner_smul_left, hB, mul_zero]) hA

theorem hsOrthogonal_antitone {S₁ S₂ : Submodule ℂ (H →L[ℂ] H)} (h : S₁ ≤ S₂) :
    hsOrthogonal S₂ ≤ hsOrthogonal S₁ :=
  fun _ hX A hA ↦ hX A (h hA)

@[simp]
theorem hsOrthogonal_top : hsOrthogonal (⊤ : Submodule ℂ (H →L[ℂ] H)) = ⊥ := by
  ext X
  simp only [mem_hsOrthogonal_iff, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  exact ⟨eq_zero_of_forall_hilbertSchmidtInner_eq_zero, fun h ↦ by subst h; simp⟩

end TraceAndHilbertSchmidt

end Papers.arxiv_2408_16858
