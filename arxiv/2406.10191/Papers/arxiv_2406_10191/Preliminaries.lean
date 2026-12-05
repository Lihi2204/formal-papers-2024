module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Sobolev spaces of
   vector-valued functions on compact groups", arXiv:2406.10191v1 (2024-06-14),
   https://arxiv.org/abs/2406.10191v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CompactGroupPlancherel
public import PaperLib.Analysis.Fourier.CompactGroupVector
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.UnitaryGroup

/-!
# Harmonic Analysis Preliminaries for Vector-Valued Functions on Compact Groups

This module formalizes the Section 2 preliminaries of Yaogan Mensah,
*"Sobolev spaces of vector-valued functions on compact groups"*
(`arXiv:2406.10191v1`, 2024-06-14):

1. **The compact non-abelian group $SU(2)$**: `SpecialUnitaryTwo`, its explicit $2 \times 2$
   matrix parameterization `mem_specialUnitaryTwo_iff`, and non-commutativity
   `specialUnitaryTwo_noncomm`.
2. **The unitary dual and chosen irreducible representations**: `UnitaryDual`, `repModel`,
   `repDim`, `repSpace`, `repDim_pos`, `unitaryDualSkeleton`, `repBasis`, and matrix coefficients
   `matrixCoeffFn` with continuity and unit norm bounds.
3. **Vector-valued Fourier transform, $L^2$ inversion, and Plancherel isometry**:
   `fourierTransformFun`, `fourierTransform`, `fourierTransformLp`, linearity and $L^1$ norm
   estimates (`norm_fourierTransformFun_le`), $L^p$ Fourier uniqueness
   (`eq_zero_of_fourierTransformLp_eq_zero`), the finite-support inversion sum
   `fourierInversionSum`, and for a complex Hilbert space $E$ the Plancherel linear isometric
   equivalence `fourierPlancherelEquiv`, norm identity `norm_sq_fourierTransformLp`, and
   unconditional $L^2$ Fourier inversion series `hasSum_fourierSingleModeLp`,
   `tsum_fourierSingleModeLp`.
4. **Weighted Schatten-type sequence spaces $\mathscr{S}_p(\widehat{G}, E)$**:
   `SesqFormSpace`, `MemSchattenSpace`, `SchattenSpace`, `schattenNorm_rpow_eq`,
   `schattenNorm_eq`, and completeness for $1 \le p \le \infty$ when $E$ is a complex Banach space.
5. **Finite-dimensional $\ell^p$ comparison inequalities**: `finLpNorm`, `bddAbove_range_norm_fin`,
   `finLpNorm_le_of_le` ($\|x\|_q \le \|x\|_p$), and `finLpNorm_le_card_rpow_mul`
   ($\|x\|_p \le n^{1/p - 1/q} \|x\|_q$) for $1 \le p \le q \le \infty$.

## Main declarations

* `Papers.arxiv_2406_10191.SpecialUnitaryTwo`,
  `Papers.arxiv_2406_10191.mem_specialUnitaryTwo_iff`,
  `Papers.arxiv_2406_10191.specialUnitaryTwo_noncomm`: $SU(2)$ as a concrete non-abelian
  compact Hausdorff group.
* `Papers.arxiv_2406_10191.UnitaryDual`, `Papers.arxiv_2406_10191.repModel`,
  `Papers.arxiv_2406_10191.repDim`, `Papers.arxiv_2406_10191.repSpace`,
  `Papers.arxiv_2406_10191.repDim_pos`, `Papers.arxiv_2406_10191.unitaryDualSkeleton`,
  `Papers.arxiv_2406_10191.repBasis`, `Papers.arxiv_2406_10191.matrixCoeffFn`: unitary dual
  $\widehat{G}$ and matrix coefficients $u_{i,j}^\sigma$.
* `Papers.arxiv_2406_10191.fourierTransformFun`,
  `Papers.arxiv_2406_10191.fourierTransform`, `Papers.arxiv_2406_10191.fourierTransformLp`,
  `Papers.arxiv_2406_10191.norm_fourierTransformFun_le`,
  `Papers.arxiv_2406_10191.eq_zero_of_fourierTransformLp_eq_zero`,
  `Papers.arxiv_2406_10191.fourierInversionSum`: vector-valued Fourier transform, uniqueness,
  and finite-support inversion sum.
* `Papers.arxiv_2406_10191.fourierPlancherelEquiv`,
  `Papers.arxiv_2406_10191.norm_sq_fourierTransformLp`,
  `Papers.arxiv_2406_10191.fourierSingleModeLp`,
  `Papers.arxiv_2406_10191.hasSum_fourierSingleModeLp`,
  `Papers.arxiv_2406_10191.tsum_fourierSingleModeLp`: Hilbert-space Plancherel isometry and
  $L^2(G, E)$ Fourier inversion series.
* `Papers.arxiv_2406_10191.SesqFormSpace`, `Papers.arxiv_2406_10191.MemSchattenSpace`,
  `Papers.arxiv_2406_10191.SchattenSpace`, `Papers.arxiv_2406_10191.schattenNorm_rpow_eq`,
  `Papers.arxiv_2406_10191.schattenNorm_eq`,
  `Papers.arxiv_2406_10191.completeSpace_schattenSpace`: weighted sequence spaces
  $\mathscr{S}_p(\widehat{G}, E)$ for $p \in [0, \infty]$.
* `Papers.arxiv_2406_10191.finLpNorm`, `Papers.arxiv_2406_10191.bddAbove_range_norm_fin`,
  `Papers.arxiv_2406_10191.finLpNorm_le_of_le`,
  `Papers.arxiv_2406_10191.finLpNorm_le_card_rpow_mul`: finite-dimensional $\ell^p$–$\ell^q$
  comparison inequalities.

## Source correspondence

* Section 2 of `arXiv:2406.10191v1`:
  * $SU(2)$ example (`main.tex:96-99`): `SpecialUnitaryTwo`, `mem_specialUnitaryTwo_iff`,
    `specialUnitaryTwo_noncomm`.
  * Unitary dual $\widehat{G}$, representation spaces $H_\sigma$, dimensions $d_\sigma$, bases
    $\{\xi_i^\sigma\}$, and matrix coefficients $u_{i,j}^\sigma$ (`main.tex:100-114`):
    `UnitaryDual`, `repModel`, `repDim`, `repSpace`, `repDim_pos`, `unitaryDualSkeleton`,
    `repBasis`, `matrixCoeffFn`.
  * Vector-valued Fourier transform (`\ref{Fourier}`, `main.tex:116-120`), $L^2$ inversion formula
    (Eq. (2), `main.tex:121-123`), and Plancherel isometric bijection (`main.tex:137`):
    `fourierTransformFun`, `fourierTransform`, `fourierTransformLp`,
    `norm_fourierTransformFun_le`, `eq_zero_of_fourierTransformLp_eq_zero`,
    `fourierInversionSum`, `fourierPlancherelEquiv`, `norm_sq_fourierTransformLp`,
    `fourierSingleModeLp`, `hasSum_fourierSingleModeLp`, `tsum_fourierSingleModeLp`.
  * Spaces $\mathscr{S}(H_\sigma \times H_\sigma, E)$, $\mathscr{S}(\widehat{G}, E)$,
    $\mathscr{S}_p(\widehat{G}, E)$, norm, and completeness (`main.tex:124-136`): `SesqFormSpace`,
    `MemSchattenSpace`, `SchattenSpace`, `schattenNorm_rpow_eq`, `schattenNorm_eq`,
    `completeSpace_schattenSpace`.
  * Finite-dimensional $\ell^p$ comparison (`\ref{Comparison}`, `main.tex:141-145`): `finLpNorm`,
    `bddAbove_range_norm_fin`, `finLpNorm_le_of_le`, `finLpNorm_le_card_rpow_mul`.

## Formalization Notes

* In Section 2 (`main.tex:121-123, 137`) of `arXiv:2406.10191v1`, the $L^2(G, E)$ inversion formula
  and isometric Plancherel correspondence $L^2(G, E) \simeq \mathscr{S}_2(\widehat{G}, E)$ cited
  from Assiamoua–Olubummo (`\cite{Assiamoua}`) hold when $E$ is a complex Hilbert space
  (`[InnerProductSpace ℂ E]`), as formalized in `section HilbertPlancherelAndInversion` below.
  See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2406_10191

open CompactGroupHarmonic

/-! ### The special unitary group $SU(2)$ -/

section SpecialUnitaryTwo

/-- The special unitary group $SU(2)$ of $2 \times 2$ complex unitary matrices with determinant
$1$, serving as a concrete non-abelian compact Hausdorff topological group. -/
abbrev SpecialUnitaryTwo : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ

private lemma conj_mul_self_eq_norm_sq (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Characterization of $SU(2)$: a $2 \times 2$ complex matrix $A$ belongs to
`Matrix.specialUnitaryGroup (Fin 2) ℂ` if and only if
$A = \begin{pmatrix} a & b \\ -\overline{b} & \overline{a} \end{pmatrix}$ for some
$a, b \in \mathbb{C}$ satisfying $|a|^2 + |b|^2 = 1$. -/
theorem mem_specialUnitaryTwo_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔
      ∃ a b : ℂ, A = !![a, b; -(starRingEnd ℂ b), starRingEnd ℂ a] ∧
        ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
  constructor
  · intro hA
    have hstar : star A = A.adjugate :=
      Matrix.specialUnitaryGroup.star_eq_adjugate ⟨A, hA⟩
    rw [Matrix.adjugate_fin_two] at hstar
    have h11 : A 1 1 = starRingEnd ℂ (A 0 0) := by
      simpa using (congrFun (congrFun hstar 0) 0).symm
    have h10 : A 1 0 = -(starRingEnd ℂ (A 0 1)) :=
      neg_eq_iff_eq_neg.mp (by simpa using (congrFun (congrFun hstar 1) 0).symm)
    refine ⟨A 0 0, A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h11, h10]
    · have hdet : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hA).2
      rw [Matrix.det_fin_two, h11, h10, mul_neg, sub_neg_eq_add, conj_mul_self_eq_norm_sq,
        conj_mul_self_eq_norm_sq, ← Complex.ofReal_add, ← Complex.ofReal_one,
        Complex.ofReal_inj] at hdet
      exact hdet
  · rintro ⟨a, b, rfl, hab⟩
    have hab' : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1 := by
      rw [conj_mul_self_eq_norm_sq, conj_mul_self_eq_norm_sq, ← Complex.ofReal_add, hab,
        Complex.ofReal_one]
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hab'
      · have h01 : a * -b + b * a = 0 := by ring
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01
      · have h10 : -(starRingEnd ℂ b) * starRingEnd ℂ a +
            starRingEnd ℂ a * starRingEnd ℂ b = 0 := by ring
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using h10
      · have h11 : -(starRingEnd ℂ b) * -b + starRingEnd ℂ a * a = 1 := by
          linear_combination hab'
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using h11
    · rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_neg, sub_neg_eq_add]
      exact hab'

/-- $SU(2)$ is non-abelian: there exist $A, B \in SU(2)$ such that $A B \ne B A$. -/
theorem specialUnitaryTwo_noncomm :
    ∃ A B : SpecialUnitaryTwo, A * B ≠ B * A := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
  let B₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have hA : A₀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    (mem_specialUnitaryTwo_iff A₀).mpr ⟨Complex.I, 0, by simp [A₀], by simp⟩
  have hB : B₀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    (mem_specialUnitaryTwo_iff B₀).mpr ⟨0, 1, by simp [B₀], by simp⟩
  refine ⟨⟨A₀, hA⟩, ⟨B₀, hB⟩, fun h ↦ ?_⟩
  have h01 : (A₀ * B₀) 0 1 = (B₀ * A₀) 0 1 :=
    congrFun (congrFun (congrArg Subtype.val h) 0) 1
  simp only [A₀, B₀, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01
  have him := congrArg Complex.im h01
  norm_num at him

end SpecialUnitaryTwo

/-! ### Unitary dual $\widehat{G}$ and chosen irreducible representations -/

section UnitaryDual

/-- The unitary dual $\widehat{G}$ of a topological group $G$, defined as the set of unitary
equivalence classes of continuous finite-dimensional irreducible unitary representations. -/
abbrev UnitaryDual (G : Type*) [Group G] [TopologicalSpace G] : Type _ :=
  TauCeti.IrrepClass ℂ G

/-- The chosen representatives `TauCeti.IrrepClass.model` form a skeleton of the unitary dual of
$G$. -/
theorem unitaryDualSkeleton (G : Type*) [Group G] [TopologicalSpace G] :
    TauCeti.IsIrrepSkeleton (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) :=
  TauCeti.isIrrepSkeleton_model ℂ G

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Chosen representative model `TauCeti.IrrepModel ℂ G` for `σ : UnitaryDual G`. -/
noncomputable abbrev repModel (σ : UnitaryDual G) : TauCeti.IrrepModel ℂ G :=
  TauCeti.IrrepClass.model σ

/-- Unfolding identity for `repModel`. -/
theorem repModel_def (σ : UnitaryDual G) :
    repModel σ = TauCeti.IrrepClass.model σ :=
  (rfl)

/-- Finite dimension $d_\sigma = \dim H_\sigma$ of `σ : UnitaryDual G`. -/
noncomputable abbrev repDim (σ : UnitaryDual G) : ℕ :=
  (repModel σ).dim

/-- Unfolding identity for `repDim`. -/
theorem repDim_def (σ : UnitaryDual G) :
    repDim σ = (TauCeti.IrrepClass.model σ).dim :=
  (rfl)

/-- Representation Hilbert space $H_\sigma$ of the chosen representative for `σ : UnitaryDual G`.
-/
abbrev repSpace (σ : UnitaryDual G) : Type :=
  EuclideanSpace ℂ (Fin (repDim σ))

/-- Every `σ : UnitaryDual G` has positive dimension $0 < d_\sigma$. -/
theorem repDim_pos (σ : UnitaryDual G) : 0 < repDim σ :=
  (repModel σ).dim_pos

/-- Chosen orthonormal basis $\{\xi_1^\sigma, \dots, \xi_{d_\sigma}^\sigma\}$ of `repSpace σ`
indexed by `Fin (repDim σ)`. -/
noncomputable abbrev repBasis (σ : UnitaryDual G) :
    OrthonormalBasis (Fin (repDim σ)) ℂ (repSpace σ) :=
  (repModel σ).basis

/-- Matrix coefficient $u_{i,j}^\sigma(x) = \langle \sigma(x)\xi_i^\sigma, \xi_j^\sigma
\rangle_{H_\sigma}$ of `σ : UnitaryDual G` with respect to `repBasis σ`. -/
noncomputable def matrixCoeffFn (σ : UnitaryDual G) (i j : Fin (repDim σ)) (x : G) : ℂ :=
  ⟪(repModel σ).rep x (repBasis σ i), repBasis σ j⟫_ℂ

/-- Unfolding identity for `matrixCoeffFn`. -/
theorem matrixCoeffFn_def (σ : UnitaryDual G) (i j : Fin (repDim σ)) (x : G) :
    matrixCoeffFn σ i j x = ⟪(repModel σ).rep x (repBasis σ i), repBasis σ j⟫_ℂ :=
  (rfl)

/-- Evaluation formula for `matrixCoeffFn`. -/
@[simp, grind =]
theorem matrixCoeffFn_apply (σ : UnitaryDual G) (i j : Fin (repDim σ)) (x : G) :
    matrixCoeffFn σ i j x = ⟪(repModel σ).rep x (repBasis σ i), repBasis σ j⟫_ℂ :=
  (rfl)

/-- Continuity of the matrix coefficients $u_{i,j}^\sigma : G \to \mathbb{C}$. -/
@[fun_prop]
theorem continuous_matrixCoeffFn (σ : UnitaryDual G) (i j : Fin (repDim σ)) :
    Continuous (matrixCoeffFn σ i j) :=
  ((repModel σ).continuous_rep.clm_apply continuous_const).inner continuous_const

/-- Uniform unit bound $|u_{i,j}^\sigma(x)| \le 1$ for matrix coefficients of unitary
representations. -/
theorem norm_matrixCoeffFn_le_one (σ : UnitaryDual G) (i j : Fin (repDim σ)) (x : G) :
    ‖matrixCoeffFn σ i j x‖ ≤ 1 := by
  rw [matrixCoeffFn_apply]
  have h := (repModel σ).isUnitary.norm_inner_map_le x (repBasis σ i) (repBasis σ j)
  simpa [(repBasis σ).norm_eq_one i, (repBasis σ).norm_eq_one j] using h

end UnitaryDual

/-! ### Vector-valued Fourier transform, inversion sum, and spaces $\mathscr{S}_p(\widehat{G}, E)$
-/

section SesquilinearAndSchatten

/-- Product space $\mathscr{S}(\widehat{G}, E) = \prod_{\sigma \in \widehat{G}}
\mathscr{S}(H_\sigma \times H_\sigma, E)$ of families of $E$-valued sesquilinear maps on
$H_\sigma \times H_\sigma$. -/
abbrev SesqFormSpace (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] : Type _ :=
  CompactGroupHarmonic.SchattenSesq (repModel (G := G)) E

/-- Weighted sequence space $\mathscr{S}_p(\widehat{G}, E)$ ($p \in [0, \infty]$) of sesquilinear
families $\phi \in \mathscr{S}(\widehat{G}, E)$ with weighted $\ell^p$ matrix coefficients. -/
abbrev SchattenSpace (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℝ≥0∞) : Type _ :=
  CompactGroupHarmonic.SchattenSeq (repModel (G := G)) p E

/-- Completeness of $\mathscr{S}_p(\widehat{G}, E)$ for $1 \le p \le \infty$ when $E$ is a complex
Banach space. -/
theorem completeSpace_schattenSpace (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (SchattenSpace G E p) :=
  inferInstance

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Membership predicate for the weighted sequence space $\mathscr{S}_p(\widehat{G}, E)$
($p \in [0, \infty]$). -/
@[expose]
def MemSchattenSpace (p : ℝ≥0∞) (φ : SesqFormSpace G E) : Prop :=
  CompactGroupHarmonic.MemSchattenSeq (repModel (G := G)) p φ

/-- Unfolding identity for `MemSchattenSpace`. -/
theorem memSchattenSpace_def (p : ℝ≥0∞) (φ : SesqFormSpace G E) :
    MemSchattenSpace p φ =
      CompactGroupHarmonic.MemSchattenSeq (repModel (G := G)) p φ :=
  rfl

/-- Equivalence between `MemSchattenSpace` and `CompactGroupHarmonic.MemSchattenSeq`. -/
@[simp, grind =]
theorem memSchattenSpace_iff_memSchattenSeq (p : ℝ≥0∞) (φ : SesqFormSpace G E) :
    MemSchattenSpace p φ ↔ CompactGroupHarmonic.MemSchattenSeq (repModel (G := G)) p φ :=
  Iff.rfl

/-- Characterization of membership in $\mathscr{S}_p(\widehat{G}, E)$ for $0 < p < \infty$. -/
theorem memSchattenSpace_iff {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (φ : SesqFormSpace G E) :
    MemSchattenSpace p φ ↔
      Summable fun σ : UnitaryDual G ↦
        (repDim σ : ℝ) *
          ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
            ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ p.toReal :=
  CompactGroupHarmonic.memSchattenSeq_iff (repModel (G := G)) hp0 hptop φ

/-- Characterization of membership in $\mathscr{S}_r(\widehat{G}, E)$ for real $0 < r$. -/
theorem memSchattenSpace_ofReal_iff {r : ℝ} (hr : 0 < r) (φ : SesqFormSpace G E) :
    MemSchattenSpace (ENNReal.ofReal r) φ ↔
      Summable fun σ : UnitaryDual G ↦
        (repDim σ : ℝ) *
          ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
            ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ r :=
  CompactGroupHarmonic.memSchattenSeq_ofReal_iff (repModel (G := G)) hr φ

/-- Characterization of membership in $\mathscr{S}_1(\widehat{G}, E)$. -/
theorem memSchattenSpace_one_iff (φ : SesqFormSpace G E) :
    MemSchattenSpace 1 φ ↔
      Summable fun σ : UnitaryDual G ↦
        (repDim σ : ℝ) *
          ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
            ‖φ σ (repBasis σ j) (repBasis σ i)‖ :=
  CompactGroupHarmonic.memSchattenSeq_one_iff (repModel (G := G)) φ

/-- Characterization of membership in $\mathscr{S}_2(\widehat{G}, E)$. -/
theorem memSchattenSpace_two_iff (φ : SesqFormSpace G E) :
    MemSchattenSpace 2 φ ↔
      Summable fun σ : UnitaryDual G ↦
        (repDim σ : ℝ) *
          ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
            ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ 2 :=
  CompactGroupHarmonic.memSchattenSeq_two_iff (repModel (G := G)) φ

/-- Norm-power formula in $\mathscr{S}_p(\widehat{G}, E)$ ($0 < p < \infty$):
$\|\phi\|_{\mathscr{S}_p}^p = \sum_{\sigma \in \widehat{G}} d_\sigma \sum_{i,j}
\|\phi(\sigma)(\xi_j^\sigma, \xi_i^\sigma)\|_E^p$. -/
theorem schattenNorm_rpow_eq {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (φ : SchattenSpace G E p) :
    ‖φ‖ ^ p.toReal = ∑' σ : UnitaryDual G, (repDim σ : ℝ) *
      ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖φ.toSesq σ (repBasis σ j) (repBasis σ i)‖ ^ p.toReal :=
  CompactGroupHarmonic.schattenSeq_norm_rpow_eq hp0 hptop φ

/-- Norm formula in $\mathscr{S}_p(\widehat{G}, E)$ ($0 < p < \infty$):
$\|\phi\|_{\mathscr{S}_p} = \left(\sum_{\sigma \in \widehat{G}} d_\sigma \sum_{i,j}
\|\phi(\sigma)(\xi_j^\sigma, \xi_i^\sigma)\|_E^p\right)^{1/p}$. -/
theorem schattenNorm_eq {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (φ : SchattenSpace G E p) :
    ‖φ‖ = (∑' σ : UnitaryDual G, (repDim σ : ℝ) *
      ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖φ.toSesq σ (repBasis σ j) (repBasis σ i)‖ ^ p.toReal) ^ (1 / p.toReal) :=
  CompactGroupHarmonic.schattenSeq_norm_eq hp0 hptop φ

/-- Norm-power formula in $\mathscr{S}_r(\widehat{G}, E)$ for real $0 < r$. -/
theorem schattenNorm_ofReal_rpow_eq {r : ℝ} (hr : 0 < r)
    (φ : SchattenSpace G E (ENNReal.ofReal r)) :
    ‖φ‖ ^ r = ∑' σ : UnitaryDual G, (repDim σ : ℝ) *
      ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖φ.toSesq σ (repBasis σ j) (repBasis σ i)‖ ^ r :=
  CompactGroupHarmonic.schattenSeq_ofReal_norm_rpow_eq hr φ

/-- Norm formula in $\mathscr{S}_r(\widehat{G}, E)$ for real $0 < r$. -/
theorem schattenNorm_ofReal_eq {r : ℝ} (hr : 0 < r)
    (φ : SchattenSpace G E (ENNReal.ofReal r)) :
    ‖φ‖ = (∑' σ : UnitaryDual G, (repDim σ : ℝ) *
      ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖φ.toSesq σ (repBasis σ j) (repBasis σ i)‖ ^ r) ^ (1 / r) :=
  CompactGroupHarmonic.schattenSeq_ofReal_norm_eq hr φ

/-- Representation-block $\ell^p$–$\ell^q$ comparison estimate ($0 < p \le q$) on the
$d_\sigma \times d_\sigma$ matrix block of `φ : SesqFormSpace G E`. -/
theorem schattenBlock_norm_rpow_le (φ : SesqFormSpace G E) (σ : UnitaryDual G)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ p) ^ (1 / p) ≤
      (((repDim σ : ℝ) ^ 2)) ^ (1 / p - 1 / q) *
        (∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ q) ^ (1 / q) :=
  CompactGroupHarmonic.schattenBlock_norm_rpow_le (repModel (G := G)) φ σ hp hpq

end SesquilinearAndSchatten

section FourierInversion

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Finite-support vector-valued Fourier inversion sum
$x \mapsto \sum_{\sigma \in S} d_\sigma \sum_{i,j}
\phi(\sigma)(\xi_j^\sigma, \xi_i^\sigma) u_{i,j}^\sigma(x)$ in $C(G, E)$. -/
noncomputable def fourierInversionSum (S : Finset (UnitaryDual G))
    (φ : SesqFormSpace G E) : C(G, E) :=
  CompactGroupHarmonic.vecFourierSynthesis (repModel (G := G)) S φ

/-- Unfolding identity for `fourierInversionSum`. -/
theorem fourierInversionSum_def (S : Finset (UnitaryDual G)) (φ : SesqFormSpace G E) :
    fourierInversionSum S φ =
      CompactGroupHarmonic.vecFourierSynthesis (repModel (G := G)) S φ :=
  (rfl)

/-- Pointwise evaluation formula for `fourierInversionSum`:
`fourierInversionSum S φ x = ∑ σ ∈ S, (repDim σ : ℂ) • ∑ i, ∑ j, matrixCoeffFn σ i j x •
φ σ (repBasis σ j) (repBasis σ i)`. -/
@[simp, grind =]
theorem fourierInversionSum_apply (S : Finset (UnitaryDual G))
    (φ : SesqFormSpace G E) (x : G) :
    fourierInversionSum S φ x =
      ∑ σ ∈ S, (repDim σ : ℂ) •
        ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          matrixCoeffFn σ i j x • φ σ (repBasis σ j) (repBasis σ i) := by
  rw [fourierInversionSum_def, CompactGroupHarmonic.vecFourierSynthesis_apply]
  rfl

/-- Pointwise norm bound for `fourierInversionSum`. -/
theorem norm_fourierInversionSum_apply_le (S : Finset (UnitaryDual G))
    (φ : SesqFormSpace G E) (x : G) :
    ‖fourierInversionSum S φ x‖ ≤
      ∑ σ ∈ S, (repDim σ : ℝ) *
        ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          ‖φ σ (repBasis σ j) (repBasis σ i)‖ :=
  CompactGroupHarmonic.norm_vecFourierSynthesis_apply_le (repModel (G := G)) S φ x

/-- Uniform norm bound in $C(G, E)$ for `fourierInversionSum`. -/
theorem norm_fourierInversionSum_le [CompactSpace G] (S : Finset (UnitaryDual G))
    (φ : SesqFormSpace G E) :
    ‖fourierInversionSum S φ‖ ≤
      ∑ σ ∈ S, (repDim σ : ℝ) *
        ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          ‖φ σ (repBasis σ j) (repBasis σ i)‖ :=
  CompactGroupHarmonic.norm_vecFourierSynthesis_le (repModel (G := G)) S φ

end FourierInversion

section VectorFourierTransform

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Sesquilinear vector-valued Fourier coefficient
$\widehat{f}(\sigma)(\xi, \eta) = \int_G \langle \sigma(x)^* \xi, \eta \rangle_{H_\sigma}
f(x)\,dx$ of `f : G → E` at `σ : UnitaryDual G` against normalized Haar measure
`TauCeti.haarProb G`. -/
@[expose]
noncomputable def fourierTransformFun (f : G → E) (σ : UnitaryDual G)
    (ξ η : repSpace σ) : E :=
  CompactGroupHarmonic.fourierSesqFun (repModel σ) f ξ η

/-- Unfolding identity for `fourierTransformFun`. -/
theorem fourierTransformFun_def (f : G → E) (σ : UnitaryDual G) (ξ η : repSpace σ) :
    fourierTransformFun f σ ξ η =
      ∫ x : G, ⟪((repModel σ).rep x).adjoint ξ, η⟫_ℂ • f x ∂TauCeti.haarProb G :=
  CompactGroupHarmonic.fourierSesqFun_def (repModel σ) f ξ η

/-- Evaluation formula for `fourierTransformFun`. -/
theorem fourierTransformFun_apply (f : G → E) (σ : UnitaryDual G) (ξ η : repSpace σ) :
    fourierTransformFun f σ ξ η =
      ∫ x : G, ⟪((repModel σ).rep x).adjoint ξ, η⟫_ℂ • f x ∂TauCeti.haarProb G :=
  CompactGroupHarmonic.fourierSesqFun_apply (repModel σ) f ξ η

/-- Bridge between `fourierTransformFun` and `CompactGroupHarmonic.fourierSesqFun`. -/
theorem fourierTransformFun_eq_fourierSesqFun (f : G → E) (σ : UnitaryDual G)
    (ξ η : repSpace σ) :
    fourierTransformFun f σ ξ η =
      CompactGroupHarmonic.fourierSesqFun (repModel σ) f ξ η :=
  rfl

/-- Almost-everywhere congruence for `fourierTransformFun`. -/
theorem fourierTransformFun_congr_ae {f₁ f₂ : G → E}
    (h : f₁ =ᵐ[TauCeti.haarProb G] f₂) (σ : UnitaryDual G) (ξ η : repSpace σ) :
    fourierTransformFun f₁ σ ξ η = fourierTransformFun f₂ σ ξ η :=
  CompactGroupHarmonic.fourierSesqFun_congr_ae (repModel σ) h ξ η

/-- The Fourier coefficient of the zero function vanishes. -/
@[simp]
theorem fourierTransformFun_zero (σ : UnitaryDual G) (ξ η : repSpace σ) :
    fourierTransformFun (0 : G → E) σ ξ η = 0 :=
  CompactGroupHarmonic.fourierSesqFun_zero (repModel σ) ξ η

/-- Scalar homogeneity of `fourierTransformFun`. -/
@[simp]
theorem fourierTransformFun_smul (c : ℂ) (f : G → E) (σ : UnitaryDual G)
    (ξ η : repSpace σ) :
    fourierTransformFun (c • f) σ ξ η = c • fourierTransformFun f σ ξ η :=
  CompactGroupHarmonic.fourierSesqFun_smul (repModel σ) c f ξ η

/-- Negation compatibility of `fourierTransformFun`. -/
@[simp]
theorem fourierTransformFun_neg (f : G → E) (σ : UnitaryDual G) (ξ η : repSpace σ) :
    fourierTransformFun (-f) σ ξ η = -fourierTransformFun f σ ξ η :=
  CompactGroupHarmonic.fourierSesqFun_neg (repModel σ) f ξ η

/-- Additivity of `fourierTransformFun` on Bochner-integrable functions. -/
theorem fourierTransformFun_add {f₁ f₂ : G → E}
    (hf₁ : MeasureTheory.Integrable f₁ (TauCeti.haarProb G))
    (hf₂ : MeasureTheory.Integrable f₂ (TauCeti.haarProb G))
    (σ : UnitaryDual G) (ξ η : repSpace σ) :
    fourierTransformFun (f₁ + f₂) σ ξ η =
      fourierTransformFun f₁ σ ξ η + fourierTransformFun f₂ σ ξ η :=
  CompactGroupHarmonic.fourierSesqFun_add (repModel σ) hf₁ hf₂ ξ η

/-- Subtraction compatibility of `fourierTransformFun` on Bochner-integrable functions. -/
theorem fourierTransformFun_sub {f₁ f₂ : G → E}
    (hf₁ : MeasureTheory.Integrable f₁ (TauCeti.haarProb G))
    (hf₂ : MeasureTheory.Integrable f₂ (TauCeti.haarProb G))
    (σ : UnitaryDual G) (ξ η : repSpace σ) :
    fourierTransformFun (f₁ - f₂) σ ξ η =
      fourierTransformFun f₁ σ ξ η - fourierTransformFun f₂ σ ξ η :=
  CompactGroupHarmonic.fourierSesqFun_sub (repModel σ) hf₁ hf₂ ξ η

/-- Uniform $L^1$-norm bound for `fourierTransformFun`:
`‖fourierTransformFun f σ ξ η‖ ≤ ‖ξ‖ * ‖η‖ * ∫ x, ‖f x‖ ∂TauCeti.haarProb G`. -/
theorem norm_fourierTransformFun_le {f : G → E}
    (hf : MeasureTheory.Integrable f (TauCeti.haarProb G))
    (σ : UnitaryDual G) (ξ η : repSpace σ) :
    ‖fourierTransformFun f σ ξ η‖ ≤
      ‖ξ‖ * ‖η‖ * ∫ x : G, ‖f x‖ ∂TauCeti.haarProb G :=
  CompactGroupHarmonic.norm_fourierSesqFun_le (repModel σ) hf ξ η

/-- Bochner $L^1$ Fourier uniqueness: if `f ∈ L¹(G; E)` has vanishing Fourier coefficients for
all `σ, ξ, η`, then `f =ᵐ[TauCeti.haarProb G] 0`. -/
theorem ae_eq_zero_of_fourierTransformFun_eq_zero [CompleteSpace E] {f : G → E}
    (hf : MeasureTheory.Integrable f (TauCeti.haarProb G))
    (hfour : ∀ (σ : UnitaryDual G) (ξ η : repSpace σ),
      fourierTransformFun f σ ξ η = 0) :
    f =ᵐ[TauCeti.haarProb G] 0 :=
  CompactGroupHarmonic.ae_eq_zero_of_fourierSesqFun_eq_zero (unitaryDualSkeleton G) hf hfour

/-- Bundled vector-valued Fourier transform $\widehat{f} \in \mathscr{S}(\widehat{G}, E)$ of a
Bochner-integrable function $f \in L^1(G, E)$. -/
@[expose]
noncomputable def fourierTransform {f : G → E}
    (hf : MeasureTheory.Integrable f (TauCeti.haarProb G)) : SesqFormSpace G E :=
  fun σ ↦ CompactGroupHarmonic.fourierSesq (repModel σ) hf

/-- Unfolding identity for `fourierTransform`. -/
theorem fourierTransform_def {f : G → E}
    (hf : MeasureTheory.Integrable f (TauCeti.haarProb G)) :
    fourierTransform hf = fun σ ↦ CompactGroupHarmonic.fourierSesq (repModel σ) hf :=
  (rfl)

/-- Evaluation formula for `fourierTransform`. -/
@[simp, grind =]
theorem fourierTransform_apply {f : G → E}
    (hf : MeasureTheory.Integrable f (TauCeti.haarProb G))
    (σ : UnitaryDual G) (ξ η : repSpace σ) :
    fourierTransform hf σ ξ η = fourierTransformFun f σ ξ η :=
  CompactGroupHarmonic.fourierSesq_apply (repModel σ) hf ξ η

/-- Additivity of `fourierTransform` on $L^1(G, E)$. -/
theorem fourierTransform_add {f₁ f₂ : G → E}
    (hf₁ : MeasureTheory.Integrable f₁ (TauCeti.haarProb G))
    (hf₂ : MeasureTheory.Integrable f₂ (TauCeti.haarProb G)) :
    fourierTransform (hf₁.add hf₂) = fourierTransform hf₁ + fourierTransform hf₂ := by
  ext σ ξ η
  simp only [Pi.add_apply, LinearMap.add_apply, fourierTransform_apply]
  exact fourierTransformFun_add hf₁ hf₂ σ ξ η

/-- Scalar homogeneity of `fourierTransform` on $L^1(G, E)$. -/
theorem fourierTransform_smul (c : ℂ) {f : G → E}
    (hf : MeasureTheory.Integrable f (TauCeti.haarProb G)) :
    fourierTransform (hf.smul c) = c • fourierTransform hf := by
  ext σ ξ η
  simp only [Pi.smul_apply, LinearMap.smul_apply, fourierTransform_apply]
  exact fourierTransformFun_smul c f σ ξ η

/-- Negation compatibility of `fourierTransform` on $L^1(G, E)$. -/
theorem fourierTransform_neg {f : G → E}
    (hf : MeasureTheory.Integrable f (TauCeti.haarProb G)) :
    fourierTransform hf.neg = -fourierTransform hf := by
  ext σ ξ η
  simp only [Pi.neg_apply, LinearMap.neg_apply, fourierTransform_apply]
  exact fourierTransformFun_neg f σ ξ η

/-- Subtraction compatibility of `fourierTransform` on $L^1(G, E)$. -/
theorem fourierTransform_sub {f₁ f₂ : G → E}
    (hf₁ : MeasureTheory.Integrable f₁ (TauCeti.haarProb G))
    (hf₂ : MeasureTheory.Integrable f₂ (TauCeti.haarProb G)) :
    fourierTransform (hf₁.sub hf₂) = fourierTransform hf₁ - fourierTransform hf₂ := by
  ext σ ξ η
  simp only [Pi.sub_apply, LinearMap.sub_apply, fourierTransform_apply]
  exact fourierTransformFun_sub hf₁ hf₂ σ ξ η

/-- Vector-valued Fourier transform $\widehat{f} \in \mathscr{S}(\widehat{G}, E)$ on
`MeasureTheory.Lp E p (TauCeti.haarProb G)` ($1 \le p \le \infty$). -/
@[expose]
noncomputable def fourierTransformLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : MeasureTheory.Lp E p (TauCeti.haarProb G)) : SesqFormSpace G E :=
  fun σ ↦ CompactGroupHarmonic.lpFourierSesq (repModel σ) f

/-- Unfolding identity for `fourierTransformLp`. -/
theorem fourierTransformLp_def {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : MeasureTheory.Lp E p (TauCeti.haarProb G)) :
    fourierTransformLp f = fun σ ↦ CompactGroupHarmonic.lpFourierSesq (repModel σ) f :=
  (rfl)

/-- Evaluation formula for `fourierTransformLp`. -/
@[simp, grind =]
theorem fourierTransformLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : MeasureTheory.Lp E p (TauCeti.haarProb G))
    (σ : UnitaryDual G) (ξ η : repSpace σ) :
    fourierTransformLp f σ ξ η = fourierTransformFun f σ ξ η :=
  CompactGroupHarmonic.lpFourierSesq_apply (repModel σ) f ξ η

/-- Representation-level evaluation formula for `fourierTransformLp`. -/
theorem fourierTransformLp_apply_rep {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : MeasureTheory.Lp E p (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    fourierTransformLp f σ = CompactGroupHarmonic.lpFourierSesq (repModel σ) f :=
  rfl

/-- The Fourier transform of `0 : Lp E p (haarProb G)` vanishes. -/
@[simp]
theorem fourierTransformLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    fourierTransformLp (0 : MeasureTheory.Lp E p (TauCeti.haarProb G)) = 0 := by
  ext σ ξ η
  rw [fourierTransformLp_apply, Pi.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  exact (fourierTransformFun_congr_ae (MeasureTheory.Lp.coeFn_zero E p (TauCeti.haarProb G))
    σ ξ η).trans (fourierTransformFun_zero σ ξ η)

/-- Additivity of `fourierTransformLp` on $L^p(G, E)$. -/
@[simp]
theorem fourierTransformLp_add {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f₁ f₂ : MeasureTheory.Lp E p (TauCeti.haarProb G)) :
    fourierTransformLp (f₁ + f₂) = fourierTransformLp f₁ + fourierTransformLp f₂ := by
  funext σ
  exact CompactGroupHarmonic.lpFourierSesq_add (repModel σ) f₁ f₂

/-- Scalar homogeneity of `fourierTransformLp` on $L^p(G, E)$. -/
@[simp]
theorem fourierTransformLp_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ)
    (f : MeasureTheory.Lp E p (TauCeti.haarProb G)) :
    fourierTransformLp (c • f) = c • fourierTransformLp f := by
  funext σ
  exact CompactGroupHarmonic.lpFourierSesq_smul (repModel σ) c f

/-- Negation compatibility of `fourierTransformLp` on $L^p(G, E)$. -/
@[simp]
theorem fourierTransformLp_neg {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : MeasureTheory.Lp E p (TauCeti.haarProb G)) :
    fourierTransformLp (-f) = -fourierTransformLp f := by
  funext σ
  exact CompactGroupHarmonic.lpFourierSesq_neg (repModel σ) f

/-- Subtraction compatibility of `fourierTransformLp` on $L^p(G, E)$. -/
@[simp]
theorem fourierTransformLp_sub {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f₁ f₂ : MeasureTheory.Lp E p (TauCeti.haarProb G)) :
    fourierTransformLp (f₁ - f₂) = fourierTransformLp f₁ - fourierTransformLp f₂ := by
  funext σ
  exact CompactGroupHarmonic.lpFourierSesq_sub (repModel σ) f₁ f₂

/-- Fourier uniqueness on $L^p(G, E)$ ($1 \le p \le \infty$): if
`f : MeasureTheory.Lp E p (TauCeti.haarProb G)` satisfies `fourierTransformLp f = 0`, then
`f = 0`. -/
theorem eq_zero_of_fourierTransformLp_eq_zero [CompleteSpace E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {f : MeasureTheory.Lp E p (TauCeti.haarProb G)}
    (hfour : fourierTransformLp f = 0) :
    f = 0 :=
  CompactGroupHarmonic.eq_zero_of_lpFourierSesq_eq_zero (unitaryDualSkeleton G) p fun σ ↦
    congrFun hfour σ

/-- Schur orthogonality for `fourierInversionSum` when $E$ is complete. -/
theorem fourierTransformFun_fourierInversionSum [CompleteSpace E]
    (S : Finset (UnitaryDual G)) (φ : SesqFormSpace G E)
    (σ : UnitaryDual G) [Decidable (σ ∈ S)] (ξ η : repSpace σ) :
    fourierTransformFun (fourierInversionSum S φ) σ ξ η =
      if σ ∈ S then φ σ ξ η else 0 :=
  CompactGroupHarmonic.fourierSesqFun_vecFourierSynthesis (unitaryDualSkeleton G) S φ σ ξ η

/-- Uniform synthesis of a continuous function $g \in C(G, E)$ from a coefficient family
$\varphi \in \mathscr{S}_1(\widehat{G}, E)$ when $E$ is complete. -/
theorem exists_continuousMap_fourierTransformFun_eq [CompleteSpace E]
    (φ : SesqFormSpace G E) (hφ : MemSchattenSpace 1 φ) :
    ∃ g : C(G, E), ∀ (σ : UnitaryDual G) (ξ η : repSpace σ),
      fourierTransformFun g σ ξ η = φ σ ξ η :=
  CompactGroupHarmonic.exists_continuousMap_fourierSesqFun_eq
    (unitaryDualSkeleton G) φ ((memSchattenSpace_one_iff φ).1 hφ)

end VectorFourierTransform

/-! ### Hilbert-space Plancherel isometry and $L^2(G, E)$ Fourier inversion -/

section HilbertPlancherelAndInversion

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Plancherel linear isometric equivalence $L^2(G, E) \simeq \mathscr{S}_2(\widehat{G}, E)$
when $E$ is a complex Hilbert space. -/
@[expose]
noncomputable def fourierPlancherelEquiv :
    MeasureTheory.Lp E 2 (TauCeti.haarProb G) ≃ₗᵢ[ℂ] SchattenSpace G E 2 :=
  CompactGroupHarmonic.lpToSchattenTwoEquiv (unitaryDualSkeleton G)

/-- Projection identity for `fourierPlancherelEquiv`. -/
@[simp]
theorem fourierPlancherelEquiv_toSesq
    (f : MeasureTheory.Lp E 2 (TauCeti.haarProb G)) :
    (fourierPlancherelEquiv f).toSesq = fourierTransformLp f :=
  rfl

/-- Plancherel norm identity
$\|f\|_{L^2(G, E)}^2 = \sum_{\sigma \in \widehat{G}} d_\sigma \sum_{i,j}
\|\widehat{f}(\sigma)(\xi_j^\sigma, \xi_i^\sigma)\|_E^2$ when $E$ is a complex Hilbert space. -/
theorem norm_sq_fourierTransformLp
    (f : MeasureTheory.Lp E 2 (TauCeti.haarProb G)) :
    ‖f‖ ^ 2 = ∑' σ : UnitaryDual G, (repDim σ : ℝ) *
      ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖fourierTransformLp f σ (repBasis σ j) (repBasis σ i)‖ ^ 2 :=
  (CompactGroupHarmonic.tsum_norm_sq_lpFourierSesq (unitaryDualSkeleton G) f).symm

omit [CompleteSpace E] in
private lemma memLp_fourierInversionSum_two (S : Finset (UnitaryDual G))
    (φ : SesqFormSpace G E) :
    MeasureTheory.MemLp (fourierInversionSum S φ) 2 (TauCeti.haarProb G) :=
  MeasureTheory.MemLp.of_bound
    (TauCeti.integrable_continuousMap G (fourierInversionSum S φ)).aestronglyMeasurable
    ‖fourierInversionSum S φ‖
    (Eventually.of_forall (fourierInversionSum S φ).norm_coe_le_norm)

/-- The $\sigma$-isotypic component of $f \in L^2(G, E)$ in $L^2(G, E)$:
$x \mapsto d_\sigma \sum_{i,j} \widehat{f}(\sigma)(\xi_j^\sigma, \xi_i^\sigma)
u_{i,j}^\sigma(x)$. -/
noncomputable def fourierSingleModeLp
    (f : MeasureTheory.Lp E 2 (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    MeasureTheory.Lp E 2 (TauCeti.haarProb G) :=
  (memLp_fourierInversionSum_two {σ} (fourierTransformLp f)).toLp
    (fourierInversionSum {σ} (fourierTransformLp f))

omit [CompleteSpace E] in
/-- Almost-everywhere formula for `fourierSingleModeLp f σ`. -/
theorem fourierSingleModeLp_ae_eq
    (f : MeasureTheory.Lp E 2 (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    (fourierSingleModeLp f σ : G → E) =ᵐ[TauCeti.haarProb G]
      fun x ↦ (repDim σ : ℂ) •
        ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          matrixCoeffFn σ i j x • fourierTransformLp f σ (repBasis σ j) (repBasis σ i) := by
  dsimp only [fourierSingleModeLp]
  filter_upwards [(memLp_fourierInversionSum_two {σ} (fourierTransformLp f)).coeFn_toLp]
    with x hx
  simpa only [fourierInversionSum_apply, Finset.sum_singleton] using hx

private lemma fourierTransformLp_fourierSingleModeLp
    (f : MeasureTheory.Lp E 2 (TauCeti.haarProb G)) (σ τ : UnitaryDual G)
    [Decidable (τ = σ)] :
    fourierTransformLp (fourierSingleModeLp f σ) τ =
      if τ = σ then fourierTransformLp f τ else 0 := by
  classical
  ext ξ η
  dsimp only [fourierSingleModeLp]
  rw [fourierTransformLp_apply,
    fourierTransformFun_congr_ae
      (memLp_fourierInversionSum_two {σ} (fourierTransformLp f)).coeFn_toLp,
    fourierTransformFun_fourierInversionSum {σ} (fourierTransformLp f) τ ξ η]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Finset.mem_singleton.1 h1) h2
  · exact absurd (Finset.mem_singleton.2 h2) h1
  · rfl

private lemma inner_fourierSingleModeLp_eq_zero
    (f : MeasureTheory.Lp E 2 (TauCeti.haarProb G)) {σ τ : UnitaryDual G} (hστ : σ ≠ τ) :
    ⟪fourierSingleModeLp f σ, fourierSingleModeLp f τ⟫_ℂ = 0 := by
  classical
  have hparseval := CompactGroupHarmonic.tsum_inner_lpFourierSesq (unitaryDualSkeleton G)
    (fourierSingleModeLp f σ) (fourierSingleModeLp f τ)
  rw [← hparseval]
  have hzero : ∀ ρ : UnitaryDual G, ((repModel ρ).dim : ℂ) *
      ∑ i : Fin (repModel ρ).dim, ∑ j : Fin (repModel ρ).dim,
        ⟪lpFourierSesq (repModel ρ) (fourierSingleModeLp f σ)
            ((repModel ρ).basis j) ((repModel ρ).basis i),
          lpFourierSesq (repModel ρ) (fourierSingleModeLp f τ)
            ((repModel ρ).basis j) ((repModel ρ).basis i)⟫_ℂ = 0 := fun ρ ↦ by
    refine mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
    by_cases hρσ : ρ = σ
    · subst hρσ
      have hτ : lpFourierSesq (repModel ρ) (fourierSingleModeLp f τ) = 0 := by
        change fourierTransformLp (fourierSingleModeLp f τ) ρ = 0
        rw [fourierTransformLp_fourierSingleModeLp f τ ρ, ite_eq_right hστ]
      rw [hτ, LinearMap.zero_apply, LinearMap.zero_apply, inner_zero_right]
    · have hσ : lpFourierSesq (repModel ρ) (fourierSingleModeLp f σ) = 0 := by
        change fourierTransformLp (fourierSingleModeLp f σ) ρ = 0
        rw [fourierTransformLp_fourierSingleModeLp f σ ρ, ite_eq_right hρσ]
      rw [hσ, LinearMap.zero_apply, LinearMap.zero_apply, inner_zero_left]
  simp_rw [hzero, tsum_zero]

private lemma norm_sq_fourierSingleModeLp
    (f : MeasureTheory.Lp E 2 (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    ‖fourierSingleModeLp f σ‖ ^ 2 =
      (repDim σ : ℝ) *
        ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          ‖fourierTransformLp f σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
  classical
  rw [norm_sq_fourierTransformLp (fourierSingleModeLp f σ), tsum_eq_single σ]
  · simp [fourierTransformLp_fourierSingleModeLp]
  · intro τ hτσ
    rw [fourierTransformLp_fourierSingleModeLp f σ τ, ite_eq_right hτσ]
    simp

private lemma norm_sq_sum_fourierSingleModeLp
    (f : MeasureTheory.Lp E 2 (TauCeti.haarProb G)) (S : Finset (UnitaryDual G)) :
    ‖∑ σ ∈ S, fourierSingleModeLp f σ‖ ^ 2 = ∑ σ ∈ S, ‖fourierSingleModeLp f σ‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, sum_inner]
  simp_rw [inner_sum]
  have hdiag : ∀ σ ∈ S,
      ∑ τ ∈ S, ⟪fourierSingleModeLp f σ, fourierSingleModeLp f τ⟫_ℂ =
        ⟪fourierSingleModeLp f σ, fourierSingleModeLp f σ⟫_ℂ := fun σ hσ ↦
    Finset.sum_eq_single σ (fun τ _ hτσ ↦ inner_fourierSingleModeLp_eq_zero f hτσ.symm)
      fun hnot ↦ absurd hσ hnot
  rw [Finset.sum_congr rfl hdiag, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact (@norm_sq_eq_re_inner ℂ _ _ _ _ (fourierSingleModeLp f σ)).symm

/-- Unconditional $L^2(G, E)$ Fourier inversion series: when $E$ is a complex Hilbert space,
every $f \in L^2(G, E)$ is the unconditional $L^2$-sum of its isotypic Fourier components
`fourierSingleModeLp f σ`. -/
theorem hasSum_fourierSingleModeLp
    (f : MeasureTheory.Lp E 2 (TauCeti.haarProb G)) :
    HasSum (fourierSingleModeLp f) f := by
  classical
  have hsq_sum : Summable fun σ : UnitaryDual G ↦ ‖fourierSingleModeLp f σ‖ ^ 2 := by
    have hmem := (memSchattenSpace_two_iff (fourierTransformLp f)).1
      ((memSchattenSpace_iff_memSchattenSeq 2 (fourierTransformLp f)).2
        (CompactGroupHarmonic.memSchattenSeq_lpFourierSesq (unitaryDualSkeleton G) f))
    exact hmem.congr fun σ ↦ (norm_sq_fourierSingleModeLp f σ).symm
  have hsum : Summable (fourierSingleModeLp f) := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hsq_sum (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨s, fun t ht ↦ ?_⟩
    have hlt : ‖∑ σ ∈ t, fourierSingleModeLp f σ‖ ^ 2 < ε ^ 2 := by
      rw [norm_sq_sum_fourierSingleModeLp f t]
      exact (le_abs_self _).trans_lt (hs t ht)
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt
  let g : MeasureTheory.Lp E 2 (TauCeti.haarProb G) := ∑' σ : UnitaryDual G, fourierSingleModeLp f σ
  have hg_hasSum : HasSum (fourierSingleModeLp f) g := hsum.hasSum
  have hg_eq : g = f := by
    refine sub_eq_zero.mp (eq_zero_of_fourierTransformLp_eq_zero 2 ?_)
    ext σ ξ η
    rw [fourierTransformLp_sub, Pi.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply,
      Pi.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, sub_eq_zero]
    let L : MeasureTheory.Lp E 2 (TauCeti.haarProb G) →L[ℂ] E :=
      LinearMap.mkContinuous
        { toFun := fun h ↦ fourierTransformLp h σ ξ η
          map_add' := fun h₁ h₂ ↦ by simp
          map_smul' := fun c h ↦ by simp }
        (‖ξ‖ * ‖η‖) fun h ↦ by
          change ‖fourierTransformLp h σ ξ η‖ ≤ ‖ξ‖ * ‖η‖ * ‖h‖
          rw [fourierTransformLp_apply]
          have hmem : MeasureTheory.MemLp (h : G → E) 2 (TauCeti.haarProb G) :=
            MeasureTheory.Lp.memLp h
          refine (norm_fourierTransformFun_le (hmem.integrable one_le_two) σ ξ η).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg ξ) (norm_nonneg η))
          have h12 : MeasureTheory.eLpNorm (h : G → E) 1 (TauCeti.haarProb G) ≤
              MeasureTheory.eLpNorm (h : G → E) 2 (TauCeti.haarProb G) :=
            MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le (μ := TauCeti.haarProb G)
              (f := (h : G → E)) one_le_two
          have hint : ∫ x : G, ‖(h : G → E) x‖ ∂TauCeti.haarProb G =
              (MeasureTheory.eLpNorm (h : G → E) 1 (TauCeti.haarProb G)).toReal := by
            rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm,
              MeasureTheory.integral_norm_eq_lintegral_eNorm hmem.aestronglyMeasurable]
            exact hmem.aestronglyMeasurable
          rw [hint, MeasureTheory.Lp.norm_def]
          exact ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne h12
    have hL : HasSum (fun τ : UnitaryDual G ↦ fourierTransformLp (fourierSingleModeLp f τ) σ ξ η)
        (fourierTransformLp g σ ξ η) := L.hasSum hg_hasSum
    have hterm : (fun τ : UnitaryDual G ↦ fourierTransformLp (fourierSingleModeLp f τ) σ ξ η) =
        fun τ : UnitaryDual G ↦ if τ = σ then fourierTransformLp f σ ξ η else 0 := by
      ext τ
      rw [fourierTransformLp_fourierSingleModeLp f τ σ]
      by_cases hστ : σ = τ
      · subst hστ; simp
      · have hτσ : τ ≠ σ := Ne.symm hστ
        simp [hστ, hτσ]
    rw [hterm] at hL
    exact hL.unique (hasSum_ite_eq σ (fourierTransformLp f σ ξ η))
  rwa [hg_eq] at hg_hasSum

/-- $L^2(G, E)$ Fourier inversion identity `∑' σ, fourierSingleModeLp f σ = f` when $E$ is a
complex Hilbert space. -/
theorem tsum_fourierSingleModeLp
    (f : MeasureTheory.Lp E 2 (TauCeti.haarProb G)) :
    (∑' σ : UnitaryDual G, fourierSingleModeLp f σ) = f :=
  (hasSum_fourierSingleModeLp f).tsum_eq

end HilbertPlancherelAndInversion

/-! ### Finite-dimensional $\ell^p$–$\ell^q$ comparison inequalities -/

section FiniteLpComparison

/-- Finite-dimensional $\ell^p$ norm $\|x\|_p$ on $\mathbb{C}^n$ for $p \in [1, \infty]$,
defined via `PiLp p (fun _ : Fin n ↦ ℂ)`. -/
noncomputable def finLpNorm (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  ‖WithLp.toLp p x‖

/-- Unfolding identity for `finLpNorm`. -/
theorem finLpNorm_def (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℂ) :
    finLpNorm p x = ‖WithLp.toLp p x‖ :=
  (rfl)

/-- Nonnegativity of `finLpNorm`. -/
theorem finLpNorm_nonneg (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℂ) :
    0 ≤ finLpNorm p x := by
  rcases p.trichotomy with rfl | rfl | hp
  · rw [finLpNorm_def, PiLp.norm_eq_card]
    exact Nat.cast_nonneg _
  · rw [finLpNorm_def, PiLp.norm_eq_ciSup]
    exact Real.iSup_nonneg fun i ↦ norm_nonneg (x i)
  · rw [finLpNorm_def, PiLp.norm_eq_sum hp]
    positivity

/-- Explicit sum formula for `finLpNorm p x` when $1 \le p < \infty$. -/
@[simp]
theorem finLpNorm_of_lt_top {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p < ⊤)
    {n : ℕ} (x : Fin n → ℂ) :
    finLpNorm p x = (∑ i : Fin n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) :=
  PiLp.norm_eq_sum (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hptop.ne)
    (WithLp.toLp p x)

/-- Boundedness above of `{‖x i‖ | i : Fin n}`, backing the supremum in `finLpNorm_top`. -/
theorem bddAbove_range_norm_fin {n : ℕ} (x : Fin n → ℂ) :
    BddAbove (Set.range fun i : Fin n ↦ ‖x i‖) :=
  Set.Finite.bddAbove (Set.finite_range _)

/-- Explicit supremum formula for `finLpNorm ⊤ x`. -/
@[simp]
theorem finLpNorm_top {n : ℕ} (x : Fin n → ℂ) :
    finLpNorm ⊤ x = ⨆ i : Fin n, ‖x i‖ :=
  PiLp.norm_eq_ciSup (WithLp.toLp ⊤ x)

private lemma norm_apply_le_finLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p)
    {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    ‖x i‖ ≤ finLpNorm p x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact PiLp.norm_apply_le (WithLp.toLp p x) i

/-- Monotonicity of finite-dimensional $\ell^p$ norms: for $1 \le p \le q \le \infty$ and
$x \in \mathbb{C}^n$, $\|x\|_q \le \|x\|_p$. -/
theorem finLpNorm_le_of_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {n : ℕ} (x : Fin n → ℂ) :
    finLpNorm q x ≤ finLpNorm p x := by
  rcases eq_or_lt_of_le (le_top : q ≤ ⊤) with rfl | hqtop
  · rw [finLpNorm_top]
    exact Real.iSup_le (fun i ↦ norm_apply_le_finLpNorm hp x i) (finLpNorm_nonneg p x)
  · have hptop : p < ⊤ := hpq.trans_lt hqtop
    have hq : 1 ≤ q := hp.trans hpq
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hptop.ne
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqtop.ne
    have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqtop.ne hpq
    rw [finLpNorm_of_lt_top hq hqtop]
    rcases eq_or_lt_of_le (finLpNorm_nonneg p x) with hzero | hpos
    · have hxi : ∀ i : Fin n, ‖x i‖ = 0 := fun i ↦
        le_antisymm ((norm_apply_le_finLpNorm hp x i).trans hzero.symm.le) (norm_nonneg _)
      simp only [hxi, Real.zero_rpow hq_pos.ne', Finset.sum_const_zero,
        Real.zero_rpow (one_div_ne_zero hq_pos.ne')]
      exact hzero.le
    · have hdiv_le : ∀ i : Fin n, (‖x i‖ / finLpNorm p x) ^ q.toReal ≤
          (‖x i‖ / finLpNorm p x) ^ p.toReal := fun i ↦
        Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (norm_nonneg _) hpos.le)
          ((div_le_one hpos).mpr (norm_apply_le_finLpNorm hp x i)) hp_pos.le hpq_real
      have hsum_div : ∑ i : Fin n, (‖x i‖ / finLpNorm p x) ^ q.toReal ≤ 1 := by
        refine (Finset.sum_le_sum fun i _ ↦ hdiv_le i).trans_eq ?_
        simp_rw [Real.div_rpow (norm_nonneg _) hpos.le, ← Finset.sum_div]
        have hp_eq : ∑ i : Fin n, ‖x i‖ ^ p.toReal = (finLpNorm p x) ^ p.toReal := by
          rw [finLpNorm_of_lt_top hp hptop, ← Real.rpow_mul
            (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        rw [hp_eq, div_self (Real.rpow_pos_of_pos hpos _).ne']
      have hsum_q : ∑ i : Fin n, ‖x i‖ ^ q.toReal ≤ (finLpNorm p x) ^ q.toReal := by
        simp_rw [Real.div_rpow (norm_nonneg _) hpos.le, ← Finset.sum_div] at hsum_div
        exact (div_le_one (Real.rpow_pos_of_pos hpos q.toReal)).mp hsum_div
      calc (∑ i : Fin n, ‖x i‖ ^ q.toReal) ^ (1 / q.toReal)
          ≤ ((finLpNorm p x) ^ q.toReal) ^ (1 / q.toReal) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hsum_q (one_div_nonneg.mpr hq_pos.le)
        _ = finLpNorm p x := by
            rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-- Reverse Hölder comparison for finite-dimensional $\ell^p$ norms: for
$1 \le p \le q \le \infty$ and $x \in \mathbb{C}^n$,
$\|x\|_p \le n^{p^{-1} - q^{-1}} \|x\|_q$. -/
theorem finLpNorm_le_card_rpow_mul {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {n : ℕ} (x : Fin n → ℂ) :
    finLpNorm p x ≤ (n : ℝ) ^ ((p⁻¹).toReal - (q⁻¹).toReal) * finLpNorm q x := by
  rcases eq_or_lt_of_le (le_top : q ≤ ⊤) with rfl | hqtop
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero]
    rcases eq_or_lt_of_le (le_top : p ≤ ⊤) with rfl | hptop
    · simp
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hptop.ne
      rw [finLpNorm_of_lt_top hp hptop, ENNReal.toReal_inv, ← one_div]
      have hle_i : ∀ i : Fin n, ‖x i‖ ^ p.toReal ≤ (finLpNorm ⊤ x) ^ p.toReal := fun i ↦
        Real.rpow_le_rpow (norm_nonneg _) (norm_apply_le_finLpNorm le_top x i) hp_pos.le
      have hsum : ∑ i : Fin n, ‖x i‖ ^ p.toReal ≤ (n : ℝ) * (finLpNorm ⊤ x) ^ p.toReal := by
        refine (Finset.sum_le_sum fun i _ ↦ hle_i i).trans_eq ?_
        simp [Finset.sum_const, nsmul_eq_mul]
      calc (∑ i : Fin n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal)
          ≤ ((n : ℝ) * (finLpNorm ⊤ x) ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hsum (one_div_nonneg.mpr hp_pos.le)
        _ = (n : ℝ) ^ (1 / p.toReal) * ((finLpNorm ⊤ x) ^ p.toReal) ^ (1 / p.toReal) :=
            Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg (finLpNorm_nonneg ⊤ x) _)
        _ = (n : ℝ) ^ (1 / p.toReal) * finLpNorm ⊤ x := by
            rw [← Real.rpow_mul (finLpNorm_nonneg ⊤ x), mul_one_div_cancel hp_pos.ne',
              Real.rpow_one]
  · have hptop : p < ⊤ := hpq.trans_lt hqtop
    have hq : 1 ≤ q := hp.trans hpq
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hptop.ne
    have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqtop.ne hpq
    rw [finLpNorm_of_lt_top hp hptop, finLpNorm_of_lt_top hq hqtop,
      ENNReal.toReal_inv, ENNReal.toReal_inv, ← one_div, ← one_div]
    simpa [Finset.card_fin] using
      CompactGroupHarmonic.sum_rpow_le_rpow_sum_rpow (Finset.univ : Finset (Fin n))
        (fun i _ ↦ norm_nonneg (x i)) hp_pos hpq_real

end FiniteLpComparison

end Papers.arxiv_2406_10191
