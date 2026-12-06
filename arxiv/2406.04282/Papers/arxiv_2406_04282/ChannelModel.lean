module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Böck, Michael Baur, Nurettin
   Turan, Dominik Semmler, Wolfgang Utschick, "A Statistical Characterization of Wireless
   Channels Conditioned on Side Information", arXiv:2406.04282 (v1),
   https://arxiv.org/abs/2406.04282v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2406_04282.ToeplitzSteering

/-!
# Four-Domain Kronecker Toeplitz Covariance Cone and Multi-Path MIMO-OFDM Channel Tensor

This module formalizes the four-domain Kronecker Toeplitz covariance cone
$\bar{\mathcal{C}}_{\mathcal{T}} = \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SC}})} \otimes
\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SN}})} \otimes
\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{R}})} \otimes
\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{T}})}$ and the $L$-path wideband time-varying MIMO-OFDM
channel model from Section II-A (, equation )
and Theorem 1 of Benedikt Böck, Michael Baur, Nurettin Turan, Dominik
Semmler, and Wolfgang Utschick, *A Statistical Characterization of Wireless Channels Conditioned on
Side Information* (`arXiv:2406.04282v1`):

- Four-domain Kronecker products (`ChannelIndex`, `fourDomainVec`, `fourDomainKronecker`) across
  subcarriers ($M_{\mathrm{SC}}$), OFDM symbols ($M_{\mathrm{SN}}$), receive antennas
  ($M_{\mathrm{R}}$), and transmit antennas ($M_{\mathrm{T}}$), the four-level Toeplitz covariance
  set $\bar{\mathcal{C}}_{\mathcal{T}}$ (`IsFourDomainToeplitz`, `IsFourDomainToeplitzCov`,
  `fourDomainToeplitzCovSet`), its exact characterization as the linear span of four-fold Kronecker
  products of one-dimensional Toeplitz matrices
  (`isFourDomainToeplitz_iff_mem_span_fourDomainKronecker`), and single-domain Toeplitz covariance
  slice projections (`isToeplitzCovMatrix_freqSlice`, `isToeplitzCovMatrix_timeSlice`,
  `isToeplitzCovMatrix_rxSlice`, `isToeplitzCovMatrix_txSlice`).
- The $L$-path wideband time-varying MIMO channel tensor/vector $\bm{H}$ (`PathParams`,
  `ChannelParams`, `pathSteeringVec`, `channelVec`, equation ), its
  double-sum outer-product expansion $\bm{H}\bm{H}^{\mathrm{H}}$ (`vecOuter_channelVec_self`), and
  its diagonal-path covariance matrix (`diagonalChannelCov`,
  `mem_fourDomainToeplitzCovSet_diagonalChannelCov`).

## Main declarations

- `Papers.arxiv_2406_04282.ChannelIndex`, `Papers.arxiv_2406_04282.fourDomainVec`,
  `Papers.arxiv_2406_04282.fourDomainKronecker`,
  `Papers.arxiv_2406_04282.IsFourDomainToeplitz`,
  `Papers.arxiv_2406_04282.isFourDomainToeplitz_iff_mem_span_fourDomainKronecker`,
  `Papers.arxiv_2406_04282.IsFourDomainToeplitzCov`,
  `Papers.arxiv_2406_04282.fourDomainToeplitzCovSet`
- `Papers.arxiv_2406_04282.PathParams`, `Papers.arxiv_2406_04282.ChannelParams`,
  `Papers.arxiv_2406_04282.pathSteeringVec`, `Papers.arxiv_2406_04282.pathCrossMatrix`,
  `Papers.arxiv_2406_04282.pathCovMatrix`, `Papers.arxiv_2406_04282.channelVec`,
  `Papers.arxiv_2406_04282.vecOuter_channelVec_self`,
  `Papers.arxiv_2406_04282.diagonalChannelCov`,
  `Papers.arxiv_2406_04282.mem_fourDomainToeplitzCovSet_diagonalChannelCov`

## Source correspondence

-  (`letter_arxiv.tex:146-187`):
  -  (`letter_arxiv.tex:150-153`): `PathParams`, `ChannelParams`,
    `pathSteeringVec`, `channelVec`, `vecOuter_channelVec_self`.
  -  (`letter_arxiv.tex:214`) &
    (`letter_arxiv.tex:290-292`): `IsFourDomainToeplitz`,
    `isFourDomainToeplitz_iff_mem_span_fourDomainKronecker`, `IsFourDomainToeplitzCov`,
    `fourDomainToeplitzCovSet`, `diagonalChannelCov`,
    `mem_fourDomainToeplitzCovSet_diagonalChannelCov`.

## Formalization Notes

None in Section II-A; see `README.md#formalization-notes` for the conditional inter-path
phase independence note regarding  in Theorem 1.
-/

@[expose] public section

namespace Papers.arxiv_2406_04282

open Complex ComplexConjugate Finset Matrix
open scoped ComplexOrder Kronecker Matrix

/-! ### 1. Four-Domain Kronecker Products and the Multilevel Toeplitz Covariance Cone -/

section FourDomainToeplitz

/-- Joint index type of the four-domain wideband time-varying MIMO-OFDM channel across subcarriers
(`Fin M_SC`), symbols (`Fin M_SN`), receive antennas (`Fin M_R`), and transmit antennas
(`Fin M_T`). -/
abbrev ChannelIndex (M_SC M_SN M_R M_T : ℕ) : Type :=
  Fin M_SC × Fin M_SN × Fin M_R × Fin M_T

/-- Four-fold Kronecker/tensor product vector
$\bm{a}_f \otimes \bm{a}_t \otimes \bm{a}_{\mathrm{R}} \otimes \bm{a}_{\mathrm{T}}$ across the
frequency, temporal, receive-spatial, and transmit-spatial domains. -/
def fourDomainVec {M_SC M_SN M_R M_T : ℕ}
    (a_f : Fin M_SC → ℂ) (a_t : Fin M_SN → ℂ) (a_R : Fin M_R → ℂ) (a_T : Fin M_T → ℂ) :
    ChannelIndex M_SC M_SN M_R M_T → ℂ :=
  fun ⟨i_f, i_t, i_R, i_T⟩ ↦ a_f i_f * a_t i_t * a_R i_R * a_T i_T

/-- Definitional expansion of `fourDomainVec`. -/
theorem fourDomainVec_def {M_SC M_SN M_R M_T : ℕ}
    (a_f : Fin M_SC → ℂ) (a_t : Fin M_SN → ℂ) (a_R : Fin M_R → ℂ) (a_T : Fin M_T → ℂ) :
    fourDomainVec a_f a_t a_R a_T =
      fun ⟨i_f, i_t, i_R, i_T⟩ ↦ a_f i_f * a_t i_t * a_R i_R * a_T i_T := rfl

/-- Evaluation of `fourDomainVec` at a 4-tuple index `(i_f, i_t, i_R, i_T)`. -/
@[simp, grind =]
theorem fourDomainVec_apply {M_SC M_SN M_R M_T : ℕ}
    (a_f : Fin M_SC → ℂ) (a_t : Fin M_SN → ℂ) (a_R : Fin M_R → ℂ) (a_T : Fin M_T → ℂ)
    (i_f : Fin M_SC) (i_t : Fin M_SN) (i_R : Fin M_R) (i_T : Fin M_T) :
    fourDomainVec a_f a_t a_R a_T (i_f, i_t, i_R, i_T) =
      a_f i_f * a_t i_t * a_R i_R * a_T i_T := rfl

/-- Four-fold Kronecker product
$C_f \otimes_{\mathrm{k}} (C_t \otimes_{\mathrm{k}}
(C_{\mathrm{R}} \otimes_{\mathrm{k}} C_{\mathrm{T}}))$
of domain matrices across frequency, time, receive antennas, and transmit antennas. -/
def fourDomainKronecker {M_SC M_SN M_R M_T : ℕ}
    (C_f : Matrix (Fin M_SC) (Fin M_SC) ℂ)
    (C_t : Matrix (Fin M_SN) (Fin M_SN) ℂ)
    (C_R : Matrix (Fin M_R) (Fin M_R) ℂ)
    (C_T : Matrix (Fin M_T) (Fin M_T) ℂ) :
    Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ :=
  C_f ⊗ₖ (C_t ⊗ₖ (C_R ⊗ₖ C_T))

/-- Definitional expansion of `fourDomainKronecker`. -/
theorem fourDomainKronecker_def {M_SC M_SN M_R M_T : ℕ}
    (C_f : Matrix (Fin M_SC) (Fin M_SC) ℂ)
    (C_t : Matrix (Fin M_SN) (Fin M_SN) ℂ)
    (C_R : Matrix (Fin M_R) (Fin M_R) ℂ)
    (C_T : Matrix (Fin M_T) (Fin M_T) ℂ) :
    fourDomainKronecker C_f C_t C_R C_T = C_f ⊗ₖ (C_t ⊗ₖ (C_R ⊗ₖ C_T)) := rfl

/-- Entrywise evaluation of `fourDomainKronecker`. -/
@[simp, grind =]
theorem fourDomainKronecker_apply {M_SC M_SN M_R M_T : ℕ}
    (C_f : Matrix (Fin M_SC) (Fin M_SC) ℂ)
    (C_t : Matrix (Fin M_SN) (Fin M_SN) ℂ)
    (C_R : Matrix (Fin M_R) (Fin M_R) ℂ)
    (C_T : Matrix (Fin M_T) (Fin M_T) ℂ)
    (i j : ChannelIndex M_SC M_SN M_R M_T) :
    fourDomainKronecker C_f C_t C_R C_T i j =
      C_f i.1 j.1 * C_t i.2.1 j.2.1 * C_R i.2.2.1 j.2.2.1 * C_T i.2.2.2 j.2.2.2 := by
  simp only [fourDomainKronecker, Matrix.kroneckerMap_apply]
  ring

/-- The outer product of two four-domain tensor vectors factors as the four-fold Kronecker product
of the domainwise outer products, matching the expansion in equation
(`letter_arxiv.tex:275`). -/
theorem vecOuter_fourDomainVec {M_SC M_SN M_R M_T : ℕ}
    (a_f b_f : Fin M_SC → ℂ) (a_t b_t : Fin M_SN → ℂ)
    (a_R b_R : Fin M_R → ℂ) (a_T b_T : Fin M_T → ℂ) :
    vecOuter (fourDomainVec a_f a_t a_R a_T) (fourDomainVec b_f b_t b_R b_T) =
      fourDomainKronecker (vecOuter a_f b_f) (vecOuter a_t b_t)
        (vecOuter a_R b_R) (vecOuter a_T b_T) := by
  ext ⟨i_f, i_t, i_R, i_T⟩ ⟨j_f, j_t, j_R, j_T⟩
  simp only [vecOuter_apply, fourDomainVec_apply, fourDomainKronecker_apply, star_mul]
  ring

/-- The four-lag difference vector $(i_f - j_f, i_t - j_t, i_{\mathrm{R}} - j_{\mathrm{R}},
i_{\mathrm{T}} - j_{\mathrm{T}}) \in \mathbb{Z}^4$ between two four-domain channel indices. -/
def channelLag {M_SC M_SN M_R M_T : ℕ}
    (i j : ChannelIndex M_SC M_SN M_R M_T) : ℤ × ℤ × ℤ × ℤ :=
  ((i.1 : ℤ) - (j.1 : ℤ), (i.2.1 : ℤ) - (j.2.1 : ℤ),
    (i.2.2.1 : ℤ) - (j.2.2.1 : ℤ), (i.2.2.2 : ℤ) - (j.2.2.2 : ℤ))

/-- Definitional expansion of `channelLag`. -/
theorem channelLag_def {M_SC M_SN M_R M_T : ℕ}
    (i j : ChannelIndex M_SC M_SN M_R M_T) :
    channelLag i j =
      ((i.1 : ℤ) - (j.1 : ℤ), (i.2.1 : ℤ) - (j.2.1 : ℤ),
        (i.2.2.1 : ℤ) - (j.2.2.1 : ℤ), (i.2.2.2 : ℤ) - (j.2.2.2 : ℤ)) := rfl

/-- Evaluation of `channelLag` on explicit 4-tuples. -/
@[simp, grind =]
theorem channelLag_mk {M_SC M_SN M_R M_T : ℕ}
    (i_f j_f : Fin M_SC) (i_t j_t : Fin M_SN) (i_R j_R : Fin M_R) (i_T j_T : Fin M_T) :
    channelLag (i_f, i_t, i_R, i_T) (j_f, j_t, j_R, j_T) =
      ((i_f : ℤ) - (j_f : ℤ), (i_t : ℤ) - (j_t : ℤ),
        (i_R : ℤ) - (j_R : ℤ), (i_T : ℤ) - (j_T : ℤ)) := rfl

/-- The lag of any four-domain index with itself is $(0, 0, 0, 0)$. -/
@[simp]
theorem channelLag_self {M_SC M_SN M_R M_T : ℕ}
    (i : ChannelIndex M_SC M_SN M_R M_T) :
    channelLag i i = (0, 0, 0, 0) := by
  simp [channelLag]

/-- A matrix on `ChannelIndex M_SC M_SN M_R M_T` is four-domain (multilevel) Toeplitz if its
$(i, j)$-entry depends only on the four-domain lag `channelLag i j`. -/
def IsFourDomainToeplitz {M_SC M_SN M_R M_T : ℕ}
    (C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ) : Prop :=
  ∃ Φ : ℤ × ℤ × ℤ × ℤ → ℂ, ∀ i j : ChannelIndex M_SC M_SN M_R M_T, C i j = Φ (channelLag i j)

/-- Definitional expansion of `IsFourDomainToeplitz`. -/
theorem isFourDomainToeplitz_def {M_SC M_SN M_R M_T : ℕ}
    (C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ) :
    IsFourDomainToeplitz C =
      (∃ Φ : ℤ × ℤ × ℤ × ℤ → ℂ,
        ∀ i j : ChannelIndex M_SC M_SN M_R M_T, C i j = Φ (channelLag i j)) := rfl

/-- Unfolding characterization of `IsFourDomainToeplitz`. -/
@[grind =]
theorem isFourDomainToeplitz_iff {M_SC M_SN M_R M_T : ℕ}
    {C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ} :
    IsFourDomainToeplitz C ↔
      ∃ Φ : ℤ × ℤ × ℤ × ℤ → ℂ,
        ∀ i j : ChannelIndex M_SC M_SN M_R M_T, C i j = Φ (channelLag i j) := .rfl

/-- Lag-invariance characterization of `IsFourDomainToeplitz`. -/
theorem isFourDomainToeplitz_iff_forall_channelLag_eq {M_SC M_SN M_R M_T : ℕ}
    {C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ} :
    IsFourDomainToeplitz C ↔
      ∀ i j i' j' : ChannelIndex M_SC M_SN M_R M_T,
        channelLag i j = channelLag i' j' → C i j = C i' j' := by
  classical
  constructor
  · rintro ⟨Φ, hΦ⟩ i j i' j' hlag
    rw [hΦ i j, hΦ i' j', hlag]
  · intro h
    let Φ : ℤ × ℤ × ℤ × ℤ → ℂ := fun k ↦
      if hk : ∃ p : ChannelIndex M_SC M_SN M_R M_T × ChannelIndex M_SC M_SN M_R M_T,
          channelLag p.1 p.2 = k then
        C (Classical.choose hk).1 (Classical.choose hk).2
      else 0
    refine ⟨Φ, fun i j ↦ ?_⟩
    have hex : ∃ p : ChannelIndex M_SC M_SN M_R M_T × ChannelIndex M_SC M_SN M_R M_T,
        channelLag p.1 p.2 = channelLag i j := ⟨(i, j), rfl⟩
    simp only [Φ, dite_eq_left_of_eq_true (eq_true hex)]
    exact h i j (Classical.choose hex).1 (Classical.choose hex).2 (Classical.choose_spec hex).symm

/-- Every four-domain Toeplitz matrix has constant diagonal entries. -/
theorem IsFourDomainToeplitz.diag_eq {M_SC M_SN M_R M_T : ℕ}
    {C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ}
    (hC : IsFourDomainToeplitz C) (i j : ChannelIndex M_SC M_SN M_R M_T) :
    C i i = C j j := by
  rcases hC with ⟨Φ, hΦ⟩
  rw [hΦ i i, hΦ j j, channelLag_self, channelLag_self]

/-- The zero matrix on `ChannelIndex M_SC M_SN M_R M_T` is four-domain Toeplitz. -/
@[simp]
theorem isFourDomainToeplitz_zero (M_SC M_SN M_R M_T : ℕ) :
    IsFourDomainToeplitz
      (0 : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ) :=
  ⟨0, fun _ _ ↦ rfl⟩

/-- Addition preserves `IsFourDomainToeplitz`. -/
theorem IsFourDomainToeplitz.add {M_SC M_SN M_R M_T : ℕ}
    {C₁ C₂ : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ}
    (h₁ : IsFourDomainToeplitz C₁) (h₂ : IsFourDomainToeplitz C₂) :
    IsFourDomainToeplitz (C₁ + C₂) := by
  rcases h₁ with ⟨Φ₁, hΦ₁⟩
  rcases h₂ with ⟨Φ₂, hΦ₂⟩
  exact ⟨Φ₁ + Φ₂, fun i j ↦ by simp [hΦ₁ i j, hΦ₂ i j]⟩

/-- Scalar multiplication preserves `IsFourDomainToeplitz`. -/
theorem IsFourDomainToeplitz.smul {S : Type*} [SMul S ℂ] {M_SC M_SN M_R M_T : ℕ}
    {C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ}
    (c : S) (hC : IsFourDomainToeplitz C) :
    IsFourDomainToeplitz (c • C) := by
  rcases hC with ⟨Φ, hΦ⟩
  exact ⟨c • Φ, fun i j ↦ by simp [hΦ i j]⟩

/-- Finite sums preserve `IsFourDomainToeplitz`. -/
theorem isFourDomainToeplitz_sum {ι : Type*} {M_SC M_SN M_R M_T : ℕ}
    (s : Finset ι)
    (C : ι → Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ)
    (hC : ∀ l ∈ s, IsFourDomainToeplitz (C l)) :
    IsFourDomainToeplitz (∑ l ∈ s, C l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hC a (Finset.mem_insert_self a s)).add
      (ih fun l hl ↦ hC l (Finset.mem_insert_of_mem hl))

/-- The four-fold Kronecker product of four 1D Toeplitz matrices is four-domain Toeplitz. -/
theorem isFourDomainToeplitz_fourDomainKronecker {M_SC M_SN M_R M_T : ℕ}
    {C_f : Matrix (Fin M_SC) (Fin M_SC) ℂ}
    {C_t : Matrix (Fin M_SN) (Fin M_SN) ℂ}
    {C_R : Matrix (Fin M_R) (Fin M_R) ℂ}
    {C_T : Matrix (Fin M_T) (Fin M_T) ℂ}
    (hf : C_f.IsToeplitz) (ht : C_t.IsToeplitz)
    (hR : C_R.IsToeplitz) (hT : C_T.IsToeplitz) :
    IsFourDomainToeplitz (fourDomainKronecker C_f C_t C_R C_T) := by
  rw [isFourDomainToeplitz_iff_forall_channelLag_eq]
  intro i j i' j' hlag
  simp only [channelLag, Prod.mk.injEq] at hlag
  simp only [fourDomainKronecker_apply]
  rw [hf i.1 j.1 i'.1 j'.1 hlag.1, ht i.2.1 j.2.1 i'.2.1 j'.2.1 hlag.2.1,
    hR i.2.2.1 j.2.2.1 i'.2.2.1 j'.2.2.1 hlag.2.2.1,
    hT i.2.2.2 j.2.2.2 i'.2.2.2 j'.2.2.2 hlag.2.2.2]

/-- The set of elementary four-fold Kronecker products $C_f \otimes_{\mathrm{k}} C_t
\otimes_{\mathrm{k}} C_{\mathrm{R}} \otimes_{\mathrm{k}} C_{\mathrm{T}}$ of one-dimensional Toeplitz
matrices across the four channel domains. -/
def elementaryFourDomainToeplitzSet (M_SC M_SN M_R M_T : ℕ) :
    Set (Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ) :=
  {C | ∃ (C_f : Matrix (Fin M_SC) (Fin M_SC) ℂ) (C_t : Matrix (Fin M_SN) (Fin M_SN) ℂ)
      (C_R : Matrix (Fin M_R) (Fin M_R) ℂ) (C_T : Matrix (Fin M_T) (Fin M_T) ℂ),
      C_f.IsToeplitz ∧ C_t.IsToeplitz ∧ C_R.IsToeplitz ∧ C_T.IsToeplitz ∧
      C = fourDomainKronecker C_f C_t C_R C_T}

/-- Tensor-product characterization of four-domain Toeplitz matrices: a matrix on
`ChannelIndex M_SC M_SN M_R M_T` is four-domain Toeplitz if and only if it lies in the
$\mathbb{C}$-linear span of elementary four-fold Kronecker products of one-dimensional Toeplitz
matrices $\mathcal{T}_{M_{\mathrm{SC}}} \otimes \mathcal{T}_{M_{\mathrm{SN}}} \otimes
\mathcal{T}_{M_{\mathrm{R}}} \otimes \mathcal{T}_{M_{\mathrm{T}}}$. -/
theorem isFourDomainToeplitz_iff_mem_span_fourDomainKronecker {M_SC M_SN M_R M_T : ℕ}
    {C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ} :
    IsFourDomainToeplitz C ↔
      C ∈ Submodule.span ℂ (elementaryFourDomainToeplitzSet M_SC M_SN M_R M_T) := by
  classical
  constructor
  · rintro ⟨Φ, hΦ⟩
    let S : Finset (ℤ × ℤ × ℤ × ℤ) :=
      Finset.univ.image fun p : ChannelIndex M_SC M_SN M_R M_T × ChannelIndex M_SC M_SN M_R M_T ↦
        channelLag p.1 p.2
    let E (k : ℤ × ℤ × ℤ × ℤ) :
        Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ :=
      fourDomainKronecker
        (TauCeti.toeplitzMatrix M_SC fun d ↦ if d = k.1 then 1 else 0)
        (TauCeti.toeplitzMatrix M_SN fun d ↦ if d = k.2.1 then 1 else 0)
        (TauCeti.toeplitzMatrix M_R fun d ↦ if d = k.2.2.1 then 1 else 0)
        (TauCeti.toeplitzMatrix M_T fun d ↦ if d = k.2.2.2 then 1 else 0)
    have hE_apply (k : ℤ × ℤ × ℤ × ℤ) (i j : ChannelIndex M_SC M_SN M_R M_T) :
        E k i j = if k = channelLag i j then 1 else 0 := by
      rcases k with ⟨k₁, k₂, k₃, k₄⟩
      simp only [E, fourDomainKronecker_apply, TauCeti.toeplitzMatrix_apply, channelLag,
        Prod.mk.injEq]
      split_ifs <;> simp_all
    have hC_eq : C = ∑ k ∈ S, Φ k • E k := by
      ext i j
      have hmem : channelLag i j ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))
      simp [Matrix.sum_apply, hE_apply, hmem, hΦ i j]
    rw [hC_eq]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (Φ k) (Submodule.subset_span ?_)
    exact ⟨_, _, _, _, isToeplitz_toeplitzMatrix _ _, isToeplitz_toeplitzMatrix _ _,
      isToeplitz_toeplitzMatrix _ _, isToeplitz_toeplitzMatrix _ _, rfl⟩
  · intro hspan
    refine Submodule.span_induction ?_ (isFourDomainToeplitz_zero M_SC M_SN M_R M_T)
      (fun _ _ _ _ h₁ h₂ ↦ h₁.add h₂) (fun c _ _ h ↦ h.smul c) hspan
    rintro _ ⟨C_f, C_t, C_R, C_T, hf, ht, hR, hT, rfl⟩
    exact isFourDomainToeplitz_fourDomainKronecker hf ht hR hT

/-- A matrix $C$ on `ChannelIndex M_SC M_SN M_R M_T` belongs to the four-domain Toeplitz covariance
cone $\bar{\mathcal{C}}_{\mathcal{T}} = \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SC}})} \otimes
\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SN}})} \otimes \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{R}})}
\otimes \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{T}})}$ from Theorem 1 if it
is four-domain Toeplitz and positive semidefinite. -/
def IsFourDomainToeplitzCov {M_SC M_SN M_R M_T : ℕ}
    (C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ) : Prop :=
  IsFourDomainToeplitz C ∧ C.PosSemidef

/-- Definitional expansion of `IsFourDomainToeplitzCov`. -/
theorem isFourDomainToeplitzCov_def {M_SC M_SN M_R M_T : ℕ}
    (C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ) :
    IsFourDomainToeplitzCov C = (IsFourDomainToeplitz C ∧ C.PosSemidef) := rfl

/-- Unfolding characterization of `IsFourDomainToeplitzCov`. -/
@[grind =]
theorem isFourDomainToeplitzCov_iff {M_SC M_SN M_R M_T : ℕ}
    {C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ} :
    IsFourDomainToeplitzCov C ↔ IsFourDomainToeplitz C ∧ C.PosSemidef := .rfl

/-- The set $\bar{\mathcal{C}}_{\mathcal{T}} = \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SC}})} \otimes
\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SN}})} \otimes \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{R}})}
\otimes \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{T}})}$ of four-domain Toeplitz covariance matrices
in Theorem 1 (, `letter_arxiv.tex:212-214`). -/
def fourDomainToeplitzCovSet (M_SC M_SN M_R M_T : ℕ) :
    Set (Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ) :=
  {C | IsFourDomainToeplitzCov C}

/-- Definitional expansion of `fourDomainToeplitzCovSet`. -/
theorem fourDomainToeplitzCovSet_def (M_SC M_SN M_R M_T : ℕ) :
    fourDomainToeplitzCovSet M_SC M_SN M_R M_T = {C | IsFourDomainToeplitzCov C} := rfl

/-- Membership characterization for `fourDomainToeplitzCovSet`. -/
@[simp, grind =]
theorem mem_fourDomainToeplitzCovSet_iff {M_SC M_SN M_R M_T : ℕ}
    {C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ} :
    C ∈ fourDomainToeplitzCovSet M_SC M_SN M_R M_T ↔ IsFourDomainToeplitzCov C := .rfl

/-- The zero matrix belongs to $\bar{\mathcal{C}}_{\mathcal{T}}$. -/
@[simp]
theorem isFourDomainToeplitzCov_zero (M_SC M_SN M_R M_T : ℕ) :
    IsFourDomainToeplitzCov
      (0 : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ) :=
  ⟨isFourDomainToeplitz_zero M_SC M_SN M_R M_T, Matrix.PosSemidef.zero⟩

/-- The cone $\bar{\mathcal{C}}_{\mathcal{T}}$ is closed under matrix addition. -/
theorem IsFourDomainToeplitzCov.add {M_SC M_SN M_R M_T : ℕ}
    {C₁ C₂ : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ}
    (h₁ : IsFourDomainToeplitzCov C₁) (h₂ : IsFourDomainToeplitzCov C₂) :
    IsFourDomainToeplitzCov (C₁ + C₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

/-- The cone $\bar{\mathcal{C}}_{\mathcal{T}}$ is closed under nonnegative real scalar
multiplication. -/
theorem IsFourDomainToeplitzCov.smul_real {M_SC M_SN M_R M_T : ℕ}
    {C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ}
    {c : ℝ} (hc : 0 ≤ c) (hC : IsFourDomainToeplitzCov C) :
    IsFourDomainToeplitzCov (c • C) :=
  ⟨hC.1.smul c, hC.2.smul hc⟩

/-- The cone $\bar{\mathcal{C}}_{\mathcal{T}}$ is closed under finite sums. -/
theorem isFourDomainToeplitzCov_sum {ι : Type*} {M_SC M_SN M_R M_T : ℕ}
    (s : Finset ι)
    (C : ι → Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ)
    (hC : ∀ l ∈ s, IsFourDomainToeplitzCov (C l)) :
    IsFourDomainToeplitzCov (∑ l ∈ s, C l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hC a (Finset.mem_insert_self a s)).add
      (ih fun l hl ↦ hC l (Finset.mem_insert_of_mem hl))

/-- The four-fold Kronecker product of four 1D Toeplitz covariance matrices belongs to
$\bar{\mathcal{C}}_{\mathcal{T}}$. -/
theorem isFourDomainToeplitzCov_fourDomainKronecker {M_SC M_SN M_R M_T : ℕ}
    {C_f : Matrix (Fin M_SC) (Fin M_SC) ℂ}
    {C_t : Matrix (Fin M_SN) (Fin M_SN) ℂ}
    {C_R : Matrix (Fin M_R) (Fin M_R) ℂ}
    {C_T : Matrix (Fin M_T) (Fin M_T) ℂ}
    (hf : IsToeplitzCovMatrix C_f) (ht : IsToeplitzCovMatrix C_t)
    (hR : IsToeplitzCovMatrix C_R) (hT : IsToeplitzCovMatrix C_T) :
    IsFourDomainToeplitzCov (fourDomainKronecker C_f C_t C_R C_T) :=
  ⟨isFourDomainToeplitz_fourDomainKronecker hf.1 ht.1 hR.1 hT.1,
    hf.2.kronecker (ht.2.kronecker (hR.2.kronecker hT.2))⟩

/-- Elementary four-fold Kronecker products of one-dimensional Toeplitz covariance matrices
$\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SC}})} \otimes \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SN}})}
\otimes \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{R}})} \otimes
\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{T}})}$. -/
def elementaryFourDomainToeplitzCovSet (M_SC M_SN M_R M_T : ℕ) :
    Set (Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ) :=
  {C | ∃ (C_f : Matrix (Fin M_SC) (Fin M_SC) ℂ) (C_t : Matrix (Fin M_SN) (Fin M_SN) ℂ)
      (C_R : Matrix (Fin M_R) (Fin M_R) ℂ) (C_T : Matrix (Fin M_T) (Fin M_T) ℂ),
      C_f ∈ toeplitzCovSet M_SC ∧ C_t ∈ toeplitzCovSet M_SN ∧
      C_R ∈ toeplitzCovSet M_R ∧ C_T ∈ toeplitzCovSet M_T ∧
      C = fourDomainKronecker C_f C_t C_R C_T}

/-- The additive submonoid (conic hull) generated by elementary four-fold Kronecker products of 1D
Toeplitz covariance matrices is contained in $\bar{\mathcal{C}}_{\mathcal{T}}$. -/
theorem closure_elementaryFourDomainToeplitzCovSet_subset (M_SC M_SN M_R M_T : ℕ) :
    (AddSubmonoid.closure (elementaryFourDomainToeplitzCovSet M_SC M_SN M_R M_T) :
      Set (Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ)) ⊆
      fourDomainToeplitzCovSet M_SC M_SN M_R M_T := by
  intro C hC
  induction hC using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨C_f, C_t, C_R, C_T, hf, ht, hR, hT, rfl⟩
    exact isFourDomainToeplitzCov_fourDomainKronecker hf ht hR hT
  | zero => exact isFourDomainToeplitzCov_zero M_SC M_SN M_R M_T
  | add x y _ _ hx hy => exact hx.add hy

/-- The set of four-domain Toeplitz matrices is topologically closed. -/
theorem isClosed_isFourDomainToeplitz (M_SC M_SN M_R M_T : ℕ) :
    IsClosed {C : Matrix (ChannelIndex M_SC M_SN M_R M_T)
        (ChannelIndex M_SC M_SN M_R M_T) ℂ | IsFourDomainToeplitz C} := by
  have heq : {C : Matrix (ChannelIndex M_SC M_SN M_R M_T)
        (ChannelIndex M_SC M_SN M_R M_T) ℂ | IsFourDomainToeplitz C} =
      ⋂ (p : (ChannelIndex M_SC M_SN M_R M_T × ChannelIndex M_SC M_SN M_R M_T) ×
          (ChannelIndex M_SC M_SN M_R M_T × ChannelIndex M_SC M_SN M_R M_T))
        (_ : channelLag p.1.1 p.1.2 = channelLag p.2.1 p.2.2),
        {C | C p.1.1 p.1.2 = C p.2.1 p.2.2} := by
    ext C
    simp [isFourDomainToeplitz_iff_forall_channelLag_eq]
  rw [heq]
  refine isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq ((continuous_apply p.1.2).comp (continuous_apply p.1.1))
    ((continuous_apply p.2.2).comp (continuous_apply p.2.1))

/-- The four-domain Toeplitz covariance cone $\bar{\mathcal{C}}_{\mathcal{T}}$ is topologically
closed. -/
theorem isClosed_fourDomainToeplitzCovSet (M_SC M_SN M_R M_T : ℕ) :
    IsClosed (fourDomainToeplitzCovSet M_SC M_SN M_R M_T) :=
  (isClosed_isFourDomainToeplitz M_SC M_SN M_R M_T).inter isClosed_setOfPred_posSemidef

/-- Frequency-domain $M_{\mathrm{SC}} \times M_{\mathrm{SC}}$ slice of a four-domain covariance
matrix at fixed time, receive-antenna, and transmit-antenna indices. -/
def freqSlice {M_SC M_SN M_R M_T : ℕ}
    (C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ)
    (i_t : Fin M_SN) (i_R : Fin M_R) (i_T : Fin M_T) :
    Matrix (Fin M_SC) (Fin M_SC) ℂ :=
  C.submatrix (fun i_f ↦ (i_f, i_t, i_R, i_T)) (fun j_f ↦ (j_f, i_t, i_R, i_T))

/-- Time-domain $M_{\mathrm{SN}} \times M_{\mathrm{SN}}$ slice of a four-domain covariance matrix at
fixed frequency, receive-antenna, and transmit-antenna indices. -/
def timeSlice {M_SC M_SN M_R M_T : ℕ}
    (C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ)
    (i_f : Fin M_SC) (i_R : Fin M_R) (i_T : Fin M_T) :
    Matrix (Fin M_SN) (Fin M_SN) ℂ :=
  C.submatrix (fun i_t ↦ (i_f, i_t, i_R, i_T)) (fun j_t ↦ (i_f, j_t, i_R, i_T))

/-- Receive-spatial $M_{\mathrm{R}} \times M_{\mathrm{R}}$ slice of a four-domain covariance matrix
at fixed frequency, time, and transmit-antenna indices. -/
def rxSlice {M_SC M_SN M_R M_T : ℕ}
    (C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ)
    (i_f : Fin M_SC) (i_t : Fin M_SN) (i_T : Fin M_T) :
    Matrix (Fin M_R) (Fin M_R) ℂ :=
  C.submatrix (fun i_R ↦ (i_f, i_t, i_R, i_T)) (fun j_R ↦ (i_f, i_t, j_R, i_T))

/-- Transmit-spatial $M_{\mathrm{T}} \times M_{\mathrm{T}}$ slice of a four-domain covariance matrix
at fixed frequency, time, and receive-antenna indices. -/
def txSlice {M_SC M_SN M_R M_T : ℕ}
    (C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ)
    (i_f : Fin M_SC) (i_t : Fin M_SN) (i_R : Fin M_R) :
    Matrix (Fin M_T) (Fin M_T) ℂ :=
  C.submatrix (fun i_T ↦ (i_f, i_t, i_R, i_T)) (fun j_T ↦ (i_f, i_t, i_R, j_T))

/-- Every frequency-domain slice of a four-domain Toeplitz covariance matrix $C \in
\bar{\mathcal{C}}_{\mathcal{T}}$ is an $M_{\mathrm{SC}} \times M_{\mathrm{SC}}$ Toeplitz covariance
matrix in $\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SC}})}$. -/
theorem isToeplitzCovMatrix_freqSlice {M_SC M_SN M_R M_T : ℕ}
    {C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ}
    (hC : IsFourDomainToeplitzCov C) (i_t : Fin M_SN) (i_R : Fin M_R) (i_T : Fin M_T) :
    IsToeplitzCovMatrix (freqSlice C i_t i_R i_T) := by
  rcases hC with ⟨⟨Φ, hΦ⟩, hpsd⟩
  refine ⟨fun i j i' j' hsub ↦ ?_, hpsd.submatrix _⟩
  simp [freqSlice, hΦ, channelLag, hsub]

/-- Every time-domain slice of a four-domain Toeplitz covariance matrix $C \in
\bar{\mathcal{C}}_{\mathcal{T}}$ is an $M_{\mathrm{SN}} \times M_{\mathrm{SN}}$ Toeplitz covariance
matrix in $\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SN}})}$. -/
theorem isToeplitzCovMatrix_timeSlice {M_SC M_SN M_R M_T : ℕ}
    {C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ}
    (hC : IsFourDomainToeplitzCov C) (i_f : Fin M_SC) (i_R : Fin M_R) (i_T : Fin M_T) :
    IsToeplitzCovMatrix (timeSlice C i_f i_R i_T) := by
  rcases hC with ⟨⟨Φ, hΦ⟩, hpsd⟩
  refine ⟨fun i j i' j' hsub ↦ ?_, hpsd.submatrix _⟩
  simp [timeSlice, hΦ, channelLag, hsub]

/-- Every receive-spatial slice of a four-domain Toeplitz covariance matrix $C \in
\bar{\mathcal{C}}_{\mathcal{T}}$ is an $M_{\mathrm{R}} \times M_{\mathrm{R}}$ Toeplitz covariance
matrix in $\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{R}})}$. -/
theorem isToeplitzCovMatrix_rxSlice {M_SC M_SN M_R M_T : ℕ}
    {C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ}
    (hC : IsFourDomainToeplitzCov C) (i_f : Fin M_SC) (i_t : Fin M_SN) (i_T : Fin M_T) :
    IsToeplitzCovMatrix (rxSlice C i_f i_t i_T) := by
  rcases hC with ⟨⟨Φ, hΦ⟩, hpsd⟩
  refine ⟨fun i j i' j' hsub ↦ ?_, hpsd.submatrix _⟩
  simp [rxSlice, hΦ, channelLag, hsub]

/-- Every transmit-spatial slice of a four-domain Toeplitz covariance matrix $C \in
\bar{\mathcal{C}}_{\mathcal{T}}$ is an $M_{\mathrm{T}} \times M_{\mathrm{T}}$ Toeplitz covariance
matrix in $\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{T}})}$. -/
theorem isToeplitzCovMatrix_txSlice {M_SC M_SN M_R M_T : ℕ}
    {C : Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ}
    (hC : IsFourDomainToeplitzCov C) (i_f : Fin M_SC) (i_t : Fin M_SN) (i_R : Fin M_R) :
    IsToeplitzCovMatrix (txSlice C i_f i_t i_R) := by
  rcases hC with ⟨⟨Φ, hΦ⟩, hpsd⟩
  refine ⟨fun i j i' j' hsub ↦ ?_, hpsd.submatrix _⟩
  simp [txSlice, hΦ, channelLag, hsub]

end FourDomainToeplitz

/-! ### 2. Multi-Path Wideband Time-Varying MIMO Channel Tensor -/

section MultiPathChannelModel

/-- Non-phase propagation parameters $(p_\ell, \tau_\ell, \nu_\ell, \theta_\ell^{(\mathrm{R})},
\theta_\ell^{(\mathrm{T})})$ of a single propagation path $\ell$ in Section II-A
(`letter_arxiv.tex:153-155`). -/
@[ext]
structure PathParams where
  /-- Path power $p_\ell \in \mathbb{R}$ (with complex path-loss amplitude $\sqrt{p_\ell}$). -/
  p : ℝ
  /-- Path propagation delay $\tau_\ell \in \mathbb{R}$. -/
  τ : ℝ
  /-- Path Doppler frequency shift $\nu_\ell \in \mathbb{R}$. -/
  ν : ℝ
  /-- Receive direction of arrival (DoA) $\theta_\ell^{(\mathrm{R})} \in \mathbb{R}$. -/
  θ_R : ℝ
  /-- Transmit direction of departure (DoD) $\theta_\ell^{(\mathrm{T})} \in \mathbb{R}$. -/
  θ_T : ℝ

/-- The collection $\bm{\Xi} = \{(p_\ell, \tau_\ell, \nu_\ell, \theta_\ell^{(\mathrm{R})},
\theta_\ell^{(\mathrm{T})})\}_{\ell=1}^L$ of non-phase channel parameters across $L$ paths in
Theorem 1 (, `letter_arxiv.tex:204`). -/
abbrev ChannelParams (L : ℕ) : Type := Fin L → PathParams

/-- Four-domain steering tensor/vector
$\bm{a}_f(\tau_\ell) \otimes \bm{a}_t(\nu_\ell) \otimes
\bm{a}_{\mathrm{R}}(\theta_\ell^{(\mathrm{R})}) \otimes
\bm{a}_{\mathrm{T}}(\theta_\ell^{(\mathrm{T})})$ of a single path with parameters $\xi$. -/
noncomputable def pathSteeringVec (M_SC M_SN M_R M_T : ℕ) (Δf ΔT : ℝ) (ξ : PathParams) :
    ChannelIndex M_SC M_SN M_R M_T → ℂ :=
  fourDomainVec
    (freqSteeringVec M_SC Δf ξ.τ)
    (timeSteeringVec M_SN ΔT ξ.ν)
    (rxSteeringVec M_R ξ.θ_R)
    (txSteeringVec M_T ξ.θ_T)

/-- Definitional expansion of `pathSteeringVec`. -/
theorem pathSteeringVec_def (M_SC M_SN M_R M_T : ℕ) (Δf ΔT : ℝ) (ξ : PathParams) :
    pathSteeringVec M_SC M_SN M_R M_T Δf ΔT ξ =
      fourDomainVec (freqSteeringVec M_SC Δf ξ.τ) (timeSteeringVec M_SN ΔT ξ.ν)
        (rxSteeringVec M_R ξ.θ_R) (txSteeringVec M_T ξ.θ_T) := rfl

/-- Cross-path steering outer product matrix
$\bm{a}_{f,\ell}\bm{a}_{f,\ell'}^{\mathrm{H}} \otimes \bm{a}_{t,\ell}\bm{a}_{t,\ell'}^{\mathrm{H}}
\otimes \bm{a}_{\mathrm{R},\ell}\bm{a}_{\mathrm{R},\ell'}^{\mathrm{H}} \otimes
\bm{a}_{\mathrm{T},\ell}\bm{a}_{\mathrm{T},\ell'}^{\mathrm{H}}$ from equation
 (`letter_arxiv.tex:275`). -/
noncomputable def pathCrossMatrix (M_SC M_SN M_R M_T : ℕ) (Δf ΔT : ℝ)
    (ξ ξ' : PathParams) :
    Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ :=
  vecOuter (pathSteeringVec M_SC M_SN M_R M_T Δf ΔT ξ)
    (pathSteeringVec M_SC M_SN M_R M_T Δf ΔT ξ')

/-- Definitional expansion of `pathCrossMatrix`. -/
theorem pathCrossMatrix_def (M_SC M_SN M_R M_T : ℕ) (Δf ΔT : ℝ) (ξ ξ' : PathParams) :
    pathCrossMatrix M_SC M_SN M_R M_T Δf ΔT ξ ξ' =
      vecOuter (pathSteeringVec M_SC M_SN M_R M_T Δf ΔT ξ)
        (pathSteeringVec M_SC M_SN M_R M_T Δf ΔT ξ') := rfl

/-- `pathCrossMatrix` factors as the four-fold Kronecker product of the domainwise steering outer
products, matching equation  (`letter_arxiv.tex:275`). -/
theorem pathCrossMatrix_eq_fourDomainKronecker (M_SC M_SN M_R M_T : ℕ) (Δf ΔT : ℝ)
    (ξ ξ' : PathParams) :
    pathCrossMatrix M_SC M_SN M_R M_T Δf ΔT ξ ξ' =
      fourDomainKronecker
        (vecOuter (freqSteeringVec M_SC Δf ξ.τ) (freqSteeringVec M_SC Δf ξ'.τ))
        (vecOuter (timeSteeringVec M_SN ΔT ξ.ν) (timeSteeringVec M_SN ΔT ξ'.ν))
        (vecOuter (rxSteeringVec M_R ξ.θ_R) (rxSteeringVec M_R ξ'.θ_R))
        (vecOuter (txSteeringVec M_T ξ.θ_T) (txSteeringVec M_T ξ'.θ_T)) :=
  vecOuter_fourDomainVec _ _ _ _ _ _ _ _

/-- Single-path self-outer-product matrix
$\bm{a}_{f,\ell}\bm{a}_{f,\ell}^{\mathrm{H}} \otimes \bm{a}_{t,\ell}\bm{a}_{t,\ell}^{\mathrm{H}}
\otimes \bm{a}_{\mathrm{R},\ell}\bm{a}_{\mathrm{R},\ell}^{\mathrm{H}} \otimes
\bm{a}_{\mathrm{T},\ell}\bm{a}_{\mathrm{T},\ell}^{\mathrm{H}}$. -/
noncomputable def pathCovMatrix (M_SC M_SN M_R M_T : ℕ) (Δf ΔT : ℝ) (ξ : PathParams) :
    Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ :=
  pathCrossMatrix M_SC M_SN M_R M_T Δf ΔT ξ ξ

/-- Definitional expansion of `pathCovMatrix`. -/
theorem pathCovMatrix_def (M_SC M_SN M_R M_T : ℕ) (Δf ΔT : ℝ) (ξ : PathParams) :
    pathCovMatrix M_SC M_SN M_R M_T Δf ΔT ξ =
      pathCrossMatrix M_SC M_SN M_R M_T Δf ΔT ξ ξ := rfl

/-- Every single-path outer-product matrix `pathCovMatrix` is an elementary four-fold Kronecker
product of one-dimensional Toeplitz covariance matrices and belongs to
$\bar{\mathcal{C}}_{\mathcal{T}}$. -/
theorem isFourDomainToeplitzCov_pathCovMatrix (M_SC M_SN M_R M_T : ℕ) (Δf ΔT : ℝ)
    (ξ : PathParams) :
    IsFourDomainToeplitzCov (pathCovMatrix M_SC M_SN M_R M_T Δf ΔT ξ) := by
  refine ⟨?_, posSemidef_vecOuter_self _⟩
  rw [pathCovMatrix_def, pathCrossMatrix_eq_fourDomainKronecker]
  exact isFourDomainToeplitz_fourDomainKronecker
    (isToeplitzCovMatrix_vecOuter_freqSteeringVec_self M_SC Δf ξ.τ).1
    (isToeplitzCovMatrix_vecOuter_timeSteeringVec_self M_SN ΔT ξ.ν).1
    (isToeplitzCovMatrix_vecOuter_rxSteeringVec_self M_R ξ.θ_R).1
    (isToeplitzCovMatrix_vecOuter_txSteeringVec_self M_T ξ.θ_T).1

/-- Multi-path wideband time-varying MIMO channel $\bm{H}$ from equation
 (`letter_arxiv.tex:150-153`):
$$\bm{H} = \sum_{\ell=1}^L \sqrt{p_\ell}\mathrm{e}^{-j\beta_\ell} \bm{a}_f(\tau_\ell) \otimes
\bm{a}_t(\nu_\ell) \otimes \bm{a}_{\mathrm{R}}(\theta_\ell^{(\mathrm{R})}) \otimes
\bm{a}_{\mathrm{T}}(\theta_\ell^{(\mathrm{T})}).$$ -/
noncomputable def channelVec (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : ChannelParams L) (β : Fin L → ℝ) :
    ChannelIndex M_SC M_SN M_R M_T → ℂ :=
  ∑ ℓ : Fin L,
    ((Real.sqrt (Ξ ℓ).p : ℂ) * Complex.exp (-Complex.I * (β ℓ : ℂ))) •
      pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ℓ)

/-- Definitional expansion of `channelVec`. -/
theorem channelVec_def (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : ChannelParams L) (β : Fin L → ℝ) :
    channelVec M_SC M_SN M_R M_T L Δf ΔT Ξ β =
      ∑ ℓ : Fin L,
        ((Real.sqrt (Ξ ℓ).p : ℂ) * Complex.exp (-Complex.I * (β ℓ : ℂ))) •
          pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ℓ) := rfl

/-- Coordinatewise evaluation of `channelVec`. -/
@[simp, grind =]
theorem channelVec_apply (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : ChannelParams L) (β : Fin L → ℝ) (i : ChannelIndex M_SC M_SN M_R M_T) :
    channelVec M_SC M_SN M_R M_T L Δf ΔT Ξ β i =
      ∑ ℓ : Fin L,
        (Real.sqrt (Ξ ℓ).p : ℂ) * Complex.exp (-Complex.I * (β ℓ : ℂ)) *
          pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ℓ) i := by
  simp [channelVec, Finset.sum_apply]

/-- Double-sum expansion of the channel outer product $\bm{H}\bm{H}^{\mathrm{H}}$ across all path
pairs $(\ell, \ell') \in \{1, \ldots, L\}^2$, matching the integrand of equation
 (`letter_arxiv.tex:275`). -/
theorem vecOuter_channelVec_self (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : ChannelParams L) (β : Fin L → ℝ) :
    vecOuter (channelVec M_SC M_SN M_R M_T L Δf ΔT Ξ β)
      (channelVec M_SC M_SN M_R M_T L Δf ΔT Ξ β) =
      ∑ ℓ : Fin L, ∑ ℓ' : Fin L,
        ((Real.sqrt (Ξ ℓ).p : ℂ) * (Real.sqrt (Ξ ℓ').p : ℂ) *
          (Complex.exp (-Complex.I * (β ℓ : ℂ)) * Complex.exp (Complex.I * (β ℓ' : ℂ)))) •
          pathCrossMatrix M_SC M_SN M_R M_T Δf ΔT (Ξ ℓ) (Ξ ℓ') := by
  rw [channelVec_def, vecOuter_sum_left]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [vecOuter_sum_right]
  refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  rw [vecOuter_smul_smul, ← pathCrossMatrix_def]
  congr 1
  simp only [RCLike.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
    Complex.conj_I, neg_neg]
  ring

/-- The diagonal-path sum
$$\sum_{\ell=1}^L (\sqrt{p_\ell})^2 \, \bm{a}_{f,\ell}\bm{a}_{f,\ell}^{\mathrm{H}} \otimes
\bm{a}_{t,\ell}\bm{a}_{t,\ell}^{\mathrm{H}} \otimes
\bm{a}_{\mathrm{R},\ell}\bm{a}_{\mathrm{R},\ell}^{\mathrm{H}} \otimes
\bm{a}_{\mathrm{T},\ell}\bm{a}_{\mathrm{T},\ell}^{\mathrm{H}}$$
obtained from  after the cross-path terms $\ell \neq \ell'$ vanish. -/
noncomputable def diagonalChannelCov (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : ChannelParams L) :
    Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ :=
  ∑ ℓ : Fin L,
    (Real.sqrt (Ξ ℓ).p * Real.sqrt (Ξ ℓ).p) •
      pathCovMatrix M_SC M_SN M_R M_T Δf ΔT (Ξ ℓ)

/-- Definitional expansion of `diagonalChannelCov`. -/
theorem diagonalChannelCov_def (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : ChannelParams L) :
    diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ =
      ∑ ℓ : Fin L,
        (Real.sqrt (Ξ ℓ).p * Real.sqrt (Ξ ℓ).p) •
          pathCovMatrix M_SC M_SN M_R M_T Δf ΔT (Ξ ℓ) := rfl

/-- When all path powers $p_\ell \ge 0$, $(\sqrt{p_\ell})^2 = p_\ell$ in `diagonalChannelCov`. -/
theorem diagonalChannelCov_eq_of_nonneg (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : ChannelParams L) (hp : ∀ ℓ : Fin L, 0 ≤ (Ξ ℓ).p) :
    diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ =
      ∑ ℓ : Fin L, (Ξ ℓ).p • pathCovMatrix M_SC M_SN M_R M_T Δf ΔT (Ξ ℓ) := by
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Real.mul_self_sqrt (hp ℓ)]

/-- For any parameter realization $\bm{\Xi}$, the diagonal-path covariance sum
`diagonalChannelCov` belongs to the four-domain Toeplitz covariance cone
$\bar{\mathcal{C}}_{\mathcal{T}}$. -/
theorem isFourDomainToeplitzCov_diagonalChannelCov (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : ChannelParams L) :
    IsFourDomainToeplitzCov (diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ) := by
  refine isFourDomainToeplitzCov_sum Finset.univ _ fun ℓ _ ↦ ?_
  exact (isFourDomainToeplitzCov_pathCovMatrix M_SC M_SN M_R M_T Δf ΔT (Ξ ℓ)).smul_real
    (mul_self_nonneg _)

/-- Set-membership form of `isFourDomainToeplitzCov_diagonalChannelCov`:
`diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ ∈ fourDomainToeplitzCovSet M_SC M_SN M_R M_T`. -/
theorem mem_fourDomainToeplitzCovSet_diagonalChannelCov (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : ChannelParams L) :
    diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ ∈
      fourDomainToeplitzCovSet M_SC M_SN M_R M_T :=
  isFourDomainToeplitzCov_diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ

/-- Every diagonal-path covariance sum `diagonalChannelCov` is an explicit finite sum of
four-fold Kronecker products of 1D Toeplitz covariance matrices
$\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SC}})} \otimes \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SN}})}
\otimes \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{R}})} \otimes
\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{T}})}$. -/
theorem diagonalChannelCov_mem_closure_elementaryFourDomainToeplitzCovSet
    (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ) (Ξ : ChannelParams L) :
    diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ ∈
      AddSubmonoid.closure (elementaryFourDomainToeplitzCovSet M_SC M_SN M_R M_T) := by
  rw [diagonalChannelCov_def]
  refine AddSubmonoid.sum_mem _ fun ℓ _ ↦ AddSubmonoid.subset_closure ?_
  have hsmul :
      ((Real.sqrt (Ξ ℓ).p * Real.sqrt (Ξ ℓ).p) •
          pathCovMatrix M_SC M_SN M_R M_T Δf ΔT (Ξ ℓ)) =
        fourDomainKronecker
          ((Real.sqrt (Ξ ℓ).p * Real.sqrt (Ξ ℓ).p) •
            vecOuter (freqSteeringVec M_SC Δf (Ξ ℓ).τ) (freqSteeringVec M_SC Δf (Ξ ℓ).τ))
          (vecOuter (timeSteeringVec M_SN ΔT (Ξ ℓ).ν) (timeSteeringVec M_SN ΔT (Ξ ℓ).ν))
          (vecOuter (rxSteeringVec M_R (Ξ ℓ).θ_R) (rxSteeringVec M_R (Ξ ℓ).θ_R))
          (vecOuter (txSteeringVec M_T (Ξ ℓ).θ_T) (txSteeringVec M_T (Ξ ℓ).θ_T)) := by
    rw [pathCovMatrix_def, pathCrossMatrix_eq_fourDomainKronecker]
    ext i j
    simp [fourDomainKronecker_apply, mul_assoc]
  refine ⟨_, _, _, _, ?_, ?_, ?_, ?_, hsmul⟩
  · exact (isToeplitzCovMatrix_vecOuter_freqSteeringVec_self M_SC Δf (Ξ ℓ).τ).smul_real
      (mul_self_nonneg _)
  · exact isToeplitzCovMatrix_vecOuter_timeSteeringVec_self M_SN ΔT (Ξ ℓ).ν
  · exact isToeplitzCovMatrix_vecOuter_rxSteeringVec_self M_R (Ξ ℓ).θ_R
  · exact isToeplitzCovMatrix_vecOuter_txSteeringVec_self M_T (Ξ ℓ).θ_T

end MultiPathChannelModel

end Papers.arxiv_2406_04282
