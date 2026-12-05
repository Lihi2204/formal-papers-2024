module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Cerjan, Vasile Lauric, Terry A.
   Loring, "Multivariable pseudospectrum in C⁎-algebras", arXiv:2402.15934,
   https://arxiv.org/abs/2402.15934, DOI: https://doi.org/10.1016/j.jmaa.2025.129241. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15934.CommutingSpectrum

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Block-Commuting Tuples, Scalar Coordinates, and Partially Commuting Matrix Triples

This module continues `Papers.«arxiv-2402.15934».CommutingSpectrum`, formalizing the second half
of Section 3 (*The commuting and essentially commuting cases*, lines 320–434) of
`arXiv:2402.15934` (`multvariable_PS.tex`):

1. **Block-commuting Clifford spectrum product inclusion (Theorem 3.3)**:
   the localizer square-sum identity (Eq. 3.2, `\label{eqn:localizer_square_sum}`), the
   Pythagorean lower bound on `cliffordPseudospectrum`, and the Cartesian product inclusion
   $\Lambda(A_1, \dots, A_d) \subseteq \Lambda(A_1, \dots, A_r) \times
   \Lambda(A_{r+1}, \dots, A_d)$ when $A_j$ commutes with $A_k$ for $j \le r < k$.
2. **Scalar coordinate product formulas (Theorem 3.4)**:
   exact product characterizations $\Lambda(A_1, \dots, A_{d-1}, \alpha I) =
   \Lambda(A_1, \dots, A_{d-1}) \times \{\alpha\}$ and $\Lambda(\alpha I, A_1, \dots, A_{d-1}) =
   \{\alpha\} \times \Lambda(A_1, \dots, A_{d-1})$, together with their Hilbert-space essential
   Clifford spectrum counterparts and the three-coordinate scalar-first specialization.
3. **Three $n \times n$ Hermitian matrices with $A_1$ commuting with $A_2, A_3$ (Theorem 3.5)**:
   finite-product and `Matrix.blockDiagonal'` union formulas for the Clifford spectrum,
   characteristic-polynomial nonemptiness and cardinality bounds $1 \le |\sigma_{\mathbb{C}}(M)|
   \le m$ for $m \times m$ complex matrices ($m \ge 1$), orthogonal eigenspace block
   diagonalization of $(A_1, A_2, A_3)$, and the sharp cardinality bounds
   $1 \le |\Lambda(A_1, A_2, A_3)| \le n$.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `euclidCastAdd`, `euclidNatAdd`, `spectralLocalizer_append_sq`,
  `mem_cliffordSpectrum_append_imp`, `sq_cliffordPseudospectrum_add_le_append`,
  `mem_cliffordSpectrum_partition_imp`: block-commuting localizer square sum, Pythagorean
  pseudospectrum inequality, and Theorem 3.3.
- `spectralLocalizer_snoc_algebraMap_sq`, `mem_cliffordSpectrum_snoc_algebraMap_iff`,
  `mem_cliffordSpectrum_cons_algebraMap_iff`, `mem_cliffordSpectrum_scalar_pair_iff`,
  `mem_essentialCliffordSpectrum_snoc_algebraMap_iff`,
  `mem_essentialCliffordSpectrum_cons_algebraMap_iff`: Theorem 3.4 and Calkin / first-entry
  corollaries.
- `cliffordSpectrum_pi`, `cliffordSpectrum_blockDiagonal'`,
  `spectrum_matrix_nonempty_and_ncard_le`, `cliffordSpectrum_scalar_pair_matrix_bounds`,
  `cliffordSpectrum_three_isSelfAdjoint_commute_bounds`,
  `cliffordSpectrum_three_isHermitian_commute_bounds`: block-diagonal union formulas and
  Theorem 3.5.

## Source correspondence

- `arXiv:2402.15934` (`multvariable_PS.tex`), Section 3
  (lines 320–434):
  - Theorem 3.3 (`\label{thm:partion_commuting_inclusion}`, Eq. `\label{eqn:localizer_square_sum}`,
    lines 320–364): `spectralLocalizer_append_sq`, `mem_cliffordSpectrum_append_imp`,
    `sq_cliffordPseudospectrum_add_le_append`, `mem_cliffordSpectrum_partition_imp`.
  - Theorem 3.4 (`\label{thm:last_is_scalar}`, lines 371–387):
    `spectralLocalizer_snoc_algebraMap_sq`, `mem_cliffordSpectrum_snoc_algebraMap_iff`,
    `mem_cliffordSpectrum_cons_algebraMap_iff`,
    `mem_essentialCliffordSpectrum_snoc_algebraMap_iff`,
    `mem_essentialCliffordSpectrum_cons_algebraMap_iff`.
  - Theorem 3.5 (lines 393–433): `mem_cliffordSpectrum_scalar_pair_iff`, `cliffordSpectrum_pi`,
    `cliffordSpectrum_blockDiagonal'`, `cliffordSpectrum_scalar_pair_matrix_bounds`,
    `cliffordSpectrum_three_isSelfAdjoint_commute_bounds`,
    `cliffordSpectrum_three_isHermitian_commute_bounds`.
-/

public noncomputable section

namespace Papers.arxiv_2402_15934

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Block-Commuting Tuples and Scalar Coordinate Reductions -/

section BlockCommutingAndScalar

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

private lemma isUnit_sq_add_sq_left {ℳ : Type*} [CStarAlgebra ℳ] {X Y : ℳ}
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hu : IsUnit X) :
    IsUnit (X ^ 2 + Y ^ 2) := by
  let _ : PartialOrder ℳ := CStarAlgebra.spectralOrder ℳ
  let _ : StarOrderedRing ℳ := CStarAlgebra.spectralOrderedRing ℳ
  obtain ⟨u, rfl⟩ := hu
  let ui : ℳ := (u⁻¹ : ℳˣ)
  have hui_mul : ui * (u : ℳ) = 1 := u.inv_mul
  have hmul_ui : (u : ℳ) * ui = 1 := u.mul_inv
  have hsu : star ui = ui := by
    calc star ui = star ui * ((u : ℳ) * ui) := by rw [hmul_ui, mul_one]
      _ = (star ui * (u : ℳ)) * ui := (mul_assoc _ _ _).symm
      _ = star ((u : ℳ) * ui) * ui := by rw [star_mul, hX.star_eq]
      _ = ui := by rw [hmul_ui, star_one, one_mul]
  let Z : ℳ := Y * ui
  have hfac : ui * ((u : ℳ) ^ 2 + Y ^ 2) * ui = 1 + star Z * Z := by
    rw [mul_add, add_mul, sq, sq, ← mul_assoc ui (u : ℳ) (u : ℳ), hui_mul, one_mul,
      hmul_ui, star_mul, hsu, hY.star_eq]
    simp only [Z, mul_assoc]
  have hnot_neg1 : (-1 : ℝ) ∉ spectrum ℝ (star Z * Z) := fun hmem ↦ by
    have hnn : (0 : ℝ) ≤ -1 := spectrum_nonneg_of_nonneg (star_mul_self_nonneg Z) hmem
    norm_num at hnn
  have hu_1Z : IsUnit (1 + star Z * Z) := by
    rw [spectrum.mem_iff, map_neg, map_one, not_not] at hnot_neg1
    have hneg : (-1 : ℳ) - star Z * Z = -(1 + star Z * Z) := by abel
    rw [hneg, IsUnit.neg_iff] at hnot_neg1
    exact hnot_neg1
  have hu_fac : IsUnit (ui * ((u : ℳ) ^ 2 + Y ^ 2) * ui) := hfac ▸ hu_1Z
  have hu_back := (u.isUnit.mul hu_fac).mul u.isUnit
  have hback : (u : ℳ) * (ui * ((u : ℳ) ^ 2 + Y ^ 2) * ui) * (u : ℳ) =
      (u : ℳ) ^ 2 + Y ^ 2 := by
    calc (u : ℳ) * (ui * ((u : ℳ) ^ 2 + Y ^ 2) * ui) * (u : ℳ)
        = ((u : ℳ) * ui) * ((u : ℳ) ^ 2 + Y ^ 2) * (ui * (u : ℳ)) := by simp only [mul_assoc]
      _ = (u : ℳ) ^ 2 + Y ^ 2 := by rw [hmul_ui, hui_mul, one_mul, mul_one]
  exact hback ▸ hu_back

private lemma isUnit_sq_add_sq_right {ℳ : Type*} [CStarAlgebra ℳ] {X Y : ℳ}
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hu : IsUnit Y) :
    IsUnit (X ^ 2 + Y ^ 2) := by
  rw [add_comm]
  exact isUnit_sq_add_sq_left hY hX hu

private lemma spectralLocalizerWith_anticomm_and_add_sq {r s m : ℕ}
    {Γ₁ : Fin r → Matrix (Fin m) (Fin m) ℂ} {Γ₂ : Fin s → Matrix (Fin m) (Fin m) ℂ}
    (hΓ : ∀ i j, Γ₁ i * Γ₂ j + Γ₂ j * Γ₁ i = 0)
    {A₁ : Fin r → 𝒜} {A₂ : Fin s → 𝒜} (hcomm : ∀ i j, Commute (A₁ i) (A₂ j))
    (lam₁ : EuclideanSpace ℝ (Fin r)) (lam₂ : EuclideanSpace ℝ (Fin s)) :
    spectralLocalizerWith Γ₁ A₁ lam₁ * spectralLocalizerWith Γ₂ A₂ lam₂ +
      spectralLocalizerWith Γ₂ A₂ lam₂ * spectralLocalizerWith Γ₁ A₁ lam₁ = 0 ∧
    (spectralLocalizerWith Γ₁ A₁ lam₁ + spectralLocalizerWith Γ₂ A₂ lam₂) ^ 2 =
      spectralLocalizerWith Γ₁ A₁ lam₁ ^ 2 + spectralLocalizerWith Γ₂ A₂ lam₂ ^ 2 := by
  have hanti : spectralLocalizerWith Γ₁ A₁ lam₁ * spectralLocalizerWith Γ₂ A₂ lam₂ +
      spectralLocalizerWith Γ₂ A₂ lam₂ * spectralLocalizerWith Γ₁ A₁ lam₁ = 0 := by
    rw [spectralLocalizerWith_def, spectralLocalizerWith_def, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i ↦ cstarTensorMatrix (A₂ j - algebraMap ℝ 𝒜 (lam₂.ofLp j)) (Γ₂ j) *
        cstarTensorMatrix (A₁ i - algebraMap ℝ 𝒜 (lam₁.ofLp i)) (Γ₁ i)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hc1 : Commute (A₁ i) (algebraMap ℝ 𝒜 (lam₂.ofLp j)) := (Algebra.commutes _ _).symm
    have hc2 : Commute (algebraMap ℝ 𝒜 (lam₁.ofLp i)) (A₂ j) := Algebra.commutes _ _
    have hc3 : Commute (algebraMap ℝ 𝒜 (lam₁.ofLp i)) (algebraMap ℝ 𝒜 (lam₂.ofLp j)) :=
      Algebra.commutes _ _
    have hc : Commute (A₁ i - algebraMap ℝ 𝒜 (lam₁.ofLp i))
        (A₂ j - algebraMap ℝ 𝒜 (lam₂.ofLp j)) :=
      ((hcomm i j).sub_right hc1).sub_left (hc2.sub_right hc3)
    rw [cstarTensorMatrix_mul, cstarTensorMatrix_mul, ← hc.eq, ← cstarTensorMatrix_add_right,
      hΓ i j, cstarTensorMatrix_zero_right]
  refine ⟨hanti, ?_⟩
  calc (spectralLocalizerWith Γ₁ A₁ lam₁ + spectralLocalizerWith Γ₂ A₂ lam₂) ^ 2
      = spectralLocalizerWith Γ₁ A₁ lam₁ ^ 2 +
          (spectralLocalizerWith Γ₁ A₁ lam₁ * spectralLocalizerWith Γ₂ A₂ lam₂ +
            spectralLocalizerWith Γ₂ A₂ lam₂ * spectralLocalizerWith Γ₁ A₁ lam₁) +
          spectralLocalizerWith Γ₂ A₂ lam₂ ^ 2 := by
          simp only [sq, add_mul, mul_add]; abel
    _ = spectralLocalizerWith Γ₁ A₁ lam₁ ^ 2 + spectralLocalizerWith Γ₂ A₂ lam₂ ^ 2 := by
          rw [hanti, add_zero]

/-- Prefix projection $\mathbb{R}^{r + s} \to \mathbb{R}^r$ onto the first $r$ coordinates. -/
def euclidCastAdd (r s : ℕ) (lam : EuclideanSpace ℝ (Fin (r + s))) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i ↦ lam.ofLp (Fin.castAdd s i)

theorem euclidCastAdd_def (r s : ℕ) (lam : EuclideanSpace ℝ (Fin (r + s))) :
    euclidCastAdd r s lam = WithLp.toLp 2 fun i ↦ lam.ofLp (Fin.castAdd s i) := by rfl

@[simp, grind =]
theorem euclidCastAdd_ofLp (r s : ℕ) (lam : EuclideanSpace ℝ (Fin (r + s))) (i : Fin r) :
    (euclidCastAdd r s lam).ofLp i = lam.ofLp (Fin.castAdd s i) := by rfl

/-- Suffix projection $\mathbb{R}^{r + s} \to \mathbb{R}^s$ onto the last $s$ coordinates. -/
def euclidNatAdd (r s : ℕ) (lam : EuclideanSpace ℝ (Fin (r + s))) :
    EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 fun i ↦ lam.ofLp (Fin.natAdd r i)

theorem euclidNatAdd_def (r s : ℕ) (lam : EuclideanSpace ℝ (Fin (r + s))) :
    euclidNatAdd r s lam = WithLp.toLp 2 fun i ↦ lam.ofLp (Fin.natAdd r i) := by rfl

@[simp, grind =]
theorem euclidNatAdd_ofLp (r s : ℕ) (lam : EuclideanSpace ℝ (Fin (r + s))) (i : Fin s) :
    (euclidNatAdd r s lam).ofLp i = lam.ofLp (Fin.natAdd r i) := by rfl

/-- Localizer square-sum identity for `Fin.append A₁ A₂` when every entry of $A_1$ commutes with
every entry of $A_2$. -/
theorem spectralLocalizer_append_sq {r s : ℕ} {A₁ : Fin r → 𝒜} {A₂ : Fin s → 𝒜}
    (hcomm : ∀ i j, Commute (A₁ i) (A₂ j)) (lam : EuclideanSpace ℝ (Fin (r + s))) :
    spectralLocalizer (Fin.append A₁ A₂) lam ^ 2 =
      spectralLocalizerWith (stdGamma (r + s) ∘ Fin.castAdd s) A₁ (euclidCastAdd r s lam) ^ 2 +
        spectralLocalizerWith (stdGamma (r + s) ∘ Fin.natAdd r) A₂ (euclidNatAdd r s lam) ^ 2 := by
  have hsplit : spectralLocalizer (Fin.append A₁ A₂) lam =
      spectralLocalizerWith (stdGamma (r + s) ∘ Fin.castAdd s) A₁ (euclidCastAdd r s lam) +
        spectralLocalizerWith (stdGamma (r + s) ∘ Fin.natAdd r) A₂ (euclidNatAdd r s lam) := by
    rw [spectralLocalizer_def, spectralLocalizerWith_def, Fin.sum_univ_add,
      spectralLocalizerWith_def, spectralLocalizerWith_def]
    simp [Fin.append_left, Fin.append_right]
  have hΓ : ∀ i : Fin r, ∀ j : Fin s,
      stdGamma (r + s) (Fin.castAdd s i) * stdGamma (r + s) (Fin.natAdd r j) +
        stdGamma (r + s) (Fin.natAdd r j) * stdGamma (r + s) (Fin.castAdd s i) = 0 :=
    fun i j ↦ (isCliffordRep_stdGamma (r + s)).anticomm_add_eq_zero
      (Fin.ne_of_lt (by change i.val < r + j.val; omega))
  rw [hsplit]
  exact (spectralLocalizerWith_anticomm_and_add_sq hΓ hcomm _ _).2

/-- Block-commuting product inclusion for `Fin.append A₁ A₂`: if $A_1 : \mathrm{Fin}\,r \to
\mathcal{A}$ and $A_2 : \mathrm{Fin}\,s \to \mathcal{A}$ consist of self-adjoint elements and every
$A_{1,i}$ commutes with every $A_{2,j}$, then $\Lambda(A_1, A_2) \subseteq \Lambda(A_1) \times
\Lambda(A_2)$. -/
theorem mem_cliffordSpectrum_append_imp {r s : ℕ} {A₁ : Fin r → 𝒜} {A₂ : Fin s → 𝒜}
    (hA₁ : ∀ i, IsSelfAdjoint (A₁ i)) (hA₂ : ∀ j, IsSelfAdjoint (A₂ j))
    (hcomm : ∀ i j, Commute (A₁ i) (A₂ j)) {lam : EuclideanSpace ℝ (Fin (r + s))}
    (hlam : lam ∈ cliffordSpectrum (Fin.append A₁ A₂)) :
    euclidCastAdd r s lam ∈ cliffordSpectrum A₁ ∧
      euclidNatAdd r s lam ∈ cliffordSpectrum A₂ := by
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  let Γ₁ := stdGamma (r + s) ∘ Fin.castAdd s
  let Γ₂ := stdGamma (r + s) ∘ Fin.natAdd r
  have hΓ₁ : IsCliffordRep Γ₁ :=
    (isCliffordRep_stdGamma (r + s)).comp_of_injective (Fin.castAdd_injective r s)
  have hΓ₂ : IsCliffordRep Γ₂ :=
    (isCliffordRep_stdGamma (r + s)).comp_of_injective (Fin.natAdd_injective s r)
  let L₁ := spectralLocalizerWith Γ₁ A₁ (euclidCastAdd r s lam)
  let L₂ := spectralLocalizerWith Γ₂ A₂ (euclidNatAdd r s lam)
  have hL₁_sa : IsSelfAdjoint L₁ := isSelfAdjoint_spectralLocalizerWith hΓ₁.isSelfAdjoint hA₁ _
  have hL₂_sa : IsSelfAdjoint L₂ := isSelfAdjoint_spectralLocalizerWith hΓ₂.isSelfAdjoint hA₂ _
  have hsq : spectralLocalizer (Fin.append A₁ A₂) lam ^ 2 = L₁ ^ 2 + L₂ ^ 2 :=
    spectralLocalizer_append_sq hcomm lam
  rw [mem_cliffordSpectrum_iff] at hlam
  refine ⟨?_, ?_⟩
  · rw [mem_cliffordSpectrum_iff_not_isUnit_spectralLocalizerWith hΓ₁]
    intro hu₁
    have hu_sq : IsUnit (spectralLocalizer (Fin.append A₁ A₂) lam ^ 2) := by
      rw [hsq]; exact isUnit_sq_add_sq_left hL₁_sa hL₂_sa hu₁
    exact hlam ((isUnit_pow_iff (by decide : 2 ≠ 0)).mp hu_sq)
  · rw [mem_cliffordSpectrum_iff_not_isUnit_spectralLocalizerWith hΓ₂]
    intro hu₂
    have hu_sq : IsUnit (spectralLocalizer (Fin.append A₁ A₂) lam ^ 2) := by
      rw [hsq]; exact isUnit_sq_add_sq_right hL₁_sa hL₂_sa hu₂
    exact hlam ((isUnit_pow_iff (by decide : 2 ≠ 0)).mp hu_sq)

/-- Pythagorean lower bound on the Clifford pseudospectrum of a block-commuting tuple
`Fin.append A₁ A₂`:
$\mu_{\boldsymbol{\lambda}_1}^{\mathrm{C}}(A_1)^2 +
\mu_{\boldsymbol{\lambda}_2}^{\mathrm{C}}(A_2)^2 \le
\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(A_1, A_2)^2$. -/
theorem sq_cliffordPseudospectrum_add_le_append {r s : ℕ} {A₁ : Fin r → 𝒜} {A₂ : Fin s → 𝒜}
    (hA₁ : ∀ i, IsSelfAdjoint (A₁ i)) (hA₂ : ∀ j, IsSelfAdjoint (A₂ j))
    (hcomm : ∀ i j, Commute (A₁ i) (A₂ j)) (lam : EuclideanSpace ℝ (Fin (r + s))) :
    cliffordPseudospectrum A₁ (euclidCastAdd r s lam) ^ 2 +
      cliffordPseudospectrum A₂ (euclidNatAdd r s lam) ^ 2 ≤
        cliffordPseudospectrum (Fin.append A₁ A₂) lam ^ 2 := by
  rcases subsingleton_or_nontrivial 𝒜 with hsub | hnt
  · have hzero {k : ℕ} (B : Fin k → 𝒜) (mu : EuclideanSpace ℝ (Fin k)) :
        cliffordPseudospectrum B mu = 0 := by
      have hemp : spectrum ℂ (spectralLocalizer B mu) = ∅ := by
        ext z; rw [spectrum.mem_iff]; simp only [Set.mem_empty_iff_false, iff_false, not_not]
        exact Subsingleton.elim
          (algebraMap ℂ _ z - spectralLocalizer B mu) 1 ▸ isUnit_one
      rw [cliffordPseudospectrum_eq_sInf, hemp, Set.image_empty, Real.sInf_empty]
    simp [hzero]
  · obtain ⟨H, _, _, _, π, hπ⟩ := CStarAlgebra.exists_unital_isometric_starAlgHom 𝒜
    have hntH : Nontrivial H := by
      by_contra hsubH; rw [not_nontrivial_iff_subsingleton] at hsubH
      have h01 : (0 : 𝒜) = 1 := hπ.injective (Subsingleton.elim (π 0) (π 1))
      exact zero_ne_one h01
    let m := 2 ^ ((r + s) / 2)
    let K := PiLp 2 (fun _ : Fin m ↦ H)
    have hntK : Nontrivial K := by
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
      refine ⟨piLpSingle (Fin m) 0 v₀, 0, fun h ↦ hv₀ ?_⟩
      have h0 := congr_arg (fun f : K ↦ f 0) h
      simpa [piLpSingle_apply] using h0
    let B₁ : Fin r → H →L[ℂ] H := π ∘ A₁
    let B₂ : Fin s → H →L[ℂ] H := π ∘ A₂
    have hB₁ : ∀ i, IsSelfAdjoint (B₁ i) := fun i ↦ (hA₁ i).map π
    have hB₂ : ∀ j, IsSelfAdjoint (B₂ j) := fun j ↦ (hA₂ j).map π
    have hB_app : ∀ k, IsSelfAdjoint (Fin.append B₁ B₂ k) :=
      Fin.addCases (fun i ↦ by simpa using hB₁ i) (fun j ↦ by simpa using hB₂ j)
    have hBcomm : ∀ i j, Commute (B₁ i) (B₂ j) := fun i j ↦ (hcomm i j).map π
    have happ_eq : π ∘ Fin.append A₁ A₂ = Fin.append B₁ B₂ := by
      ext k
      exact Fin.addCases (fun i ↦ by simp [B₁]) (fun j ↦ by simp [B₂]) k
    rw [← cliffordPseudospectrum_comp_of_injective hπ.injective A₁,
      ← cliffordPseudospectrum_comp_of_injective hπ.injective A₂,
      ← cliffordPseudospectrum_comp_of_injective hπ.injective (Fin.append A₁ A₂), happ_eq]
    let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder (H →L[ℂ] H)
    let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing (H →L[ℂ] H)
    let Γ₁ := stdGamma (r + s) ∘ Fin.castAdd s
    let Γ₂ := stdGamma (r + s) ∘ Fin.natAdd r
    have hΓ₁ : IsCliffordRep Γ₁ :=
      (isCliffordRep_stdGamma (r + s)).comp_of_injective (Fin.castAdd_injective r s)
    have hΓ₂ : IsCliffordRep Γ₂ :=
      (isCliffordRep_stdGamma (r + s)).comp_of_injective (Fin.natAdd_injective s r)
    let L := spectralLocalizer (Fin.append B₁ B₂) lam
    let L₁ := spectralLocalizerWith Γ₁ B₁ (euclidCastAdd r s lam)
    let L₂ := spectralLocalizerWith Γ₂ B₂ (euclidNatAdd r s lam)
    let e := piLpStarAlgEquiv (H := H) (n := Fin m)
    let T : K →L[ℂ] K := e L
    let T₁ : K →L[ℂ] K := e L₁
    let T₂ : K →L[ℂ] K := e L₂
    have hT_sa : IsSelfAdjoint T := (isSelfAdjoint_spectralLocalizer hB_app lam).map e
    have hT₁_sa : IsSelfAdjoint T₁ :=
      (isSelfAdjoint_spectralLocalizerWith hΓ₁.isSelfAdjoint hB₁ _).map e
    have hT₂_sa : IsSelfAdjoint T₂ :=
      (isSelfAdjoint_spectralLocalizerWith hΓ₂.isSelfAdjoint hB₂ _).map e
    have : IsStarNormal T := hT_sa.isStarNormal
    have : IsStarNormal T₁ := hT₁_sa.isStarNormal
    have : IsStarNormal T₂ := hT₂_sa.isStarNormal
    have hT_sq : T ^ 2 = T₁ ^ 2 + T₂ ^ 2 := by
      change e L ^ 2 = e L₁ ^ 2 + e L₂ ^ 2
      rw [← map_pow, ← map_pow, ← map_pow, ← map_add, spectralLocalizer_append_sq hBcomm lam]
    have hc₁ : cliffordPseudospectrum B₁ (euclidCastAdd r s lam) = minSingularValue T₁ := by
      rw [← cstarMinSingularValue_spectralLocalizerWith_eq hΓ₁ B₁,
        ← cstarMinSingularValue_map_equiv e L₁,
        cstarMinSingularValue_eq_minSingularValue]
    have hc₂ : cliffordPseudospectrum B₂ (euclidNatAdd r s lam) = minSingularValue T₂ := by
      rw [← cstarMinSingularValue_spectralLocalizerWith_eq hΓ₂ B₂,
        ← cstarMinSingularValue_map_equiv e L₂,
        cstarMinSingularValue_eq_minSingularValue]
    have hc : cliffordPseudospectrum (Fin.append B₁ B₂) lam = minSingularValue T := by
      rw [cliffordPseudospectrum_eq_minSingularValue_operatorLocalizer hB_app lam,
        operatorLocalizer_def]
    rw [hc₁, hc₂, hc]
    have hpyth (w : K) : ‖T w‖ ^ 2 = ‖T₁ w‖ ^ 2 + ‖T₂ w‖ ^ 2 := by
      have hnorm_self {S : K →L[ℂ] K} (hS : IsSelfAdjoint S) :
          ((‖S w‖ ^ 2 : ℝ) : ℂ) = ⟪w, (S ^ 2) w⟫_ℂ := by
        have hadj : S.adjoint = S := by rw [← ContinuousLinearMap.star_eq_adjoint, hS.star_eq]
        calc ((‖S w‖ ^ 2 : ℝ) : ℂ)
            = ⟪S w, S w⟫_ℂ := by
                rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
          _ = ⟪w, S.adjoint (S w)⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right S w (S w)).symm
          _ = ⟪w, (S ^ 2) w⟫_ℂ := by rw [hadj, sq, ContinuousLinearMap.mul_def]; rfl
      apply Complex.ofReal_injective
      rw [Complex.ofReal_add, hnorm_self hT_sa, hnorm_self hT₁_sa, hnorm_self hT₂_sa,
        hT_sq, add_apply, inner_add_right]
    have hpt (w : K) (hw : ‖w‖ = 1) :
        minSingularValue T₁ ^ 2 + minSingularValue T₂ ^ 2 ≤ ‖T w‖ ^ 2 := by
      rw [hpyth w]
      exact add_le_add
        (pow_le_pow_left₀ (minSingularValue_nonneg T₁) (minSingularValue_le_of_norm_eq_one T₁ hw) 2)
        (pow_le_pow_left₀ (minSingularValue_nonneg T₂) (minSingularValue_le_of_norm_eq_one T₂ hw) 2)
    let c := Real.sqrt (minSingularValue T₁ ^ 2 + minSingularValue T₂ ^ 2)
    have hc_le : c ≤ minSingularValue T := by
      refine le_minSingularValue_iff.mpr fun w ↦ ?_
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let u : K := (‖w‖⁻¹ : ℂ) • w
        have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
        have hcu : c ≤ ‖T u‖ := by
          rw [← Real.sqrt_sq (norm_nonneg (T u))]
          exact Real.sqrt_le_sqrt (hpt u hu1)
        rw [show ‖T u‖ = ‖w‖⁻¹ * ‖T w‖ by simp [u, map_smul, norm_smul]] at hcu
        exact (le_inv_mul_iff₀' hpos).mp hcu
    calc minSingularValue T₁ ^ 2 + minSingularValue T₂ ^ 2
        = c ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ minSingularValue T ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc_le 2

/-- Block-commuting Clifford spectrum product inclusion on `Fin d`: if $A_1, \dots, A_d$ are
self-adjoint elements of a unital $C^*$-algebra $\mathcal{A}$, $r < d$, and $A_j$ commutes
with $A_k$ whenever $j < r \le k$, then $\Lambda(A_1, \dots, A_d) \subseteq
\Lambda(A_1, \dots, A_r) \times \Lambda(A_{r+1}, \dots, A_d)$. -/
theorem mem_cliffordSpectrum_partition_imp {d r : ℕ} {A : Fin d → 𝒜}
    (hA : ∀ j, IsSelfAdjoint (A j)) (hrd : r < d)
    (hcomm : ∀ j k : Fin d, j.val < r → r ≤ k.val → Commute (A j) (A k))
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ cliffordSpectrum A) :
    (WithLp.toLp 2 fun i : Fin r ↦ lam.ofLp ⟨i.val, by omega⟩) ∈
        cliffordSpectrum (fun i : Fin r ↦ A ⟨i.val, by omega⟩) ∧
      (WithLp.toLp 2 fun i : Fin (d - r) ↦ lam.ofLp ⟨r + i.val, by omega⟩) ∈
        cliffordSpectrum (fun i : Fin (d - r) ↦ A ⟨r + i.val, by omega⟩) := by
  let A₁ : Fin r → 𝒜 := fun i ↦ A ⟨i.val, by omega⟩
  let A₂ : Fin (d - r) → 𝒜 := fun i ↦ A ⟨r + i.val, by omega⟩
  have heq : r + (d - r) = d := Nat.add_sub_of_le hrd.le
  let e : Fin (r + (d - r)) ≃ Fin d := finCongr heq
  let lam' : EuclideanSpace ℝ (Fin (r + (d - r))) := WithLp.toLp 2 fun k ↦ lam.ofLp (e k)
  have happ : Fin.append A₁ A₂ = A ∘ e := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Fin.append_left, Function.comp_apply, A₁, e]
      congr 1
    · simp only [Fin.append_right, Function.comp_apply, A₂, e]
      congr 1
  have hmem' : lam' ∈ cliffordSpectrum (Fin.append A₁ A₂) := by
    rw [happ, mem_cliffordSpectrum_iff, spectralLocalizer_def]
    intro hu
    have hΓ' : IsCliffordRep (stdGamma d ∘ e) :=
      (isCliffordRep_stdGamma d).comp_of_injective e.injective
    have hloc : spectralLocalizerWith (stdGamma d ∘ e) (A ∘ e) lam' =
        spectralLocalizer A lam := by
      rw [spectralLocalizer_def, spectralLocalizerWith_def, spectralLocalizerWith_def]
      exact Equiv.sum_comp e fun j ↦ cstarTensorMatrix (A j - algebraMap ℝ 𝒜 (lam.ofLp j))
        (stdGamma d j)
    have hu' : IsUnit (spectralLocalizerWith (stdGamma d ∘ e) (A ∘ e) lam') :=
      (isUnit_spectralLocalizerWith_iff (isCliffordRep_stdGamma (r + (d - r))) hΓ'
        (A ∘ e) lam').mp hu
    exact mem_cliffordSpectrum_iff.mp hlam (hloc ▸ hu')
  have hres := mem_cliffordSpectrum_append_imp
    (fun i ↦ hA ⟨i.val, by omega⟩) (fun j ↦ hA ⟨r + j.val, by omega⟩)
    (fun i j ↦ hcomm ⟨i.val, by omega⟩ ⟨r + j.val, by omega⟩ i.isLt (Nat.le_add_right r j.val))
    hmem'
  have hl1 : euclidCastAdd r (d - r) lam' =
      WithLp.toLp 2 fun i : Fin r ↦ lam.ofLp ⟨i.val, by omega⟩ := by ext i; rfl
  have hl2 : euclidNatAdd r (d - r) lam' =
      WithLp.toLp 2 fun i : Fin (d - r) ↦ lam.ofLp ⟨r + i.val, by omega⟩ := by ext i; rfl
  rwa [hl1, hl2] at hres

/-- Localizer square formula when the last coordinate is a real scalar multiple of the identity:
$L_{\boldsymbol{\lambda}}(A_1, \dots, A_d, \alpha I)^2 =
L_{(\lambda_1, \dots, \lambda_d)}^{\Gamma'}(A_1, \dots, A_d)^2 + (\alpha - \lambda_{d+1})^2 I$. -/
theorem spectralLocalizer_snoc_algebraMap_sq {d : ℕ} (A : Fin d → 𝒜) (α : ℝ)
    (lam : EuclideanSpace ℝ (Fin (d + 1))) :
    spectralLocalizer (Fin.snoc A (algebraMap ℝ 𝒜 α)) lam ^ 2 =
      spectralLocalizerWith (stdGamma (d + 1) ∘ Fin.castSucc) A
          (WithLp.toLp 2 fun i : Fin d ↦ lam.ofLp (Fin.castSucc i)) ^ 2 +
        cstarTensorMatrix (algebraMap ℝ 𝒜 ((α - lam.ofLp (Fin.last d)) ^ 2)) 1 := by
  let lam₀ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i : Fin d ↦ lam.ofLp (Fin.castSucc i)
  let lam₁ : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 fun _ : Fin 1 ↦ lam.ofLp (Fin.last d)
  let A₂ : Fin 1 → 𝒜 := fun _ ↦ algebraMap ℝ 𝒜 α
  have hlast_eq : Fin.last d = Fin.natAdd d (0 : Fin 1) := Fin.ext (Nat.add_zero d).symm
  have hsnoc : Fin.snoc A (algebraMap ℝ 𝒜 α) = Fin.append A A₂ := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [Fin.snoc_last, hlast_eq, Fin.append_right]
    · rw [Fin.snoc_castSucc]
      have hcast : Fin.castSucc i = Fin.castAdd 1 i := rfl
      rw [hcast, Fin.append_left]
  rw [hsnoc, spectralLocalizer_append_sq (fun i _ ↦ (Algebra.commutes _ (A i)).symm)]
  have hl₀ : euclidCastAdd d 1 lam = lam₀ := by ext i; rfl
  have hl₁ : euclidNatAdd d 1 lam = lam₁ := by
    ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl
  rw [hl₀, hl₁]
  congr 1
  rw [spectralLocalizerWith_def, Fintype.sum_unique, sq, cstarTensorMatrix_mul]
  change cstarTensorMatrix
      ((algebraMap ℝ 𝒜 α - algebraMap ℝ 𝒜 (lam.ofLp (Fin.last d))) *
        (algebraMap ℝ 𝒜 α - algebraMap ℝ 𝒜 (lam.ofLp (Fin.last d))))
      (stdGamma (d + 1) (Fin.natAdd d 0) * stdGamma (d + 1) (Fin.natAdd d 0)) = _
  rw [(isCliffordRep_stdGamma (d + 1)).mul_self _, ← sq, ← map_sub, ← map_pow]

/-- Exact Clifford spectrum product formula when the last coordinate is a real scalar $\alpha I$:
$\Lambda(A_1, \dots, A_d, \alpha I) = \Lambda(A_1, \dots, A_d) \times \{\alpha\}$. -/
theorem mem_cliffordSpectrum_snoc_algebraMap_iff {d : ℕ} {A : Fin d → 𝒜}
    (hA : ∀ j, IsSelfAdjoint (A j)) (α : ℝ) (lam : EuclideanSpace ℝ (Fin (d + 1))) :
    lam ∈ cliffordSpectrum (Fin.snoc A (algebraMap ℝ 𝒜 α)) ↔
      (WithLp.toLp 2 fun i : Fin d ↦ lam.ofLp (Fin.castSucc i)) ∈ cliffordSpectrum A ∧
        lam.ofLp (Fin.last d) = α := by
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  let lam₀ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i : Fin d ↦ lam.ofLp (Fin.castSucc i)
  let Γ₁ := stdGamma (d + 1) ∘ Fin.castSucc
  have hΓ₁ : IsCliffordRep Γ₁ :=
    (isCliffordRep_stdGamma (d + 1)).comp_of_injective (Fin.castSucc_injective d)
  have hwhen_eq (heq : lam.ofLp (Fin.last d) = α) :
      spectralLocalizer (Fin.snoc A (algebraMap ℝ 𝒜 α)) lam =
        spectralLocalizerWith Γ₁ A lam₀ := by
    rw [spectralLocalizer_def, spectralLocalizerWith_def, Fin.sum_univ_castSucc,
      Fin.snoc_last, heq, sub_self, cstarTensorMatrix_zero_left, add_zero,
      spectralLocalizerWith_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Γ₁, lam₀]
  rcases subsingleton_or_nontrivial 𝒜 with hsub | hnt
  · rw [mem_cliffordSpectrum_iff, mem_cliffordSpectrum_iff]
    have hu1 : IsUnit (spectralLocalizer (Fin.snoc A (algebraMap ℝ 𝒜 α)) lam) :=
      Subsingleton.elim (spectralLocalizer (Fin.snoc A (algebraMap ℝ 𝒜 α)) lam) 1 ▸ isUnit_one
    have hu2 : IsUnit (spectralLocalizer A lam₀) :=
      Subsingleton.elim (spectralLocalizer A lam₀) 1 ▸ isUnit_one
    exact ⟨fun h ↦ False.elim (h hu1), fun h ↦ False.elim (h.1 hu2)⟩
  · constructor
    · intro hlam
      have hlast : lam.ofLp (Fin.last d) = α := by
        by_contra hne
        have hc_ne : ((α - lam.ofLp (Fin.last d) : ℝ) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero]; exact sub_ne_zero.mpr (Ne.symm hne)
        let L₁ := spectralLocalizerWith Γ₁ A lam₀
        let L₂ := cstarTensorMatrix
          (algebraMap ℝ 𝒜 α - algebraMap ℝ 𝒜 (lam.ofLp (Fin.last d)))
          (stdGamma (d + 1) (Fin.last d))
        have hL₁_sa : IsSelfAdjoint L₁ :=
          isSelfAdjoint_spectralLocalizerWith hΓ₁.isSelfAdjoint hA lam₀
        have hreal_sa (t : ℝ) : IsSelfAdjoint (algebraMap ℝ 𝒜 t) := by
          rw [IsScalarTower.algebraMap_apply ℝ ℂ 𝒜, Complex.coe_algebraMap,
            Algebra.algebraMap_eq_smul_one, IsSelfAdjoint, star_smul, Complex.star_def,
            Complex.conj_ofReal, star_one]
        have hL₂_sa : IsSelfAdjoint L₂ :=
          isSelfAdjoint_cstarTensorMatrix ((hreal_sa α).sub (hreal_sa _))
            ((isCliffordRep_stdGamma (d + 1)).isSelfAdjoint (Fin.last d))
        have hL₂_sq : L₂ ^ 2 =
            cstarTensorMatrix (algebraMap ℝ 𝒜 ((α - lam.ofLp (Fin.last d)) ^ 2)) 1 := by
          rw [sq, cstarTensorMatrix_mul, (isCliffordRep_stdGamma (d + 1)).mul_self _,
            ← sq, ← map_sub, ← map_pow]
        have hu_L₂ : IsUnit L₂ := by
          rw [← isUnit_pow_iff (by decide : 2 ≠ 0), hL₂_sq, isUnit_cstarTensorMatrix_one_iff,
            IsScalarTower.algebraMap_apply ℝ ℂ 𝒜, Complex.coe_algebraMap, Complex.ofReal_pow]
          exact ((Ne.isUnit (pow_ne_zero 2 hc_ne)).map (algebraMap ℂ 𝒜))
        have hsq : spectralLocalizer (Fin.snoc A (algebraMap ℝ 𝒜 α)) lam ^ 2 =
            L₁ ^ 2 + L₂ ^ 2 := by
          rw [spectralLocalizer_snoc_algebraMap_sq, hL₂_sq]
        have hu_sq : IsUnit (spectralLocalizer (Fin.snoc A (algebraMap ℝ 𝒜 α)) lam ^ 2) := by
          rw [hsq]; exact isUnit_sq_add_sq_right hL₁_sa hL₂_sa hu_L₂
        exact mem_cliffordSpectrum_iff.mp hlam ((isUnit_pow_iff (by decide : 2 ≠ 0)).mp hu_sq)
      refine ⟨?_, hlast⟩
      rw [mem_cliffordSpectrum_iff_not_isUnit_spectralLocalizerWith hΓ₁, ← hwhen_eq hlast]
      exact mem_cliffordSpectrum_iff.mp hlam
    · rintro ⟨hlam₀, hlast⟩
      rw [mem_cliffordSpectrum_iff, hwhen_eq hlast]
      exact (mem_cliffordSpectrum_iff_not_isUnit_spectralLocalizerWith hΓ₁ A lam₀).mp hlam₀

/-- Exact Clifford spectrum product formula when the first coordinate is a real scalar $\alpha I$:
$\Lambda(\alpha I, A_1, \dots, A_d) = \{\alpha\} \times \Lambda(A_1, \dots, A_d)$. -/
theorem mem_cliffordSpectrum_cons_algebraMap_iff {d : ℕ} {A : Fin d → 𝒜}
    (hA : ∀ j, IsSelfAdjoint (A j)) (α : ℝ) (lam : EuclideanSpace ℝ (Fin (d + 1))) :
    lam ∈ cliffordSpectrum (Fin.cons (algebraMap ℝ 𝒜 α) A) ↔
      lam.ofLp 0 = α ∧
        (WithLp.toLp 2 fun i : Fin d ↦ lam.ofLp (Fin.succ i)) ∈ cliffordSpectrum A := by
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  let lam_tail : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i : Fin d ↦ lam.ofLp (Fin.succ i)
  let Γ₂ := stdGamma (d + 1) ∘ Fin.succ
  have hΓ₂ : IsCliffordRep Γ₂ :=
    (isCliffordRep_stdGamma (d + 1)).comp_of_injective (Fin.succ_injective d)
  have hwhen_eq (heq : lam.ofLp 0 = α) :
      spectralLocalizer (Fin.cons (algebraMap ℝ 𝒜 α) A) lam =
        spectralLocalizerWith Γ₂ A lam_tail := by
    rw [spectralLocalizer_def, spectralLocalizerWith_def, Fin.sum_univ_succ,
      Fin.cons_zero, heq, sub_self, cstarTensorMatrix_zero_left, zero_add,
      spectralLocalizerWith_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Γ₂, lam_tail]
  rcases subsingleton_or_nontrivial 𝒜 with hsub | hnt
  · rw [mem_cliffordSpectrum_iff, mem_cliffordSpectrum_iff]
    have hu1 : IsUnit (spectralLocalizer (Fin.cons (algebraMap ℝ 𝒜 α) A) lam) :=
      Subsingleton.elim (spectralLocalizer (Fin.cons (algebraMap ℝ 𝒜 α) A) lam) 1 ▸ isUnit_one
    have hu2 : IsUnit (spectralLocalizer A lam_tail) :=
      Subsingleton.elim (spectralLocalizer A lam_tail) 1 ▸ isUnit_one
    exact ⟨fun h ↦ False.elim (h hu1), fun h ↦ False.elim (h.2 hu2)⟩
  · constructor
    · intro hlam
      have hfirst : lam.ofLp 0 = α := by
        by_contra hne
        have hc_ne : ((α - lam.ofLp 0 : ℝ) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero]; exact sub_ne_zero.mpr (Ne.symm hne)
        let A₀ : Fin 1 → 𝒜 := fun _ ↦ algebraMap ℝ 𝒜 α
        let lam₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ lam.ofLp 0
        let Γ₀ : Fin 1 → Matrix (Fin (2 ^ ((d + 1) / 2))) (Fin (2 ^ ((d + 1) / 2))) ℂ :=
          fun _ ↦ stdGamma (d + 1) 0
        let L₀ := spectralLocalizerWith Γ₀ A₀ lam₀
        let L₂ := spectralLocalizerWith Γ₂ A lam_tail
        have hreal_sa (t : ℝ) : IsSelfAdjoint (algebraMap ℝ 𝒜 t) := by
          rw [IsScalarTower.algebraMap_apply ℝ ℂ 𝒜, Complex.coe_algebraMap,
            Algebra.algebraMap_eq_smul_one, IsSelfAdjoint, star_smul, Complex.star_def,
            Complex.conj_ofReal, star_one]
        have hL₀_sa : IsSelfAdjoint L₀ :=
          isSelfAdjoint_spectralLocalizerWith
            (fun _ ↦ (isCliffordRep_stdGamma (d + 1)).isSelfAdjoint 0)
            (fun _ ↦ hreal_sa α) lam₀
        have hL₂_sa : IsSelfAdjoint L₂ :=
          isSelfAdjoint_spectralLocalizerWith hΓ₂.isSelfAdjoint hA lam_tail
        have hsplit : spectralLocalizer (Fin.cons (algebraMap ℝ 𝒜 α) A) lam = L₀ + L₂ := by
          simp only [L₀, L₂, spectralLocalizer_def, spectralLocalizerWith_def,
            Fin.sum_univ_succ, Fintype.sum_unique, A₀, lam₀, Γ₀, Γ₂, lam_tail,
            Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
        have hΓ_anti : ∀ i : Fin 1, ∀ j : Fin d, Γ₀ i * Γ₂ j + Γ₂ j * Γ₀ i = 0 :=
          fun _ j ↦ (isCliffordRep_stdGamma (d + 1)).anticomm_add_eq_zero
            (Fin.succ_ne_zero j).symm
        have hsq : spectralLocalizer (Fin.cons (algebraMap ℝ 𝒜 α) A) lam ^ 2 =
            L₀ ^ 2 + L₂ ^ 2 := by
          rw [hsplit]
          exact (spectralLocalizerWith_anticomm_and_add_sq hΓ_anti
            (fun _ j ↦ Algebra.commutes _ (A j)) lam₀ lam_tail).2
        have hL₀_sq : L₀ ^ 2 =
            cstarTensorMatrix (algebraMap ℝ 𝒜 ((α - lam.ofLp 0) ^ 2)) 1 := by
          have hL₀_eq : L₀ = cstarTensorMatrix
              (algebraMap ℝ 𝒜 α - algebraMap ℝ 𝒜 (lam.ofLp 0)) (stdGamma (d + 1) 0) := by
            simp [L₀, spectralLocalizerWith_def, A₀, lam₀, Γ₀]
          rw [hL₀_eq, sq, cstarTensorMatrix_mul, (isCliffordRep_stdGamma (d + 1)).mul_self 0,
            ← sq, ← map_sub, ← map_pow]
        have hu_L₀ : IsUnit L₀ := by
          rw [← isUnit_pow_iff (by decide : 2 ≠ 0), hL₀_sq, isUnit_cstarTensorMatrix_one_iff,
            IsScalarTower.algebraMap_apply ℝ ℂ 𝒜, Complex.coe_algebraMap, Complex.ofReal_pow]
          exact ((Ne.isUnit (pow_ne_zero 2 hc_ne)).map (algebraMap ℂ 𝒜))
        have hu_sq : IsUnit (spectralLocalizer (Fin.cons (algebraMap ℝ 𝒜 α) A) lam ^ 2) := by
          rw [hsq]; exact isUnit_sq_add_sq_left hL₀_sa hL₂_sa hu_L₀
        exact mem_cliffordSpectrum_iff.mp hlam ((isUnit_pow_iff (by decide : 2 ≠ 0)).mp hu_sq)
      refine ⟨hfirst, ?_⟩
      rw [mem_cliffordSpectrum_iff_not_isUnit_spectralLocalizerWith hΓ₂, ← hwhen_eq hfirst]
      exact mem_cliffordSpectrum_iff.mp hlam
    · rintro ⟨hfirst, htail⟩
      rw [mem_cliffordSpectrum_iff, hwhen_eq hfirst]
      exact (mem_cliffordSpectrum_iff_not_isUnit_spectralLocalizerWith hΓ₂ A lam_tail).mp htail

/-- Three-coordinate Clifford spectrum formula when the first entry is scalar: for self-adjoint
$A_2, A_3 \in \mathcal{A}$ and $\alpha \in \mathbb{R}$,
$\boldsymbol{\lambda} \in \Lambda(\alpha I, A_2, A_3)$ if and only if $\lambda_0 = \alpha$ and
$\lambda_1 + i \lambda_2 \in \sigma_{\mathbb{C}}(A_2 + i A_3)$. -/
theorem mem_cliffordSpectrum_scalar_pair_iff {A₂ A₃ : 𝒜}
    (hA₂ : IsSelfAdjoint A₂) (hA₃ : IsSelfAdjoint A₃) (α : ℝ)
    (lam : EuclideanSpace ℝ (Fin 3)) :
    lam ∈ cliffordSpectrum ![algebraMap ℝ 𝒜 α, A₂, A₃] ↔
      lam.ofLp 0 = α ∧
        (lam.ofLp 1 : ℂ) + Complex.I * (lam.ofLp 2 : ℂ) ∈ spectrum ℂ (A₂ + Complex.I • A₃) := by
  have hcons : (![algebraMap ℝ 𝒜 α, A₂, A₃] : Fin 3 → 𝒜) =
      Fin.cons (algebraMap ℝ 𝒜 α) ![A₂, A₃] := by
    ext j; fin_cases j <;> rfl
  have hpair : ∀ j : Fin 2, IsSelfAdjoint (![A₂, A₃] j) := fun j ↦ by
    fin_cases j <;> assumption
  rw [hcons, mem_cliffordSpectrum_cons_algebraMap_iff hpair α lam,
    mem_cliffordSpectrum_two_iff hpair]
  rfl

private lemma map_algebraMap_real {ℬ : Type*} [CStarAlgebra ℬ]
    (φ : 𝒜 →⋆ₐ[ℂ] ℬ) (α : ℝ) :
    φ (algebraMap ℝ 𝒜 α) = algebraMap ℝ ℬ α := by
  rw [IsScalarTower.algebraMap_apply ℝ ℂ 𝒜, IsScalarTower.algebraMap_apply ℝ ℂ ℬ,
    AlgHomClass.commutes]

/-- Hilbert-space essential Clifford spectrum product formula when the last coordinate is a real
scalar $\alpha I$:
$\Lambda^{\mathrm{e}}(A_1, \dots, A_d, \alpha I) = \Lambda^{\mathrm{e}}(A_1, \dots, A_d) \times
\{\alpha\}$. -/
theorem mem_essentialCliffordSpectrum_snoc_algebraMap_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {d : ℕ} {A : Fin d → H →L[ℂ] H}
    (hA : ∀ j, IsSelfAdjoint (A j)) (α : ℝ) (lam : EuclideanSpace ℝ (Fin (d + 1))) :
    lam ∈ essentialCliffordSpectrum
        (Fin.snoc (α := fun _ ↦ H →L[ℂ] H) A (algebraMap ℝ (H →L[ℂ] H) α)) ↔
      (WithLp.toLp 2 fun i : Fin d ↦ lam.ofLp (Fin.castSucc i)) ∈ essentialCliffordSpectrum A ∧
        lam.ofLp (Fin.last d) = α := by
  open ContinuousLinearMap in
  have hAc : ∀ j, IsSelfAdjoint (calkinMk ℂ H (A j)) := fun j ↦
    calkinStarAlgHom_apply (A j) ▸ (hA j).map (calkinStarAlgHom H)
  open ContinuousLinearMap in
  rw [essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk,
    essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk,
    ← mem_cliffordSpectrum_snoc_algebraMap_iff hAc α lam]
  suffices hsnoc : (fun k ↦ calkinMk ℂ H
      (Fin.snoc (α := fun _ ↦ H →L[ℂ] H) A (algebraMap ℝ (H →L[ℂ] H) α) k)) =
      Fin.snoc (α := fun _ ↦ CalkinAlgebra ℂ H) (fun j ↦ calkinMk ℂ H (A j))
        (algebraMap ℝ (CalkinAlgebra ℂ H) α) from hsnoc ▸ Iff.rfl
  open ContinuousLinearMap in
  ext k
  refine Fin.lastCases ?_ (fun i ↦ by simp) k
  rw [Fin.snoc_last, Fin.snoc_last, ← calkinStarAlgHom_apply]
  exact map_algebraMap_real (calkinStarAlgHom H) α

/-- Hilbert-space essential Clifford spectrum product formula when the first coordinate is a real
scalar $\alpha I$:
$\Lambda^{\mathrm{e}}(\alpha I, A_1, \dots, A_d) = \{\alpha\} \times
\Lambda^{\mathrm{e}}(A_1, \dots, A_d)$. -/
theorem mem_essentialCliffordSpectrum_cons_algebraMap_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {d : ℕ} {A : Fin d → H →L[ℂ] H}
    (hA : ∀ j, IsSelfAdjoint (A j)) (α : ℝ) (lam : EuclideanSpace ℝ (Fin (d + 1))) :
    lam ∈ essentialCliffordSpectrum
        (Fin.cons (α := fun _ ↦ H →L[ℂ] H) (algebraMap ℝ (H →L[ℂ] H) α) A) ↔
      lam.ofLp 0 = α ∧
        (WithLp.toLp 2 fun i : Fin d ↦ lam.ofLp (Fin.succ i)) ∈ essentialCliffordSpectrum A := by
  open ContinuousLinearMap in
  have hAc : ∀ j, IsSelfAdjoint (calkinMk ℂ H (A j)) := fun j ↦
    calkinStarAlgHom_apply (A j) ▸ (hA j).map (calkinStarAlgHom H)
  open ContinuousLinearMap in
  rw [essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk,
    essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk,
    ← mem_cliffordSpectrum_cons_algebraMap_iff hAc α lam]
  suffices hcons : (fun k ↦ calkinMk ℂ H
      (Fin.cons (α := fun _ ↦ H →L[ℂ] H) (algebraMap ℝ (H →L[ℂ] H) α) A k)) =
      Fin.cons (α := fun _ ↦ CalkinAlgebra ℂ H) (algebraMap ℝ (CalkinAlgebra ℂ H) α)
        (fun j ↦ calkinMk ℂ H (A j)) from hcons ▸ Iff.rfl
  open ContinuousLinearMap in
  ext k
  refine Fin.cases ?_ (fun i ↦ by simp) k
  rw [Fin.cons_zero, Fin.cons_zero, ← calkinStarAlgHom_apply]
  exact map_algebraMap_real (calkinStarAlgHom H) α

end BlockCommutingAndScalar

/-! ### Finite Products, Block-Diagonal Matrices, and Partially Commuting Matrix Triples -/

section MatrixBlockSpectrum

private def piCStarMatrixRingEquiv {ι : Type*} (𝒜 : ι → Type*) [∀ k, Semiring (𝒜 k)] (r : ℕ) :
    CStarMatrix (Fin r) (Fin r) (∀ k : ι, 𝒜 k) ≃+*
      (∀ k : ι, CStarMatrix (Fin r) (Fin r) (𝒜 k)) where
  toFun M := fun k ↦ CStarMatrix.ofMatrix fun p q ↦ M p q k
  invFun F := CStarMatrix.ofMatrix fun p q k ↦ F k p q
  left_inv M := by ext p q k; rfl
  right_inv F := by ext k p q; rfl
  map_mul' M N := by
    ext k p q
    simp only [Pi.mul_apply, CStarMatrix.mul_apply, Finset.sum_apply]
    rfl
  map_add' M N := by ext k p q; rfl

private lemma cstarMatrix_finset_sum_apply {ℬ : Type*} [Semiring ℬ] {d r : ℕ}
    (s : Finset (Fin d)) (f : Fin d → CStarMatrix (Fin r) (Fin r) ℬ) (p q : Fin r) :
    (∑ j ∈ s, f j) p q = ∑ j ∈ s, f j p q := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, CStarMatrix.add_apply, ih]

/-- For any finite product $\prod_{k \in \iota} \mathcal{A}_k$ of unital $C^*$-algebras, the
Clifford spectrum of a $d$-tuple $A : \mathrm{Fin}\,d \to \prod_{k \in \iota} \mathcal{A}_k$ is the
union of the coordinatewise Clifford spectra $\bigcup_{k \in \iota} \Lambda(A(\cdot)_k)$. -/
theorem cliffordSpectrum_pi {ι : Type*} [Fintype ι] {𝒜 : ι → Type*}
    [∀ k, CStarAlgebra (𝒜 k)] {d : ℕ} (A : Fin d → ∀ k : ι, 𝒜 k) :
    cliffordSpectrum A = ⋃ k : ι, cliffordSpectrum (fun j ↦ A j k) := by
  ext lam
  let E := piCStarMatrixRingEquiv 𝒜 (2 ^ (d / 2))
  have himg : E (spectralLocalizer A lam) =
      fun k ↦ spectralLocalizer (fun j ↦ A j k) lam := by
    ext k p q
    change (spectralLocalizer A lam p q) k = spectralLocalizer (fun j ↦ A j k) lam p q
    rw [spectralLocalizer_def, spectralLocalizer_def, spectralLocalizerWith_def,
      spectralLocalizerWith_def, cstarMatrix_finset_sum_apply, cstarMatrix_finset_sum_apply,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [cstarTensorMatrix_apply, Algebra.algebraMap_eq_smul_one]
  have hisUnit : IsUnit (spectralLocalizer A lam) ↔
      ∀ k : ι, IsUnit (spectralLocalizer (fun j ↦ A j k) lam) := by
    rw [← Pi.isUnit_iff, ← himg]
    exact ⟨fun h ↦ h.map E, fun h ↦ by simpa only [E.symm_apply_apply] using h.map E.symm⟩
  simp only [mem_cliffordSpectrum_iff, Set.mem_iUnion, hisUnit, not_forall]

private def blockDiagonal'StarAlgHom {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) :
    (∀ k : ι, Matrix (Fin (m k)) (Fin (m k)) ℂ) →⋆ₐ[ℂ]
      Matrix (Σ k, Fin (m k)) (Σ k, Fin (m k)) ℂ where
  toFun M := Matrix.blockDiagonal' M
  map_one' := Matrix.blockDiagonal'_one
  map_mul' := Matrix.blockDiagonal'_mul
  map_zero' := Matrix.blockDiagonal'_zero
  map_add' := Matrix.blockDiagonal'_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]
  map_star' M := by
    rw [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal'_conjTranspose]
    rfl

private lemma blockDiagonal'StarAlgHom_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) : Function.Injective (blockDiagonal'StarAlgHom m) := by
  intro M₁ M₂ h
  ext k i j
  have hij := congr_fun (congr_fun h ⟨k, i⟩) ⟨k, j⟩
  simpa [blockDiagonal'StarAlgHom, Matrix.blockDiagonal'_apply] using hij

/-- For a family of block-diagonal complex matrices $j \mapsto \mathrm{blockDiagonal}'(B_j)$, the
Clifford spectrum equals the union $\bigcup_k \Lambda(B_{1,k}, \dots, B_{d,k})$ of the Clifford
spectra of the individual diagonal blocks. -/
theorem cliffordSpectrum_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    {d : ℕ} (B : Fin d → ∀ k : ι, Matrix (Fin (m k)) (Fin (m k)) ℂ) :
    cliffordSpectrum (fun j ↦ Matrix.blockDiagonal' (B j)) =
      ⋃ k : ι, cliffordSpectrum (fun j ↦ B j k) := by
  change cliffordSpectrum (blockDiagonal'StarAlgHom m ∘ B) = _
  rw [cliffordSpectrum_comp_starAlgHom_eq_of_injective (blockDiagonal'StarAlgHom_injective m) B,
    cliffordSpectrum_pi]

private def conjLinearIsometryStarAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) : (H₁ →L[ℂ] H₁) ≃⋆ₐ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun T := (e.toContinuousLinearEquiv : H₁ →L[ℂ] H₂) ∘L T ∘L
    (e.symm.toContinuousLinearEquiv : H₂ →L[ℂ] H₁)
  invFun S := (e.symm.toContinuousLinearEquiv : H₂ →L[ℂ] H₁) ∘L S ∘L
    (e.toContinuousLinearEquiv : H₁ →L[ℂ] H₂)
  left_inv T := by ext x; simp
  right_inv S := by ext y; simp
  map_mul' T₁ T₂ := by ext y; simp [ContinuousLinearMap.mul_def]
  map_add' T₁ T₂ := by ext y; simp
  map_smul' c T := by ext y; simp
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    change ⟪e (T.adjoint (e.symm x)), y⟫_ℂ = ⟪x, e (T (e.symm y))⟫_ℂ
    have h1 : ⟪e (T.adjoint (e.symm x)), y⟫_ℂ = ⟪T.adjoint (e.symm x), e.symm y⟫_ℂ := by
      have h := e.inner_map_map (T.adjoint (e.symm x)) (e.symm y)
      rwa [e.apply_symm_apply] at h
    have h2 : ⟪e.symm x, T (e.symm y)⟫_ℂ = ⟪x, e (T (e.symm y))⟫_ℂ := by
      have h := (e.inner_map_map (e.symm x) (T (e.symm y))).symm
      rwa [e.apply_symm_apply] at h
    rw [h1, ContinuousLinearMap.adjoint_inner_left, h2]

private lemma cliffordSpectrum_conj_linearIsometryEquiv' {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) {d : ℕ} (T : Fin d → H₁ →L[ℂ] H₁) :
    cliffordSpectrum (fun j ↦ conjLinearIsometryStarAlgEquiv e (T j)) = cliffordSpectrum T :=
  cliffordSpectrum_comp_starAlgHom_eq_of_injective
    (φ := (conjLinearIsometryStarAlgEquiv e).toStarAlgHom)
    (conjLinearIsometryStarAlgEquiv e).injective T

private def piLpDiagCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℂ (V k)]
    (F : ∀ k : ι, V k →L[ℂ] V k) : PiLp 2 V →L[ℂ] PiLp 2 V :=
  ∑ k : ι,
    (PiLp.continuousLinearEquiv 2 ℂ V).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℂ V k ∘L F k ∘L PiLp.proj (𝕜 := ℂ) 2 V k

private lemma piLpDiagCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℂ (V k)]
    (F : ∀ k : ι, V k →L[ℂ] V k) (w : PiLp 2 V) (k : ι) :
    (piLpDiagCLM F w) k = F k (w k) := by
  change PiLp.proj (𝕜 := ℝ) 2 V k (piLpDiagCLM F w) = F k (w k)
  rw [piLpDiagCLM, sum_apply, map_sum]
  simp [PiLp.proj_apply]

private def piLpDiagStarAlgHom {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℂ (V k)] [∀ k, CompleteSpace (V k)] :
    (∀ k : ι, V k →L[ℂ] V k) →⋆ₐ[ℂ] (PiLp 2 V →L[ℂ] PiLp 2 V) where
  toFun := piLpDiagCLM
  map_one' := by ext w k; simp [piLpDiagCLM_apply]
  map_mul' F₁ F₂ := by ext w k; simp [piLpDiagCLM_apply, ContinuousLinearMap.mul_def]
  map_zero' := by ext w k; simp [piLpDiagCLM_apply]
  map_add' F₁ F₂ := by ext w k; simp [piLpDiagCLM_apply]
  commutes' c := by ext w k; simp [piLpDiagCLM_apply, Algebra.algebraMap_eq_smul_one]
  map_star' F := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [piLpDiagCLM_apply, piLpDiagCLM_apply, Pi.star_apply,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

private lemma piLpDiagStarAlgHom_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℂ (V k)] [∀ k, CompleteSpace (V k)]
    (F : ∀ k : ι, V k →L[ℂ] V k) (w : PiLp 2 V) (k : ι) :
    (piLpDiagStarAlgHom F w) k = F k (w k) :=
  piLpDiagCLM_apply F w k

private lemma piLpDiagStarAlgHom_injective {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℂ (V k)] [∀ k, CompleteSpace (V k)] :
    Function.Injective (piLpDiagStarAlgHom (V := V)) := by
  intro F₁ F₂ h
  ext k x
  have hkx := congr_arg (fun T : PiLp 2 V →L[ℂ] PiLp 2 V ↦ (T (PiLp.single 2 k x)) k) h
  simpa [piLpDiagStarAlgHom_apply] using hkx

private lemma cliffordSpectrum_piLpDiag {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℂ (V k)] [∀ k, CompleteSpace (V k)]
    {d : ℕ} (F : Fin d → ∀ k : ι, V k →L[ℂ] V k) :
    cliffordSpectrum (fun j ↦ piLpDiagStarAlgHom (F j)) =
      ⋃ k : ι, cliffordSpectrum (fun j ↦ F j k) := by
  change cliffordSpectrum (piLpDiagStarAlgHom ∘ F) = _
  rw [cliffordSpectrum_comp_starAlgHom_eq_of_injective piLpDiagStarAlgHom_injective F,
    cliffordSpectrum_pi]

/-- Every $m \times m$ complex matrix with $m \ge 1$ has a finite, nonempty spectrum of
cardinality at most $m$. -/
theorem spectrum_matrix_nonempty_and_ncard_le {m : ℕ} [NeZero m]
    (M : Matrix (Fin m) (Fin m) ℂ) :
    (spectrum ℂ M).Finite ∧ (spectrum ℂ M).Nonempty ∧ (spectrum ℂ M).ncard ≤ m := by
  have hdeg_eq : M.charpoly.natDegree = m := by
    simp [Matrix.charpoly_natDegree_eq_dim]
  have hdeg_pos : 0 < M.charpoly.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos, hdeg_eq]
    exact NeZero.pos m
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root M.charpoly (ne_of_gt hdeg_pos)
  have hne : (spectrum ℂ M).Nonempty :=
    ⟨z₀, (Matrix.mem_spectrum_iff_isRoot_charpoly (A := M)).mpr hz₀⟩
  have hcp_ne : M.charpoly ≠ 0 := M.charpoly_monic.ne_zero
  have hspec_eq : spectrum ℂ M = (M.charpoly.roots.toFinset : Set ℂ) := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hcp_ne]
  have hfin : (spectrum ℂ M).Finite := hspec_eq ▸ Finset.finite_toSet _
  have hcard : (spectrum ℂ M).ncard ≤ m := by
    rw [hspec_eq, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' M.charpoly).trans_eq hdeg_eq)
  exact ⟨hfin, hne, hcard⟩

private def embedScalarComplex (α : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![α, z.re, z.im]

/-- For $m \ge 1$, $\alpha \in \mathbb{R}$, and self-adjoint $B, C \in M_m(\mathbb{C})$, the
Clifford spectrum $\Lambda(\alpha I, B, C)$ is finite, nonempty, and has cardinality at most
$m$. -/
theorem cliffordSpectrum_scalar_pair_matrix_bounds {m : ℕ} [NeZero m]
    {B C : Matrix (Fin m) (Fin m) ℂ} (hB : IsSelfAdjoint B) (hC : IsSelfAdjoint C) (α : ℝ) :
    (cliffordSpectrum ![algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) α, B, C]).Finite ∧
      (cliffordSpectrum ![algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) α, B, C]).Nonempty ∧
      (cliffordSpectrum ![algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) α, B, C]).ncard ≤ m := by
  have himg : cliffordSpectrum ![algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) α, B, C] =
      embedScalarComplex α '' spectrum ℂ (B + Complex.I • C) := by
    ext lam
    rw [mem_cliffordSpectrum_scalar_pair_iff hB hC α lam]
    constructor
    · rintro ⟨h0, hz⟩
      refine ⟨(lam.ofLp 1 : ℂ) + Complex.I * (lam.ofLp 2 : ℂ), hz, ?_⟩
      ext i
      fin_cases i
      · exact h0.symm
      · change ((lam.ofLp 1 : ℂ) + Complex.I * (lam.ofLp 2 : ℂ)).re = lam.ofLp 1
        simp
      · change ((lam.ofLp 1 : ℂ) + Complex.I * (lam.ofLp 2 : ℂ)).im = lam.ofLp 2
        simp
    · rintro ⟨z, hz, rfl⟩
      refine ⟨rfl, ?_⟩
      have hre : (embedScalarComplex α z).ofLp 1 = z.re := rfl
      have him : (embedScalarComplex α z).ofLp 2 = z.im := rfl
      rw [hre, him, mul_comm Complex.I, Complex.re_add_im]
      exact hz
  obtain ⟨hfin, hne, hcard⟩ := spectrum_matrix_nonempty_and_ncard_le (B + Complex.I • C)
  rw [himg]
  exact ⟨hfin.image _, hne.image _, (Set.ncard_image_le hfin).trans hcard⟩

private lemma cliffordSpectrum_scalar_pair_hilbert_bounds {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (hpos : 0 < Module.finrank ℂ W) {B C : W →L[ℂ] W}
    (hB : IsSelfAdjoint B) (hC : IsSelfAdjoint C) (α : ℝ) :
    (cliffordSpectrum ![algebraMap ℝ (W →L[ℂ] W) α, B, C]).Finite ∧
      (cliffordSpectrum ![algebraMap ℝ (W →L[ℂ] W) α, B, C]).Nonempty ∧
      (cliffordSpectrum ![algebraMap ℝ (W →L[ℂ] W) α, B, C]).ncard ≤ Module.finrank ℂ W := by
  let m := Module.finrank ℂ W
  have : NeZero m := ⟨hpos.ne'⟩
  let b : OrthonormalBasis (Fin m) ℂ W := stdOrthonormalBasis ℂ W
  let ψ : (W →L[ℂ] W) ≃⋆ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    (conjLinearIsometryStarAlgEquiv b.repr).trans Matrix.toEuclideanCLM.symm
  have hB' : IsSelfAdjoint (ψ B) := hB.map ψ
  have hC' : IsSelfAdjoint (ψ C) := hC.map ψ
  have htuple : ψ.toStarAlgHom ∘ ![algebraMap ℝ (W →L[ℂ] W) α, B, C] =
      ![algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) α, ψ B, ψ C] := by
    ext j : 1
    fin_cases j
    · exact map_algebraMap_real ψ.toStarAlgHom α
    · rfl
    · rfl
  have hspec : cliffordSpectrum ![algebraMap ℝ (W →L[ℂ] W) α, B, C] =
      cliffordSpectrum ![algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) α, ψ B, ψ C] := by
    rw [← cliffordSpectrum_comp_starAlgHom_eq_of_injective (φ := ψ.toStarAlgHom) ψ.injective,
      htuple]
  rw [hspec]
  exact cliffordSpectrum_scalar_pair_matrix_bounds hB' hC' α

private lemma ncard_biUnion_finset_le {ι α : Type*}
    (t : Finset ι) (S : ι → Set α) :
    (⋃ i ∈ t, S i).ncard ≤ ∑ i ∈ t, (S i).ncard := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hbi : (⋃ i ∈ Finset.cons a s ha, S i) = S a ∪ ⋃ i ∈ s, S i := by
      ext x; simp
    rw [hbi, Finset.sum_cons]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma cliffordSpectrum_three_hilbert_commute_bounds {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (hE_pos : 0 < Module.finrank ℂ E) {T₁ T₂ T₃ : E →L[ℂ] E}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) (hT₃ : IsSelfAdjoint T₃)
    (h12 : Commute T₁ T₂) (h13 : Commute T₁ T₃) :
    (cliffordSpectrum ![T₁, T₂, T₃]).Finite ∧
      (cliffordSpectrum ![T₁, T₂, T₃]).Nonempty ∧
      1 ≤ (cliffordSpectrum ![T₁, T₂, T₃]).ncard ∧
      (cliffordSpectrum ![T₁, T₂, T₃]).ncard ≤ Module.finrank ℂ E ∧
      Nat.card (cliffordSpectrum ![T₁, T₂, T₃]) ≤ Module.finrank ℂ E := by
  classical
  have hL₁_sym : T₁.toLinearMap.IsSymmetric := by
    intro x y
    have hadj : T₁.adjoint = T₁ := by rw [← ContinuousLinearMap.star_eq_adjoint, hT₁.star_eq]
    change ⟪T₁ x, y⟫_ℂ = ⟪x, T₁ y⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  let ι := Module.End.Eigenvalues T₁.toLinearMap
  let V : ι → Submodule ℂ E := fun μ ↦ Module.End.eigenspace T₁.toLinearMap μ
  let e : E ≃ₗᵢ[ℂ] PiLp 2 (fun μ : ι ↦ V μ) := hL₁_sym.diagonalization
  let restrictOp (S : E →L[ℂ] E) (hcommS : Commute T₁ S) (μ : ι) : V μ →L[ℂ] V μ :=
    (S.toLinearMap.restrict fun x hx ↦ by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      change T₁ (S x) = (μ : ℂ) • S x
      have hc : T₁ (S x) = S (T₁ x) := congr_arg (fun R : E →L[ℂ] E ↦ R x) hcommS.eq
      rw [hc, show T₁ x = (μ : ℂ) • x from hx, map_smul]).toContinuousLinearMap
  have hrestrict_sa (S : E →L[ℂ] E) (hS : IsSelfAdjoint S) (hcommS : Commute T₁ S) (μ : ι) :
      IsSelfAdjoint (restrictOp S hcommS μ) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
      ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    have hadj : S.adjoint = S := by rw [← ContinuousLinearMap.star_eq_adjoint, hS.star_eq]
    change ⟪S u.1, v.1⟫_ℂ = ⟪u.1, S v.1⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  have hconj_eq (S : E →L[ℂ] E) (hcommS : Commute T₁ S) :
      conjLinearIsometryStarAlgEquiv e S = piLpDiagStarAlgHom (restrictOp S hcommS) := by
    refine ContinuousLinearMap.ext fun w ↦ PiLp.ext fun μ ↦ ?_
    rw [piLpDiagStarAlgHom_apply]
    have hsymm : S (e.symm w) = e.symm (WithLp.toLp 2 fun ν : ι ↦ restrictOp S hcommS ν (w ν)) := by
      change S (hL₁_sym.diagonalization.symm w) =
        hL₁_sym.diagonalization.symm (WithLp.toLp 2 fun ν : ι ↦ restrictOp S hcommS ν (w ν))
      rw [hL₁_sym.diagonalization_symm_apply, hL₁_sym.diagonalization_symm_apply, map_sum]
      rfl
    change (e (S (e.symm w))) μ = restrictOp S hcommS μ (w μ)
    rw [hsymm, e.apply_symm_apply]
  let α : ι → ℝ := fun μ ↦ (μ : ℂ).re
  have hα_coe (μ : ι) : (α μ : ℂ) = (μ : ℂ) :=
    Complex.conj_eq_iff_re.mp (hL₁_sym.conj_eigenvalue_eq_self μ.2)
  have hrestrict_T₁ (μ : ι) :
      restrictOp T₁ (Commute.refl T₁) μ = algebraMap ℝ (V μ →L[ℂ] V μ) (α μ) := by
    refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
    have hx : T₁ x.1 = (μ : ℂ) • x.1 := Module.End.mem_eigenspace_iff.mp x.2
    have hrhs : (algebraMap ℝ (V μ →L[ℂ] V μ) (α μ) x).1 = (μ : ℂ) • x.1 := by
      rw [IsScalarTower.algebraMap_apply ℝ ℂ (V μ →L[ℂ] V μ), Complex.coe_algebraMap,
        Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hα_coe μ]
      rfl
    exact hx.trans hrhs.symm
  let F : Fin 3 → ∀ μ : ι, V μ →L[ℂ] V μ := fun j μ ↦
    ![algebraMap ℝ (V μ →L[ℂ] V μ) (α μ), restrictOp T₂ h12 μ, restrictOp T₃ h13 μ] j
  have hspec_union : cliffordSpectrum ![T₁, T₂, T₃] =
      ⋃ μ : ι, cliffordSpectrum ![algebraMap ℝ (V μ →L[ℂ] V μ) (α μ),
        restrictOp T₂ h12 μ, restrictOp T₃ h13 μ] := by
    rw [← cliffordSpectrum_conj_linearIsometryEquiv' e ![T₁, T₂, T₃]]
    have h2 : (fun j ↦ conjLinearIsometryStarAlgEquiv e (![T₁, T₂, T₃] j)) =
        fun j ↦ piLpDiagStarAlgHom (F j) := by
      ext j : 1
      fin_cases j
      · change conjLinearIsometryStarAlgEquiv e T₁ = piLpDiagStarAlgHom (F 0)
        rw [hconj_eq T₁ (Commute.refl T₁)]
        exact congrArg piLpDiagStarAlgHom (funext hrestrict_T₁)
      · exact hconj_eq T₂ h12
      · exact hconj_eq T₃ h13
    rw [h2, cliffordSpectrum_piLpDiag]
  have hd_pos (μ : ι) : 0 < Module.finrank ℂ (V μ) := by
    rw [Module.finrank_pos_iff]
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have hbot : V μ = ⊥ := le_antisymm
      (fun x hx ↦ by
        have hx0 : x = 0 := congr_arg Subtype.val (hnot.elim ⟨x, hx⟩ ⟨0, (V μ).zero_mem⟩)
        exact hx0 ▸ (⊥ : Submodule ℂ E).zero_mem)
      bot_le
    exact μ.2 hbot
  have hsum_dim : ∑ μ : ι, Module.finrank ℂ (V μ) = Module.finrank ℂ E := by
    let eLin : E ≃ₗ[ℂ] (∀ μ : ι, V μ) :=
      e.toLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℂ fun μ : ι ↦ V μ).toLinearEquiv
    have hfr := eLin.finrank_eq
    rw [Module.finrank_pi_fintype] at hfr
    exact hfr.symm
  have hι_ne : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : (∑ μ : ι, Module.finrank ℂ (V μ)) = 0 := by simp
    exact hE_pos.ne' (hsum_dim.symm.trans h0)
  let S : ι → Set (EuclideanSpace ℝ (Fin 3)) := fun μ ↦
    cliffordSpectrum ![algebraMap ℝ (V μ →L[ℂ] V μ) (α μ),
      restrictOp T₂ h12 μ, restrictOp T₃ h13 μ]
  have hblock (μ : ι) : (S μ).Finite ∧ (S μ).Nonempty ∧ (S μ).ncard ≤ Module.finrank ℂ (V μ) :=
    cliffordSpectrum_scalar_pair_hilbert_bounds (hd_pos μ)
      (hrestrict_sa T₂ hT₂ h12 μ) (hrestrict_sa T₃ hT₃ h13 μ) (α μ)
  rw [hspec_union]
  have hfin_all : (⋃ μ : ι, S μ).Finite := Set.finite_iUnion fun μ ↦ (hblock μ).1
  obtain ⟨μ₀⟩ := hι_ne
  have hne_all : (⋃ μ : ι, S μ).Nonempty := (hblock μ₀).2.1.mono (Set.subset_iUnion S μ₀)
  have hncard_pos : 1 ≤ (⋃ μ : ι, S μ).ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos hfin_all).mpr hne_all)
  have hbiUnion : (⋃ μ : ι, S μ) = ⋃ μ ∈ (Finset.univ : Finset ι), S μ := by simp
  have hncard_le : (⋃ μ : ι, S μ).ncard ≤ Module.finrank ℂ E := by
    rw [hbiUnion]
    calc (⋃ μ ∈ (Finset.univ : Finset ι), S μ).ncard
        ≤ ∑ μ ∈ (Finset.univ : Finset ι), (S μ).ncard := ncard_biUnion_finset_le Finset.univ S
      _ ≤ ∑ μ : ι, Module.finrank ℂ (V μ) := Finset.sum_le_sum fun μ _ ↦ (hblock μ).2.2
      _ = Module.finrank ℂ E := hsum_dim
  have hnat_card : Nat.card (⋃ μ : ι, S μ) ≤ Module.finrank ℂ E := by
    simpa [Set.ncard_def] using hncard_le
  exact ⟨hfin_all, hne_all, hncard_pos, hncard_le, hnat_card⟩

/-- If $A_1, A_2, A_3 \in M_n(\mathbb{C})$ ($n \ge 1$) are self-adjoint matrices and $A_1$
commutes with both $A_2$ and $A_3$, then $\Lambda(A_1, A_2, A_3)$ is finite and nonempty, with
$1 \le |\Lambda(A_1, A_2, A_3)| \le n$. -/
theorem cliffordSpectrum_three_isSelfAdjoint_commute_bounds {n : ℕ} [NeZero n]
    {A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℂ}
    (hA₁ : IsSelfAdjoint A₁) (hA₂ : IsSelfAdjoint A₂) (hA₃ : IsSelfAdjoint A₃)
    (h12 : Commute A₁ A₂) (h13 : Commute A₁ A₃) :
    (cliffordSpectrum ![A₁, A₂, A₃]).Finite ∧
      (cliffordSpectrum ![A₁, A₂, A₃]).Nonempty ∧
      1 ≤ (cliffordSpectrum ![A₁, A₂, A₃]).ncard ∧
      (cliffordSpectrum ![A₁, A₂, A₃]).ncard ≤ n ∧
      Nat.card (cliffordSpectrum ![A₁, A₂, A₃]) ≤ n := by
  let φ : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := Matrix.toEuclideanCLM
  have hspec : cliffordSpectrum ![A₁, A₂, A₃] = cliffordSpectrum ![φ A₁, φ A₂, φ A₃] := by
    have hcomp : φ.toStarAlgHom ∘ ![A₁, A₂, A₃] = ![φ A₁, φ A₂, φ A₃] := by
      ext j; fin_cases j <;> rfl
    rw [← hcomp, cliffordSpectrum_comp_starAlgHom_eq_of_injective (φ := φ.toStarAlgHom)
      φ.injective]
  have hfr : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  have hpos : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [hfr]; exact NeZero.pos n
  have hbounds := cliffordSpectrum_three_hilbert_commute_bounds hpos (hA₁.map φ) (hA₂.map φ)
    (hA₃.map φ) (h12.map φ) (h13.map φ)
  rwa [← hspec, hfr] at hbounds

/-- If $A_1, A_2, A_3$ are $n \times n$ Hermitian matrices ($n \ge 1$) and $A_1$ commutes with
both $A_2$ and $A_3$, then the Clifford spectrum $\Lambda(A_1, A_2, A_3)$ is finite and contains
at least one point and at most $n$ points. -/
theorem cliffordSpectrum_three_isHermitian_commute_bounds {n : ℕ} [NeZero n]
    {A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hA₃ : A₃.IsHermitian)
    (h12 : Commute A₁ A₂) (h13 : Commute A₁ A₃) :
    (cliffordSpectrum ![A₁, A₂, A₃]).Finite ∧
      (cliffordSpectrum ![A₁, A₂, A₃]).Nonempty ∧
      1 ≤ (cliffordSpectrum ![A₁, A₂, A₃]).ncard ∧
      (cliffordSpectrum ![A₁, A₂, A₃]).ncard ≤ n ∧
      Nat.card (cliffordSpectrum ![A₁, A₂, A₃]) ≤ n :=
  cliffordSpectrum_three_isSelfAdjoint_commute_bounds hA₁ hA₂ hA₃ h12 h13

end MatrixBlockSpectrum

end Papers.arxiv_2402_15934
