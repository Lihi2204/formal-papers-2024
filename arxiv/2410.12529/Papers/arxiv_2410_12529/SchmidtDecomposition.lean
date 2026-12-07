module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Eashan Iyer, Kasra
   Mossayebi, Gregor Sanfey, "Hodge Theory for Entanglement Cohomology", arXiv:2410.12529 (v4),
   https://arxiv.org/abs/2410.12529v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2410_12529.Defs

/-!
# Schmidt Decompositions, Dimensions of Entanglement $k$-Form Spaces, and Bipartite Cohomology

This module formalizes Section 2.3 (together with Equations (39)–(40) and the bipartite
entanglement-detection criterion of Section 2.2, and the Schmidt expansions of Appendix A) of
*Hodge Theory for Entanglement Cohomology* (`arXiv:2410.12529v4`) under standard Lean axioms,
re-exporting `Papers.arxiv_2410_12529.Defs`:

1. **Bipartite coefficient matrix $M_{\psi, I}$ across any subsystem cut $(I, I^c)$**:
   the unfolding matrix `stateCutMatrix ψ I` across $(I, I^c)$, complement symmetry
   $M_{\psi, I^c}(z, x) = M_{\psi, I}(x, z)$, reduced density factorizations
   $\rho_I = M_{\psi, I} M_{\psi, I}^\dagger$ and
   $\rho_{I^c} = M_{\psi, I}^T \overline{M_{\psi, I}}$, support projection absorption
   $s_I M_{\psi, I} = M_{\psi, I}$, and the shuffled wedge-tensor product `wedgeTensorState` of
   subsystem kets.
2. **Canonical Schmidt decomposition across $(I, I^c)$**:
   `SchmidtIdx ψ I`, `schmidtRank ψ I`, positive singular values `schmidtCoeff ψ I`, orthonormal
   Schmidt vectors `schmidtLeftVec ψ I` and `schmidtRightVec ψ I` (with right-basis matrix
   `schmidtRightMatrix ψ I`), the Schmidt expansions of $M_{\psi, I}$, $\ket{\psi}$ (including
   the shuffle-sign-compensated $\wotimes$ form across $(I, I^c)$), and $\ket{\psi}\bra{\psi}$,
   normalization $\sum_a \lambda_a^2 = 1$, and spectral expansions of $\rho_I, s_I, \rho_{I^c},
   s_{I^c}$.
3. **Dimensions of reduced images and entanglement $k$-form spaces**:
   $\dim_{\mathbb{C}} \mathrm{im}(\rho_I) = \dim_{\mathbb{C}} \mathrm{im}(\rho_{I^c}) = S_I$,
   $\Omega^{|I|}(\rho_I) \simeq_{\mathbb{C}} \mathrm{Mat}_{S_I \times S_I}(\mathbb{C})$, symmetry
   $\dim_{\mathbb{C}} \Omega^k(\rho) = \dim_{\mathbb{C}} \Omega^{n-k}(\rho)$ and isomorphism
   $\Omega^k(\rho) \cong \Omega^{n-k}(\rho)$ for pure states, and unit Schmidt rank across every
   cut for normalized product states.
4. **Bipartite cohomology dimension and entanglement detection**:
   $\dim_{\mathbb{C}} H^1(\rho_{AB}) = 2(S^2 - 1)$ for normalized bipartite pure states, the
   product-state criterion $S = 1$, and entanglement detection via non-triviality of
   $H^1(\rho_{AB})$.

## Main declarations

- `Papers.arxiv-2410.12529.stateCutMatrix`, `Papers.arxiv-2410.12529.wedgeTensorState`,
  `Papers.arxiv-2410.12529.reducedDensity_pureDensityMatrix_eq_mul_conjTranspose`,
  `Papers.arxiv-2410.12529.reducedDensity_compl_pureDensityMatrix_eq_transpose_mul_map_star`,
  `Papers.arxiv-2410.12529.reducedSupportProj_mul_stateCutMatrix`
- `Papers.arxiv-2410.12529.SchmidtIdx`, `Papers.arxiv-2410.12529.schmidtRank`,
  `Papers.arxiv-2410.12529.schmidtCoeff`, `Papers.arxiv-2410.12529.schmidtLeftVec`,
  `Papers.arxiv-2410.12529.schmidtRightVec`, `Papers.arxiv-2410.12529.schmidtRightMatrix`,
  `Papers.arxiv-2410.12529.stateCutMatrix_eq_sum_schmidt`,
  `Papers.arxiv-2410.12529.apply_eq_sum_schmidt`,
  `Papers.arxiv-2410.12529.apply_eq_sum_shuffleSign_wedgeTensorState_schmidt`,
  `Papers.arxiv-2410.12529.IsNormalizedState.sum_schmidtCoeff_sq`
- `Papers.arxiv-2410.12529.schmidtRank_compl`,
  `Papers.arxiv-2410.12529.finrank_range_toLin_reducedDensity`,
  `Papers.arxiv-2410.12529.finrank_range_toLin_reducedDensity_compl`,
  `Papers.arxiv-2410.12529.subsysFormEquivSupportMatrix`,
  `Papers.arxiv-2410.12529.finrank_entanglementForm_pureDensityMatrix`,
  `Papers.arxiv-2410.12529.finrank_entanglementForm_eq_sub`,
  `Papers.arxiv-2410.12529.nonempty_entanglementFormLinearEquiv_sub`
- `Papers.arxiv-2410.12529.bipartite_finrank_entanglementCohomology_one`,
  `Papers.arxiv-2410.12529.bipartite_isProductState_iff_schmidtRank_eq_one`,
  `Papers.arxiv-2410.12529.bipartite_finrank_entanglementCohomology_one_eq_zero_iff_isProductState`,
  `Papers.arxiv-2410.12529.bipartite_subsingleton_entanglementCohomology_one_iff_isProductState`,
  `Papers.arxiv-2410.12529.bipartite_finrank_entanglementCohomology_one_pos_iff_isEntangledState`

## Source correspondence

Corresponds to `pra_v2.tex`:
- Section 2.2:
  - Equations (39)–(40) and lines 647–654:
    `stateCutMatrix_eq_sum_schmidt`, `apply_eq_sum_schmidt`,
    `IsNormalizedState.sum_schmidtCoeff_sq`, `bipartite_finrank_entanglementCohomology_one`,
    `bipartite_isProductState_iff_schmidtRank_eq_one`,
    `bipartite_finrank_entanglementCohomology_one_eq_zero_iff_isProductState`,
    `bipartite_subsingleton_entanglementCohomology_one_iff_isProductState`,
    `bipartite_finrank_entanglementCohomology_one_pos_iff_isEntangledState`.
- Section 2.3 (Dimensions of Spaces of Entanglement $k$-forms):
  - Lemma 2.1 and Equations (55)–(59):
    `wedgeTensorState`, `apply_eq_sum_shuffleSign_wedgeTensorState_schmidt`,
    `reducedDensity_eq_sum_schmidtLeftVec`, `reducedSupportProj_eq_sum_schmidtLeftVec`,
    `reducedDensity_compl_eq_sum_schmidtRightVec`,
    `reducedSupportProj_compl_eq_sum_schmidtRightVec`, `schmidtRank_compl`,
    `finrank_range_toLin_reducedDensity`, `finrank_range_toLin_reducedDensity_compl`.
  - Corollary 2.1 and Equations (60)–(61): `subsysFormEquivSupportMatrix`,
    `finrank_subsysFormSubmodule`,
    `finrank_entanglementForm`, `finrank_entanglementForm_pureDensityMatrix`,
    `finrank_entanglementForm_eq_sub`, `nonempty_entanglementFormLinearEquiv_sub`.
- Appendix A:
  - Equations (156)–(159): `apply_eq_sum_schmidt`, `pureDensityMatrix_apply_eq_sum_schmidt`,
    `reducedDensity_eq_sum_schmidtLeftVec`, `reducedSupportProj_eq_sum_schmidtLeftVec`,
    `reducedDensity_compl_eq_sum_schmidtRightVec`,
    `reducedSupportProj_compl_eq_sum_schmidtRightVec`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2410_12529

/-! ### 1. Bipartite Coefficient Matrix $M_{\psi, I}$ Across Any Subsystem Cut $(I, I^c)$ -/
section StateCutMatrix
variable {n : ℕ} {α : Fin n → Type*}
/-- The bipartite coefficient matrix $M_{\psi, I}$ of a pure state $\ket{\psi}$ unfolded across
the subsystem cut $(I, I^c)$, with entries $(M_{\psi, I})_{x, z} = \psi((x, z))$. -/
def stateCutMatrix (ψ : FullState α) (I : Finset (Fin n)) :
    Matrix (SubsysIdx α I) (SubsysIdx α Iᶜ) ℂ :=
  Matrix.of fun x z ↦ ψ ((subsysSplit I).symm (x, z))
theorem stateCutMatrix_def (ψ : FullState α) (I : Finset (Fin n)) :
    stateCutMatrix ψ I = Matrix.of fun x z ↦ ψ ((subsysSplit I).symm (x, z)) := by rfl
@[simp, grind =] theorem stateCutMatrix_apply (ψ : FullState α) (I : Finset (Fin n))
    (x : SubsysIdx α I) (z : SubsysIdx α Iᶜ) :
    stateCutMatrix ψ I x z = ψ ((subsysSplit I).symm (x, z)) := by rfl
/-- Canonical equivalence $\mathrm{SubsysIdx}\,\alpha\,I_1 \simeq \mathrm{SubsysIdx}\,\alpha\,I_2$
induced by an equality of subsystem index sets $I_1 = I_2$. -/
@[expose] def subsysIdxEquivOfEq {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂) :
    SubsysIdx α I₁ ≃ SubsysIdx α I₂ where
  toFun x i := x ⟨i.1, h ▸ i.2⟩
  invFun x i := x ⟨i.1, h.symm ▸ i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp, grind =] theorem subsysIdxEquivOfEq_apply {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂)
    (x : SubsysIdx α I₁) (i : I₂) : subsysIdxEquivOfEq h x i = x ⟨i.1, h ▸ i.2⟩ := by rfl
@[simp] theorem subsysIdxEquivOfEq_symm {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂) :
    (subsysIdxEquivOfEq (α := α) h).symm = subsysIdxEquivOfEq h.symm := by rfl
@[simp] theorem subsysIdxEquivOfEq_refl (I : Finset (Fin n)) :
    subsysIdxEquivOfEq (α := α) (rfl : I = I) = Equiv.refl _ := by rfl
/-- Canonical equivalence $\mathrm{SubsysIdx}\,\alpha\,I^{cc} \simeq \mathrm{SubsysIdx}\,\alpha\,I$
induced by double complementation $I^{cc} = I$. -/
@[expose] def subsysComplComplEquiv (I : Finset (Fin n)) : SubsysIdx α Iᶜᶜ ≃ SubsysIdx α I :=
  subsysIdxEquivOfEq (compl_compl I)
@[simp, grind =] theorem subsysComplComplEquiv_apply (I : Finset (Fin n))
    (x : SubsysIdx α Iᶜᶜ) (i : I) :
    subsysComplComplEquiv I x i = x ⟨i.1, (compl_compl I).symm ▸ i.2⟩ := by rfl
/-- Swapping $(I, I^c)$ to $(I^c, I^{cc})$ in `subsysSplit` exchanges the two factors up to
`subsysComplComplEquiv`. -/
theorem subsysSplit_compl_symm (I : Finset (Fin n)) (z : SubsysIdx α Iᶜ) (x : SubsysIdx α Iᶜᶜ) :
    (subsysSplit Iᶜ).symm (z, x) = (subsysSplit I).symm (subsysComplComplEquiv I x, z) := by
  ext j; rw [subsysSplit_symm_apply, subsysSplit_symm_apply]
  by_cases hj : j ∈ I
  · have hjc : j ∉ Iᶜ := Finset.notMem_compl.mpr hj; simp [hj, hjc]
  · have hjc : j ∈ Iᶜ := Finset.mem_compl.mpr hj; simp [hj, hjc]
/-- The bipartite coefficient matrix across $(I^c, I^{cc})$ is the transpose of the coefficient
matrix across $(I, I^c)$ up to `subsysComplComplEquiv`. -/
theorem stateCutMatrix_compl_apply (ψ : FullState α) (I : Finset (Fin n))
    (z : SubsysIdx α Iᶜ) (x : SubsysIdx α Iᶜᶜ) :
    stateCutMatrix ψ Iᶜ z x = stateCutMatrix ψ I (subsysComplComplEquiv I x) z := by
  simp only [stateCutMatrix_apply, subsysSplit_compl_symm]
private theorem stateCutMatrix_productState_apply (φ : ∀ i : Fin n, α i → ℂ) (I : Finset (Fin n))
    (x : SubsysIdx α I) (z : SubsysIdx α Iᶜ) : stateCutMatrix (productState φ) I x z =
      (∏ i : I, φ i.1 (x i)) * (∏ i : (Iᶜ : Finset (Fin n)), φ i.1 (z i)) := by
  rw [stateCutMatrix_apply, productState_apply]
  let u := (subsysSplit I).symm (x, z)
  have hU : I ∪ Iᶜ = (Finset.univ : Finset (Fin n)) := by ext j; simp
  change (∏ j ∈ (Finset.univ : Finset (Fin n)), φ j (u j)) = _
  rw [← hU, Finset.prod_union disjoint_compl_right, ← Finset.prod_attach I, ← Finset.prod_attach Iᶜ]
  congr 1
  · rw [Finset.univ_eq_attach]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [u, subsysSplit_symm_apply, i.2]
  · rw [Finset.univ_eq_attach]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hnot : i.1 ∉ I := Finset.mem_compl.mp i.2; simp [u, subsysSplit_symm_apply, hnot]
/-- The shuffled wedge-tensor product $\ket{\varphi_I} \wotimes \ket{\chi_J}$ of subsystem state
vectors $\varphi : \mathrm{SubsysState}\,\alpha\,I$ and $\chi : \mathrm{SubsysState}\,\alpha\,J$
into $\mathrm{SubsysState}\,\alpha\,K$ ($0$ unless $I \cup J = K$ and $I \cap J = \emptyset$). -/
def wedgeTensorState (I J K : Finset (Fin n))
    (φ : SubsysState α I) (χ : SubsysState α J) : SubsysState α K :=
  if h : I ∪ J = K ∧ Disjoint I J then
    (shuffleSign I J : ℂ) • fun x : SubsysIdx α K ↦
      φ (restrictSubsys (h.1 ▸ Finset.subset_union_left) x) *
        χ (restrictSubsys (h.1 ▸ Finset.subset_union_right) x)
  else 0
theorem wedgeTensorState_def (I J K : Finset (Fin n))
    (φ : SubsysState α I) (χ : SubsysState α J) : wedgeTensorState I J K φ χ =
      if h : I ∪ J = K ∧ Disjoint I J then
        (shuffleSign I J : ℂ) • fun x : SubsysIdx α K ↦
          φ (restrictSubsys (h.1 ▸ Finset.subset_union_left) x) *
            χ (restrictSubsys (h.1 ▸ Finset.subset_union_right) x)
      else 0 := by rfl
/-- Pointwise formula for `wedgeTensorState I J K φ χ` when $I \cup J = K$ and $I, J$ are
disjoint. -/
theorem wedgeTensorState_apply_of_union_eq_of_disjoint {I J K : Finset (Fin n)} (hU : I ∪ J = K)
    (hD : Disjoint I J) (hIK : I ⊆ K) (hJK : J ⊆ K) (φ : SubsysState α I) (χ : SubsysState α J)
    (x : SubsysIdx α K) : wedgeTensorState I J K φ χ x =
      (shuffleSign I J : ℂ) * φ (restrictSubsys hIK x) * χ (restrictSubsys hJK x) := by
  rw [wedgeTensorState_def]; split_ifs with hcond
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  · exact (hcond ⟨hU, hD⟩).elim
/-- Across a complementary subsystem cut $(I, I^c)$, `wedgeTensorState` on `Finset.univ` evaluates
at `fullIdxEquivSubsysUniv u` to $\mathrm{shuffleSign}\,I\,I^c \cdot \varphi(u|_I) \cdot
\chi(u|_{I^c})$. -/
@[simp, grind =] theorem wedgeTensorState_compl_apply (I : Finset (Fin n)) (φ : SubsysState α I)
    (χ : SubsysState α Iᶜ) (u : FullIdx α) :
    wedgeTensorState I Iᶜ Finset.univ φ χ (fullIdxEquivSubsysUniv u) =
      (shuffleSign I Iᶜ : ℂ) * φ (subsysSplit I u).1 * χ (subsysSplit I u).2 := by
  have hU : I ∪ Iᶜ = (Finset.univ : Finset (Fin n)) := by ext j; simp
  rw [wedgeTensorState_apply_of_union_eq_of_disjoint hU disjoint_compl_right
    (Finset.subset_univ I) (Finset.subset_univ Iᶜ)]; rfl
section WithFintype
variable [∀ i, Fintype (α i)]
/-- For any pure state $\ket{\psi}$, the reduced density matrix $\rho_I =
\mathrm{tr}_{I^c}(\ket{\psi}\bra{\psi})$ factors as $M_{\psi, I} M_{\psi, I}^\dagger$. -/
theorem reducedDensity_pureDensityMatrix_eq_mul_conjTranspose (ψ : FullState α)
    (I : Finset (Fin n)) :
    reducedDensity (pureDensityMatrix ψ) I = stateCutMatrix ψ I * (stateCutMatrix ψ I)ᴴ := by
  ext x y; simp [reducedDensity_def, partialTraceTo_apply, Matrix.mul_apply]
/-- Matrix entries of the complementary reduced density matrix $\rho_{I^c}$ expressed in terms of
$M_{\psi, I}$. -/
theorem reducedDensity_compl_pureDensityMatrix_apply (ψ : FullState α) (I : Finset (Fin n))
    (z₁ z₂ : SubsysIdx α Iᶜ) : reducedDensity (pureDensityMatrix ψ) Iᶜ z₁ z₂ =
      ∑ x : SubsysIdx α I, stateCutMatrix ψ I x z₁ * star (stateCutMatrix ψ I x z₂) := by
  rw [reducedDensity_pureDensityMatrix_eq_mul_conjTranspose ψ Iᶜ, Matrix.mul_apply]
  simp only [conjTranspose_apply, stateCutMatrix_compl_apply]
  exact Equiv.sum_comp (subsysComplComplEquiv I)
    fun x ↦ stateCutMatrix ψ I x z₁ * star (stateCutMatrix ψ I x z₂)
/-- For any pure state $\ket{\psi}$, the complementary reduced density matrix $\rho_{I^c}$ factors
as $M_{\psi, I}^T \overline{M_{\psi, I}}$. -/
theorem reducedDensity_compl_pureDensityMatrix_eq_transpose_mul_map_star (ψ : FullState α)
    (I : Finset (Fin n)) : reducedDensity (pureDensityMatrix ψ) Iᶜ =
      (stateCutMatrix ψ I)ᵀ * (stateCutMatrix ψ I).map star := by
  ext z₁ z₂; rw [reducedDensity_compl_pureDensityMatrix_apply, Matrix.mul_apply]; rfl
/-- Positive semidefiniteness of the reduced density matrix $\rho_I$ of a pure state $\ket{\psi}$.
-/
theorem pureReducedPosSemidef (ψ : FullState α) (I : Finset (Fin n)) :
    (reducedDensity (pureDensityMatrix ψ) I).PosSemidef :=
  PosSemidef.reducedDensity (posSemidef_pureDensityMatrix ψ) I
variable [∀ i, DecidableEq (α i)]
/-- The support projection $s_I$ of the reduced density matrix $\rho_I$ absorbs the bipartite
coefficient matrix $M_{\psi, I}$ on the left: $s_I M_{\psi, I} = M_{\psi, I}$. -/
@[simp] theorem reducedSupportProj_mul_stateCutMatrix (ψ : FullState α) (I : Finset (Fin n)) :
    reducedSupportProj (pureDensityMatrix ψ) I * stateCutMatrix ψ I = stateCutMatrix ψ I := by
  let sI := reducedSupportProj (pureDensityMatrix ψ) I
  let M := stateCutMatrix ψ I
  have hρI : (reducedDensity (pureDensityMatrix ψ) I).PosSemidef := pureReducedPosSemidef ψ I
  have hzero : ((1 - sI) * M) * ((1 - sI) * M)ᴴ = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M Mᴴ,
      ← reducedDensity_pureDensityMatrix_eq_mul_conjTranspose ψ I, ← Matrix.mul_assoc (1 - sI)]
    dsimp only [sI]; rw [reducedSupportProj_def, one_sub_supportProj_mul_self hρI, Matrix.zero_mul]
  have hM0 : (1 - sI) * M = 0 :=
    trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [hzero, trace_zero])
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hM0; exact hM0.symm
end WithFintype
end StateCutMatrix

/-! ### 2. Canonical Schmidt Decomposition Across $(I, I^c)$ -/
section SchmidtDecomposition
variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
/-- The index type of strictly positive Schmidt coefficients of a pure state $\ket{\psi}$ across
the bipartite cut $(I, I^c)$, defined as the support index type of $\rho_I$. -/
abbrev SchmidtIdx (ψ : FullState α) (I : Finset (Fin n)) : Type _ :=
  Matrix.SupportIdx (pureReducedPosSemidef ψ I)
/-- The Schmidt rank $S_I = |\mathrm{SchmidtIdx}\,\psi\,I|$ of a pure state $\ket{\psi}$ across
the bipartite cut $(I, I^c)$. -/
@[expose] def schmidtRank (ψ : FullState α) (I : Finset (Fin n)) : ℕ :=
  Fintype.card (SchmidtIdx ψ I)
theorem schmidtRank_def (ψ : FullState α) (I : Finset (Fin n)) :
    schmidtRank ψ I = Fintype.card (SchmidtIdx ψ I) := by rfl
/-- The $a$-th Schmidt singular value $\lambda_a = \sqrt{\mu_a} > 0$ of a pure state $\ket{\psi}$
across $(I, I^c)$, where $\mu_a$ is the $a$-th positive eigenvalue of $\rho_I$. -/
@[expose] def schmidtCoeff (ψ : FullState α) (I : Finset (Fin n)) (a : SchmidtIdx ψ I) : ℝ :=
  Real.sqrt ((pureReducedPosSemidef ψ I).isHermitian.eigenvalues a.1)
theorem schmidtCoeff_def (ψ : FullState α) (I : Finset (Fin n)) (a : SchmidtIdx ψ I) :
    schmidtCoeff ψ I a =
      Real.sqrt ((pureReducedPosSemidef ψ I).isHermitian.eigenvalues a.1) := by rfl
/-- Every Schmidt coefficient indexed by `SchmidtIdx ψ I` is strictly positive. -/
theorem schmidtCoeff_pos (ψ : FullState α) (I : Finset (Fin n)) (a : SchmidtIdx ψ I) :
    0 < schmidtCoeff ψ I a := Real.sqrt_pos.mpr a.2
/-- Every Schmidt coefficient indexed by `SchmidtIdx ψ I` is nonzero. -/
theorem schmidtCoeff_ne_zero (ψ : FullState α) (I : Finset (Fin n)) (a : SchmidtIdx ψ I) :
    schmidtCoeff ψ I a ≠ 0 := ne_of_gt (schmidtCoeff_pos ψ I a)
/-- The square of the $a$-th Schmidt coefficient equals the $a$-th positive eigenvalue of $\rho_I$.
-/
@[simp] theorem schmidtCoeff_sq (ψ : FullState α) (I : Finset (Fin n)) (a : SchmidtIdx ψ I) :
    schmidtCoeff ψ I a ^ 2 = (pureReducedPosSemidef ψ I).isHermitian.eigenvalues a.1 :=
  Real.sq_sqrt (le_of_lt a.2)
/-- The $a$-th left Schmidt eigenvector $\ket{\alpha_I} \in \mathcal{H}_I$ of $\ket{\psi}$ across
$(I, I^c)$. -/
def schmidtLeftVec (ψ : FullState α) (I : Finset (Fin n)) (a : SchmidtIdx ψ I) :
    SubsysState α I := supportEigenvector (pureReducedPosSemidef ψ I) a
theorem schmidtLeftVec_def (ψ : FullState α) (I : Finset (Fin n)) (a : SchmidtIdx ψ I) :
    schmidtLeftVec ψ I a = supportEigenvector (pureReducedPosSemidef ψ I) a := by rfl
@[simp, grind =] theorem schmidtLeftVec_apply (ψ : FullState α) (I : Finset (Fin n))
    (a : SchmidtIdx ψ I) (x : SubsysIdx α I) :
    schmidtLeftVec ψ I a x = Matrix.supportIsometry (pureReducedPosSemidef ψ I) x a := by rfl
/-- The $a$-th right Schmidt vector $\ket{\alpha_{I^c}} \in \mathcal{H}_{I^c}$ of $\ket{\psi}$
across $(I, I^c)$, defined by $\lambda_a^{-1} M_{\psi, I}^T \overline{\ket{\alpha_I}}$. -/
def schmidtRightVec (ψ : FullState α) (I : Finset (Fin n)) (a : SchmidtIdx ψ I) :
    SubsysState α Iᶜ := fun z ↦ ((schmidtCoeff ψ I a : ℂ))⁻¹ *
    ∑ x : SubsysIdx α I, stateCutMatrix ψ I x z * star (schmidtLeftVec ψ I a x)
theorem schmidtRightVec_def (ψ : FullState α) (I : Finset (Fin n)) (a : SchmidtIdx ψ I) :
    schmidtRightVec ψ I a = fun z ↦ ((schmidtCoeff ψ I a : ℂ))⁻¹ *
      ∑ x : SubsysIdx α I, stateCutMatrix ψ I x z * star (schmidtLeftVec ψ I a x) := by rfl
@[simp, grind =] theorem schmidtRightVec_apply (ψ : FullState α) (I : Finset (Fin n))
    (a : SchmidtIdx ψ I) (z : SubsysIdx α Iᶜ) : schmidtRightVec ψ I a z =
      ((schmidtCoeff ψ I a : ℂ))⁻¹ *
        ∑ x : SubsysIdx α I, stateCutMatrix ψ I x z * star (schmidtLeftVec ψ I a x) := by rfl
/-- Orthonormality of the left Schmidt vectors $\{\ket{\alpha_I}\}$. -/
theorem dotProduct_star_schmidtLeftVec (ψ : FullState α) (I : Finset (Fin n))
    (a b : SchmidtIdx ψ I) :
    star (schmidtLeftVec ψ I a) ⬝ᵥ schmidtLeftVec ψ I b = if a = b then 1 else 0 :=
  dotProduct_star_supportEigenvector (pureReducedPosSemidef ψ I) a b
/-- Every left Schmidt vector is normalized. -/
theorem isNormalizedState_schmidtLeftVec (ψ : FullState α) (I : Finset (Fin n))
    (a : SchmidtIdx ψ I) : IsNormalizedState (schmidtLeftVec ψ I a) :=
  isNormalizedState_supportEigenvector (pureReducedPosSemidef ψ I) a
/-- Spectral expansion $\rho_I = \sum_{a} \lambda_a^2 \ket{\alpha_I}\bra{\alpha_I}$ of the reduced
density matrix $\rho_I$ in the left Schmidt basis. -/
theorem reducedDensity_eq_sum_schmidtLeftVec (ψ : FullState α) (I : Finset (Fin n)) :
    reducedDensity (pureDensityMatrix ψ) I = ∑ a : SchmidtIdx ψ I,
      ((schmidtCoeff ψ I a ^ 2 : ℝ) : ℂ) • pureDensityMatrix (schmidtLeftVec ψ I a) := by
  simpa only [schmidtCoeff_sq, schmidtLeftVec_def] using
    eq_sum_eigenvalues_smul_pureDensityMatrix (pureReducedPosSemidef ψ I)
/-- Spectral expansion $s_I = \sum_a \ket{\alpha_I}\bra{\alpha_I}$ of the reduced support
projection $s_I$ in the left Schmidt basis. -/
theorem reducedSupportProj_eq_sum_schmidtLeftVec (ψ : FullState α) (I : Finset (Fin n)) :
    reducedSupportProj (pureDensityMatrix ψ) I =
      ∑ a : SchmidtIdx ψ I, pureDensityMatrix (schmidtLeftVec ψ I a) :=
  supportProj_eq_sum_pureDensityMatrix (pureReducedPosSemidef ψ I)
/-- For a normalized pure state $\ket{\psi}$, the squares of the Schmidt coefficients across any
cut $(I, I^c)$ sum to $1$. -/
theorem IsNormalizedState.sum_schmidtCoeff_sq {ψ : FullState α} (hψ : IsNormalizedState ψ)
    (I : Finset (Fin n)) : ∑ a : SchmidtIdx ψ I, schmidtCoeff ψ I a ^ 2 = 1 := by
  have htr : (reducedDensity (pureDensityMatrix ψ) I).trace = 1 := by
    rw [trace_reducedDensity, hψ.trace_pureDensityMatrix]
  rw [reducedDensity_eq_sum_schmidtLeftVec, trace_sum] at htr
  simp_rw [trace_smul, (isNormalizedState_schmidtLeftVec ψ I _).trace_pureDensityMatrix,
    smul_eq_mul, mul_one, ← Complex.ofReal_sum, ← Complex.ofReal_one, Complex.ofReal_inj] at htr
  exact htr
private theorem conjTranspose_supportIsometry_mul_reducedDensity_mul_supportIsometry
    (ψ : FullState α) (I : Finset (Fin n)) :
    (Matrix.supportIsometry (pureReducedPosSemidef ψ I))ᴴ *
        reducedDensity (pureDensityMatrix ψ) I *
        Matrix.supportIsometry (pureReducedPosSemidef ψ I) =
      Matrix.diagonal (fun a : SchmidtIdx ψ I ↦ ((schmidtCoeff ψ I a : ℂ) ^ 2)) := by
  let hρI := pureReducedPosSemidef ψ I
  let W := Matrix.supportIsometry hρI
  let D : Matrix (SchmidtIdx ψ I) (SchmidtIdx ψ I) ℂ :=
    Matrix.diagonal (fun a : SchmidtIdx ψ I ↦ (hρI.isHermitian.eigenvalues a.1 : ℂ))
  have hWW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hρI
  have hρ_eq : reducedDensity (pureDensityMatrix ψ) I = W * D * Wᴴ := by
    (conv_lhs =>
      rw [← Matrix.supportIsometry_conj_supportState hρI, Matrix.supportState_eq_diagonal]); rfl
  have hD : D = Matrix.diagonal (fun a : SchmidtIdx ψ I ↦ ((schmidtCoeff ψ I a : ℂ) ^ 2)) := by
    dsimp only [D]; congr 1; funext a; rw [← Complex.ofReal_pow, schmidtCoeff_sq]
  calc Wᴴ * reducedDensity (pureDensityMatrix ψ) I * W
      = (Wᴴ * W) * D * (Wᴴ * W) := by
        (conv_lhs => lhs; rhs; rw [hρ_eq]); simp only [Matrix.mul_assoc]
    _ = D := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
    _ = Matrix.diagonal (fun a : SchmidtIdx ψ I ↦ ((schmidtCoeff ψ I a : ℂ) ^ 2)) := hD
/-- Matrix representation $R_{a, z} = \ket{\alpha_{I^c}}(z)$ of the right Schmidt vectors across
$(I, I^c)$. -/
def schmidtRightMatrix (ψ : FullState α) (I : Finset (Fin n)) :
    Matrix (SchmidtIdx ψ I) (SubsysIdx α Iᶜ) ℂ :=
  Matrix.of fun a z ↦ schmidtRightVec ψ I a z
theorem schmidtRightMatrix_def (ψ : FullState α) (I : Finset (Fin n)) :
    schmidtRightMatrix ψ I = Matrix.of fun a z ↦ schmidtRightVec ψ I a z := by rfl
@[simp, grind =] theorem schmidtRightMatrix_apply (ψ : FullState α) (I : Finset (Fin n))
    (a : SchmidtIdx ψ I) (z : SubsysIdx α Iᶜ) :
    schmidtRightMatrix ψ I a z = schmidtRightVec ψ I a z := by rfl
/-- Factorization $R = D_\lambda^{-1} W^\dagger M_{\psi, I}$ of `schmidtRightMatrix` in terms of
the left support isometry $W$ and bipartite coefficient matrix $M_{\psi, I}$. -/
theorem schmidtRightMatrix_eq (ψ : FullState α) (I : Finset (Fin n)) :
    schmidtRightMatrix ψ I =
      Matrix.diagonal (fun a : SchmidtIdx ψ I ↦ ((schmidtCoeff ψ I a : ℂ))⁻¹) *
        (Matrix.supportIsometry (pureReducedPosSemidef ψ I))ᴴ * stateCutMatrix ψ I := by
  ext a z; rw [Matrix.mul_assoc, Matrix.diagonal_mul]
  simp only [schmidtRightMatrix_apply, schmidtRightVec_apply, Matrix.mul_apply,
    conjTranspose_apply, schmidtLeftVec_apply]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
private theorem diagonal_schmidtCoeff_mul_schmidtRightMatrix (ψ : FullState α)
    (I : Finset (Fin n)) : Matrix.diagonal (fun a : SchmidtIdx ψ I ↦ (schmidtCoeff ψ I a : ℂ)) *
      schmidtRightMatrix ψ I =
      (Matrix.supportIsometry (pureReducedPosSemidef ψ I))ᴴ * stateCutMatrix ψ I := by
  rw [schmidtRightMatrix_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun a : SchmidtIdx ψ I ↦ (schmidtCoeff ψ I a : ℂ) * ((schmidtCoeff ψ I a : ℂ))⁻¹) =
      fun _ ↦ 1 :=
    funext fun a ↦ mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (schmidtCoeff_ne_zero ψ I a))
  rw [hdiag, Matrix.diagonal_one, Matrix.one_mul]
/-- Co-isometry identity $R R^\dagger = 1$ for the right Schmidt matrix `schmidtRightMatrix ψ I`.
-/
@[simp] theorem schmidtRightMatrix_mul_conjTranspose (ψ : FullState α) (I : Finset (Fin n)) :
    schmidtRightMatrix ψ I * (schmidtRightMatrix ψ I)ᴴ = 1 := by
  let Dinv : Matrix (SchmidtIdx ψ I) (SchmidtIdx ψ I) ℂ :=
    Matrix.diagonal (fun a : SchmidtIdx ψ I ↦ ((schmidtCoeff ψ I a : ℂ))⁻¹)
  let W := Matrix.supportIsometry (pureReducedPosSemidef ψ I)
  let M := stateCutMatrix ψ I
  have hDinvH : Dinvᴴ = Dinv := by
    ext a b; dsimp only [Dinv]; by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab; simp [hab, hba]
  calc schmidtRightMatrix ψ I * (schmidtRightMatrix ψ I)ᴴ
      = (Dinv * Wᴴ * M) * (Dinv * Wᴴ * M)ᴴ := by rw [schmidtRightMatrix_eq]
    _ = Dinv * (Wᴴ * (M * Mᴴ) * W) * Dinv := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, hDinvH, Matrix.mul_assoc]
    _ = Dinv * Matrix.diagonal (fun a : SchmidtIdx ψ I ↦ ((schmidtCoeff ψ I a : ℂ) ^ 2)) * Dinv :=
        by
        rw [← reducedDensity_pureDensityMatrix_eq_mul_conjTranspose,
          conjTranspose_supportIsometry_mul_reducedDensity_mul_supportIsometry]
    _ = 1 := by
        dsimp only [Dinv]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        have hfun : (fun a : SchmidtIdx ψ I ↦
            ((schmidtCoeff ψ I a : ℂ))⁻¹ * (schmidtCoeff ψ I a : ℂ) ^ 2 *
              ((schmidtCoeff ψ I a : ℂ))⁻¹) = fun _ ↦ 1 := by
          ext a
          have hne : (schmidtCoeff ψ I a : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (schmidtCoeff_ne_zero ψ I a)
          rw [sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, mul_inv_cancel₀ hne]
        rw [hfun, Matrix.diagonal_one]
/-- Orthonormality of the right Schmidt vectors $\{\ket{\alpha_{I^c}}\}$. -/
theorem dotProduct_star_schmidtRightVec (ψ : FullState α) (I : Finset (Fin n))
    (a b : SchmidtIdx ψ I) :
    star (schmidtRightVec ψ I a) ⬝ᵥ schmidtRightVec ψ I b = if a = b then 1 else 0 := by
  have h := congr_fun₂ (schmidtRightMatrix_mul_conjTranspose ψ I) b a
  simp only [Matrix.mul_apply, conjTranspose_apply, schmidtRightMatrix_apply,
    Matrix.one_apply] at h
  simp only [dotProduct, Pi.star_apply]
  calc ∑ z, star (schmidtRightVec ψ I a z) * schmidtRightVec ψ I b z
      = ∑ z, schmidtRightVec ψ I b z * star (schmidtRightVec ψ I a z) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = if b = a then 1 else 0 := h
    _ = if a = b then 1 else 0 := if_congr eq_comm rfl rfl
/-- Every right Schmidt vector is normalized. -/
theorem isNormalizedState_schmidtRightVec (ψ : FullState α) (I : Finset (Fin n))
    (a : SchmidtIdx ψ I) : IsNormalizedState (schmidtRightVec ψ I a) := by
  simp [isNormalizedState_iff_dotProduct, dotProduct_star_schmidtRightVec]
/-- **Schmidt Decomposition of $M_{\psi, I}$**: $(M_{\psi, I})_{x, z} = \sum_a \lambda_a
\ket{\alpha_I}(x)\,\ket{\alpha_{I^c}}(z)$. -/
theorem stateCutMatrix_eq_sum_schmidt (ψ : FullState α) (I : Finset (Fin n))
    (x : SubsysIdx α I) (z : SubsysIdx α Iᶜ) : stateCutMatrix ψ I x z =
      ∑ a : SchmidtIdx ψ I,
        (schmidtCoeff ψ I a : ℂ) * schmidtLeftVec ψ I a x * schmidtRightVec ψ I a z := by
  let W := Matrix.supportIsometry (pureReducedPosSemidef ψ I)
  let D : Matrix (SchmidtIdx ψ I) (SchmidtIdx ψ I) ℂ :=
    Matrix.diagonal (fun a : SchmidtIdx ψ I ↦ (schmidtCoeff ψ I a : ℂ))
  have hmat : stateCutMatrix ψ I = W * (D * schmidtRightMatrix ψ I) := by
    rw [diagonal_schmidtCoeff_mul_schmidtRightMatrix, ← Matrix.mul_assoc,
      ← supportProj_of_posSemidef (pureReducedPosSemidef ψ I), ← reducedSupportProj_def,
      reducedSupportProj_mul_stateCutMatrix]
  have hxy := congr_fun₂ hmat x z; rw [hxy, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.diagonal_mul, schmidtLeftVec_apply, schmidtRightMatrix_apply]; ring
/-- **Schmidt Decomposition of $\ket{\psi}$ across $(I, I^c)$**: $\psi(u) = \sum_a \lambda_a
\ket{\alpha_I}(u|_I)\,\ket{\alpha_{I^c}}(u|_{I^c})$. -/
theorem apply_eq_sum_schmidt (ψ : FullState α) (I : Finset (Fin n)) (u : FullIdx α) : ψ u =
      ∑ a : SchmidtIdx ψ I, (schmidtCoeff ψ I a : ℂ) *
        schmidtLeftVec ψ I a (subsysSplit I u).1 * schmidtRightVec ψ I a (subsysSplit I u).2 := by
  have hu : u = (subsysSplit I).symm (subsysSplit I u) := ((subsysSplit I).symm_apply_apply u).symm
  (conv_lhs => rw [hu]); exact stateCutMatrix_eq_sum_schmidt ψ I (subsysSplit I u).1 _
/-- **Shuffle-Sign-Compensated Schmidt Decomposition of $\ket{\psi}$ across $(I, I^c)$**:
$\ket{\psi} = \sum_a (-1)^\sigma \lambda_a \ket{\alpha_I} \wotimes \ket{\alpha_{I^c}}$, where the
explicit factor $(-1)^\sigma = \mathrm{shuffleSign}\,I\,I^c$ cancels the shuffle sign inserted by
`wedgeTensorState`. -/
theorem apply_eq_sum_shuffleSign_wedgeTensorState_schmidt (ψ : FullState α) (I : Finset (Fin n))
    (u : FullIdx α) : ψ u = ∑ a : SchmidtIdx ψ I,
      (shuffleSign I Iᶜ : ℂ) * (schmidtCoeff ψ I a : ℂ) *
        wedgeTensorState I Iᶜ Finset.univ
          (schmidtLeftVec ψ I a) (schmidtRightVec ψ I a) (fullIdxEquivSubsysUniv u) := by
  rw [apply_eq_sum_schmidt ψ I u]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [wedgeTensorState_compl_apply]
  have hsign : (shuffleSign I Iᶜ : ℂ) * (shuffleSign I Iᶜ : ℂ) = 1 := by
    exact_mod_cast shuffleSign_mul_self I Iᶜ
  linear_combination -(schmidtCoeff ψ I a : ℂ) * schmidtLeftVec ψ I a (subsysSplit I u).1 *
    schmidtRightVec ψ I a (subsysSplit I u).2 * hsign
/-- Double Schmidt expansion of the pure-state density matrix $\rho = \ket{\psi}\bra{\psi}$ across
$(I, I^c)$: $\rho_{u, v} = \sum_{a, b} \lambda_a \lambda_b
\ket{\alpha_I}(u|_I)\overline{\ket{\beta_I}(v|_I)}\,
\ket{\alpha_{I^c}}(u|_{I^c})\overline{\ket{\beta_{I^c}}(v|_{I^c})}$. -/
theorem pureDensityMatrix_apply_eq_sum_schmidt (ψ : FullState α) (I : Finset (Fin n))
    (u v : FullIdx α) : pureDensityMatrix ψ u v = ∑ a : SchmidtIdx ψ I, ∑ b : SchmidtIdx ψ I,
      (schmidtCoeff ψ I a : ℂ) * (schmidtCoeff ψ I b : ℂ) *
        (schmidtLeftVec ψ I a (subsysSplit I u).1 *
          star (schmidtLeftVec ψ I b (subsysSplit I v).1)) *
        (schmidtRightVec ψ I a (subsysSplit I u).2 *
          star (schmidtRightVec ψ I b (subsysSplit I v).2)) := by
  rw [pureDensityMatrix_apply, apply_eq_sum_schmidt ψ I u, apply_eq_sum_schmidt ψ I v,
    star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
private lemma map_star_mul {l₁ l₂ l₃ : Type*} [Fintype l₂] (A : Matrix l₁ l₂ ℂ)
    (B : Matrix l₂ l₃ ℂ) : (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply]
/-- Spectral expansion $\rho_{I^c} = \sum_a \lambda_a^2 \ket{\alpha_{I^c}}\bra{\alpha_{I^c}}$ of
the complementary reduced density matrix $\rho_{I^c}$ in the right Schmidt basis. -/
theorem reducedDensity_compl_eq_sum_schmidtRightVec (ψ : FullState α) (I : Finset (Fin n)) :
    reducedDensity (pureDensityMatrix ψ) Iᶜ = ∑ a : SchmidtIdx ψ I,
      ((schmidtCoeff ψ I a ^ 2 : ℝ) : ℂ) • pureDensityMatrix (schmidtRightVec ψ I a) := by
  let W := Matrix.supportIsometry (pureReducedPosSemidef ψ I)
  let D : Matrix (SchmidtIdx ψ I) (SchmidtIdx ψ I) ℂ :=
    Matrix.diagonal (fun a : SchmidtIdx ψ I ↦ (schmidtCoeff ψ I a : ℂ))
  let R := schmidtRightMatrix ψ I
  have hM : stateCutMatrix ψ I = W * D * R := by
    rw [Matrix.mul_assoc, diagonal_schmidtCoeff_mul_schmidtRightMatrix, ← Matrix.mul_assoc,
      ← supportProj_of_posSemidef (pureReducedPosSemidef ψ I), ← reducedSupportProj_def,
      reducedSupportProj_mul_stateCutMatrix]
  have hWTW : Wᵀ * W.map star = 1 := by
    have h :=
      congrArg transpose (Matrix.conjTranspose_mul_supportIsometry (pureReducedPosSemidef ψ I))
    simpa only [transpose_mul, conjTranspose_transpose, transpose_one] using h
  have hDT : Dᵀ = D := diagonal_transpose _
  have hDstar : D.map star = D := by
    ext a b; dsimp only [D]; by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have hprod : (stateCutMatrix ψ I)ᵀ * (stateCutMatrix ψ I).map star =
      Rᵀ * (D * D) * R.map star := by
    rw [hM, transpose_mul, transpose_mul, map_star_mul, map_star_mul, hDT, hDstar]
    calc Rᵀ * (D * Wᵀ) * (W.map star * D * R.map star)
        = Rᵀ * D * (Wᵀ * W.map star) * D * R.map star := by simp only [Matrix.mul_assoc]
      _ = Rᵀ * (D * D) * R.map star := by rw [hWTW, Matrix.mul_one, Matrix.mul_assoc (Rᵀ) D D]
  rw [reducedDensity_compl_pureDensityMatrix_eq_transpose_mul_map_star, hprod]
  ext z₁ z₂; rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [D, R]; rw [Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal]
  simp only [transpose_apply, map_apply, schmidtRightMatrix_apply, Matrix.smul_apply,
    pureDensityMatrix_apply, smul_eq_mul, Complex.ofReal_pow]; ring
/-- Spectral expansion $s_{I^c} = \sum_a \ket{\alpha_{I^c}}\bra{\alpha_{I^c}}$ of the
complementary reduced support projection $s_{I^c}$ in the right Schmidt basis. -/
theorem reducedSupportProj_compl_eq_sum_schmidtRightVec (ψ : FullState α) (I : Finset (Fin n)) :
    reducedSupportProj (pureDensityMatrix ψ) Iᶜ =
      ∑ a : SchmidtIdx ψ I, pureDensityMatrix (schmidtRightVec ψ I a) := by
  let R := schmidtRightMatrix ψ I
  let P : SubsysOp α Iᶜ := Rᵀ * R.map star
  have hP_sum : P = ∑ a : SchmidtIdx ψ I, pureDensityMatrix (schmidtRightVec ψ I a) := by
    ext z₁ z₂; simp [P, R, Matrix.mul_apply, Matrix.sum_apply]
  have hRR : R.map star * Rᵀ = 1 := by
    ext a b
    simpa only [R, Matrix.mul_apply, map_apply, transpose_apply, schmidtRightMatrix_apply,
      Matrix.one_apply, dotProduct, Pi.star_apply] using dotProduct_star_schmidtRightVec ψ I a b
  let Dsq : Matrix (SchmidtIdx ψ I) (SchmidtIdx ψ I) ℂ :=
    Matrix.diagonal (fun a : SchmidtIdx ψ I ↦ ((schmidtCoeff ψ I a ^ 2 : ℝ) : ℂ))
  let DinvSq : Matrix (SchmidtIdx ψ I) (SchmidtIdx ψ I) ℂ :=
    Matrix.diagonal (fun a : SchmidtIdx ψ I ↦ (((schmidtCoeff ψ I a ^ 2 : ℝ) : ℂ))⁻¹)
  have hρIc : reducedDensity (pureDensityMatrix ψ) Iᶜ = Rᵀ * Dsq * R.map star := by
    rw [reducedDensity_compl_eq_sum_schmidtRightVec]
    ext z₁ z₂; rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [Dsq, R]; rw [Matrix.mul_diagonal]
    simp only [transpose_apply, map_apply, schmidtRightMatrix_apply, Matrix.smul_apply,
      pureDensityMatrix_apply, smul_eq_mul]; ring
  have hP_mul_ρ : (1 - P) * reducedDensity (pureDensityMatrix ψ) Iᶜ = 0 := by
    have h1 : P * reducedDensity (pureDensityMatrix ψ) Iᶜ =
        reducedDensity (pureDensityMatrix ψ) Iᶜ := by
      rw [hρIc]
      calc (Rᵀ * R.map star) * (Rᵀ * Dsq * R.map star)
          = Rᵀ * (R.map star * Rᵀ) * Dsq * R.map star := by simp only [Matrix.mul_assoc]
        _ = Rᵀ * Dsq * R.map star := by rw [hRR, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.one_mul, h1, sub_self]
  have hPSD : (reducedDensity (pureDensityMatrix ψ) Iᶜ).PosSemidef := pureReducedPosSemidef ψ Iᶜ
  have hP_mul_s : P * reducedSupportProj (pureDensityMatrix ψ) Iᶜ =
      reducedSupportProj (pureDensityMatrix ψ) Iᶜ := by
    have h := (mul_supportProj_eq_zero_iff hPSD (1 - P)).mpr hP_mul_ρ
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h; exact h.symm
  have hPH : Pᴴ = P := by
    rw [hP_sum, conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ ↦ pureDensityMatrix_conjTranspose _
  have hs_mul_P : reducedSupportProj (pureDensityMatrix ψ) Iᶜ * P =
      reducedSupportProj (pureDensityMatrix ψ) Iᶜ := by
    have h := congrArg conjTranspose hP_mul_s
    simpa only [conjTranspose_mul, hPH, reducedSupportProj_conjTranspose] using h
  have hs_mul_P_eq_P : reducedSupportProj (pureDensityMatrix ψ) Iᶜ * P = P := by
    rw [reducedSupportProj_def, (supportProj_mul_eq_self_iff hPSD P).mpr]
    refine ⟨Rᵀ * DinvSq * R.map star, ?_⟩; rw [hρIc]
    have hDD : Dsq * DinvSq = 1 := by
      dsimp only [Dsq, DinvSq]; rw [Matrix.diagonal_mul_diagonal]
      have hfun : (fun a : SchmidtIdx ψ I ↦
          ((schmidtCoeff ψ I a ^ 2 : ℝ) : ℂ) * (((schmidtCoeff ψ I a ^ 2 : ℝ) : ℂ))⁻¹) =
          fun _ ↦ 1 :=
        funext fun a ↦ mul_inv_cancel₀
          (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (schmidtCoeff_ne_zero ψ I a)))
      rw [hfun, Matrix.diagonal_one]
    exact (calc (Rᵀ * Dsq * R.map star) * (Rᵀ * DinvSq * R.map star)
        = Rᵀ * Dsq * (R.map star * Rᵀ) * DinvSq * R.map star := by simp only [Matrix.mul_assoc]
      _ = Rᵀ * (Dsq * DinvSq) * R.map star := by
          rw [hRR, Matrix.mul_one, Matrix.mul_assoc (Rᵀ) Dsq DinvSq]
      _ = P := by rw [hDD, Matrix.mul_one]).symm
  rw [← hP_sum, ← hs_mul_P, hs_mul_P_eq_P]
end SchmidtDecomposition

/-! ### 3. Dimensions of Reduced Images and Spaces of Entanglement $k$-Forms -/
section DimensionsAndFormIsomorphism
variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
/-- For any pure state $\ket{\psi}$ and subsystem $I$, $\mathrm{Tr}(s_{I^c}) = \mathrm{Tr}(s_I)$. -/
theorem trace_reducedSupportProj_compl (ψ : FullState α) (I : Finset (Fin n)) :
    (reducedSupportProj (pureDensityMatrix ψ) Iᶜ).trace =
      (reducedSupportProj (pureDensityMatrix ψ) I).trace := by
  rw [reducedSupportProj_compl_eq_sum_schmidtRightVec,
    reducedSupportProj_eq_sum_schmidtLeftVec, trace_sum, trace_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [(isNormalizedState_schmidtRightVec ψ I a).trace_pureDensityMatrix,
    (isNormalizedState_schmidtLeftVec ψ I a).trace_pureDensityMatrix]
/-- For any pure state $\ket{\psi}$, the Schmidt rank across $(I^c, I^{cc})$ equals the Schmidt
rank across $(I, I^c)$. -/
@[simp] theorem schmidtRank_compl (ψ : FullState α) (I : Finset (Fin n)) :
    schmidtRank ψ Iᶜ = schmidtRank ψ I := by
  have htr := trace_reducedSupportProj_compl ψ I
  rw [reducedSupportProj_def, reducedSupportProj_def,
    trace_supportProj (pureReducedPosSemidef ψ Iᶜ),
    trace_supportProj (pureReducedPosSemidef ψ I)] at htr
  exact Nat.cast_injective htr
/-- For any positive semidefinite matrix $\rho$, the image of $\rho$ coincides with the image of
its support projection $s_\rho$. -/
theorem range_toLin_eq_range_toLin_supportProj {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    LinearMap.range (Matrix.toLin' ρ) = LinearMap.range (Matrix.toLin' (supportProj ρ)) := by
  apply le_antisymm
  · (conv_lhs => rw [← supportProj_mul_of_posSemidef hρ, Matrix.toLin'_mul])
    exact LinearMap.range_comp_le_range _ _
  · (conv_lhs => rw [← mul_supportPseudoinv hρ, Matrix.toLin'_mul])
    exact LinearMap.range_comp_le_range _ _
/-- For any positive semidefinite matrix $\rho$, the dimension of $\mathrm{im}(\rho)$ equals the
cardinality of `Matrix.SupportIdx hρ`. -/
theorem finrank_range_toLin_of_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' ρ)) = Fintype.card (Matrix.SupportIdx hρ) := by
  let W := Matrix.supportIsometry hρ
  have hWW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hρ
  have hrange : LinearMap.range (Matrix.toLin' ρ) = LinearMap.range (Matrix.toLin' W) := by
    rw [range_toLin_eq_range_toLin_supportProj hρ, supportProj_of_posSemidef hρ]
    apply le_antisymm
    · rw [Matrix.toLin'_mul]; exact LinearMap.range_comp_le_range _ _
    · have hW : W = (W * Wᴴ) * W := by rw [Matrix.mul_assoc, hWW, Matrix.mul_one]
      (conv_lhs => rw [hW, Matrix.toLin'_mul])
      exact LinearMap.range_comp_le_range _ _
  have hinj : Function.Injective (Matrix.toLin' W) := by
    intro u v huv
    have hleft : Matrix.toLin' Wᴴ (Matrix.toLin' W u) = Matrix.toLin' Wᴴ (Matrix.toLin' W v) :=
      congrArg (Matrix.toLin' Wᴴ) huv
    simpa only [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hWW, Matrix.toLin'_one,
      LinearMap.id_apply] using hleft
  rw [hrange, ← (LinearEquiv.ofInjective (Matrix.toLin' W) hinj).finrank_eq, Module.finrank_pi]
/-- For any pure state $\ket{\psi}$ and subsystem $I$, $\dim_{\mathbb{C}} \mathrm{im}(\rho_I)$
equals the Schmidt rank $S_I$. -/
theorem finrank_range_toLin_reducedDensity (ψ : FullState α) (I : Finset (Fin n)) :
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' (reducedDensity (pureDensityMatrix ψ) I))) =
      schmidtRank ψ I := finrank_range_toLin_of_posSemidef (pureReducedPosSemidef ψ I)
/-- **Equality of Reduced Image Dimensions**: for any pure state $\ket{\psi}$ and subsystem $I
\subseteq \{1, \ldots, n\}$, $\dim_{\mathbb{C}} \mathrm{im}(\rho_I) = \dim_{\mathbb{C}}
\mathrm{im}(\rho_{I^c})$. -/
theorem finrank_range_toLin_reducedDensity_compl (ψ : FullState α) (I : Finset (Fin n)) :
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' (reducedDensity (pureDensityMatrix ψ) I))) =
      Module.finrank ℂ
        (LinearMap.range (Matrix.toLin' (reducedDensity (pureDensityMatrix ψ) Iᶜ))) := by
  rw [finrank_range_toLin_reducedDensity, finrank_range_toLin_reducedDensity, schmidtRank_compl]
/-- Canonical $\mathbb{C}$-linear equivalence between the restricted subsystem operator space
$\Omega^{|I|}(\rho_I)$ and the space of $S_I \times S_I$ complex matrices on the support of
$\rho_I$, given by $\mathcal{O} \mapsto W^\dagger \mathcal{O} W$ and $A \mapsto W A W^\dagger$. -/
def subsysFormEquivSupportMatrix {ρ : FullOp α} (hρ : ρ.PosSemidef) (I : Finset (Fin n)) :
    SubsysFormSubmodule ρ I ≃ₗ[ℂ]
      Matrix (Matrix.SupportIdx (PosSemidef.reducedDensity hρ I))
        (Matrix.SupportIdx (PosSemidef.reducedDensity hρ I)) ℂ where
  toFun O := (Matrix.supportIsometry (PosSemidef.reducedDensity hρ I))ᴴ * O.1 *
    Matrix.supportIsometry (PosSemidef.reducedDensity hρ I)
  map_add' O₁ O₂ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c O := by simp [Matrix.mul_smul, Matrix.smul_mul]
  invFun A := ⟨Matrix.supportIsometry (PosSemidef.reducedDensity hρ I) * A *
      (Matrix.supportIsometry (PosSemidef.reducedDensity hρ I))ᴴ, by
    let hρI := PosSemidef.reducedDensity hρ I; let W := Matrix.supportIsometry hρI
    have hWW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hρI
    rw [mem_subsysFormSubmodule_iff, restrictOp_def, supportProj_of_posSemidef hρI]
    calc (W * Wᴴ) * (W * A * Wᴴ) * (W * Wᴴ)
        = W * (Wᴴ * W) * A * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * A * Wᴴ := by rw [hWW, Matrix.mul_one, Matrix.mul_one]⟩
  left_inv O := by
    apply Subtype.ext; let hρI := PosSemidef.reducedDensity hρ I
    let W := Matrix.supportIsometry hρI; dsimp only
    calc W * (Wᴴ * O.1 * W) * Wᴴ
        = (W * Wᴴ) * O.1 * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
      _ = restrictOp (reducedDensity ρ I) O.1 := by
          rw [restrictOp_def, supportProj_of_posSemidef hρI]
      _ = O.1 := mem_subsysFormSubmodule_iff.mp O.2
  right_inv A := by
    let hρI := PosSemidef.reducedDensity hρ I; let W := Matrix.supportIsometry hρI
    have hWW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hρI; dsimp only
    calc Wᴴ * (W * A * Wᴴ) * W
        = (Wᴴ * W) * A * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
@[simp, grind =] theorem subsysFormEquivSupportMatrix_apply {ρ : FullOp α} (hρ : ρ.PosSemidef)
    (I : Finset (Fin n)) (O : SubsysFormSubmodule ρ I) : subsysFormEquivSupportMatrix hρ I O =
      (Matrix.supportIsometry (PosSemidef.reducedDensity hρ I))ᴴ * O.1 *
        Matrix.supportIsometry (PosSemidef.reducedDensity hρ I) := by rfl
@[simp, grind =] theorem subsysFormEquivSupportMatrix_symm_coe {ρ : FullOp α} (hρ : ρ.PosSemidef)
    (I : Finset (Fin n)) (A : Matrix (Matrix.SupportIdx (PosSemidef.reducedDensity hρ I))
      (Matrix.SupportIdx (PosSemidef.reducedDensity hρ I)) ℂ) :
    ((subsysFormEquivSupportMatrix hρ I).symm A).1 =
      Matrix.supportIsometry (PosSemidef.reducedDensity hρ I) * A *
        (Matrix.supportIsometry (PosSemidef.reducedDensity hρ I))ᴴ := by rfl
/-- The dimension of the restricted subsystem operator space $\Omega^{|I|}(\rho_I)$ is $S_I^2$. -/
theorem finrank_subsysFormSubmodule {ρ : FullOp α} (hρ : ρ.PosSemidef) (I : Finset (Fin n)) :
    Module.finrank ℂ (SubsysFormSubmodule ρ I) =
      Fintype.card (Matrix.SupportIdx (PosSemidef.reducedDensity hρ I)) ^ 2 := by
  rw [(subsysFormEquivSupportMatrix hρ I).finrank_eq, Module.finrank_matrix,
    Module.finrank_self, mul_one, sq]
/-- For a pure state $\ket{\psi}$, $\dim_{\mathbb{C}} \Omega^{|I|}(\rho_I) = S_I^2$. -/
theorem finrank_subsysFormSubmodule_pureDensityMatrix (ψ : FullState α) (I : Finset (Fin n)) :
    Module.finrank ℂ (SubsysFormSubmodule (pureDensityMatrix ψ) I) = schmidtRank ψ I ^ 2 :=
  finrank_subsysFormSubmodule (posSemidef_pureDensityMatrix ψ) I
/-- Canonical $\mathbb{C}$-linear equivalence $\Omega^k(\rho) \simeq_{\mathbb{C}} \prod_{|I| = k}
\Omega^k(\rho_I)$. -/
def entanglementFormEquivPiSubsysForm (ρ : FullOp α) (k : ℕ) :
    EntanglementForm ρ k ≃ₗ[ℂ]
      ∀ I : {I : Finset (Fin n) // I.card = k}, SubsysFormSubmodule ρ I.1 where
  toFun ω I := ⟨ω.1 I, mem_subsysFormSubmodule_iff.mpr (ω.2 I)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun I ↦ (f I).1, fun I ↦ mem_subsysFormSubmodule_iff.mp (f I).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp, grind =] theorem entanglementFormEquivPiSubsysForm_apply_coe (ρ : FullOp α) (k : ℕ)
    (ω : EntanglementForm ρ k) (I : {I : Finset (Fin n) // I.card = k}) :
    ((entanglementFormEquivPiSubsysForm ρ k ω) I).1 = ω.1 I := by rfl
/-- For any positive semidefinite state $\rho$, $\dim_{\mathbb{C}} \Omega^k(\rho) = \sum_{|I| = k}
(\dim \mathrm{im}(\rho_I))^2$. -/
theorem finrank_entanglementForm {ρ : FullOp α} (hρ : ρ.PosSemidef) (k : ℕ) :
    Module.finrank ℂ (EntanglementForm ρ k) = ∑ I : {I : Finset (Fin n) // I.card = k},
      Fintype.card (Matrix.SupportIdx (PosSemidef.reducedDensity hρ I.1)) ^ 2 := by
  rw [(entanglementFormEquivPiSubsysForm ρ k).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun I _ ↦ finrank_subsysFormSubmodule hρ I.1
/-- For any pure state $\ket{\psi}$, $\dim_{\mathbb{C}} \Omega^k(\ket{\psi}\bra{\psi}) =
\sum_{|I| = k} S_I^2$. -/
theorem finrank_entanglementForm_pureDensityMatrix (ψ : FullState α) (k : ℕ) :
    Module.finrank ℂ (EntanglementForm (pureDensityMatrix ψ) k) =
      ∑ I : {I : Finset (Fin n) // I.card = k}, schmidtRank ψ I.1 ^ 2 :=
  finrank_entanglementForm (posSemidef_pureDensityMatrix ψ) k
/-- Complementation equivalence $\{I \subseteq \{1, \ldots, n\} \mid |I| = k\} \simeq \{J \subseteq
\{1, \ldots, n\} \mid |J| = n - k\}$ for $k \le n$. -/
def complCardEquiv {k : ℕ} (hk : k ≤ n) :
    {I : Finset (Fin n) // I.card = k} ≃ {J : Finset (Fin n) // J.card = n - k} where
  toFun I := ⟨I.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, I.2]⟩
  invFun J := ⟨J.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, J.2, Nat.sub_sub_self hk]⟩
  left_inv I := Subtype.ext (compl_compl I.1)
  right_inv J := Subtype.ext (compl_compl J.1)
@[simp, grind =] theorem complCardEquiv_apply_coe {k : ℕ} (hk : k ≤ n)
    (I : {I : Finset (Fin n) // I.card = k}) : (complCardEquiv hk I).1 = I.1ᶜ := by rfl
/-- **Symmetry of Dimensions of Entanglement $k$-Form Spaces**: for any pure state $\ket{\psi}$ and
$k \le n$, $\dim_{\mathbb{C}} \Omega^k(\ket{\psi}\bra{\psi}) = \dim_{\mathbb{C}}
\Omega^{n-k}(\ket{\psi}\bra{\psi})$. -/
theorem finrank_entanglementForm_eq_sub (ψ : FullState α) {k : ℕ} (hk : k ≤ n) :
    Module.finrank ℂ (EntanglementForm (pureDensityMatrix ψ) k) =
      Module.finrank ℂ (EntanglementForm (pureDensityMatrix ψ) (n - k)) := by
  rw [finrank_entanglementForm_pureDensityMatrix, finrank_entanglementForm_pureDensityMatrix,
    ← Equiv.sum_comp (complCardEquiv hk)]
  refine Finset.sum_congr rfl fun I _ ↦ ?_; rw [complCardEquiv_apply_coe, schmidtRank_compl]
/-- For any pure state $\ket{\psi}$ and $k \le n$, the vector spaces
$\Omega^k(\ket{\psi}\bra{\psi})$ and $\Omega^{n-k}(\ket{\psi}\bra{\psi})$ are
$\mathbb{C}$-linearly isomorphic. -/
theorem nonempty_entanglementFormLinearEquiv_sub (ψ : FullState α) {k : ℕ} (hk : k ≤ n) :
    Nonempty (EntanglementForm (pureDensityMatrix ψ) k ≃ₗ[ℂ]
      EntanglementForm (pureDensityMatrix ψ) (n - k)) :=
  Module.nonempty_linearEquiv_iff_lift_rank_eq.mpr <| by
    simpa only [Cardinal.lift_id, ← Module.finrank_eq_rank] using
      congrArg Nat.cast (finrank_entanglementForm_eq_sub ψ hk)
/-- For a normalized pure state $\ket{\psi}$, the empty-subsystem Schmidt rank is $1$. -/
@[simp] theorem IsNormalizedState.schmidtRank_empty {ψ : FullState α} (hψ : IsNormalizedState ψ) :
    schmidtRank ψ ∅ = 1 := by
  have htr := trace_supportProj (pureReducedPosSemidef ψ ∅)
  rw [← reducedSupportProj_def,
    reducedSupportProj_empty_of_isDensityMatrix hψ.isDensityMatrix_pureDensityMatrix,
    trace_one, Fintype.card_unique] at htr
  exact_mod_cast htr.symm
/-- For a normalized pure state $\ket{\psi}$, the full-system Schmidt rank across $(\mathrm{univ},
\emptyset)$ is $1$. -/
@[simp] theorem IsNormalizedState.schmidtRank_univ {ψ : FullState α} (hψ : IsNormalizedState ψ) :
    schmidtRank ψ Finset.univ = 1 := by
  have huniv : (Finset.univ : Finset (Fin n)) = ∅ᶜ := by ext i; simp
  rw [huniv, schmidtRank_compl, hψ.schmidtRank_empty]
/-- For a normalized pure state $\ket{\psi}$ and any subsystem $I$, the Schmidt rank $S_I$ is at
least $1$. -/
theorem IsNormalizedState.one_le_schmidtRank {ψ : FullState α} (hψ : IsNormalizedState ψ)
    (I : Finset (Fin n)) : 1 ≤ schmidtRank ψ I := by
  by_contra hlt; have h0 : schmidtRank ψ I = 0 := by omega
  have hempty : IsEmpty (SchmidtIdx ψ I) := Fintype.card_eq_zero_iff.mp h0
  have htr : (reducedDensity (pureDensityMatrix ψ) I).trace = 1 := by
    rw [trace_reducedDensity, hψ.trace_pureDensityMatrix]
  rw [reducedDensity_eq_sum_schmidtLeftVec, Finset.univ_eq_empty, Finset.sum_empty,
    trace_zero] at htr
  exact zero_ne_one htr
/-- For a normalized pure state $\ket{\psi}$ and any subsystem $I$, the reduced support projection
$s_I$ is nonzero. -/
theorem IsNormalizedState.reducedSupportProj_ne_zero {ψ : FullState α} (hψ : IsNormalizedState ψ)
    (I : Finset (Fin n)) : reducedSupportProj (pureDensityMatrix ψ) I ≠ 0 := by
  intro h0; have htr := trace_supportProj (pureReducedPosSemidef ψ I)
  rw [← reducedSupportProj_def, h0, trace_zero] at htr
  exact (ne_of_gt (Nat.cast_pos.mpr (hψ.one_le_schmidtRank I))) htr.symm
/-- Every normalized product state $\ket{\psi} = \bigotimes_{i=1}^n \ket{\varphi_i}$ has Schmidt
rank $1$ across every subsystem cut $(I, I^c)$. -/
theorem IsNormalizedState.schmidtRank_eq_one_of_isProductState {ψ : FullState α}
    (hψ : IsNormalizedState ψ) (hprod : IsProductState ψ) (I : Finset (Fin n)) :
    schmidtRank ψ I = 1 := by
  obtain ⟨φ, rfl⟩ := isProductState_iff.mp hprod
  let φI : SubsysState α I := fun x ↦ ∏ i : I, φ i.1 (x i)
  let φIc : SubsysState α Iᶜ := fun z ↦ ∏ i : (Iᶜ : Finset (Fin n)), φ i.1 (z i)
  let c : ℂ := ∑ z : SubsysIdx α Iᶜ, φIc z * star (φIc z)
  have hρI_eq : reducedDensity (pureDensityMatrix (productState φ)) I =
      c • pureDensityMatrix φI := by
    rw [reducedDensity_pureDensityMatrix_eq_mul_conjTranspose]
    ext x y; rw [Matrix.mul_apply, Matrix.smul_apply, pureDensityMatrix_apply, smul_eq_mul]
    simp only [conjTranspose_apply, stateCutMatrix_productState_apply, star_mul]
    dsimp only [c, φI, φIc]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  have htr1 : (reducedDensity (pureDensityMatrix (productState φ)) I).trace = 1 := by
    rw [trace_reducedDensity, hψ.trace_pureDensityMatrix]
  have hct : c * (∑ x : SubsysIdx α I, φI x * star (φI x)) = 1 := by
    have h := htr1
    rw [hρI_eq, trace_smul, Papers.arxiv_2410_12529.trace_pureDensityMatrix, smul_eq_mul] at h
    exact h
  have hIdem : reducedDensity (pureDensityMatrix (productState φ)) I *
      reducedDensity (pureDensityMatrix (productState φ)) I =
      reducedDensity (pureDensityMatrix (productState φ)) I := by
    calc reducedDensity (pureDensityMatrix (productState φ)) I *
          reducedDensity (pureDensityMatrix (productState φ)) I
        = (c • pureDensityMatrix φI) * (c • pureDensityMatrix φI) := by rw [hρI_eq]
      _ = (c * c) • (pureDensityMatrix φI * pureDensityMatrix φI) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((c * ∑ x : SubsysIdx α I, φI x * star (φI x)) * c) • pureDensityMatrix φI := by
          rw [Papers.arxiv_2410_12529.pureDensityMatrix_mul_self, smul_smul]; congr 1; ring
      _ = reducedDensity (pureDensityMatrix (productState φ)) I := by
          rw [hct, one_mul, ← hρI_eq]
  have hsupp : supportProj (reducedDensity (pureDensityMatrix (productState φ)) I) =
      reducedDensity (pureDensityMatrix (productState φ)) I :=
    supportProj_eq_self_of_isHermitian_of_mul_self
      (pureReducedPosSemidef (productState φ) I).isHermitian hIdem
  have hcard := trace_supportProj (pureReducedPosSemidef (productState φ) I)
  rw [hsupp, htr1] at hcard; exact_mod_cast hcard.symm
end DimensionsAndFormIsomorphism

/-! ### 4. Bipartite Cohomology Dimension and Entanglement Detection -/
section BipartiteCohomologyDimension
variable {α : Fin 2 → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
/-- In a bipartite system ($n = 2$), for any pure state $\ket{\psi_{AB}}$ with Schmidt rank
$S = \mathrm{schmidtRank}\,\psi\,\{0\}$, $\dim_{\mathbb{C}} \Omega^1(\rho_{AB}) = 2 S^2$. -/
theorem bipartite_finrank_entanglementForm_one (ψ : FullState α) :
    Module.finrank ℂ (EntanglementForm (pureDensityMatrix ψ) 1) = 2 * schmidtRank ψ {0} ^ 2 := by
  rw [finrank_entanglementForm_pureDensityMatrix]
  let i₀ : {I : Finset (Fin 2) // I.card = 1} := ⟨{0}, rfl⟩
  let i₁ : {I : Finset (Fin 2) // I.card = 1} := ⟨{1}, rfl⟩
  have hne : i₀ ≠ i₁ := by decide
  have huniv : (Finset.univ : Finset {I : Finset (Fin 2) // I.card = 1}) = {i₀, i₁} := by decide
  have hcompl : ({1} : Finset (Fin 2)) = ({0} : Finset (Fin 2))ᶜ := by decide
  rw [huniv, Finset.sum_pair hne]; dsimp only [i₀, i₁]; rw [hcompl, schmidtRank_compl, two_mul]
/-- In a bipartite system ($n = 2$), for any normalized pure state $\ket{\psi_{AB}}$,
$\dim_{\mathbb{C}} \Omega^2(\rho_{AB}) = 1$. -/
theorem bipartite_finrank_entanglementForm_two {ψ : FullState α} (hψ : IsNormalizedState ψ) :
    Module.finrank ℂ (EntanglementForm (pureDensityMatrix ψ) 2) = 1 := by
  rw [finrank_entanglementForm_pureDensityMatrix]
  let i₂ : {I : Finset (Fin 2) // I.card = 2} := ⟨Finset.univ, rfl⟩
  have huniv : (Finset.univ : Finset {I : Finset (Fin 2) // I.card = 2}) = {i₂} := by decide
  rw [huniv, Finset.sum_singleton]; dsimp only [i₂]; rw [hψ.schmidtRank_univ, one_pow]
/-- **Bipartite First Entanglement Cohomology Dimension Formula**: for any normalized bipartite
pure state $\ket{\psi_{AB}}$ ($n = 2$) with Schmidt rank $S = \mathrm{schmidtRank}\,\psi\,\{0\}$,
$\dim_{\mathbb{C}} H^1(\ket{\psi_{AB}}\bra{\psi_{AB}}) = 2(S^2 - 1)$. -/
theorem bipartite_finrank_entanglementCohomology_one {ψ : FullState α}
    (hψ : IsNormalizedState ψ) :
    Module.finrank ℂ (EntanglementCohomology (pureDensityMatrix ψ) 1) =
      2 * (schmidtRank ψ {0} ^ 2 - 1) := by
  let ρ := pureDensityMatrix ψ
  have hS : 1 ≤ schmidtRank ψ {0} := hψ.one_le_schmidtRank {0}
  have hS2 : 1 ≤ schmidtRank ψ {0} ^ 2 := by nlinarith
  have hd0_inj : Function.Injective (coboundaryZero ρ) := by
    intro c₁ c₂ hc
    have hsub : coboundaryZero ρ (c₁ - c₂) = 0 := by rw [map_sub, hc, sub_self]
    have hcomp := congrFun (congrArg Subtype.val hsub) ⟨{0}, rfl⟩
    simp only [coboundaryZero_coe, ZeroMemClass.coe_zero, Pi.zero_apply, smul_eq_zero] at hcomp
    exact hcomp.elim sub_eq_zero.mp fun hproj ↦ (hψ.reducedSupportProj_ne_zero {0} hproj).elim
  have hrange_d0 : ExactFormSubmodule ρ 1 = LinearMap.range (coboundaryZero ρ) := by
    rw [exactFormSubmodule_succ,
      ← entanglementDiff_zero_comp_entanglementFormZeroEquiv hψ.isDensityMatrix_pureDensityMatrix,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  have hfin_exact : Module.finrank ℂ (ExactFormSubmodule ρ 1) = 1 := by
    rw [hrange_d0, ← (LinearEquiv.ofInjective (coboundaryZero ρ) hd0_inj).finrank_eq,
      Module.finrank_self]
  let ω₁ : EntanglementForm ρ 1 :=
    mkEntanglementForm ρ 1 (fun I ↦ if I.1 = {1} then reducedSupportProj ρ I.1 else 0)
  have hω₁_0 : ω₁.1 ⟨{0}, Finset.card_singleton 0⟩ = 0 := by
    simp [ω₁, (by decide : ({0} : Finset (Fin 2)) ≠ {1})]
  have hω₁_1 : ω₁.1 ⟨{1}, Finset.card_singleton 1⟩ = reducedSupportProj ρ {1} := by
    simp [ω₁, reducedSupportProj_def]
  have hd1_ω₁ : (entanglementDiff ρ 1 ω₁).1 ⟨Finset.univ, rfl⟩ =
      reducedSupportProj ρ Finset.univ := by
    have huniv01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hlt01 : (0 : Fin 2) < 1 := by decide
    have hU : ({0} : Finset (Fin 2)) ∪ {1} = Finset.univ := by decide
    have hD : Disjoint ({0} : Finset (Fin 2)) {1} := by decide
    rw [entanglementDiff_one_pair ρ ω₁ hlt01 ⟨Finset.univ, rfl⟩ huniv01, hω₁_0, hω₁_1,
      wedgeTensor_zero_left, sub_zero,
      wedgeTensor_one_left_of_union_eq_of_disjoint hU hD (Finset.subset_univ {1}),
      (shuffleSign_singleton_pair_of_lt hlt01).1, Int.cast_one, one_smul, restrictOp_def,
      ← reducedSupportProj_def, mul_liftSubsysOp_reducedSupportProj (posSemidef_pureDensityMatrix ψ)
        (Finset.subset_univ {1}), reducedSupportProj_mul_self]
  have hd1_ne : entanglementDiff ρ 1 ω₁ ≠ 0 := by
    intro h0; have h := congrFun (congrArg Subtype.val h0) ⟨Finset.univ, rfl⟩
    rw [hd1_ω₁] at h; exact hψ.reducedSupportProj_ne_zero Finset.univ h
  have hfin_range_d1 : Module.finrank ℂ (LinearMap.range (entanglementDiff ρ 1)) = 1 := by
    apply le_antisymm
    · exact (Submodule.finrank_le _).trans_eq (bipartite_finrank_entanglementForm_two hψ)
    · by_contra hlt; have h0 : Module.finrank ℂ (LinearMap.range (entanglementDiff ρ 1)) = 0 := by
        omega
      have hbot : LinearMap.range (entanglementDiff ρ 1) = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hmem : entanglementDiff ρ 1 ω₁ ∈ (⊥ : Submodule ℂ (EntanglementForm ρ 2)) :=
        hbot ▸ LinearMap.mem_range_self (entanglementDiff ρ 1) ω₁
      exact hd1_ne ((Submodule.mem_bot ℂ).mp hmem)
  have hfin_closed : Module.finrank ℂ (ClosedFormSubmodule ρ 1) =
      2 * schmidtRank ψ {0} ^ 2 - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (entanglementDiff ρ 1)
    rw [hfin_range_d1, bipartite_finrank_entanglementForm_one] at hrn
    rw [closedFormSubmodule_def]; omega
  have hcomap_finrank : Module.finrank ℂ
      ((ExactFormSubmodule ρ 1).comap (ClosedFormSubmodule ρ 1).subtype) = 1 := by
    have hle := exact_le_closed (posSemidef_pureDensityMatrix ψ) 1
    let e : (ExactFormSubmodule ρ 1).comap (ClosedFormSubmodule ρ 1).subtype ≃ₗ[ℂ]
        ExactFormSubmodule ρ 1 :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, hfin_exact]
  have hquot := Submodule.finrank_quotient_add_finrank
    ((ExactFormSubmodule ρ 1).comap (ClosedFormSubmodule ρ 1).subtype)
  rw [hcomap_finrank, hfin_closed] at hquot
  change Module.finrank ℂ (EntanglementCohomology (pureDensityMatrix ψ) 1) + 1 =
    2 * schmidtRank ψ {0} ^ 2 - 1 at hquot
  generalize schmidtRank ψ {0} ^ 2 = S2 at hS2 hquot ⊢; omega
/-- A normalized bipartite pure state $\ket{\psi_{AB}}$ is a product state if and only if its
Schmidt rank across $(\{0\}, \{1\})$ equals $1$. -/
theorem bipartite_isProductState_iff_schmidtRank_eq_one {ψ : FullState α}
    (hψ : IsNormalizedState ψ) : IsProductState ψ ↔ schmidtRank ψ {0} = 1 := by
  refine ⟨fun hprod ↦ hψ.schmidtRank_eq_one_of_isProductState hprod {0}, fun hS ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := Fintype.card_eq_one_iff.mp hS
  have hj1 : ∀ j ∈ (({0} : Finset (Fin 2))ᶜ), j = 1 := by decide
  let embedZero (x₀ : α 0) : SubsysIdx α ({0} : Finset (Fin 2)) :=
    fun ⟨j, hj⟩ ↦ (Finset.mem_singleton.mp hj).symm ▸ x₀
  let embedOne (x₁ : α 1) : SubsysIdx α (({0} : Finset (Fin 2))ᶜ) :=
    fun ⟨j, hj⟩ ↦ (hj1 j hj).symm ▸ x₁
  let φ : ∀ i : Fin 2, α i → ℂ
    | 0 => fun x₀ ↦ (schmidtCoeff ψ {0} a₀ : ℂ) * schmidtLeftVec ψ {0} a₀ (embedZero x₀)
    | 1 => fun x₁ ↦ schmidtRightVec ψ {0} a₀ (embedOne x₁)
  refine ⟨φ, fun u ↦ ?_⟩
  have hu0 : (subsysSplit {0} u).1 = embedZero (u 0) := by
    ext ⟨j, hj⟩; have h0 : j = 0 := Finset.mem_singleton.mp hj; subst h0; rfl
  have hu1 : (subsysSplit {0} u).2 = embedOne (u 1) := by
    ext ⟨j, hj⟩; have h1 : j = 1 := hj1 j hj; subst h1; rfl
  rw [apply_eq_sum_schmidt ψ {0} u, Finset.sum_eq_single_of_mem a₀ (Finset.mem_univ a₀)]
  · rw [Fin.prod_univ_two, hu0, hu1]
  · intro b _ hb; exact (hb (ha₀ b)).elim
/-- For a normalized bipartite pure state $\ket{\psi_{AB}}$, the first entanglement cohomology
$H^1(\ket{\psi_{AB}}\bra{\psi_{AB}})$ has dimension $0$ if and only if $\ket{\psi_{AB}}$ is a
product state. -/
theorem bipartite_finrank_entanglementCohomology_one_eq_zero_iff_isProductState {ψ : FullState α}
    (hψ : IsNormalizedState ψ) :
    Module.finrank ℂ (EntanglementCohomology (pureDensityMatrix ψ) 1) = 0 ↔ IsProductState ψ := by
  rw [bipartite_finrank_entanglementCohomology_one hψ,
    bipartite_isProductState_iff_schmidtRank_eq_one hψ]
  have hS : 1 ≤ schmidtRank ψ {0} := hψ.one_le_schmidtRank {0}
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ by rw [h1]; norm_num⟩
  by_contra hne; have hgt : 2 ≤ schmidtRank ψ {0} := by omega
  have hsq : 4 ≤ schmidtRank ψ {0} ^ 2 := by nlinarith
  omega
/-- For a normalized bipartite pure state $\ket{\psi_{AB}}$, the first entanglement cohomology
$H^1(\ket{\psi_{AB}}\bra{\psi_{AB}})$ is trivial (`Subsingleton`) if and only if $\ket{\psi_{AB}}$
is a product state. -/
theorem bipartite_subsingleton_entanglementCohomology_one_iff_isProductState {ψ : FullState α}
    (hψ : IsNormalizedState ψ) :
    Subsingleton (EntanglementCohomology (pureDensityMatrix ψ) 1) ↔ IsProductState ψ := by
  rw [← Module.finrank_zero_iff (R := ℂ),
    bipartite_finrank_entanglementCohomology_one_eq_zero_iff_isProductState hψ]
/-- **Bipartite Entanglement Detection by First Entanglement Cohomology**: a normalized bipartite
pure state $\ket{\psi_{AB}}$ is entangled if and only if
$\dim_{\mathbb{C}} H^1(\ket{\psi_{AB}}\bra{\psi_{AB}}) > 0$. -/
theorem bipartite_finrank_entanglementCohomology_one_pos_iff_isEntangledState {ψ : FullState α}
    (hψ : IsNormalizedState ψ) :
    0 < Module.finrank ℂ (EntanglementCohomology (pureDensityMatrix ψ) 1) ↔
      IsEntangledState ψ := by
  rw [Nat.pos_iff_ne_zero, isEntangledState_iff,
    ← bipartite_finrank_entanglementCohomology_one_eq_zero_iff_isProductState hψ]
end BipartiteCohomologyDimension
end Papers.arxiv_2410_12529
