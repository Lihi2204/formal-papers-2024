module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.Defs

import PaperLib.Analysis.OperatorDilation.Parrott
import PaperLib.Analysis.ReproducingKernel.Leech

import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Holomorphic Kernel Domains, Sub-Unit Domains, and Preliminaries

This module formalizes the complex-analytic and operator-theoretic preliminaries from Sections 2.3,
2.4, and 3.2 of McCullough and Tsikalas, *"The complete Pick property for pairs of kernels and
Shimorin's factorization"* (`arXiv:2405.16319`), together with the geometry of sub-unit diagonal
domains `diagUnitDomain` and the complete Pick property of kernels of the form `(1 - p)⁻¹`:

1. **Holomorphic kernel restriction, Pringsheim's theorem, Abel's lemma, Parrott's lemma, and
   zero-set avoidance**:
   - `restrictEquivOfIsHolomorphicKernelOn`, `restrictEquivOfIsHolomorphicKernelOn_apply`,
     `existsUnique_multiplier_extension_of_isHolomorphicKernelOn`,
     `existsUnique_matrixMultiplier_extension_of_isHolomorphicKernelOn`.
   - `exists_gt_one_summable_of_holomorphic_at_one`, `summable_norm_monomial_of_norm_smul_le`,
     `tendstoUniformlyOn_monomial_of_norm_smul_le`, `summable_norm_monomial_scaledPolydisc`,
     `tendstoUniformlyOn_monomial_of_isCompact`, `subset_diagConvDomain_of_eqOn`,
     `subset_diagConvDomain_of_eqOn_holomorphic`.
   - `exists_fromBlocks_toEuclideanLin_opNorm_le_one`,
     `exists_mem_forall_ne_zero_of_differentiableOn`.
2. **Sub-unit diagonal domains**:
   - `zero_mem_diagUnitDomain`, `isCompleteReinhardt_diagUnitDomain`, `isOpen_diagUnitDomain`,
     `isConnected_diagUnitDomain`, `diagUnitDomain_const_one_finOne`,
     `diagUnitDomain_two_at_one_finOne`.
3. **Complete Pick kernels of the form `(1 - p)⁻¹`**:
   - `one_sub_ne_zero_of_posSemidef_of_re_lt_one`, `posSemidef_inv_one_sub`,
     `isCompletePickKernel_inv_one_sub`, `isCompletePickKernel_inv_one_sub_diagSeriesKernel`,
     `masterCertCoeff_nonneg`, `isCompletePickKernel_masterCertKernel`.

## Main declarations

* `Papers.arxiv_2405_16319.restrictEquivOfIsHolomorphicKernelOn`,
  `Papers.arxiv_2405_16319.existsUnique_multiplier_extension_of_isHolomorphicKernelOn`,
  `Papers.arxiv_2405_16319.existsUnique_matrixMultiplier_extension_of_isHolomorphicKernelOn`.
* `Papers.arxiv_2405_16319.exists_gt_one_summable_of_holomorphic_at_one`,
  `Papers.arxiv_2405_16319.tendstoUniformlyOn_monomial_of_isCompact`,
  `Papers.arxiv_2405_16319.subset_diagConvDomain_of_eqOn_holomorphic`.
* `Papers.arxiv_2405_16319.exists_fromBlocks_toEuclideanLin_opNorm_le_one`,
  `Papers.arxiv_2405_16319.exists_mem_forall_ne_zero_of_differentiableOn`.
* `Papers.arxiv_2405_16319.zero_mem_diagUnitDomain`,
  `Papers.arxiv_2405_16319.isCompleteReinhardt_diagUnitDomain`,
  `Papers.arxiv_2405_16319.isOpen_diagUnitDomain`,
  `Papers.arxiv_2405_16319.isConnected_diagUnitDomain`,
  `Papers.arxiv_2405_16319.diagUnitDomain_const_one_finOne`,
  `Papers.arxiv_2405_16319.diagUnitDomain_two_at_one_finOne`.
* `Papers.arxiv_2405_16319.posSemidef_inv_one_sub`,
  `Papers.arxiv_2405_16319.isCompletePickKernel_inv_one_sub`,
  `Papers.arxiv_2405_16319.isCompletePickKernel_inv_one_sub_diagSeriesKernel`,
  `Papers.arxiv_2405_16319.isCompletePickKernel_masterCertKernel`.

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Lemma 2.7 (restrbasic): `restrictEquivOfIsHolomorphicKernelOn`,
  `restrictEquivOfIsHolomorphicKernelOn_apply`,
  `existsUnique_multiplier_extension_of_isHolomorphicKernelOn`,
  `existsUnique_matrixMultiplier_extension_of_isHolomorphicKernelOn`.
* Proposition 2.8 (prop:Pringsheim): `subset_diagConvDomain_of_eqOn`,
  `subset_diagConvDomain_of_eqOn_holomorphic`.
* Lemma 2.9 (lem:Pringsheim): `exists_gt_one_summable_of_holomorphic_at_one`.
* Lemma 2.10 (Abellemma): `summable_norm_monomial_of_norm_smul_le`,
  `tendstoUniformlyOn_monomial_of_norm_smul_le`, `summable_norm_monomial_scaledPolydisc`,
  `tendstoUniformlyOn_monomial_of_isCompact`.
* Lemma 2.11 (Omegafsup1): `zero_mem_diagUnitDomain`, `isCompleteReinhardt_diagUnitDomain`,
  `isOpen_diagUnitDomain`, `isConnected_diagUnitDomain`, `diagUnitDomain_const_one_finOne`,
  `diagUnitDomain_two_at_one_finOne`.
* Lemma 2.12 (l:parrotf): `exists_fromBlocks_toEuclideanLin_opNorm_le_one`.
* Lemma 3.12 (toomany0): `exists_mem_forall_ne_zero_of_differentiableOn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Restriction, Pringsheim, Abel, Parrott, and Zero-Set Avoidance -/

section Preliminaries

/-- Restriction of functions from a connected open set `Δ ⊆ Fin g → ℂ` to a nonempty open subset
`Ω ⊆ Δ` induces a canonical linear isometric equivalence between the reproducing kernel Hilbert
spaces associated with a holomorphic kernel `k` on `Δ`. -/
def restrictEquivOfIsHolomorphicKernelOn {g : ℕ} {Δ Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {V HΔ HΩ : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup HΔ] [InnerProductSpace ℂ HΔ] [CompleteSpace HΔ] [RKHS ℂ HΔ Δ V]
    [NormedAddCommGroup HΩ] [InnerProductSpace ℂ HΩ] [CompleteSpace HΩ] [RKHS ℂ HΩ Ω V]
    (hΔ_open : IsOpen Δ) (hΔ_conn : IsPreconnected Δ) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩΔ : Ω ⊆ Δ) (hk : IsHolomorphicKernelOn Δ k)
    (hkerΔ : ∀ x y : Δ, RKHS.kernel HΔ x y = k x.1 y.1 • ContinuousLinearMap.id ℂ V)
    (hkerΩ : ∀ x y : Ω, RKHS.kernel HΩ x y = k x.1 y.1 • ContinuousLinearMap.id ℂ V) :
    HΔ ≃ₗᵢ[ℂ] HΩ :=
  Complex.restrictEquivOfIsHolomorphicKernelOn hΔ_open hΔ_conn hΩ_open hΩ_ne hΩΔ hk hkerΔ hkerΩ

/-- Evaluation of `restrictEquivOfIsHolomorphicKernelOn` restricts functions from `Δ` to `Ω`. -/
@[simp]
theorem restrictEquivOfIsHolomorphicKernelOn_apply {g : ℕ} {Δ Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {V HΔ HΩ : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup HΔ] [InnerProductSpace ℂ HΔ] [CompleteSpace HΔ] [RKHS ℂ HΔ Δ V]
    [NormedAddCommGroup HΩ] [InnerProductSpace ℂ HΩ] [CompleteSpace HΩ] [RKHS ℂ HΩ Ω V]
    (hΔ_open : IsOpen Δ) (hΔ_conn : IsPreconnected Δ) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩΔ : Ω ⊆ Δ) (hk : IsHolomorphicKernelOn Δ k)
    (hkerΔ : ∀ x y : Δ, RKHS.kernel HΔ x y = k x.1 y.1 • ContinuousLinearMap.id ℂ V)
    (hkerΩ : ∀ x y : Ω, RKHS.kernel HΩ x y = k x.1 y.1 • ContinuousLinearMap.id ℂ V)
    (f : HΔ) (x : Ω) :
    restrictEquivOfIsHolomorphicKernelOn hΔ_open hΔ_conn hΩ_open hΩ_ne hΩΔ hk hkerΔ hkerΩ f x =
      f ⟨x.1, hΩΔ x.2⟩ :=
  Complex.restrictEquivOfIsHolomorphicKernelOn_apply hΔ_open hΔ_conn hΩ_open hΩ_ne hΩΔ hk hkerΔ
    hkerΩ f x

/-- Any contractive operator-valued multiplier from `k` to `ℓ` on a nonempty open subset `Ω` of an
open preconnected domain `Δ ⊆ Fin g → ℂ` extends uniquely to a contractive multiplier on `Δ`,
provided `k` and `ℓ` are holomorphic kernels on `Δ` and `k z z ≠ 0` on `Δ`. -/
theorem existsUnique_multiplier_extension_of_isHolomorphicKernelOn {g : ℕ}
    {Δ Ω : Set (Fin g → ℂ)} {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (hΔ_open : IsOpen Δ) (hΔ_conn : IsPreconnected Δ) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩΔ : Ω ⊆ Δ) (hk : IsHolomorphicKernelOn Δ k)
    (hk_diag : ∀ z ∈ Δ, k z z ≠ 0) (hℓ : IsHolomorphicKernelOn Δ ℓ) {Φ : Ω → (E →L[ℂ] F)}
    (hΦ : (Matrix.of fun z w : Ω ↦ ℓ z.1 w.1 • ContinuousLinearMap.id ℂ F -
      k z.1 w.1 • (Φ z ∘L (Φ w).adjoint)).PosSemidef) :
    ∃! ΦExt : Δ → (E →L[ℂ] F), (∀ x : Ω, ΦExt ⟨x.1, hΩΔ x.2⟩ = Φ x) ∧
      (Matrix.of fun z w : Δ ↦ ℓ z.1 w.1 • ContinuousLinearMap.id ℂ F -
        k z.1 w.1 • (ΦExt z ∘L (ΦExt w).adjoint)).PosSemidef :=
  Complex.existsUnique_multiplier_extension_of_isHolomorphicKernelOn hΔ_open hΔ_conn hΩ_open
    hΩ_ne hΩΔ hk hk_diag hℓ hΦ

/-- Matrix-valued specialization of unique contractive multiplier extension from a nonempty open
subset `Ω ⊆ Δ` to a connected open domain `Δ ⊆ Fin g → ℂ`. -/
theorem existsUnique_matrixMultiplier_extension_of_isHolomorphicKernelOn {g N : ℕ}
    {Δ Ω : Set (Fin g → ℂ)} {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    (hΔ_open : IsOpen Δ) (hΔ_conn : IsPreconnected Δ) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩΔ : Ω ⊆ Δ) (hk : IsHolomorphicKernelOn Δ k)
    (hk_diag : ∀ z ∈ Δ, k z z ≠ 0) (hℓ : IsHolomorphicKernelOn Δ ℓ)
    {Φ : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hΦ : (matrixMultiplierDefect (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
      Φ).PosSemidef) :
    ∃! ΦExt : Δ → Matrix (Fin N) (Fin N) ℂ, (∀ x : Ω, ΦExt ⟨x.1, hΩΔ x.2⟩ = Φ x) ∧
      (matrixMultiplierDefect (fun z w : Δ ↦ k z.1 w.1) (fun z w : Δ ↦ ℓ z.1 w.1)
        ΦExt).PosSemidef := by
  let toOp (M : Matrix (Fin N) (Fin N) ℂ) : EuclideanSpace ℂ (Fin N) →L[ℂ]
      EuclideanSpace ℂ (Fin N) := M.toEuclideanLin.toContinuousLinearMap
  let fromOp (T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :
      Matrix (Fin N) (Fin N) ℂ := Matrix.toEuclideanLin.symm T.toLinearMap
  have hleft (M : Matrix (Fin N) (Fin N) ℂ) : fromOp (toOp M) = M := by
    simp [fromOp, toOp]
  have hright (T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :
      toOp (fromOp T) = T := ContinuousLinearMap.ext fun x ↦ by
    change Matrix.toEuclideanLin (fromOp T) x = T x
    simp [fromOp]
  have hΦ_op : (Matrix.of fun z w : Ω ↦ ℓ z.1 w.1 •
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) -
      k z.1 w.1 • (toOp (Φ z) ∘L (toOp (Φ w)).adjoint)).PosSemidef := by
    simpa only [multiplierDefectKernel_def] using
      (posSemidef_matrixMultiplierDefect_iff _ _ Φ).mp hΦ
  obtain ⟨ΨExt, ⟨hΨ_ag, hΨ_psd⟩, hΨ_uniq⟩ :=
    existsUnique_multiplier_extension_of_isHolomorphicKernelOn
      (Φ := fun x ↦ toOp (Φ x)) hΔ_open hΔ_conn hΩ_open hΩ_ne hΩΔ hk hk_diag hℓ hΦ_op
  refine ⟨fun z ↦ fromOp (ΨExt z), ⟨fun x ↦ ?_, ?_⟩, fun Φ' ⟨hΦ'_ag, hΦ'_psd⟩ ↦ ?_⟩
  · dsimp only
    rw [hΨ_ag x, hleft]
  · rw [posSemidef_matrixMultiplierDefect_iff, multiplierDefectKernel_def]
    change (Matrix.of fun z w : Δ ↦ ℓ z.1 w.1 •
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) -
      k z.1 w.1 • (toOp (fromOp (ΨExt z)) ∘L (toOp (fromOp (ΨExt w))).adjoint)).PosSemidef
    simp_rw [hright]
    exact hΨ_psd
  · have hΦ'_op : (Matrix.of fun z w : Δ ↦ ℓ z.1 w.1 •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) -
        k z.1 w.1 • (toOp (Φ' z) ∘L (toOp (Φ' w)).adjoint)).PosSemidef := by
      simpa only [multiplierDefectKernel_def] using
        (posSemidef_matrixMultiplierDefect_iff _ _ Φ').mp hΦ'_psd
    have hEq : (fun z ↦ toOp (Φ' z)) = ΨExt :=
      hΨ_uniq _ ⟨fun x ↦ by dsimp only; rw [hΦ'_ag x], hΦ'_op⟩
    funext z
    rw [← hleft (Φ' z), congrFun hEq z]

/-- Multivariate Pringsheim theorem: if a power series with nonnegative real coefficients converges
on the open unit polydisc in `Fin g → ℂ` and extends holomorphically across `(1, ..., 1)`, then it
converges at `(t, ..., t)` for some `t > 1`. -/
theorem exists_gt_one_summable_of_holomorphic_at_one {g : ℕ} {c : (Fin g → ℕ) → ℝ}
    (hc : ∀ a, 0 ≤ c a)
    (hsum : ∀ ζ : Fin g → ℂ, (∀ j, ‖ζ j‖ < 1) →
      Summable fun a : Fin g → ℕ ↦ (c a : ℂ) * ∏ j : Fin g, ζ j ^ a j)
    {N : Set (Fin g → ℂ)} (hN_open : IsOpen N) (h1N : (fun _ : Fin g ↦ (1 : ℂ)) ∈ N)
    {h : (Fin g → ℂ) → ℂ} (hh : DifferentiableOn ℂ h N)
    (heq : ∀ ζ ∈ N ∩ {ζ : Fin g → ℂ | ∀ j, ‖ζ j‖ < 1},
      h ζ = ∑' a : Fin g → ℕ, (c a : ℂ) * ∏ j : Fin g, ζ j ^ a j) :
    ∃ t : ℝ, 1 < t ∧ Summable fun a : Fin g → ℕ ↦ c a * ∏ j : Fin g, t ^ a j :=
  Complex.exists_gt_one_summable_of_holomorphic_at_one hc hsum hN_open h1N hh heq

/-- Pointwise absolute summability in Abel's lemma when all terms `w^α • c α` are bounded and
`‖z i‖ < ‖w i‖` in every coordinate. -/
theorem summable_norm_monomial_of_norm_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] {c : (ι → ℕ) → E} {w : ι → ℂ} {M : ℝ}
    (hc : ∀ α : ι → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M) {z : ι → ℂ} (hzw : ∀ i, ‖z i‖ < ‖w i‖) :
    Summable fun α : ι → ℕ ↦ ‖(∏ i, z i ^ α i) • c α‖ :=
  Complex.summable_norm_monomial_of_norm_smul_le hc hzw

/-- Uniform convergence on closed sub-polydiscs in Abel's lemma when all terms `w^α • c α` are
bounded. -/
theorem tendstoUniformlyOn_monomial_of_norm_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {ι : Type*} [Fintype ι] {c : (ι → ℕ) → E} {w : ι → ℂ}
    {M : ℝ} (hc : ∀ α : ι → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M) {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hrw : ∀ i, r i < ‖w i‖) :
    TendstoUniformlyOn
      (fun A : Finset (ι → ℕ) ↦ fun z : ι → ℂ ↦ ∑ α ∈ A, (∏ i, z i ^ α i) • c α)
      (fun z : ι → ℂ ↦ ∑' α : ι → ℕ, (∏ i, z i ^ α i) • c α) atTop
      (univ.pi fun i ↦ closedBall 0 (r i)) :=
  Complex.tendstoUniformlyOn_monomial_of_norm_smul_le hc hr₀ hrw

/-- Abel's lemma on compact subsets of the scaled open unit polydisc
`{x : Fin g → ℂ | ∃ ζ, (∀ j, ‖ζ j‖ < 1) ∧ ∀ j, x j = ζ j * y j}`: if `‖c a * y^a‖ ≤ C` for all `a`,
then the monomial series `∑_a c a * x^a` converges uniformly on every compact subset `K` of the
scaled polydisc. -/
theorem tendstoUniformlyOn_monomial_of_isCompact {g : ℕ} {c : (Fin g → ℕ) → ℂ}
    {y : Fin g → ℂ} {C : ℝ} (hc : ∀ a : Fin g → ℕ, ‖c a * ∏ j : Fin g, y j ^ a j‖ ≤ C)
    {K : Set (Fin g → ℂ)} (hK : IsCompact K)
    (hK_sub : K ⊆ {x : Fin g → ℂ | ∃ ζ : Fin g → ℂ, (∀ j, ‖ζ j‖ < 1) ∧ ∀ j, x j = ζ j * y j}) :
    TendstoUniformlyOn
      (fun A : Finset (Fin g → ℕ) ↦ fun x : Fin g → ℂ ↦ ∑ a ∈ A, c a * ∏ j : Fin g, x j ^ a j)
      (fun x : Fin g → ℂ ↦ ∑' a : Fin g → ℕ, c a * ∏ j : Fin g, x j ^ a j) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact tendstoUniformlyOn_empty
  · have hex (j : Fin g) : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∀ x ∈ K, ‖x j‖ ≤ t * ‖y j‖ := by
      by_cases hyj : y j = 0
      · refine ⟨0, le_rfl, zero_lt_one, fun x hx ↦ ?_⟩
        obtain ⟨ζ, _, hxζ⟩ := hK_sub hx
        rw [hxζ j, hyj, mul_zero, norm_zero, zero_mul]
      · have hy_pos : 0 < ‖y j‖ := norm_pos_iff.mpr hyj
        let φ : (Fin g → ℂ) → ℝ := fun x ↦ ‖x j‖ / ‖y j‖
        have hφ_cont : ContinuousOn φ K :=
          (((continuous_apply j).norm).div_const ‖y j‖).continuousOn
        obtain ⟨x₀, hx₀K, hx₀_max⟩ := hK.exists_isMaxOn hK_ne hφ_cont
        obtain ⟨ζ₀, hζ₀, hx₀ζ⟩ := hK_sub hx₀K
        have hφx₀_lt : φ x₀ < 1 := by
          dsimp [φ]
          rw [hx₀ζ j, norm_mul, mul_div_cancel_right₀ _ hy_pos.ne']
          exact hζ₀ j
        exact ⟨φ x₀, div_nonneg (norm_nonneg _) hy_pos.le, hφx₀_lt,
          fun x hx ↦ (div_le_iff₀ hy_pos).mp (hx₀_max hx)⟩
    choose t ht0 ht1 htx using hex
    set M : ℝ := max C 0
    have hsum_maj : Summable fun a : Fin g → ℕ ↦ M * ∏ j : Fin g, t j ^ a j :=
      (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun j ↦ by
        rw [Real.norm_of_nonneg (ht0 j)]; exact ht1 j).summable.mul_left M
    refine tendstoUniformlyOn_tsum hsum_maj fun a x hx ↦ ?_
    calc ‖c a * ∏ j : Fin g, x j ^ a j‖
        = ‖c a‖ * ∏ j : Fin g, ‖x j‖ ^ a j := by simp [norm_prod]
      _ ≤ ‖c a‖ * ∏ j : Fin g, (t j * ‖y j‖) ^ a j :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun j _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (htx j x hx) _)
            (norm_nonneg _)
      _ = ‖c a * ∏ j : Fin g, y j ^ a j‖ * ∏ j : Fin g, t j ^ a j := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, norm_mul, norm_prod, norm_pow]; ring
      _ ≤ M * ∏ j : Fin g, t j ^ a j :=
          mul_le_mul_of_nonneg_right ((hc a).trans (le_max_left C 0))
            (Finset.prod_nonneg fun j _ ↦ pow_nonneg (ht0 j) _)

/-- Pointwise absolute summability of a monomial series on the scaled open unit polydisc
`{x : Fin g → ℂ | ∃ ζ, (∀ j, ‖ζ j‖ < 1) ∧ ∀ j, x j = ζ j * y j}` under uniform boundedness of
`‖c a * y^a‖`. -/
theorem summable_norm_monomial_scaledPolydisc {g : ℕ} {c : (Fin g → ℕ) → ℂ} {y x : Fin g → ℂ}
    {C : ℝ} (hc : ∀ a : Fin g → ℕ, ‖c a * ∏ j : Fin g, y j ^ a j‖ ≤ C)
    (hx : ∃ ζ : Fin g → ℂ, (∀ j, ‖ζ j‖ < 1) ∧ ∀ j, x j = ζ j * y j) :
    Summable fun a : Fin g → ℕ ↦ ‖c a * ∏ j : Fin g, x j ^ a j‖ := by
  obtain ⟨ζ, hζ, hxζ⟩ := hx
  set M : ℝ := max C 0
  have hsum_maj : Summable fun a : Fin g → ℕ ↦ M * ∏ j : Fin g, ‖ζ j‖ ^ a j :=
    (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun j ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hζ j).summable.mul_left M
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) hsum_maj
  calc ‖c a * ∏ j : Fin g, x j ^ a j‖
      = ‖c a * ∏ j : Fin g, y j ^ a j‖ * ∏ j : Fin g, ‖ζ j‖ ^ a j := by
        simp_rw [hxζ, mul_pow, Finset.prod_mul_distrib, norm_mul, norm_prod, norm_pow]; ring
    _ ≤ M * ∏ j : Fin g, ‖ζ j‖ ^ a j :=
        mul_le_mul_of_nonneg_right ((hc a).trans (le_max_left C 0))
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)

/-- Maximality of `diagConvDomain c` among sesqui-holomorphic extensions on open preconnected
domains containing `0`. -/
theorem subset_diagConvDomain_of_eqOn {g : ℕ} {c : (Fin g → ℕ) → ℝ} (hc : ∀ a, 0 ≤ c a)
    (h0D : (0 : Fin g → ℂ) ∈ diagConvDomain c) {Ω : Set (Fin g → ℂ)} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsPreconnected Ω) (h0Ω : (0 : Fin g → ℂ) ∈ Ω)
    {kExt : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    (hkExt : DifferentiableOn ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) ↦ kExt p.1 (star p.2))
      (Ω ×ˢ (star '' Ω)))
    (heq : ∀ z ∈ Ω ∩ diagConvDomain c, ∀ w ∈ Ω ∩ diagConvDomain c,
      kExt z w = diagSeriesKernel c z w) :
    Ω ⊆ diagConvDomain c :=
  Complex.subset_diagConvDomain_of_eqOn hc h0D hΩ_open hΩ_conn h0Ω hkExt heq

/-- Maximality of `diagConvDomain c` among holomorphic kernels on open preconnected domains
containing `0`: if `kExt` is a holomorphic kernel on `Ω` agreeing with `diagSeriesKernel c` on
`(Ω ∩ diagConvDomain c) × (Ω ∩ diagConvDomain c)`, then `Ω ⊆ diagConvDomain c`. -/
theorem subset_diagConvDomain_of_eqOn_holomorphic {g : ℕ} {c : (Fin g → ℕ) → ℝ}
    (hc : ∀ a, 0 ≤ c a) (h0D : (0 : Fin g → ℂ) ∈ diagConvDomain c) {Ω : Set (Fin g → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) (h0Ω : (0 : Fin g → ℂ) ∈ Ω)
    {kExt : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} (hkExt : IsHolomorphicKernelOn Ω kExt)
    (heq : ∀ z ∈ Ω ∩ diagConvDomain c, ∀ w ∈ Ω ∩ diagConvDomain c,
      kExt z w = diagSeriesKernel c z w) :
    Ω ⊆ diagConvDomain c :=
  Complex.subset_diagConvDomain_of_isHolomorphicKernelOn hc h0D hΩ_open hΩ_conn h0Ω hkExt heq

/-- Finite-dimensional matrix Parrott lemma: if the stacked column `Matrix.fromRows A C` and the
concatenated row `Matrix.fromCols C D` are contractions in the Euclidean operator norm, then there
exists a matrix `B` such that `Matrix.fromBlocks A B C D` is a contraction. -/
theorem exists_fromBlocks_toEuclideanLin_opNorm_le_one {𝕜 p q m n : Type*} [RCLike 𝕜]
    [Fintype p] [Fintype q] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix p m 𝕜) (C : Matrix q m 𝕜) (D : Matrix q n 𝕜)
    (hcol : ‖(Matrix.fromRows A C).toEuclideanLin.toContinuousLinearMap‖ ≤ 1)
    (hrow : ‖(Matrix.fromCols C D).toEuclideanLin.toContinuousLinearMap‖ ≤ 1) :
    ∃ B : Matrix p n 𝕜,
      ‖(Matrix.fromBlocks A B C D).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 :=
  Matrix.exists_fromBlocks_toEuclideanLin_opNorm_le_one A C D hcol hrow

/-- Simultaneous nonvanishing of a finite family of nonzero holomorphic functions on a nonempty
open preconnected subset `Ω` of a complex normed space. -/
theorem exists_mem_forall_ne_zero_of_differentiableOn {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Finite ι] {Ω : Set E} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hne : Ω.Nonempty) {f : ι → E → ℂ} (hf : ∀ i, DifferentiableOn ℂ (f i) Ω)
    (hnonzero : ∀ i, ∃ z ∈ Ω, f i z ≠ 0) :
    ∃ z ∈ Ω, ∀ i, f i z ≠ 0 :=
  Complex.exists_mem_forall_ne_zero_of_differentiableOn hΩ hconn hne hf hnonzero

end Preliminaries

/-! ### 2. Sub-Unit Diagonal Domains `diagUnitDomain` -/

section DiagUnitDomain

variable {g : ℕ}

private lemma norm_sq_monomial_term' (c : (Fin g → ℕ) → ℝ) (x : Fin g → ℂ) (a : Fin g → ℕ) :
    ‖(∏ j : Fin g, (x j ^ 2) ^ a j) • (c a : ℂ)‖ = |c a| * ∏ j : Fin g, ‖x j‖ ^ (2 * a j) := by
  simp only [smul_eq_mul, norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    ← pow_mul]
  ring

/-- If `0 ∈ diagConvDomain c`, then `0 ∈ diagUnitDomain c`. -/
theorem zero_mem_diagUnitDomain {c : (Fin g → ℕ) → ℝ}
    (h0 : (0 : Fin g → ℂ) ∈ diagConvDomain c) : (0 : Fin g → ℂ) ∈ diagUnitDomain c := by
  rw [mem_diagUnitDomain_iff]
  refine ⟨h0, ?_⟩
  have hterm (a : Fin g → ℕ) :
      (if a = 0 then (0 : ℝ) else c a * ∏ j : Fin g, ‖(0 : Fin g → ℂ) j‖ ^ (2 * a j)) = 0 := by
    split_ifs with ha
    · rfl
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
        simp only [Pi.zero_apply, norm_zero]; exact zero_pow (mul_ne_zero two_ne_zero hj)),
        mul_zero]
  simp only [hterm, tsum_zero, zero_lt_one]

/-- When `∀ a, 0 ≤ c a`, `diagUnitDomain c` is a complete Reinhardt set in `Fin g → ℂ`. -/
theorem isCompleteReinhardt_diagUnitDomain {c : (Fin g → ℕ) → ℝ} (hc : ∀ a, 0 ≤ c a) :
    IsCompleteReinhardt (diagUnitDomain c) := by
  rw [isCompleteReinhardt_iff]
  intro z w hz hwz
  rcases mem_diagUnitDomain_iff.mp hz with ⟨hzD, hz_lt⟩
  have hwD := isCompleteReinhardt_iff.mp (isCompleteReinhardt_diagConvDomain c) hzD hwz
  have hsum_abs (x : Fin g → ℂ) (hx : x ∈ diagConvDomain c) : Summable fun a : Fin g → ℕ ↦
      if a = 0 then (0 : ℝ) else c a * ∏ j : Fin g, ‖x j‖ ^ (2 * a j) := by
    have h' : Summable fun a : Fin g → ℕ ↦ c a * ∏ j : Fin g, ‖x j‖ ^ (2 * a j) :=
      (summable_norm_of_mem_monomialConvDomain (mem_diagConvDomain_iff.mp hx)).congr fun a ↦ by
        rw [norm_sq_monomial_term', abs_of_nonneg (hc a)]
    refine Summable.of_nonneg_of_le (fun a ↦ ?_) (fun a ↦ ?_) h' <;> split_ifs
    · exact le_rfl
    · exact mul_nonneg (hc a) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
    · exact mul_nonneg (hc a) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
    · exact le_rfl
  refine mem_diagUnitDomain_iff.mpr
    ⟨hwD, lt_of_le_of_lt ((hsum_abs w hwD).tsum_le_tsum (fun a ↦ ?_) (hsum_abs z hzD)) hz_lt⟩
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
      fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hwz j) _) (hc a)

/-- When `∀ a, 0 ≤ c a`, `diagUnitDomain c` is open in `Fin g → ℂ`. -/
theorem isOpen_diagUnitDomain {c : (Fin g → ℕ) → ℝ} (hc : ∀ a, 0 ≤ c a) :
    IsOpen (diagUnitDomain c) := by
  classical
  let c' : (Fin g → ℕ) → ℝ := fun a ↦ if a = 0 then 0 else c a
  have hc' : ∀ a, 0 ≤ c' a := fun a ↦ by dsimp [c']; split_ifs; exacts [le_rfl, hc a]
  have hsub : diagConvDomain c ⊆ diagConvDomain c' := fun x hx ↦ by
    rw [diagConvDomain_eq_setOf_exists_ball_summable] at hx ⊢
    obtain ⟨r, hr, hsum⟩ := hx
    refine ⟨r, hr, fun y hy ↦ Summable.of_nonneg_of_le
      (fun a ↦ mul_nonneg (abs_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _))
      (fun a ↦ mul_le_mul_of_nonneg_right (by dsimp [c']; split_ifs; exacts [by simp, le_rfl])
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)) (hsum y hy)⟩
  let f : (Fin g → ℂ) → ℝ :=
    fun x ↦ ∑' a : Fin g → ℕ, if a = 0 then 0 else c a * ∏ j : Fin g, ‖x j‖ ^ (2 * a j)
  have hf_eq (x : Fin g → ℂ) : f x = (diagSeriesKernel c' x x).re := by
    have hterm (a : Fin g → ℕ) : (c' a : ℂ) * ∏ j : Fin g, (x j * starRingEnd ℂ (x j)) ^ a j =
        ((if a = 0 then (0 : ℝ) else c a * ∏ j : Fin g, ‖x j‖ ^ (2 * a j) : ℝ) : ℂ) := by
      have hprod : (∏ j : Fin g, (x j * starRingEnd ℂ (x j)) ^ a j) =
          ((∏ j : Fin g, ‖x j‖ ^ (2 * a j) : ℝ) : ℂ) := by
        push_cast
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
        push_cast; rfl
      rw [hprod]; dsimp [c']; split_ifs <;> simp
    rw [diagSeriesKernel_def]
    simp only [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re, f]
  have hf_cont := (Complex.continuous_re.comp_continuousOn
    ((isHolomorphicKernelOn_diagSeriesKernel hc').continuousOn_diag.mono hsub)).congr
    fun x _ ↦ hf_eq x
  rw [show diagUnitDomain c = diagConvDomain c ∩ f ⁻¹' Set.Iio 1 by
    ext x; simp [mem_diagUnitDomain_iff, f]]
  exact hf_cont.isOpen_inter_preimage (isOpen_diagConvDomain c) isOpen_Iio

/-- When `∀ a, 0 ≤ c a` and `0 ∈ diagConvDomain c`, the sub-unit diagonal domain
`diagUnitDomain c` is connected. -/
theorem isConnected_diagUnitDomain {c : (Fin g → ℕ) → ℝ} (hc : ∀ a, 0 ≤ c a)
    (h0 : (0 : Fin g → ℂ) ∈ diagConvDomain c) : IsConnected (diagUnitDomain c) :=
  (isCompleteReinhardt_diagUnitDomain hc).isConnected ⟨0, zero_mem_diagUnitDomain h0⟩

private lemma finOne_norm_eq' (x : Fin 1 → ℂ) : ‖x‖ = ‖x 0‖ := by
  rw [Pi.norm_def, Finset.univ_unique, Finset.sup_singleton, coe_nnNorm]; rfl

private lemma norm_lt_inv_sqrt_two_iff' (z : ℂ) : ‖z‖ < 1 / Real.sqrt 2 ↔ 2 * ‖z‖ ^ 2 < 1 := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  refine ⟨fun h ↦ ?_, fun h ↦ lt_of_pow_lt_pow_left₀ 2 (div_nonneg zero_le_one hsqrt.le)
    (by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; linarith)⟩
  have hsq := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [div_pow, one_pow, Real.sq_sqrt zero_le_two] at hsq
  linarith

private def finOneNatEquiv' : ℕ ≃ (Fin 1 → ℕ) :=
  ⟨fun n _ ↦ n, fun a ↦ a 0, fun _ ↦ rfl, fun a ↦ funext fun j ↦ by fin_cases j; rfl⟩

/-- For the geometric diagonal kernel `c a = 1` on `Fin 1 → ℂ`, `diagUnitDomain c` is the open
disc `Metric.ball 0 (1 / Real.sqrt 2)`. -/
theorem diagUnitDomain_const_one_finOne :
    diagUnitDomain (fun _ : Fin 1 → ℕ ↦ (1 : ℝ)) = ball (0 : Fin 1 → ℂ) (1 / Real.sqrt 2) := by
  have hsum_eval (x : Fin 1 → ℂ) (hx1 : ‖x 0‖ < 1) :
      (∑' a : Fin 1 → ℕ, if a = 0 then (0 : ℝ) else 1 * ∏ j : Fin 1, ‖x j‖ ^ (2 * a j)) =
        ‖x 0‖ ^ 2 * (1 - ‖x 0‖ ^ 2)⁻¹ := by
    have hhas : HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (‖x 0‖ ^ 2) ^ n)
        (‖x 0‖ ^ 2 * (1 - ‖x 0‖ ^ 2)⁻¹) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Finset.sum_range_one,
        sub_zero]
      exact ((hasSum_geometric_of_lt_one (sq_nonneg _)
        (pow_lt_one₀ (norm_nonneg _) hx1 two_ne_zero)).mul_left _).congr_fun fun _ ↦ by
          rw [pow_succ']
    rw [← finOneNatEquiv'.tsum_eq, ← hhas.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have h0 : finOneNatEquiv' n = 0 ↔ n = 0 :=
      ⟨fun h ↦ congr_fun h 0, fun h ↦ by subst h; rfl⟩
    rw [if_congr h0 rfl rfl]; split_ifs; exacts [rfl, by simp [finOneNatEquiv', pow_mul]]
  ext x
  rw [mem_diagUnitDomain_iff, diagConvDomain_const_one_finOne, mem_ball_zero_iff,
    mem_ball_zero_iff, finOne_norm_eq', norm_lt_inv_sqrt_two_iff']
  refine ⟨fun ⟨hx1, hsum_lt⟩ ↦ ?_, fun hsq ↦ ?_⟩
  · have hpos : 0 < 1 - ‖x 0‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hx1 two_ne_zero)
    rw [hsum_eval x hx1, mul_inv_lt_iff₀ hpos, one_mul] at hsum_lt
    linarith
  · have hx1 : ‖x 0‖ < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith)
    refine ⟨hx1, ?_⟩
    rw [hsum_eval x hx1, mul_inv_lt_iff₀ (by linarith), one_mul]
    linarith

/-- For the monomial coefficient sequence `c(1) = 2` (and `0` elsewhere) on `Fin 1 → ℂ`,
`diagUnitDomain c` is `Metric.ball 0 (1 / Real.sqrt 2)`. -/
theorem diagUnitDomain_two_at_one_finOne :
    diagUnitDomain (fun a : Fin 1 → ℕ ↦ if a 0 = 1 then (2 : ℝ) else 0) =
      ball (0 : Fin 1 → ℂ) (1 / Real.sqrt 2) := by
  let a₁ : Fin 1 → ℕ := fun _ ↦ 1
  have ha₁_ne : a₁ ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [a₁] at this
  ext x
  rw [mem_diagUnitDomain_iff, diagConvDomain_two_at_one_finOne, mem_ball_zero_iff,
    finOne_norm_eq', norm_lt_inv_sqrt_two_iff']
  have htsum : (∑' a : Fin 1 → ℕ, if a = 0 then (0 : ℝ) else
      (if a 0 = 1 then 2 else 0) * ∏ j : Fin 1, ‖x j‖ ^ (2 * a j)) = 2 * ‖x 0‖ ^ 2 := by
    rw [tsum_eq_single a₁ fun a ha ↦ by
      simp [show a 0 ≠ 1 from fun h ↦ ha (funext fun j ↦ by fin_cases j; exact h)]]
    simp [a₁, ha₁_ne]
  rw [htsum]
  simp only [mem_univ, true_and]

end DiagUnitDomain

/-! ### 3. Complete Pick Kernels of the Form `(1 - p)⁻¹` -/

section InvOneSub

private lemma norm_kolmogorovFeature_lt_one {X : Type*} {p : X → X → ℂ}
    (hp : Matrix.PosSemidef p) (hp_lt : ∀ x, (p x x).re < 1) (x : X) :
    ‖hp.kolmogorovFeature x‖ < 1 := by
  have hsq : ‖hp.kolmogorovFeature x‖ ^ 2 < 1 := by
    rw [Matrix.PosSemidef.norm_kolmogorovFeature_sq hp]
    exact hp_lt x
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- If `p : X → X → ℂ` is positive semidefinite with `(p x x).re < 1` for every `x : X`, then
`1 - p z w ≠ 0` for all `z, w : X`. -/
theorem one_sub_ne_zero_of_posSemidef_of_re_lt_one {X : Type*} {p : X → X → ℂ}
    (hp : Matrix.PosSemidef p) (hp_lt : ∀ x, (p x x).re < 1) (z w : X) :
    1 - p z w ≠ 0 := by
  rw [← Matrix.PosSemidef.inner_kolmogorovFeature hp]
  exact TauCeti.one_sub_inner_ne_zero_of_mem_ball ℂ
    ⟨hp.kolmogorovFeature z, mem_ball_zero_iff.mpr (norm_kolmogorovFeature_lt_one hp hp_lt z)⟩
    ⟨hp.kolmogorovFeature w, mem_ball_zero_iff.mpr (norm_kolmogorovFeature_lt_one hp hp_lt w)⟩

/-- If `p : X → X → ℂ` is positive semidefinite with `(p x x).re < 1` for every `x : X`, then
`(z, w) ↦ (1 - p z w)⁻¹` is positive semidefinite on `X`. -/
theorem posSemidef_inv_one_sub {X : Type*} {p : X → X → ℂ}
    (hp : Matrix.PosSemidef p) (hp_lt : ∀ x, (p x x).re < 1) :
    Matrix.PosSemidef fun z w ↦ (1 - p z w)⁻¹ := by
  let K := hp.KolmogorovSpace
  let f : X → Metric.ball (0 : K) 1 := fun x ↦
    ⟨hp.kolmogorovFeature x, mem_ball_zero_iff.mpr (norm_kolmogorovFeature_lt_one hp hp_lt x)⟩
  have heq : (fun z w ↦ (1 - p z w)⁻¹) =
      Matrix.submatrix (Matrix.of (TauCeti.druryArvesonKernel ℂ (E := K))) f f := by
    ext z w
    simp only [Matrix.submatrix_apply, Matrix.of_apply, TauCeti.druryArvesonKernel_def, f,
      Matrix.PosSemidef.inner_kolmogorovFeature hp]
  exact heq ▸ (TauCeti.posSemidef_druryArvesonKernel ℂ (E := K)).submatrix f

/-- If `p : X → X → ℂ` is positive semidefinite with `(p x x).re < 1` for every `x : X`, then
`(z, w) ↦ (1 - p z w)⁻¹` is a complete Pick kernel on `X`. -/
theorem isCompletePickKernel_inv_one_sub {X : Type*} {p : X → X → ℂ}
    (hp : Matrix.PosSemidef p) (hp_lt : ∀ x, (p x x).re < 1) :
    IsCompletePickKernel fun z w ↦ (1 - p z w)⁻¹ := by
  let s : X → X → ℂ := fun z w ↦ (1 - p z w)⁻¹
  have hs_psd : Matrix.PosSemidef s := posSemidef_inv_one_sub hp hp_lt
  rcases isEmpty_or_nonempty X with hEmpty | _
  · refine isCompletePickKernel_iff.mpr (isCompletePickPair_iff.mpr ⟨hs_psd, hs_psd,
      fun n N z W _ ↦ ⟨fun x ↦ (hEmpty.false x).elim, ?_, fun i ↦ (hEmpty.false (z i)).elim⟩⟩)
    rw [matrixMultiplierDefect_def]
    refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr
      ⟨fun ⟨x, _⟩ _ ↦ (hEmpty.false x).elim, fun {ι} _ v _ ↦ ?_⟩
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
    · simp
    · exact (hEmpty.false (v i₀).1).elim
  · have hs_ne (z w : X) : s z w ≠ 0 :=
      inv_ne_zero (one_sub_ne_zero_of_posSemidef_of_re_lt_one hp hp_lt z w)
    have hirr : IsIrreducibleKernel s := isIrreducibleKernel_iff.mpr
      ⟨inferInstance, fun ⟨_, _, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩, _, _, hzero⟩ ↦
        hs_ne z₁ z₂ (hzero z₁ hz₁ z₂ hz₂)⟩
    refine ((isCompletePickKernel_irreducible_tfae hs_psd (fun x ↦ hs_ne x x) hirr).out 3 1).mp ?_
    refine ⟨hp.KolmogorovSpace, inferInstance, inferInstance, inferInstance, fun _ ↦ 1,
      hp.kolmogorovFeature, fun _ ↦ one_ne_zero, norm_kolmogorovFeature_lt_one hp hp_lt,
      fun z w ↦ ?_⟩
    simp only [s, map_one, one_mul, one_div, Matrix.PosSemidef.inner_kolmogorovFeature hp]

/-- If `c : (Fin g → ℕ) → ℝ` satisfies `c 0 = 0` and `∀ a, 0 ≤ c a`, then on every subset
`U ⊆ diagUnitDomain c`, the kernel `(z, w) ↦ (1 - diagSeriesKernel c z.1 w.1)⁻¹` is a complete Pick
kernel. -/
theorem isCompletePickKernel_inv_one_sub_diagSeriesKernel {g : ℕ} {c : (Fin g → ℕ) → ℝ}
    (hc0 : c 0 = 0) (hc : ∀ a, 0 ≤ c a) {U : Set (Fin g → ℂ)} (hU : U ⊆ diagUnitDomain c) :
    IsCompletePickKernel fun z w : U ↦ (1 - diagSeriesKernel c z.1 w.1)⁻¹ := by
  have hUD : U ⊆ diagConvDomain c := hU.trans (diagUnitDomain_subset_diagConvDomain c)
  have hp_psd : Matrix.PosSemidef (fun z w : U ↦ diagSeriesKernel c z.1 w.1) :=
    ((isHolomorphicKernelOn_diagSeriesKernel hc).mono hUD).posSemidef
  refine isCompletePickKernel_inv_one_sub hp_psd fun x ↦ ?_
  have hterm (a : Fin g → ℕ) :
      (c a : ℂ) * ∏ j : Fin g, (x.1 j * starRingEnd ℂ (x.1 j)) ^ a j =
        ((if a = 0 then (0 : ℝ) else c a * ∏ j : Fin g, ‖x.1 j‖ ^ (2 * a j) : ℝ) : ℂ) := by
    have hprod : (∏ j : Fin g, (x.1 j * starRingEnd ℂ (x.1 j)) ^ a j) =
        ((∏ j : Fin g, ‖x.1 j‖ ^ (2 * a j) : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
      push_cast; rfl
    rw [hprod]
    split_ifs with ha
    · subst ha; simp [hc0]
    · simp
  rw [diagSeriesKernel_def]
  simp only [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact (mem_diagUnitDomain_iff.mp (hU x.2)).2

/-- Every master-certificate coefficient `masterCertCoeff kc b` is nonnegative whenever `0 ≤ kc b`
for all `b`. -/
theorem masterCertCoeff_nonneg {g : ℕ} {kc : (Fin g → ℕ) → ℝ} (hk : ∀ b, 0 ≤ kc b)
    (b : Fin g → ℕ) : 0 ≤ masterCertCoeff kc b := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [masterCertCoeff_ne_zero_of_nonneg kc (hk b) hb]
    exact le_max_left 0 _

/-- When `∀ b, 0 ≤ kc b`, the master certificate kernel `masterCertKernel kc` restricts to a
complete Pick kernel on every subset `U ⊆ diagUnitDomain (masterCertCoeff kc)`. -/
theorem isCompletePickKernel_masterCertKernel {g : ℕ} {kc : (Fin g → ℕ) → ℝ}
    (hk : ∀ b, 0 ≤ kc b) {U : Set (Fin g → ℂ)}
    (hU : U ⊆ diagUnitDomain (masterCertCoeff kc)) :
    IsCompletePickKernel fun z w : U ↦ masterCertKernel kc z.1 w.1 := by
  simp_rw [masterCertKernel_apply]
  exact isCompletePickKernel_inv_one_sub_diagSeriesKernel (masterCertCoeff_zero kc)
    (masterCertCoeff_nonneg hk) hU

end InvOneSub

end Papers.arxiv_2405_16319
